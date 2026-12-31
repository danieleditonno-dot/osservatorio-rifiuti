#!/usr/bin/env python3
"""
OSSERVATORIO RIFIUTI 8 - Diodoro Ecologia

Rassegna stampa locale su rifiuti, gare e amministrazioni in Abruzzo, Molise, Lazio e provincia di Terni.
Serve solo Python 3.9 o superiore: nessun pacchetto da installare.

    python osservatorio_rifiuti_v8.py              apre il programma nel browser
    python osservatorio_rifiuti_v8.py --aggiorna   aggiorna l'archivio e termina
                                                   (utile con l'Utilita' di pianificazione)

L'archivio e' in  <cartella utente>/OsservatorioRifiuti/archivio.db
Il programma risponde solo a questo computer (127.0.0.1).
"""

import base64
import csv
import gzip
import hashlib
import html
import http.server
import io
import json
import os
import re
import secrets
import sqlite3
import sys
import threading
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
import xml.etree.ElementTree as ET
import zlib
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from pathlib import Path

VERSIONE = "8.2"
CARTELLA = Path(os.environ.get("OSSERVATORIO_DIR") or Path.home() / "OsservatorioRifiuti")
PORTE = range(8765, 8775)
GOOGLE = os.environ.get("OSSERVATORIO_GOOGLE", "https://news.google.com/rss/search")
WHATSAPP = os.environ.get("OSSERVATORIO_WHATSAPP", "https://api.callmebot.com/whatsapp.php")
TELEGRAM = os.environ.get("OSSERVATORIO_TELEGRAM", "https://api.telegram.org")
BING = os.environ.get("OSSERVATORIO_BING", "https://www.bing.com/news/search")

# ---------------------------------------------------------------- configurazione

# I comuni principali si cercano uno per uno. Tutti gli altri comuni di queste province
# si cercano a gruppi, cosi' il numero di richieste resta accettabile per i motori di ricerca.
PROVINCE_INTERE = ["Teramo", "Pescara", "L'Aquila", "Chieti", "Roma", "Rieti", "Frosinone", "Latina", "Terni"]
MASSIMO_PRINCIPALI = 100
PRINCIPALI_INIZIALI = [
    "Francavilla al Mare", "Scafa", "Torre de' Passeri", "Loreto Aprutino", "Cappelle sul Tavo",
    "Moscufo", "Penne", "Collecorvino", "Pianella", "Silvi", "Pratola Peligna",
    "Roseto degli Abruzzi", "Mosciano Sant'Angelo", "Tortoreto", "Castellalto", "Cortino",
    "Castelli", "Valle Castellana", "Notaresco", "Basciano", "Giulianova", "Termoli",
    "Amatrice", "Accumoli", "Capena", "Riano", "Ponza", "Monterosi", "Rignano Flaminio",
    "Monte Porzio Catone", "Moricone", "Palombara Sabina", "Montorio Romano", "Monteflavio",
    "Fiano Romano", "Artena",
]
PAROLE_INIZIALI = ["Diodoro Ecologia"]

# wp=True: il sito usa WordPress, quindi si prova anche la ricerca "rifiuti" nel suo archivio.
FONTI_INIZIALI = [
    {"nome": "ANSA Abruzzo", "url": "https://www.ansa.it/abruzzo/notizie/abruzzo_rss.xml"},
    {"nome": "ANSA Molise", "url": "https://www.ansa.it/molise/notizie/molise_rss.xml"},
    {"nome": "ANSA Lazio", "url": "https://www.ansa.it/lazio/notizie/lazio_rss.xml"},
    {"nome": "Rete8", "url": "https://www.rete8.it/feed/", "wp": True},
    {"nome": "ekuonews", "url": "https://ekuonews.it/feed/"},
    {"nome": "CityRumors", "url": "https://www.cityrumors.it/feed/", "wp": True},
    {"nome": "Abruzzonews", "url": "https://www.abruzzonews.eu/feed", "wp": True},
    {"nome": "AbruzzoWeb", "url": "https://www.abruzzoweb.it/feed/", "wp": True},
    {"nome": "Certastampa", "url": "https://www.certastampa.it/feed/"},
    {"nome": "IlPescara", "url": "https://www.ilpescara.it/rss"},
    {"nome": "ChietiToday", "url": "https://www.chietitoday.it/rss"},
    {"nome": "Primonumero", "url": "https://www.primonumero.it/feed/", "wp": True},
    {"nome": "Tiburno", "url": "https://www.tiburno.tv/feed/", "wp": True},
    {"nome": "RomaToday", "url": "https://www.romatoday.it/rss"},
    {"nome": "LatinaToday", "url": "https://www.latinatoday.it/rss"},
    {"nome": "Rietilife", "url": "https://www.rietilife.com/feed/", "wp": True},
    {"nome": "Tusciaweb", "url": "https://www.tusciaweb.eu/feed/", "wp": True},
    {"nome": "ANSA Umbria", "url": "https://www.ansa.it/umbria/notizie/umbria_rss.xml"},
    {"nome": "ZonaLocale", "url": "https://www.zonalocale.it/feed"},
    {"nome": "Terre Marsicane", "url": "https://www.terremarsicane.it/feed/", "wp": True},
    {"nome": "h24notizie", "url": "https://www.h24notizie.com/feed/", "wp": True},
    {"nome": "FrosinoneToday", "url": "https://www.frosinonetoday.it/rss"},
    {"nome": "TerniToday", "url": "https://www.ternitoday.it/rss"},
    {"nome": "Ricicla News", "url": "https://www.riciclanews.it/feed/", "wp": True},
]

PROVINCE = {
    "Pescara": "Abruzzo", "Teramo": "Abruzzo", "Chieti": "Abruzzo", "L'Aquila": "Abruzzo",
    "Campobasso": "Molise", "Isernia": "Molise",
    "Roma": "Lazio", "Rieti": "Lazio", "Latina": "Lazio", "Viterbo": "Lazio", "Frosinone": "Lazio",
    "Terni": "Umbria",
}
REGIONI = ["Abruzzo", "Molise", "Lazio", "Umbria"]
REGIONI_CERCATE = ["Abruzzo", "Molise", "Lazio"]  # in Umbria interessa solo la provincia di Terni

# Nomi che sono anche parole comuni o cognomi: valgono solo se il contesto li conferma.
AMBIGUI = {"Penne", "Castelli", "Cortino", "Riano", "Scafa", "Artena", "Ponza", "Silvi",
           "Basciano", "Termoli", "Atri", "Campoli", "Fara", "Anagni", "Ari", "Rocca", "Labro"}
# Comuni con un nome che si usa tutti i giorni (Fondi, Posta, Bomba...): serve una frase che indichi il luogo.
PAROLE_COMUNI = {"Acuto", "Alvito", "Amelia", "Aquino", "Archi", "Arce", "Ari", "Ausonia", "Baschi", "Bomba", "Cappadocia",
                 "Cave", "Cerchio", "Colonna", "Colonnella", "Cori", "Esperia", "Fabro", "Fallo", "Filetto", "Fondi", "Fossa",
                 "Giove", "Leonessa", "Licenza", "Liscia", "Mandela", "Marino", "Morino", "Nespolo", "Nettuno", "Norma", "Ocre",
                 "Opi", "Pastena", "Pico", "Poli", "Polino", "Posta", "Prezza", "Quadri", "Salle", "Segni", "Selci", "Sora",
                 "Supino", "Vasto", "Vicoli", "Palena", "Perano", "Celano", "Rapino", "Furci", "Altino", "Corvara", "Torrice"}
ALIAS = {
    "Roseto degli Abruzzi": ["Roseto"], "Mosciano Sant'Angelo": ["Mosciano"],
    "Francavilla al Mare": ["Francavilla"], "Pratola Peligna": ["Pratola"],
    "Palombara Sabina": ["Palombara"], "Torre de' Passeri": ["Torre de Passeri", "Torre dei Passeri"],
    "Silvi": ["Silvi Marina"], "Cappelle sul Tavo": ["Cappelle"],
}
# Seguito da queste parole, il nome indica un altro luogo.
NON_SEGUITO = {
    "Castelli": r"Romani|Calepio|Cusiani", "Francavilla": r"Fontana|in Sinni|di Sicilia|Marittima|Angitola|Bisio|d['’]Ete",
    "Roseto": r"Valfortore|Capo", "Pratola": r"Serra", "Silvi": r"[A-Z](?!arina)[a-z]+", "Termoli": r"Imerese",
    "Cappelle": r"dei|del|della|di",
}

TEMI = {
    "raccolta":       ("Raccolta e servizi", "#2563B0"),
    "differenziata":  ("Differenziata", "#1C8A55"),
    "gare":           ("Gare e appalti", "#B3261E"),
    "impianti":       ("Impianti e discariche", "#5B4BA8"),
    "centri":         ("Centri di raccolta", "#C76A12"),
    "tari":           ("TARI e tariffe", "#A07800"),
    "abbandoni":      ("Abbandoni e illeciti", "#7A4A2B"),
    "ordinanze":      ("Ordinanze", "#C2337A"),
    "decoro":         ("Pulizia e decoro", "#0F8A94"),
    "lavoro":         ("Lavoro e sindacati", "#46606B"),
    "amministrazione": ("Amministrazioni", "#5F6F6D"),
    "elezioni":       ("Elezioni", "#8A3FA0"),
}
TEMI_SEMPRE = {
    "raccolta": r"\brifiuti\b|porta a porta|igiene urbana|nettezza urbana|spazzatura|immondizia|mastell[oi]\b|cassonett|netturbin|operator[ei] ecologic|ingombranti|\braee\b|sacchetti",
    "differenziata": r"differenziat|ricicl[oa]|compostag|comuni ricicloni|plastic free|economia circolare|frazione organica",
    "impianti": r"\bdiscaric|inceneritor|termovalorizzator|biodigestor|digestore|\btmb\b|impianto (?:di )?(?:trattamento|compostaggio|rifiuti|selezione)",
    "centri": r"centr[oi] (?:comunale |comunali |unico )?(?:di |del )(?:raccolta|riuso)|isol[ae] ecologic|ecocentr|ecoisol|ecopiazzol",
    "tari": r"\btari\b|tassa (?:sui )?rifiuti|tariffa puntuale|\btarip\b|\barera\b",
    "abbandoni": r"abbandon\w*(?: \w+){0,3} rifiuti|rifiuti(?: \w+){0,3} abbandonat|fototrappol|discaric\w+ abusiv|microdiscaric|eco-?furb|traffico(?: \w+){0,2} (?:di )?rifiuti|sversament",
    "decoro": r"spazzament|pulizia (?:del|dell|delle|dei|di|strad)\w*[' ]?\s?(?:strad|spiagg|caditoie|arenil|città|centro)|caditoie|sfalcio|taglio (?:dell['’ ]\s?)?erba|derattizz|disinfestaz|giornata ecologica|decoro urbano",
}
TEMI_CON_RIFIUTI = {  # contano solo se la notizia parla anche di rifiuti
    "gare": r"\bappalt|\bgar[ae]\b|\bband[oi]\b|affidament|aggiudic|\bproroga|ricorso|\btar\b(?! i)|\banac\b|capitolato|\bin house\b|gestore|manifestazione d['’i] ?interesse",
    "lavoro": r"scioper|stipend|sindacat|\bcgil\b|\bcisl\b|\buil\b|\bugl\b|clausola sociale|licenziament|lavorator|assunzion",
}
TEMI_AMMINISTRAZIONE = {
    "ordinanze": r"\bordinanz",
    "amministrazione": r"\bsindac(?:o|a|i|he)\b|\bgiunta\b|consigli[oe]r?[ei]? comunal|\bassessor|commissari[oa] prefettizi|bilancio comunale|amministrazione comunale|\bmunicipio\b",
    "elezioni": r"\belezion|\bcomunali 20\d\d|candidat\w+ (?:a |alla carica di )?sindac|ballottaggi|\bregionali 20\d\d|\bliste civiche|alle urne",
}
RX = {k: re.compile(v, re.I) for k, v in {**TEMI_SEMPRE, **TEMI_CON_RIFIUTI, **TEMI_AMMINISTRAZIONE}.items()}
RX_RIFIUTI = re.compile("|".join(TEMI_SEMPRE[k] for k in TEMI_SEMPRE if k != "decoro"), re.I)
RX_CRITICO = re.compile(r"disserviz|protest|emergenz|sequestr|incendi|\brogo\b|denunc|\bmult[ae]\b|sanzion|scioper|degrad|indagin|indagat|\bcaos\b|revoc|risoluzione del contratto|penal[ei]\b|interdittiv|lament|segnalazion|mancat[ao]|stato di agitazione|abbandonat|discaric\w+ abusiv", re.I)
RX_OPPORTUNITA = re.compile(r"\bband[oi]\b|\bgar[ae]\b|\bappalt|affidament|aggiudic|\bproroga|manifestazione d['’i] ?interesse|\bpnrr\b|finanziament|contribut|capitolato", re.I)

Q_RIFIUTI = '(rifiuti OR "raccolta differenziata" OR "igiene urbana" OR TARI OR ecocentro OR "isola ecologica" OR "centro di raccolta" OR discarica OR "porta a porta")'
Q_GRUPPO = '(rifiuti OR TARI OR "raccolta differenziata" OR discarica)'
Q_COMUNE = '(appalto OR ordinanza OR sindaco OR giunta OR "consiglio comunale" OR elezioni)'
Q_AREE = [
    'rifiuti (raccolta OR differenziata OR discarica OR impianto)',
    '("igiene urbana" OR rifiuti) (gara OR bando OR appalto OR affidamento OR proroga)',
    '(TARI OR "centro di raccolta" OR ecocentro OR "isola ecologica" OR "tariffa puntuale")',
    'rifiuti (abbandono OR sequestro OR sciopero OR disservizi OR ordinanza)',
]
Q_ELEZIONI = '("elezioni comunali" OR "elezioni regionali" OR "commissario prefettizio")'

GEO_B64 = """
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
"""
GEO = json.loads(zlib.decompress(base64.b64decode("".join(GEO_B64.split()))))
LUOGHI = {c[0]: {"prov": c[1], "reg": c[2]} for c in GEO["c"]}
COMUNI_INIZIALI = sorted(set(PRINCIPALI_INIZIALI) | {c for c, l in LUOGHI.items() if l["prov"] in PROVINCE_INTERE})


def adesso():
    return int(time.time())


def normalizza(testo):
    testo = unicodedata.normalize("NFKD", testo or "").encode("ascii", "ignore").decode().lower()
    return " ".join(re.findall(r"[a-z0-9]+", testo))


def ripulisci(testo):
    testo = html.unescape(testo or "")
    testo = re.sub(r"(?is)<(script|style).*?</\1>", " ", testo)
    testo = html.unescape(re.sub(r"<[^>]+>", " ", testo))
    return " ".join(testo.split())


# ---------------------------------------------------------------- riconoscimento

def rx_nome(nome):
    return re.escape(nome).replace("'", "['’`]\\s?").replace("\\ ", "\\s+")


class Classificatore:
    """Riconosce comuni, temi e segnali leggendo titolo e descrizione."""

    def __init__(self, comuni, parole, principali=()):
        self.seguiti = [c for c in comuni if c in LUOGHI]
        self.insieme, self.principali = set(self.seguiti), set(principali)
        self.modelli = {}  # prima parola del nome -> modelli: evita di provare centinaia di nomi per notizia
        for c in self.seguiti:
            for nome in [c] + ALIAS.get(c, []):
                no = NON_SEGUITO.get(nome)
                rx = re.compile(r"(?<!\bprovincia )(?<!\bProvincia )(?<!provincia di )(?<!Provincia di )(?<![\w'’-])" + rx_nome(nome) + r"(?![\w-])" + (rf"(?!\s+(?:{no}))" if no else ""),
                                re.I if " " in nome else 0)
                maiusc = re.compile(r"(?<!\w)" + rx_nome(nome.upper()) + r"(?!\w)")
                # nome incerto: parola comune, cognome, oppure forma abbreviata
                incerto = nome in AMBIGUI or (nome != c and " " not in nome)
                conferma = re.compile(r"\b(?:[Cc]omune|[Ss]indac[oa]|[Cc]ittà|[Pp]aese|[Aa]mministrazione|[Mm]unicipio) (?:di|a) " + rx_nome(nome))
                if nome in PAROLE_COMUNI:
                    n = rx_nome(nome)
                    luogo = r"(?:\b(?:a|ad|di|da|per|tra|in) |^|[.:] )" + n + r"(?=\s*(?:[,:.;)]|$|\s(?:e|con|il|la|al|dal|nel)\b))|\b(?:[Cc]omune|[Ss]indac[oa]|[Cc]ittà|[Gg]iunta|[Mm]unicipio) di " + n + r"\b|\b[Aa]d? " + n + r"\b"
                    rx = re.compile(luogo)
                    maiusc = re.compile(r"(?!)")
                    incerto = True
                self.modelli.setdefault(normalizza(nome).split()[0], []).append((c, rx, maiusc, incerto, conferma))
        altri = [c for c in LUOGHI if c not in self.insieme and c not in PAROLE_COMUNI and (len(c) > 5 or c in ("Roma", "Atri"))]
        altri.sort(key=len, reverse=True)
        self.altri = re.compile(r"(?<![Pp]rovincia )\b(?:[Aa]d?|[Dd]i|[Cc]omune di|[Ss]indac[oa] di) (" + "|".join(rx_nome(c) for c in altri) + r")(?![\w-])(?! [A-Z][a-z])")
        self.per_norma = {normalizza(c): c for c in LUOGHI}
        self.parole = [(p, re.compile(r"(?<!\w)" + rx_nome(p) + r"(?!\w)", re.I)) for p in parole if p.strip()]
        self.omonimi = {}
        for c in self.seguiti:
            for nome in [c] + ALIAS.get(c, []):
                if nome in NON_SEGUITO:
                    self.omonimi[c] = re.compile(r"(?<!\w)" + rx_nome(nome) + r"\s+(?:" + NON_SEGUITO[nome] + r")")
        self.aree = {n: re.compile(r"(?<!\w)" + rx_nome(n) + r"(?!\w)") for n in list(PROVINCE) + REGIONI}
        self.aggettivi = {
            "Abruzzo": re.compile(r"abruzzes|teraman|pescares|chietin|teatin|aquilan|peligna", re.I),
            "Molise": re.compile(r"\bmolisan", re.I), "Umbria": re.compile(r"\bumbr[oiae]\b|\bternan", re.I), "Lazio": re.compile(r"\blazial|sabina|\btuscia|\broman[oaie]\b", re.I)}

    def comuni_in(self, testo, regioni):
        trovati, parole = [], dict.fromkeys(normalizza(testo).split())
        for c, rx, maiusc, incerto, conferma in (m for p in parole for m in self.modelli.get(p, ())):
            if c in trovati or not (rx.search(testo) or maiusc.search(testo)):
                continue
            if incerto and LUOGHI[c]["reg"] not in regioni and not conferma.search(testo):
                continue
            trovati.append(c)
        return trovati

    def __call__(self, a):
        titolo, descr = a["titolo"], a["descr"] or ""
        testo = titolo + ". " + descr
        # Ricerche fatte per comune, provincia o regione: indicano la zona, con meno certezza del testo.
        cercati = [c for c in json.loads(a["q_comuni"] or "[]") if c in self.insieme]
        q_reg = set(json.loads(a["q_aree"] or "[]"))
        di_gruppo = "?" in q_reg
        q_reg.discard("?")
        altrove = {c for c in cercati if c in self.omonimi and self.omonimi[c].search(testo)}
        if altrove:  # es. Castelli Romani, Francavilla Fontana: trovati per omonimia
            cercati = [c for c in cercati if c not in altrove]
            q_reg = q_reg if cercati else set()
        regioni = {r for r in REGIONI if self.aree[r].search(testo) or self.aggettivi[r].search(testo)}
        regioni |= {PROVINCE[p] for p in PROVINCE if self.aree[p].search(testo)}
        contesto = regioni | q_reg
        nel_titolo = self.comuni_in(titolo, contesto)
        nel_testo = [c for c in self.comuni_in(descr, contesto) if c not in nel_titolo]
        for m in self.altri.finditer(testo):
            c = self.per_norma.get(normalizza(m.group(1)))
            if c and LUOGHI[c]["reg"] in contesto and c not in nel_titolo + nel_testo:
                (nel_titolo if m.start() < len(titolo) else nel_testo).append(c)
        if nel_titolo:  # nel testo il capoluogo di solito indica solo la provincia
            nel_testo = [c for c in nel_testo if c not in PROVINCE]
        certi = nel_titolo + nel_testo
        probabili = [c for c in cercati if c not in certi] if not certi else []

        temi = [k for k in TEMI_SEMPRE if RX[k].search(testo)]
        rifiuti_titolo = bool(RX_RIFIUTI.search(titolo))
        rifiuti = bool(RX_RIFIUTI.search(testo))
        if rifiuti:
            temi += [k for k in TEMI_CON_RIFIUTI if RX[k].search(testo)]
        temi += [k for k in TEMI_AMMINISTRAZIONE if RX[k].search(testo)]
        parole = [p for p, rx in self.parole if rx.search(testo)]
        locale = bool(certi or probabili or regioni or q_reg)
        servizio = rifiuti or "decoro" in temi

        punti = 0
        punti += 40 if nel_titolo else 22 if nel_testo else 12 if probabili else 6 if regioni or q_reg else 0
        punti += 38 if rifiuti_titolo else 24 if rifiuti else 16 if "decoro" in temi else 0
        if not servizio:
            punti += 14 if temi else 0
            punti += 6 if a["q_rifiuti"] else 0
        punti += 8 if {"gare", "impianti", "centri", "tari"} & set(temi) else 0
        punti += 40 if parole else 0
        if any(c in self.principali for c in certi):
            punti += 8
        if di_gruppo and not locale and not parole:
            punti = min(punti, 28)  # ricerca su piu' comuni e nessun luogo nel testo: resta tra le poco pertinenti
        # tenere: riguarda la zona o il settore. Il resto della cronaca non entra in archivio.
        # Di sindaci e giunte si tiene traccia solo nei comuni principali; ordinanze ed elezioni ovunque.
        seguiti = {c for c in certi + probabili if c in self.insieme}
        tenere = bool(parole or servizio or (temi and seguiti & self.principali) or ("ordinanze" in temi and seguiti - {"Roma"})
                      or ("elezioni" in temi and locale) or (a["q_rifiuti"] and probabili))
        ordine = list(TEMI)
        specifici = [t for t in ordine if t in temi and t != "raccolta"]
        priorita = ["gare", "abbandoni", "centri", "tari", "impianti", "lavoro", "ordinanze", "differenziata",
                    "decoro", "raccolta", "elezioni", "amministrazione"]
        principale = next((t for t in priorita if t in temi), "raccolta" if a["q_rifiuti"] else "amministrazione")
        province = sorted({LUOGHI[c]["prov"] for c in certi or probabili} | {p for p in PROVINCE if p != "Roma" and self.aree[p].search(testo)})
        return {
            "tenere": tenere, "comuni": certi, "probabili": probabili, "province": province,
            "regioni": sorted({LUOGHI[c]["reg"] for c in certi or probabili} or regioni or q_reg),
            "temi": specifici + (["raccolta"] if "raccolta" in temi else []) or [principale],
            "tema": principale, "parole": parole, "punti": min(100, punti),
            "critico": bool(servizio and RX_CRITICO.search(testo)),
            "opportunita": bool(rifiuti and RX_OPPORTUNITA.search(testo)),
        }


# ---------------------------------------------------------------- archivio

class Archivio:
    def __init__(self, percorso):
        percorso.parent.mkdir(parents=True, exist_ok=True)
        self.lock = threading.RLock()
        self.db = sqlite3.connect(percorso, check_same_thread=False, timeout=30)
        self.db.row_factory = sqlite3.Row
        self.db.executescript("""
            PRAGMA journal_mode=WAL;
            CREATE TABLE IF NOT EXISTS articoli(
                id TEXT PRIMARY KEY, titolo TEXT, link TEXT, fonte TEXT, descr TEXT,
                data INTEGER, visto INTEGER, chiave TEXT, gruppo TEXT, origini TEXT,
                q_comuni TEXT, q_aree TEXT, q_rifiuti INTEGER, tag TEXT, tenere INTEGER,
                letto INTEGER DEFAULT 0, salvato INTEGER DEFAULT 0, nascosto INTEGER DEFAULT 0);
            CREATE INDEX IF NOT EXISTS i_data ON articoli(data);
            CREATE INDEX IF NOT EXISTS i_chiave ON articoli(chiave);
            CREATE TABLE IF NOT EXISTS opzioni(nome TEXT PRIMARY KEY, valore TEXT);
        """)
        if "avvisato" not in {r["name"] for r in self.db.execute("PRAGMA table_info(articoli)")}:
            self.db.execute("ALTER TABLE articoli ADD COLUMN avvisato INTEGER DEFAULT 0")
        if self.leggi("elenco", 1) < 2:  # chi arriva dalla 8.0 conserva le proprie scelte e riceve i nuovi comuni
            prima, fonti = self.leggi("comuni"), self.leggi("fonti")
            if prima is not None:
                self.scrivi("principali", prima[:MASSIMO_PRINCIPALI])
                self.scrivi("comuni", sorted(set(prima) | set(COMUNI_INIZIALI)))
            if fonti is not None:
                noti = {f["url"] for f in fonti}
                nuove = ("ANSA Umbria", "ZonaLocale", "Terre Marsicane", "h24notizie", "FrosinoneToday", "TerniToday")
                self.scrivi("fonti", fonti + [f for f in FONTI_INIZIALI if f["nome"] in nuove and f["url"] not in noti])
            self.scrivi("elenco", 2)
            self.riclassifica()
        self.rifai_classificatore()

    def leggi(self, nome, base=None):
        with self.lock:
            r = self.db.execute("SELECT valore FROM opzioni WHERE nome=?", (nome,)).fetchone()
        return json.loads(r[0]) if r else base

    def scrivi(self, nome, valore):
        with self.lock, self.db:
            self.db.execute("INSERT OR REPLACE INTO opzioni VALUES(?,?)", (nome, json.dumps(valore, ensure_ascii=False)))

    @property
    def comuni(self):
        return self.leggi("comuni", COMUNI_INIZIALI)

    @property
    def principali(self):
        seguiti = set(self.comuni)
        return [c for c in self.leggi("principali", PRINCIPALI_INIZIALI) if c in seguiti]

    @property
    def parole(self):
        return self.leggi("parole", PAROLE_INIZIALI)

    @property
    def fonti(self):
        return self.leggi("fonti", FONTI_INIZIALI)

    def rifai_classificatore(self):
        self.classifica = Classificatore(self.comuni, self.parole, self.principali)
        self.indice = None

    def riclassifica(self):
        with self.lock, self.db:
            self.rifai_classificatore()
            righe = self.db.execute("SELECT * FROM articoli").fetchall()
            for r in righe:
                t = self.classifica(r)
                self.db.execute("UPDATE articoli SET tag=?, tenere=? WHERE id=?",
                                (json.dumps(t, ensure_ascii=False), int(t["tenere"]), r["id"]))

    def aggiungi(self, voci, origine, q_comuni=(), q_aree=(), q_rifiuti=False):
        """Inserisce le notizie e restituisce quante sono davvero nuove e pertinenti."""
        nuove = 0
        with self.lock, self.db:
            for v in voci:
                chiave = normalizza(v["titolo"])
                if len(chiave) < 8:
                    continue
                ident = hashlib.sha1(v["link"].encode()).hexdigest()[:16]
                gia = self.db.execute("SELECT * FROM articoli WHERE id=? OR (chiave=? AND lower(fonte)=? AND abs(data-?)<864000)",
                                      (ident, chiave, v["fonte"].lower(), v["data"])).fetchone()
                if gia:  # stessa notizia trovata con un'altra ricerca: si uniscono gli indizi
                    a = dict(gia)
                    unisci = lambda campo, nuovi: json.dumps(sorted(set(json.loads(a[campo] or "[]")) | set(nuovi)), ensure_ascii=False)
                    a.update(origini=unisci("origini", [origine]), q_comuni=unisci("q_comuni", q_comuni), q_aree=unisci("q_aree", q_aree),
                             q_rifiuti=int(a["q_rifiuti"] or q_rifiuti))
                    if len(v["descr"]) > len(a["descr"] or ""):
                        a["descr"] = v["descr"]
                    if "news.google." in a["link"] and "news.google." not in v["link"]:
                        a["link"] = v["link"]
                else:
                    a = {"id": ident, "titolo": v["titolo"], "link": v["link"], "fonte": v["fonte"], "descr": v["descr"],
                         "data": v["data"], "visto": adesso(), "chiave": chiave, "gruppo": ident,
                         "origini": json.dumps([origine]), "q_comuni": json.dumps(list(q_comuni), ensure_ascii=False),
                         "q_aree": json.dumps(list(q_aree)), "q_rifiuti": int(q_rifiuti), "letto": 0, "salvato": 0, "nascosto": 0}
                t = self.classifica(a)
                a["tag"], a["tenere"] = json.dumps(t, ensure_ascii=False), int(t["tenere"])
                if not gia and not t["tenere"]:
                    continue
                if not gia:
                    nuove += 1
                    luoghi = set(t["comuni"] or t["probabili"])
                    a["gruppo"] = self.trova_gruppo(chiave, v["data"], luoghi) or ident
                    self.indicizza(chiave, v["data"], a["gruppo"], luoghi)
                self.db.execute(f"INSERT OR REPLACE INTO articoli({','.join(a)}) VALUES({','.join('?' * len(a))})", list(a.values()))
        return nuove

    def indicizza(self, chiave, data, gruppo, luoghi):
        parole = frozenset(p for p in chiave.split() if len(p) > 3)
        n = len(self.titoli)
        self.titoli.append((parole, data, gruppo))
        for p in parole:
            self.indice.setdefault(p, []).append(n)
        self.luoghi.setdefault(gruppo, set()).update(luoghi)

    def trova_gruppo(self, chiave, data, comuni):
        """Lo stesso fatto raccontato da piu' testate finisce in un solo gruppo."""
        if self.indice is None:
            self.indice, self.titoli, self.luoghi = {}, [], {}
            for r in self.db.execute("SELECT chiave, data, gruppo, tag FROM articoli WHERE tenere=1"):
                t = json.loads(r["tag"])
                self.indicizza(r["chiave"], r["data"], r["gruppo"], t["comuni"] or t["probabili"])
        parole = {p for p in chiave.split() if len(p) > 3}
        if len(parole) < 4:
            return None
        comuni_con = Counter(n for p in parole for n in self.indice.get(p, ()))
        gruppi = {}
        for n, uguali in comuni_con.items():
            altre, quando, gruppo = self.titoli[n]
            simile = uguali / len(parole | altre) if uguali >= 3 else 0
            if simile >= 0.6 and abs(quando - data) <= 259200:
                gruppi[gruppo] = max(simile, gruppi.get(gruppo, 0))
        for g in sorted(gruppi, key=gruppi.get, reverse=True):
            # titoli simili ma comuni diversi sono fatti distinti
            if not comuni or not self.luoghi[g] or comuni & self.luoghi[g]:
                return g
        return None

    def elenco(self, giorni):
        with self.lock:
            righe = self.db.execute(
                "SELECT * FROM articoli WHERE tenere=1 AND (data>=? OR salvato=1) ORDER BY data DESC LIMIT 12000",
                (adesso() - giorni * 86400,)).fetchall()
        esito = []
        for r in righe:
            t = json.loads(r["tag"])
            esito.append({"id": r["id"], "t": r["titolo"], "l": r["link"], "f": r["fonte"], "d": r["data"], "v": r["visto"],
                          "x": (r["descr"] or "")[:260], "g": r["gruppo"], "c": t["comuni"], "pb": t["probabili"], "pr": t["province"],
                          "r": t["regioni"], "m": t["temi"], "k": t["tema"], "w": t["parole"], "p": t["punti"], "cr": t["critico"],
                          "op": t["opportunita"], "le": r["letto"], "sa": r["salvato"], "na": r["nascosto"]})
        return esito


# ---------------------------------------------------------------- lettura delle fonti

class Limitato(Exception):
    pass


def scarica(url, tempo=15):
    if urllib.parse.urlsplit(url).scheme not in ("http", "https"):
        raise ValueError("indirizzo non valido")
    richiesta = urllib.request.Request(url, headers={
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/130.0 Safari/537.36",
        "Accept": "application/rss+xml, application/xml, text/xml, */*;q=0.5", "Accept-Language": "it-IT,it;q=0.9", "Accept-Encoding": "gzip"})
    try:
        with urllib.request.urlopen(richiesta, timeout=tempo) as r:
            dati = r.read(8_000_000)
            if r.headers.get("Content-Encoding") == "gzip":
                dati = zlib.decompressobj(31).decompress(dati, 30_000_000)
            return dati
    except urllib.error.HTTPError as e:
        if e.code in (429, 503):
            raise Limitato(f"il sito chiede di rallentare ({e.code})")
        raise RuntimeError({403: "accesso rifiutato dal sito (403)", 404: "feed non trovato (404)"}.get(e.code, f"errore del sito ({e.code})"))
    except urllib.error.URLError as e:
        raise RuntimeError(f"sito non raggiungibile ({e.reason})")
    except TimeoutError:
        raise RuntimeError("il sito non ha risposto in tempo")


def data_epoca(testo):
    if not testo:
        return None
    try:
        d = parsedate_to_datetime(testo.strip())
    except (TypeError, ValueError, IndexError):
        try:
            d = datetime.fromisoformat(testo.strip().replace("Z", "+00:00"))
        except ValueError:
            return None
    if d.tzinfo is None:
        d = d.replace(tzinfo=timezone.utc)
    try:
        return int(d.timestamp())
    except (ValueError, OverflowError, OSError):
        return None


def leggi_feed(dati, fonte=None):
    """Legge RSS o Atom, anche con piccoli difetti di formato."""
    inizio = dati.find(b"<")
    dati = dati[max(0, inizio):]
    if b"<rss" not in dati[:3000] and b"<feed" not in dati[:3000] and b"<rdf:RDF" not in dati[:3000]:
        raise RuntimeError("la risposta non è un feed RSS")
    try:
        radice = ET.fromstring(dati)
    except ET.ParseError:
        testo = dati.decode("utf-8", "replace")
        testo = re.sub(r"^<\?xml[^>]*\?>", "", testo)
        testo = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "", testo)
        testo = re.sub(r"&(?!(?:amp|lt|gt|quot|apos|#\d+|#x[0-9a-fA-F]+);)", "&amp;", testo)
        try:
            radice = ET.fromstring(testo)
        except ET.ParseError:
            raise RuntimeError("feed scritto male, impossibile leggerlo")
    voci, locale = [], lambda e: e.tag.rsplit("}", 1)[-1].lower()
    for el in radice.iter():
        if locale(el) not in ("item", "entry"):
            continue
        campi, fonte_voce = {}, None
        for f in el:
            n = locale(f)
            if n == "link" and f.get("href"):
                if f.get("rel", "alternate") == "alternate":
                    campi.setdefault("link", f.get("href"))
            elif n == "source":
                fonte_voce = ripulisci("".join(f.itertext()))
            else:
                campi.setdefault(n, "".join(f.itertext()))
        titolo, link = ripulisci(campi.get("title")), (campi.get("link") or "").strip()
        if "apiclick" in link:  # Bing: si prende l'indirizzo vero della testata
            link = urllib.parse.parse_qs(urllib.parse.urlsplit(link).query).get("url", [link])[0]
        if not titolo or urllib.parse.urlsplit(link).scheme not in ("http", "https"):
            continue
        nome = fonte or fonte_voce or urllib.parse.urlsplit(link).netloc.removeprefix("www.")
        if fonte_voce and titolo.endswith(" - " + fonte_voce):
            titolo = titolo[: -len(fonte_voce) - 3].strip()
        descr = ripulisci(campi.get("description") or campi.get("summary") or "")
        corpo = ripulisci(campi.get("encoded") or campi.get("content") or "")
        if normalizza(descr).startswith(normalizza(titolo)[:60]) and len(descr) < len(titolo) + 60:
            descr = ""
        data = data_epoca(campi.get("pubdate") or campi.get("published") or campi.get("updated") or campi.get("date"))
        voci.append({"titolo": titolo, "link": link, "fonte": nome, "descr": (descr if len(descr) > 80 else (descr + " " + corpo).strip())[:900],
                     "data": min(data or adesso(), adesso())})
    return voci


class Aggiornamento:
    """Un giro completo di ricerche, in secondo piano."""

    def __init__(self, archivio, giorni):
        self.a, self.giorni = archivio, giorni
        self.fermare = threading.Event()
        self.lock = threading.Lock()
        self.fatte = self.totale = self.nuove = self.lette = 0
        self.attivo, self.adesso = True, "Preparo le ricerche"
        self.inizio, self.fine = adesso(), None
        self.esiti = {}
        self.pausa_google = 0

    def piano(self):
        lavori, principali = [], self.a.principali
        for f in self.a.fonti:
            if not f.get("spenta"):
                lavori.append(("feed", f, None))
                if f.get("wp"):
                    lavori.append(("archivio", f, None))
        motori = self.a.leggi("motori", {"google": True, "bing": True})
        ricerche = []
        for p in self.a.parole:
            ricerche.append((f"“{p}”", f'"{p}"', [], [], False, True))
        for c in principali:
            luogo = LUOGHI[c]
            nome = f'"{c}"' + (f' "{luogo["prov"]}"' if c in AMBIGUI | PAROLE_COMUNI else "")
            ricerche.append((c, f"{nome} {Q_RIFIUTI}", [c], [luogo["reg"]], True, True))
            ricerche.append((c, f"{nome} {Q_COMUNE}", [c], [luogo["reg"]], False, False))
        for nome, gruppo in self.gruppi(set(self.a.comuni) - set(principali)):
            ricerche.append((nome, "(" + " OR ".join(gruppo) + ") " + Q_GRUPPO, [], ["?"], True, False))
        for r in REGIONI_CERCATE:
            for q in Q_AREE + [Q_ELEZIONI]:
                ricerche.append((r, f"{r} {q}", [], [r], q != Q_ELEZIONI, q == Q_AREE[1]))
        for p, r in PROVINCE.items():
            for q in Q_AREE:
                ricerche.append((p, f'"{p}" {q}', [], [r], True, q == Q_AREE[0]))
        for r in ricerche:
            if motori.get("google", True):
                lavori.append(("google", r, None))
            if motori.get("bing", True) and r[5]:
                lavori.append(("bing", r, None))
        return lavori

    @staticmethod
    def gruppi(comuni):
        """Riunisce i comuni della stessa provincia senza superare la lunghezza accettata da Google."""
        per_provincia = {}
        for c in sorted(comuni):
            if c in LUOGHI:
                per_provincia.setdefault(LUOGHI[c]["prov"], []).append(c)
        for provincia, elenco in per_provincia.items():
            gruppo, parole = [], 0
            for c in elenco:
                voce = f'"comune di {c}"' if c in PAROLE_COMUNI | AMBIGUI else f'"{c}"'
                n = len(voce.split())
                if gruppo and (parole + n > 20 or len(gruppo) == 8):
                    yield f"comuni in provincia di {provincia}", gruppo
                    gruppo, parole = [], 0
                gruppo.append(voce)
                parole += n
            if gruppo:
                yield f"comuni in provincia di {provincia}", gruppo

    def esito(self, nome, numero=0, errore=None):
        with self.lock:
            e = self.esiti.setdefault(nome, {"ok": 0, "ko": 0, "n": 0, "errore": None, "quando": adesso()})
            e["n"] += numero
            e["ko" if errore else "ok"] += 1
            e["errore"] = errore or e["errore"]

    def attendi_google(self):
        while not self.fermare.is_set():
            resto = self.pausa_google - time.time()
            if resto <= 0:
                return
            self.fermare.wait(min(resto, 1))

    def google(self, query, quando):
        url = GOOGLE + "?" + urllib.parse.urlencode({"q": f"{query} {quando}", "hl": "it", "gl": "IT", "ceid": "IT:it"})
        for tentativo in range(3):
            self.attendi_google()
            if self.fermare.is_set():
                return []
            try:
                return leggi_feed(scarica(url))
            except Limitato:
                if tentativo == 2:
                    raise
                self.pausa_google = time.time() + 15 * (tentativo + 1)

    def google_completo(self, query):
        """Google restituisce al massimo 100 notizie: se il limite e' raggiunto si divide il periodo a meta'."""
        voci = self.google(query, f"when:{self.giorni}d")
        if len(voci) < 95 or self.giorni < 4:
            return voci
        oggi = datetime.now().date() + timedelta(days=1)
        coda = [(oggi - timedelta(days=self.giorni + 1), oggi, 0)]
        while coda and not self.fermare.is_set():
            da, a, livello = coda.pop()
            mezzo = da + (a - da) / 2
            for x, y in ((da, mezzo), (mezzo, a)):
                if (y - x).days < 1:
                    continue
                parte = self.google(query, f"after:{x} before:{y + timedelta(days=1)}")
                voci += parte
                if len(parte) >= 95 and livello < 2 and (y - x).days > 2:
                    coda.append((x, y, livello + 1))
        return voci

    def esegui(self, lavoro):
        tipo, dati, _ = lavoro
        limite = adesso() - self.giorni * 86400 - 43200
        if self.fermare.is_set():
            return
        nome = {"google": "Google News", "bing": "Bing News"}.get(tipo) or dati["nome"]
        try:
            if tipo in ("feed", "archivio"):
                url = dati["url"]
                if tipo == "archivio":
                    url += ("&" if "?" in url else "?") + "s=rifiuti"
                voci = leggi_feed(scarica(url), dati["nome"])
                self.adesso, argomenti = dati["nome"], {}
            else:
                etichetta, query, comuni, aree, rifiuti, _ = dati
                if tipo == "google":
                    voci = self.google_completo(query)
                else:
                    corta = re.sub(r"\(.*", "rifiuti", query) if rifiuti else query
                    voci = leggi_feed(scarica(BING + "?" + urllib.parse.urlencode(
                        {"q": corta, "format": "rss", "setlang": "it", "cc": "IT", "qft": 'sortbydate="1"'})))
                self.adesso = f"{nome}: {etichetta}"
                argomenti = {"q_comuni": comuni, "q_aree": aree, "q_rifiuti": rifiuti}
            voci = [v for v in voci if v["data"] >= limite]
            nuove = self.a.aggiungi(voci, nome, **argomenti)
            with self.lock:
                self.nuove += nuove
                self.lette += len(voci)
            self.esito(nome, len(voci))
        except Exception as e:
            if tipo != "archivio":  # la ricerca interna al sito e' un di piu': se manca non e' un guasto
                self.esito(nome, errore=str(e) or type(e).__name__)
        finally:
            with self.lock:
                self.fatte += 1

    def run(self):
        try:
            lavori = self.piano()
            self.totale = len(lavori)
            with ThreadPoolExecutor(6) as ex:
                for f in as_completed([ex.submit(self.esegui, l) for l in lavori]):
                    f.result()
            stato = self.a.leggi("esiti", {})
            stato.update(self.esiti)
            self.a.scrivi("esiti", stato)
            if not self.fermare.is_set():
                self.a.scrivi("ultimo", {"inizio": self.inizio, "fine": adesso(), "nuove": self.nuove, "giorni": self.giorni})
        except Exception as e:
            self.esito("Programma", errore=str(e))
        finally:
            self.fine, self.attivo = adesso(), False

    def stato(self):
        errori = {n: e["errore"] for n, e in list(self.esiti.items()) if e["errore"]}
        return {"attivo": self.attivo, "fatte": self.fatte, "totale": self.totale, "nuove": self.nuove, "lette": self.lette,
                "adesso": self.adesso, "fermato": self.fermare.is_set(), "errori": errori, "inizio": self.inizio}


# ---------------------------------------------------------------- avvisi sul telefono

AVVISI_BASE = {"canale": "no", "telefono": "", "chiave": "", "token": "", "chat": "", "nome": "", "critiche": True, "gare": True,
               "parole": True, "tutte": False, "dove": "principali", "notte": True, "da": 0}


def chiama(url, dati=None):
    """Chiamata ai servizi di messaggistica. Gli errori non riportano mai l'indirizzo, che contiene la chiave."""
    corpo = urllib.parse.urlencode(dati).encode() if dati is not None else None
    try:
        with urllib.request.urlopen(urllib.request.Request(url, corpo, {"User-Agent": "OsservatorioRifiuti"}), timeout=30) as r:
            return r.read(2_000_000).decode("utf-8", "replace")
    except urllib.error.HTTPError as e:
        testo = e.read(5000).decode("utf-8", "replace")
        try:
            testo = json.loads(testo).get("description", "")
        except (ValueError, AttributeError):
            testo = ripulisci(testo)
        raise RuntimeError(f"il servizio ha risposto con un errore ({e.code}) {testo[:160]}".strip())
    except (urllib.error.URLError, TimeoutError, OSError):
        raise RuntimeError("servizio di messaggistica non raggiungibile")


class Avvisi:
    def __init__(self, archivio):
        self.a, self.lock, self.riprova = archivio, threading.Lock(), 0

    @property
    def scelte(self):
        return {**AVVISI_BASE, **self.a.leggi("avvisi", {})}

    def pubbliche(self):
        """Le scelte per la pagina, senza le chiavi."""
        s = self.scelte
        return {**{k: v for k, v in s.items() if k not in ("chiave", "token", "chat")}, "ha_chiave": bool(s["chiave"]),
                "ha_token": bool(s["token"]), "collegato": bool(s["chat"]), "esito": self.a.leggi("avvisi_esito")}

    def imposta(self, d):
        s = self.scelte
        prima = s["canale"]
        if d.get("canale") in ("no", "whatsapp", "telegram"):
            s["canale"] = d["canale"]
        for k in ("critiche", "gare", "parole", "tutte", "notte"):
            if k in d:
                s[k] = bool(d[k])
        if d.get("dove") in ("principali", "tutti"):
            s["dove"] = d["dove"]
        if d.get("telefono"):
            n = re.sub(r"[^\d+]", "", str(d["telefono"]))
            n = "+" + n[2:] if n.startswith("00") else n if n.startswith("+") else "+39" + n
            if not re.fullmatch(r"\+\d{9,15}", n):
                raise ValueError("il numero di telefono non sembra corretto")
            s["telefono"] = n
        if d.get("chiave"):
            s["chiave"] = str(d["chiave"]).strip()[:60]
        if d.get("token"):
            t = str(d["token"]).strip()
            if not re.fullmatch(r"\d+:[\w-]{20,}", t):
                raise ValueError("il codice del bot non è completo: copialo per intero da BotFather")
            if t != s["token"]:
                s.update(token=t, chat="", nome="")
        if s["canale"] != "no" and s["canale"] != prima:
            s["da"] = adesso()  # si avvisa solo di cio' che arriva da ora in poi
        self.a.scrivi("avvisi", s)
        self.riprova = 0

    def pronto(self, s):
        return bool(s["telefono"] and s["chiave"]) if s["canale"] == "whatsapp" else bool(s["token"] and s["chat"]) if s["canale"] == "telegram" else False

    def collega_telegram(self):
        """Trova la chat di chi ha appena scritto al bot."""
        s = self.scelte
        if not s["token"]:
            raise RuntimeError("inserisci prima il codice del bot")
        for u in reversed(json.loads(chiama(f"{TELEGRAM}/bot{s['token']}/getUpdates")).get("result", [])):
            chat = (u.get("message") or {}).get("chat") or {}
            if chat.get("type") == "private":
                s.update(chat=str(chat["id"]), nome=" ".join(filter(None, [chat.get("first_name"), chat.get("last_name")]))[:60])
                self.a.scrivi("avvisi", s)
                return
        raise RuntimeError("il bot non ha ancora ricevuto messaggi: aprilo in Telegram, premi Avvia, scrivi ciao e riprova")

    def spedisci(self, s, testo):
        if s["canale"] == "whatsapp":
            r = ripulisci(chiama(WHATSAPP + "?" + urllib.parse.urlencode({"phone": s["telefono"], "text": testo, "apikey": s["chiave"]})))
            if re.search(r"^\s*error\b|api ?key\s+(is\s+)?(invalid|incorrect|wrong)|not allowed", r, re.I):
                raise RuntimeError("CallMeBot non ha accettato il messaggio: controlla numero e chiave")
        else:
            chiama(f"{TELEGRAM}/bot{s['token']}/sendMessage", {"chat_id": s["chat"], "text": testo, "parse_mode": "HTML", "disable_web_page_preview": "true"})

    def prova(self):
        s = self.scelte
        if not self.pronto(s):
            raise RuntimeError("completa prima i dati richiesti")
        self.spedisci(s, "Osservatorio Rifiuti: gli avvisi funzionano.")
        self.a.scrivi("avvisi_esito", {"quando": adesso(), "testo": "Messaggio di prova inviato", "ok": True})

    def da_inviare(self, s):
        principali, scelte, gruppi = set(self.a.principali), [], set()
        with self.a.lock:
            righe = self.a.db.execute("""SELECT * FROM articoli WHERE tenere=1 AND avvisato=0 AND nascosto=0 AND visto>=? AND data>=?
                AND gruppo NOT IN (SELECT gruppo FROM articoli WHERE avvisato=1) ORDER BY data DESC""", (s["da"], adesso() - 3 * 86400)).fetchall()
        for r in righe:
            t = json.loads(r["tag"])
            luoghi = t["comuni"] or t["probabili"]
            zona = s["dove"] == "tutti" or bool(principali & set(luoghi))
            interessa = zona and t["punti"] >= 50 and (s["tutte"] or (s["critiche"] and t["critico"]) or (s["gare"] and t["opportunita"]))
            if (interessa or (s["parole"] and t["parole"])) and r["gruppo"] not in gruppi:
                gruppi.add(r["gruppo"])
                scelte.append((r, t, luoghi))
        return sorted(scelte, key=lambda x: (bool(x[1]["parole"]), x[1]["punti"]), reverse=True)

    def voce(self, canale, r, t, luoghi):
        segno = "🔵" if t["parole"] else "🔴" if t["critico"] else "🟢" if t["opportunita"] else "⚪"
        luogo = ", ".join(luoghi[:3]) or ", ".join(t["province"][:2]) or "Settore"
        if canale == "telegram":
            e = html.escape
            return f'{segno} <b>{e(luogo)}</b>\n<a href="{e(r["link"], quote=True)}">{e(r["titolo"][:300])}</a>\n{e(r["fonte"])}'
        testo = f"{segno} *{luogo}*\n{r['titolo'][:220]}\n{r['fonte']}"
        return testo + ("\n" + r["link"] if len(r["link"]) <= 700 else "")

    def controlla(self):
        """Invia un riepilogo delle novita'. Se il servizio non risponde riprova dopo mezz'ora."""
        s = self.scelte
        if not self.pronto(s) or time.time() < self.riprova or (s["notte"] and not 7 <= datetime.now().hour < 22):
            return
        with self.lock:
            voci = self.da_inviare(s)
            if not voci:
                return
            blocchi, corrente, limite = [], [], 1400 if s["canale"] == "whatsapp" else 3500
            for v in voci[:20]:
                testo = self.voce(s["canale"], *v)
                if corrente and (sum(len(x[1]) for x in corrente) + len(testo) > limite or len(corrente) == 8):
                    blocchi.append(corrente)
                    corrente = []
                corrente.append((v[0]["gruppo"], testo))
            blocchi.append(corrente)
            massimo = 4
            inviate = sum(map(len, blocchi[:massimo]))
            resto = len(voci) - inviate
            try:
                for n, b in enumerate(blocchi[:massimo]):
                    if n:
                        time.sleep(float(os.environ.get("OSSERVATORIO_PAUSA", 8)))
                    righe = ([f"Osservatorio Rifiuti: {len(voci)} " + ("notizia nuova" if len(voci) == 1 else "notizie nuove")] if n == 0 else []) + [x[1] for x in b]
                    fatti = [x[0] for x in b]
                    if n == min(massimo, len(blocchi)) - 1 and resto:
                        righe.append(f"Altre {resto} nel programma.")
                        fatti += [v[0]["gruppo"] for v in voci[inviate:]]
                    self.spedisci(s, "\n\n".join(righe))
                    with self.a.lock, self.a.db:
                        self.a.db.executemany("UPDATE articoli SET avvisato=1 WHERE gruppo=?", [(g,) for g in fatti])
                self.a.scrivi("avvisi_esito", {"quando": adesso(), "testo": f"Notizie segnalate: {len(voci)}", "ok": True})
            except RuntimeError as e:
                self.riprova = time.time() + 1800
                self.a.scrivi("avvisi_esito", {"quando": adesso(), "testo": str(e), "ok": False})


# ---------------------------------------------------------------- programma

class Programma:
    def __init__(self):
        self.archivio = Archivio(CARTELLA / "archivio.db")
        self.lavoro, self.lock = None, threading.Lock()
        self.avvisi = Avvisi(self.archivio)
        self.gettone = secrets.token_urlsafe(24)

    def avvia(self, giorni):
        with self.lock:
            if self.lavoro and self.lavoro.attivo:
                return False
            self.lavoro = Aggiornamento(self.archivio, max(1, min(366, int(giorni))))
            threading.Thread(target=self.lavoro.run, daemon=True).start()
            return True

    def orologio(self):
        """Aggiornamento automatico mentre il programma resta aperto."""
        while True:
            time.sleep(float(os.environ.get("OSSERVATORIO_BATTITO", 60)))
            try:
                if not (self.lavoro and self.lavoro.attivo):
                    self.avvisi.controlla()
                ore, ultimo = self.archivio.leggi("ore_auto", 6), self.archivio.leggi("ultimo")
                recente = max((ultimo or {}).get("fine", 0), self.lavoro.inizio if self.lavoro else 0)
                if ore and ultimo and adesso() - recente > ore * 3600:
                    self.avvia(min(30, (adesso() - ultimo["fine"]) // 86400 + 2))
            except Exception:
                pass

    def stato(self):
        a = self.archivio
        return {"comuni": a.comuni, "principali": a.principali, "avvisi": self.avvisi.pubbliche(), "parole": a.parole, "fonti": a.fonti, "esiti": a.leggi("esiti", {}), "ultimo": a.leggi("ultimo"),
                "ore": a.leggi("ore_auto", 6), "motori": a.leggi("motori", {"google": True, "bing": True}),
                "lavoro": self.lavoro.stato() if self.lavoro else None, "cartella": str(CARTELLA)}

    def imposta(self, d):
        a, rifare = self.archivio, False
        if "comuni" in d:
            a.scrivi("comuni", sorted({c for c in d["comuni"] if c in LUOGHI})); rifare = True
        if "principali" in d:
            scelti = list(dict.fromkeys(c for c in d["principali"] if c in LUOGHI))
            if len(scelti) > MASSIMO_PRINCIPALI:
                raise ValueError(f"puoi avere al massimo {MASSIMO_PRINCIPALI} comuni principali")
            a.scrivi("principali", scelti); rifare = True
        if "parole" in d:
            a.scrivi("parole", list(dict.fromkeys(p.strip()[:80] for p in d["parole"] if len(p.strip()) > 2))[:40]); rifare = True
        if "fonti" in d:
            pulite = []
            for f in d["fonti"][:200]:
                u = str(f.get("url", "")).strip()
                if urllib.parse.urlsplit(u).scheme in ("http", "https") and str(f.get("nome", "")).strip():
                    pulite.append({"nome": str(f["nome"]).strip()[:60], "url": u[:500], "wp": bool(f.get("wp")), "spenta": bool(f.get("spenta"))})
            a.scrivi("fonti", pulite)
        if "avvisi" in d:
            self.avvisi.imposta(d["avvisi"])
        if "ore" in d:
            a.scrivi("ore_auto", max(0, min(48, int(d["ore"]))))
        if "motori" in d:
            a.scrivi("motori", {k: bool(d["motori"].get(k)) for k in ("google", "bing")})
        if rifare:
            a.riclassifica()

    def segna(self, d):
        campo = d.get("campo")
        if campo not in ("letto", "salvato", "nascosto"):
            raise ValueError("campo non valido")
        with self.archivio.lock, self.archivio.db:
            self.archivio.db.executemany(f"UPDATE articoli SET {campo}=? WHERE id=?", [(int(bool(d["valore"])), str(i)) for i in d["ids"]])

    def esporta_csv(self, ids):
        a, uscita = self.archivio, io.StringIO()
        w = csv.writer(uscita, delimiter=";")
        w.writerow(["Data", "Comuni", "Provincia", "Tema", "Titolo", "Testata", "Pertinenza", "Criticità", "Gara o fondi", "Salvata", "Link"])
        innocuo = lambda v: "'" + v if v[:1] in "=+-@\t\r" and v else v  # evita che Excel esegua formule
        with a.lock:
            righe = {r["id"]: r for i in ids for r in a.db.execute("SELECT * FROM articoli WHERE id=?", (str(i),))}
        for i in ids:
            r = righe.get(i)
            if r:
                t = json.loads(r["tag"])
                w.writerow([datetime.fromtimestamp(r["data"]).strftime("%d/%m/%Y %H:%M"),
                            ", ".join(t["comuni"] or [c + " (probabile)" for c in t["probabili"]]), ", ".join(t["province"]),
                            ", ".join(TEMI[k][0] for k in t["temi"]), innocuo(r["titolo"]), innocuo(r["fonte"]), t["punti"],
                            "sì" if t["critico"] else "", "sì" if t["opportunita"] else "", "sì" if r["salvato"] else "", r["link"]])
        return uscita.getvalue().encode("utf-8-sig")


PAGINA = r"""<!doctype html>
<html lang="it"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Osservatorio Rifiuti</title>
<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 32 32'%3E%3Crect width='32' height='32' rx='6' fill='%230E3B37'/%3E%3Cpath d='M8 12h16l-2 14H10z' fill='%23F2C230'/%3E%3Cpath d='M6 7h20v3H6z' fill='%23fff'/%3E%3C/svg%3E">
<style>
:root{--vetro:#0E3B37;--vetro2:#0A2D2A;--foglia:#1C7A5C;--plastica:#F2C230;--carta:#2563B0;--allarme:#B3261E;
--fondo:#E9EFED;--bianco:#fff;--testo:#142B29;--grigio:#56706C;--linea:#D3DEDB;
--titoli:Bahnschrift,"DIN Alternate","Barlow Semi Condensed","Roboto Condensed","Segoe UI",sans-serif;--corpo:"Segoe UI Variable Text","Segoe UI",system-ui,-apple-system,Roboto,sans-serif}
*{box-sizing:border-box}html,body{margin:0;height:100%}
body{font:15px/1.45 var(--corpo);color:var(--testo);background:var(--fondo);display:grid;grid-template-columns:minmax(360px,38%) 1fr;height:100vh;overflow:hidden}
button,input,select{font:inherit;color:inherit}button{cursor:pointer;border:0;background:none}button:disabled{opacity:.5;cursor:default}
:focus-visible{outline:3px solid var(--plastica);outline-offset:2px}
h1,h2,h3{font-family:var(--titoli);font-weight:600;margin:0;line-height:1.12}
/* lato mappa */
#lato{background:var(--vetro);color:#E4F0ED;display:flex;flex-direction:column;min-height:0}
#marchio{display:flex;align-items:center;gap:12px;padding:16px 22px 8px}
#marchio .bidone{width:38px;height:38px;flex:none}
#marchio h1{font-size:23px;color:#fff}#marchio p{margin:1px 0 0;font-size:13px;color:#A9C8C2}
#mappa{position:relative;flex:1 1 56%;min-height:230px;overflow:hidden}
#mappa svg{width:100%;height:100%;display:block;touch-action:none;cursor:grab}#mappa svg.trascina{cursor:grabbing}
.com{fill:#164B46;stroke:#0E3B37;stroke-width:.7;vector-effect:non-scaling-stroke}
.com.seg{fill:#205E57;stroke:#12443F;cursor:pointer}.com.pri{fill:#2B7168;stroke:#8FC4B8;stroke-width:1.1}.com.pieno{cursor:pointer}
.com:hover{stroke:#fff;stroke-width:1.6}.com.scelto{stroke:#fff;stroke-width:2.8}
.prov{fill:none;stroke:#E4F0ED;stroke-opacity:.35;stroke-width:1.2;vector-effect:non-scaling-stroke;pointer-events:none}
#zoom{position:absolute;left:22px;bottom:12px;display:flex;gap:6px}
#zoom button{background:var(--vetro2);color:#CFE3DE;padding:5px 11px;border-radius:4px;font-size:13px}#zoom button:hover{color:#fff;background:#07211F}
#scala{position:absolute;left:22px;top:6px;font-size:12px;color:#A9C8C2;display:flex;align-items:center;gap:7px}
#scala i{width:74px;height:9px;border-radius:2px;background:linear-gradient(90deg,#2B7168,#7FA04A,#F2C230)}
#nota{position:fixed;z-index:30;pointer-events:none;background:#fff;color:var(--testo);padding:6px 10px;border-radius:4px;font-size:13px;box-shadow:0 3px 14px #0006;display:none;max-width:240px}
#nota b{display:block;font-family:var(--titoli);font-size:15px}
#comuni{flex:1 1 44%;min-height:0;display:flex;flex-direction:column;background:var(--vetro2)}
#comuni header{display:flex;align-items:baseline;justify-content:space-between;padding:12px 22px 6px}
#comuni h2{font-size:17px;color:#fff}#comuni header button{color:var(--plastica);font-size:13.5px;padding:2px 0}#comuni header button:hover{text-decoration:underline}
#lista{overflow:auto;padding:0 14px 14px;display:grid;grid-template-columns:repeat(auto-fill,minmax(180px,1fr));gap:0 10px;align-content:start;scrollbar-color:#2B7168 transparent}
#lista h3{grid-column:1/-1;font-size:13.5px;color:#8FC4B8;padding:9px 8px 3px;font-weight:400}
#lista h3.gr{font-size:17px;color:#fff;font-weight:600;border-top:1px solid #2B7168;margin-top:12px;padding-top:12px}
#lista button{display:flex;justify-content:space-between;gap:8px;text-align:left;padding:4px 8px;border-radius:4px;color:#CFE3DE;font-size:14px}
#lista button:hover{background:#164B46}#lista button.on{background:var(--plastica);color:#142B29;font-weight:600}
#lista button.zero{color:#87A8A1}#lista span{font-variant-numeric:tabular-nums}
/* lato notizie */
#main{display:flex;flex-direction:column;min-width:0;min-height:0}
#barra{display:flex;flex-wrap:wrap;align-items:center;gap:10px;padding:14px 26px 12px;background:#fff;border-bottom:1px solid var(--linea)}
.seg-c{display:flex;background:var(--fondo);border-radius:5px;padding:3px}
.seg-c button{padding:6px 12px;border-radius:3px;font-size:14px;color:var(--grigio)}.seg-c button.on{background:var(--vetro);color:#fff}
#cerca{flex:1 1 170px;min-width:130px;padding:8px 12px;border:1px solid var(--linea);border-radius:5px;background:#fff}
.az{padding:8px 15px;border-radius:5px;background:var(--fondo)}.az:hover{background:#DBE6E3}
.az.forte{background:var(--plastica);font-weight:600}.az.forte:hover{background:#E3B21D}
#avanza{height:4px;background:transparent}#avanza i{display:block;height:100%;width:0;background:var(--foglia);transition:width .4s}
#sotto{padding:14px 26px 0}
#capo{display:flex;align-items:flex-end;justify-content:space-between;gap:16px;flex-wrap:wrap}
#capo h2{font-size:31px;letter-spacing:-.2px}#capo p{margin:3px 0 0;color:var(--grigio);font-size:14px}
#capo .azs{display:flex;gap:6px;flex-wrap:wrap}#capo .azs .az{background:#fff;font-size:14px;padding:6px 12px}
#giorni{display:flex;align-items:flex-end;gap:2px;height:44px;margin:12px 0 2px;border-bottom:1px solid #B9CAC6}
#giorni button{flex:1;min-width:2px;height:100%;padding:0;display:flex;flex-direction:column;justify-content:flex-end;position:relative}
#giorni i{display:block;background:#9DB9B3;border-radius:1px 1px 0 0}#giorni i.c{background:var(--allarme);border-radius:0}
#giorni button:hover i{background:var(--foglia)}#giorni button.on i{background:var(--vetro)}#giorni button.on::after{content:"";position:absolute;left:0;right:0;bottom:-4px;height:3px;background:var(--vetro)}
#estremi{display:flex;justify-content:space-between;font-size:12px;color:var(--grigio)}
.fila{display:flex;flex-wrap:wrap;gap:5px;padding:10px 0 0}
.chip{display:inline-flex;align-items:center;gap:7px;padding:3px 8px;border-radius:4px;background:#fff;font-size:13px;border:1px solid transparent}
.chip::before{content:"";width:9px;height:9px;border-radius:2px;background:var(--c,var(--grigio))}.chip span{color:var(--grigio);font-variant-numeric:tabular-nums}
.chip:hover{border-color:var(--c,var(--grigio))}.chip.on{background:var(--c,var(--vetro));color:#fff}.chip.on span{color:#fff}.chip.on::before{background:#fff}
#viste{padding-bottom:12px;border-bottom:1px solid var(--linea)}#ord{border:0}
#flusso{overflow:auto;flex:1;padding:0 26px 40px;scrollbar-color:#A9BFBA transparent}
.giorno{position:sticky;top:0;background:var(--fondo);padding:15px 0 7px;font:600 17px var(--titoli);z-index:2}
.n{background:#fff;display:grid;grid-template-columns:7px 1fr auto;margin-bottom:1px}
.n>.co{background:var(--c)}.n .in{padding:11px 16px 12px;min-width:0}
.n a.ti{font:600 18px/1.25 var(--titoli);color:var(--testo);text-decoration:none;overflow-wrap:anywhere}.n a.ti:hover{color:var(--carta);text-decoration:underline}
.n.letto a.ti{font-weight:400;color:#4B625F}
.n .es{margin:3px 0 0;color:var(--grigio);font-size:14px;max-width:78ch;display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden}
.n .me{display:flex;flex-wrap:wrap;gap:3px 13px;margin-top:6px;font-size:13px;color:var(--grigio);align-items:center}
.n .me b{color:var(--c);font-weight:600}.n .me button{padding:0;color:var(--vetro);text-decoration:underline;text-decoration-color:#9DB9B3;text-underline-offset:3px}.n .me button:hover{text-decoration-color:currentColor}
.n .me button.pb{color:var(--grigio);text-decoration-style:dotted}
.sg{padding:1px 7px;border-radius:3px;font-weight:600;color:#fff;background:var(--allarme)}.sg.op{background:#1C6B4F}.sg.nu{background:var(--plastica);color:var(--testo)}.sg.pa{background:var(--vetro)}
.n .bo{display:flex;flex-direction:column;padding:8px 8px 8px 0;gap:2px}.n .bo button{width:32px;height:30px;border-radius:4px;color:#8AA19D;display:grid;place-items:center}
.n .bo button:hover{background:var(--fondo);color:var(--testo)}.n .bo button.on{color:#B98900}.n .bo svg{width:18px;height:18px;fill:none;stroke:currentColor;stroke-width:1.8;stroke-linejoin:round;stroke-linecap:round}.n .bo .on svg{fill:var(--plastica)}
.altre{margin:7px 0 0;padding:0;list-style:none;font-size:14px;border-left:3px solid var(--linea)}.altre li{padding:2px 0 2px 11px}.altre a{color:var(--testo)}
.vuoto{max-width:56ch;margin:7vh auto 0;text-align:center}.vuoto h3{font-size:25px;margin-bottom:8px}.vuoto p{color:var(--grigio);margin:0 0 18px}
#flusso>.az{display:block;margin:18px auto;background:#fff}
/* finestre */
dialog{border:0;border-radius:8px;padding:0;width:min(780px,94vw);max-height:88vh;color:var(--testo);box-shadow:0 18px 60px #0007}dialog::backdrop{background:#0A2D2Ab3}
#imp[open]{display:flex;flex-direction:column}
#imp header{display:flex;justify-content:space-between;align-items:center;padding:18px 24px 10px}#imp h2{font-size:24px}
#sch{display:flex;gap:20px;padding:0 24px;border-bottom:1px solid var(--linea)}#sch button{padding:8px 0;color:var(--grigio);border-bottom:3px solid transparent}#sch button.on{color:var(--testo);border-color:var(--foglia);font-weight:600}
#pan{padding:18px 24px 24px;overflow:auto;min-height:340px}#pan p{margin:0 0 12px;color:var(--grigio);max-width:68ch}
#pan input[type=text],#pan input[type=url],#pan select{padding:8px 11px;border:1px solid #B9CAC6;border-radius:5px;background:#fff}
.riga{display:flex;gap:8px;margin-bottom:12px;flex-wrap:wrap}.riga input{flex:1;min-width:150px}
#sug{display:flex;flex-direction:column;border:1px solid var(--linea);border-radius:5px;margin:-6px 0 12px;overflow:hidden}#sug:empty{display:none}#sug button{padding:7px 12px;text-align:left}#sug button:hover{background:var(--fondo)}#sug span{color:var(--grigio)}
.tag{display:inline-flex;gap:4px;align-items:center;background:var(--fondo);border-radius:4px;padding:3px 4px;margin:0 5px 6px 0;font-size:14px}.tag button{width:23px;height:23px;border-radius:3px;font-size:17px;line-height:1}.tag button:hover{background:var(--allarme);color:#fff}
details{border-top:1px solid var(--linea);padding:3px 0}summary{cursor:pointer;padding:7px 0;font-weight:600}summary span{font-weight:400;color:var(--grigio)}.tag.pr{background:#FBEFC8}.tag [data-st]{color:#8A6500}
.ck{display:block;padding:4px 0}#pan ol{margin:0 0 14px;padding-left:22px}#pan li{margin-bottom:6px}#pan p.ok{color:#1C6B4F}#pan p.ko{color:var(--allarme)}
#pan h3{font-size:16px;margin:14px 0 7px}table{border-collapse:collapse;width:100%;font-size:14px}td{padding:7px 6px;border-bottom:1px solid var(--linea);vertical-align:top}td:last-child{text-align:right}
.ok{color:#1C6B4F}.ko{color:var(--allarme)}td small{display:block;color:var(--grigio);overflow-wrap:anywhere}
#avviso{position:fixed;bottom:22px;left:50%;transform:translateX(-50%);background:var(--testo);color:#fff;padding:10px 18px;border-radius:5px;display:none;z-index:50;max-width:90vw}
#stampa{display:none}
@media(max-width:900px){body{display:block;height:auto;overflow:auto}#lato{height:auto}#mappa{height:56vw;min-height:280px}#lista{max-height:230px}#main{display:block}#flusso{overflow:visible}#barra,#sotto,#flusso{padding-left:16px;padding-right:16px}}
@media(max-height:760px) and (min-width:901px){.n .es{-webkit-line-clamp:1}#giorni{height:32px}}
@media(prefers-reduced-motion:reduce){*{transition:none!important}}
@media print{@page{margin:16mm}body{display:block;height:auto;overflow:visible;background:#fff;font-size:10.5pt}#lato,#main,#avviso,#nota,dialog{display:none!important}
#stampa{display:block}#stampa h1{font-size:22pt}#stampa>p{margin:4px 0 14px;color:#444}#stampa h2{font-size:14pt;margin:16px 0 6px;border-bottom:1.5pt solid #0E3B37;padding-bottom:3px;break-after:avoid}
#stampa article{break-inside:avoid;margin:0 0 9px}#stampa a{color:#142B29;font-weight:600;text-decoration:none}#stampa small{display:block;color:#555;font-size:9pt}}
</style></head><body>
<aside id="lato">
 <div id="marchio"><svg class="bidone" viewBox="0 0 38 38" aria-hidden="true"><path d="M7 13h24l-2.6 21a2 2 0 0 1-2 2H11.600a2 2 0 0 1-2-2z" fill="#F2C230"/><path d="M4 7.500a2 2 0 0 1 2-2h8l1.500-3h7l1.500 3h8a2 2 0 0 1 2 2V10H4z" fill="#fff"/><path d="M14 18l.8 12M24 18l-.8 12M19 18v12" stroke="#0E3B37" stroke-width="2" stroke-linecap="round"/></svg>
 <div><h1>Osservatorio Rifiuti</h1><p>Diodoro Ecologia</p></div></div>
 <div id="mappa"><svg role="img" aria-label="Mappa dei comuni di Abruzzo, Molise, Lazio e provincia di Terni"><g id="g"></g></svg>
 <div id="zoom"><button data-z="seg">I miei comuni</button><button data-z="Abruzzo">Abruzzo</button><button data-z="Molise">Molise</button><button data-z="Lazio">Lazio</button><button data-z="Umbria">Terni</button><button data-z="tutto">Tutto</button></div>
 <div id="scala">meno <i></i> più notizie</div></div>
 <section id="comuni"><header><h2>Comuni principali</h2><button id="modc">Modifica elenco</button></header><div id="lista"></div></section>
</aside>
<main id="main">
 <div id="barra"><div class="seg-c" id="periodo" role="group" aria-label="Periodo"><button data-g="1">24 ore</button><button data-g="7">7 giorni</button><button data-g="30">30 giorni</button><button data-g="90">3 mesi</button><button data-g="365">Un anno</button></div>
 <input id="cerca" type="search" placeholder="Cerca nelle notizie" aria-label="Cerca nelle notizie"><button class="az forte" id="agg">Cerca notizie</button><button class="az" id="apri">Impostazioni</button></div>
 <div id="avanza"><i></i></div>
 <div id="sotto"><div id="capo"><div><h2 id="tit"></h2><p id="sub" aria-live="polite"></p></div><div class="azs"><select class="az" id="ord" aria-label="Ordine"><option value="data">Più recenti prima</option><option value="p">Più importanti prima</option></select><button class="az" id="copia">Copia testo</button><button class="az" id="pdf">Stampa o PDF</button><button class="az" id="csv">Excel (CSV)</button></div></div>
 <div id="giorni"></div><div id="estremi"></div><div class="fila" id="temi"></div><div class="fila" id="viste"></div></div>
 <div id="flusso"></div>
</main>
<div id="nota"></div><div id="avviso" role="status"></div><div id="stampa"></div>
<dialog id="imp"><header><h2>Impostazioni</h2><button class="az" id="chiudi">Fatto</button></header><nav id="sch"></nav><div id="pan"></div></dialog>
<script>
const D=/*DATI*/null,$=s=>document.querySelector(s),GEO=D.geo,TEMI=D.temi;
const LU=Object.fromEntries(GEO.c.map(c=>[c[0],c]));
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>'&#'+c.charCodeAt(0)+';');
const sem=s=>String(s).normalize('NFD').replace(/[\u0300-\u036f]/g,'').replace(/[’`]/g,"'").toLowerCase();
let S={},A=[],gruppi=[],vis=[],quante=60,job=null,F={g:7,c:null,r:null,m:null,v:'tutte',q:'',giorno:null,o:'data'};
try{F.g=+localStorage.getItem('giorni')||7}catch(e){}
async function api(p,d){let r;try{r=await fetch('/api/'+p,{method:d?'POST':'GET',headers:{'X-Gettone':D.gettone,'Content-Type':'application/json'},body:d?JSON.stringify(d):undefined})}
 catch(e){avviso('Il programma non risponde. Riavvialo e ricarica questa pagina.');throw e}
 if(!r.ok){let m='Operazione non riuscita';try{m=(await r.json()).errore||m}catch(e){}avviso(m);throw Error(m)}return p=='csv'?r.blob():r.json()}
let tA;function avviso(t){const a=$('#avviso');a.textContent=t;a.style.display='block';clearTimeout(tA);tA=setTimeout(()=>a.style.display='none',4200)}
const gKey=d=>{const x=new Date(d*1000);return x.getFullYear()+'-'+String(x.getMonth()+1).padStart(2,'0')+'-'+String(x.getDate()).padStart(2,'0')};
const nomeG=k=>{const o=gKey(Date.now()/1000),i=new Date();i.setDate(i.getDate()-1);if(k==o)return'Oggi';if(k==gKey(i/1000))return'Ieri';const s=new Date(k+'T12:00').toLocaleDateString('it-IT',{weekday:'long',day:'numeric',month:'long'});return s[0].toUpperCase()+s.slice(1)};
const num=(n,a,b)=>n.toLocaleString('it-IT')+' '+(n==1?a:b);

/* mappa */
const g=$('#g'),svg=$('#mappa svg'),P={};let V=[0,0,GEO.w,GEO.h];
g.innerHTML=GEO.c.map((c,i)=>`<path class="com" data-i="${i}" d="${c[5]}"/>`).join('');
g.querySelectorAll('path').forEach(p=>P[GEO.c[p.dataset.i][0]]=p);
function mostra(v){V=v;svg.setAttribute('viewBox',v.join(' '))}
function inquadra(z){const cs=GEO.c.filter(c=>z=='tutto'||(z=='seg'?S.principali.includes(c[0]):c[2]==z));if(!cs.length)return;
 const b=[1e9,1e9,-1e9,-1e9];cs.forEach(c=>{const r=P[c[0]].getBBox();b[0]=Math.min(b[0],r.x);b[1]=Math.min(b[1],r.y);b[2]=Math.max(b[2],r.x+r.width);b[3]=Math.max(b[3],r.y+r.height)});
 const m=(b[2]-b[0])*.04+12;mostra([b[0]-m,b[1]-m,b[2]-b[0]+2*m,b[3]-b[1]+2*m+(b[3]-b[1])*.1])}
$('#zoom').onclick=e=>{const z=e.target.dataset.z;if(!z)return;inquadra(z);F.c=null;F.r=['Abruzzo','Molise','Lazio','Umbria'].includes(z)?z:null;disegna()};
svg.addEventListener('wheel',e=>{e.preventDefault();const k=e.deltaY>0?1.18:1/1.18,w=V[2]*k;if(w<60||w>GEO.w*2)return;const p=new DOMPoint(e.clientX,e.clientY).matrixTransform(svg.getScreenCTM().inverse());mostra([p.x-(p.x-V[0])*k,p.y-(p.y-V[1])*k,w,V[3]*k])},{passive:false});
let tr=null,mosso=false;
svg.onpointerdown=e=>{tr=[e.clientX,e.clientY,...V,svg.getScreenCTM().a];mosso=false};
window.addEventListener('pointermove',e=>{if(!tr)return;const dx=e.clientX-tr[0],dy=e.clientY-tr[1];if(Math.abs(dx)+Math.abs(dy)>5){mosso=true;svg.classList.add('trascina')}if(mosso)mostra([tr[2]-dx/tr[6],tr[3]-dy/tr[6],tr[4],tr[5]])});
window.addEventListener('pointerup',()=>{tr=null;svg.classList.remove('trascina')});
const nota=$('#nota');
g.onpointermove=e=>{const i=e.target.dataset.i;if(i==null)return;const c=GEO.c[i],n=conta[c[0]]||0;nota.innerHTML=`<b>${esc(c[0])}</b>${esc(c[1])}, ${n?num(n,'notizia','notizie'):'nessuna notizia'}${S.comuni.includes(c[0])?'':'. Non è tra i comuni seguiti'}`;nota.style.display='block';nota.style.left=Math.min(e.clientX+14,innerWidth-250)+'px';nota.style.top=e.clientY+16+'px'};
g.onpointerleave=()=>nota.style.display='none';
g.onclick=e=>{if(mosso)return;const i=e.target.dataset.i;if(i==null)return;const n=GEO.c[i][0];if(S.comuni.includes(n)||conta[n])scegli(n);else avviso(n+' non è tra i comuni seguiti. Aggiungilo da «Modifica elenco».')};
const mix=(a,b,t)=>'rgb('+a.map((x,i)=>Math.round(x+(b[i]-x)*t))+')';
const tinta=t=>t<.5?mix([70,128,96],[127,160,74],t*2):mix([127,160,74],[242,194,48],t*2-1);
let conta={},tante=false;
function dipingi(){const m=Math.max(1,...Object.entries(conta).filter(x=>x[0]!='Roma').map(x=>x[1]));
 for(const n in P){const k=conta[n]||0,p=P[n],s=S.comuni.includes(n);p.setAttribute('class','com'+(s?' seg':'')+(S.principali.includes(n)?' pri':'')+(k?' pieno':'')+(F.c==n?' scelto':''));p.style.fill=k?tinta(Math.min(1,Math.log(1+k)/Math.log(1+m))):''}
 if(F.c&&P[F.c])g.append(P[F.c])}
function scegli(n){F.c=F.c==n?null:n;F.r=null;disegna();$('#flusso').scrollTop=0}

/* filtri */
const zona=a=>F.c?(a.c.includes(F.c)||a.pb.includes(F.c)):F.r?a.r.includes(F.r):true;
const VI={tutte:['Tutte',a=>a.p>=30],nuove:['Nuove',a=>a.p>=30&&nuova(a)],leggere:['Da leggere',a=>a.p>=30&&!a.le],critiche:['Criticità',a=>a.p>=30&&a.cr,'#B3261E'],
 gare:['Gare e fondi',a=>a.p>=30&&a.op,'#1C6B4F'],parole:['Parole seguite',a=>a.w.length>0,'#0E3B37'],salvate:['Salvate',a=>a.sa,'#B98900'],deboli:['Poco pertinenti',a=>a.p<30],nascoste:['Nascoste',a=>a.na]};
const nuova=a=>S.ultimo&&!a.le&&a.v>=Math.max(S.ultimo.inizio,job&&job.attivo?job.inizio:0);
const testo=a=>a._s||(a._s=sem(a.t+' '+a.x+' '+a.f+' '+a.c.join(' ')+' '+a.pr.join(' ')));
function base(a,salta){return (F.v=='nascoste'||!a.na)&&(salta=='v'||VI[F.v][1](a))&&(salta=='z'||zona(a))&&(salta=='m'||!F.m||a.m.includes(F.m))&&(salta=='d'||!F.giorno||gKey(a.d)==F.giorno)&&(!F.q||sem(F.q).split(/\s+/).every(w=>testo(a).includes(w)))}
const unici=l=>new Set(l.map(a=>a.g)).size;
function disegna(){
 conta={};const vz=new Set;A.forEach(a=>{if(base(a,'z'))(a.c.length?a.c:a.pb).forEach(c=>{const k=c+'|'+a.g;if(!vz.has(k)){vz.add(k);conta[c]=(conta[c]||0)+1}})});
 vis=A.filter(a=>base(a));const mg={};vis.forEach(a=>(mg[a.g]??=[]).push(a));
 gruppi=Object.values(mg).map(l=>l.sort((a,b)=>b.p-a.p||a.d-b.d));gruppi.forEach(l=>l.d=Math.max(...l.map(a=>a.d)));
 gruppi.sort(F.o=='data'?(a,b)=>b.d-a.d:(a,b)=>b[0].p-a[0].p||b.length-a.length||b.d-a.d);
 tante=A.filter(nuova).length>A.length*.5; /* al primo giro sono tutte nuove: il segno non direbbe nulla */
 dipingi();lista();
 $('#tit').textContent=F.c||(F.r?F.r:'Tutto il territorio');
 const cc=F.c&&LU[F.c],n=gruppi.length;stato();
 $('#sub').dataset.t=(cc?`Provincia di ${cc[1]}. `:'')+num(n,'notizia','notizie')+(vis.length>n?` da ${vis.length.toLocaleString('it-IT')} articoli`:'')+(F.giorno?', '+nomeG(F.giorno).toLowerCase():'');
 stato();
 const ct={};new Set(A.filter(a=>base(a,'m')).flatMap(a=>a.m.map(m=>m+'|'+a.g))).forEach(k=>{k=k.split('|')[0];ct[k]=(ct[k]||0)+1});
 $('#temi').innerHTML=Object.entries(TEMI).filter(([k])=>ct[k]||F.m==k).map(([k,t])=>`<button class="chip${F.m==k?' on':''}" aria-pressed="${F.m==k}" data-m="${k}" style="--c:${t[1]}">${esc(t[0])} <span>${ct[k]||0}</span></button>`).join('');
 $('#viste').innerHTML=Object.entries(VI).map(([k,v])=>{const c=unici(A.filter(a=>(k=='nascoste'||!a.na)&&v[1](a)&&zona(a)&&(!F.m||a.m.includes(F.m))));return c||k==F.v||k=='tutte'?`<button class="chip${F.v==k?' on':''}" aria-pressed="${F.v==k}" data-v="${k}"${v[2]?` style="--c:${v[2]}"`:''}>${v[0]} <span>${c}</span></button>`:''}).join('');
 barre();flusso()}
function lista(){const pr={};S.principali.forEach(c=>LU[c]&&(pr[LU[c][1]]??=[]).push(c));const no=new Set(S.principali),alt={};Object.keys(conta).filter(c=>!no.has(c)&&LU[c]).forEach(c=>(alt[LU[c][1]]??=[]).push(c));
 
 const b=c=>`<button data-c="${esc(c)}" class="${F.c==c?'on':''}${conta[c]?'':' zero'}">${esc(c)} <span>${conta[c]||''}</span></button>`;
 $('#lista').innerHTML=Object.keys(pr).sort().map(p=>`<h3>${esc(p)}</h3>`+pr[p].sort((a,b)=>(conta[b]||0)-(conta[a]||0)||a.localeCompare(b)).map(b).join('')).join('')+(Object.keys(alt).length?'<h3 class="gr">Resto del territorio, solo comuni con notizie</h3>':'')+Object.keys(alt).sort().map(p=>`<h3>${esc(p)}</h3>`+alt[p].sort((a,b)=>conta[b]-conta[a]||a.localeCompare(b)).map(b).join('')).join('')}
function barre(){const n=Math.min(F.g,90),k={},el=$('#giorni');if(F.g<2){el.style.display=$('#estremi').style.display='none';return}el.style.display=$('#estremi').style.display='';
 A.filter(a=>base(a,'d')).forEach(a=>{const x=k[gKey(a.d)]??=[0,0];x[0]++;if(a.cr)x[1]++});const gg=[];for(let i=n-1;i>=0;i--){const d=new Date();d.setDate(d.getDate()-i);gg.push(gKey(d/1000))}
 const m=Math.max(4,...gg.map(x=>k[x]?.[0]||0));
 el.innerHTML=gg.map(x=>{const[t,c]=k[x]||[0,0],l=`${nomeG(x)}: ${num(t,'articolo','articoli')}${c?', '+c+' con criticità':''}`;return`<button data-d="${x}" class="${F.giorno==x?'on':''}" title="${l}" aria-label="${l}"><i style="height:${(t-c)/m*100}%"></i>${c?`<i class="c" style="height:${c/m*100}%"></i>`:''}</button>`}).join('');
 $('#estremi').innerHTML=`<span>${nomeG(gg[0])}</span><span>In rosso le criticità. Clicca un giorno per vederlo da solo.</span><span>Oggi</span>`}
const IC={s:'<svg viewBox="0 0 24 24"><path d="M12 3.500l2.600 5.400 5.900.8-4.300 4.100 1 5.900L12 16.900l-5.200 2.800 1-5.900L3.500 9.700l5.900-.8z"/></svg>',l:'<svg viewBox="0 0 24 24"><path d="M5 12.500l4.500 4.500L19 7.500"/></svg>',n:'<svg viewBox="0 0 24 24"><path d="M6 6l12 12M18 6L6 18"/></svg>'};
function carta(l){const a=l[0],[tn,tc]=TEMI[a.k],h=(gKey(a.d)==gKey(l.d)||F.o=='p'?'':dt(a.d)+' ')+new Date(a.d*1000).toLocaleTimeString('it-IT',{hour:'2-digit',minute:'2-digit'});
 const cs=[...new Set(l.flatMap(x=>x.c))],pb=cs.length?[]:[...new Set(l.flatMap(x=>x.pb))].slice(0,4),w=[...new Set(l.flatMap(x=>x.w))],lt=l.every(x=>x.le);
 return`<article class="n${lt?' letto':''}" style="--c:${tc}" data-g="${a.g}"><div class="co"></div><div class="in"><a class="ti" href="${esc(a.l)}" target="_blank" rel="noopener noreferrer">${esc(a.t)}</a>${a.x?`<p class="es">${esc(a.x)}</p>`:''}
 <div class="me"><b>${esc(tn)}</b>${!tante&&l.some(nuova)?'<span class="sg nu">Nuova</span>':''}${l.some(x=>x.cr)?'<span class="sg">Criticità</span>':''}${l.some(x=>x.op)?'<span class="sg op">Gara o fondi</span>':''}${w.map(x=>`<span class="sg pa">${esc(x)}</span>`).join('')}
 ${cs.slice(0,6).map(c=>`<button data-c="${esc(c)}">${esc(c)}</button>`).join('')}${pb.map(c=>`<button class="pb" data-c="${esc(c)}" title="Trovata cercando ${esc(c)}, ma il nome non compare nel titolo">forse ${esc(c)}</button>`).join('')}${!cs.length&&!pb.length?esc((a.pr.length?a.pr:a.r).join(', ')):''}
 <span>${esc(a.f)}, ${F.o=='p'?nomeG(gKey(a.d)).toLowerCase()+' ':''}${h}</span></div>
 ${l.length>1?`<ul class="altre">${l.slice(1,7).map(x=>`<li><a href="${esc(x.l)}" target="_blank" rel="noopener noreferrer">${esc(x.t)}</a> ${esc(x.f)}</li>`).join('')}</ul>`:''}</div>
 <div class="bo"><button data-a="salvato" class="${l.some(x=>x.sa)?'on':''}" title="Salva" aria-label="Salva">${IC.s}</button><button data-a="letto" title="${lt?'Segna da leggere':'Segna come letta'}" aria-label="${lt?'Segna da leggere':'Segna come letta'}">${IC.l}</button><button data-a="nascosto" title="${a.na?'Mostra di nuovo':'Nascondi'}" aria-label="${a.na?'Mostra di nuovo':'Nascondi'}">${IC.n}</button></div></article>`}
function flusso(){const f=$('#flusso');if(!gruppi.length){const m=job&&job.attivo;
 f.innerHTML=`<div class="vuoto"><h3>${m?'Ricerca in corso':A.length?'Nessuna notizia con questi filtri':'L’archivio è ancora vuoto'}</h3><p>${m?'Le notizie compaiono qui man mano che arrivano.':A.length?'Allarga il periodo oppure togli i filtri attivi.':'Avvia la prima ricerca: il programma consulta Google News, Bing News e le testate locali per '+S.comuni.length+' comuni. La prima volta serve qualche minuto.'}</p>${m?'':A.length?'<button class="az forte" id="azzera">Togli i filtri</button>':'<button class="az forte" id="prima">Cerca notizie</button>'}</div>`;return}
 let u='',o='';gruppi.slice(0,quante).forEach(l=>{const k=gKey(l.d);if(F.o=='data'&&k!=u){u=k;o+=`<h3 class="giorno">${nomeG(k)}</h3>`}o+=carta(l)});
 f.innerHTML=(F.o=='p'?'<div style="height:14px"></div>':'')+o+(gruppi.length>quante?`<button class="az" id="piu">Mostra altre ${Math.min(60,gruppi.length-quante)}</button>`:'')}
function stato(){const s=$('#sub'),b=$('#agg'),i=$('#avanza i');if(job&&job.attivo){b.textContent=job.fermato?'Mi fermo…':'Ferma ricerca';b.disabled=job.fermato;i.style.width=100*job.fatte/Math.max(1,job.totale)+'%';s.textContent=`${job.adesso} (${job.fatte} di ${job.totale}). ${num(job.nuove,'notizia nuova','notizie nuove')}.`}
 else{b.textContent='Cerca notizie';b.disabled=false;i.style.width=0;const u=S.ultimo;s.textContent=(s.dataset.t||'')+(u?`. Ultima ricerca ${nomeG(gKey(u.fine)).toLowerCase()} alle ${new Date(u.fine*1000).toLocaleTimeString('it-IT',{hour:'2-digit',minute:'2-digit'})}`:'')}}

/* dati */
async function carica(){A=await api('articoli?giorni='+F.g);disegna()}
let ult=-1,giro=null;
async function segui(){clearTimeout(giro);let era=job&&job.attivo;try{S=await api('stato')}catch(e){giro=setTimeout(segui,15000);return}job=S.lavoro;
 if(job&&job.attivo){if(job.nuove!=ult&&(ult<0||job.nuove-ult>4||job.fatte%8==0)){ult=job.nuove;const y=$('#flusso').scrollTop;await carica();$('#flusso').scrollTop=y}stato();giro=setTimeout(segui,1200)}
 else{if(era){ult=-1;await carica();const e=Object.keys(job.errori).length;avviso((job.fermato?'Ricerca fermata: ':'Ricerca completata: ')+num(job.nuove,'notizia nuova','notizie nuove')+(e?`. ${num(e,'fonte','fonti')} con problemi, vedi Impostazioni`:''))}giro=setTimeout(segui,20000)}}
async function cerca(){if(job&&job.attivo)await api('ferma',{});else{await api('aggiorna',{giorni:F.g});ult=-1;job={attivo:true,fatte:0,totale:0,nuove:0,adesso:'Preparo le ricerche',inizio:Date.now()/1000}}segui()}
$('#agg').onclick=cerca;
function periodo(){document.querySelectorAll('#periodo button').forEach(b=>{b.classList.toggle('on',b.dataset.g==F.g);b.setAttribute('aria-pressed',b.dataset.g==F.g)})}
$('#periodo').onclick=e=>{if(!e.target.dataset.g)return;F.g=+e.target.dataset.g;F.giorno=null;quante=60;try{localStorage.setItem('giorni',F.g)}catch(e){}periodo();carica()};
let tq;$('#cerca').oninput=e=>{clearTimeout(tq);tq=setTimeout(()=>{F.q=e.target.value.trim();disegna()},160)};
const cl=(s,f)=>$(s).addEventListener('click',e=>{const b=e.target.closest('button');if(b)f(b)});
cl('#temi',b=>{F.m=F.m==b.dataset.m?null:b.dataset.m;quante=60;disegna()});cl('#viste',b=>{F.v=F.v==b.dataset.v?'tutte':b.dataset.v;quante=60;disegna()});
$('#ord').onchange=e=>{F.o=e.target.value;disegna()};cl('#lista',b=>scegli(b.dataset.c));cl('#giorni',b=>{F.giorno=F.giorno==b.dataset.d?null:b.dataset.d;disegna()});
async function segna(gr,campo,valore){const l=A.filter(a=>a.g==gr),k={letto:'le',salvato:'sa',nascosto:'na'}[campo];l.forEach(a=>a[k]=+valore);await api('segna',{ids:l.map(a=>a.id),campo,valore})}
$('#flusso').addEventListener('click',async e=>{const n=e.target.closest('.n'),b=e.target.closest('button');
 if(e.target.closest('a.ti, .altre a')){n.classList.add('letto');segna(n.dataset.g,'letto',true);return}if(!b)return;
 if(b.id=='prima')return cerca();if(b.id=='piu'){quante+=60;return flusso()}
 if(b.id=='azzera'){Object.assign(F,{c:null,r:null,m:null,v:'tutte',q:'',giorno:null});$('#cerca').value='';return disegna()}
 if(b.dataset.c)return scegli(b.dataset.c);
 if(b.dataset.a){const l=A.filter(a=>a.g==n.dataset.g),k={letto:'le',salvato:'sa',nascosto:'na'}[b.dataset.a],v=b.dataset.a=='letto'?!l.every(a=>a.le):!l.some(a=>a[k]);const y=$('#flusso').scrollTop;await segna(n.dataset.g,b.dataset.a,v);disegna();$('#flusso').scrollTop=y}});

/* uscita */
const titolo=()=>'Rassegna rifiuti'+(F.c||F.r?', '+(F.c||F.r):'')+' del '+new Date().toLocaleDateString('it-IT',{day:'numeric',month:'long',year:'numeric'});
function perComune(){const m={};gruppi.slice(0,300).forEach(l=>{const a=l[0],k=F.c||l.flatMap(x=>x.c)[0]||a.pb[0]||(a.pr[0]?'Provincia di '+a.pr[0]:a.r[0]||'Settore');(m[k]??=[]).push(l)});return Object.entries(m).sort((a,b)=>b[1].length-a[1].length)}
const dt=d=>new Date(d*1000).toLocaleDateString('it-IT',{day:'2-digit',month:'2-digit'});
$('#copia').onclick=async()=>{if(!gruppi.length)return avviso('Non c’è nulla da copiare.');const t=titolo()+'\n\n'+perComune().map(([k,l])=>k+'\n'+l.map(x=>`- ${x[0].t} (${x[0].f}, ${dt(x[0].d)})\n  ${x[0].l}`).join('\n')).join('\n\n');try{await navigator.clipboard.writeText(t);avviso(num(Math.min(300,gruppi.length),'notizia copiata','notizie copiate')+'. Incolla in una mail o in chat.')}catch(e){avviso('Il browser non ha permesso la copia.')}};
$('#pdf').onclick=()=>{if(!gruppi.length)return avviso('Non c’è nulla da stampare.');$('#stampa').innerHTML=`<h1>${esc(titolo())}</h1><p>Diodoro Ecologia. ${num(Math.min(300,gruppi.length),'notizia','notizie')}.</p>`+perComune().map(([k,l])=>`<h2>${esc(k)}</h2>`+l.map(x=>`<article><a href="${esc(x[0].l)}">${esc(x[0].t)}</a><small>${esc(TEMI[x[0].k][0])}. ${esc(x.map(y=>y.f).filter((f,i,z)=>z.indexOf(f)==i).join(', '))}, ${dt(x[0].d)}${x.some(y=>y.cr)?'. Criticità':''}</small></article>`).join('')).join('');print()};
$('#csv').onclick=async()=>{if(!vis.length)return avviso('Non c’è nulla da esportare.');const b=await api('csv',{ids:gruppi.flat().map(a=>a.id)}),u=URL.createObjectURL(b),a=document.createElement('a');a.href=u;a.download='rassegna_rifiuti_'+gKey(Date.now()/1000)+'.csv';a.click();setTimeout(()=>URL.revokeObjectURL(u),5000)};

/* impostazioni */
const SCH={comuni:'Comuni',parole:'Parole seguite',fonti:'Fonti',avvisi:'Avvisi',altro:'Aggiornamento'};let sch='comuni';
async function imposta(d,ricarica){S=await api('imposta',d);pannello();if(ricarica)await carica()}
function apri(s){sch=s;pannello();if(!$('#imp').open)$('#imp').showModal()}
$('#apri').onclick=()=>apri('comuni');$('#modc').onclick=()=>apri('comuni');$('#chiudi').onclick=()=>$('#imp').close();
cl('#sch',b=>{sch=b.dataset.s;pannello()});
function pannello(){$('#sch').innerHTML=Object.entries(SCH).map(([k,v])=>`<button data-s="${k}" class="${k==sch?'on':''}">${v}</button>`).join('');const p=$('#pan');
 if(sch=='comuni'){const seg=new Set(S.comuni),pri=new Set(S.principali),ap=new Set([...p.querySelectorAll('details[open]')].map(d=>d.dataset.p)),pv={};GEO.c.forEach(c=>(pv[c[1]]??=[]).push(c[0]));
  const tg=(c,s)=>`<span class="tag${s?' pr':''}"><button data-st="${esc(c)}" aria-pressed="${s}" title="${s?'Togli dai principali':'Rendi principale'}" aria-label="${s?'Togli dai principali':'Rendi principale'} ${esc(c)}">${s?'★':'☆'}</button>${esc(c)}<button data-tc="${esc(c)}" title="Non seguire" aria-label="Non seguire ${esc(c)}">×</button></span>`;
  p.innerHTML=`<p>Segui ${S.comuni.length} comuni. I ${S.principali.length} principali, con la stella, vengono cercati uno per uno e su più argomenti. Gli altri vengono cercati a gruppi, solo per notizie sui rifiuti.</p><div class="riga"><input type="text" id="nc" placeholder="Cerca un comune da aggiungere o rendere principale" autocomplete="off"></div><div id="sug"></div><h3>Principali</h3>`+[...pri].sort((a,b)=>a.localeCompare(b)).map(c=>tg(c,true)).join('')+'<h3>Tutti, per provincia</h3>'+Object.keys(pv).sort().map(k=>{const l=pv[k].filter(c=>seg.has(c)&&!pri.has(c)),n=pv[k].filter(c=>seg.has(c)).length;return`<details data-p="${esc(k)}"${ap.has(k)?' open':''}><summary>${esc(k)} <span>${n} di ${pv[k].length}</span></summary><div class="riga">${n<pv[k].length?`<button class="az" data-pt="${esc(k)}">Segui tutta la provincia</button>`:''}${l.length?`<button class="az" data-pn="${esc(k)}">Tieni solo i principali</button>`:''}</div>${l.map(c=>tg(c,false)).join('')}</details>`}).join('');
  $('#nc').oninput=e=>{const q=sem(e.target.value.trim());$('#sug').innerHTML=q.length<2?'':GEO.c.filter(c=>!S.principali.includes(c[0])&&sem(c[0]).includes(q)).sort((a,b)=>sem(b[0]).startsWith(q)-sem(a[0]).startsWith(q)).slice(0,8).map(c=>`<button data-ac="${esc(c[0])}">${esc(c[0])} <span>${esc(c[1])}</span></button>`).join('')}}
 if(sch=='parole')p.innerHTML=`<p>Aziende, persone o temi da cercare ovunque, anche fuori dai tuoi comuni: per esempio un concorrente o un impianto. Le notizie che li citano hanno un’etichetta dedicata.</p><form class="riga" id="fp"><input type="text" id="np" placeholder="Nome da seguire" required minlength="3"><button class="az forte">Aggiungi</button></form>`+S.parole.map((x,i)=>`<span class="tag">&nbsp;${esc(x)}<button data-tp="${i}" aria-label="Togli ${esc(x)}">×</button></span>`).join('');
 if(sch=='fonti'){const r=(n,sub,on,at,x)=>{const e=S.esiti[n];return`<tr><td><label><input type="checkbox" ${on?'checked':''} ${at}> ${esc(n)}</label><small>${esc(sub)}</small></td><td>${!e?'Mai consultata':e.ok?`<span class="ok">Funziona</span><small>${num(e.n,'articolo letto','articoli letti')}${e.ko?`, ${num(e.ko,'richiesta fallita','richieste fallite')}`:''}</small>`:`<span class="ko">Non funziona</span><small>${esc(e.errore)}</small>`}</td><td>${x}</td></tr>`};
  p.innerHTML=`<p>Le testate locali vengono lette direttamente. Per aggiungerne una serve l’indirizzo del suo feed RSS, che di solito è il sito seguito da /feed/.</p><form class="riga" id="ff"><input type="text" id="fn" placeholder="Nome della testata" required><input type="url" id="fu" placeholder="https://www.esempio.it/feed/" required><button class="az forte">Aggiungi</button></form><table>`+r('Google News','Ricerca per comune, provincia e regione',S.motori.google,'data-mo="google"','')+r('Bing News','Secondo motore, per ciò che sfugge al primo',S.motori.bing,'data-mo="bing"','')+S.fonti.map((f,i)=>r(f.nome,f.url,!f.spenta,`data-fo="${i}"`,`<button class="az" data-tf="${i}">Togli</button>`)).join('')+'</table>'}
 if(sch=='avvisi'){const v=S.avvisi,ck=(k,t)=>`<label class="ck"><input type="checkbox" data-av="${k}" ${v[k]?'checked':''}> ${t}</label>`,e=v.esito;
  p.innerHTML=`<p>Dopo ogni ricerca ricevi sul telefono un riepilogo delle sole notizie nuove. Entrambi i canali sono gratuiti.</p><label>Invia gli avvisi <select id="can">${[['no','no, spenti'],['whatsapp','su WhatsApp'],['telegram','su Telegram']].map(([k,t])=>`<option value="${k}"${k==v.canale?' selected':''}>${t}</option>`).join('')}</select></label>`
  +(v.canale=='whatsapp'?`<h3>Collega WhatsApp</h3><ol><li>Apri <a href="https://www.callmebot.com/blog/free-api-whatsapp-messages/" target="_blank" rel="noopener noreferrer">la pagina di CallMeBot</a> e salva in rubrica il numero indicato. Se compare con gli asterischi, i posti sono esauriti: riprova tra qualche giorno o usa Telegram.</li><li>Da WhatsApp scrivi a quel numero: <b>I allow callmebot to send me messages</b></li><li>Copia qui la chiave (APIKEY) che ricevi in risposta.</li></ol><form class="riga" id="fw"><input type="text" id="tel" placeholder="Il tuo numero, es. 333 1234567" value="${esc(v.telefono)}" required><input type="text" id="key" autocomplete="off" placeholder="${v.ha_chiave?'Chiave già salvata':'Chiave ricevuta'}"${v.ha_chiave?'':' required'}><button class="az forte">Salva</button></form><p>CallMeBot è un servizio esterno, per uso personale: riceve il tuo numero e il testo degli avvisi, cioè titoli e link di notizie pubbliche.</p>`:'')
  +(v.canale=='telegram'?`<h3>Collega Telegram</h3><ol><li>In Telegram cerca <b>@BotFather</b>, scrivi <b>/newbot</b> e scegli un nome. Il nome utente deve finire con «bot».</li><li>Copia qui il codice che ricevi e salvalo.</li><li>Apri il tuo nuovo bot, premi Avvia e scrivigli «ciao». Poi premi «Collega».</li></ol><form class="riga" id="fw"><input type="text" id="tok" autocomplete="off" placeholder="${v.ha_token?'Codice già salvato':'Codice del bot, es. 123456:ABC…'}"${v.ha_token?'':' required'}><button class="az forte">Salva</button></form>${v.ha_token?`<div class="riga"><button class="az" id="tcol">Collega</button>${v.collegato?`<span class="ok">Collegato a ${esc(v.nome||'te')}</span>`:''}</div>`:''}`:'')
  +(v.canale!='no'?`<div class="riga"><button class="az" id="tprova">Invia un messaggio di prova</button></div>${e?`<p class="${e.ok?'ok':'ko'}">${esc(e.testo)}, ${nomeG(gKey(e.quando)).toLowerCase()} alle ${new Date(e.quando*1000).toLocaleTimeString('it-IT',{hour:'2-digit',minute:'2-digit'})}</p>`:''}<h3>Cosa segnalare</h3>${ck('parole','Notizie che citano le parole seguite, ovunque')}${ck('critiche','Criticità: disservizi, proteste, sequestri, sanzioni')}${ck('gare','Gare, appalti e fondi')}${ck('tutte','Tutte le notizie pertinenti')}<h3>Dove e quando</h3><label>Zona <select id="adove"><option value="principali">comuni principali</option><option value="tutti"${v.dove=='tutti'?' selected':''}>tutto il territorio</option></select></label>${ck('notte','Niente avvisi tra le 22 e le 7: arrivano al mattino')}<p>Gli avvisi partono solo se il computer è acceso e il programma è aperto. La frequenza delle ricerche si sceglie in «Aggiornamento».</p>`:'')}
 if(sch=='altro')p.innerHTML=`<p>Mentre il programma resta aperto, l’archivio si aggiorna da solo.</p><label>Cerca notizie <select id="ore">${[[0,'solo quando lo chiedo'],[1,'ogni ora'],[3,'ogni 3 ore'],[6,'ogni 6 ore'],[12,'ogni 12 ore'],[24,'una volta al giorno']].map(([v,t])=>`<option value="${v}"${v==S.ore?' selected':''}>${t}</option>`).join('')}</select></label><h3>Archivio</h3><p>Le notizie restano salvate in ${esc(S.cartella)}, solo su questo computer.</p><h3>Chiusura</h3><p>Chiudere la scheda del browser non ferma il programma.</p><button class="az" id="spegni">Chiudi programma</button>`;
 const on=(s,f)=>{const x=$(s);if(x)x.onsubmit=e=>{e.preventDefault();f()}};
 on('#fw',()=>{const d={};[['#tel','telefono'],['#key','chiave'],['#tok','token']].forEach(([q,k])=>{if($(q)&&$(q).value.trim())d[k]=$(q).value.trim()});imposta({avvisi:d}).then(()=>avviso('Salvato.'))});on('#fp',()=>imposta({parole:[...S.parole,$('#np').value]},true));on('#ff',()=>{const n=$('#fn').value.trim();if(S.fonti.some(f=>f.nome.toLowerCase()==n.toLowerCase()))return avviso('Esiste già una fonte con questo nome.');imposta({fonti:[...S.fonti,{nome:n,url:$('#fu').value}]})})}
cl('#pan',async b=>{const d=b.dataset;if(d.ac)imposta({comuni:[...new Set([...S.comuni,d.ac])],principali:[...S.principali,d.ac]},true);if(d.st)imposta({principali:S.principali.includes(d.st)?S.principali.filter(c=>c!=d.st):[...S.principali,d.st]},true);if(d.pt)imposta({comuni:[...new Set([...S.comuni,...GEO.c.filter(c=>c[1]==d.pt).map(c=>c[0])])]},true);if(d.pn)imposta({comuni:S.comuni.filter(c=>LU[c][1]!=d.pn||S.principali.includes(c))},true);if(d.tc)imposta({comuni:S.comuni.filter(c=>c!=d.tc)},true);if(d.tp)imposta({parole:S.parole.filter((_,i)=>i!=d.tp)},true);if(d.tf)imposta({fonti:S.fonti.filter((_,i)=>i!=d.tf)});
 if(b.id=='tprova'||b.id=='tcol'){b.disabled=true;try{S=await api(b.id=='tcol'?'telegram_collega':'avviso_prova',{});avviso(b.id=='tcol'?'Telegram collegato.':'Messaggio inviato: controlla il telefono.');pannello()}finally{b.disabled=false}}
 if(b.id=='spegni'){clearTimeout(giro);await api('chiudi',{});clearTimeout(giro);document.body.innerHTML='<div class="vuoto" style="grid-column:1/-1"><h3>Programma chiuso</h3><p>Puoi chiudere questa scheda.</p></div>'}});
$('#pan').onchange=e=>{const t=e.target,d=t.dataset;if(d.fo)imposta({fonti:S.fonti.map((f,i)=>i==d.fo?{...f,spenta:!t.checked}:f)});if(d.mo)imposta({motori:{...S.motori,[d.mo]:t.checked}});if(d.av)imposta({avvisi:{[d.av]:t.checked}});if(t.id=='can')imposta({avvisi:{canale:t.value}});if(t.id=='adove')imposta({avvisi:{dove:t.value}});if(t.id=='ore')imposta({ore:+t.value})};
(async()=>{periodo();S=await api('stato');job=S.lavoro;mostra(V);inquadra('tutto');await carica();segui()})();
</script></body></html>
"""


def crea_gestore(prog, porta, spegni):
    ammessi = {f"127.0.0.1:{porta}", f"localhost:{porta}"}

    class Gestore(http.server.BaseHTTPRequestHandler):
        def log_message(self, *a):
            pass

        def manda(self, corpo, tipo="application/json; charset=utf-8", codice=200):
            if not isinstance(corpo, bytes):
                corpo = json.dumps(corpo, ensure_ascii=False).encode()
            self.send_response(codice)
            self.send_header("Content-Type", tipo)
            if len(corpo) > 2000:
                corpo = gzip.compress(corpo, 4)
                self.send_header("Content-Encoding", "gzip")
            self.send_header("Content-Length", str(len(corpo)))
            self.send_header("Cache-Control", "no-store")
            self.send_header("X-Content-Type-Options", "nosniff")
            self.send_header("X-Frame-Options", "DENY")
            self.send_header("Referrer-Policy", "no-referrer")
            self.end_headers()
            self.wfile.write(corpo)

        def permesso(self):
            # Solo questa pagina, da questo computer, puo' comandare il programma.
            return self.headers.get("Host") in ammessi and secrets.compare_digest(self.headers.get("X-Gettone", ""), prog.gettone)

        def do_GET(self):
            u = urllib.parse.urlsplit(self.path)
            if self.headers.get("Host") not in ammessi:
                return self.manda({"errore": "non ammesso"}, codice=403)
            if u.path == "/":
                dati = {"gettone": prog.gettone, "temi": TEMI, "geo": GEO, "versione": VERSIONE}
                testo = json.dumps(dati, ensure_ascii=False).replace("<", "\\u003c")
                return self.manda(PAGINA.replace("/*DATI*/null", testo).encode(), "text/html; charset=utf-8")
            if u.path == "/salute":
                return self.manda({"programma": "osservatorio-rifiuti"})
            if not self.permesso():
                return self.manda({"errore": "Ricarica la pagina: il programma è stato riavviato."}, codice=403)
            if u.path == "/api/stato":
                return self.manda(prog.stato())
            if u.path == "/api/articoli":
                giorni = int(urllib.parse.parse_qs(u.query).get("giorni", ["7"])[0])
                return self.manda(prog.archivio.elenco(max(1, min(3660, giorni))))
            self.manda({"errore": "pagina inesistente"}, codice=404)

        def do_POST(self):
            if not self.permesso():
                return self.manda({"errore": "Ricarica la pagina: il programma è stato riavviato."}, codice=403)
            try:
                lung = int(self.headers.get("Content-Length") or 0)
                if lung > 3_000_000:
                    return self.manda({"errore": "richiesta troppo grande"}, codice=413)
                d = json.loads(self.rfile.read(lung) or b"{}")
                if self.path == "/api/aggiorna":
                    prog.avvia(d.get("giorni", 7))
                elif self.path == "/api/ferma":
                    if prog.lavoro:
                        prog.lavoro.fermare.set()
                elif self.path == "/api/segna":
                    prog.segna(d)
                elif self.path == "/api/imposta":
                    prog.imposta(d)
                elif self.path == "/api/avviso_prova":
                    prog.avvisi.prova()
                elif self.path == "/api/telegram_collega":
                    prog.avvisi.collega_telegram()
                elif self.path == "/api/csv":
                    return self.manda(prog.esporta_csv(d["ids"]), "text/csv; charset=utf-8")
                elif self.path == "/api/chiudi":
                    self.manda({"ok": True})
                    return threading.Thread(target=spegni, daemon=True).start()
                else:
                    return self.manda({"errore": "pagina inesistente"}, codice=404)
                self.manda(prog.stato())
            except RuntimeError as e:
                self.manda({"errore": str(e)[:1].upper() + str(e)[1:]}, codice=400)
            except (ValueError, KeyError, TypeError) as e:
                self.manda({"errore": f"richiesta non valida: {e}"}, codice=400)

    return Gestore


class Servizio(http.server.ThreadingHTTPServer):
    daemon_threads = True
    allow_reuse_address = os.name != "nt"  # su Windows permetterebbe a due copie di usare la stessa porta


def gia_aperto(porta):
    try:
        with urllib.request.build_opener(urllib.request.ProxyHandler({})).open(f"http://127.0.0.1:{porta}/salute", timeout=1) as r:
            return json.loads(r.read()).get("programma") == "osservatorio-rifiuti"
    except Exception:
        return False


def main():
    for flusso in (sys.stdout, sys.stderr):
        if flusso and hasattr(flusso, "reconfigure"):
            flusso.reconfigure(errors="replace")
    if "--aggiorna" in sys.argv:
        prog = Programma()
        ultimo = prog.archivio.leggi("ultimo")
        prog.avvia(min(30, (adesso() - ultimo["fine"]) // 86400 + 2) if ultimo else 7)
        while prog.lavoro.attivo:
            time.sleep(0.5)
        prog.avvisi.controlla()
        s = prog.lavoro.stato()
        print(f"Aggiornamento completato: {s['nuove']} notizie nuove.")
        for n, e in s["errori"].items():
            print(f"  {n}: {e}")
        return
    apri = "--senza-browser" not in sys.argv
    for porta in PORTE:
        if gia_aperto(porta):
            print("Il programma è già aperto: mostro la finestra.")
            if apri:
                webbrowser.open(f"http://127.0.0.1:{porta}/")
            return
    prog, servizio = Programma(), None
    for porta in PORTE:
        try:
            servizio = Servizio(("127.0.0.1", porta), None)
            break
        except OSError:
            continue
    if not servizio:
        sys.exit("Nessuna porta libera tra 8765 e 8774: chiudi le altre copie e riprova.")
    servizio.RequestHandlerClass = crea_gestore(prog, porta, servizio.shutdown)
    threading.Thread(target=prog.orologio, daemon=True).start()
    indirizzo = f"http://127.0.0.1:{porta}/"
    print(f"Osservatorio Rifiuti {VERSIONE}\nAperto nel browser: {indirizzo}\nPer chiudere usa «Chiudi programma» nelle impostazioni, oppure chiudi questa finestra.")
    if apri:
        threading.Timer(0.4, webbrowser.open, (indirizzo,)).start()
    try:
        servizio.serve_forever()
    except KeyboardInterrupt:
        pass
    if prog.lavoro:
        prog.lavoro.fermare.set()


if __name__ == "__main__":
    main()
