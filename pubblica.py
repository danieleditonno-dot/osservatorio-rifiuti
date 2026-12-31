"""Cerca le notizie e prepara l'app per il telefono. Lo esegue GitHub a orari fissi (.github/workflows/aggiorna.yml)."""
import base64
import json
import os
import shutil
import sys
import urllib.parse
from pathlib import Path

QUI = Path(__file__).resolve().parent
os.environ.setdefault("OSSERVATORIO_DIR", str(QUI / "stato"))
import osservatorio as o  # noqa: E402


class AvvisiPush(o.Avvisi):
    """Stesse regole degli avvisi del programma, ma con le notifiche dell'app."""

    def __init__(self, archivio, scelte, codici):
        super().__init__(archivio)
        self.fisse, self.codici = scelte, codici

    def invia(self):
        s = {**o.AVVISI_BASE, **self.fisse, "da": self.a.leggi("push_da", 0)}
        if not self.codici or not s["da"]:
            return "notifiche non attive"
        if s["notte"] and not 7 <= o.datetime.now().hour < 22:
            return "notte: rimando al mattino"
        voci = self.da_inviare(s)
        if not voci:
            return "nessuna novità da segnalare"
        r, t, luoghi = voci[0]
        luogo = ", ".join(luoghi[:2]) or "Settore"
        n = len(voci)
        messaggio = {"titolo": luogo if n == 1 else f"{n} notizie nuove", "testo": (r["titolo"] if n == 1 else f"{luogo}: {r['titolo']}")[:180]}
        if n > 1:
            messaggio["testo"] += "\n" + "\n".join(f"{', '.join(v[2][:1]) or 'Settore'}: {v[0]['titolo']}"[:110] for v in voci[1:3])
        riusciti = sum(self.manda(c, messaggio) for c in self.codici)
        if riusciti:
            with self.a.lock, self.a.db:
                self.a.db.executemany("UPDATE articoli SET avvisato=1 WHERE gruppo=?", [(v[0]["gruppo"],) for v in voci])
        return f"{n} notizie segnalate a {riusciti} telefoni su {len(self.codici)}"

    @staticmethod
    def manda(codice, messaggio):
        from pywebpush import webpush
        try:
            c = json.loads(base64.urlsafe_b64decode(codice + "=" * (-len(codice) % 4)))
            indirizzo = urllib.parse.urlsplit(c["e"])
            if indirizzo.scheme != "https":
                raise ValueError
            webpush({"endpoint": c["e"], "keys": {"p256dh": c["p"], "auth": c["a"]}}, json.dumps(messaggio, ensure_ascii=False),
                    vapid_private_key=c["d"], timeout=20, ttl=43200,
                    vapid_claims={"sub": f"https://{os.environ.get('GITHUB_REPOSITORY_OWNER', 'osservatorio').lower()}.github.io", "aud": f"https://{indirizzo.netloc}"})
            return True
        except Exception as e:  # il registro di GitHub e' pubblico: si scrive solo il tipo di errore
            stato = getattr(getattr(e, "response", None), "status_code", "")
            print(f"  Un telefono non ha ricevuto la notifica ({type(e).__name__} {stato}). Se è 404 o 410 va riattivata dall'app.")
            return False


def main():
    conf = json.loads((QUI / "configurazione.json").read_text(encoding="utf-8"))
    prog = o.Programma()
    a = prog.archivio
    principali = [c for c in conf["principali"] if c in o.LUOGHI][: o.MASSIMO_PRINCIPALI]
    ignoti = [c for c in conf["principali"] + conf.get("altri_comuni", []) if c not in o.LUOGHI]
    if ignoti:
        print("Comuni non riconosciuti, controlla come sono scritti:", ", ".join(ignoti))
    comuni = sorted(set(principali) | {c for c, l in o.LUOGHI.items() if l["prov"] in conf["province_intere"] or c in conf.get("altri_comuni", [])})
    fonti = o.FONTI_INIZIALI + conf.get("altre_fonti", [])
    if (a.comuni, a.principali, a.parole) != (comuni, principali, conf["parole"]):
        a.scrivi("comuni", comuni)
        a.scrivi("principali", principali)
        a.scrivi("parole", conf["parole"])
        a.riclassifica()
    a.scrivi("fonti", fonti)
    giorni, ultimo = int(conf.get("giorni", 30)), a.leggi("ultimo")
    lavoro = o.Aggiornamento(a, min(giorni, (o.adesso() - ultimo["fine"]) // 86400 + 2) if ultimo else giorni)
    lavoro.run()
    s = lavoro.stato()
    print(f"Lette {s['lette']} notizie, {s['nuove']} nuove.")
    for n, e in sorted(lavoro.esiti.items()):
        print(f"  {n}: {e['n']} notizie, {e['ok']} richieste riuscite, {e['ko']} fallite" + (f" ({e['errore']})" if e["errore"] else ""))

    codici = [c.strip() for c in os.environ.get("NOTIFICHE", "").split() if len(c.strip()) > 80]
    print("Notifiche:", AvvisiPush(a, conf.get("avvisi", {}), codici).invia())
    if not a.leggi("push_da"):
        a.scrivi("push_da", o.adesso())  # le notizie del primo giro non si segnalano

    with a.lock, a.db:  # l'archivio non cresce all'infinito
        a.db.execute("DELETE FROM articoli WHERE data<?", (o.adesso() - (giorni + 5) * 86400,))
    articoli = [{k: v for k, v in x.items() if k not in ("le", "sa", "na")} for x in a.elenco(giorni)]
    if not articoli:
        sys.exit("Nessuna notizia trovata: lascio online la versione precedente.")
    sito = QUI / "sito"
    shutil.rmtree(sito, ignore_errors=True)
    shutil.copytree(QUI / "app", sito)
    scrivi = lambda nome, d: (sito / nome).write_text(json.dumps(d, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    scrivi("geo.json", {**o.GEO, "temi": o.TEMI})
    esiti = {n: {"n": e["n"], "ok": e["ok"], "ko": e["ko"], "errore": e["errore"]} for n, e in lavoro.esiti.items()}
    scrivi("dati.json", {"ora": o.adesso(), "inizio": lavoro.inizio, "giorni": giorni, "comuni": comuni, "principali": principali,
                         "parole": conf["parole"], "esiti": esiti, "articoli": articoli})
    a.db.execute("PRAGMA wal_checkpoint(TRUNCATE)")
    a.db.close()
    print(f"App pronta con {len(articoli)} notizie.")


if __name__ == "__main__":
    main()
