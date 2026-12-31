# Osservatorio Rifiuti sul telefono

GitHub cerca le notizie sei volte al giorno e pubblica l'app. Il computer può restare spento.
La pagina è pubblica: chi ha il link può aprirla. Non scrivere informazioni riservate in `configurazione.json`.

## Installazione
1. Su github.com crea un account gratuito, poi un nuovo repository **Public** di nome `osservatorio-rifiuti`, spuntando **Add a README file**.
2. Nel repository apri **Settings > Pages** e alla voce **Source** scegli **GitHub Actions**.
3. Torna alla pagina del repository, scegli **Add file > Upload files** e trascina il **contenuto** di questa cartella, compresa la cartella `.github`. Premi **Commit changes**.
4. Apri **Actions**: la prima ricerca parte da sola. Quando diventa verde, l'app è su `https://TUONOME.github.io/osservatorio-rifiuti/`.
5. Apri il link dal telefono. iPhone: da Safari, Condividi > Aggiungi alla schermata Home. Android: menu > Installa app.

## Notifiche
1. Apri l'app installata, vai in **Avvisi**, premi **Attiva notifiche** e copia il codice.
2. Su GitHub: **Settings > Secrets and variables > Actions > New repository secret**. Nome `NOTIFICHE`, valore il codice.
   Per più telefoni metti un codice per riga. I codici vanno solo lì, mai in un file.

## Modifiche
- Comuni, parole seguite, testate e regole degli avvisi: `configurazione.json`.
- Orari: la riga `cron` in `.github/workflows/aggiorna.yml`.
