# -*- coding: utf-8 -*-
# extraction_freeze.py — deterministic frozen-extraction zip builder (SETCI-RSI-FRZ-001)
# Members: extraction/modules/**/*.ml|.mli (skip .tmp.*) + extraction/rounds/* (fp-skip ledger).
# Determinism: sorted paths, fixed date_time 1980-01-01, ZIP_DEFLATED -> byte-identical reruns
# for identical member bytes. Output: frozen-cache/extraction_frozen.zip + FROZEN-MANIFEST.md.
# Regeneration law (K-rhythm): re-run when accumulated extraction churn exceeds the K threshold;
# each regen rewrites zip+manifest in ONE commit so the yml seed step's pinned-md5 check stays valid.
import zipfile, hashlib, os, sys, io, time
sys.stdout.reconfigure(encoding="utf-8", errors="replace")

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__))) if os.path.basename(os.path.dirname(os.path.abspath(__file__))) == "scripts" else os.path.dirname(os.path.abspath(__file__))
EXTR = os.path.join(REPO, "extraction")
OUT_DIR = os.path.join(REPO, "frozen-cache")
OUT_ZIP = os.path.join(OUT_DIR, "extraction_frozen.zip")

members = []
for root, dirs, files in os.walk(os.path.join(EXTR, "modules")):
    for f in sorted(files):
        if not (f.endswith(".ml") or f.endswith(".mli")):
            continue
        if f.startswith(".tmp.") or f.startswith("tmp"):
            continue
        rel = os.path.relpath(os.path.join(root, f), EXTR).replace("\\", "/")
        members.append(rel)
for root, dirs, files in os.walk(os.path.join(EXTR, "rounds")):
    for f in sorted(files):
        rel = os.path.relpath(os.path.join(root, f), EXTR).replace("\\", "/")
        members.append(rel)
members.sort()

os.makedirs(OUT_DIR, exist_ok=True)
with zipfile.ZipFile(OUT_ZIP, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=6) as z:
    for rel in members:
        src = os.path.join(EXTR, rel)
        info = zipfile.ZipInfo(rel, date_time=(1980, 1, 1, 0, 0, 0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o644 << 16
        with io.open(src, "rb") as fh:
            z.writestr(info, fh.read())

md5 = hashlib.md5(io.open(OUT_ZIP, "rb").read()).hexdigest()
n_mod = sum(1 for m in members if m.startswith("modules/"))
n_rounds = sum(1 for m in members if m.startswith("rounds/"))
manifest = (
    "# FROZEN-MANIFEST (SETCI-RSI-FRZ-001; deterministic; regen via scripts/extraction_freeze.py)\n"
    "zip: frozen-cache/extraction_frozen.zip\n"
    "zip_md5: %s\n"
    "members: %d (modules=%d extraction .ml/.mli, rounds=%d fp-skip ledger files)\n"
    "generated_utc: %s\n"
    "consume: yml seed step verifies zip md5 against this pin, then unzips into sandbox extraction/\n"
    "  (cold face only: sandbox extraction/modules sparse or rounds absent).\n"
    "  gate7 fingerprint-skip then mass-skips unchanged modules per the restored rounds ledger.\n"
    "regen_law: K-rhythm — re-freeze in ONE commit (zip+manifest together) when extraction churn\n"
    "  since last freeze exceeds the threshold; pinned md5 below must always match the zip bytes.\n"
) % (md5, len(members), n_mod, n_rounds, time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()))
io.open(os.path.join(OUT_DIR, "FROZEN-MANIFEST.md"), "w", encoding="utf-8", newline="\n").write(manifest)
print("FREEZE-OK zip=%s md5=%s members=%d (modules=%d rounds=%d) size=%d" % (
    OUT_ZIP, md5, len(members), n_mod, n_rounds, os.path.getsize(OUT_ZIP)))
