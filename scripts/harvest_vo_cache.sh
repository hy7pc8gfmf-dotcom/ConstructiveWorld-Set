#!/bin/bash
# harvest_vo_cache.sh -- ingest compile products into a trust-cache tree under
# the content-addressed admission rules (20261205 design ruling: per-file
# self-certification is decoupled from whole-run green; see
# ci-ops-whitepaper-universal section on the vo trust cache).
#
# Admission gates (all four must pass, per file):
#   G1 own-md5   : md5(<stem>.v) in the INTO tree equals md5 of the .v the
#                  product was built from (via the sidecar's first token).
#   G2 header    : the .vo's first 8 bytes are the Rocq 9.3 magic
#                  43 6f 71 21 00 01 60 bc (cross-generation ban).
#   G3 registry  : the stem has a row in the INTO tree's order.txt
#                  (unregistered products are the #220 lesson: frozen .vo
#                  whose upstream gets rebuilt -> inconsistent assumptions).
#   G4 sidecar   : a sidecar exists next to the product and its own-md5
#                  matches G1. Sidecars are written by the build loop ONLY on
#                  rc=0, so sidecar presence is the rc=0 certificate; a product
#                  without one is unproven and rejected.
#
# Ingest side hygiene (both inherited from the seed step's purge rules):
#   --purge      : in the INTO tree, remove .vo whose .v is absent (ghost)
#                  or whose stem has no order row (unregistered).
#   --ledger <f> : append one line per ingested file plus a run summary.
#
# Usage:
#   harvest_vo_cache.sh --from <products-dir> --into <tree-root> \
#     [--source <label>] [--ledger <file>] [--purge] [--dry-run]
#   <products-dir> must contain ConstructiveWorld_Live/*.vo(+.vobuild.md5)
#   <tree-root>    is the tree whose ConstructiveWorld_Live receives them.
#
# Conflicts: if the INTO tree already has a .vo for the stem, the product is
# ingested only when the existing sidecar's own-md5 differs from the current
# .v md5 (i.e. the cache is stale) while the product's matches (i.e. the
# product is current). Equal fingerprints are a no-op. The cache never
# regresses to an older generation.
set -u

FROM=""; INTO=""; SOURCE="harvest"; LEDGER=""; PURGE=0; DRY=0
while [ $# -gt 0 ]; do
  case "$1" in
    --from) FROM="$2"; shift 2 ;;
    --into) INTO="$2"; shift 2 ;;
    --source) SOURCE="$2"; shift 2 ;;
    --ledger) LEDGER="$2"; shift 2 ;;
    --purge) PURGE=1; shift ;;
    --dry-run) DRY=1; shift ;;
    *) echo "USAGE-ERROR: unknown arg $1"; exit 2 ;;
  esac
done
[ -n "$FROM" ] && [ -n "$INTO" ] || { echo "USAGE-ERROR: --from/--into required"; exit 2; }
FD="$FROM/ConstructiveWorld_Live"; TD="$INTO/ConstructiveWorld_Live"
[ -d "$FD" ] && [ -d "$TD" ] || { echo "USAGE-ERROR: ConstructiveWorld_Live missing under --from/--into"; exit 2; }
ORDER="$TD/order.txt"
[ -f "$ORDER" ] || { echo "USAGE-ERROR: order.txt missing in INTO tree"; exit 2; }

# registered stems (comment/blank-tolerant, anchor-stripped -- same parse as the CI seed purge)
REG="/tmp/harvest_reg_$$"
tr -d '\r' < "$ORDER" | grep -v '^#' | grep -v '^[[:space:]]*$' | sed 's/#.*//' | sed 's/[[:space:]]*$//' > "$REG"

MAGIC='436f7121000160bc'
ing=0; rej=0; same=0; purged=0
[ -n "$LEDGER" ] && printf '[harvest %s] source=%s from=%s\n' "$(date +%Y%m%dT%H%M%S)" "$SOURCE" "$FROM" >> "$LEDGER"

for vo in "$FD"/*.vo; do
  [ -e "$vo" ] || break
  stem=$(basename "$vo" .vo)
  f="$FD/_$stem.vobuild.md5"
  vsrc="$FD/$stem.v"
  # provenance sidecar in FROM (written at compile time, rc=0 certificate)
  if [ ! -f "$f" ]; then rej=$((rej+1)); [ -n "$LEDGER" ] && printf '  REJECT %s no-sidecar\n' "$stem" >> "$LEDGER"; continue; fi
  prov=$(awk 'NR==1{print $1}' "$f")
  # G1: provenance own-md5 must equal the INTO tree's current .v md5
  if [ ! -f "$TD/$stem.v" ]; then rej=$((rej+1)); [ -n "$LEDGER" ] && printf '  REJECT %s no-v-in-into\n' "$stem" >> "$LEDGER"; continue; fi
  cur=$(md5sum "$TD/$stem.v" | cut -d' ' -f1)
  if [ "$prov" != "$cur" ]; then rej=$((rej+1)); [ -n "$LEDGER" ] && printf '  REJECT %s v-md5-mismatch(prov=%s cur=%s)\n' "$stem" "$prov" "$cur" >> "$LEDGER"; continue; fi
  # G3: registry row
  if ! grep -qxF "$stem.v" "$REG"; then rej=$((rej+1)); [ -n "$LEDGER" ] && printf '  REJECT %s unregistered\n' "$stem" >> "$LEDGER"; continue; fi
  # G2: 9.3 vo header magic
  if [ "$(head -c 8 "$vo" | od -An -tx1 | tr -d ' \n')" != "$MAGIC" ]; then rej=$((rej+1)); [ -n "$LEDGER" ] && printf '  REJECT %s header-magic\n' "$stem" >> "$LEDGER"; continue; fi
  # conflict policy vs existing cache entry
  sc="$TD/_$stem.vobuild.md5"
  if [ -f "$TD/$stem.vo" ] && [ -f "$sc" ]; then
    have=$(awk 'NR==1{print $1}' "$sc")
    if [ "$have" = "$cur" ]; then same=$((same+1)); continue; fi
  fi
  if [ "$DRY" -eq 1 ]; then ing=$((ing+1)); [ -n "$LEDGER" ] && printf '  WOULD-INGEST %s\n' "$stem" >> "$LEDGER"; continue; fi
  # v5 six-clause E-3 (EXTRACT-DESIGN-001 20261221): same-volume temp+mv
  # admission - a torn write never lands in the trust cache under its name.
  cp -f "$vo" "$TD/.tmp.$$.$stem.vo" && mv -f "$TD/.tmp.$$.$stem.vo" "$TD/$stem.vo"
  cp -f "$f" "$TD/.tmp.$$.$stem.md5" && mv -f "$TD/.tmp.$$.$stem.md5" "$sc"
  ing=$((ing+1))
  [ -n "$LEDGER" ] && printf '  INGEST %s v=%s\n' "$stem" "$cur" >> "$LEDGER"
done

if [ "$PURGE" -eq 1 ] && [ "$DRY" -eq 0 ]; then
  for vo in "$TD"/*.vo; do
    [ -e "$vo" ] || break
    stem=$(basename "$vo" .vo)
    if [ ! -f "$TD/$stem.v" ]; then rm -f "$vo" "$TD/_$stem.vobuild.md5"; purged=$((purged+1)); [ -n "$LEDGER" ] && printf '  PURGE-GHOST %s\n' "$stem" >> "$LEDGER"; continue; fi
    grep -qxF "$stem.v" "$REG" || { rm -f "$vo" "$TD/_$stem.vobuild.md5"; purged=$((purged+1)); [ -n "$LEDGER" ] && printf '  PURGE-UNREG %s\n' "$stem" >> "$LEDGER"; }
  done
fi

rm -f "$REG"
echo "HARVEST-SUMMARY: ingested=$ing rejected=$rej identical=$same purged=$purged (dry=$DRY)"
[ -n "$LEDGER" ] && printf '[harvest summary] ingested=%d rejected=%d identical=%d purged=%d dry=%d\n' "$ing" "$rej" "$same" "$purged" "$DRY" >> "$LEDGER"
exit 0
