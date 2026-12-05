#!/bin/bash
# ci_coqchk_live_parallel.sh — Set full-tree kernel certification, balanced-group
# parallel edition (20261204 port of Main scripts/parallel_chk.sh v3).
#
# Port lineage. The 20261119 K-lane ROUND-ROBIN attempt (the 96-line script this
# file supersedes; preserved in git history) was rolled back after a "missing
# dep zzm2_qpoly" lane anomaly with serial same-tree same-file green. Main
# diagnosed the identical death family on 20261019 as Windows concurrent coqchk
# defects, NOT a sharding semantics problem: mmap shared-load races on one tree
# (four concurrent lanes all died; single shot clean) + Defender scan-window
# collisions on fresh .vo. The old design had both hazards at once: every lane
# ran coqchk on the ONE shared tree and carried hundreds of -admit flags. Main's
# countermeasure suite (per-lane private .vo copies, scan-drain passes,
# staggered lane starts, per-lane user isolation, explicit PID collection) is
# what made four then twelve lanes coexist; this port carries the same suite,
# and -admit is retired entirely (every lane really checks its own disjoint
# target set over the full closure). Desk order 20261204: Set coqchk goes
# parallel like Main but two lanes fewer -- SET_CHK_JOBS defaults to 10 against
# Main's CHK_JOBS=12.
#
# Packing = Main v3 semantics: dependency closures, cost-weighted LPT
# (cost_table.json optional, fail-open to count packing), CAP = ceil(T/K*1.15),
# closure same-lane invariant S = (clmemo[m] - assigned) | {m}, union coverage
# assertion, order.txt registration-surface coverage assertion, degenerate
# guard. One Set delta on the dep pass: coqdep runs in fixed-size batches --
# a whole-tree single command line overflows the Windows CreateProcess limit
# (the same ARG_MAX defect the build precheck hit on 20261203), and batched
# invocations concatenate to the identical dependency graph.
#
# gate2 contract unchanged: per-lane logs merge in group order into
# ConstructiveWorld_Live/_chk_all.log (each lane keeps its own Chicken 9.3.0
# banner; -o preserves per-module Axioms sections), so the gate2 banner grep
# and block-state-machine parser consume the merged log unchanged.
#
# Environment: COQCHK / COQLIB / ROCQLIB (exported by set-ci-core.yml, 9.3
# form-A), SET_CHK_JOBS (default 10), CHK_TREE_COPY (default 1 -- this is the
# Windows certification lane), CHK_COST_TABLE (optional cost json), and
# PCHK_PACK_ONLY=1 (print lane shapes and exit -- packing-only dry run).
set -u

SCRIPT_DIR="$(cd "$(dirname "$0")" 2>/dev/null && pwd)"
LIVE_DIR="${CHK_LIVE_DIR:-$SCRIPT_DIR/../ConstructiveWorld_Live}"
cd "$LIVE_DIR" || { echo "PCHK-PWD-FAIL"; exit 2; }

K_BIN="${COQCHK:-D:/ComplexAnalysis/attn/ocaml_work_20261101/opam-root/default/bin/coqchk.exe}"
JOBS="${SET_CHK_JOBS:-10}"
case "$K_BIN" in
  */bin/coqchk.exe) COQLIB="${COQLIB:-${K_BIN%/coqchk.exe}/../lib/coq}"; export COQLIB ROCQLIB="$COQLIB" ;;
esac
ROCQDEP="${CHK_ROCQDEP:-D:/ComplexAnalysis/attn/ocaml_work_20261101/opam-root/default/bin/coqdep.exe}"

COST_TABLE="${CHK_COST_TABLE:-$SCRIPT_DIR/cost_table.json}"
export CHK_COST_TABLE="$COST_TABLE"
# Python resolution: prefer `python` and reject the WindowsApps Store stub --
# on this machine `python3` resolves to the WindowsApps alias, which passes
# `command -v` but exits rc=49 without running anything (the 20261204 dry-run
# evidence: PCHK-PACK-FAIL with zero python stderr).
PY=""
for _pyc in python python3 py; do
  command -v "$_pyc" >/dev/null 2>&1 || continue
  case "$(command -v "$_pyc")" in *WindowsApps*) continue ;; esac
  PY="$_pyc"; break
done
[ -n "$PY" ] || { echo "PCHK-NO-PYTHON"; exit 2; }

WORK="$PWD/_pchk_tmp_$$"
rm -rf "$WORK"; mkdir -p "$WORK"

echo "::group::PCHK 1/4 module list + coverage assertion"
: > "$WORK/mods.txt"
for f in *.vo; do
  [ -e "$f" ] || continue
  case "$f" in _*) continue ;; esac
  printf '%s\n' "${f%.vo}" >> "$WORK/mods.txt"
done
NMOD=$(wc -l < "$WORK/mods.txt")
[ "$NMOD" -gt 0 ] || { echo "PCHK-NO-MODS"; exit 2; }

covfail=0
while IFS= read -r line; do
  f=$(printf '%s' "$line" | sed 's/#.*//' | tr -d '\r' | tr -d ' ')
  case "$f" in *.v) ;; *) continue ;; esac
  m="${f%.v}"
  case "$m" in _*) continue ;; esac  # serial-era canon: registered _ rows are build-only, outside the certification surface
  if [ ! -f "${m}.vo" ]; then echo "PCHK-COV-NO-VO: order line $f has no .vo (fix the build first)"; covfail=1; continue; fi
  grep -qxF "$m" "$WORK/mods.txt" || { echo "PCHK-COV-EXCLUDED: order line $m not in the certification surface"; covfail=1; }
done < order.txt
[ "$covfail" -eq 0 ] || { echo "PCHK-COVERAGE-FAIL: registration coverage assertion red -- fail-loud"; exit 2; }
echo "::endgroup::"

echo "::group::PCHK 2/4 dependency graph (batched) + balanced packing"
# Batched coqdep: per-file output lines concatenate to the identical graph, and
# no single command line ever approaches the Windows 32K CreateProcess wall.
: > "$WORK/deps.txt"
dep_args=(*.v)
dep_batch=150
dep_rc=0
for ((di=0; di<${#dep_args[@]}; di+=dep_batch)); do
  dep_chunk=("${dep_args[@]:di:dep_batch}")
  dout="$("$ROCQDEP" -Q . "" "${dep_chunk[@]}" 2>&1)"; drc=$?
  [ "$drc" -ne 0 ] && dep_rc=$drc
  printf '%s\n' "$dout" >> "$WORK/deps.txt"
done
if [ "$dep_rc" -ne 0 ]; then
  echo "PCHK-DEP-RED: coqdep rc=$dep_rc (batched) -- packing would run on a broken graph, fail-loud"
  tail -5 "$WORK/deps.txt"
  exit 2
fi
[ -s "$WORK/deps.txt" ] || echo "PCHK-WARN-EMPTYDEP: coqdep zero output (closures degrade to self-only -- recorded; the coverage gate above stays authoritative)"

CHK_JOBS="$JOBS" "$PY" - "$WORK/mods.txt" "$WORK/deps.txt" > "$WORK/groups.txt" <<'PYEOF'
import sys, os, math, json, statistics
from collections import defaultdict
mods_f, deps_f = sys.argv[1], sys.argv[2]
allm = [l.strip() for l in open(mods_f, encoding='utf-8', errors='replace') if l.strip()]
allset = set(allm)
deps = defaultdict(set)
for line in open(deps_f, encoding='utf-8', errors='replace'):
    if ':' not in line:
        continue
    left, right = line.split(':', 1)
    vt = [t for t in left.split() if t.endswith('.vo')]
    if not vt:
        continue
    src = vt[0].replace('\\', '/')
    if src.endswith('.vo'):
        src = src[:-3]
    if src not in allset:
        continue
    for t in right.split():
        if t.endswith('.vo') and not t.startswith('/'):
            d = t.replace('\\', '/').split('/')[-1][:-3]
            if d != src and d in allset:
                deps[src].add(d)
def closure(m):
    seen = set(); st = [m]
    while st:
        x = st.pop()
        if x in seen:
            continue
        seen.add(x)
        st.extend(deps.get(x, ()))
    return seen
clmemo = {m: closure(m) for m in allm}
N = len(allm)
K = max(1, int(os.environ.get('CHK_JOBS', '10')))
if N > 200 and K < 2:
    sys.stderr.write('PCHK-DEGENERATE: NMOD=%d but CHK_JOBS=%d (degenerate single pass forbidden)\n' % (N, K))
    sys.exit(2)
COST_TABLE_PATH = os.environ.get('CHK_COST_TABLE', '')
cost = {}
MED = 1
cost_mode = 'count-fallback(weight=1)'
if COST_TABLE_PATH and os.path.isfile(COST_TABLE_PATH):
    try:
        with open(COST_TABLE_PATH, encoding='utf-8') as fh:
            _doc = json.load(fh)
        _tbl = {m: int(s) for m, s in (_doc.get('modules') or {}).items()
                if isinstance(s, (int, float)) and s > 0}
        if _tbl:
            cost = _tbl
            _med = (_doc.get('sources') or {}).get('src2_mtime_diff', {}).get('median_all_valid_s')
            if isinstance(_med, (int, float)) and _med > 0:
                MED = int(round(_med))
            else:
                MED = int(round(statistics.median(_tbl.values())))
            cost_mode = 'cost-table(seconds)'
        else:
            sys.stderr.write('PCHK-COST-TABLE-EMPTY: no usable entries in %s -> count fallback (weight=1)\n'
                             % COST_TABLE_PATH)
    except Exception as exc:
        sys.stderr.write('PCHK-COST-TABLE-BROKEN: %s (%s) -> count fallback (weight=1)\n'
                         % (COST_TABLE_PATH, exc))
else:
    sys.stderr.write('PCHK-COST-TABLE-MISSING: %s -> count fallback (weight=1)\n' % COST_TABLE_PATH)
def mcost(m):
    return cost.get(m, MED)
TOTAL = sum(mcost(m) for m in allm)
CAP = math.ceil(TOTAL / K * 1.15)
ccost = {m: sum(mcost(x) for x in clmemo[m]) for m in allm}
items = sorted(((ccost[m], m) for m in allm), reverse=True)
loads = [0] * K
groups = [[] for _ in range(K)]
assigned = set()
for sz, m in items:
    if m in assigned:
        continue
    S = (clmemo[m] - assigned) | {m}
    scost = sum(mcost(x) for x in S)
    best = -1; bestload = None
    for i in range(K):
        nl = loads[i] + scost
        if nl <= CAP and (bestload is None or nl < bestload):
            best = i; bestload = nl
    if best < 0:
        best = min(range(K), key=lambda i: loads[i])
    groups[best].extend(sorted(S))
    loads[best] += scost
    assigned.update(S)
for m in sorted(allset - assigned):
    i = min(range(K), key=lambda i: loads[i])
    groups[i].append(m)
    loads[i] += mcost(m)
    assigned.add(m)
if assigned != allset:
    sys.stderr.write('PCHK-UNION-BROKEN: union coverage assertion red assigned=%d allset=%d\n' % (len(assigned), len(allset)))
    sys.exit(2)
for gi, g in enumerate(groups):
    uni = set()
    for m in g:
        uni |= clmemo[m]
    gcost = sum(mcost(m) for m in g)
    sys.stderr.write('PCHK-PACK: group=%d listed=%d closure_union=%d cost_s=%d argv_chars=%d\n'
                     % (gi + 1, len(g), len(uni), gcost, sum(len(m) + 1 for m in g)))
sys.stderr.write('PCHK-PACK-SUM: mode=%s K=%d total_cost_s=%d makespan_cost_s=%d median_default_s=%d lane_costs=%s\n'
                 % (cost_mode, K, TOTAL, max(loads), MED, ','.join(str(x) for x in loads)))
sys.stdout.reconfigure(newline='\n')
for g in groups:
    print('\x1f'.join(sorted(g)))
PYEOF
[ $? -eq 0 ] || { echo "PCHK-PACK-FAIL: packing assertions red (see stderr above) -- fail-loud"; exit 2; }
[ -s "$WORK/groups.txt" ] || { echo "PCHK-NO-GROUPS: grouping output 0 bytes -- fail-loud"; exit 2; }
NGRP=$(wc -l < "$WORK/groups.txt")
if [ "${PCHK_PACK_ONLY:-0}" = "1" ]; then echo "PCHK_PACK_ONLY: $NGRP groups packed -- dry exit 0"; exit 0; fi
echo "::endgroup::"

echo "::group::PCHK 3/4 per-lane vo copies + scan-drain"
LANE_ARR=()
if [ "${CHK_TREE_COPY:-1}" = "1" ]; then
  echo "PCHK: materializing per-lane vo copies (Windows concurrent-mmap defect countermeasure)"
  for c in $(seq 0 $((JOBS-1))); do
    rm -rf "$WORK/vo_g$c"; mkdir -p "$WORK/vo_g$c"
    cp ./*.vo "$WORK/vo_g$c"/ 2>/dev/null || true
    LANE_ARR+=("$WORK/vo_g$c")
  done
fi
if [ "${CHK_TREE_COPY:-1}" = "1" ] && [ -n "${LANE_ARR[*]:-}" ]; then
  for pass in 1 2 3 4; do
    miss=0
    for d in "${LANE_ARR[@]}"; do
      while IFS= read -r f; do
        head -c 16 "$f" >/dev/null 2>&1 || { miss=$((miss+1)); sleep 1; }
      done < <(find "$d" -name '*.vo' 2>/dev/null)
    done
    echo "PCHK scan-drain pass=$pass pending=$miss"
    [ "$miss" -eq 0 ] && break
  done
fi
echo "::endgroup::"

echo "::group::PCHK 4/4 K-lane certification"
PCHK_BC_ARGS="-bytecode-compiler yes"
i=0
LANE_PIDS=()
while IFS= read -r grp; do
  [ -n "$grp" ] || continue
  mods=$(printf '%s' "$grp" | tr '\037\r' '  ' | tr '/' '.')
  nm=$(printf '%s' "$mods" | wc -w | tr -d ' ')
  echo "PCHK group $((i+1)): $nm modules"
  if [ "${PCHK_PACK_ONLY:-0}" = "1" ]; then i=$((i+1)); continue; fi
  ldir="${LANE_ARR[$i]:-}"
  if [ -n "$ldir" ] && [ -d "$ldir" ]; then
    ( sleep $((i*45)); export USER="lane$$-$i" USERNAME="lane$$-$i"; cd "$ldir" && "$K_BIN" -o $PCHK_BC_ARGS -Q . "" $mods > "$WORK/g$i.log" 2>&1; echo $? > "$WORK/g$i.rc" ) &
  else
    ( sleep $((i*45)); export USER="lane$$-$i" USERNAME="lane$$-$i"; "$K_BIN" -o $PCHK_BC_ARGS -Q . "" $mods > "$WORK/g$i.log" 2>&1; echo $? > "$WORK/g$i.rc" ) &
  fi
  LANE_PIDS+=($!)
  i=$((i+1))
done < "$WORK/groups.txt"
echo "::endgroup::"
NGRP=$i
[ "$NGRP" -gt 0 ] || { echo "PCHK-NO-LANES: zero usable groups -- fail-loud"; exit 2; }

echo "[PCHK-MON] $NGRP lanes launched -- heartbeat every ${PCHK_MON_SEC:-30}s (console only)"
MON_T0=$(date +%s); MON_PREV=0
(
  while :; do
    sleep "${PCHK_MON_SEC:-30}"
    el=$(( $(date +%s) - MON_T0 ))
    rcdone=0; line=""
    for k in $(seq 0 $((NGRP-1))); do
      if [ -f "$WORK/g$k.rc" ]; then
        rcdone=$((rcdone+1))
        line="$line g$k=DONE(rc=$(cat "$WORK/g$k.rc"))"
      else
        lc=$(grep -c 'checking' "$WORK/g$k.log" 2>/dev/null)
        lc=${lc:-0}
        lm=$(tail -n 1 "$WORK/g$k.log" 2>/dev/null | sed 's/.*checking cst://;s/^[[:space:]]*//' | cut -c1-42)
        line="$line g$k:${lc}L:${lm}"
      fi
    done
    echo "[PCHK-MON t=${el}s]${line} (done=${rcdone}/${NGRP})"
    if [ "$rcdone" -gt "$MON_PREV" ]; then
      echo "[PCHK-MON] milestone: ${rcdone}/${NGRP} lanes finished at t=${el}s"
      MON_PREV=$rcdone
    fi
  done
) &
MON_PID=$!
wait "${LANE_PIDS[@]}"
kill "$MON_PID" 2>/dev/null || true
wait "$MON_PID" 2>/dev/null || true

retry_done=0
for j in $(seq 0 $((NGRP-1))); do
  rc=$(cat "$WORK/g$j.rc" 2>/dev/null || echo 1)
  if [ "$rc" -ne 0 ] && [ "$retry_done" -eq 0 ]; then
    retry_done=1
    echo "PCHK retry: group $((j+1)) rc=$rc -- single retry after 60s settle"
    sleep 60
    ldir="${LANE_ARR[$j]:-}"
    mods=$(sed -n "$((j+1))p" "$WORK/groups.txt" | tr '\037\r' '  ' | tr '/' '.')
    if [ -n "$ldir" ] && [ -d "$ldir" ]; then
      ( export USER="lane$$-r$j" USERNAME="lane$$-r$j"; cd "$ldir" && "$K_BIN" -o $PCHK_BC_ARGS -Q . "" $mods > "$WORK/g$j.log" 2>&1; echo $? > "$WORK/g$j.rc" ) &
    else
      ( export USER="lane$$-r$j" USERNAME="lane$$-r$j"; "$K_BIN" -o $PCHK_BC_ARGS -Q . "" $mods > "$WORK/g$j.log" 2>&1; echo $? > "$WORK/g$j.rc" ) &
    fi
  fi
done
wait "${LANE_PIDS[@]}"

: > _chk_all.log
rc_total=0
for j in $(seq 0 $((NGRP-1))); do
  rc=$(cat "$WORK/g$j.rc" 2>/dev/null || echo 1)
  if [ "$rc" -ne 0 ]; then
    rc_total=1
    echo "::error::PCHK lane g$j FAILED (rc=$rc) -- last module: $(tail -n 1 "$WORK/g$j.log" 2>/dev/null | sed 's/.*checking cst://;s/^[[:space:]]*//' | cut -c1-60)"
  fi
  cat "$WORK/g$j.log" >> _chk_all.log 2>/dev/null || rc_total=1
done
grep -q "Modules were successfully checked" _chk_all.log || rc_total=1

tail -5 _chk_all.log
if [ -n "${GITHUB_STEP_SUMMARY:-}" ] && [ -w "$GITHUB_STEP_SUMMARY" ]; then
  {
    echo "### coqchk certification (parallel K=$NGRP, $NMOD modules listed)"
    echo ""
    echo "| lane | status | checking lines |"
    echo "|---|---|---|"
    for j in $(seq 0 $((NGRP-1))); do
      rc=$(cat "$WORK/g$j.rc" 2>/dev/null || echo 1)
      lc=$(grep -c 'checking' "$WORK/g$j.log" 2>/dev/null); lc=${lc:-0}
      if [ "$rc" -eq 0 ]; then st="PASS"; else st="FAIL(rc=$rc)"; fi
      echo "| g$j | $st | $lc |"
    done
  } >> "$GITHUB_STEP_SUMMARY"
fi
if [ "$rc_total" -eq 0 ]; then
  echo "COQCHK_ALL_PASS (parallel, $NGRP groups, $NMOD modules)"
  exit 0
fi
echo "COQCHK_FAIL (parallel; merged=_chk_all.log, per-group=$WORK/g*.log)"
exit 1
