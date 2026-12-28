#!/usr/bin/env bash
# CI coqchk certification for the single ConstructiveWorld_Live tree — PARALLEL (K lanes).
# Canon: whitepaper v1.3 section 8 (bytecode flag mandatory) + Main parallel_chk pattern
# (root-grouped lanes; each lane checks a disjoint target set and ADMITS every other
# module, so the whole tree is kernel-checked exactly once across lanes).
#
# Selection:
#   SET_CHK_JOBS unset or <=1  -> exact legacy serial behavior (ci_coqchk_live.sh path)
#   SET_CHK_JOBS=K (>=2)       -> K parallel lanes (round-robin partition of the module
#                                 roster; per-lane logs merged into ConstructiveWorld_Live/
#                                 _chk_all.log preserving per-lane Chicken banner + Axioms
#                                 sections, so gate2's banner grep and the block-state-machine
#                                 parser consume the merged log unchanged).
# 【ANCH-INHERIT-001 C-1 coqchk 双通道（20261229）】
#   COQCHK_MODULES_FILE set (non-empty) -> lanes distribute ONLY the listed modules
#   (the incremental reverify set decided by scripts/coqchk_incremental.py; one module
#   name per line). Absent/unset -> default full-tree roster, byte-identical to the
#   pre-dual-channel behavior. After ALL lanes pass (both serial and parallel path),
#   the verdict ledger extraction/coqchk/verdict_ledger.json is merged ATOMICALLY
#   (same-volume tmp + rename inside scripts/coqchk_incremental.py merge): reverified
#   modules are re-stamped {vo_md5, verdict:'ok', run:$RUN_ID}; inherited modules keep
#   their entries untouched (inheritance = last kernel-check still bit-valid via vo md5
#   equality). Stdout gains the contract line:
#     COQCHK-INCREMENTAL reverify=N inherited=M
#   Ledger merge failure after a passing certification = step failure (fail-loud: the
#   P-2 acceptance greps the marker; a silently skipped merge would poison inheritance).
# Fallback contract identical to the serial script: _chk_all.log + COQCHK_EXIT + banner
# grep + gate2 parser all keep their meaning; any lane failure = step failure (fail-loud).
set -u
# Form A (Rocq 9.3 migration wave, 20261102): COQCHK env-overridable, COQLIB/ROCQLIB
# derive via the SW2 same-root rule. Defaults keep the 9.1 platform byte-for-byte.
COQCHK="${COQCHK:-D:/ComplexAnalysis/attn/ocaml_work_20261101/opam-root/default/bin/coqchk.exe}"
case "$COQCHK" in
  */bin/coqchk.exe) _root="${COQCHK%/bin/coqchk.exe}"; export COQLIB="${COQLIB:-$_root/lib/coq}"; export ROCQLIB="${ROCQLIB:-$COQLIB}" ;;
  *) export COQLIB="${COQLIB:-C:/Rocq-Platform~9.1~2026.01/lib/coq}"; export ROCQLIB="${ROCQLIB:-$COQLIB}" ;;
esac
cd "$(dirname "$0")/.." || exit 1
log="ConstructiveWorld_Live/_chk_all.log"
RUN_ID="${GITHUB_RUN_ID:-0}"
# ANCH-INHERIT-001: atomic verdict-ledger merge after all lanes pass (both paths).
merge_verdict_ledger() {
  margs=(merge --tree ConstructiveWorld_Live
         --ledger extraction/coqchk/verdict_ledger.json
         --run-id "$RUN_ID")
  [ -n "${COQCHK_MODULES_FILE:-}" ] && margs+=(--modules-file "$COQCHK_MODULES_FILE")
  mout="$(python scripts/coqchk_incremental.py "${margs[@]}")" \
    || { echo "COQCHK-LEDGER-MERGE-FAIL: verdict ledger merge errored (rc=$?); certification stayed green but bookkeeping must not silently skip (fail-loud)"; exit 1; }
  echo "$mout"
  echo "$mout" | grep -q "COQCHK-INCREMENTAL reverify=" \
    || { echo "COQCHK-LEDGER-MARKER-ABSENT: merge output missing the COQCHK-INCREMENTAL contract line (fail-loud)"; exit 1; }
}
mods=()
if [ -n "${COQCHK_MODULES_FILE:-}" ]; then
  # ANCH-INHERIT-001 incremental channel: distribute only the decided reverify set.
  [ -f "$COQCHK_MODULES_FILE" ] || { echo "COQCHK-FAIL: COQCHK_MODULES_FILE=$COQCHK_MODULES_FILE not found (decision step bug)"; exit 1; }
  while IFS= read -r line; do
    line="${line%$'\r'}"
    [ -z "$line" ] && continue
    case "$line" in \#*) continue ;; esac
    [ -e "ConstructiveWorld_Live/$line.vo" ] \
      || { echo "COQCHK-FAIL: COQCHK_MODULES_FILE lists '$line' but its .vo is absent (build surface mismatch)"; exit 1; }
    mods+=("$line")
  done < "$COQCHK_MODULES_FILE"
  [ "${#mods[@]}" -gt 0 ] \
    || { echo "COQCHK-FAIL: COQCHK_MODULES_FILE=${COQCHK_MODULES_FILE} parsed to zero modules"; exit 1; }
  echo "coqchk module selection: modules-file=${COQCHK_MODULES_FILE} modules=${#mods[@]} (ANCH-INHERIT-001 incremental channel)"
else
  for vo in ConstructiveWorld_Live/*.vo; do
    [ -e "$vo" ] || { echo "COQCHK-FAIL: no .vo products in ConstructiveWorld_Live (build step missing?)"; exit 1; }
    b="$(basename "$vo" .vo)"
    case "$b" in _*) continue ;; esac
    mods+=("$b")
  done
fi
if [ "${#mods[@]}" -eq 0 ]; then
  echo "COQCHK-FAIL: zero certifiable modules"
  exit 1
fi
K="${SET_CHK_JOBS:-10}"
case "$K" in ''|*[!0-9]*) K=1 ;; esac
[ "$K" -ge 1 ] || K=1
n="${#mods[@]}"
if [ "$K" -le 1 ] || [ "$K" -ge "$n" ]; then
  echo "coqchk modules (${n}) serial (SET_CHK_JOBS=${K})"
  "$COQCHK" -o -bytecode-compiler yes -Q "ConstructiveWorld_Live" "" "${mods[@]}" > "$log" 2>&1
  rc=$?
  echo "COQCHK_EXIT=$rc"
  if [ "$rc" -eq 0 ] && grep -q "Modules were successfully checked" "$log"; then
    merge_verdict_ledger
    echo "COQCHK_ALL_PASS"
    exit 0
  fi
  echo "COQCHK_ALL_FAIL: see $log"
  tail -30 "$log"
  exit 1
fi
# ---- parallel path (K lanes, round-robin partition, -norec targets, deps admitted) ----
echo "coqchk parallel: modules=${n} lanes=${K} (SET_CHK_JOBS)"
lane_dir="ConstructiveWorld_Live/_chk_lanes"
rm -rf "$lane_dir"; mkdir -p "$lane_dir"
pids=()
lane_rc=()
g=0
while [ "$g" -lt "$K" ]; do
  targets=()
  i=0
  for m in "${mods[@]}"; do
    if [ $(( i % K )) -eq "$g" ]; then targets+=("$m"); fi
    i=$(( i + 1 ))
  done
  [ "${#targets[@]}" -eq 0 ] && { g=$(( g + 1 )); continue; }
  ll="$lane_dir/lane_$g.log"
  (
    nr=()
    for t in "${targets[@]}"; do nr+=(-norec "$t"); done
    "$COQCHK" -o -bytecode-compiler yes -Q "ConstructiveWorld_Live" "" "${nr[@]}" > "$ll" 2>&1
    echo "$?" > "$ll.rc"
  ) &
  pids+=("$!")
  lane_rc+=("$ll")
  g=$(( g + 1 ))
done
# WATCH-BEGIN (heartbeat-only progress line; the parent loop stays the sole console
# writer during the lane wait window, lanes keep writing only their own lane_*.log).
# Counter = pre-existing per-lane .rc markers written by the untouched lane worker
# below: zero new files, zero worker edits, zero checker-output parsing.
watch_total="${#lane_rc[@]}"
(
  watch_done=0
  while [ "$watch_done" -lt "$watch_total" ]; do
    watch_done=0
    j=0
    while [ "$j" -lt "$watch_total" ]; do
      [ -e "${lane_rc[$j]}.rc" ] && watch_done=$(( watch_done + 1 ))
      j=$(( j + 1 ))
    done
    echo "[watch] t=+${SECONDS}s done=${watch_done}/${watch_total}"
    sleep 60
  done
) &
watch_pid=$!
# WATCH-SPAWN-DONE (closeout kill sits right after the lane reap loop)
fail=0
for j in "${!pids[@]}"; do
  wait "${pids[$j]}"; r="$(cat "${lane_rc[$j]}.rc" 2>/dev/null || echo 1)"
  [ "$r" -ne 0 ] && fail=1
done
# WATCH-END (own-subshell kill + reap; heartbeat silent from here on, the summary
# lines below stay the only parent console writers)
kill "$watch_pid" 2>/dev/null || true
wait "$watch_pid" 2>/dev/null || true
# merged log for gate2 (banner grep + multi-section parser both consume this)
: > "$log"
for j in "${!lane_rc[@]}"; do cat "${lane_rc[$j]}" >> "$log" 2>/dev/null; done
echo "COQCHK_PARALLEL_SUMMARY lanes=$K modules=$n fail=$fail"
echo "COQCHK_EXIT=$fail"
if [ "$fail" -eq 0 ] && grep -q "Modules were successfully checked" "$log"; then
  merge_verdict_ledger
  echo "COQCHK_ALL_PASS"
  exit 0
fi
echo "COQCHK_ALL_FAIL: see $log"
tail -40 "$log"
exit 1
