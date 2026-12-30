#!/usr/bin/env bash
# CI/local build loop for the single ConstructiveWorld_Live tree (order.txt topology)
# with fingerprint SKIP (trust-cache semantics). Difference from ci_build_live.sh:
# NO mirror-clean here -- cache seeding/cleanliness is the caller's duty (CI seed
# step mirrors rm+cp; local runs keep the incremental .vo cache). ".vo newer than
# .v" skips, everything else truly compiles. Caller wraps in cpu_guard (thermal).
set -u
# Toolchain: env-overridable (form A injection). 20261210 user ruling: Rocq 9.1 is
# fully retired -- 9.3 is the enforced standard, so the DEFAULT is the 9.3 opam root
# (same path the workflow exports verbatim; SW2: never rely on inherited runner env).
COQC="${COQC:-D:/ComplexAnalysis/attn/ocaml_work_20261101/opam-root/default/bin/coqc.exe}"
COQDEP="${COQDEP:-${COQC%/coqc.exe}/coqdep.exe}"
case "$COQC" in
  */bin/coqc.exe) _root="${COQC%/bin/coqc.exe}"; export COQLIB="${COQLIB:-$_root/lib/coq}"; export ROCQLIB="${ROCQLIB:-$COQLIB}" ;;
  *) export COQLIB="${COQLIB:-D:/ComplexAnalysis/attn/ocaml_work_20261101/opam-root/default/lib/coq}"; export ROCQLIB="${ROCQLIB:-$COQLIB}" ;;
esac
cd "$(dirname "$0")/.." || exit 1
fail=0; n=0; s=0; vld=0; stale=0
LIVE="ConstructiveWorld_Live"

# ---- 20261102 dependency-closure fingerprint (run-113 lesson) ------------------
# The digest sidecar used to prove only that a module's OWN .v is unchanged. When an
# upstream module is recompiled (re-landed / cured piece), every seeded downstream
# .vo is stale yet still passed "vo-newer + own digest", so it was SKIPped and the
# next genuinely compiled consumer died with "Compiled library X makes inconsistent
# assumptions over library Y" (run 113: AlignIdUnclosed.v:40 over a stale
# UpAlignIdReq.vo). Now:
#   * the sidecar _X.vobuild.md5 carries TWO tokens: "<md5 of X.v> <closure digest>",
#     where the closure digest is the md5 over "<dep> <md5 of dep.vo>" lines for the
#     tree-internal dependencies coqdep reports for X. Any upstream .vo change --
#     whenever it happened -- flips the closure digest and forces a recompile;
#   * a legacy one-token sidecar is migrated without a blind cold rebuild: the .vo is
#     load-validated by Coq itself (`Require X.` probe -- Coq checks the recorded
#     dependency digests on load); a clean load writes the two-token sidecar and
#     SKIPs, a failed load means the .vo is stale and X is truly recompiled;
#   * before the loop, fail fast (seconds, not an hour) on libraries coqdep cannot
#     locate (run 113: GibbsFamilyExt.v requires UpRealLeB3) and on required .v files
#     present in the tree but absent from order.txt.
# Degradation: if coqdep cannot run, the legacy one-token semantics apply for this
# run and the fact is printed loudly -- never worse than before this patch.
# Sidecar consumers: only this script reads the content; the CI seed/purge steps and
# the write-back below handle *.vobuild.md5 by file name, so no yml change is needed.
order_files=()
declare -A ORDERSET=() DEPS_OF=() VOMD5=()
dep_graph=0
while IFS= read -r line || [ -n "$line" ]; do
  f="${line%%\#*}"; f="${f%$'\r'}"
  [ -z "$f" ] && continue
  order_files+=("$f"); ORDERSET["${f%.v}"]=1
done < "$LIVE/order.txt"

# 20261203 ARG_MAX guard (#54 lesson): a whole-tree coqdep command line
# (825 files) exceeds the Windows CreateProcess limit -- rc=126 "Argument
# list too long" -- which silently degraded every run to the legacy
# single-token SKIP semantics (no closure fingerprint) and let a stale
# same-name .vo shadow the checkout (the Arch_ToyR_03 red).  coqdep emits
# per-file lines, so batched invocations concatenate to the identical
# graph; any batch failure keeps the degraded path fail-loud below.
dep_out=""
dep_rc=0
# 20261210 subdirectory modules: the plain glob misses Local/*.v, so their edges were
# absent from the fingerprint graph and the ORDER-MISSING precheck could not see them.
# 20261210 rerun-furnace lesson: a bash glob with ZERO matches stays literal
# ("ConstructiveWorld_Live/*/*.v" was passed verbatim to coqdep after the flat-tree
# ruling, rc!=0, DEP-PRECHECK degraded to own-digest-only -- every stale seed .vo
# whose upstream recompiled then loaded fine on SKIP and died pages away with
# "makes inconsistent assumptions").  Existence-filter instead of a bare glob.
coqdep_args=("$LIVE"/*.v)
for _f in "$LIVE"/*/*.v; do [ -e "$_f" ] && coqdep_args+=("$_f"); done
coqdep_batch=150
for ((coqdep_i=0; coqdep_i<${#coqdep_args[@]}; coqdep_i+=coqdep_batch)); do
  coqdep_chunk=("${coqdep_args[@]:coqdep_i:coqdep_batch}")
  coqdepcout="$("$COQDEP" -Q "$LIVE" "" "${coqdep_chunk[@]}" 2>&1)"; coqdepcrc=$?
  if [ "$coqdepcrc" -ne 0 ]; then dep_rc=$coqdepcrc; fi
  dep_out+="$coqdepcout"$'
'
done
if [ "$dep_rc" -ne 0 ]; then
  # 20261210 rerun-furnace lesson: degraded fingerprinting is NOT a survivable
  # fallback anymore -- without the closure digest every stale seed .vo whose
  # upstream recompiled passes vo-newer+own-digest, loads, and kills a consumer
  # pages away with "makes inconsistent assumptions over library X".  Fail loud
  # here; the fix is the coqdep binary/loadpath, not the build loop.
  echo "BUILD-FAIL: DEP-PRECHECK coqdep rc=$dep_rc -- closure fingerprint unavailable; refusing to run without it (stale-seed .vo would silently load)"
  printf '%s\n' "$dep_out" | tail -10
  echo "CACHE-BUILD-SUMMARY compiled=0 skipped=0 fail=1"
  exit 1
else
  if printf '%s\n' "$dep_out" | grep -q "has not been found in the loadpath"; then
    echo "BUILD-FAIL: MISSING-DEP -- coqdep cannot locate required libraries (batch incomplete; fix the landing set):"
    printf '%s\n' "$dep_out" | grep -B1 -A1 "has not been found in the loadpath" | sed 's/^/  /'
    echo "CACHE-BUILD-SUMMARY compiled=0 skipped=0 fail=1"
    exit 1
  fi
  while IFS= read -r l; do
    case "$l" in "$LIVE"/*.vo*:*) ;; *) continue ;; esac
    lhs="${l%%:*}"; rhs="${l#*:}"
    tgt="${lhs%% *}"; tgt="${tgt##*/}"; tgt="${tgt%.vo}"
    DEPS_OF["$tgt"]="${DEPS_OF[$tgt]:-}"
    for d in $rhs; do
      case "$d" in
        "$LIVE"/*.vo)
          dm="${d##*/}"; dm="${dm%.vo}"
          [ "$dm" = "$tgt" ] && continue
          DEPS_OF["$tgt"]="${DEPS_OF[$tgt]} $dm"
          ;;
      esac
    done
  done <<< "$dep_out"
  for m in "${!ORDERSET[@]}"; do
    for d in ${DEPS_OF[$m]:-}; do
      if [ -z "${ORDERSET[$d]:-}" ] && [ -f "$LIVE/$d.v" ]; then
        echo "BUILD-FAIL: ORDER-MISSING -- $d.v is in the tree and required by $m but absent from order.txt"
        fail=1
      fi
    done
  done
  if [ "$fail" -ne 0 ]; then
    echo "CACHE-BUILD-SUMMARY compiled=0 skipped=0 fail=1"
    exit 1
  fi
  dep_graph=1
  echo "DEP-PRECHECK: graph_nodes=${#DEPS_OF[@]} order_entries=${#order_files[@]}"
fi

vo_md5() {  # memoised md5 of $LIVE/$1.vo (deps are final when their dependents are processed)
  local m="$1"
  if [ -z "${VOMD5[$m]:-}" ]; then
    VOMD5["$m"]="$(md5sum "$LIVE/$m.vo" 2>/dev/null | cut -d' ' -f1)"
  fi
  printf '%s' "${VOMD5[$m]}"
}
closure_digest() {  # $1 = module; "-" when the module has no tree-internal deps
  local m="$1" d acc=""
  [ "$dep_graph" -eq 1 ] || { printf '%s' ""; return; }
  for d in $(printf '%s\n' ${DEPS_OF[$m]:-} | sort -u); do
    acc+="$d $(vo_md5 "$d")"$'\n'
  done
  if [ -z "$acc" ]; then printf '%s' "-"; else printf '%s' "$acc" | md5sum | cut -d' ' -f1; fi
}
PROBE_DIR="_build_probe"
probe_load_ok() {  # $1 = module; rc 0 when Coq loads $1.vo with a consistent dependency closure
  mkdir -p "$PROBE_DIR"
  printf 'Require %s.\n' "$1" > "$PROBE_DIR/_probe.v"
  "$COQC" -native-compiler no -q -Q "$LIVE" "" "$PROBE_DIR/_probe.v" > "$PROBE_DIR/_probe.log" 2>&1
  local rc=$?
  rm -f "$PROBE_DIR/_probe.vo" "$PROBE_DIR/_probe.vos" "$PROBE_DIR/_probe.vok" "$PROBE_DIR/_probe.glob" "$PROBE_DIR/.probe.aux" "$PROBE_DIR/._probe.aux" 2>/dev/null
  return $rc
}

# 20261209 per-module landing (user ruling): era guard computed once, then
# each rc=0 product lands in the dev trust cache within seconds of its
# compile -- red-furnace products included (per-piece self-certification,
# whitepaper v1.11 section 20).  The end-of-build green writeback below
# remains as the belt-and-braces bulk pass.
PML=0
pmln=0
if [ -n "${CACHE_WRITEBACK_DIR:-}" ]; then
  if ! git -C "$CACHE_WRITEBACK_DIR/.." status --porcelain -- ConstructiveWorld_Live 2>/dev/null | grep -qE "^( M|M )"; then
    PML=1
  else
    echo "PML: dev tree dirty -- per-module landing disabled (era guard)"
  fi
fi

# ---- 20261229 build-skip batch precompute (~40min process-tax seat) -----------
# One python pass (scripts/build_skip_precompute.py) computes every order.txt
# module's SKIP verdict with the exact judgment semantics of the loop below --
# order parsing, coqdep graph, vo_md5/closure fingerprint, sidecar token reads,
# legacy load probe; the .py header carries the line-by-line mirror map. The
# loop then sends SKIP-class items through a lightweight log+counter branch
# (no per-item spawned judgment) and leaves every TODO item on the untouched
# original body below, which re-derives its verdict with the true mid-loop .vo
# state exactly as this script did pre-patch (including vo_md5 memo invalidation
# at the `unset VOMD5` on compile and the byte-identical-recompile corner).
# CACHE-BUILD-SUMMARY / CACHE-BUILD-DEPCHECK branches and counters unchanged.
# Degradation contract mirrors the DEP-PRECHECK fail-loud above: if the
# precompute cannot run, refuse (never fall back to own-digest-only judgment).
declare -A SKIPVERDICT=()
if command -v python >/dev/null 2>&1 && COQDEP="$COQDEP" python scripts/build_skip_precompute.py; then
  while read -r _bsf _bswhy || [ -n "$_bsf" ]; do
    [ -n "$_bsf" ] || continue
    SKIPVERDICT["${_bsf%.v}"]="$_bswhy"
  done < _build_skip.txt
else
  echo "BUILD-FAIL: SKIP-PRECOMPUTE failed -- refusing a degraded per-item run (python output above)"
  echo "CACHE-BUILD-SUMMARY compiled=0 skipped=0 fail=1"
  exit 1
fi

while IFS= read -r line || [ -n "$line" ]; do
  f="${line%%\#*}"          # strip trailing #R-anchor
  f="${f%$'\r'}"            # CRLF-safe
  [ -z "$f" ] && continue
  if [ ! -f "$LIVE/$f" ]; then
    echo "BUILD-FAIL: order entry $f missing from $LIVE"
    fail=1
    continue
  fi
  m="${f%.v}"
  v="$LIVE/$m.vo"
  log="$LIVE/_$m.build.log"
  # 20261229 batch-precomputed SKIP: lightweight branch (log + counter, zero
  # spawned judgment commands). The verdict was derived with the same semantics
  # as the full block below; TODO items still traverse that block untouched.
  # legacy-sidecar load-validated items: the sidecar migration write happened in
  # the precompute pass; vld counts here exactly where the block below counted it.
  if [ -n "${SKIPVERDICT[$m]:-}" ]; then
    echo "$f SKIP(${SKIPVERDICT[$m]})"
    case "${SKIPVERDICT[$m]}" in
      "legacy-sidecar load-validated") vld=$((vld+1)) ;;
    esac
    s=$((s+1))
    continue
  fi
  # SETCI-RSI-SKIPRESTORE-002 (20261230 user order: abolish the sidecar ledger):
  # content-addressed vo cache. key = md5("<own .v md5>|<closure digest>") over CURRENT
  # inputs; a _vocache/<key>.vo entry is exactly the vo compiled from these inputs ->
  # restore it and skip. No mtime test (a cache hit is strictly stronger); the keyed
  # store is self-validating (same key = same content; multi-writer safe by design).
  cur="$(md5sum "$LIVE/$f" 2>/dev/null | cut -d' ' -f1)"
  cdig="$(closure_digest "$m")"
  vkey="$(printf '%s|%s' "$cur" "$cdig" | md5sum | cut -d' ' -f1)"
  cv="$LIVE/_vocache/$vkey.vo"
  skip=0
  if [ -n "$cur" ] && [ -f "$cv" ]; then
    cp -f "$cv" "$v" && skip=1 && why="vo-key-cache-hit"
  fi
  if [ "$skip" -eq 0 ] && false; then
    if [ "$dep_graph" -ne 1 ]; then
      skip=1; why="vo-newer+digest"
    elif [ -z "$sc_dep" ]; then
      if probe_load_ok "$m"; then
        printf '%s %s\n' "$cur" "$cdig" > "$sc"
        skip=1; why="legacy-sidecar load-validated"; vld=$((vld+1))
      else
        echo "$m STALE(legacy sidecar, load probe failed: dependency closure changed) -> recompile"
        stale=$((stale+1))
      fi
    else
      echo "$m STALE(closure digest changed: an upstream .vo was rebuilt) -> recompile"
      stale=$((stale+1))
    fi
  fi
  if [ "$skip" -eq 1 ]; then
    echo "$f SKIP($why)"
    s=$((s+1))
    continue
  fi
  printf '%s compiling %s ...\n' "$(date +%H:%M:%S)" "$f"
  mkdir -p "$(dirname "$log")"   # 20261210 subdirectory modules (Local/X.v) need the _<dir>/ log dir
  # 20261210 per-piece timeout: a kernel conversion dead-loop (UpAblMetaEngine
  # L5846, static-memory coqc for 2.5h+) must not own the whole furnace slot.
  # Healthy pieces in this tree all finish well under 15min; rc=124 (timeout)
  # is accounted as an ordinary red and the furnace moves on.
  PER_FILE_TIMEOUT="${PER_FILE_TIMEOUT:-900}" \
    timeout "${PER_FILE_TIMEOUT:-900}" \
    "$COQC" -native-compiler no -q -Q "$LIVE" "" "$LIVE/$f" > "$log" 2>&1
  rc=$?
  echo "$f EXIT=$rc"
  if [ "$rc" -ne 0 ]; then
    # SKIPRESTORE-002 self-heal (r1 prescription, landed 20261230): a load failure of the
    # exact form "Compiled library X ... makes inconsistent assumptions over library Y"
    # means X.vo is a stale-generation product (e.g. blessed by a seed-time migrate over a
    # pre-heal tree moment). Invalidate the named culprit - working vo AND its keyed cache
    # entries are unreachable by key surgery, so simply remove the working vo; its keyed
    # entry stays but can only be restored for the OLD input state, never the current one -
    # then recompile X once and retry THIS file once. Bounded: one invalidation per file,
    # no loops; if the retry still fails the furnace fails loud exactly as before.
    culprit=""
    if grep -q "makes inconsistent assumptions over library" "$log" 2>/dev/null; then
      culprit="$(sed -n 's/.*[Cc]ompiled library[[:space:]]\+\([A-Za-z0-9_]\+\).*makes inconsistent.*/\1/p' "$log" | head -1)"
    fi
    retried=0
    if [ -n "$culprit" ] && [ -f "$LIVE/$culprit.vo" ]; then
      echo "SELF-HEAL: $m failed on stale-generation $culprit.vo - invalidating and recompiling it once"
      rm -f "$LIVE/$culprit.vo" "$LIVE/$culprit.vos" "$LIVE/$culprit.vok" "$LIVE/$culprit.glob" 2>/dev/null
      if [ -n "${CACHE_WRITEBACK_DIR:-}" ]; then rm -f "$CACHE_WRITEBACK_DIR/$culprit.vo" 2>/dev/null; fi
      timeout "${PER_FILE_TIMEOUT:-2700}" \
        "$COQC" -native-compiler no -q -Q "$LIVE" "" "$LIVE/$culprit.v" > "$LIVE/_$culprit.build.log" 2>&1
        hrc=$?
      echo "$culprit EXIT=$hrc (self-heal recompile)"
      if [ "$hrc" -eq 0 ]; then
        mkdir -p "$LIVE/_vocache"
        # store the healed product under its own key (deps already current at this point)
        hown="$(md5sum "$LIVE/$culprit.v" 2>/dev/null | cut -d' ' -f1)"
        hcdig="$(closure_digest "$culprit")"
        hkey="$(printf '%s|%s' "$hown" "$hcdig" | md5sum | cut -d' ' -f1)"
        cp -f "$LIVE/$culprit.vo" "$LIVE/_vocache/$hkey.vo" 2>/dev/null
        timeout "${PER_FILE_TIMEOUT:-3600}" \
          "$COQC" -native-compiler no -q -Q "$LIVE" "" "$LIVE/$f" > "$log" 2>&1
        rc=$?
        retried=1
        echo "$f EXIT=$rc (self-heal retry)"
      fi
    fi
    # RX-39 extension (20261231): "Unable to locate library X" while X.v exists in the
    # tree means X's compile was cap-killed/invalidated earlier in this loop (cascade
    # class, furnace #166: s4/s5 cap-kills stranded aux_b/aux_c1/uncond chain). Compile
    # the missing upstream once, then retry this file once. Bounded, fail-loud preserved.
    if [ "$rc" -ne 0 ] && [ "$retried" -eq 0 ] && grep -q "Unable to locate library" "$log" 2>/dev/null; then
      culprit2="$(sed -n 's/.*Unable to locate library[[:space:]]\+\([A-Za-z0-9_]\+\).*/\1/p' "$log" | head -1)"
      if [ -n "$culprit2" ] && [ -f "$LIVE/$culprit2.v" ] && [ ! -f "$LIVE/$culprit2.vo" ]; then
        echo "SELF-HEAL-LOCATE: $m failed on missing $culprit2.vo - compiling the upstream once, then retrying"
        timeout "${PER_FILE_TIMEOUT:-3600}" \
          "$COQC" -native-compiler no -q -Q "$LIVE" "" "$LIVE/$culprit2.v" > "$LIVE/_$culprit2.build.log" 2>&1
        h2rc=$?
        echo "$culprit2 EXIT=$h2rc (self-heal locate compile)"
        if [ "$h2rc" -eq 0 ]; then
          timeout "${PER_FILE_TIMEOUT:-3600}" \
            "$COQC" -native-compiler no -q -Q "$LIVE" "" "$LIVE/$f" > "$log" 2>&1
            rc=$?
          retried=1
          echo "$f EXIT=$rc (self-heal locate retry)"
        fi
      fi
    fi
  fi
  if [ "$rc" -ne 0 ] && [ "$retried" -eq 0 ]; then
    # 20261210 run-49 lesson: a failed recompile must not leave the seeded (possibly
    # older-generation) .vo in place -- downstream Requires would silently load the
    # stale library and die with "reference X not found" pages away from the root.
    # Remove it so the very next consumer fails loud with "unable to locate library".
    rm -f "$v" "$v.ok" "$LIVE/$m.vos" "$LIVE/$m.vok" "$LIVE/$m.glob" 2>/dev/null
    if [ -n "${CACHE_WRITEBACK_DIR:-}" ]; then rm -f "$CACHE_WRITEBACK_DIR/$m.vo" 2>/dev/null; fi
  fi
  if [ "$rc" -ne 0 ]; then
    fail=1
    echo "----- last 30 lines of $log -----"
    tail -30 "$log"
  else
    n=$((n+1))
    unset "VOMD5[$m]"
    # keyed store: the fresh product enters the content-addressed cache under its
    # inputs' fingerprint (same key formula as the skip test above) - the trust
    # cache is maintained by the compile itself, no ledger to desync.
    mkdir -p "$LIVE/_vocache"
    cp -f "$v" "$LIVE/_vocache/$vkey.vo" 2>/dev/null
    # SKIPRESTORE-002 (user order 20261230: every compile product lands in the local
    # repo trust-cache dir, red furnace included - the next furnace continues from the
    # previous products): the keyed write-back to CACHE_WRITEBACK_DIR/_vocache is
    # UNCONDITIONAL - deliberately OUTSIDE the PML era gate. A keyed entry is
    # self-identifying content (consumed only when a future build's exact inputs hash
    # to the same key, in which case it is by definition the correct product), so it
    # cannot poison a dirty-era tree the way a working-tree .vo copy could. The
    # working-tree .vo write-back below stays PML-gated (that copy CAN cross eras).
    if [ -n "${CACHE_WRITEBACK_DIR:-}" ]; then
      mkdir -p "$CACHE_WRITEBACK_DIR/_vocache" 2>/dev/null
      cp -f "$v" "$CACHE_WRITEBACK_DIR/_vocache/$vkey.vo" 2>/dev/null
    fi
    if [ "$PML" -eq 1 ]; then
      # 20261210 subdirectory modules land structure-preserving (Local/X.vo keeps Local/)
      mkdir -p "$CACHE_WRITEBACK_DIR/$(dirname "$m")" 2>/dev/null
      cp -f "$LIVE/$m.vo" "$CACHE_WRITEBACK_DIR/$m.vo" 2>/dev/null && pmln=$((pmln+1))
    fi
  fi
done < "$LIVE/order.txt"
rm -rf "$PROBE_DIR" 2>/dev/null
if [ "$fail" -ne 0 ]; then
  echo "BUILD-FAIL: one or more files failed (true RC accounted above)"
fi
# SETCI-RSI-SKIPRESTORE-002 (20261230): the keyed cache mirrors back UNCONDITIONALLY -
# even on a red furnace (the per-compile write-back above already landed every rc0
# product; this final pass catches migrate-only entries and is fail==0-independent).
# The working-tree .vo mirror below stays green-gated + era-guarded (that copy CAN
# cross eras; keyed entries cannot - same key = same inputs = correct product).
if [ -d "$LIVE/_vocache" ] && [ -n "${CACHE_WRITEBACK_DIR:-}" ]; then
  mkdir -p "$CACHE_WRITEBACK_DIR/_vocache"
  cp -f "$LIVE"/_vocache/*.vo "$CACHE_WRITEBACK_DIR/_vocache/" 2>/dev/null
  echo "CACHE-WRITEBACK: keyed cache mirrored unconditionally -> $CACHE_WRITEBACK_DIR/_vocache"
fi
# 20261029 green-gated write-back: on a fully green build, mirror the freshly
# compiled .vo back into the local dev-tree trust cache (CACHE_WRITEBACK_DIR).
# Era guard: skip when the dev tree has uncommitted tracked modifications --
# a dirty dev tree is a different era and must not inherit head-era .vo.
# Same-platform by construction (Windows CI -> Windows dev tree).
if [ "$fail" -eq 0 ] && [ -n "${CACHE_WRITEBACK_DIR:-}" ]; then
  if git -C "$CACHE_WRITEBACK_DIR/.." status --porcelain -- ConstructiveWorld_Live 2>/dev/null | grep -qE "^( M|M )"; then
    echo "CACHE-WRITEBACK: dev tree dirty -- skip (era guard)"
  else
    wb=0
    for v in "$LIVE"/*.vo; do
      [ -e "$v" ] || continue
      cp -f "$v" "$CACHE_WRITEBACK_DIR/" && wb=$((wb+1))
    done
    # keyed cache mirrors wholesale (content-addressed entries; no ledger to reconcile)
    if [ -d "$LIVE/_vocache" ]; then
      mkdir -p "$CACHE_WRITEBACK_DIR/_vocache"
      cp -f "$LIVE"/_vocache/*.vo "$CACHE_WRITEBACK_DIR/_vocache/" 2>/dev/null
    fi
    echo "CACHE-WRITEBACK: $wb .vo (+_vocache) -> $CACHE_WRITEBACK_DIR"
  fi
fi
echo "CACHE-BUILD-DEPCHECK legacy_validated=$vld stale_recompiled=$stale"
echo "CACHE-BUILD-SUMMARY compiled=$n skipped=$s fail=$fail"
exit $fail
