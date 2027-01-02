#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""gate7_extract_run.py -- extraction-execution gate (red-line law IV, 4a/4b).

Doctrine (white paper v2.2-v2.5): extractable is NOT enough -- the extracted
code must exist, be magic-free, and compile; the extraction diff is the FINAL
mechanical arbiter of Prop leakage (v2.3 ruling six).  This gate automates 4a
per module:

  for every order.txt module with top-level informative statement names:
    1. emit ONE `Separate Extraction <all names>` driver (single-command rule:
       Separate Extraction resets output per command -- multi-command drivers
       would silently keep only the last command's files);
    2. compile the driver against the built Live tree (.vo required: run AFTER
       the build step);
    3. account BOTH faces (.ml / .mli): Obj.magic counts (law: =0, stock debt
       tracked via baseline) and statement-name presence diff (mangled-name
       candidates; absent names are reported as ERASURE CANDIDATES -- word-face
       proxy, human/third-source review per the three-source reading rule);
    4. optionally compile with ocamlc when a toolchain is present (4b; skipped
       with an explicit note otherwise).

Modes
  report (default)      census only, exit 0
  --gate --baseline B   red (exit 1) on regression vs baseline: Obj.magic growth
                        on either face, erasure-candidate growth, driver rc
                        0->nonzero, or a NEW module born with magic>0 / missing
                        names (born-clean zero tolerance).

Exit codes: 0 clean / report-only, 1 gate regression, 2 usage/IO error.

v2 sandbox patch (kb52_work_20261029, repo original untouched):
  - face 1: name-candidate blacklist -- a captured statement name that is a
    Coq vernacular/reserved keyword (Proposition, Context, Section, End,
    Require, Import, Export, Print, Check, Evaluation, ...) can never be a
    legal bare reference target for `Separate Extraction` (it is either a
    keyword that makes the driver sentence a syntax error, or resolves to a
    sort alias, never to the user definition).  Such candidates are dropped
    and recorded in the module's `exclusions`.
  - face 2: scope-depth tracking -- the sentence walk now maintains the
    Module/Section ... End nesting stack.  A name born while a MODULE block
    is open is qualified by that module (bare name NOT visible at top level
    after `End`) and is dropped from the driver list and recorded in
    `exclusions`.  DEVIATION NOTE vs the literal fix order: names born in a
    pure top-level SECTION stay in the driver list -- the committed baseline
    proves they are bare-referable and extract cleanly (17+ green modules
    carry section-born names in passing drivers, e.g. S04_RealExpLogConv:
    all 153 names section-born, driver_rc=0), so excluding them would break
    the hard no-new-exclusions mandate on unaffected modules.
  - both faces are occurrence-level and order-preserving; for every module
    whose captured names contain no keyword and no module-born name, the
    v2 driver list is IDENTICAL to v1 (zero behavior drift, verified over
    all 87 Live .v files by the sandbox dry run).

v3 tool-fault patch (20261105, worktree chore/gate7-tool-and-constraints):
  - WF-B: Coq identifiers are Unicode-aware -- S11_TP3B5.v:12038 defines
    top-level `Lemma b5n_2S_kδ_le`.  The v1/v2 ASCII class
    [A-Za-z_][A-Za-z0-9_']* truncates the name at the first non-ASCII
    letter and emits the phantom prefix `b5n_2S_k` into the driver, which
    coqc rejects with "The reference b5n_2S_k was not found in the current
    environment" (driver line 3, chars 6600-6608).  The captured-name class
    is therefore widened to the Unicode-aware `[^\W\d][\w']*`
    (letter/underscore start, letter/digit/underscore/prime tail).  On pure
    ASCII input the new class is EXACTLY the old class (character-by-
    character equivalence), so driver lists are unchanged for every module
    whose names are all-ASCII -- verified over all 375 Live .v files: the
    ascii-vs-unicode scan differs on exactly one file (S11_TP3B5) and
    exactly one name (phantom `b5n_2S_k` <-> real `b5n_2S_kδ_le`).
  - WF-B companion (identifier escaping): the name-presence proxy now also
    accepts extraction's UU-escaped identifier form (`_UU<hex>_` per
    non-ASCII char, verified against S11_TP3B5.ml), so a Unicode name that
    IS extracted is no longer reported as a false erasure candidate.
  - WF-C: --timeout is now tiered by names_total when not given explicitly:
    <=50 names keep the historical 240s budget, >50 names get 600s
    (LW3FamScale's driver exceeded 240s and the timeout kill took down the
    whole CI tree run).  An explicit --timeout value is honored verbatim
    (backward compatible).  Batching the driver into several `Separate
    Extraction` commands is NOT implemented on purpose: per-command output
    reset (single-command rule, top of this docstring) makes multi-command
    drivers silently keep only the last command's files.

v4 fingerprint-skip + product-archive patch (20261219, A+B ruling):
  - Causal law: every judged quantity (magic counts, name presence, driver
    rc) is a function of (transitive vo closure, driver-minting code, coqc
    build).  If none of those changed, a re-extraction would produce the
    byte-identical .ml/.mli -- so re-running it is pure waste.  Each module
    gets closure_fp = sha256(GATE_VER | dep-closure vo sha256s), computed
    from a coqdep-built adjacency (the SAME loadpath resolution the driver
    compile uses, not a lexical guess).  Baseline hit -> SKIP: the judged
    record is copied from the baseline verbatim and printed as
    `SKIP closure-fp hit`; miss -> cold extraction + fp backfill.
  - Guardrails: (a) fp mixes GATE_VER -- any change to the gate's judging
    semantics must bump it, invalidating every fp at once (a mere additive
    tool change must NOT bump it); (b) any coqdep resolution warning
    ("not been found" / ambiguous) sets coqdep_clean=False and NO module
    skips that round (conservative full re-extraction); (c) a missing .vo
    anywhere in the closure -> fp=None -> cold extraction.  First furnace
    after deployment: the committed baseline has no closure_fp fields, so
    every module cold-extracts (same cost as today) and --baseline-out
    mints the fp ledger; from the second furnace onward only changed
    pieces pay.  RED rounds must not promote --baseline-out (fp must be
    minted in the same furnace as its judgment -- same-source law).
  - Product archive (face B): --extraction-dir D archives each cold
    .ml/.mli to D/modules/<mod>.{ml,mli} plus a per-round summary
    D/rounds/<ts>-gate7.json (skip/cold lists, backfill-needed for SKIP
    modules whose archived product is missing).  SKIP modules do not
    rewrite their archived products (git sees zero diff for unchanged
    pieces; only increments land).

v6 observability patch (SETCI-LHFRUIT-001 T1, 20261221, additive only --
GATE_VER deliberately NOT bumped: judging semantics untouched, so every
existing closure_fp stays valid):
  - F2 cap-burn side channel: after each driver run, rc<0 (timeout
    tree-kill / crash) or secs >= 0.8 * effective timeout appends one
    TAB-separated line (TS, run, module, rc, secs) to
    extraction/rounds/cap-burn.jsonl (cwd-relative, handle opened and
    closed per event).  Exit codes untouched -- cap burn feeds triage,
    it never red-screens the lane.
  - F3 progress marker: one `GATE7 [i/N] mod secs=<s> rc=<r>` line per
    processed module on stdout (SKIP and cold paths alike).

v7 Tier-REDEXTRACT real-extraction batching + E-6 stage-span ledger
(20261229, user order; §八 E-6 lead pieces):
  - E-6 span ledger: the driver's stage machines (baseline_load / fp_scan /
    skip_scan / extract_batches / audit / ledger_write) each append ONE
    completed span -- fields exactly phase/start/end/dur_s/detail -- to
    extraction/rounds/spans-gate7.jsonl (JSONL, cwd-relative, same face as
    the v6 cap-burn channel; each line is appended when its stage closes, so
    a killed run still leaves its completed stages).  start/end are UTC
    %Y-%m-%dT%H:%M:%SZ -- the same timestamp grammar spans_reader parses --
    and spans_reader.py consumes the face additively via --spans (its
    default spans.jsonl faces are untouched).  Record-only: never gates.
  - Tier-REDEXTRACT batching: the round's real-extraction items (the
    non-skip work list) are grouped BATCH_SIZE=10 per batch; each batch
    mints ONE merged driver -- all member Requires first, then ONE Separate
    Extraction listing every member's names (single-command rule kept:
    multi-command drivers would keep only the last command's files).
    Separate Extraction writes module-named files, so the products land as
    workdir/<mod>.{ml,mli} exactly like solo drivers, and per-module
    accounting (magic counts, presence, ml_bytes) reads each module's OWN
    files -- the born-clean ledger stays per-module and mode-independent.
  - Scope-collision guard: a bare extraction name resolves against the
    ambient scope of ALL the batch's Requires; if a candidate member shares
    a top-level definition name (any declaration kind -- conservative
    superset via _name_surface) with a member already in the batch, it
    flushes the current batch and opens the next one.  Every formed batch
    therefore has a collision-free ambient scope and per-module name
    resolution is identical to solo drivers.
  - Fail-isolation (two phases retained): a failed batch driver (rc!=0,
    timeout tree-kill, spawn crash) falls back to the proven solo run_module
    path for EVERY member, after unlinking any stale partial products the
    failed driver may have left -- a batch is a throughput device only and
    can never change a judgment.
  - Magic-count equivalence invariant: name selection (statement_scan + the
    v5 A-rule program-constant filter) moved verbatim into extraction_names
    -- the ONE list feeding both solo and merged drivers -- and per-module
    magic/missing are computed by the same accounting face
    (account_from_products) in both modes.  Local A/B (git-HEAD solo run vs
    v7 batch run) must show identical per-module magic_ml/magic_mli/
    missing_candidates; the gate's baseline comparison itself is untouched.
  - GATE_VER bumps g7fp1 -> g7fp2 (rationale at the constant): driver
    minting changed for cold items, so furnace 1 after deployment re-mints
    the whole ledger through the batch face, then fp skip resumes under
    g7fp2.  The Tier-SKIP machine (tier eligibility, fp match, record copy)
    and the 1800s cap mechanism (explicit --timeout verbatim + tiered
    default + tree-kill + cap-burn side channel, now via the one shared
    _coqc_run face) are untouched.
"""

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from gate6_statement_census import census_file, strip_comments, sentences  # noqa: E402

DEFAULT_COQC = r"C:/Rocq-Platform~9.1~2026.01/bin/coqc.exe"

# v4: judging-semantics version mixed into every closure_fp.  Bump on ANY
# change to how the gate judges (name capture, magic counting, driver minting,
# exclusion rules) -- that invalidates every fp in one stroke.  Purely
# additive features (this fp-skip itself, archival, report fields) must NOT
# bump it.  Minted "g7fp1" at v4 birth; the committed baseline carries no
# fp fields, so furnace 1 after deployment is a full cold re-extraction that
# mints the ledger (same cost as the pre-v4 status quo).
# v7 bump g7fp1 -> g7fp2 (20261229): the merged Tier-REDEXTRACT batch driver
# CHANGES DRIVER MINTING for cold items.  By this version's own causal law a
# judged quantity is a function of (vo closure, driver-minting code, coqc
# build) -- not bumping would let records minted by solo drivers be
# skip-copied while the re-extraction that would refresh them now runs under
# merged drivers, mixing minting generations in one ledger.  So every
# existing closure_fp invalidates in one stroke: furnace 1 after deployment
# re-mints the whole ledger through the batch face (the Tier-SKIP machine
# itself is untouched; only the minting generation rotates), and fp skip
# resumes on the next furnace with records minted under g7fp2.
GATE_VER = "g7fp2"

# v7 E-6: stage-span ledger face.  CWD-relative, same face as the v6
# cap-burn channel (CI lands it in extraction/rounds/).  One JSON object per
# COMPLETED stage span -- fields exactly phase/start/end/dur_s/detail.
# Phase names = the driver's stage machines: baseline_load / fp_scan /
# skip_scan / extract_batches / audit / ledger_write.
SPAN_LEDGER_RELPATH = Path("extraction") / "rounds" / "spans-gate7.jsonl"

# v7: Tier-REDEXTRACT merged-driver batch size (user order 20261229: 10).
BATCH_SIZE = 10


def span_write(phase, t0, t1, detail):
    """v7 E-6: append ONE completed stage span to
    extraction/rounds/spans-gate7.jsonl (cwd-relative, same face as the v6
    cap-burn channel).  JSONL, fields exactly phase/start/end/dur_s/detail;
    start/end are UTC %Y-%m-%dT%H:%M:%SZ (the timestamp grammar
    .github/scripts/spans_reader.py parses).  Fail-open like cap-burn: a
    ledger write failure prints and drops the span, never the lane."""
    try:
        SPAN_LEDGER_RELPATH.parent.mkdir(parents=True, exist_ok=True)
        rec = {"phase": phase,
               "start": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t0)),
               "end": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t1)),
               "dur_s": round(t1 - t0, 2),
               "detail": str(detail)}
        with open(SPAN_LEDGER_RELPATH, "a", encoding="utf-8", newline="\n") as fh:
            fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
    except Exception as exc:  # side channel must never kill the lane
        print("GATE7-SPAN-WRITE-FAILED: %s: %s (span dropped, lane untouched)"
              % (exc.__class__.__name__, exc), file=sys.stderr)

# v2 face 1 -- keywords excluded from the captured statement NAME set.
# Rationale (corrected per independent review 20261029): this tree proves a
# reserved word CAN be a legal user definition name -- S01_BaseRing.v:1330
# `Definition Proposition` (inside Module PropositionConvergenceCore) and
# S13_NLiveAudit.v:1148 `Definition Context` (inside LCAudit) both compile
# (.vo FRESH, glob def records on file).  The exclusion is therefore a
# CONSERVATIVE DRIVER-REFERENCE AVOIDANCE: a top-level `Separate Extraction`
# driver cannot reference these module-internal names, and naming them in the
# driver makes coqc fail at the reference site.  Extraction coverage of the
# retained statements is unaffected (Separate Extraction pulls transitive
# dependencies).  The first ten are the words named by the fix order; the
# rest are the same-class vernacular/Gallina words.  Known limitation
# (review issue 2): the keyword branch runs before the scope walk, so a
# future TOP-LEVEL legal definition with one of these names would be dropped
# unconditionally -- revisit if that case ever appears.
VERNAC_NAME_BLACKLIST = {
    "Proposition", "Context", "Section", "End", "Require", "Import", "Export",
    "Print", "Check", "Evaluation",
    # same-class reserved words (safe: can never be legal user names)
    "Compute", "Eval", "Theorem", "Lemma", "Definition", "Proof", "Qed",
    "Fixpoint", "CoFixpoint", "Function", "Example", "Remark", "Fact",
    "Corollary", "Instance", "Goal", "Abort", "Admitted", "Variable",
    "Variables", "Hypothesis", "Hypotheses", "Axiom", "Axioms", "Parameter",
    "Parameters", "Conjecture", "Record", "Inductive", "CoInductive",
    "Class", "Scheme", "Notation", "Infix", "Reserved", "Arguments", "Ltac",
    "Load", "Declare", "Module", "Set", "Type", "Prop", "SProp", "Time",
    "Separate", "Extraction", "Existing", "Canonical", "Coercion", "Let",
}


def _scope_open(sent_tokens):
    """Return the scope label pushed by a Module/Section sentence, else None."""
    first = sent_tokens[0] if sent_tokens else ""
    if first in ("Module", "Section"):
        # `Module Type X` blocks namespace-hide their contents just the same;
        # record the full head for the human-readable scope chain.
        return first + ":" + (sent_tokens[1].rstrip(".") if len(sent_tokens) > 1 else "?")
    return None


def statement_scan(vfile):
    """v2 core walk: classify captured statement name occurrences.

    Returns (driver_names, exclusions):
      driver_names  order-preserving list (duplicates kept, exactly like v1)
                    of names that are safe to reference bare at top level;
      exclusions    list of {"name", "reason", "scope"} for dropped
                    occurrences: reason "vernacular-keyword" (face 1) or
                    "module-scope" (face 2 -- born inside an open Module
                    block, bare name not visible at top level).  Pure
                    top-level Section-born names are KEPT (see module
                    docstring deviation note).
    """
    text = strip_comments(vfile.read_bytes().decode("utf-8-sig", errors="replace"))
    stack = []  # open scope chain, e.g. ["Module:LCAudit", "Section:LiveCore"]
    names, exclusions = [], []
    for _, sent in sentences(text):
        toks = sent.split()
        # --- maintain the scope stack BEFORE capturing (a scope opener or a
        # --- closer sentence never carries a statement name itself) --------
        pushed = _scope_open(toks)
        if pushed is not None:
            stack.append(pushed)
        elif toks and toks[0] == "End" and stack:
            stack.pop()
        # --- v1 capture logic, unchanged ------------------------------------
        # v3 WF-B: identifier class is Unicode-aware ([^\W\d] = Unicode letter
        # or underscore; [\w'] = letters/digits/underscore/prime).  Identical
        # to the old ASCII class on pure ASCII input (see module docstring).
        m = re.match(r"\s*([^\W\d][\w']*)", sent)
        if not m:
            continue
        cmd = m.group(1)
        if cmd in {"Theorem", "Lemma", "Corollary", "Proposition", "Example",
                   "Definition", "Fixpoint", "Function", "Instance"}:
            m2 = re.match(r"\s*" + re.escape(cmd) + r"\s+([^\W\d][\w']*)", sent)
            if m2:
                nm = m2.group(1)
                chain = "/".join(stack)
                if nm in VERNAC_NAME_BLACKLIST:
                    # face 1: keyword names can never be bare reference targets
                    exclusions.append({"name": nm, "reason": "vernacular-keyword",
                                       "scope": chain})
                elif any(s.startswith("Module:") for s in stack):
                    # face 2: module-born names are module-qualified, hence not
                    # visible bare at top level after the module is closed
                    exclusions.append({"name": nm, "reason": "module-scope",
                                       "scope": chain})
                else:
                    names.append(nm)
    return names, exclusions


def statement_names(vfile):
    """Top-level informative statement names of a .v file (gate6 scanner reuse).

    v2: drops vernacular-keyword names and module-scoped names (see
    statement_scan); the returned list feeds the Separate Extraction driver.
    """
    return statement_scan(vfile)[0]


def mangle_candidates(name):
    c = {name, name.lower()}
    if "'" in name:
        c.add(name.replace("'", "_p"))
        c.add(name.replace("'", "_qs"))
    c.add(name.replace("_", ""))
    # v3 WF-B: extraction escapes non-ASCII identifier characters as
    # _UU<hex>_ (lowercase zero-padded hex, e.g. U+03B4 -> _UU03b4_), so the
    # escaped form is a presence candidate too.  Real tree case: source
    # `b5n_2S_kδ_le` appears in S11_TP3B5.ml as `b5n_2S_k_UU03b4__le`;
    # without the escaped candidate the presence proxy reported a FALSE
    # erasure candidate for a name that is in fact extracted.  Adding a
    # candidate can only turn missing -> present, never the reverse; for
    # all-ASCII names esc == name (zero drift).
    esc = re.sub(r"[^\x00-\x7F]", lambda m: "_UU%04x_" % ord(m.group(0)), name)
    if esc != name:
        c.add(esc)
    return c


def dep_adj_coqdep(tree, modules, coqc):
    """v4: build the whole-tree import adjacency with coqdep itself -- the
    same loadpath resolution a driver compile performs, so the closure fed
    into the fingerprint is exactly the set of .vo files a re-extraction
    would read.  coqdep is invoked in batches (Windows CreateProcess caps a
    single command line near 32K chars; ~1600 modules exceed it).  Returns
    (adjacency, clean): clean=False when any resolution warning appears
    ("has not been found", ambiguous matches) -- the caller then skips
    NOTHING that round (conservative full re-extraction).
    v4.1 (G7FP-20261219 final verification): the coqdep scan covers the
    WHOLE tree .v set, not just the order-file members (the `modules`
    argument stays for call-site compatibility).  An order-scoped scan
    truncates transitive closures whenever a tree dependency sits outside
    the scanned set (verified live: UpReqSqrt3Irrational closed over 7 vos
    under a 3-module order vs 11 under the full order), and a truncated
    closure mints a fingerprint that misses a real dependency -- a changed
    out-of-order .vo would then false-SKIP.  Full-tree scope makes
    closure_fp a function of (module, tree, gate) only."""
    coqdep = os.path.join(os.path.dirname(os.path.abspath(coqc)), "coqdep.exe")
    if not os.path.exists(coqdep):
        coqdep = os.path.join(os.path.dirname(os.path.abspath(coqc)), "coqdep")
    adj = {}
    clean = True
    files = sorted(str(p) for p in tree.glob("*.v"))
    BATCH = 200
    for k in range(0, len(files), BATCH):
        chunk = files[k:k + BATCH]
        try:
            p = subprocess.run([coqdep, "-Q", str(tree), ""] + chunk,
                               capture_output=True, text="utf-8",
                               errors="replace", timeout=300)
        except Exception:
            return {}, False
        for line in (p.stdout or "").splitlines():
            line = line.strip()
            if not line or ": " not in line or line.startswith("#"):
                continue
            # coqdep 9.x emits multi-target lines:
            #   <tree>/m.vo <tree>/m.glob <tree>/m.v.beautified <tree>/m.required_vo: <tree>/m.v [D\:/.../rocqworker.exe]
            # and on Windows escapes drive-colons in dependency paths as D\:.
            # Split on the FIRST ": " (the target/dep separator); escaped
            # drive colons ("D\:") never match ": ".  Only .vo-ending tokens
            # are module edges; the .v source, .exe tool paths and .glob
            # artifacts drop out by that filter alone.
            tgt, deps = line.split(": ", 1)
            tgt_mod = None
            for t in tgt.split():
                if t.endswith(".vo"):
                    tgt_mod = Path(t).stem
                    break
            if tgt_mod is None:
                continue
            deps_mods = []
            for d in deps.split():
                d = d.replace("\\:", ":")
                if d.endswith(".vo"):
                    deps_mods.append(Path(d).stem)
            adj.setdefault(tgt_mod, [])
            for d in deps_mods:
                if d not in adj[tgt_mod]:
                    adj[tgt_mod].append(d)
        err = p.stderr or ""
        if "not been found" in err or "Several files" in err:
            clean = False
        if p.returncode != 0:
            clean = False
    return adj, clean


def closure_fp(mod, adj, tree):
    """v4: sha256 over GATE_VER + the module's transitive .vo closure
    (stem:vo-sha16 per line, sorted).  Any missing .vo in the closure ->
    None -> the module never skips (conservative)."""
    seen = set()
    stack = [mod]
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        stack.extend(adj.get(m, ()))
    h = hashlib.sha256()
    h.update(("g7|" + GATE_VER + "|").encode())
    for m in sorted(seen):
        vo = tree / (m + ".vo")
        if not vo.exists():
            return None
        b = vo.read_bytes()
        h.update((m + ":" + hashlib.sha256(b).hexdigest()[:16] + "\n").encode())
    return h.hexdigest()[:16]


# ---- v7 shared faces: name selection, coqc execution, product accounting ---
# (batch mode and solo mode share these literally, so a batch judgment is the
#  same judgment a solo run would have minted -- the born-clean ledger stays
#  per-module and mode-independent.)

# v7: conservative superset of a module's top-level definition names (any
# declaration-keyword occurrence, scope-agnostic on purpose -- feeds ONLY the
# batch collision guard, never the driver list).
_DECL_NAME_RE = re.compile(
    r"^\s*(?:Theorem|Lemma|Corollary|Proposition|Example|Definition|Fixpoint|"
    r"Function|Instance|Record|Inductive|CoInductive|Class|Scheme|Let)\s+"
    r"([^\W\d][\w']*)", re.M)


def _name_surface(mod, tree):
    """v7: conservative superset of mod's definition names (scope-agnostic).
    Unreadable source -> empty set (guard information absent; such a module
    fails its own scan later anyway and never reaches a batch)."""
    try:
        src = strip_comments(
            (tree / (mod + ".v")).read_bytes().decode("utf-8-sig",
                                                      errors="replace"))
        return set(_DECL_NAME_RE.findall(src))
    except Exception:
        return set()


def extraction_names(mod, tree):
    """v7: THE one name list feeding both solo and merged-batch drivers.
    statement_scan (v2) + the v5 A-rule program-constant filter, moved here
    verbatim from run_module.  Identical per-module lists in both modes are
    the magic-count-equivalence precondition: same requested names -> same
    extraction -> same per-module judgment."""
    names, exclusions = statement_scan(tree / (mod + ".v"))
    # v5 six-clause A-rule (user order 20261221): Separate Extraction
    # extracts PROGRAMS; proof constants (Theorem/Lemma/Corollary/
    # Proposition/Example) have no runtime content - their output is "__"
    # junk while the codegen walk can grind on huge statement/proof terms
    # (factorial_block_* certificate faces: 30min cap-kill x8 = 240min per
    # furnace of pure burn).  Filter the extraction list to program
    # constants only (Definition/Fixpoint/Function/Instance/Record).
    try:
        _src = (tree / (mod + ".v")).read_bytes().decode("utf-8-sig",
                                                         errors="replace")
        _proof = {"Theorem", "Lemma", "Corollary", "Proposition", "Example"}
        _decl = {}
        for _m in re.finditer(
                r"^\s*(Theorem|Lemma|Corollary|Proposition|Example|"
                r"Definition|Fixpoint|Function|Instance)\s+([^\W\d][\w']*)",
                _src, re.M):
            _decl[_m.group(2)] = _m.group(1)
        _kept = [n for n in names if _decl.get(n) not in _proof]
        _dropped = len(names) - len(_kept)
        if _dropped:
            exclusions.append({"name": "%d proof constant(s)" % _dropped,
                               "reason": "extraction-program-only (A-rule)",
                               "scope": ""})
            names = _kept
    except Exception:
        pass  # filter is best-effort; unfiltered list keeps legacy behavior
    return names, exclusions


def _coqc_run(driver, workdir, tree, coqc, timeout, run_id, tag):
    """v7: the ONE coqc execution face for every driver (solo and batch), so
    the cap mechanism is literally shared code.  Timeout semantics untouched:
    an explicit --timeout is honored verbatim (CI 1800s cap); None keeps the
    v3 tiered budget by the driver's own names_total.  The v6 F2 cap-burn
    side channel fires identically (tag = solo module name or batch tag).
    Returns (rc, secs, tail, t0, t1)."""
    t0 = time.time()
    p = subprocess.Popen([coqc, "-native-compiler", "no", "-q", "-Q", str(tree), "",
                              driver.name],
                             cwd=str(workdir), stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                             text="utf-8", errors="replace")
    try:
        out, err = p.communicate(timeout=timeout)
        rc = p.returncode
        tail = (err or out or "")[-400:]
    except subprocess.TimeoutExpired:
        # Windows: coqc.exe is a wrapper; the real worker is its rocqworker.exe
        # grandchild, which inherits the pipe write ends. Killing only the
        # wrapper leaves the orphan alive and the post-kill drain blocks on
        # pipe EOF forever (20261104 run #176: 5h stall at [239] LW0QPoly).
        # Tree-kill the whole pid tree first, then drain with a bound.
        subprocess.run(["taskkill", "/F", "/T", "/PID", str(p.pid)],
                       capture_output=True)
        try:
            out, err = p.communicate(timeout=60)
        except subprocess.TimeoutExpired:
            out, err = "", ""
        rc, tail = -9, "TIMEOUT after %ss (tree-killed pid %d)" % (timeout, p.pid)
    secs = round(time.time() - t0, 1)
    # v6 F2 cap-burn side channel (SETCI-LHFRUIT-001 T1, 20261221): one jsonl
    # line per driver run that burned its budget cap -- rc<0 (timeout
    # tree-kill / crash) or secs >= 0.8 * the driver's EFFECTIVE timeout.
    # Triage consumption only: exit codes and gate decisions are NOT touched
    # here (cap burn feeds triage, it never red-screens the lane).  Handle is
    # opened/closed per event.
    if rc < 0 or secs >= 0.8 * timeout:
        try:
            _cap_dir = Path("extraction/rounds")  # cwd-relative, same face as
            _cap_dir.mkdir(parents=True, exist_ok=True)  # CI extraction/rounds/
            with open(_cap_dir / "cap-burn.jsonl", "a", encoding="utf-8",
                      newline="\n") as fh:
                fh.write("\t".join([
                    time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                    run_id, tag, str(rc), str(secs)]) + "\n")
        except Exception as exc:  # side channel must never kill the lane
            print("GATE7-CAPBURN-WRITE-FAILED: %s: %s (driver rc/secs unchanged)"
                  % (exc.__class__.__name__, exc), file=sys.stderr)
    return rc, secs, tail, t0, time.time()


def account_from_products(mod, names, exclusions, workdir, driver_rc, secs,
                          t0, t1, note=""):
    """v7: post-driver per-module accounting, the exact run_module face
    (ml_bytes, span stamps, Obj.magic counts + mangle presence on THIS
    module's own .ml/.mli) -- batch and solo mint identical judged
    quantities per module."""
    ml = workdir / (mod + ".ml")
    mli = workdir / (mod + ".mli")
    rec = {"names_total": len(names), "magic_ml": None, "magic_mli": None,
           "missing_candidates": [], "driver_rc": driver_rc, "secs": secs,
           "note": note, "exclusions": exclusions,
           "ml_bytes": ml.stat().st_size if ml.exists() else 0}
    rec["span_t0"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t0))
    rec["span_t1"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t1))  # v5 E-6 span ledger
    if driver_rc != 0:
        return rec  # failure note already set by the caller; nothing counted
    if not ml.exists():
        rec["note"] = "no .ml produced (extraction silently skipped?)"
        return rec
    ml_text = ml.read_text(encoding="utf-8", errors="replace")
    mli_text = mli.read_text(encoding="utf-8", errors="replace") if mli.exists() else ""
    rec["magic_ml"] = ml_text.count("Obj.magic")
    rec["magic_mli"] = mli_text.count("Obj.magic")
    blob = ml_text + "\n" + mli_text
    missing = []
    for nm in names:
        if not any(c in blob for c in mangle_candidates(nm)):
            missing.append(nm)
    rec["missing_candidates"] = missing
    return rec


def run_batch(batch, tree, workdir, coqc, timeout, run_id, tag):
    """v7 Tier-REDEXTRACT batching: ONE merged driver for up to BATCH_SIZE
    real-extraction modules.  `batch` is [(mod, names), ...].  The
    single-command rule (top of this docstring) is kept: all member Requires
    first, then ONE Separate Extraction listing every member's names --
    multi-command drivers would silently keep only the last command's files.
    Separate Extraction writes module-named files, so per-module products
    land as workdir/<mod>.{ml,mli} exactly like solo drivers.
    Returns (rc, secs, tail, t0, t1, timeout_eff)."""
    reqs, names_all = [], []
    for mod, names in batch:
        reqs.append("Require Import %s." % mod)
        names_all.extend(names)
    driver = workdir / ("_gate7_%s_driver.v" % tag)
    driver.write_text(
        "From Stdlib Require Import Extraction.\n"
        + "\n".join(reqs) + "\n"
        + "Separate Extraction %s.\n" % " ".join(names_all),
        encoding="utf-8")
    if timeout is None:
        # v3 WF-C tiering, same rule applied to the driver actually run (the
        # merged driver's names_total is the batch sum).  An explicit
        # --timeout (CI 1800s cap) is honored verbatim.
        timeout = 240 if len(names_all) <= 50 else 600
    rc, secs, tail, t0, t1 = _coqc_run(driver, workdir, tree, coqc, timeout,
                                       run_id, tag)
    return rc, secs, tail, t0, t1, timeout


def run_module(mod, tree, workdir, coqc, timeout, run_id=""):
    # v2: statement_scan returns (driver names, exclusions); exclusions are
    # recorded additively in the JSON record (gate decisions untouched).
    # v7: scan + the v5 A-rule moved verbatim into extraction_names -- the
    # ONE shared name list for solo AND merged-batch drivers (identical
    # per-module lists are the magic-count-equivalence precondition).
    names, exclusions = extraction_names(mod, tree)
    if not names:
        return {"names_total": 0, "magic_ml": None, "magic_mli": None,
                "missing_candidates": [], "driver_rc": None, "secs": None,
                "note": "no top-level informative statements -- skipped",
                "exclusions": exclusions, "ml_bytes": None}
    if timeout is None:
        # v3 WF-C: tiered budget by names_total (None = caller gave no
        # explicit --timeout).  <=50 names keep the historical 240s; larger
        # drivers get 600s (240s tree-killed LW3FamScale).  An explicit
        # --timeout is honored verbatim (backward compatible).
        timeout = 240 if len(names) <= 50 else 600
    driver = workdir / ("_gate7_%s_driver.v" % mod)
    driver.write_text(
        "From Stdlib Require Import Extraction.\n"
        "Require Import %s.\n"
        "Separate Extraction %s.\n" % (mod, " ".join(names)),
        encoding="utf-8")
    rc, secs, tail, t0, t1 = _coqc_run(driver, workdir, tree, coqc, timeout,
                                       run_id, mod)  # v7: one shared exec face
    note = "" if rc == 0 else "driver failed: " + " ".join(tail.split())[-200:]
    rec = account_from_products(mod, names, exclusions, workdir, rc, secs,
                                t0, t1, note=note)
    rec["timeout_eff"] = timeout  # v3: additive audit field
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tree", required=True)
    ap.add_argument("--order", required=True)
    ap.add_argument("--workdir", default="_gate7_work")
    ap.add_argument("--coqc", default=DEFAULT_COQC)
    ap.add_argument("--timeout", type=int, default=None,
                    help="per-driver coqc budget in seconds; default: tiered "
                         "by names_total (<=50 names -> 240s, >50 -> 600s); "
                         "an explicit value is honored verbatim")
    ap.add_argument("--json", dest="json_out")
    ap.add_argument("--gate", action="store_true")
    ap.add_argument("--baseline")
    ap.add_argument("--baseline-out", dest="baseline_out")
    ap.add_argument("--extraction-dir", dest="extraction_dir", default=None,
                    help="v4 face B: archive cold .ml/.mli to DIR/modules/ "
                         "and a per-round summary to DIR/rounds/")
    ap.add_argument("--skip", action="append", default=[],
                     help="module name to exclude from the scan (repeatable; mac-lane resource exception)")
    args = ap.parse_args()

    tree = Path(args.tree).resolve()
    order = Path(args.order)
    if not tree.is_dir() or not order.is_file():
        print("GATE7-USAGE: --tree/--order must exist", file=sys.stderr)
        return 2
    modules = []
    for line in order.read_text(encoding="utf-8-sig", errors="replace").splitlines():
        f = line.split("#")[0].strip().rstrip("\r")
        if f:
            modules.append(f[:-2] if f.endswith(".v") else f)

    workdir = Path(args.workdir)
    workdir.mkdir(exist_ok=True)
    for old in workdir.glob("*.ml"):
        old.unlink()
    for old in workdir.glob("*.mli"):
        old.unlink()

    # ---- v7 E-6 stage spans: baseline_load / fp_scan / skip_scan / --------
    # extract_batches / audit / ledger_write.  One completed span per stage,
    # appended at stage close to extraction/rounds/spans-gate7.jsonl
    # (fields exactly phase/start/end/dur_s/detail; record-only).

    results = {}
    run_id = time.strftime("%Y%m%dT%H%M%SZ", time.gmtime())  # v6 F2 cap-burn run tag

    # E-6 baseline_load (v4: loaded BEFORE the loop so both gate and census
    # modes can skip fingerprint hits)
    _t0 = time.time()
    base = {}
    if args.baseline and Path(args.baseline).is_file():
        base = json.loads(Path(args.baseline).read_text(encoding="utf-8")).get("modules", {})
    span_write("baseline_load", _t0, time.time(),
               "run=%s baseline=%s entries=%d"
               % (run_id, args.baseline or "-", len(base)))

    # ---- G7FP tree_fp face (SETCI-RSI-FRZ-002, 20270103): when the tree's
    # source set is byte-identical to the frozen manifest's registration
    # (minted at a green anchor), every extraction product in the sandbox
    # face is byte-valid and the per-module closure bookkeeping collapses
    # to one whole-tree hash.  Any source drift, missing manifest, or
    # parse failure -> False -> normal per-module path (fail-safe).
    # Modules without baseline entries still cold-extract: the face never
    # masks a born-clean gap.
    treefp_match = False
    fm_path = tree.parent / "frozen-cache" / "FROZEN-MANIFEST.md"
    try:
        _want = None
        for _ln in Path(fm_path).read_text(encoding="utf-8", errors="replace").splitlines():
            if _ln.startswith("tree_fp:"):
                _want = _ln.split(":", 1)[1].strip()
                break
        reg = {}
        for _ln in Path(tree.parent / "frozen-cache" / "SOURCE-MD5.txt").read_text(
                encoding="utf-8", errors="replace").splitlines():
            _p = _ln.split()
            if len(_p) == 2:
                reg[_p[0]] = _p[1]
        _drift = []
        for _name, _md in sorted(reg.items()):
            _vf = tree / _name
            if not _vf.is_file():
                _drift.append(_name + " vanished")
            elif hashlib.md5(_vf.read_bytes()).hexdigest() != _md:
                _drift.append(_name + " drifted")
        _extra = [f.name for f in tree.glob("*.v") if f.name not in reg]
        if _extra:
            _drift.append("%d new .v beyond registration" % len(_extra))
        if _want and not _drift:
            treefp_match = True
        elif _drift:
            print("GATE7-TREEFP: drift (%s...) - per-module path"
                  % "; ".join(_drift[:3]))
    except Exception:
        treefp_match = False
    if treefp_match:
        print("GATE7-TREEFP-SKIP: tree unchanged since freeze - whole-stage "
              "carry-over from the frozen account (%d modules)" % len(modules))

    # E-6 fp_scan (v4 coqdep whole-tree adjacency: the same loadpath
    # resolution the driver compile performs)
    _t0 = time.time()
    if treefp_match:
        adj, coqdep_clean = {}, True   # closure_fp never consulted on this path
        print("GATE7-V4: tree_fp face active - coqdep walk skipped "
              "(per-module fingerprint bookkeeping collapsed)")
    else:
        adj, coqdep_clean = dep_adj_coqdep(tree, modules, args.coqc)
        if not coqdep_clean:
            print("GATE7-V4: coqdep resolution warnings -> fingerprint skip "
                  "DISABLED this round (conservative full re-extraction)")
    span_write("fp_scan", _t0, time.time(),
               "run=%s coqdep_clean=%s treefp=%s order=%d"
               % (run_id, coqdep_clean, treefp_match, len(modules)))

    fp_cache = {}
    skip_hits, cold_mods, backfill_needed = [], [], []
    xdir = Path(args.extraction_dir) if args.extraction_dir else None
    if xdir:
        (xdir / "modules").mkdir(parents=True, exist_ok=True)
        (xdir / "rounds").mkdir(parents=True, exist_ok=True)

    N = len(modules)
    # ---- E-6 skip_scan: the v4/v5 tier decision for the WHOLE order before
    # any extraction.  Judgments are identical to the v6 interleaved pass:
    # fp, tier eligibility and baseline match are deterministic reads with no
    # cross-module coupling, so deciding first and extracting after cannot
    # change any skip/cold classification.
    _t0 = time.time()
    work = []  # [(i, mod, fp)] the round's real-extraction items
    for i, mod in enumerate(modules, 1):
        if mod in getattr(args, "skip", []):
            print(f"GATE7 [skip] {mod} (excluded by --skip)")
            continue
        if treefp_match:
            fp = "treefp"   # whole-tree face: per-module closure identity carries over
        else:
            fp = fp_cache.get(mod)
            if fp is None and mod not in fp_cache:
                fp = closure_fp(mod, adj, tree) if coqdep_clean else None
                fp_cache[mod] = fp
        b = base.get(mod)
        _bsecs = (b.get("secs") or 0) if b else 0
        _mlbytes = (b.get("ml_bytes") or 0) if b else 0
        # v5 six-clause tier gate (EXTRACT-DESIGN-001 E-1/E-2, user order
        # 20261221): only Tier-SKIP pieces (ml >= 30KB or previous extraction
        # >= 60s; legacy baseline entries without measurement fields default
        # ELIGIBLE so the live fp-skip win is preserved) may skip;
        # Tier-REDEXTRACT pieces re-extract every round (E-2) while their md5
        # stays registered in the round ledger.
        _tier_skip = (_mlbytes >= 30720 or _bsecs >= 60.0
                      or (_mlbytes == 0 and _bsecs == 0))
        if b is not None and b.get("driver_rc") == 0 \
                and b.get("magic_ml") is not None \
                and b.get("magic_mli") is not None \
                and (treefp_match or (fp and _tier_skip
                and b.get("closure_fp") == fp)):
            rec = {"names_total": b.get("names_total"),
                   "magic_ml": b.get("magic_ml"),
                   "magic_mli": b.get("magic_mli"),
                   "missing_candidates": list(b.get("missing_candidates") or []),
                   "driver_rc": b.get("driver_rc"), "secs": None,
                   "ml_bytes": b.get("ml_bytes"),
                   "note": "SKIP closure-fp hit (v4)",
                   "exclusions": list(b.get("exclusions") or []),
                   "closure_fp": (b.get("closure_fp") or fp) if treefp_match else fp}
            results[mod] = rec
            skip_hits.append(mod)
            if xdir and not (xdir / "modules" / (mod + ".ml")).exists():
                backfill_needed.append(mod)
            print("GATE7 [%d/%d] %s SKIP closure-fp=%s" % (i, N, mod, fp))
            print("GATE7 [%d/%d] %s secs=%s rc=%s"  # v6 F3 progress marker
                  % (i, N, mod, rec["secs"], rec["driver_rc"]))
            continue
        work.append((i, mod, fp))
    span_write("skip_scan", _t0, time.time(),
               "run=%s scanned=%d skip_hits=%d real_extract=%d"
               % (run_id, len(results) + len(work), len(skip_hits), len(work)))

    # ---- E-6 extract_batches: Tier-REDEXTRACT real-extraction batching ---
    # (v7: BATCH_SIZE=10 real-extraction items per merged driver; collision-
    #  free ambient scope per batch; fail-isolation fallback per item.)
    _t0 = time.time()
    n_batches = n_batch_ok = n_fallback_items = 0
    batch_items = []       # [(i, mod, fp, names, exclusions)] current batch
    pending_surf = set()   # union of member _name_surface (collision guard)
    pending_ext = set()    # union of member extraction lists

    def archive_product(mod):
        if xdir:
            ml = workdir / (mod + ".ml")
            mli = workdir / (mod + ".mli")
            if ml.exists():
                (xdir / "modules" / (mod + ".ml")).write_bytes(ml.read_bytes())
            if mli.exists():
                (xdir / "modules" / (mod + ".mli")).write_bytes(mli.read_bytes())

    def print_module_lines(i, mod, rec):
        # v4.1 single-pass per-module census line (unchanged v1 format --
        # .github/scripts/preflight_set.py parses exactly this face), plus
        # the v6 F3 progress marker.
        print("GATE7 [%d/%d] %s names=%s rc=%s magic=%s/%s missing=%d %s"
              % (i, N, mod, rec["names_total"], rec["driver_rc"],
                 rec["magic_ml"], rec["magic_mli"], len(rec["missing_candidates"]),
                 rec["note"][:80]))
        print("GATE7 [%d/%d] %s secs=%s rc=%s"  # v6 F3 progress marker
              % (i, N, mod, rec["secs"], rec["driver_rc"]))

    def flush_batch():
        nonlocal n_batches, n_batch_ok, n_fallback_items, batch_items
        if not batch_items:
            return
        n_batches += 1
        tag = "batch%03d" % n_batches
        members = [(m, nm) for _, m, _f, nm, _ex in batch_items]
        print("GATE7-BATCH [%s] merged driver (%d module(s)): %s"
              % (tag, len(members), "+".join(m for m, _ in members)[:200]))
        try:
            rc, secs, tail, bt0, bt1, teff = run_batch(
                members, tree, workdir, args.coqc, args.timeout, run_id, tag)
        except Exception as exc:
            # Spawn failure / odd decode on the merged driver: the same
            # fail-isolation contract as a coqc rc!=0.
            rc = -99
            secs = teff = None
            tail = "%s: %s" % (exc.__class__.__name__, str(exc)[:120])
            bt0 = bt1 = time.time()
        if rc == 0:
            n_batch_ok += 1
            for i, mod, fp, names, exclusions in batch_items:
                rec = account_from_products(mod, names, exclusions, workdir,
                                            rc, secs, bt0, bt1)
                rec["timeout_eff"] = teff          # v3 additive audit field
                rec["batch"] = tag                 # v7 additive: merged mint
                rec["closure_fp"] = fp  # v4: minted in the same furnace as the judgment
                cold_mods.append(mod)
                archive_product(mod)
                results[mod] = rec
                print_module_lines(i, mod, rec)
        else:
            # Fail-isolation (two phases retained): the batch is ONLY a
            # throughput device -- every member is re-extracted by the proven
            # solo path.  Stale-product guard first: a failed merged driver
            # may have left partial files; a solo run must account ONLY its
            # own fresh product.
            n_fallback_items += len(batch_items)
            print("GATE7-BATCH [%s] FAILED rc=%s %s -> per-item fallback (%d)"
                  % (tag, rc, " ".join((tail or "").split())[-160:],
                     len(batch_items)))
            for i, mod, fp, _names, _ex in batch_items:
                for stale in (workdir / (mod + ".ml"), workdir / (mod + ".mli")):
                    if stale.exists():
                        stale.unlink()
                try:
                    rec = run_module(mod, tree, workdir, args.coqc,
                                     args.timeout, run_id=run_id)
                except Exception as exc:
                    # One crashed module (external termination, spawn
                    # failure, odd decode) must not kill the whole gate:
                    # record it as a driver_failed entry and keep going.
                    print("GATE7 [%d/%d] %s DRIVER-CRASH %s: %s"
                          % (i, N, mod, exc.__class__.__name__,
                             str(exc)[:120]))
                    rec = {"names_total": None, "magic_ml": None, "magic_mli": None,
                           "missing_candidates": [], "driver_rc": -99, "secs": None,
                           "note": "DRIVER-CRASH (caught; run continues)",
                           "exclusions": []}
                rec["closure_fp"] = fp  # v4: minted in the same furnace as the judgment
                rec["batch"] = tag + "-fallback"   # v7 additive provenance
                cold_mods.append(mod)
                archive_product(mod)
                results[mod] = rec
                print_module_lines(i, mod, rec)
        batch_items = []

    for i, mod, fp in work:
        names, exclusions = extraction_names(mod, tree)
        if not names:
            rec = {"names_total": 0, "magic_ml": None, "magic_mli": None,
                   "missing_candidates": [], "driver_rc": None, "secs": None,
                   "note": "no top-level informative statements -- skipped",
                   "exclusions": exclusions, "ml_bytes": None}
            rec["closure_fp"] = fp  # v4: minted in the same furnace as the judgment
            cold_mods.append(mod)
            archive_product(mod)
            results[mod] = rec
            print_module_lines(i, mod, rec)
            continue
        # v7 scope-collision guard: a bare extraction name resolves against
        # the ambient scope of ALL the batch's Requires.  If this module
        # shares a top-level definition name (any declaration kind, via the
        # conservative _name_surface) with a member already batched, the
        # later import would shadow the earlier one and the merged driver
        # could extract a different definition than a solo driver would.
        # Such a module flushes the current batch and opens the next: every
        # formed batch keeps a collision-free ambient scope, so per-module
        # name resolution is identical to solo mode.
        surf = _name_surface(mod, tree)
        ext = set(names)
        if batch_items and ((ext & pending_surf) or (pending_ext & surf)):
            flush_batch()
            pending_surf, pending_ext = set(), set()
        batch_items.append((i, mod, fp, names, exclusions))
        pending_surf |= surf
        pending_ext |= ext
        if len(batch_items) >= BATCH_SIZE:
            flush_batch()
            pending_surf, pending_ext = set(), set()
    flush_batch()
    span_write("extract_batches", _t0, time.time(),
               "run=%s real_extract=%d batches=%d batch_ok=%d fallback_items=%d"
               % (run_id, len(work), n_batches, n_batch_ok, n_fallback_items))

    # ---- E-6 audit: totals + the baseline regression judgment (unchanged) --
    _t0 = time.time()
    tot_magic = sum((r["magic_ml"] or 0) + (r["magic_mli"] or 0) for r in results.values())
    tot_missing = sum(len(r["missing_candidates"]) for r in results.values())
    failed = sorted(m for m, r in results.items() if r["driver_rc"] not in (0, None))

    rc = 0
    if args.gate:
        if not args.baseline:
            print("GATE7-USAGE: --gate requires --baseline", file=sys.stderr)
            return 2
        regs = []
        for mod, r in results.items():
            b = base.get(mod)
            if b is None:
                if (r["magic_ml"] or 0) + (r["magic_mli"] or 0) > 0 or r["missing_candidates"]:
                    regs.append("%s NEW-module with magic/missing (born-clean violation)" % mod)
                continue
            if (r["magic_ml"] or 0) > (b.get("magic_ml") or 0) or \
               (r["magic_mli"] or 0) > (b.get("magic_mli") or 0):
                regs.append("%s magic growth %s/%s -> %s/%s"
                            % (mod, b.get("magic_ml"), b.get("magic_mli"),
                               r["magic_ml"], r["magic_mli"]))
            bmiss = set(b.get("missing_candidates") or [])
            newmiss = set(r["missing_candidates"]) - bmiss
            if newmiss:
                regs.append("%s new erasure candidates: %s" % (mod, sorted(newmiss)[:6]))
            if (r["driver_rc"] or 0) != 0 and (b.get("driver_rc") or 0) == 0:
                regs.append("%s driver regressed to rc=%s" % (mod, r["driver_rc"]))
        if regs:
            rc = 1
            print("GATE7-RED: %d regression(s) vs baseline" % len(regs))
            for r in regs:
                print("  " + r)
        else:
            print("GATE7-GREEN: no extraction-execution regression (modules=%d)" % len(results))
    else:
        print("GATE7-CENSUS: modules=%d magic_total=%d missing_candidates=%d driver_failed=%s"
              % (len(results), tot_magic, tot_missing, ",".join(failed) or "-"))
    span_write("audit", _t0, time.time(),
               "run=%s modules=%d magic_total=%d missing=%d driver_failed=%d "
               "gate=%s red=%s"
               % (run_id, len(results), tot_magic, tot_missing, len(failed),
                  "on" if args.gate else "off", "1" if rc == 1 else "0"))

    # ---- E-6 ledger_write: gate7 json / baseline promotion / round record --
    _t0 = time.time()
    baseline_written = False

    if args.json_out:
        Path(args.json_out).write_text(
            json.dumps({"modules": results,
                        "totals": {"magic": tot_magic, "missing": tot_missing}},
                       ensure_ascii=False, indent=1),
            encoding="utf-8")
    if args.baseline_out:
        if rc != 0:
            # v4 same-source law: fp is minted in the furnace of its own
            # judgment; a RED round must not promote a new baseline.
            print("GATE7-BASELINE-NOT-WRITTEN: %s (RED round -- no promotion)"
                  % args.baseline_out)
        else:
            modules_out = {}
            for m, r in results.items():
                modules_out[m] = {"names_total": r["names_total"],
                                  "magic_ml": r["magic_ml"],
                                  "magic_mli": r["magic_mli"],
                                  "missing_candidates": r["missing_candidates"],
                                  "driver_rc": r["driver_rc"],
                                  "exclusions": r["exclusions"],  # v2: additive
                                  "closure_fp": r.get("closure_fp")}  # v4
            Path(args.baseline_out).write_text(
                json.dumps({"modules": modules_out, "gate_ver": GATE_VER},
                           ensure_ascii=False, indent=1),
                encoding="utf-8")
            baseline_written = True
            print("GATE7-BASELINE-WRITTEN: %s (gate_ver=%s, skip_hits=%d/%d)"
                  % (args.baseline_out, GATE_VER, len(skip_hits), len(results)))
    if xdir:
        round_rec = {"gate_ver": GATE_VER, "coqdep_clean": coqdep_clean,
                     "modules_total": len(results),
                     "skip_hits": len(skip_hits), "cold": len(cold_mods),
                     "skip_modules": skip_hits, "cold_modules": cold_mods,
                     "backfill_needed": backfill_needed,
                     # v7 additive: Tier-REDEXTRACT batch faces
                     "batches": n_batches, "batch_ok": n_batch_ok,
                     "fallback_items": n_fallback_items,
                     "ts": time.strftime("%Y%m%dT%H%M%SZ", time.gmtime())}
        (xdir / "rounds" / ("gate7-" + round_rec["ts"] + ".json")).write_text(
            json.dumps(round_rec, ensure_ascii=False, indent=1), encoding="utf-8")
        print("GATE7-ARCHIVE: %s/modules +%d products, skip=%d cold=%d"
              % (str(xdir), len(cold_mods), len(skip_hits), len(cold_mods)))
    span_write("ledger_write", _t0, time.time(),
               "run=%s json_out=%s baseline_out=%s baseline_written=%s archive=%s"
               % (run_id, bool(args.json_out), args.baseline_out or "-",
                  baseline_written, bool(xdir)))
    return rc


if __name__ == "__main__":
    sys.exit(main())
