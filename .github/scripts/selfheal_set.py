#!/usr/bin/env python3
"""selfheal_set.py -- Set repo self-heal legs (triage / heal / automerge /
heartbeat), modeled on the rocqwash selfheal_rocqwash.py shape.

Legs:
  triage+heal    --run-id RUN_ID
  automerge-only --automerge-only
  heartbeat      (no args)
Dispatch default (workflow_run): judge the finished run, heal infra-class
failures, then run the automerge leg. Schedule default: heartbeat only.

Hard-gate law: content-class reds (gate7 born-dirty, gate2, coqchk) are
never rerun; only infrastructure-class failures are rerun. Zero axioms of
the certification are touched by this script.
"""
import json
import os
import sys
import time
import urllib.error
import urllib.request

REPO = "hy7pc8gfmf-dotcom/ConstructiveWorld-Set"
PR_WF_FILE = "set-ci-pr.yml"
MAIN_WF_FILE = "set-ci-main.yml"
SUPPLY_PREFIX = "supply/"
NETRC = os.path.expanduser("~") + "/../..//ComplexAnalysis/attn/_gh_netrc"

INFRA_STEP_MARKERS = (
    "checkout", "upload", "download", "cache",
    "Set up job", "Cleanup", "seed", "Seed",
)
CONTENT_STEP_MARKERS = (
    "gate7", "gate2", "gate1", "gate4", "gate5", "gate6",
    "coqchk", "Build Live tree",
)


def netrc_token():
    """Read the api.github.com login/password pair (never printed)."""
    path = r"D:\ComplexAnalysis\attn\_gh_netrc"
    if not os.path.exists(path):
        return None, None
    login = pw = None
    current = None
    for tok in open(path, encoding="utf-8", errors="replace").read().split():
        if tok == "machine":
            current = "_N_"
        elif current == "_N_":
            current = tok
        elif current == "api.github.com" and tok == "login":
            current = "_L_"
        elif current == "_L_":
            login, current = tok, "api.github.com"
        elif current == "api.github.com" and tok == "password":
            current = "_P_"
        elif current == "_P_":
            pw, current = tok, "api.github.com"
    return login, pw


def log(msg):
    print(time.strftime("%Y-%m-%dT%H:%M:%SZ") + " " + str(msg), flush=True)


def gh_api(path, method="GET", body=None):
    login, pw = netrc_token()
    if not login or not pw:
        return None, "netrc-missing"
    url = "https://api.github.com" + path
    req = urllib.request.Request(url, method=method)
    import base64
    cred = base64.b64encode((login + ":" + pw).encode()).decode()
    req.add_header("Authorization", "Basic " + cred)
    req.add_header("Accept", "application/vnd.github+json")
    data = None
    if body is not None:
        data = json.dumps(body).encode()
        req.add_header("Content-Type", "application/json")
    for attempt in range(4):
        try:
            with urllib.request.urlopen(req, data=data, timeout=60) as r:
                return json.loads(r.read().decode("utf-8")), None
        except urllib.error.HTTPError as e:
            if e.code in (500, 502, 503, 504) and attempt < 3:
                time.sleep(5 * (attempt + 1))
                continue
            try:
                return None, "http %d: %s" % (e.code, e.read().decode()[:200])
            except Exception:
                return None, "http %d" % e.code
        except urllib.error.URLError as e:
            if attempt < 3:
                time.sleep(5 * (attempt + 1))
                continue
            return None, "urlerror: %s" % e
    return None, "unreachable"


def curloptresolve_check(out):
    """Heartbeat leg: unset a poisoned global curloptresolve (dead-IP pin
    recurrence, five precedents)."""
    import subprocess
    r = subprocess.run(["git", "config", "--global", "--get",
                        "http.curloptresolve"], capture_output=True)
    val = r.stdout.decode().strip()
    if val:
        subprocess.run(["git", "config", "--global", "--unset",
                        "http.curloptresolve"], capture_output=True)
        out.append("heartbeat: curloptresolve poison found and unset (%s)" % val)
    else:
        out.append("heartbeat: curloptresolve clean")
    host = os.environ.get("SystemRoot", r"C:\Windows") + r"\System32\drivers\etc\hosts"
    if os.path.exists(host):
        txt = open(host, encoding="utf-8", errors="replace").read()
        for ln in txt.splitlines():
            s = ln.strip()
            if s and not s.startswith("#") and s.split()[-1] == "github.com" and len(s.split()) >= 2:
                ip = s.split()[0]
                rc = subprocess.run(["curl", "-sS", "--resolve",
                    "github.com:443:" + ip, "-o", "NUL", "-w", "%{http_code}",
                    "--max-time", "8",
                    "https://github.com/%s/info/refs?service=git-upload-pack" % REPO],
                    capture_output=True, shell=True)
                code = rc.stdout.decode().strip()
                if code == "200":
                    out.append("heartbeat: hosts pin %s alive" % ip)
                else:
                    out.append("heartbeat: hosts pin %s dead (%s) - rotator owns repin" % (ip, code))
                break


def classify_run(run_id, out):
    """Triage leg: classify failed jobs into infra (rerun) vs content (hard
    red, diagnose only)."""
    jobs, err = gh_api("/repos/%s/actions/runs/%s/jobs?per_page=20" % (REPO, run_id))
    if err or jobs is None:
        out.append("triage %s: jobs read failed (%s)" % (run_id, err))
        return "unknown"
    rerun_targets = []
    verdict = "green"
    for jb in jobs.get("jobs", []):
        if jb.get("conclusion") in ("success", "skipped", None):
            continue
        failed_steps = [s for s in jb.get("steps", [])
                        if s.get("conclusion") == "failure"]
        names = [s.get("name", "") for s in failed_steps]
        is_infra = bool(names) and all(
            any(m in n for m in INFRA_STEP_MARKERS) or "checkout" in n.lower()
            for n in names)
        is_content = any(any(m in n for m in CONTENT_STEP_MARKERS) for n in names)
        if is_content:
            verdict = "content-red"
            out.append("triage %s: job %s CONTENT red at %s - hard gate stays "
                       "red, diagnose only (no rerun)" % (run_id, jb.get("name"), names))
        elif is_infra:
            verdict = verdict if verdict == "content-red" else "infra"
            rerun_targets.append(jb.get("id"))
            out.append("triage %s: job %s INFRA red at %s - rerun-failed-jobs"
                       % (run_id, jb.get("name"), names))
        else:
            verdict = verdict if verdict == "content-red" else "unknown"
            out.append("triage %s: job %s red at %s - unclassified, hold"
                       % (run_id, jb.get("name"), names))
    # SETCI-PUBLISHRETRY-001 (20261231 · 王小雪侧同款移植): dual-path watchdog.
    #   build GREEN + publish legs red(INFRA) -> rerun-failed-jobs (publish-only;
    #     build never in the rerun table).
    #   build RED + publish legs red(INFRA)  -> dispatch publish-retry face with the
    #     failed parts (red-furnace products still land; rerun = reburning the old
    #     furnace is forbidden by user order 20261230).
    build_failed = any(
        jb.get("conclusion") == "failure" and "build" in jb.get("name", "").lower()
        for jb in jobs.get("jobs", []))
    publish_failed_parts = []
    for jb in jobs.get("jobs", []):
        if jb.get("conclusion") != "failure":
            continue
        nm = jb.get("name", "")
        if "publish" in nm.lower():
            import re as _re
            m = _re.search(r"part (\d+)", nm)
            if m:
                publish_failed_parts.append(m.group(1))
    if rerun_targets:
        if build_failed and publish_failed_parts:
            parts_csv = ",".join(sorted(set(publish_failed_parts)))
            body = {"ref": "main", "inputs": {"parts": parts_csv}}
            rc, err = gh_api("/repos/%s/actions/workflows/set-ci-publish-retry.yml/dispatches"
                             % REPO, method="POST", body=body)
            out.append("triage %s: build RED + publish shards %s red -> dispatch "
                       "publish-retry (no furnace rerun) -> %s"
                       % (run_id, parts_csv, "204 dispatched" if not err else "refused: %s" % err))
        else:
            rc, err = gh_api("/repos/%s/actions/runs/%s/rerun-failed-jobs" % (REPO, run_id),
                             method="POST")
            out.append("triage %s: rerun-failed-jobs (publish-only) -> %s"
                       % (run_id, "201 requested" if not err else "refused: %s" % err))
    return verdict


def head_ci_green(pr_number, head_sha, out):
    """Judge the newest current-head run of Set CI (PR) for this PR."""
    runs_a, aerr = gh_api("/repos/%s/actions/workflows/%s/runs?head_sha=%s&per_page=10"
                          % (REPO, PR_WF_FILE, head_sha))
    runs_b, berr = gh_api("/repos/%s/actions/workflows/%s/runs?event=pull_request&per_page=20"
                          % (REPO, PR_WF_FILE))
    if aerr or berr:
        out.append("#%s hold (runs read: %s %s)" % (pr_number, aerr, berr))
        return False
    seen, mine = set(), []
    for r in ((runs_a or {}).get("workflow_runs") or []) + ((runs_b or {}).get("workflow_runs") or []):
        if r.get("id") in seen:
            continue
        linked = any((p or {}).get("number") == pr_number
                     for p in (r.get("pull_requests") or []))
        if (r.get("head_sha") == head_sha or linked) and r.get("event") == "pull_request":
            seen.add(r.get("id"))
            mine.append(r)
    if not mine:
        out.append("#%s hold (no head CI yet)" % pr_number)
        return False
    newest = sorted(mine, key=lambda r: r.get("created_at", ""))[-1]
    if newest.get("status") != "completed":
        out.append("#%s hold (head CI running: run %s)" % (pr_number, newest.get("id")))
        return False
    if newest.get("conclusion") != "success":
        out.append("#%s hold (head CI %s: run %s)" % (pr_number, newest.get("conclusion"), newest.get("id")))
        return False
    out.append("#%s head CI green (run %s)" % (pr_number, newest.get("id")))
    return True


def automerge_leg(out):
    """Automerge leg: supply/* PRs, green head CI on Set CI (PR), mergeable
    clean -> one squash merge per pass; post-merge dispatch the main lane."""
    prs, err = gh_api("/repos/%s/pulls?state=open&per_page=20" % REPO)
    if err or prs is None:
        out.append("automerge: prs-list failed (%s)" % err)
        return
    merged_any = False
    for pr in prs:
        num = pr.get("number")
        ref = (pr.get("head") or {}).get("ref") or ""
        sha = (pr.get("head") or {}).get("sha") or ""
        if not ref.startswith(SUPPLY_PREFIX):
            continue
        if pr.get("draft"):
            out.append("#%s skip (draft)" % num)
            continue
        if pr.get("mergeable") is not True:
            one, oerr = gh_api("/repos/%s/pulls/%d" % (REPO, num))
            if oerr or not one:
                out.append("#%s hold (pr-read: %s)" % (num, oerr))
                continue
            if one.get("merged"):
                continue
            if one.get("mergeable") is not True:
                out.append("#%s hold (mergeable not clean)" % num)
                continue
        if not head_ci_green(num, sha, out):
            continue
        if merged_any:
            out.append("#%s queued (one merge per pass)" % num)
            continue
        _, merr = gh_api("/repos/%s/pulls/%d/merge" % (REPO, num), method="PUT",
                         body={"merge_method": "squash",
                               "commit_title": "automerge: PR #%d (supply lane, head CI green)" % num})
        if merr:
            out.append("#%s merge refused: %s" % (num, merr))
            continue
        merged_any = True
        out.append("#%d MERGED (squash, supply lane, head CI green)" % num)
        _, perr = gh_api("/repos/%s/actions/workflows/%s/dispatches" % (REPO, MAIN_WF_FILE),
                         method="POST", body={"ref": "main"})
        out.append("#%d post-merge main CI %s"
                   % (num, "dispatched" if not perr else "dispatch refused: %s" % perr))
    if not out or all(o.startswith("heartbeat") for o in out):
        out.append("automerge: no eligible supply/* PRs")


def main():
    argv = sys.argv[1:]
    run_id = None
    automerge_only = False
    if "--run-id" in argv:
        run_id = argv[argv.index("--run-id") + 1]
    automerge_only = "--automerge-only" in argv
    out = []

    curloptresolve_check(out)

    if run_id:
        classify_run(run_id, out)
    if not run_id or automerge_only:
        automerge_leg(out)

    log_path = "_selfheal_pass.log"
    with open(log_path, "a", encoding="utf-8") as f:
        for ln in out:
            f.write(ln + "\n")
    for ln in out:
        log(ln)
    print("SELFHEAL-PASS-DONE legs=%d" % len(out))


if __name__ == "__main__":
    main()
