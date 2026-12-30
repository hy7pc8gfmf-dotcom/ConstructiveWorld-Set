# -*- coding: utf-8 -*-
# upload_artifact_resumable.py — per-file resumable artifact uploader (SETCI-RSI-UPRESUME-001,
# user order 20261230: no retry-count limits; resumable instead). Talks the GitHub Actions
# Results API directly (the same surface actions/upload-artifact@v7 uses): env
# ACTIONS_RUNTIME_TOKEN + ACTIONS_RESULTS_URL + GITHUB_RUN_ID.
#
# Resume semantics: a per-shard manifest json lists files already uploaded (path+size);
# on any retry/rerun (self-hosted workspace persists) those files are skipped - upload
# continues from where it stopped. Retry loop is UNBOUNDED (60s backoff between failed
# rounds) - bounded only by the enclosing job timeout-minutes. No attempt-count caps.
import os, sys, json, time, hashlib, urllib.request, urllib.parse, io
sys.stdout.reconfigure(encoding="utf-8", errors="replace")

args = sys.argv[1:]
src = name = None
i = 0
while i < len(args):
    if args[i] == "--dir": src = args[i + 1]; i += 2
    elif args[i] == "--name": name = args[i + 1]; i += 2
    else: i += 1
if not src or not name:
    print("usage: upload_artifact_resumable.py --dir DIR --name ARTIFACT-NAME")
    sys.exit(2)

token = os.environ.get("ACTIONS_RUNTIME_TOKEN", "")
results = os.environ.get("ACTIONS_RESULTS_URL", "")
run_id = os.environ.get("GITHUB_RUN_ID", "")
if not (token and results and run_id):
    print("UPRESUME-FAIL: runner env missing (ACTIONS_RUNTIME_TOKEN/ACTIONS_RESULTS_URL/GITHUB_RUN_ID)")
    sys.exit(3)
if not os.path.isdir(src):
    print("UPRESUME: dir absent - nothing to upload (ignore semantics)"); sys.exit(0)

files = []
for root, dirs, fnames in os.walk(src):
    for f in sorted(fnames):
        full = os.path.join(root, f)
        rel = os.path.relpath(full, src).replace("\\", "/")
        files.append((rel, full, os.path.getsize(full)))
files.sort()
total = sum(s for _, _, s in files)
if not files:
    print("UPRESUME: empty dir - nothing to upload (ignore semantics)"); sys.exit(0)

manifest_path = os.path.join(src, ".upload_manifest_%s.json" % hashlib.md5(name.encode()).hexdigest()[:10])
done = {}
if os.path.exists(manifest_path):
    try:
        done = json.load(io.open(manifest_path, encoding="utf-8"))
    except Exception:
        done = {}
print("UPRESUME start name=%s files=%d total=%dB resumed=%d" % (name, len(files), total, len(done)), flush=True)

def http(req, data=None):
    return urllib.request.urlopen(req, data=data, timeout=300)

auth = {"Authorization": "Bearer " + token, "Content-Type": "application/json"}
create_url = "%s_apis/pipelines/workflows/%s/artifacts?api-version=7.0-preview&artifactName=%s" % (
    results, run_id, urllib.parse.quote(name, safe=""))
container = None
while True:
    try:
        req = urllib.request.Request(create_url, headers=auth, method="PUT")
        with http(req, b"{}") as resp:
            container = json.loads(resp.read().decode("utf-8", "replace"))["fileContainerResourceUrl"]
        break
    except Exception as e:
        print("UPRESUME create retry: %s" % str(e)[:120], flush=True)
        time.sleep(60)
sep = "&" if "?" in container else "?"
upl_headers = {"Authorization": "Bearer " + token, "Content-Type": "application/octet-stream"}

pending = [(rel, full, size) for rel, full, size in files if done.get(rel) != size]
round_no = 0
while pending:
    round_no += 1
    still = []
    for rel, full, size in pending:
        try:
            url = container + sep + "itemPath=" + urllib.parse.quote(rel, safe="")
            req = urllib.request.Request(url, headers=upl_headers, method="PUT")
            with io.open(full, "rb") as fh:
                http(req, fh.read())
            done[rel] = size
            io.open(manifest_path, "w", encoding="utf-8").write(json.dumps(done))
            print("UPRESUME %s -> %s (%dB)" % (rel, name, size), flush=True)
        except Exception as e:
            still.append((rel, full, size))
            print("UPRESUME retry %s: %s" % (rel, str(e)[:100]), flush=True)
    pending = still
    if pending:
        time.sleep(60)

finalize_body = json.dumps({"Size": str(total)}).encode("utf-8")
while True:
    try:
        req = urllib.request.Request(container, headers=auth, method="PATCH")
        with http(req, finalize_body) as resp:
            resp.read()
        break
    except Exception as e:
        print("UPRESUME finalize retry: %s" % str(e)[:120], flush=True)
        time.sleep(60)
print("UPRESUME-DONE name=%s files=%d total=%dB (resumed manifest=%d)" % (name, len(files), total, len(done)), flush=True)
