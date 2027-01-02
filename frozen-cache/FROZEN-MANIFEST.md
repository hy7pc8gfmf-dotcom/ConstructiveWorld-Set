# FROZEN-MANIFEST (SETCI-RSI-FRZ-001; deterministic; regen via scripts/extraction_freeze.py)
zip: frozen-cache/extraction_frozen.zip
zip_md5: e365344d8ca6fc990ca723c69a5ddae7
members: 7151 (modules=7118 extraction .ml/.mli, rounds=33 fp-skip ledger files)
generated_utc: 2027-01-02T18:18:57Z
consume: yml seed step verifies zip md5 against this pin, then unzips into sandbox extraction/
  (cold face only: sandbox extraction/modules sparse or rounds absent).
  gate7 fingerprint-skip then mass-skips unchanged modules per the restored rounds ledger.
regen_law: K-rhythm — re-freeze in ONE commit (zip+manifest together) when extraction churn
  since last freeze exceeds the threshold; pinned md5 below must always match the zip bytes.
tree_fp: f2c719670c7822700158a33c94dd995999b0621c850b76b9101dc9750250ce14
source_md5_count: 2269
source_md5_file: frozen-cache/SOURCE-MD5.txt
