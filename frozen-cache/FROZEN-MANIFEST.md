# FROZEN-MANIFEST (SETCI-RSI-FRZ-001; deterministic; regen via scripts/extraction_freeze.py)
zip: frozen-cache/extraction_frozen.zip
zip_md5: 0e4139a131eb6f3411c452fc76a1b99e
members: 6903 (modules=6876 extraction .ml/.mli, rounds=27 fp-skip ledger files)
generated_utc: 2026-12-29T17:39:51Z
consume: yml seed step verifies zip md5 against this pin, then unzips into sandbox extraction/
  (cold face only: sandbox extraction/modules sparse or rounds absent).
  gate7 fingerprint-skip then mass-skips unchanged modules per the restored rounds ledger.
regen_law: K-rhythm — re-freeze in ONE commit (zip+manifest together) when extraction churn
  since last freeze exceeds the threshold; pinned md5 below must always match the zip bytes.
