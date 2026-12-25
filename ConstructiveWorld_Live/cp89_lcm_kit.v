(* cp89_lcm_kit.v
   Mission. Thin assembly module of the lcm-kit cast in the zero-axiom
   Q-enclosure form: it re-exports the prime-power lcm characterization
   at N level (cp89_lcm_kit_leaf_lcm), the log-kit with the Set-carried
   Q order/equality toolbox, the N-to-Q transfer encodings and the atanh
   and ln 2 bracket machinery (cp89_lcm_kit_leaf_ln), the conversion leaf
   with the certified ln 2 bracket literals ln2_S40/ln2_hi/ln2_lo and the
   N-level split sieve data (cp89_lcm_kit_leaf_qr), the lower-side kit
   with the per-prime split faces and the bracket pair logp_lb/logp_ub
   (cp89_lcm_kit_leaf_lower), and the analytic batch carrying the five
   named Track 1 roster faces ln_1_minus_ge_partial, ln_atanh_lower,
   ln_atanh_upper, ln2_ge_partial, ln2_le_partial_geo in the certified
   Q-enclosure form (cp89_lcm_kit_final).  This module declares no
   statements of its own; it re-exports the kit export surface from the
   four leaves and the analytic final.
   Dependencies. Stdlib QArith.QArith QArith.Qabs ZArith Lia Lqa List;
   cp89_lcm_kit_leaf_lcm, cp89_lcm_kit_leaf_ln, cp89_lcm_kit_leaf_qr,
   cp89_lcm_kit_leaf_lower, cp89_lcm_kit_final.
   References. The printed R-form contract of the kit: the reference
   copies work/_assembled.v and work/_pr_p4c_kitfinal_copy.v (section 2.1
   export surface of the proof spec); the QltT'/QltT/QeqT Set-carrier
   convention of the S02_CauchyComplete tree; the real-layer face
   readings per the piu_zz_nail_mu convention.
   Constructivity. All carriers are nat or Q; every statement face is
   Set-carried; no Coq.Reals import anywhere in the six-file closure;
   every re-exported face is closed at birth (axiom guard over the
   closure: 90 statements, all Closed under the global context).
   Build. coqc -native-compiler no -q -Q <workdir> "" cp89_lcm_kit.v
*)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia Lqa.
From Stdlib Require Import List.

Require Export cp89_lcm_kit_leaf_lcm.
Require Export cp89_lcm_kit_leaf_ln.
Require Export cp89_lcm_kit_leaf_qr.
Require Export cp89_lcm_kit_leaf_lower.
Require Export cp89_lcm_kit_final.
