(* Extraction driver for the pn10 dual-layer leaf witness symbols.       *)
(* Self-contained computational closure: the rational layer recurrence,  *)
(* the certified tail carrier, and their q16/weight foundations.         *)
Require Import pn3_bbp_formula pn_w3_beta pn_w3_gamma transfer_bd_crl1p pn10_dual_layer_face.
From Stdlib Require Import Extraction.
Separate Extraction q16 c eps_trunc rem_bd I_rec eps_bd_crl1p
  wI_head wEpsBd_head.
