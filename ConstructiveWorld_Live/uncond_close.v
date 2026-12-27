(** * uncond_close: the six-seat assembly interface of the e-carrier
      conditional chain, pinned at the ZZ2020 witness channels.
    Mission.  The direct-face assembly over piu_zz_ec_mu_cond (Section EC
      of piu_zz_e_carrier, premise order Hp/Htri/Hcoef/Hesc/Hcage/Hexit)
      at the concrete witness triple A := planb4_g1_A, B := planb4_g1_B
      (planb4_g1_ab_def) and dv := l2_dv (planb4_l2_dv_cast).  Honest
      assembly position: two of six seats are closed born proofs
      (l2_dv_hp, planb4_l4_htri_mirror); the four remaining seats ride as
      explicit Set-typed premises in the verbatim slot faces of
      planb4_l4_fourslots, none claimed; the full zero-premise closure
      stays honest-deferred and the gap coordinates ride References.
    Dependencies.  Stdlib QArith; S02_CauchyComplete (real_lt); S03_QExp
      (real_metric); S10_KVQuantTrig (real_pi_geom); piu_zz_bridge_real
      (piu_zz_c0_criterion); piu1932_tight_bound_instantiated
      (piu1932_ck_alpha); piu_zz_e_carrier (piu_zz_ec_mu_cond,
      piu_zz_ec_sigma); planb4_l2_dv_cast (l2_dv, l2_dv_hp);
      planb4_l4_fourslots (slot faces, born carrier mirrors);
      planb4_g1_ab_def (planb4_g1_A, planb4_g1_B).
    References.  piu_zz_e_carrier.v:637-672 (Section EC shapes);
      piu1932_uncond_zz.v (six-premise interface twin); planb4_l4_fourslots.v
      (6-to-4 convergence twin); planb3_g1_calib_cert.v (registered
      coefficient-growth tension); zt21_hcage_narrowed.v,
      zt21_hexit_narrowed.v (cage, exit refutation coordinates);
      planb4_l4_hesc_nonzero.v (escape limb-2 explicit premise).
    Constructivity.  The statement face is Set-carried end to end
      (real_lt, QleT', the piu_mu comparator family, sigT); zero axioms,
      zero admits, zero postulates; single-application proof, Defined.
    Build.  coqc -native-compiler no -q -Q ConstructiveWorld_Live ""
      ConstructiveWorld_Live/uncond_close.v under cpu_guard.ps1 (Rocq
      9.3.0, cap 2700 s, cwd = the ConstructiveWorld-Set root). *)

From Stdlib Require Import QArith.QArith.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S10_KVQuantTrig.
Require Import piu_zz_bridge_real.
Require Import piu1932_tight_bound_instantiated.
Require Import piu_zz_e_carrier.
Require Import planb4_l2_dv_cast.
Require Import planb4_l4_fourslots.
Require Import planb4_g1_ab_def.

(* ================================================================== *)
(* Section 1. The assembly seat: two seats closed, four explicit.     *)
(* ================================================================== *)

Theorem uncond_close_cond :
  planb4_l4_hcoef_slot planb4_g1_A planb4_g1_B ->
  planb4_l4_hesc_slot planb4_g1_A planb4_g1_B ->
  planb4_l4_hcage_slot planb4_g1_A planb4_g1_B ->
  planb4_l4_hexit_slot ->
  forall q : Q, (0 < q)%Q ->
    real_lt (real_const (piu1932_ck_alpha piu_zz_c0_criterion 8 q))
            (real_metric real_pi_geom (real_const q)).
Proof.
  intros Hcoef Hesc Hcage Hexit q Hq.
  exact (piu_zz_ec_mu_cond planb4_g1_A planb4_g1_B l2_dv
           l2_dv_hp planb4_l4_htri_mirror Hcoef Hesc Hcage
           (planb4_l4_hexit_mirror Hexit) q Hq).
Defined.

(* ================================================================== *)
(* Section 2. Assumption audit (per-statement, tail).                 *)
(* ================================================================== *)

Print Assumptions uncond_close_cond.
Print Assumptions l2_dv_hp.
Print Assumptions planb4_l4_htri_mirror.
Print Assumptions planb4_l4_hexit_mirror.
Print Assumptions planb4_l4_hcoef_slot.
Print Assumptions planb4_l4_hesc_slot.
Print Assumptions planb4_l4_hcage_slot.
Print Assumptions planb4_l4_hexit_slot.
Print Assumptions piu_zz_ec_mu_cond.
Print Assumptions planb4_g1_A.
Print Assumptions planb4_g1_B.

(* ================================================================== *)
(* Section 3. Seat-status redness bites: the pinned channels violate  *)
(*            the two slots, on boolean comparators (vm_compute).     *)
(* ================================================================== *)

(* the coefficient-growth slot at the canonical pinning: the bound    *)
(* demands |A n|,|B n| <= 2^(pinning * n); the witness channel A 1    *)
(* already exceeds 2^(pinning * 1), so the seat is red at n = 1.      *)
Example uncond_close_hcoef_seat_red_n1 :
  Z.ltb (Z.pow 2 (Z.of_nat (piu_zz_ec_sigma * 1)))
        (Z.abs (planb4_g1_A 1)) = true.
Proof. vm_compute. reflexivity. Qed.

(* the cage slot: the bound demands dval(A n, B n) <= (13/400)^n;     *)
(* the pinned channels at n = 1 exceed it by four orders, so the      *)
(* seat is red at n = 1.                                              *)
Example uncond_close_hcage_seat_red_n1 :
  Qlt_bool (Qpower (13 # 400)%Q (Z.of_nat 1))
            (l2_dv (planb4_g1_A 1) (planb4_g1_B 1)) = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions uncond_close_hcoef_seat_red_n1.
Print Assumptions uncond_close_hcage_seat_red_n1.
