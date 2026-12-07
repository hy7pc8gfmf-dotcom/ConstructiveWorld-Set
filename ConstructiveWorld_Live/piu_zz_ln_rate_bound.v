(* ===================================================================== *)
(* piu_zz_ln_rate_bound.v                                                *)
(* Mission. The multiplicative structure of L_n := lcm(1..4n)/Phi_n and   *)
(*   its machine-checked rate tables: Phi_n divides lcm(1..4n) (witnessed *)
(*   quotient), Phi_n * L_n = lcm(1..4n), the Phi-weighted step and the   *)
(*   loose step via the add-4 bound on lcm(1..K+4), L_n <= lcm(1..4n),    *)
(*   positivity of L_n, and the rate-band sample tables L_n <= 29^n (up   *)
(*   band) and 28^n <= L_n (low band) as decidable Qle_bool lists over    *)
(*   registered sample points, each a closed bool pinned by vm_compute.   *)
(* Dependencies. Stdlib QArith/Lia/List/PeanoNat/Extraction; the in-tree  *)
(*   modules piu_zz_padic_clearing (Bid/BidT/Bdiv, zz_lcm_range, zz_Phi,  *)
(*   zz_L, zz_prodf_pos, zz_prodf_divides_P, zz_Pn_bounded,               *)
(*   zz_Pn_window_spec, zz_primeb_prime) and piu_zz_poincare_engine       *)
(*   (zq, piu_zz_qpow).                                                   *)
(* References. The same-name ConstructiveWorld-Main baseline module of    *)
(*   this development (statement content carried over; every statement    *)
(*   face recast from a Prop equality to a Set-carried BidT/Bid form;     *)
(*   zz_Phi_mul_L_eq renamed zz_Phi_mul_L_bid accordingly); ZZ 2020 v2    *)
(*   Lemma 3 semantics: L_n = lcm(1..4n)/Phi_n.                           *)
(* Constructivity. Every statement face is Set-typed: bool identities via *)
(*   BidT, integer identities via Bid, quotient witnesses via Bdiv (sigT  *)
(*   over Z); no Prop atom occurs in any statement or premise, and no     *)
(*   Qlt-in-sigT embedding site occurs.  Prop derivations live only       *)
(*   inside proof bodies (BidT_elim, Z.leb_le/Z.ltb_lt, lia/nia on Z).    *)
(*   Every proof ends in Defined, so every face stays transparent and     *)
(*   extractable; vm_compute is confined to the four closed bool tables   *)
(*   (concrete value pins).                                               *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""             *)
(*   piu_zz_ln_rate_bound.v (deps seeded in that root; r237 green driver).*)
(* ===================================================================== *)

From Stdlib Require Import QArith Lia List PeanoNat.
From Stdlib Require Import Extraction.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Import ListNotations.

(* ==================================================================== *)
(* Section 1. the lcm(1..K) stepping face (pure Z): positivity of lcm,  *)
(* the lcm <= product bound, and the four-factor add-4 step bound for   *)
(* lcm(1..K+4).  Statement faces are the Set-carried bool identity      *)
(* [BidT]; the Prop-side Z lemmas are discharged inside the proofs.     *)
(* ==================================================================== *)

Lemma zz_lcm_pos : forall a b : Z,
  BidT (Z.ltb 0 a) -> BidT (Z.ltb 0 b) -> BidT (Z.ltb 0 (Z.lcm a b)).
Proof.
  intros a b Ha Hb.
  apply BidT_elim in Ha. apply (proj1 (Z.ltb_lt 0 a)) in Ha.
  apply BidT_elim in Hb. apply (proj1 (Z.ltb_lt 0 b)) in Hb.
  apply BidT_intro. apply (proj2 (Z.ltb_lt 0 (Z.lcm a b))).
  pose proof (Z.lcm_nonneg a b) as Hnn.
  assert (Hne : Z.lcm a b <> 0%Z).
  { intro H0. apply Z.lcm_eq_0 in H0. destruct H0; lia. }
  lia.
Defined.

Lemma zz_lcm_range_pos : forall K : nat, BidT (Z.ltb 0 (zz_lcm_range K)).
Proof.
  induction K as [|K IH].
  - cbn [zz_lcm_range]. apply BidT_intro.
    apply (proj2 (Z.ltb_lt _ _)). lia.
  - cbn [zz_lcm_range]. apply zz_lcm_pos; [exact IH |].
    apply BidT_intro. apply (proj2 (Z.ltb_lt _ _)). lia.
Defined.

Lemma zz_lcm_le_mul : forall a b : Z,
  BidT (Z.ltb 0 a) -> BidT (Z.ltb 0 b) -> BidT (Z.leb (Z.lcm a b) (a * b)).
Proof.
  intros a b Ha Hb.
  apply BidT_elim in Ha. apply (proj1 (Z.ltb_lt 0 a)) in Ha.
  apply BidT_elim in Hb. apply (proj1 (Z.ltb_lt 0 b)) in Hb.
  apply BidT_intro. apply (proj2 (Z.leb_le (Z.lcm a b) (a * b))).
  apply (Z.divide_pos_le (Z.lcm a b) (a * b) ltac:(lia)).
  apply Z.lcm_least; unfold Z.divide; [exists b | exists a]; ring.
Defined.

Lemma zz_lcm_range_succ_le : forall K : nat,
  BidT (Z.leb (zz_lcm_range (S K)) (zz_lcm_range K * (Z.of_nat K + 1))).
Proof.
  intro K. cbn [zz_lcm_range].
  replace (Z.of_nat (S K)) with (Z.of_nat K + 1) by lia.
  apply zz_lcm_le_mul;
    [apply zz_lcm_range_pos | apply BidT_intro;
     apply (proj2 (Z.ltb_lt 0 (Z.of_nat K + 1))); lia].
Defined.

Lemma zz_lcm_range_add4_le : forall K : nat,
  BidT (Z.leb (zz_lcm_range (K + 4))
          (zz_lcm_range K * (Z.of_nat K + 1) * (Z.of_nat K + 2)
             * (Z.of_nat K + 3) * (Z.of_nat K + 4))).
Proof.
  intro K.
  apply BidT_intro. apply (proj2 (Z.leb_le _ _)).
  assert (S1 : (zz_lcm_range (K + 1) <= zz_lcm_range K * (Z.of_nat K + 1))%Z).
  { pose proof (zz_lcm_range_succ_le K) as H.
    apply BidT_elim in H. apply (proj1 (Z.leb_le _ _)) in H.
    replace (S K)%nat with (K + 1)%nat in H by lia. exact H. }
  assert (S2 : (zz_lcm_range (K + 2) <= zz_lcm_range (K + 1) * (Z.of_nat K + 2))%Z).
  { pose proof (zz_lcm_range_succ_le (K + 1)) as H.
    apply BidT_elim in H. apply (proj1 (Z.leb_le _ _)) in H.
    replace (S (K + 1))%nat with (K + 2)%nat in H by lia.
    replace (Z.of_nat (K + 1) + 1) with (Z.of_nat K + 2) in H by lia. exact H. }
  assert (S3 : (zz_lcm_range (K + 3) <= zz_lcm_range (K + 2) * (Z.of_nat K + 3))%Z).
  { pose proof (zz_lcm_range_succ_le (K + 2)) as H.
    apply BidT_elim in H. apply (proj1 (Z.leb_le _ _)) in H.
    replace (S (K + 2))%nat with (K + 3)%nat in H by lia.
    replace (Z.of_nat (K + 2) + 1) with (Z.of_nat K + 3) in H by lia. exact H. }
  assert (S4 : (zz_lcm_range (K + 4) <= zz_lcm_range (K + 3) * (Z.of_nat K + 4))%Z).
  { pose proof (zz_lcm_range_succ_le (K + 3)) as H.
    apply BidT_elim in H. apply (proj1 (Z.leb_le _ _)) in H.
    replace (S (K + 3))%nat with (K + 4)%nat in H by lia.
    replace (Z.of_nat (K + 3) + 1) with (Z.of_nat K + 4) in H by lia. exact H. }
  transitivity (((zz_lcm_range (K + 1) * (Z.of_nat K + 2)) * (Z.of_nat K + 3)) * (Z.of_nat K + 4)).
  - transitivity (((zz_lcm_range (K + 2) * (Z.of_nat K + 3)) * (Z.of_nat K + 4))%Z).
    + transitivity ((zz_lcm_range (K + 3) * (Z.of_nat K + 4))%Z).
      * exact S4.
      * apply Z.mul_le_mono_nonneg_r; [lia | exact S3].
    + apply Z.mul_le_mono_nonneg_r; [lia |].
      apply Z.mul_le_mono_nonneg_r; [lia | exact S2].
  - apply Z.mul_le_mono_nonneg_r; [lia |].
    apply Z.mul_le_mono_nonneg_r; [lia |].
    apply Z.mul_le_mono_nonneg_r; [lia | exact S1].
Defined.

(* ==================================================================== *)
(* Section 2. the multiplicative structure of L_n = lcm(1..4n)/Phi_n:   *)
(* the window product Phi_n divides lcm(1..4n) with an extracted        *)
(* quotient witness, the exact identity Phi_n * L_n = lcm(1..4n), the   *)
(* Phi-weighted step, the loose step, the lcm upper bound and the       *)
(* positivity of L_n.                                                   *)
(* ==================================================================== *)

Lemma zz_Phi_div_lcm : forall n : nat,
  Bdiv (zz_Phi n) (zz_lcm_range (4 * n)%nat).
Proof.
  intro n.
  apply (zz_prodf_divides_P n (2 * n)%nat).
  intros k Hk Hinp. apply zz_j_div_lcm_P.
  - pose proof (zz_Pn_window_spec n k Hinp) as Hw.
    apply Bool.andb_true_iff in Hw. destruct Hw as [Hpk _].
    pose proof (zz_primeb_prime k Hpk) as Hk1.
    apply (proj1 (PeanoNat.Nat.ltb_lt 1 k)) in Hk1. lia.
  - assert (Hb : BidT (PeanoNat.Nat.leb k (2 * n)%nat))
      by (apply zz_Pn_bounded; exact Hinp).
    apply BidT_elim in Hb.
    apply (proj1 (PeanoNat.Nat.leb_le k (2 * n)%nat)) in Hb. lia.
Defined.

Lemma zz_Phi_mul_L_bid : forall n : nat,
  Bid Z (zz_Phi n * zz_L n) (zz_lcm_range (4 * n)%nat).
Proof.
  intro n.
  pose proof (zz_Phi_div_lcm n) as HdP.
  assert (HPhi : (0 < zz_Phi n)%Z).
  { unfold zz_Phi. apply (proj1 (Z.ltb_lt 0 (zz_prodf n (2 * n)%nat))).
    apply zz_prodf_pos. }
  unfold zz_L. destruct HdP as [e He]. apply Bid_elim in He.
  replace (zz_lcm_range (4 * n)%nat) with (e * (zz_Phi n))
    by (rewrite (Z.mul_comm e (zz_Phi n)); exact He).
  rewrite Z.div_mul by lia. apply Bid_intro. apply Z.mul_comm.
Defined.

Theorem piu_zz_ln_step_phi : forall n : nat,
  BidT (Z.leb (zz_L (S n) * zz_Phi (S n))
          (zz_L n * zz_Phi n * (Z.of_nat (4 * n) + 1) * (Z.of_nat (4 * n) + 2)
             * (Z.of_nat (4 * n) + 3) * (Z.of_nat (4 * n) + 4))).
Proof.
  intro n.
  apply BidT_intro. apply (proj2 (Z.leb_le _ _)).
  assert (E1 : (zz_Phi (S n) * zz_L (S n) = zz_lcm_range (4 * S n)%nat)%Z).
  { pose proof (zz_Phi_mul_L_bid (S n)) as Hb. apply Bid_elim in Hb. exact Hb. }
  assert (E2 : (zz_Phi n * zz_L n = zz_lcm_range (4 * n)%nat)%Z).
  { pose proof (zz_Phi_mul_L_bid n) as Hb. apply Bid_elim in Hb. exact Hb. }
  replace (4 * S n)%nat with (4 * n + 4)%nat in E1 by lia.
  rewrite (Z.mul_comm (zz_L (S n)) (zz_Phi (S n))), E1.
  apply Z.le_trans with (zz_lcm_range (4 * n)%nat * (Z.of_nat (4 * n) + 1)
    * (Z.of_nat (4 * n) + 2) * (Z.of_nat (4 * n) + 3) * (Z.of_nat (4 * n) + 4)).
  - apply (proj1 (Z.leb_le _ _)). apply BidT_elim. apply zz_lcm_range_add4_le.
  - rewrite (Z.mul_comm (zz_L n) (zz_Phi n)), E2. apply Z.le_refl.
Defined.

Theorem piu_zz_ln_step_loose : forall n : nat,
  BidT (Z.leb (zz_L (S n))
          (zz_L n * zz_Phi n * (Z.of_nat (4 * n) + 1) * (Z.of_nat (4 * n) + 2)
             * (Z.of_nat (4 * n) + 3) * (Z.of_nat (4 * n) + 4))).
Proof.
  intro n.
  apply BidT_intro. apply (proj2 (Z.leb_le _ _)).
  assert (HPhi : (1 <= zz_Phi (S n))%Z)
    by (unfold zz_Phi; pose proof (zz_prodf_pos (S n) (2 * S n)%nat) as Hp0;
        apply (proj1 (Z.ltb_lt 0 (zz_prodf (S n) (2 * S n)%nat))) in Hp0; lia).
  assert (HL : (0 <= zz_L (S n))%Z).
  { pose proof (zz_lcm_range_pos (4 * S n)%nat) as Hl.
    apply BidT_elim in Hl. apply (proj1 (Z.ltb_lt 0 _)) in Hl.
    pose proof (zz_prodf_pos (S n) (2 * S n)%nat) as Hp.
    apply (proj1 (Z.ltb_lt 0 (zz_prodf (S n) (2 * S n)%nat))) in Hp.
    unfold zz_L, zz_Phi. apply Z.div_pos; lia. }
  pose proof (piu_zz_ln_step_phi n) as H.
  apply BidT_elim in H. apply (proj1 (Z.leb_le _ _)) in H.
  nia.
Defined.

Theorem piu_zz_ln_le_lcm : forall n : nat,
  BidT (Z.leb (zz_L n) (zz_lcm_range (4 * n)%nat)).
Proof.
  intro n.
  apply BidT_intro. apply (proj2 (Z.leb_le _ _)).
  assert (HPhi : (0 < zz_Phi n)%Z).
  { unfold zz_Phi. apply (proj1 (Z.ltb_lt 0 (zz_prodf n (2 * n)%nat))).
    apply zz_prodf_pos. }
  pose proof (zz_lcm_range_pos (4 * n)%nat) as Hl.
  apply BidT_elim in Hl. apply (proj1 (Z.ltb_lt 0 _)) in Hl.
  unfold zz_L.
  apply Z.div_le_upper_bound; [lia | nia].
Defined.

Theorem piu_zz_ln_pos : forall n : nat, BidT (Z.ltb 0 (zz_L n)).
Proof.
  intro n.
  apply BidT_intro. apply (proj2 (Z.ltb_lt 0 (zz_L n))).
  unfold zz_L.
  pose proof (zz_Phi_div_lcm n) as Hdiv.
  pose proof (zz_lcm_range_pos (4 * n)%nat) as Hl.
  apply BidT_elim in Hl. apply (proj1 (Z.ltb_lt 0 _)) in Hl.
  assert (Hp : (0 < zz_Phi n)%Z).
  { unfold zz_Phi. apply (proj1 (Z.ltb_lt 0 (zz_prodf n (2 * n)%nat))).
    apply zz_prodf_pos. }
  assert (HdivP : (zz_Phi n | zz_lcm_range (4 * n)%nat)%Z).
  { destruct Hdiv as [e He]. apply Bid_elim in He.
    exists e. lia. }
  pose proof (Z.divide_pos_le (zz_Phi n) (zz_lcm_range (4 * n)%nat)
                ltac:(lia) HdivP) as Hle.
  apply Z.div_str_pos. lia.
Defined.

(* ==================================================================== *)
(* Section 3. the rate-band sample tables.  For the up band the claim   *)
(* is L_n <= 29^n, for the low band 28^n <= L_n; both are decidable     *)
(* Qle_bool tests packed into bool tables over concrete sample points,  *)
(* and each table is pinned as a closed bool by vm_compute.             *)
(* ==================================================================== *)

Definition zz_ln_up_ok (n : nat) : bool :=
  Qle_bool (zq (zz_L n)) (piu_zz_qpow (29 # 1)%Q n).

Definition zz_ln_lo_ok (n : nat) : bool :=
  Qle_bool (piu_zz_qpow (28 # 1)%Q n) (zq (zz_L n)).

Definition zz_lo_big_pts : list nat := (253 :: 273 :: 303 :: 320 :: nil)%nat.
Definition zz_up_big_pts : list nat :=
  (64 :: 160 :: 234 :: 243 :: 248 :: 318 :: 319 :: nil)%nat.
Definition zz_up_small_list : list nat := (1 :: 2 :: 4 :: 6 :: 7 :: 9 :: nil)%nat.
Definition zz_lo_small_list : list nat := (2 :: 3 :: 5 :: 6 :: 8 :: 12 :: 16 :: nil)%nat.

Definition zz_up_small_all : bool := forallb zz_ln_up_ok zz_up_small_list.
Definition zz_lo_small_all : bool := forallb zz_ln_lo_ok zz_lo_small_list.
Definition zz_lo_big_all : bool := forallb zz_ln_lo_ok zz_lo_big_pts.
Definition zz_up_big_all : bool := forallb zz_ln_up_ok zz_up_big_pts.

Theorem zz_up_small_all_true : BidT zz_up_small_all.
Proof. vm_compute. apply BidT_intro. reflexivity. Defined.

Theorem zz_lo_small_all_true : BidT zz_lo_small_all.
Proof. vm_compute. apply BidT_intro. reflexivity. Defined.

Theorem zz_lo_big_all_true : BidT zz_lo_big_all.
Proof. vm_compute. apply BidT_intro. reflexivity. Defined.

Theorem zz_up_big_all_true : BidT zz_up_big_all.
Proof. vm_compute. apply BidT_intro. reflexivity. Defined.

(* ==================================================================== *)
(* Section 4. extraction of the computation face (concrete carrier      *)
(* Definitions only).                                                   *)
(* ==================================================================== *)

Extraction "piu_zz_ln_rate_bound_ext" zz_ln_up_ok zz_ln_lo_ok zz_L.

(* ==================================================================== *)
(* Section 5. assumption audit: one line per theorem of this piece.     *)
(* ==================================================================== *)

Print Assumptions zz_lcm_pos.
Print Assumptions zz_lcm_range_pos.
Print Assumptions zz_lcm_le_mul.
Print Assumptions zz_lcm_range_succ_le.
Print Assumptions zz_lcm_range_add4_le.
Print Assumptions zz_Phi_div_lcm.
Print Assumptions zz_Phi_mul_L_bid.
Print Assumptions piu_zz_ln_step_phi.
Print Assumptions piu_zz_ln_step_loose.
Print Assumptions piu_zz_ln_le_lcm.
Print Assumptions piu_zz_ln_pos.
Print Assumptions zz_up_small_all_true.
Print Assumptions zz_lo_small_all_true.
Print Assumptions zz_lo_big_all_true.
Print Assumptions zz_up_big_all_true.
