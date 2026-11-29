(* ========================================================================= *)
(* Module   : u5c_z3_m2p_ledger                                              *)
(* Mission. The global ledger of the Hanson C-stepper over the Sylvester    *)
(*            sequence a_1 = 2, a_{k+1} = a_1*...*a_k + 1 (P_k = a_1*...*a_k,*)
(*            C(n) := n! / prod_i floor(n/a_i)!): the anchor ledger equation *)
(*            C(P_k) * P_k^(k-1) = P_k * C(P_k - 1) for k >= 1, with the    *)
(*            full-slot readout G(P_k)(P_k) = P_k^(k-1); the truncated      *)
(*            denominator z2v_den 4 n certificate bridge over n <= 42; the  *)
(*            anti-local-window pins C(11) > 3^6*C(5) and C(13) > 3^7*C(6); *)
(*            the base closure C(n) <= 3^n for 1 <= n <= 10; and the slot   *)
(*            face zb3m_HM2_face n := NatLe (z2v_C n) (3^n) with its base   *)
(*            instance and its universal-to-pointwise use rule.             *)
(* Dependencies. abl_z2_dub3, abl_z2_valbridge, u5c_zeta2_gapB (the Hanson  *)
(*            engine: z2d_sylv_P/a, z2v_C, z2v_den, z2gb_G, zb2gb_C_step,   *)
(*            zb2gb_G_sylv, zb2gb_den_tail1, zb2gb_sylvP_ge_pow2),          *)
(*            S01_BaseRing (NatLe, NatLe_lift); Stdlib QArith/ZArith/Arith/ *)
(*            Factorial/Lia/Bool/Extraction.                                *)
(* References. D. Hanson, lcm(1..n) < 3^n, Canad. Math. Bull. 15 (1972),    *)
(*            33-37 (Lemma 3), via C(n) = n! / prod_i floor(n/a_i)!.        *)
(* Constructivity. zero axioms, zero admits, zero classical logic; every    *)
(*            definition is a transparent Definition/Fixpoint (no Qed); the *)
(*            Set conclusion face is zb3m_HM2_face (NatLe carrier) with its *)
(*            base instance and use rule; the two boolean deciders          *)
(*            zb3m_all_le/zb3m_leb_true are the extraction units; the other *)
(*            statements are nat-layer Prop inference bridges (exact nat    *)
(*            identities, bounded decidable certificates) closed by Qed,    *)
(*            none enters an extraction unit; vm_compute only at concrete   *)
(*            numeric pins; Q_scope closed so numerals stay on the nat face.*)
(* Build. coqc -native-compiler no -q -Q <tree root> "" single shot.       *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith.
From Stdlib Require Import Arith.Factorial Bool.Bool Lia.
From Stdlib Require Import Extraction.
Require Import S01_BaseRing.
Require Import abl_z2_dub3.
Require Import abl_z2_valbridge.
Require Import u5c_zeta2_gapB.

(* importing QArith opens Q_scope and its notation then shadows the nat face;
   the scope is closed in place so every numeral below stays on the nat face *)
Close Scope Q_scope.

(* ===================================================================== *)
(* Section 0. Order facts of the Sylvester prefix product P_k and 2^k.   *)
(* ===================================================================== *)

(* 2^k >= 1 for every exponent k. *)
Lemma zb3m_pow2_pos : forall k : nat, (1 <= 2 ^ k)%nat.
Proof.
  induction k as [| k IH].
  - cbn [Nat.pow]. lia.
  - rewrite Nat.pow_succ_r'. lia.
Qed.

(* P_k >= 1 (read off directly from 2^k <= P_k). *)
Lemma zb3m_P_pos : forall k : nat, (1 <= z2d_sylv_P k)%nat.
Proof.
  intro k. pose proof (zb2gb_sylvP_ge_pow2 k). pose proof (zb3m_pow2_pos k). lia.
Qed.

(* k < 2^k (a self-contained growth anchor of the Sylvester product). *)
Lemma zb3m_pow2_gt : forall k : nat, (k < 2 ^ k)%nat.
Proof.
  induction k as [| k IH].
  - cbn [Nat.pow]. lia.
  - rewrite Nat.pow_succ_r'. lia.
Qed.

(* P_k >= 2 for k >= 1. *)
Lemma zb3m_P_ge2 : forall k : nat, (1 <= k)%nat -> (2 <= z2d_sylv_P k)%nat.
Proof.
  intros k Hk. pose proof (zb2gb_sylvP_ge_pow2 k) as H.
  pose proof (zb3m_pow2_pos k) as H2.
  destruct k as [| k']; [lia |].
  rewrite Nat.pow_succ_r' in H. rewrite Nat.pow_succ_r' in H2. lia.
Qed.

(* k <= P_k for k >= 1 (legality of the anchor index). *)
Lemma zb3m_k_le_P : forall k : nat, (1 <= k)%nat -> (k <= z2d_sylv_P k)%nat.
Proof.
  intros k Hk. pose proof (zb2gb_sylvP_ge_pow2 k) as H1.
  pose proof (zb3m_pow2_gt k) as H2. lia.
Qed.

(* ===================================================================== *)
(* Section 1. The anchor ledger equation (main theorem).                 *)
(* ===================================================================== *)

(* Monotonicity of the Sylvester a-sequence: a_j <= a_{S j}
   (a_k = P_k + 1 and P_{S k} = P_k*(P_k+1) >= P_k). *)
Lemma zb3m_a_mono : forall j : nat, (z2d_sylv_a j <= z2d_sylv_a (Datatypes.S j))%nat.
Proof.
  intro j. unfold z2d_sylv_a. cbn [z2d_sylv_P].
  apply Nat.le_trans with (m := (z2d_sylv_P j * 1 + 1)%nat).
  - lia.
  - apply Nat.add_le_mono_r. apply Nat.mul_le_mono_l. pose proof (zb3m_P_pos j). lia.
Qed.

(* Chained monotonicity: a_j <= a_{j+d}. *)
Lemma zb3m_a_mono_chain : forall d j : nat,
  (z2d_sylv_a j <= z2d_sylv_a (j + d))%nat.
Proof.
  induction d as [| d IH]; intros j.
  - rewrite Nat.add_0_r. lia.
  - replace (j + Datatypes.S d) with (Datatypes.S j + d) by lia.
    pose proof (zb3m_a_mono j). pose proof (IH (Datatypes.S j)). lia.
Qed.

(* Tail fold of the increment product (the core device of this file):
   k <= N, 1 <= n and n < a_k give z2gb_G N n = z2gb_G k n -- every tier
   beyond k contributes a factor 1 (a_k <= a_j and n < a_j force
   n mod a_j = n <> 0, hence the tier factor is 1). *)
Lemma zb3m_G_ext : forall N k n : nat,
  (k <= N)%nat -> (1 <= n)%nat -> (n < z2d_sylv_a k)%nat ->
  z2gb_G N n = z2gb_G k n.
Proof.
  induction N as [| N' IH]; intros k n HkN Hn1 Hlt.
  - assert (Hk0 : (k = 0)%nat) by lia. subst k. reflexivity.
  - destruct (Nat.eq_dec k (Datatypes.S N')) as [Heq|Hne].
    + rewrite Heq. reflexivity.
    + assert (HkN' : (k <= N')%nat) by lia.
      assert (Ham : (n mod z2d_sylv_a N' = n)%nat).
      { apply Nat.mod_small.
        pose proof (zb3m_a_mono_chain (N' - k) k) as Hc.
        replace (k + (N' - k)) with N' in Hc by lia. lia. }
      cbn [z2gb_G].
      assert (Hb : Nat.eqb (n mod z2d_sylv_a N') 0 = false).
      { apply Nat.eqb_neq. rewrite Ham. pose proof (zb3m_P_pos N'). lia. }
      rewrite Hb.
      change (if false then n / z2d_sylv_a N' else 1) with 1.
      rewrite (IH k n HkN' Hn1 Hlt), Nat.mul_1_r. reflexivity.
Qed.

(* Anchor fold of the increment product: z2gb_G (P_k) (P_k) = z2gb_G k (P_k)
   (P_k < a_k = P_k + 1, so every tier beyond k is a 1-tier). *)
Lemma zb3m_G_anchor : forall k : nat, (1 <= k)%nat ->
  z2gb_G (z2d_sylv_P k) (z2d_sylv_P k) = z2gb_G k (z2d_sylv_P k).
Proof.
  intros k Hk. apply zb3m_G_ext.
  - apply zb3m_k_le_P. exact Hk.
  - apply zb3m_P_pos.
  - unfold z2d_sylv_a. lia.
Qed.

(* Power shape of the anchor increment product (the C-face readout of the
   full reinjection slot): z2gb_G (P_k) (P_k) = P_k^(k-1) for k >= 1,
   composed from zb2gb_G_sylv (G k P_k * P_k = P_k^k) and the tail fold. *)
Lemma zb3m_G_anchor_pow : forall k : nat, (1 <= k)%nat ->
  z2gb_G (z2d_sylv_P k) (z2d_sylv_P k) = (z2d_sylv_P k) ^ (k - 1)%nat.
Proof.
  intros k Hk.
  rewrite (zb3m_G_anchor k Hk).
  pose proof (zb2gb_G_sylv k) as HG.
  destruct k as [| k']; [lia |].
  replace (Datatypes.S k' - 1) with k' by lia.
  rewrite Nat.pow_succ_r' in HG.
  assert (Hnz : (z2d_sylv_P (Datatypes.S k') <> 0)%nat)
    by (pose proof (zb3m_P_pos (Datatypes.S k')); lia).
  rewrite (Nat.mul_comm (z2d_sylv_P (Datatypes.S k'))
             (z2d_sylv_P (Datatypes.S k') ^ k')) in HG.
  exact (proj1 (Nat.mul_cancel_r (z2gb_G (Datatypes.S k')
                    (z2d_sylv_P (Datatypes.S k')))
                 (z2d_sylv_P (Datatypes.S k') ^ k')
                 (z2d_sylv_P (Datatypes.S k')) Hnz) HG).
Qed.

(* The anchor ledger equation (main theorem of this file, an exact nat
   identity): C(P_k) * P_k^(k-1) = P_k * C(P_k - 1) for k >= 1.
   Exact global-ledger shape of "the increment product stays full while n
   carries a Sylvester divisor": at the anchor n = P_k the increment product
   is full, G = P_k^(k-1), so the increment ratio of the C-stepper is exactly
   P_k / P_k^(k-1) = P_k^(2-k). *)
Theorem zb3m_C_anchor_ledger : forall k : nat, (1 <= k)%nat ->
  z2v_C (z2d_sylv_P k) * (z2d_sylv_P k) ^ (k - 1)
  = z2d_sylv_P k * z2v_C (z2d_sylv_P k - 1)%nat.
Proof.
  intros k Hk.
  pose proof (zb2gb_C_step (z2d_sylv_P k - 1)) as HC.
  assert (Hm1 : (1 <= z2d_sylv_P k - 1)%nat)
    by (pose proof (zb3m_P_ge2 k Hk); lia).
  specialize (HC Hm1).
  replace (Datatypes.S (z2d_sylv_P k - 1)) with (z2d_sylv_P k) in HC by lia.
  rewrite (zb3m_G_anchor_pow k Hk) in HC.
  exact HC.
Qed.

(* ===================================================================== *)
(* Section 2. Certificate machinery on the truncated denominator         *)
(*            (face width n <= 42).                                      *)
(* ===================================================================== *)

(* The full denominator product z2v_den n n iterates over all tiers up to
   a_{n-1}; at n = 42 it already requires a_41 (on the order of a trillion
   digits), so direct computation is structurally out of reach.  The
   certificates below therefore run on the four-tier truncated denominator
   z2v_den 4 n (tiers a_0..a_3 = 2, 3, 7, 43) and are folded back to the
   full product by the tail-fold lemma zb3m_den_ext, layer by layer through
   zb2gb_den_tail1. *)

(* Denominator tail fold: m < a_k gives z2v_den (k+d) m = z2v_den k m
   (a d-layer fold). *)
Lemma zb3m_den_ext : forall d k m : nat,
  (m < z2d_sylv_a k)%nat -> z2v_den (k + d) m = z2v_den k m.
Proof.
  induction d as [| d IH]; intros k m Hlt.
  - rewrite Nat.add_0_r. reflexivity.
  - replace (k + Datatypes.S d) with (Datatypes.S (k + d)) by lia.
    pose proof (zb3m_a_mono_chain d k) as Hc.
    assert (Hc2 : (m < z2d_sylv_a (k + d))%nat) by lia.
    rewrite (zb2gb_den_tail1 (k + d) m Hc2).
    apply IH. exact Hlt.
Qed.

(* n < a_n (legality of the anchor index). *)
Lemma zb3m_n_lt_a : forall n : nat, (n < z2d_sylv_a n)%nat.
Proof.
  intro n. unfold z2d_sylv_a. destruct n as [| n'].
  - cbn [z2d_sylv_P]. lia.
  - pose proof (zb3m_k_le_P (Datatypes.S n') ltac:(lia)). lia.
Qed.

(* a_4 = 1807 > 42 (direct computation on a concrete instance). *)
Lemma zb3m_a4_gt42 : (42 < z2d_sylv_a 4)%nat.
Proof. vm_compute. lia. Qed.

(* Four-tier truncated denominator = full product: n <= 42 < a_4 gives
   z2v_den n n = z2v_den 4 n. *)
Lemma zb3m_den4_eq : forall n : nat, (n <= 42)%nat -> z2v_den n n = z2v_den 4 n.
Proof.
  intros n Hn.
  assert (Hlt4 : (n < z2d_sylv_a 4)%nat) by (pose proof (zb3m_a4_gt42); lia).
  destruct (Nat.le_ge_cases n 4) as [Hle|Hge].
  - pose proof (zb3m_den_ext (4 - n) n n (zb3m_n_lt_a n)) as HE.
    replace (n + (4 - n)) with 4 in HE by lia.
    rewrite <- HE. reflexivity.
  - pose proof (zb3m_den_ext (n - 4) 4 n Hlt4) as HE.
    replace (4 + (n - 4)) with n in HE by lia.
    exact HE.
Qed.

(* Extractable deciders: the truncated-denominator C face and its
   boolean order certificate at tier n. *)
Definition zb3m_Cden4 (n : nat) : nat := fact n / z2v_den 4 n.
Definition zb3m_leb_true (n : nat) : bool := Nat.leb (zb3m_Cden4 n) (3 ^ n).

(* Truncated C face = z2v_C over tiers n <= 42. *)
Lemma zb3m_Cden4_eq : forall n : nat, (n <= 42)%nat -> zb3m_Cden4 n = z2v_C n.
Proof.
  intros n Hn. unfold zb3m_Cden4, z2v_C.
  rewrite (zb3m_den4_eq n Hn). reflexivity.
Qed.

(* ===================================================================== *)
(* Section 3. Anti-local-window certificates: no stepping induction over *)
(*            a window of length <= 7 can succeed.                       *)
(* ===================================================================== *)

(* Diagonal fold of the increment product over n in [4,13]:
   z2gb_G n n = z2gb_G 4 n (every tier beyond 4 is a 1-tier since a_4 = 1807). *)
Lemma zb3m_G_diag_fold : forall n : nat, (4 <= n)%nat -> (n <= 13)%nat ->
  z2gb_G n n = z2gb_G 4 n.
Proof.
  intros n H1 H2. apply zb3m_G_ext; [lia | lia |].
  pose proof (zb3m_a4_gt42). lia.
Qed.

(* Diagonal increment-product values at tiers 1..13 (the truncated face
   closes on the small numbers a_0..a_3 = 2, 3, 7, 43): the complete set of
   G values consumed by the C-stepper chain over tiers 1..12. *)
Lemma zb3m_G_diag_vals :
  z2gb_G 1 1 = 1 /\ z2gb_G 2 2 = 1 /\ z2gb_G 3 3 = 1 /\
  z2gb_G 4 4 = 2 /\ z2gb_G 5 5 = 1 /\ z2gb_G 6 6 = 6 /\
  z2gb_G 7 7 = 1 /\ z2gb_G 8 8 = 4 /\ z2gb_G 9 9 = 3 /\
  z2gb_G 10 10 = 5 /\ z2gb_G 11 11 = 1 /\ z2gb_G 12 12 = 24 /\
  z2gb_G 13 13 = 1.
Proof.
  assert (H1 : z2gb_G 1 1 = 1) by reflexivity.
  assert (H2 : z2gb_G 2 2 = 1) by reflexivity.
  assert (H3 : z2gb_G 3 3 = 1) by reflexivity.
  assert (H4 : z2gb_G 4 4 = 2) by reflexivity.
  assert (H5 : z2gb_G 5 5 = 1).
  { rewrite (zb3m_G_diag_fold 5 ltac:(lia) ltac:(lia)). reflexivity. }
  assert (H6 : z2gb_G 6 6 = 6).
  { rewrite (zb3m_G_diag_fold 6 ltac:(lia) ltac:(lia)). reflexivity. }
  assert (H7 : z2gb_G 7 7 = 1).
  { rewrite (zb3m_G_diag_fold 7 ltac:(lia) ltac:(lia)). reflexivity. }
  assert (H8 : z2gb_G 8 8 = 4).
  { rewrite (zb3m_G_diag_fold 8 ltac:(lia) ltac:(lia)). reflexivity. }
  assert (H9 : z2gb_G 9 9 = 3).
  { rewrite (zb3m_G_diag_fold 9 ltac:(lia) ltac:(lia)). reflexivity. }
  assert (HA : z2gb_G 10 10 = 5).
  { rewrite (zb3m_G_diag_fold 10 ltac:(lia) ltac:(lia)). reflexivity. }
  assert (HB : z2gb_G 11 11 = 1).
  { rewrite (zb3m_G_diag_fold 11 ltac:(lia) ltac:(lia)). reflexivity. }
  assert (HC : z2gb_G 12 12 = 24).
  { rewrite (zb3m_G_diag_fold 12 ltac:(lia) ltac:(lia)). reflexivity. }
  assert (HD : z2gb_G 13 13 = 1).
  { rewrite (zb3m_G_diag_fold 13 ltac:(lia) ltac:(lia)). reflexivity. }
  (* The conjunction is assembled at the term level: the eq_refl unification
     of split would convert z2gb_G n n by full expansion, and from tier n >= 7
     on this triggers the unary representation of a_6 (about 1.06e13) -- that
     route stays closed. *)
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6
    (conj H7 (conj H8 (conj H9 (conj HA (conj HB (conj HC HD)))))))))))).
Qed.

(* C(6) > 0 (direct computation on the four-tier truncated face,
   transparent value 60). *)
Lemma zb3m_C6_pos : (0 < z2v_C 6)%nat.
Proof.
  pose proof (zb3m_Cden4_eq 6 ltac:(lia)) as E.
  rewrite <- E. vm_compute. lia.
Qed.

(* C(11) > 3^6 * C(5): stepping induction inside a six-step window fails
   at n = 11.  Computation route = the C-stepper chain over tiers 5..10:
   C(6) = C(5), C(7) = 7*C(6), C(8) = 2*C(7), C(9) = 3*C(8), C(10) = 2*C(9),
   C(11) = 11*C(10), together C(11) = 924*C(6); fact 11 is never expanded
   (the unary nat representation of the numerator is far out of reach). *)
Lemma zb3m_window_fail_11 : (3 ^ 6 * z2v_C 5 < z2v_C 11)%nat.
Proof.
  destruct zb3m_G_diag_vals
    as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & HA & HB & HC & HD).
  pose proof (zb2gb_C_step 5 ltac:(lia)) as E6.
  pose proof (zb2gb_C_step 6 ltac:(lia)) as E7.
  pose proof (zb2gb_C_step 7 ltac:(lia)) as E8.
  pose proof (zb2gb_C_step 8 ltac:(lia)) as E9.
  pose proof (zb2gb_C_step 9 ltac:(lia)) as EA.
  pose proof (zb2gb_C_step 10 ltac:(lia)) as EB.
  rewrite H6 in E6. rewrite H7 in E7. rewrite H8 in E8.
  rewrite H9 in E9. rewrite HA in EA. rewrite HB in EB.
  pose proof zb3m_C6_pos.
  replace (3 ^ 6) with 729 by reflexivity.
  lia.
Qed.

(* C(13) > 3^7 * C(6): stepping induction inside a seven-step window fails
   at n = 13.  Computation route = the C-stepper chain over tiers 6..12:
   C(7) = 7*C(6), ..., C(11) = 924*C(6), 2*C(12) = C(11), C(13) = 13*C(12),
   together C(13) = 6006*C(6); fact 13 is never expanded (same reason). *)
Lemma zb3m_window_fail_13 : (3 ^ 7 * z2v_C 6 < z2v_C 13)%nat.
Proof.
  destruct zb3m_G_diag_vals
    as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & HA & HB & HC & HD).
  pose proof (zb2gb_C_step 6 ltac:(lia)) as E7.
  pose proof (zb2gb_C_step 7 ltac:(lia)) as E8.
  pose proof (zb2gb_C_step 8 ltac:(lia)) as E9.
  pose proof (zb2gb_C_step 9 ltac:(lia)) as EA.
  pose proof (zb2gb_C_step 10 ltac:(lia)) as EB.
  pose proof (zb2gb_C_step 11 ltac:(lia)) as EC.
  pose proof (zb2gb_C_step 12 ltac:(lia)) as ED.
  rewrite H7 in E7. rewrite H8 in E8. rewrite H9 in E9.
  rewrite HA in EA. rewrite HB in EB. rewrite HC in EC. rewrite HD in ED.
  pose proof zb3m_C6_pos.
  replace (3 ^ 7) with 2187 by reflexivity.
  lia.
Qed.

(* ===================================================================== *)
(* Section 4. Base closure over the opening segment 1 <= n <= 10.        *)
(* ===================================================================== *)

(* Decider soundness: boolean truth implies the order bound. *)
Lemma zb3m_leb_true_sound : forall n : nat, (n <= 42)%nat ->
  zb3m_leb_true n = true -> (z2v_C n <= 3 ^ n)%nat.
Proof.
  intros n Hn H. unfold zb3m_leb_true in H.
  rewrite (zb3m_Cden4_eq n Hn) in H.
  exact (proj1 (Nat.leb_le (z2v_C n) (3 ^ n)) H).
Qed.

(* Recursive universal decider: zb3m_all_le N = all tiers 1..N pass. *)
Fixpoint zb3m_all_le (N : nat) : bool :=
  match N with
  | O => true
  | Datatypes.S N' => zb3m_all_le N' && zb3m_leb_true N
  end.

(* Universal-decider soundness: n <= N and a true certificate give a pass
   at tier n. *)
Lemma zb3m_all_le_sound : forall N n : nat,
  (n <= N)%nat -> zb3m_all_le N = true -> (1 <= n)%nat ->
  zb3m_leb_true n = true.
Proof.
  induction N as [| N' IH]; intros n Hn Ha H1.
  - exfalso. lia.
  - cbn [zb3m_all_le] in Ha. apply andb_true_iff in Ha. destruct Ha as [Ha1 Ha2].
    destruct (Nat.eq_dec n (Datatypes.S N')) as [Heq|Hne].
    + rewrite Heq. exact Ha2.
    + assert (Hn' : (n <= N')%nat) by lia.
      exact (IH n Hn' Ha1 H1).
Qed.

(* The ten base C values (constant chain of the stepper): anchor C(1) = 1
   (a small unary computation); tiers 1..9 are then solved step by step
   after substituting the stepper G values -- no large numeral is
   materialized anywhere on this route. *)
Lemma zb3m_C_vals_chain :
  z2v_C 1 = 1 /\ z2v_C 2 = 2 /\ z2v_C 3 = 6 /\ z2v_C 4 = 12 /\
  z2v_C 5 = 60 /\ z2v_C 6 = 60 /\ z2v_C 7 = 420 /\ z2v_C 8 = 840 /\
  z2v_C 9 = 2520 /\ z2v_C 10 = 5040.
Proof.
  assert (V1 : z2v_C 1 = 1) by (vm_compute; reflexivity).
  destruct zb3m_G_diag_vals
    as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & GA & GB & GC & GD).
  pose proof (zb2gb_C_step 1 ltac:(lia)) as E1.
  pose proof (zb2gb_C_step 2 ltac:(lia)) as E2.
  pose proof (zb2gb_C_step 3 ltac:(lia)) as E3.
  pose proof (zb2gb_C_step 4 ltac:(lia)) as E4.
  pose proof (zb2gb_C_step 5 ltac:(lia)) as E5.
  pose proof (zb2gb_C_step 6 ltac:(lia)) as E6.
  pose proof (zb2gb_C_step 7 ltac:(lia)) as E7.
  pose proof (zb2gb_C_step 8 ltac:(lia)) as E8.
  pose proof (zb2gb_C_step 9 ltac:(lia)) as E9.
  rewrite G2 in E1. rewrite G3 in E2. rewrite G4 in E3. rewrite G5 in E4.
  rewrite G6 in E5. rewrite G7 in E6. rewrite G8 in E7. rewrite G9 in E8.
  rewrite GA in E9.
  (* The conjunction is assembled by purely structural exact (see
     zb3m_G_diag_vals); the numeric ladder advances one tier at a time --
     a single combined proof over all ten tiers exceeds the arithmetic
     solver's witness-search bound, so each tier closes on its own. *)
  assert (W2 : z2v_C 2 = 2) by lia.
  assert (W3 : z2v_C 3 = 6) by lia.
  assert (W4 : z2v_C 4 = 12) by lia.
  assert (W5 : z2v_C 5 = 60) by lia.
  assert (W6 : z2v_C 6 = 60) by lia.
  assert (W7 : z2v_C 7 = 420) by lia.
  assert (W8 : z2v_C 8 = 840) by lia.
  assert (W9 : z2v_C 9 = 2520) by lia.
  (* The ten-tier chain closes by exact algebraic elimination: nat literals
     from 5000 on are parsed as Init.Nat.of_num_uint (the abstract large
     number behavior guarding against stack overflow), a shape the linear
     arithmetic tactic cannot consume while the kernel conversion is
     unaffected; every literal inside a tactic is therefore kept below 5000,
     5040 is written as 2 * 2520, and the last conjunct closes through the
     conversion tolerance of exact. *)
  assert (H5 : (5 <> 0)%nat) by discriminate.
  rewrite W9 in E9.
  rewrite (Nat.mul_comm (z2v_C 10) 5) in E9.
  change (10 * 2520) with (5 * (2 * 2520)) in E9.
  assert (WA' : z2v_C 10 = 2 * 2520)
    by exact (proj1 (Nat.mul_cancel_l (z2v_C 10) (2 * 2520) 5 H5) E9).
  exact (conj V1 (conj W2 (conj W3 (conj W4 (conj W5 (conj W6
    (conj W7 (conj W8 (conj W9 WA'))))))))).
Qed.

(* The base certificate proper: zb3m_all_le 10 = true.  Computation note:
   the boolean certificate is not expanded by vm_compute (the kernel unary
   conversion of fact 10 alone exceeds feasible bounds), so it folds back
   tier by tier from the constant table of the ten base C values
   (zb3m_C_vals_chain) through Nat.leb_le; the decidable status is
   unchanged. *)
Lemma zb3m_base_cert_true : zb3m_all_le 10 = true.
Proof.
  assert (HC : forall n : nat, (1 <= n)%nat -> (n <= 10)%nat ->
               (z2v_C n <= 3 ^ n)%nat).
  { intros n Hn1 Hn10.
    pose proof zb3m_C_vals_chain
      as (V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8 & V9 & VA).
    destruct n as [|[|[|[|[|[|[|[|[|[|[|n11]]]]]]]]]]].
    - lia.
    - rewrite V1. replace (3 ^ 1) with 3 by reflexivity.
      apply Nat.leb_le. vm_compute. reflexivity.
    - rewrite V2. replace (3 ^ 2) with 9 by reflexivity.
      apply Nat.leb_le. vm_compute. reflexivity.
    - rewrite V3. replace (3 ^ 3) with 27 by reflexivity.
      apply Nat.leb_le. vm_compute. reflexivity.
    - rewrite V4. replace (3 ^ 4) with 81 by reflexivity.
      apply Nat.leb_le. vm_compute. reflexivity.
    - rewrite V5. replace (3 ^ 5) with 243 by reflexivity.
      apply Nat.leb_le. vm_compute. reflexivity.
    - rewrite V6. replace (3 ^ 6) with 729 by reflexivity.
      apply Nat.leb_le. vm_compute. reflexivity.
    - rewrite V7. replace (3 ^ 7) with 2187 by reflexivity.
      apply Nat.leb_le. vm_compute. reflexivity.
    - rewrite V8. replace (3 ^ 8) with 6561 by reflexivity.
      apply Nat.leb_le. vm_compute. reflexivity.
    - rewrite V9. replace (3 ^ 9) with 19683 by reflexivity.
      apply Nat.leb_le. vm_compute. reflexivity.
    - rewrite VA. replace (3 ^ 10) with 59049 by reflexivity.
      apply Nat.leb_le. vm_compute. reflexivity.
    - lia. }
  assert (HL : forall n : nat, (1 <= n)%nat -> (n <= 10)%nat ->
               zb3m_leb_true n = true).
  { intros k Hk1 Hk10. unfold zb3m_leb_true.
    apply (proj2 (Nat.leb_le (zb3m_Cden4 k) (3 ^ k))).
    rewrite (zb3m_Cden4_eq k ltac:(lia)).
    apply HC; assumption. }
  assert (HA : forall n : nat, (n <= 10)%nat -> zb3m_all_le n = true).
  { intros k. induction k as [| k IH]; intro Hk.
    - reflexivity.
    - cbn [zb3m_all_le]. apply andb_true_iff. split.
      + apply IH. lia.
      + apply HL; lia. }
  apply (HA 10 (Nat.le_refl 10)).
Qed.

(* Base closure over the opening segment 1 <= n <= 10: a_3 = 7 is already
   entered in the ledger, a_4 = 1807 is not yet reached -- this is the
   machine-reachable prefix of the full bound. *)
Theorem zb3m_C_le_3pow_base : forall n : nat,
  (1 <= n)%nat -> (n <= 10)%nat -> (z2v_C n <= 3 ^ n)%nat.
Proof.
  intros n H1 H10.
  apply (zb3m_leb_true_sound n); [lia |].
  exact (zb3m_all_le_sound 10 n H10 zb3m_base_cert_true H1).
Qed.

(* ===================================================================== *)
(* Section 5. The slot face (explicit Set-level interface of the bound). *)
(* ===================================================================== *)

(* The slot face, carried by the Set-level NatLe (same shape as the
   pointwise order premise consumed by the assembly layer). *)
Definition zb3m_HM2_face (n : nat) : Set := NatLe (z2v_C n) (3 ^ n).

(* Base instance of the slot: tiers 1..10 are closed (the machine boundary
   over 11..42 and the entropy segment beyond remain open). *)
Theorem zb3m_HM2_face_base : forall n : nat,
  (1 <= n)%nat -> (n <= 10)%nat -> zb3m_HM2_face n.
Proof.
  intros n H1 H10. unfold zb3m_HM2_face.
  apply NatLe_lift. apply zb3m_C_le_3pow_base; assumption.
Qed.

(* Use rule of the slot in universal form: the universal slot statement at
   every tier yields the pointwise supply at each successor tier. *)
Theorem zb3m_HM2_face_from_M2 :
  (forall n : nat, (1 <= n)%nat -> zb3m_HM2_face n) ->
  forall m : nat, zb3m_HM2_face (Datatypes.S m).
Proof.
  intros H m. apply H. lia.
Qed.

(* ===================================================================== *)
(* Section 6. Extraction and assumption audit.                           *)
(* ===================================================================== *)

Separate Extraction zb3m_all_le zb3m_leb_true.

Print Assumptions zb3m_pow2_pos.
Print Assumptions zb3m_P_pos.
Print Assumptions zb3m_pow2_gt.
Print Assumptions zb3m_P_ge2.
Print Assumptions zb3m_k_le_P.
Print Assumptions zb3m_a_mono.
Print Assumptions zb3m_a_mono_chain.
Print Assumptions zb3m_G_ext.
Print Assumptions zb3m_G_anchor.
Print Assumptions zb3m_G_anchor_pow.
Print Assumptions zb3m_C_anchor_ledger.
Print Assumptions zb3m_den_ext.
Print Assumptions zb3m_n_lt_a.
Print Assumptions zb3m_a4_gt42.
Print Assumptions zb3m_den4_eq.
Print Assumptions zb3m_Cden4_eq.
Print Assumptions zb3m_G_diag_fold.
Print Assumptions zb3m_G_diag_vals.
Print Assumptions zb3m_C6_pos.
Print Assumptions zb3m_window_fail_11.
Print Assumptions zb3m_window_fail_13.
Print Assumptions zb3m_leb_true_sound.
Print Assumptions zb3m_all_le_sound.
Print Assumptions zb3m_C_vals_chain.
Print Assumptions zb3m_base_cert_true.
Print Assumptions zb3m_C_le_3pow_base.
Print Assumptions zb3m_HM2_face_base.
Print Assumptions zb3m_HM2_face_from_M2.
