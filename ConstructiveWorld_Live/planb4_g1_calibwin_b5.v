(* ===================================================================== *)
(** * planb4_g1_calibwin_b5: point-wise calibration anchors for n = 31..36.

    Mission.  Certifies the assembled linear-form channels [planb4_abqA]
      and [planb4_abqB] at n = 31..36 on the Set-level equality carrier
      [zzId]: group (b) proves the integer-valued rational round trip
      [Qeq_bool (inject_Z (Qnum q)) q = true] for both channels, and
      group (c) proves exact agreement of [Qnum] with the frozen tables
      [planb3_g1_A] and [planb3_g1_B].  A general-n algebraic reduction
      proves equivalence with a truncated integer-series evaluator so each
      point closes in one shared [vm_compute] step.

    Dependencies.  [zzm1_gauss] ([zzId], [gz]), [zzm2_qpoly],
      [zzm1b_linform_bridge], [planb4_g1_laur_extract],
      [planb4_g1_rs_channel], [planb4_g1_ab_def], [planb3_g1_calib];
      Stdlib [QArith], [Qcanon], [ZArith], [List], [Arith], [Lia].

    References.  Zeilberger and Zudilin (2020), Proposition 1;
      [planb4_g1_ab_def] and [planb3_g1_calib] (n = 1..40 tables).

    Constructivity.  Purely constructive with zero axioms and zero
      admits.  All top-level statements are Set-carried on [zzId], and
      every definition and proof closes with [Defined].

    Build.  coqc -native-compiler no -q -Q . "" planb4_g1_calibwin_b5.v *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith QArith.Qcanon ZArith.ZArith.
From Stdlib Require Import Lists.List Arith.Arith Lia.
Import ListNotations.
Require Import zzm1_gauss.
Require Import zzm2_qpoly.
Require Import zzm1b_linform_bridge.
Require Import planb4_g1_laur_extract.
Require Import planb4_g1_rs_channel.
Require Import planb4_g1_ab_def.
Require Import planb3_g1_calib.

(* ===================================================================== *)
(* Section 0. Shared fast algebraic evaluators for poles, polynomial     *)
(* quotient, and canonicalized finite sums.                              *)
(* ===================================================================== *)

Section FastEval.
Open Scope Z_scope.

(* Truncated multiplication by R(u) = 2 - 18u + 67u^2 - 128u^3 + 125u^4 - 50u^5. *)
Fixpoint mul_R_go (k : nat) (c0 c1 c2 c3 c4 : Z) (xs : list Z) : list Z :=
  match k with
  | O => nil
  | S k' =>
      let x := match xs with nil => 0 | h :: _ => h end in
      let t := match xs with nil => nil | _ :: t' => t' end in
      (2 * x - 18 * c0 + 67 * c1 - 128 * c2 + 125 * c3 - 50 * c4)
      :: mul_R_go k' x c0 c1 c2 c3 t
  end.

Definition mul_R (k : nat) (xs : list Z) : list Z :=
  mul_R_go k 0 0 0 0 0 xs.

Fixpoint pow_R (k m : nat) (acc : list Z) : list Z :=
  match m with
  | O => acc
  | S m' => pow_R k m' (mul_R k acc)
  end.

(* Prefix sum corresponding to formal division by (1 - u). *)
Fixpoint psum_go (acc : Z) (xs : list Z) : list Z :=
  match xs with
  | nil => nil
  | x :: t => let s := acc + x in s :: psum_go s t
  end.

Fixpoint div_1mu_pow (m : nat) (xs : list Z) : list Z :=
  match m with
  | O => xs
  | S m' => div_1mu_pow m' (psum_go 0 xs)
  end.

(* Scale reversed coefficients by 2^(2n-1) * 10^r into canonical rationals. *)
Fixpoint scale_pow10 (s : Z) (xs : list Z) : list Q :=
  match xs with
  | nil => nil
  | x :: t => ((x * s) # 1)%Q :: scale_pow10 (10 * s) t
  end.

Definition fast_pole (n : nat) : list Q :=
  let k := (3 * n + 1)%nat in
  let ru := pow_R k (2 * n) [1] in
  let du := div_1mu_pow k ru in
  let s0 := Z.pow 2 (Z.of_nat (2 * n - 1)) in
  scale_pow10 s0 (rev du).

(* Truncated multiplication by 1 + 6t + 25t^2 for reciprocal quotient. *)
Fixpoint mul_Q2_go (k : nat) (c0 c1 : Z) (xs : list Z) : list Z :=
  match k with
  | O => nil
  | S k' =>
      let x := match xs with nil => 0 | h :: _ => h end in
      let t := match xs with nil => nil | _ :: t' => t' end in
      (x + 6 * c0 + 25 * c1) :: mul_Q2_go k' x c0 t
  end.

Fixpoint pow_Q2 (k m : nat) (acc : list Z) : list Z :=
  match m with
  | O => acc
  | S m' => pow_Q2 k m' (mul_Q2_go k 0 0 acc)
  end.

(* Formal division by (1 - 25t). *)
Fixpoint div_1m25t_go (acc : Z) (xs : list Z) : list Z :=
  match xs with
  | nil => nil
  | x :: t => let s := x + 25 * acc in s :: div_1m25t_go s t
  end.

Fixpoint div_1m25t_pow (m : nat) (xs : list Z) : list Z :=
  match m with
  | O => xs
  | S m' => div_1m25t_pow m' (div_1m25t_go 0 xs)
  end.

(* Substitute y = x^2 by inserting zero odd-degree coefficients. *)
Fixpoint stretch2_Z (xs : list Z) : list Q :=
  match xs with
  | nil => nil
  | x :: t => (x # 1)%Q :: (0 # 1)%Q :: stretch2_Z t
  end.

Definition fast_pq (n : nat) : list Q :=
  let m := (2 * n)%nat in
  let sgn := if Nat.even (3 * n + 1) then 5 else (-5) in
  let num_rev := pow_Q2 m (2 * n) [sgn] in
  let q_rev := div_1m25t_pow (3 * n + 1) num_rev in
  stretch2_Z (rev q_rev).

(* Iterative canonicalized evaluators for zz_phat and zz_princ. *)
Fixpoint fast_phat_go (p : list Q) (k : nat) (pw : gz) (acc : Q) : Q :=
  match p with
  | nil => acc
  | c :: t =>
      let pw' := gz_mul pw (mkz (-1) 2) in
      let term := (c * ((gim pw' # 1)%Q) / (Z.of_nat k # 1)%Q)%Q in
      fast_phat_go t (S k) pw' (Qred (acc + term)%Q)
  end.

Fixpoint fast_princ_go (cs : list Q) (e : gz) (j m : nat) (pw : gz)
                       (nrm : Z) (acc : Q) : Q :=
  match m with
  | O => acc
  | S m' =>
      let c := match cs with nil => 0%Q | h :: _ => h end in
      let t := match cs with nil => nil | _ :: t' => t' end in
      let pw' := gz_mul pw e in
      let nrm' := nrm * gnorm e in
      let term := (c * (((gim pw') # 1) / (nrm' # 1))%Q / (Z.of_nat j # 1)%Q)%Q in
      fast_princ_go t e (S j) m' pw' nrm' (Qred (acc + term)%Q)
  end.

(* Single shared evaluation of (planb4_abqA n, planb4_abqB n). *)
Definition fast_abq_pair (n : nat) : Q * Q :=
  let pA := fast_pole n in
  let pq := fast_pq n in
  let ph := fast_phat_go pq 1%nat (mkz 1 0) 0%Q in
  let pr4 := fast_princ_go (tl pA) (mkz 4 2) 1%nat (3 * n)%nat (mkz 1 0) 1 0%Q in
  let pr6 := fast_princ_go (tl pA) (mkz 6 2) 1%nat (3 * n)%nat (mkz 1 0) 1 0%Q in
  let r := Qred (Qred (ph + pr4)%Q + pr6)%Q in
  let s := Qred ((hd 0%Q pA + hd 0%Q pA) / 8)%Q in
  let fac := Qred (planb4_ab_exp n * inject_Z (planb4_ab_L n)
                   * inject_Z (planb4_ab_sign n))%Q in
  (Qred (fac * r)%Q, Qred (fac * s)%Q).

End FastEval.

(* ===================================================================== *)
(* Section 1. Set-carried polynomial equality and ring laws.             *)
(* ===================================================================== *)

Open Scope Q_scope.

Definition peqT (p q : list Q) : Set :=
  forall i : nat, zzId (Qred (nth i p 0%Q)) (Qred (nth i q 0%Q)).

Definition peqT_trunc (k : nat) (p q : list Q) : Set :=
  forall i : nat, zzId (i <? k)%nat true ->
    zzId (Qred (nth i p 0%Q)) (Qred (nth i q 0%Q)).

Ltac qred_goal := apply zzId_from_eq; apply Qred_complete.

Ltac zz_eq H name :=
  match type of H with
  | zzId ?a ?b =>
      assert (name : a = b) by
        (exact (match H in zzId _ y return a = y with zzIdR => eq_refl end))
  end.

Ltac zz_contra H :=
  let E := fresh "E" in
  zz_eq H E; exfalso;
  try (apply Nat.ltb_lt in E; lia);
  try (simpl in E);
  try discriminate.

Ltac qred_hyp H name :=
  match type of H with
  | zzId (Qred ?a) (Qred ?b) =>
      assert (name : a == b) by
        (transitivity (Qred a); [symmetry; apply Qred_correct |
         transitivity (Qred b);
           [rewrite (match H in zzId _ y return Qred a = y with zzIdR => eq_refl end); reflexivity |
            apply Qred_correct]])
  end.

Lemma peqT_refl : forall p, peqT p p.
Proof. intros p i. exact zzIdR. Defined.

Lemma peqT_sym : forall p q, peqT p q -> peqT q p.
Proof. intros p q H i. specialize (H i). destruct H. exact zzIdR. Defined.

Lemma peqT_trans : forall p q r, peqT p q -> peqT q r -> peqT p r.
Proof.
  intros p q r H1 H2 i.
  specialize (H1 i). specialize (H2 i).
  destruct H1. exact H2.
Defined.

Lemma peqT_to_trunc : forall k p q, peqT p q -> peqT_trunc k p q.
Proof. intros k p q H i _. exact (H i). Defined.

Lemma peqT_trunc_sym : forall k p q, peqT_trunc k p q -> peqT_trunc k q p.
Proof.
  intros k p q H i Hi. specialize (H i Hi). destruct H. exact zzIdR.
Defined.

Lemma peqT_trunc_trans : forall k p q r,
  peqT_trunc k p q -> peqT_trunc k q r -> peqT_trunc k p r.
Proof.
  intros k p q r H1 H2 i Hi.
  specialize (H1 i Hi). specialize (H2 i Hi).
  destruct H1. exact H2.
Defined.

Lemma nth_padd_Q : forall p q i,
  zzId (Qred (nth i (padd p q) 0)) (Qred (nth i p 0 + nth i q 0)).
Proof.
  intros p q i. qred_goal. revert q i.
  induction p as [| x p' IH]; intros q i; simpl.
  - destruct i; ring.
  - destruct q as [| y q']; simpl.
    + destruct i; ring.
    + destruct i as [| i']; simpl.
      * reflexivity.
      * exact (IH q' i').
Defined.

Lemma nth_pscal_Q : forall p c i,
  zzId (Qred (nth i (pscal p c) 0)) (Qred (c * nth i p 0)).
Proof.
  intros p c i. qred_goal. revert c i.
  induction p as [| x p' IH]; intros c i; simpl.
  - destruct i; ring.
  - destruct i as [| i']; simpl.
    + reflexivity.
    + exact (IH c i').
Defined.

Lemma padd_compat : forall p1 p2 q1 q2,
  peqT p1 p2 -> peqT q1 q2 -> peqT (padd p1 q1) (padd p2 q2).
Proof.
  intros p1 p2 q1 q2 Hp Hq i.
  pose proof (nth_padd_Q p1 q1 i) as A1. qred_hyp A1 EA1.
  pose proof (nth_padd_Q p2 q2 i) as A2. qred_hyp A2 EA2.
  specialize (Hp i). qred_hyp Hp Ep.
  specialize (Hq i). qred_hyp Hq Eq0.
  qred_goal. rewrite EA1, EA2, Ep, Eq0. reflexivity.
Defined.

Lemma pscal_compat : forall p1 p2 c1 c2,
  peqT p1 p2 -> zzId (Qred c1) (Qred c2) -> peqT (pscal p1 c1) (pscal p2 c2).
Proof.
  intros p1 p2 c1 c2 Hp Hc i.
  pose proof (nth_pscal_Q p1 c1 i) as S1. qred_hyp S1 ES1.
  pose proof (nth_pscal_Q p2 c2 i) as S2. qred_hyp S2 ES2.
  specialize (Hp i). qred_hyp Hp Ep.
  qred_hyp Hc Ec.
  qred_goal. rewrite ES1, ES2, Ep, Ec. reflexivity.
Defined.

Lemma padd_comm : forall p q, peqT (padd p q) (padd q p).
Proof.
  intros p q i.
  pose proof (nth_padd_Q p q i) as A1. qred_hyp A1 EA1.
  pose proof (nth_padd_Q q p i) as A2. qred_hyp A2 EA2.
  qred_goal. rewrite EA1, EA2. ring.
Defined.

Lemma padd_assoc : forall p q r, peqT (padd (padd p q) r) (padd p (padd q r)).
Proof.
  intros p q r i.
  pose proof (nth_padd_Q (padd p q) r i) as A1. qred_hyp A1 EA1.
  pose proof (nth_padd_Q p q i) as A2. qred_hyp A2 EA2.
  pose proof (nth_padd_Q p (padd q r) i) as A3. qred_hyp A3 EA3.
  pose proof (nth_padd_Q q r i) as A4. qred_hyp A4 EA4.
  qred_goal. rewrite EA1, EA2, EA3, EA4. ring.
Defined.

Lemma padd_0_l : forall p, peqT (padd [0] p) p.
Proof.
  intros p i. pose proof (nth_padd_Q [0] p i) as A. qred_hyp A EA.
  qred_goal. rewrite EA. destruct i as [| [| i']]; simpl; ring.
Defined.

Lemma padd_0_r : forall p, peqT (padd p [0]) p.
Proof.
  intros p. eapply peqT_trans. apply padd_comm. apply padd_0_l.
Defined.

Lemma pscal_padd : forall p q c,
  peqT (pscal (padd p q) c) (padd (pscal p c) (pscal q c)).
Proof.
  intros p q c i.
  pose proof (nth_pscal_Q (padd p q) c i) as S0. qred_hyp S0 ES0.
  pose proof (nth_padd_Q p q i) as A0. qred_hyp A0 EA0.
  pose proof (nth_padd_Q (pscal p c) (pscal q c) i) as A1. qred_hyp A1 EA1.
  pose proof (nth_pscal_Q p c i) as S1. qred_hyp S1 ES1.
  pose proof (nth_pscal_Q q c i) as S2. qred_hyp S2 ES2.
  qred_goal. rewrite ES0, EA0, EA1, ES1, ES2. ring.
Defined.

Lemma pscal_mul : forall p c d,
  peqT (pscal (pscal p c) d) (pscal p (c * d)).
Proof.
  intros p c d i.
  pose proof (nth_pscal_Q (pscal p c) d i) as S1. qred_hyp S1 ES1.
  pose proof (nth_pscal_Q p c i) as S2. qred_hyp S2 ES2.
  pose proof (nth_pscal_Q p (c * d) i) as S3. qred_hyp S3 ES3.
  qred_goal. rewrite ES1, ES2, ES3. ring.
Defined.

Lemma pscal_1 : forall p, peqT (pscal p 1) p.
Proof.
  intros p i. pose proof (nth_pscal_Q p 1 i) as S1. qred_hyp S1 ES1.
  qred_goal. rewrite ES1. ring.
Defined.

Lemma pscal_0 : forall p, peqT (pscal p 0) nil.
Proof.
  intros p i. pose proof (nth_pscal_Q p 0 i) as S1. qred_hyp S1 ES1.
  qred_goal. rewrite ES1. destruct i; simpl; ring.
Defined.

Lemma peqT_cons : forall a b p q,
  zzId (Qred a) (Qred b) -> peqT p q -> peqT (a :: p) (b :: q).
Proof.
  intros a b p q Hab Hpq i.
  destruct i as [| i']; simpl.
  - exact Hab.
  - exact (Hpq i').
Defined.

Lemma pmul_0_l : forall q, peqT (pmul nil q) nil.
Proof. intros q. apply peqT_refl. Defined.

Lemma pmul_0_r : forall p, peqT (pmul p nil) nil.
Proof.
  induction p as [| x p' IH]; simpl.
  - apply peqT_refl.
  - intros i.
    pose proof (nth_padd_Q nil (0 :: pmul p' nil) i) as A. qred_hyp A EA.
    qred_goal. rewrite EA. destruct i as [| i']; simpl.
    + ring.
    + specialize (IH i'). qred_hyp IH EIH. rewrite EIH. destruct i'; simpl; ring.
Defined.

Lemma pmul_cons_l : forall x p q,
  peqT (pmul (x :: p) q) (padd (pscal q x) (0 :: pmul p q)).
Proof. intros x p q. apply peqT_refl. Defined.

Lemma pmul_0cons_l : forall p q,
  peqT (pmul (0 :: p) q) (0 :: pmul p q).
Proof.
  intros p q i.
  cbn [pmul]. pose proof (nth_padd_Q (pscal q 0) (0 :: pmul p q) i) as A. qred_hyp A EA.
  pose proof (nth_pscal_Q q 0 i) as S1. qred_hyp S1 ES1.
  qred_goal. rewrite EA, ES1. ring.
Defined.

Lemma pmul_padd_l : forall p1 p2 q,
  peqT (pmul (padd p1 p2) q) (padd (pmul p1 q) (pmul p2 q)).
Proof.
  induction p1 as [| x p1' IH]; intros p2 q; simpl.
  - apply peqT_refl.
  - destruct p2 as [| y p2']; simpl.
    + intros i. pose proof (nth_padd_Q (pmul (x :: p1') q) nil i) as A. qred_hyp A EA.
      qred_goal. rewrite EA. destruct i; simpl; ring.
    + intros i.
      pose proof (nth_padd_Q (pscal q (x + y)) (0 :: pmul (padd p1' p2') q) i) as A1. qred_hyp A1 EA1.
      pose proof (nth_pscal_Q q (x + y) i) as S1. qred_hyp S1 ES1.
      pose proof (nth_padd_Q (padd (pscal q x) (0 :: pmul p1' q))
                             (padd (pscal q y) (0 :: pmul p2' q)) i) as A2. qred_hyp A2 EA2.
      pose proof (nth_padd_Q (pscal q x) (0 :: pmul p1' q) i) as A3. qred_hyp A3 EA3.
      pose proof (nth_padd_Q (pscal q y) (0 :: pmul p2' q) i) as A4. qred_hyp A4 EA4.
      pose proof (nth_pscal_Q q x i) as S2. qred_hyp S2 ES2.
      pose proof (nth_pscal_Q q y i) as S3. qred_hyp S3 ES3.
      qred_goal. rewrite EA1, ES1, EA2, EA3, EA4, ES2, ES3.
      destruct i as [| i']; simpl.
      * ring.
      * specialize (IH p2' q i'). qred_hyp IH EIH.
        pose proof (nth_padd_Q (pmul p1' q) (pmul p2' q) i') as A5. qred_hyp A5 EA5.
        rewrite EIH, EA5. ring.
Defined.

Lemma pmul_pscal_l : forall p c q,
  peqT (pmul (pscal p c) q) (pscal (pmul p q) c).
Proof.
  induction p as [| x p' IH]; intros c q; simpl.
  - apply peqT_refl.
  - intros i.
    pose proof (nth_padd_Q (pscal q (c * x)) (0 :: pmul (pscal p' c) q) i) as A1. qred_hyp A1 EA1.
    pose proof (nth_pscal_Q q (c * x) i) as S1. qred_hyp S1 ES1.
    pose proof (nth_pscal_Q (padd (pscal q x) (0 :: pmul p' q)) c i) as S2. qred_hyp S2 ES2.
    pose proof (nth_padd_Q (pscal q x) (0 :: pmul p' q) i) as A2. qred_hyp A2 EA2.
    pose proof (nth_pscal_Q q x i) as S3. qred_hyp S3 ES3.
    qred_goal. rewrite EA1, ES1, ES2, EA2, ES3.
    destruct i as [| i']; simpl.
    + ring.
    + specialize (IH c q i'). qred_hyp IH EIH.
      pose proof (nth_pscal_Q (pmul p' q) c i') as S4. qred_hyp S4 ES4.
      rewrite EIH, ES4. ring.
Defined.

Lemma pmul_compat_r : forall p q1 q2,
  peqT q1 q2 -> peqT (pmul p q1) (pmul p q2).
Proof.
  induction p as [| x p' IH]; intros q1 q2 Hq; simpl.
  - apply peqT_refl.
  - apply padd_compat.
    + apply pscal_compat; [exact Hq | exact zzIdR].
    + apply peqT_cons; [exact zzIdR | apply IH; exact Hq].
Defined.

Lemma pmul_padd_r : forall p q1 q2,
  peqT (pmul p (padd q1 q2)) (padd (pmul p q1) (pmul p q2)).
Proof.
  induction p as [| x p' IH]; intros q1 q2; simpl.
  - apply peqT_refl.
  - intros i.
    pose proof (nth_padd_Q (pscal (padd q1 q2) x) (0 :: pmul p' (padd q1 q2)) i) as A1. qred_hyp A1 EA1.
    pose proof (nth_pscal_Q (padd q1 q2) x i) as S1. qred_hyp S1 ES1.
    pose proof (nth_padd_Q q1 q2 i) as A0. qred_hyp A0 EA0.
    pose proof (nth_padd_Q (padd (pscal q1 x) (0 :: pmul p' q1))
                           (padd (pscal q2 x) (0 :: pmul p' q2)) i) as A2. qred_hyp A2 EA2.
    pose proof (nth_padd_Q (pscal q1 x) (0 :: pmul p' q1) i) as A3. qred_hyp A3 EA3.
    pose proof (nth_padd_Q (pscal q2 x) (0 :: pmul p' q2) i) as A4. qred_hyp A4 EA4.
    pose proof (nth_pscal_Q q1 x i) as S2. qred_hyp S2 ES2.
    pose proof (nth_pscal_Q q2 x i) as S3. qred_hyp S3 ES3.
    qred_goal. rewrite EA1, ES1, EA0, EA2, EA3, EA4, ES2, ES3.
    destruct i as [| i']; simpl.
    + ring.
    + specialize (IH q1 q2 i'). qred_hyp IH EIH.
      pose proof (nth_padd_Q (pmul p' q1) (pmul p' q2) i') as A5. qred_hyp A5 EA5.
      rewrite EIH, EA5. ring.
Defined.

Lemma pmul_pscal_r : forall p q c,
  peqT (pmul p (pscal q c)) (pscal (pmul p q) c).
Proof.
  induction p as [| x p' IH]; intros q c; simpl.
  - apply peqT_refl.
  - intros i.
    pose proof (nth_padd_Q (pscal (pscal q c) x) (0 :: pmul p' (pscal q c)) i) as A1. qred_hyp A1 EA1.
    pose proof (nth_pscal_Q (pscal q c) x i) as S1. qred_hyp S1 ES1.
    pose proof (nth_pscal_Q q c i) as S0. qred_hyp S0 ES0.
    pose proof (nth_pscal_Q (padd (pscal q x) (0 :: pmul p' q)) c i) as S2. qred_hyp S2 ES2.
    pose proof (nth_padd_Q (pscal q x) (0 :: pmul p' q) i) as A2. qred_hyp A2 EA2.
    pose proof (nth_pscal_Q q x i) as S3. qred_hyp S3 ES3.
    qred_goal. rewrite EA1, ES1, ES0, ES2, EA2, ES3.
    destruct i as [| i']; simpl.
    + ring.
    + specialize (IH q c i'). qred_hyp IH EIH.
      pose proof (nth_pscal_Q (pmul p' q) c i') as S4. qred_hyp S4 ES4.
      rewrite EIH, ES4. ring.
Defined.

Lemma pmul_0cons_r : forall p q,
  peqT (pmul p (0 :: q)) (0 :: pmul p q).
Proof.
  induction p as [| x p' IH]; intros q; simpl.
  - intros i. destruct i as [| [| i']]; exact zzIdR.
  - intros i.
    pose proof (nth_padd_Q (pscal (0 :: q) x) (0 :: pmul p' (0 :: q)) i) as A1. qred_hyp A1 EA1.
    pose proof (nth_pscal_Q (0 :: q) x i) as S1. qred_hyp S1 ES1.
    qred_goal. rewrite EA1, ES1.
    destruct i as [| i']; simpl.
    + ring.
    + pose proof (nth_padd_Q (pscal q x) (0 :: pmul p' q) i') as A2. qred_hyp A2 EA2.
      pose proof (nth_pscal_Q q x i') as S2. qred_hyp S2 ES2.
      specialize (IH q i'). qred_hyp IH EIH.
      rewrite EA2, ES2, EIH. ring.
Defined.

Lemma pmul_1_l : forall p, peqT (pmul [1] p) p.
Proof.
  intros p i. cbn [pmul].
  pose proof (nth_padd_Q (pscal p 1) [0] i) as A. qred_hyp A EA.
  pose proof (nth_pscal_Q p 1 i) as S1. qred_hyp S1 ES1.
  qred_goal. rewrite EA, ES1. destruct i as [| [| i']]; simpl; ring.
Defined.

Lemma pmul_1_r : forall p, peqT (pmul p [1]) p.
Proof.
  induction p as [| x p' IH]; simpl.
  - apply peqT_refl.
  - intros i.
    pose proof (nth_padd_Q (pscal [1] x) (0 :: pmul p' [1]) i) as A. qred_hyp A EA.
    pose proof (nth_pscal_Q [1] x i) as S1. qred_hyp S1 ES1.
    qred_goal. rewrite EA, ES1.
    destruct i as [| i']; simpl; [ring |].
    specialize (IH i'). qred_hyp IH Eih. rewrite Eih. destruct i'; simpl; ring.
Defined.

Lemma pmul_comm : forall p q, peqT (pmul p q) (pmul q p).
Proof.
  induction p as [| x p' IH]; intros q; simpl.
  - apply peqT_sym. apply pmul_0_r.
  - eapply peqT_trans.
    + apply padd_compat; [apply peqT_refl | apply peqT_cons; [exact zzIdR | apply IH]].
    + eapply peqT_trans.
      * apply padd_compat; [apply peqT_refl | apply peqT_sym; apply pmul_0cons_r].
      * eapply peqT_trans.
        -- apply padd_compat; [apply peqT_sym; eapply peqT_trans;
                               [apply pmul_pscal_r | apply pscal_compat; [apply pmul_1_r | exact zzIdR]]
                             | apply peqT_refl].
        -- apply peqT_sym.
           eapply peqT_trans.
           ++ apply pmul_compat_r with (q2 := padd (pscal [1] x) (0 :: p')).
              intros i. pose proof (nth_padd_Q (pscal [1] x) (0 :: p') i) as A. qred_hyp A EA.
              qred_goal. rewrite EA. destruct i as [| [| i']]; simpl; ring.
           ++ apply pmul_padd_r.
Defined.

Lemma pmul_compat_l : forall p1 p2 q,
  peqT p1 p2 -> peqT (pmul p1 q) (pmul p2 q).
Proof.
  intros p1 p2 q Hp.
  eapply peqT_trans; [apply pmul_comm |].
  eapply peqT_trans; [apply pmul_compat_r; exact Hp | apply pmul_comm].
Defined.

Lemma pmul_compat : forall p1 p2 q1 q2,
  peqT p1 p2 -> peqT q1 q2 -> peqT (pmul p1 q1) (pmul p2 q2).
Proof.
  intros p1 p2 q1 q2 Hp Hq.
  eapply peqT_trans; [apply pmul_compat_l; exact Hp | apply pmul_compat_r; exact Hq].
Defined.

Lemma pmul_assoc : forall p q r,
  peqT (pmul (pmul p q) r) (pmul p (pmul q r)).
Proof.
  induction p as [| x p' IH]; intros q r; simpl.
  - apply peqT_refl.
  - eapply peqT_trans; [apply pmul_padd_l |].
    apply padd_compat.
    + apply pmul_pscal_l.
    + eapply peqT_trans; [apply pmul_0cons_l |].
      apply peqT_cons; [exact zzIdR | apply IH].
Defined.

Lemma ppow_compat : forall p1 p2 m,
  peqT p1 p2 -> peqT (ppow p1 m) (ppow p2 m).
Proof.
  induction m as [| m' IH]; intros Hp; simpl.
  - apply peqT_refl.
  - apply pmul_compat; [apply IH; exact Hp | exact Hp].
Defined.

Lemma ppow_add : forall p a b,
  peqT (ppow p (a + b)) (pmul (ppow p a) (ppow p b)).
Proof.
  intros p a b. induction b as [| b' IH].
  - rewrite Nat.add_0_r. simpl. apply peqT_sym. apply pmul_1_r.
  - replace (a + S b')%nat with (S (a + b'))%nat by lia. simpl.
    eapply peqT_trans; [apply pmul_compat_l; exact IH | apply pmul_assoc].
Defined.

Lemma ppow_pmul : forall p q m,
  peqT (ppow (pmul p q) m) (pmul (ppow p m) (ppow q m)).
Proof.
  induction m as [| m' IH]; cbn [ppow].
  - apply peqT_sym. apply pmul_1_l.
  - eapply peqT_trans; [apply pmul_compat_l; exact IH |].
    eapply peqT_trans; [apply pmul_assoc |].
    eapply peqT_trans; [apply pmul_compat_r; eapply peqT_trans;
                        [apply peqT_sym; apply pmul_assoc
                        | eapply peqT_trans; [apply pmul_compat_l; apply pmul_comm | apply pmul_assoc]] |].
    apply peqT_sym. apply pmul_assoc.
Defined.

Fixpoint qpow (c : Q) (m : nat) : Q :=
  match m with
  | O => 1%Q
  | S m' => (c * qpow c m')%Q
  end.

Lemma qpow_add : forall c a b,
  zzId (Qred (qpow c (a + b))) (Qred (qpow c a * qpow c b)).
Proof.
  intros c a b. qred_goal. induction a as [| a' IH]; simpl; [ring | rewrite IH; ring].
Defined.

Lemma qpow_mul : forall c d m,
  zzId (Qred (qpow (c * d) m)) (Qred (qpow c m * qpow d m)).
Proof.
  intros c d m. qred_goal. induction m as [| m' IH]; simpl; [ring | rewrite IH; ring].
Defined.

Lemma qpow_pow : forall c a b,
  zzId (Qred (qpow (qpow c a) b)) (Qred (qpow c (a * b))).
Proof.
  intros c a b. qred_goal. induction b as [| b' IH]; simpl.
  - rewrite Nat.mul_0_r. reflexivity.
  - rewrite IH. replace (a * S b')%nat with (a + a * b')%nat by lia.
    pose proof (qpow_add c a (a * b')) as H. qred_hyp H E. rewrite E. reflexivity.
Defined.

Lemma ppow_pscal : forall p c m,
  peqT (ppow (pscal p c) m) (pscal (ppow p m) (qpow c m)).
Proof.
  induction m as [| m' IH]; cbn [ppow].
  - apply peqT_sym. apply pscal_1.
  - eapply peqT_trans; [apply pmul_compat_l; exact IH |].
    eapply peqT_trans; [apply pmul_pscal_l |].
    eapply peqT_trans; [apply pscal_compat; [apply pmul_pscal_r | exact zzIdR] |].
    eapply peqT_trans; [apply pscal_mul |].
    apply pscal_compat; [apply peqT_refl | qred_goal; simpl; ring].
Defined.

(* Truncated multiplication compatibility. *)
Lemma pmul_trunc_l : forall k p1 p2 q,
  peqT_trunc k p1 p2 -> peqT_trunc k (pmul p1 q) (pmul p2 q).
Proof.
  induction k as [| k' IH]; intros p1 p2 q Hp i Hi.
  - zz_contra Hi.
  - destruct p1 as [| x1 p1']; destruct p2 as [| x2 p2']; simpl.
    + exact zzIdR.
    + assert (H0 : zzId (Qred 0) (Qred x2)) by (apply (Hp 0%nat); exact zzIdR).
      qred_hyp H0 E0.
      assert (Hp' : peqT_trunc k' nil p2').
      { intros j Hj. specialize (Hp (S j) Hj). destruct j; exact Hp. }
      pose proof (nth_padd_Q (pscal q x2) (0 :: pmul p2' q) i) as A. qred_hyp A EA.
      pose proof (nth_pscal_Q q x2 i) as S1. qred_hyp S1 ES1.
      qred_goal. rewrite EA, ES1, <- E0.
      destruct i as [| i']; simpl.
      * ring.
      * assert (Hi' : zzId (i' <? k')%nat true) by (simpl in Hi; exact Hi).
        specialize (IH nil p2' q Hp' i' Hi'). qred_hyp IH EIH.
        rewrite <- EIH. destruct i'; simpl; ring.
    + assert (H0 : zzId (Qred x1) (Qred 0)) by (apply (Hp 0%nat); exact zzIdR).
      qred_hyp H0 E0.
      assert (Hp' : peqT_trunc k' p1' nil).
      { intros j Hj. specialize (Hp (S j) Hj). destruct j; exact Hp. }
      pose proof (nth_padd_Q (pscal q x1) (0 :: pmul p1' q) i) as A. qred_hyp A EA.
      pose proof (nth_pscal_Q q x1 i) as S1. qred_hyp S1 ES1.
      qred_goal. rewrite EA, ES1, E0.
      destruct i as [| i']; simpl.
      * ring.
      * assert (Hi' : zzId (i' <? k')%nat true) by (simpl in Hi; exact Hi).
        specialize (IH p1' nil q Hp' i' Hi'). qred_hyp IH EIH.
        rewrite EIH. destruct i'; simpl; ring.
    + assert (H0 : zzId (Qred x1) (Qred x2)) by (apply (Hp 0%nat); exact zzIdR).
      qred_hyp H0 E0.
      assert (Hp' : peqT_trunc k' p1' p2').
      { intros j Hj. apply (Hp (S j)). simpl. exact Hj. }
      pose proof (nth_padd_Q (pscal q x1) (0 :: pmul p1' q) i) as A1. qred_hyp A1 EA1.
      pose proof (nth_padd_Q (pscal q x2) (0 :: pmul p2' q) i) as A2. qred_hyp A2 EA2.
      pose proof (nth_pscal_Q q x1 i) as S1. qred_hyp S1 ES1.
      pose proof (nth_pscal_Q q x2 i) as S2. qred_hyp S2 ES2.
      qred_goal. rewrite EA1, EA2, ES1, ES2, E0.
      destruct i as [| i']; simpl.
      * ring.
      * assert (Hi' : zzId (i' <? k')%nat true) by (simpl in Hi; exact Hi).
        specialize (IH p1' p2' q Hp' i' Hi'). qred_hyp IH EIH.
        rewrite EIH. ring.
Defined.

Lemma pmul_trunc_compat : forall k p1 p2 q1 q2,
  peqT_trunc k p1 p2 -> peqT_trunc k q1 q2 -> peqT_trunc k (pmul p1 q1) (pmul p2 q2).
Proof.
  intros k p1 p2 q1 q2 Hp Hq.
  eapply peqT_trunc_trans; [apply pmul_trunc_l; exact Hp |].
  eapply peqT_trunc_trans; [apply peqT_to_trunc; apply pmul_comm |].
  eapply peqT_trunc_trans; [apply pmul_trunc_l; exact Hq |].
  apply peqT_to_trunc. apply pmul_comm.
Defined.

(* ptrim preserves peqT. *)
Lemma pdrop0_rev_peqT : forall l, peqT (rev (pdrop0 l)) (rev l).
Proof.
  induction l as [| c l' IH]; simpl.
  - intros i. destruct i as [| [| i']]; exact zzIdR.
  - destruct (Qeq_bool c 0) eqn:Hc.
    + eapply peqT_trans; [exact IH |].
      intros i. qred_goal.
      assert (Ec : c == 0) by (apply Qeq_bool_eq; exact Hc).
      destruct (Nat.lt_ge_cases i (length (rev l'))) as [Hlt | Hge].
      * rewrite app_nth1 by exact Hlt. reflexivity.
      * rewrite app_nth2 by exact Hge.
        rewrite nth_overflow by exact Hge.
        destruct (i - length (rev l'))%nat as [| d]; simpl.
        -- symmetry. exact Ec.
        -- destruct d; reflexivity.
    + apply peqT_refl.
Defined.

Lemma ptrim_peqT : forall p, peqT (ptrim p) p.
Proof.
  intros p. unfold ptrim.
  eapply peqT_trans; [apply pdrop0_rev_peqT |].
  rewrite rev_involutive. apply peqT_refl.
Defined.

(* pshift_gen is a polynomial ring homomorphism. *)
Lemma pshift_go_spec : forall lin p acc wc,
  peqT (pshift_go lin p acc wc)
       (padd acc (pmul wc (pshift_go lin p [0] [1]))).
Proof.
  intros lin p. induction p as [| c p' IH]; intros acc wc; cbn [pshift_go].
  - eapply peqT_trans; [apply peqT_sym; apply padd_0_r |].
    apply padd_compat; [apply peqT_refl |].
    apply peqT_sym. eapply peqT_trans.
    + apply pmul_compat_r with (q2 := nil).
      intros i. destruct i as [| [| i']]; exact zzIdR.
    + eapply peqT_trans; [apply pmul_0_r |].
      intros i. destruct i as [| [| i']]; exact zzIdR.
  - eapply peqT_trans; [apply IH |].
    eapply peqT_trans; [apply padd_compat; [apply peqT_refl | apply pmul_assoc] |].
    eapply peqT_trans; [apply padd_assoc |].
    apply padd_compat; [apply peqT_refl |].
    eapply peqT_trans.
    + apply padd_compat.
      * apply peqT_sym. eapply peqT_trans; [apply pmul_pscal_r | apply pscal_compat; [apply pmul_1_r | exact zzIdR]].
      * apply peqT_refl.
    + eapply peqT_trans; [apply peqT_sym; apply pmul_padd_r |].
      apply pmul_compat_r.
      apply peqT_sym. eapply peqT_trans; [apply IH |].
      apply padd_compat.
      * apply padd_0_l.
      * apply pmul_compat_l. apply pmul_1_l.
Defined.

Lemma pshift_gen_cons : forall c p lin,
  peqT (pshift_gen (c :: p) lin) (padd [c] (pmul lin (pshift_gen p lin))).
Proof.
  intros c p lin. unfold pshift_gen.
  eapply peqT_trans; [apply ptrim_peqT |].
  cbn [pshift_go]. eapply peqT_trans; [apply pshift_go_spec |].
  apply padd_compat.
  - eapply peqT_trans; [apply padd_0_l |].
    intros i. pose proof (nth_pscal_Q [1] c i) as S1. qred_hyp S1 ES1.
    qred_goal. rewrite ES1. destruct i as [| [| i']]; simpl; ring.
  - eapply peqT_trans; [apply pmul_compat_l; apply pmul_1_l |].
    apply pmul_compat_r. apply peqT_sym. apply ptrim_peqT.
Defined.

Lemma pshift_gen_padd : forall p q lin,
  peqT (pshift_gen (padd p q) lin) (padd (pshift_gen p lin) (pshift_gen q lin)).
Proof.
  induction p as [| x p' IH]; intros q lin; cbn [padd].
  - unfold pshift_gen at 2. cbn [pshift_go].
    apply peqT_sym. eapply peqT_trans; [apply padd_compat; [apply ptrim_peqT | apply peqT_refl] | apply padd_0_l].
  - destruct q as [| y q']; cbn [padd].
    + unfold pshift_gen at 3. cbn [pshift_go].
      apply peqT_sym. eapply peqT_trans; [apply padd_compat; [apply peqT_refl | apply ptrim_peqT] | apply padd_0_r].
    + eapply peqT_trans; [apply pshift_gen_cons |].
      eapply peqT_trans; [apply padd_compat; [apply peqT_refl | apply pmul_compat_r; apply IH] |].
      eapply peqT_trans; [apply padd_compat; [apply peqT_refl | apply pmul_padd_r] |].
      intros i.
      pose proof (nth_padd_Q [x + y] (padd (pmul lin (pshift_gen p' lin)) (pmul lin (pshift_gen q' lin))) i) as A1. qred_hyp A1 EA1.
      pose proof (nth_padd_Q (pmul lin (pshift_gen p' lin)) (pmul lin (pshift_gen q' lin)) i) as A2. qred_hyp A2 EA2.
      pose proof (nth_padd_Q (pshift_gen (x :: p') lin) (pshift_gen (y :: q') lin) i) as A3. qred_hyp A3 EA3.
      pose proof (pshift_gen_cons x p' lin i) as C1. qred_hyp C1 EC1.
      pose proof (pshift_gen_cons y q' lin i) as C2. qred_hyp C2 EC2.
      pose proof (nth_padd_Q [x] (pmul lin (pshift_gen p' lin)) i) as A4. qred_hyp A4 EA4.
      pose proof (nth_padd_Q [y] (pmul lin (pshift_gen q' lin)) i) as A5. qred_hyp A5 EA5.
      qred_goal. rewrite EA1, EA2, EA3, EC1, EC2, EA4, EA5. destruct i as [| [| i']]; simpl; ring.
Defined.

Lemma pshift_gen_pscal : forall p c lin,
  peqT (pshift_gen (pscal p c) lin) (pscal (pshift_gen p lin) c).
Proof.
  induction p as [| x p' IH]; intros c lin; cbn [pscal map].
  - unfold pshift_gen; cbn [pshift_go].
    eapply peqT_trans; [apply ptrim_peqT |].
    apply peqT_sym. eapply peqT_trans; [apply pscal_compat; [apply ptrim_peqT | exact zzIdR] |].
    intros i. pose proof (nth_pscal_Q [0] c i) as S1. qred_hyp S1 ES1.
    qred_goal. rewrite ES1. destruct i as [| [| i']]; simpl; ring.
  - fold (pscal p' c).
    eapply peqT_trans; [apply pshift_gen_cons |].
    eapply peqT_trans; [apply padd_compat; [apply peqT_refl | apply pmul_compat_r; apply IH] |].
    eapply peqT_trans; [apply padd_compat; [apply peqT_refl | apply pmul_pscal_r] |].
    apply peqT_sym. eapply peqT_trans; [apply pscal_compat; [apply pshift_gen_cons | exact zzIdR] |].
    eapply peqT_trans; [apply pscal_padd |].
    apply padd_compat; [| apply peqT_refl].
    intros i. pose proof (nth_pscal_Q [x] c i) as S1. qred_hyp S1 ES1.
    qred_goal. rewrite ES1. destruct i as [| [| i']]; simpl; ring.
Defined.

Lemma pshift_gen_pmul : forall p q lin,
  peqT (pshift_gen (pmul p q) lin) (pmul (pshift_gen p lin) (pshift_gen q lin)).
Proof.
  induction p as [| x p' IH]; intros q lin; cbn [pmul].
  - unfold pshift_gen at 1 2; cbn [pshift_go].
    eapply peqT_trans; [apply ptrim_peqT |].
    apply peqT_sym. eapply peqT_trans; [apply pmul_compat_l; apply ptrim_peqT |].
    eapply peqT_trans; [apply pmul_0cons_l |].
    intros i. destruct i as [| [| i']]; exact zzIdR.
  - eapply peqT_trans; [apply pshift_gen_padd |].
    eapply peqT_trans; [apply padd_compat; [apply pshift_gen_pscal | apply pshift_gen_cons] |].
    eapply peqT_trans; [apply padd_compat; [apply peqT_refl | eapply peqT_trans;
                        [apply padd_0_l | apply pmul_compat_r; apply IH]] |].
    apply peqT_sym. eapply peqT_trans; [apply pmul_compat_l; apply pshift_gen_cons |].
    eapply peqT_trans; [apply pmul_padd_l |].
    apply padd_compat.
    + eapply peqT_trans; [apply pmul_cons_l |].
      eapply peqT_trans; [apply padd_compat; [apply peqT_refl | apply peqT_cons; [exact zzIdR | apply pmul_0_l]] |].
      apply padd_0_r.
    + apply pmul_assoc.
Defined.

Lemma pshift_gen_ppow : forall p m lin,
  peqT (pshift_gen (ppow p m) lin) (ppow (pshift_gen p lin) m).
Proof.
  induction m as [| m' IH]; intros lin; cbn [ppow].
  - unfold pshift_gen; cbn [pshift_go].
    eapply peqT_trans; [apply ptrim_peqT |].
    intros i. pose proof (nth_padd_Q [0] (pscal [1] 1) i) as A. qred_hyp A EA.
    pose proof (nth_pscal_Q [1] 1 i) as S1. qred_hyp S1 ES1.
    qred_goal. rewrite EA, ES1. destruct i as [| [| i']]; simpl; ring.
  - eapply peqT_trans; [apply pshift_gen_pmul |].
    apply pmul_compat_l. apply IH.
Defined.

(* ===================================================================== *)
(* Section 2. Laurent uniqueness and fast_pole equivalence.              *)
(* ===================================================================== *)

Lemma nth_laur_sub_go : forall a fuel r d i,
  zzId (i <? fuel)%nat true ->
  zzId (Qred (nth i (planb4_g1_laur_sub_go a fuel r d) 0))
       (Qred (nth i r 0 - a * nth i d 0)).
Proof.
  intros a fuel r d i Hi. qred_goal.
  assert (Hlt : (i < fuel)%nat) by (apply Nat.ltb_lt; destruct Hi; reflexivity).
  clear Hi. revert r d i Hlt.
  induction fuel as [| f IH]; intros r d i Hlt; [lia |].
  destruct r as [| x r']; destruct d as [| y d']; cbn [planb4_g1_laur_sub_go].
  - destruct i; cbn [nth]; ring.
  - destruct i as [| i']; cbn [nth].
    + rewrite Qred_correct. ring.
    + rewrite IH by lia. destruct i'; reflexivity.
  - destruct i as [| i']; cbn [nth].
    + ring.
    + rewrite IH by lia. destruct i'; reflexivity.
  - destruct i as [| i']; cbn [nth].
    + rewrite Qred_correct. reflexivity.
    + apply IH; lia.
Defined.

Lemma nth_laur_sub : forall a r d i,
  zzId (Qred (nth i (planb4_g1_laur_sub a r d) 0))
       (Qred (nth i r 0 - a * nth i d 0)).
Proof.
  intros a r d i. unfold planb4_g1_laur_sub.
  destruct (Nat.ltb_spec0 i (length r + length d)) as [Hlt | Hge].
  - apply nth_laur_sub_go. apply zzId_from_eq. apply Nat.ltb_lt. exact Hlt.
  - assert (Hlen : forall f r0 d0, (length (planb4_g1_laur_sub_go a f r0 d0) <= f)%nat).
    { intros f. induction f as [| f' IH]; intros r0 d0; simpl; [lia |].
      destruct r0; destruct d0; simpl;
        [lia | pose proof (IH nil d0); lia | pose proof (IH r0 nil); lia | pose proof (IH r0 d0); lia]. }
    pose proof (Hlen (length r + length d)%nat r d) as Hl.
    rewrite !nth_overflow by lia.
    qred_goal. ring.
Defined.

(* Key Theorem 1: Power-series uniqueness for planb4_g1_laur_go. *)
Lemma laur_go_unique : forall k den d0 num q,
  zzId (Qeq_bool d0 0) false ->
  zzId (Qred (hd 0 den)) (Qred d0) ->
  zzId (length q) k ->
  (forall i, zzId (Qred (nth i q 0)) (nth i q 0)) ->
  peqT_trunc k (pmul q den) num ->
  zzId (planb4_g1_laur_go den d0 k num) q.
Proof.
  induction k as [| k' IH]; intros den d0 num q Hnz Hd0 Hlen Hcan Hmul.
  - destruct q; [exact zzIdR | zz_contra Hlen].
  - destruct q as [| a q']; [zz_contra Hlen |].
    cbn [planb4_g1_laur_go].
    assert (Ea : Qred (hd 0 num / d0) = a).
    { assert (H0 := Hmul 0%nat zzIdR). qred_hyp H0 E0.
      cbn [pmul] in E0.
      pose proof (nth_padd_Q (pscal den a) (0 :: pmul q' den) 0%nat) as Ap. qred_hyp Ap EAp.
      pose proof (nth_pscal_Q den a 0%nat) as Sp. qred_hyp Sp ESp.
      qred_hyp Hd0 Ed0.
      assert (Hdnz : ~ d0 == 0).
      { intro Hz. apply Qeq_eq_bool in Hz.
        assert (Hff : Qeq_bool d0 0 = false) by (destruct Hnz; reflexivity).
        rewrite Hz in Hff. discriminate. }
      assert (Hhn : hd 0 num = nth 0 num 0) by (destruct num; reflexivity).
      assert (Hhd0 : hd 0 den = nth 0 den 0) by (destruct den; reflexivity).
      assert (Hhd : hd 0 num == a * d0).
      { rewrite Hhn, <- E0, EAp, ESp, <- Hhd0, Ed0. simpl. ring. }
      pose proof (Hcan 0%nat) as Hc0. cbn [nth] in Hc0. zz_eq Hc0 Hca.
      rewrite <- Hca. apply Qred_complete.
      rewrite Hhd. field. exact Hdnz. }
    rewrite Ea.
    assert (Htail : zzId (planb4_g1_laur_go den d0 k'
                            (planb4_g1_laur_sub a (tl num) (tl den))) q').
    { apply IH; [exact Hnz | exact Hd0 | | |].
      - simpl in Hlen. apply zzId_from_eq.
        assert (Hl : S (length q') = S k') by (destruct Hlen; reflexivity). lia.
      - intros i. exact (Hcan (S i)).
      - intros i Hi.
        pose proof (nth_laur_sub a (tl num) (tl den) i) as Hs. qred_hyp Hs EHs.
        assert (HSi := Hmul (S i) Hi). qred_hyp HSi ESi.
        cbn [pmul] in ESi.
        pose proof (nth_padd_Q (pscal den a) (0 :: pmul q' den) (S i)) as Ap. qred_hyp Ap EAp.
        pose proof (nth_pscal_Q den a (S i)) as Sp. qred_hyp Sp ESp.
        assert (Htl1 : nth i (tl num) 0 = nth (S i) num 0) by (destruct num; [destruct i; reflexivity | reflexivity]).
        assert (Htl2 : nth i (tl den) 0 = nth (S i) den 0) by (destruct den; [destruct i; reflexivity | reflexivity]).
        qred_goal. rewrite EHs, Htl1, Htl2, <- ESi, EAp, ESp. cbn [nth]. ring. }
    destruct Htail. exact zzIdR.
Defined.

(* Scaling homomorphism w |-> 10*u. *)
Fixpoint scale10_go (s : Q) (p : list Q) : list Q :=
  match p with
  | nil => nil
  | x :: t => (s * x)%Q :: scale10_go (10 * s)%Q t
  end.

Definition scale10_poly (p : list Q) : list Q := scale10_go 1%Q p.

Lemma nth_scale10_go : forall p s i,
  zzId (Qred (nth i (scale10_go s p) 0))
       (Qred (s * qpow 10 i * nth i p 0)).
Proof.
  intros p s i. qred_goal. revert s i.
  induction p as [| x p' IH]; intros s i; simpl.
  - destruct i; ring.
  - destruct i as [| i']; simpl; [ring |].
    rewrite IH. ring.
Defined.

Lemma scale10_compat : forall p q, peqT p q -> peqT (scale10_poly p) (scale10_poly q).
Proof.
  intros p q H i. unfold scale10_poly.
  pose proof (nth_scale10_go p 1 i) as S1. qred_hyp S1 ES1.
  pose proof (nth_scale10_go q 1 i) as S2. qred_hyp S2 ES2.
  specialize (H i). qred_hyp H EH.
  qred_goal. rewrite ES1, ES2, EH. reflexivity.
Defined.

Lemma scale10_padd : forall p q,
  peqT (scale10_poly (padd p q)) (padd (scale10_poly p) (scale10_poly q)).
Proof.
  intros p q i. unfold scale10_poly.
  pose proof (nth_scale10_go (padd p q) 1 i) as S0. qred_hyp S0 ES0.
  pose proof (nth_padd_Q p q i) as A0. qred_hyp A0 EA0.
  pose proof (nth_padd_Q (scale10_go 1 p) (scale10_go 1 q) i) as A1. qred_hyp A1 EA1.
  pose proof (nth_scale10_go p 1 i) as S1. qred_hyp S1 ES1.
  pose proof (nth_scale10_go q 1 i) as S2. qred_hyp S2 ES2.
  qred_goal. rewrite ES0, EA0, EA1, ES1, ES2. ring.
Defined.

Lemma scale10_pscal : forall p c,
  peqT (scale10_poly (pscal p c)) (pscal (scale10_poly p) c).
Proof.
  intros p c i. unfold scale10_poly.
  pose proof (nth_scale10_go (pscal p c) 1 i) as S0. qred_hyp S0 ES0.
  pose proof (nth_pscal_Q p c i) as C0. qred_hyp C0 EC0.
  pose proof (nth_pscal_Q (scale10_go 1 p) c i) as C1. qred_hyp C1 EC1.
  pose proof (nth_scale10_go p 1 i) as S1. qred_hyp S1 ES1.
  qred_goal. rewrite ES0, EC0, EC1, ES1. ring.
Defined.

Lemma scale10_0cons : forall p,
  peqT (scale10_poly (0 :: p)) (0 :: pscal (scale10_poly p) 10).
Proof.
  intros p i. unfold scale10_poly.
  pose proof (nth_scale10_go (0 :: p) 1 i) as S0. qred_hyp S0 ES0.
  destruct i as [| i'].
  - qred_goal. rewrite ES0. simpl. ring.
  - pose proof (nth_pscal_Q (scale10_go 1 p) 10 i') as C1. qred_hyp C1 EC1.
    pose proof (nth_scale10_go p 1 i') as S1. qred_hyp S1 ES1.
    qred_goal. rewrite ES0. simpl. rewrite EC1, ES1. ring.
Defined.

Lemma scale10_pmul : forall p q,
  peqT (scale10_poly (pmul p q)) (pmul (scale10_poly p) (scale10_poly q)).
Proof.
  induction p as [| x p' IH]; intros q; simpl.
  - apply peqT_refl.
  - eapply peqT_trans; [apply scale10_padd |].
    eapply peqT_trans; [apply padd_compat; [apply scale10_pscal | apply scale10_0cons] |].
    eapply peqT_trans; [apply padd_compat; [apply peqT_refl | apply peqT_cons;
                        [exact zzIdR | apply pscal_compat; [apply IH | exact zzIdR]]] |].
    unfold scale10_poly; simpl.
    apply padd_compat.
    + apply pscal_compat; [apply peqT_refl | qred_goal; ring].
    + apply peqT_cons; [exact zzIdR |].
      eapply peqT_trans; [apply peqT_sym; apply pmul_pscal_l |].
      apply pmul_compat_l.
      intros i.
      pose proof (nth_pscal_Q (scale10_go 1 p') 10 i) as C1. qred_hyp C1 EC1.
      pose proof (nth_scale10_go p' 1 i) as S1. qred_hyp S1 ES1.
      pose proof (nth_scale10_go p' 10 i) as S2. qred_hyp S2 ES2.
      qred_goal. rewrite EC1, ES1, ES2. ring.
Defined.

Lemma scale10_ppow : forall p m,
  peqT (scale10_poly (ppow p m)) (ppow (scale10_poly p) m).
Proof.
  induction m as [| m' IH]; simpl.
  - intros i. unfold scale10_poly; simpl. destruct i; qred_goal; ring.
  - eapply peqT_trans; [apply scale10_pmul | apply pmul_compat_l; exact IH].
Defined.

(* Cancel scale10_poly on truncated equality. *)
Lemma scale10_trunc_cancel : forall k p q,
  peqT_trunc k (scale10_poly p) (scale10_poly q) -> peqT_trunc k p q.
Proof.
  intros k p q H i Hi.
  specialize (H i Hi). qred_hyp H EH. unfold scale10_poly in EH.
  pose proof (nth_scale10_go p 1 i) as S1. qred_hyp S1 ES1.
  pose proof (nth_scale10_go q 1 i) as S2. qred_hyp S2 ES2.
  assert (Hp10 : ~ qpow 10 i == 0).
  { clear. induction i as [| i' IH]; cbn [qpow]; [discriminate |].
    intro Hz. destruct (Qmult_integral _ _ Hz) as [H10 | Hi']; [discriminate | exact (IH Hi')]. }
  qred_goal.
  assert (Em : qpow 10 i * nth i p 0 == qpow 10 i * nth i q 0).
  { setoid_replace (qpow 10 i * nth i p 0) with (1 * qpow 10 i * nth i p 0) by ring.
    setoid_replace (qpow 10 i * nth i q 0) with (1 * qpow 10 i * nth i q 0) by ring.
    rewrite <- ES1, <- ES2. exact EH. }
  setoid_replace (nth i p 0) with (qpow 10 i * nth i p 0 / qpow 10 i) by (field; exact Hp10).
  rewrite Em. field. exact Hp10.
Defined.

(* Lift list Z to list Q. *)
Definition zlist_to_Q (xs : list Z) : list Q := map inject_Z xs.

Lemma nth_zlist_to_Q : forall xs i,
  zzId (nth i (zlist_to_Q xs) 0) (inject_Z (nth i xs 0%Z)).
Proof.
  induction xs as [| x t IH]; intros i; simpl.
  - destruct i; exact zzIdR.
  - destruct i as [| i']; [exact zzIdR | exact (IH i')].
Defined.

Definition R_poly : list Q := [2; -18; 67; -128; 125; -50].
Definition q5_poly : list Q := [4000; -3600; 1340; -256; 25; -1].

Lemma pshift_zz2_pQ_pos : peqT (pshift_gen zz2_pQ [5; -1]) q5_poly.
Proof.
  assert (H : pshift_gen zz2_pQ [5; -1] = q5_poly) by (vm_compute; reflexivity).
  rewrite H. apply peqT_refl.
Defined.

Lemma pshift_zz2_pQ_neg : peqT (pshift_gen zz2_pQ [-5; 1]) (pscal q5_poly (-1)).
Proof.
  assert (H : pshift_gen zz2_pQ [-5; 1] = pscal q5_poly (-1)) by (vm_compute; reflexivity).
  rewrite H. apply peqT_refl.
Defined.

Lemma scale10_q5 : peqT (scale10_poly q5_poly) (pscal R_poly 2000).
Proof.
  intros i.
  destruct i as [|[|[|[|[|[|i']]]]]];
    try (vm_compute; exact zzIdR);
    unfold scale10_poly, q5_poly, R_poly; simpl;
    destruct i'; exact zzIdR.
Defined.

Lemma scale10_den1 : peqT (scale10_poly [10; -1]) (pscal [1; -1] 10).
Proof.
  intros i. destruct i as [|[|i']];
    try (vm_compute; exact zzIdR);
    unfold scale10_poly; simpl; destruct i'; exact zzIdR.
Defined.

(* Correctness of mul_R_go against polynomial multiplication by R_poly. *)
Lemma mul_R_go_spec : forall k c0 c1 c2 c3 c4 xs,
  zzId (length (mul_R_go k c0 c1 c2 c3 c4 xs)) k *
  peqT_trunc k (zlist_to_Q (mul_R_go k c0 c1 c2 c3 c4 xs))
    (padd (pmul (zlist_to_Q xs) R_poly)
          [(-18 * c0 + 67 * c1 - 128 * c2 + 125 * c3 - 50 * c4)%Z # 1;
           (67 * c0 - 128 * c1 + 125 * c2 - 50 * c3)%Z # 1;
           (-128 * c0 + 125 * c1 - 50 * c2)%Z # 1;
           (125 * c0 - 50 * c1)%Z # 1;
           (-50 * c0)%Z # 1]).
Proof.
  induction k as [| k' IH]; intros c0 c1 c2 c3 c4 xs; split.
  - exact zzIdR.
  - intros i Hi. zz_contra Hi.
  - simpl. destruct (IH (match xs with nil => 0%Z | h :: _ => h end)
                        c0 c1 c2 c3 (match xs with nil => nil | _ :: t => t end)) as [Hl _].
    zz_eq Hl El. apply zzId_from_eq. f_equal. exact El.
  - intros i Hi.
    set (x := match xs with nil => 0%Z | h :: _ => h end).
    set (t := match xs with nil => nil | _ :: t' => t' end).
    destruct (IH x c0 c1 c2 c3 t) as [_ Hih].
    destruct i as [| i'].
    + qred_goal. destruct xs as [| x0 t0]; unfold x, zlist_to_Q, R_poly in *;
        cbn [mul_R_go map pmul pscal padd nth];
        unfold inject_Z, Qplus, Qmult, Qeq; cbn [Qnum Qden Pos.mul]; lia.
    + cbn [mul_R_go]. unfold zlist_to_Q at 1. cbn [map nth].
      fold x. fold t. fold (zlist_to_Q (mul_R_go k' x c0 c1 c2 c3 t)).
      assert (Hi' : zzId (i' <? k')%nat true) by (simpl in Hi; exact Hi).
      specialize (Hih i' Hi'). qred_hyp Hih Eih.
      pose proof (nth_padd_Q (pmul (zlist_to_Q t) R_poly)
                    [(-18 * x + 67 * c0 - 128 * c1 + 125 * c2 - 50 * c3)%Z # 1;
                     (67 * x - 128 * c0 + 125 * c1 - 50 * c2)%Z # 1;
                     (-128 * x + 125 * c0 - 50 * c1)%Z # 1;
                     (125 * x - 50 * c0)%Z # 1;
                     (-50 * x)%Z # 1] i') as A1. qred_hyp A1 EA1.
      pose proof (nth_padd_Q (pmul (zlist_to_Q xs) R_poly)
                    [(-18 * c0 + 67 * c1 - 128 * c2 + 125 * c3 - 50 * c4)%Z # 1;
                     (67 * c0 - 128 * c1 + 125 * c2 - 50 * c3)%Z # 1;
                     (-128 * c0 + 125 * c1 - 50 * c2)%Z # 1;
                     (125 * c0 - 50 * c1)%Z # 1;
                     (-50 * c0)%Z # 1] (S i')) as A2. qred_hyp A2 EA2.
      qred_goal. rewrite Eih, EA1, EA2.
      destruct xs as [| x0 t0]; unfold x, t in *.
      * destruct i' as [|[|[|[|[|i'']]]]]; unfold R_poly; cbn [zlist_to_Q map pmul nth];
          try (destruct i''; cbn [nth]);
          unfold Qplus, Qmult, Qeq; cbn [Qnum Qden Pos.mul]; lia.
      * unfold zlist_to_Q at 2; cbn [map pmul].
        fold (zlist_to_Q t0).
        pose proof (nth_padd_Q (pscal R_poly (x0 # 1)) (0 :: pmul (zlist_to_Q t0) R_poly) (S i')) as A3.
        qred_hyp A3 EA3.
        pose proof (nth_pscal_Q R_poly (x0 # 1) (S i')) as S3. qred_hyp S3 ES3.
        rewrite EA3. cbn [nth]. rewrite ES3.
        destruct i' as [|[|[|[|[|i'']]]]]; unfold R_poly; cbn [nth].
        -- set (u := nth 0 (pmul (zlist_to_Q t0) [2; -18; 67; -128; 125; -50]) 0).
           destruct u as [un ud]. unfold Qplus, Qmult, Qeq; cbn [Qnum Qden Pos.mul]; nia.
        -- set (u := nth 1 (pmul (zlist_to_Q t0) [2; -18; 67; -128; 125; -50]) 0).
           destruct u as [un ud]. unfold Qplus, Qmult, Qeq; cbn [Qnum Qden Pos.mul]; nia.
        -- set (u := nth 2 (pmul (zlist_to_Q t0) [2; -18; 67; -128; 125; -50]) 0).
           destruct u as [un ud]. unfold Qplus, Qmult, Qeq; cbn [Qnum Qden Pos.mul]; nia.
        -- set (u := nth 3 (pmul (zlist_to_Q t0) [2; -18; 67; -128; 125; -50]) 0).
           destruct u as [un ud]. unfold Qplus, Qmult, Qeq; cbn [Qnum Qden Pos.mul]; nia.
        -- set (u := nth 4 (pmul (zlist_to_Q t0) [2; -18; 67; -128; 125; -50]) 0).
           destruct u as [un ud]. unfold Qplus, Qmult, Qeq; cbn [Qnum Qden Pos.mul]; nia.
        -- destruct i''; cbn [nth]; ring.
Defined.

Lemma pow_R_spec : forall k m acc,
  (zzId (1 <=? m)%nat true -> zzId (length (pow_R k m acc)) k) *
  peqT_trunc k (zlist_to_Q (pow_R k m acc))
               (pmul (zlist_to_Q acc) (ppow R_poly m)).
Proof.
  intros k m. induction m as [| m' IH]; intros acc; split.
  - intros H. zz_contra H.
  - simpl. apply peqT_to_trunc. apply peqT_sym. apply pmul_1_r.
  - intros _. simpl. destruct m' as [| m''].
    + simpl. exact (fst (mul_R_go_spec k 0%Z 0%Z 0%Z 0%Z 0%Z acc)).
    + exact (fst (IH (mul_R k acc)) zzIdR).
  - cbn [pow_R ppow].
    destruct (IH (mul_R k acc)) as [_ Hih].
    eapply peqT_trunc_trans; [exact Hih |].
    eapply peqT_trunc_trans.
    + apply pmul_trunc_l with (p2 := pmul (zlist_to_Q acc) R_poly).
      eapply peqT_trunc_trans.
      * exact (snd (mul_R_go_spec k 0%Z 0%Z 0%Z 0%Z 0%Z acc)).
      * apply peqT_to_trunc. intros i.
        replace [(-18 * 0 + 67 * 0 - 128 * 0 + 125 * 0 - 50 * 0)%Z # 1;
                 (67 * 0 - 128 * 0 + 125 * 0 - 50 * 0)%Z # 1;
                 (-128 * 0 + 125 * 0 - 50 * 0)%Z # 1;
                 (125 * 0 - 50 * 0)%Z # 1;
                 (-50 * 0)%Z # 1] with [0; 0; 0; 0; 0] by reflexivity.
        pose proof (nth_padd_Q (pmul (zlist_to_Q acc) R_poly) [0; 0; 0; 0; 0] i) as A.
        qred_hyp A EA. qred_goal. rewrite EA.
        destruct i as [|[|[|[|[|i']]]]]; cbn [nth]; try destruct i'; ring.
    + apply peqT_to_trunc.
      eapply peqT_trans; [apply pmul_assoc |].
      apply pmul_compat_r. apply pmul_comm.
Defined.

(* Prefix sum inverts multiplication by [1; -1] up to truncation. *)
Lemma psum_go_len : forall acc xs,
  zzId (length (psum_go acc xs)) (length xs).
Proof.
  intros acc xs. generalize dependent acc.
  induction xs as [| x t IH]; intros acc; simpl; [exact zzIdR |].
  specialize (IH (acc + x)%Z). destruct IH. exact zzIdR.
Defined.

Lemma psum_go_spec : forall xs acc,
  peqT_trunc (length xs)
    (pmul (zlist_to_Q (psum_go acc xs)) [1; -1])
    (padd (zlist_to_Q xs) [acc # 1]).
Proof.
  induction xs as [| x t IH]; intros acc i Hi.
  - zz_contra Hi.
  - cbn [psum_go zlist_to_Q map pmul padd length] in *.
    fold (zlist_to_Q t). fold (zlist_to_Q (psum_go (acc + x) t)).
    pose proof (nth_padd_Q (pscal [1; -1] ((acc + x)%Z # 1))
                           (0 :: pmul (zlist_to_Q (psum_go (acc + x) t)) [1; -1]) i) as A1.
    qred_hyp A1 EA1.
    pose proof (nth_pscal_Q [1; -1] ((acc + x)%Z # 1) i) as S1. qred_hyp S1 ES1.
    destruct i as [| i'].
    + qred_goal. rewrite EA1, ES1. cbn [nth].
      unfold inject_Z, Qplus, Qmult, Qeq; cbn [Qnum Qden Pos.mul]; lia.
    + assert (Hi' : zzId (i' <? length t)%nat true) by (simpl in Hi; exact Hi).
      specialize (IH (acc + x)%Z i' Hi'). qred_hyp IH Eih.
      pose proof (nth_padd_Q (zlist_to_Q t) [(acc + x)%Z # 1] i') as A2. qred_hyp A2 EA2.
      pose proof (nth_padd_Q (zlist_to_Q t) nil i') as A3. qred_hyp A3 EA3.
      qred_goal. rewrite EA1. cbn [nth]. rewrite ES1, Eih, EA2, EA3.
      destruct i' as [| i'']; cbn [nth]; [ring | destruct i''; cbn [nth]; ring].
Defined.

Lemma div_1mu_pow_spec : forall m xs,
  zzId (length (div_1mu_pow m xs)) (length xs) *
  peqT_trunc (length xs)
    (pmul (zlist_to_Q (div_1mu_pow m xs)) (ppow [1; -1] m))
    (zlist_to_Q xs).
Proof.
  induction m as [| m' IH]; intros xs; split.
  - exact zzIdR.
  - cbn [div_1mu_pow ppow]. apply peqT_to_trunc. apply pmul_1_r.
  - cbn [div_1mu_pow]. destruct (IH (psum_go 0%Z xs)) as [Hl _].
    eapply zzId_from_eq.
    zz_eq Hl E1. pose proof (psum_go_len 0%Z xs) as Hl2. zz_eq Hl2 E2. lia.
  - cbn [div_1mu_pow ppow].
    destruct (IH (psum_go 0%Z xs)) as [_ Hih].
    pose proof (psum_go_len 0%Z xs) as Hl.
    assert (Hih' : peqT_trunc (length xs)
                     (pmul (zlist_to_Q (div_1mu_pow m' (psum_go 0%Z xs))) (ppow [1; -1] m'))
                     (zlist_to_Q (psum_go 0%Z xs))).
    { zz_eq Hl El. rewrite <- El. exact Hih. }
    eapply peqT_trunc_trans; [apply peqT_to_trunc; apply peqT_sym; apply pmul_assoc |].
    eapply peqT_trunc_trans; [apply pmul_trunc_l; exact Hih' |].
    eapply peqT_trunc_trans; [apply psum_go_spec |].
    apply peqT_to_trunc. intros i.
    pose proof (nth_padd_Q (zlist_to_Q xs) [0] i) as A. qred_hyp A EA.
    qred_goal. rewrite EA. destruct i as [|[|i']]; cbn [nth]; ring.
Defined.

(* Scaling rev(du) into fast_pole and back. *)
Lemma scale_pow10_len : forall s xs,
  zzId (length (scale_pow10 s xs)) (length xs).
Proof.
  intros s xs. generalize dependent s.
  induction xs as [| x t IH]; intros s; simpl; [exact zzIdR |].
  specialize (IH (10 * s)%Z). destruct IH. exact zzIdR.
Defined.

Lemma scale_pow10_canonical : forall s xs i,
  zzId (Qred (nth i (scale_pow10 s xs) 0)) (nth i (scale_pow10 s xs) 0).
Proof.
  intros s xs. generalize dependent s.
  induction xs as [| x t IH]; intros s i; cbn [scale_pow10].
  - destruct i; exact zzIdR.
  - destruct i as [| i']; cbn [nth].
    + apply zzId_from_eq. apply Qred_identity. apply Z.gcd_1_r.
    + exact (IH (10 * s)%Z i').
Defined.

Lemma nth_scale_pow10 : forall xs s i,
  zzId (i <? length xs)%nat true ->
  zzId (Qred (nth i (scale_pow10 s xs) 0))
       (Qred (inject_Z (nth i xs 0%Z) * inject_Z s * qpow 10 i)).
Proof.
  induction xs as [| x t IH]; intros s i Hi.
  - zz_contra Hi.
  - destruct i as [| i']; cbn [scale_pow10 nth qpow].
    + qred_goal. unfold inject_Z, Qmult, Qeq; cbn [Qnum Qden Pos.mul]; ring.
    + assert (Hi' : zzId (i' <? length t)%nat true) by (simpl in Hi; exact Hi).
      specialize (IH (10 * s)%Z i' Hi'). qred_hyp IH Eih.
      qred_goal. rewrite Eih.
      assert (E10 : inject_Z (10 * s)%Z == 10 * inject_Z s)
        by (unfold inject_Z, Qmult, Qeq; cbn [Qnum Qden Pos.mul]; ring).
      rewrite E10. ring.
Defined.

Lemma rev_canonical : forall xs,
  (forall i, zzId (Qred (nth i xs 0)) (nth i xs 0)) ->
  forall i, zzId (Qred (nth i (rev xs) 0)) (nth i (rev xs) 0).
Proof.
  intros xs Hcan i. apply zzId_from_eq.
  destruct (Nat.lt_ge_cases i (length xs)) as [Hlt | Hge].
  - rewrite rev_nth by exact Hlt.
    pose proof (Hcan (length xs - S i)%nat) as Hc. zz_eq Hc Ec. exact Ec.
  - rewrite nth_overflow by (rewrite length_rev; exact Hge). reflexivity.
Defined.

Lemma fast_pole_len : forall n,
  zzId (1 <=? n)%nat true -> zzId (length (fast_pole n)) (3 * n + 1)%nat.
Proof.
  intros n Hn. unfold fast_pole.
  pose proof (scale_pow10_len (2 ^ Z.of_nat (2 * n - 1))%Z
                (rev (div_1mu_pow (3 * n + 1) (pow_R (3 * n + 1) (2 * n) [1%Z])))) as H1.
  pose proof (fst (div_1mu_pow_spec (3 * n + 1) (pow_R (3 * n + 1) (2 * n) [1%Z]))) as H2.
  assert (H2n : zzId (1 <=? 2 * n)%nat true).
  { apply zzId_from_eq. apply Nat.leb_le.
    assert (En : (1 <= n)%nat) by (apply Nat.leb_le; destruct Hn; reflexivity). lia. }
  pose proof (fst (pow_R_spec (3 * n + 1) (2 * n) [1%Z]) H2n) as H3.
  apply zzId_from_eq.
  zz_eq H1 E1. rewrite E1, length_rev.
  zz_eq H2 E2. zz_eq H3 E3. lia.
Defined.

Lemma inject_Z_pow : forall a m,
  zzId (Qred (inject_Z (Z.pow a (Z.of_nat m)))) (Qred (qpow (inject_Z a) m)).
Proof.
  intros a m. induction m as [| m' IH].
  - exact zzIdR.
  - qred_hyp IH Eih. qred_goal.
    rewrite Nat2Z.inj_succ. unfold Z.succ.
    rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r.
    cbn [qpow]. rewrite <- Eih.
    unfold inject_Z, Qmult, Qeq; cbn [Qnum Qden Pos.mul]; ring.
Defined.

Lemma scale10_rev_fast_pole : forall n,
  zzId (1 <=? n)%nat true ->
  let k := (3 * n + 1)%nat in
  let du := div_1mu_pow k (pow_R k (2 * n) [1%Z]) in
  peqT_trunc k (scale10_poly (rev (fast_pole n)))
               (pscal (zlist_to_Q du) (qpow 2 (2 * n - 1) * qpow 10 (3 * n))).
Proof.
  intros n Hn k du i Hi.
  assert (En : (1 <= n)%nat) by (apply Nat.leb_le; destruct Hn; reflexivity).
  assert (Hlt : (i < k)%nat) by (apply Nat.ltb_lt; destruct Hi; reflexivity).
  assert (H2n : zzId (1 <=? 2 * n)%nat true)
    by (apply zzId_from_eq; apply Nat.leb_le; lia).
  pose proof (fst (pow_R_spec k (2 * n) [1%Z]) H2n) as Hlr.
  pose proof (fst (div_1mu_pow_spec k (pow_R k (2 * n) [1%Z]))) as Hld.
  assert (Eld : length du = k).
  { unfold du. zz_eq Hld E1. zz_eq Hlr E2. lia. }
  pose proof (fast_pole_len n Hn) as Hfp. zz_eq Hfp Efp.
  unfold scale10_poly.
  pose proof (nth_scale10_go (rev (fast_pole n)) 1 i) as S0. qred_hyp S0 ES0.
  pose proof (nth_pscal_Q (zlist_to_Q du)
                (qpow 2 (2 * n - 1) * qpow 10 (3 * n)) i) as S1.
  qred_hyp S1 ES1.
  set (j := (k - S i)%nat).
  assert (Hj : zzId (j <? length (rev du))%nat true).
  { apply zzId_from_eq. apply Nat.ltb_lt. rewrite length_rev. unfold j, k in *. lia. }
  pose proof (nth_scale_pow10 (rev du) (2 ^ Z.of_nat (2 * n - 1))%Z j Hj) as S2.
  qred_hyp S2 ES2.
  assert (Hrev_du : nth j (rev du) 0%Z = nth i du 0%Z).
  { rewrite rev_nth by (unfold j, k in *; lia).
    f_equal. unfold j, k in *. lia. }
  rewrite Hrev_du in ES2.
  pose proof (nth_zlist_to_Q du i) as Hzq. zz_eq Hzq Ezq.
  pose proof (inject_Z_pow 2%Z (2 * n - 1)) as Hp2. qred_hyp Hp2 Ep2.
  qred_goal. rewrite ES0, ES1, Ezq.
  rewrite rev_nth by (rewrite Efp; exact Hlt).
  rewrite Efp. fold k. fold j.
  change (fast_pole n) with (scale_pow10 (2 ^ Z.of_nat (2 * n - 1))%Z (rev du)).
  rewrite ES2, Ep2.
  assert (Hpow10 : qpow 10 i * qpow 10 j == qpow 10 (3 * n)).
  { pose proof (qpow_add 10 i j) as Ha. qred_hyp Ha Ea.
    rewrite <- Ea. replace (i + j)%nat with (3 * n)%nat by (unfold j, k in *; lia).
    reflexivity. }
  change (inject_Z 2) with 2%Q.
  setoid_replace (1 * qpow 10 i *
                  (inject_Z (nth i du 0%Z) * qpow 2 (2 * n - 1) * qpow 10 j))
    with (qpow 2 (2 * n - 1) * (qpow 10 i * qpow 10 j) * inject_Z (nth i du 0%Z)) by ring.
  rewrite Hpow10. ring.
Defined.

Lemma denw_hd_spec : forall m,
  zzId (Qred (hd 0 (ppow [10; -1] m))) (Qred (qpow 10 m)).
Proof.
  intros m. qred_goal. induction m as [| m' IH]; simpl; [reflexivity |].
  destruct (ppow [10; -1] m') as [| h t] eqn:Hp; simpl in *; rewrite <- IH; ring.
Defined.

Lemma qpow10_nz : forall m, zzId (Qeq_bool (qpow 10 m) 0) false.
Proof.
  intros m. apply zzId_from_eq.
  destruct (Qeq_bool (qpow 10 m) 0) eqn:Hb; [| reflexivity].
  exfalso. apply Qeq_bool_eq in Hb.
  induction m as [| m' IH]; cbn [qpow] in Hb; [discriminate |].
  destruct (Qmult_integral _ _ Hb) as [H10 | Hm']; [discriminate | exact (IH Hm')].
Defined.

Lemma fast_pole_congruence : forall n,
  zzId (1 <=? n)%nat true ->
  peqT_trunc (3 * n + 1)
    (pmul (rev (fast_pole n)) (planb4_g1_denw n))
    (planb4_g1_shp n).
Proof.
  intros n Hn.
  assert (En : (1 <= n)%nat) by (apply Nat.leb_le; destruct Hn; reflexivity).
  set (k := (3 * n + 1)%nat).
  apply scale10_trunc_cancel.
  eapply peqT_trunc_trans; [apply peqT_to_trunc; apply scale10_pmul |].
  set (du := div_1mu_pow k (pow_R k (2 * n) [1%Z])).
  eapply peqT_trunc_trans.
  { apply pmul_trunc_compat.
    - exact (scale10_rev_fast_pole n Hn).
    - apply peqT_to_trunc. unfold planb4_g1_denw. fold k.
      eapply peqT_trans; [apply scale10_ppow |].
      eapply peqT_trans; [apply ppow_compat; apply scale10_den1 |].
      apply ppow_pscal. }
  eapply peqT_trunc_trans; [apply peqT_to_trunc; apply pmul_pscal_l |].
  eapply peqT_trunc_trans; [apply peqT_to_trunc; apply pscal_compat; [apply pmul_pscal_r | exact zzIdR] |].
  eapply peqT_trunc_trans; [apply peqT_to_trunc; apply pscal_mul |].
  assert (H2n : zzId (1 <=? 2 * n)%nat true) by (apply zzId_from_eq; apply Nat.leb_le; lia).
  pose proof (div_1mu_pow_spec k (pow_R k (2 * n) [1%Z])) as [Hld Hdu].
  pose proof (pow_R_spec k (2 * n) [1%Z]) as [Hlr Hru].
  specialize (Hlr H2n).
  assert (Hdu' : peqT_trunc k (pmul (zlist_to_Q du) (ppow [1; -1] k)) (ppow R_poly (2 * n))).
  { eapply peqT_trunc_trans.
    - unfold du. zz_eq Hlr Elr. rewrite Elr in Hdu. exact Hdu.
    - eapply peqT_trunc_trans; [exact Hru |].
      apply peqT_to_trunc. apply pmul_1_l. }
  eapply peqT_trunc_trans.
  { assert (Hps : forall p1 p2 c, peqT_trunc k p1 p2 -> peqT_trunc k (pscal p1 c) (pscal p2 c)).
    { intros p1 p2 c Hp i Hi.
      pose proof (nth_pscal_Q p1 c i) as S1. qred_hyp S1 ES1.
      pose proof (nth_pscal_Q p2 c i) as S2. qred_hyp S2 ES2.
      specialize (Hp i Hi). qred_hyp Hp Ep.
      qred_goal. rewrite ES1, ES2, Ep. reflexivity. }
    apply Hps. exact Hdu'. }
  apply peqT_to_trunc.
  apply peqT_sym.
  unfold planb4_g1_shp, planb4_g1_np.
  eapply peqT_trans; [apply scale10_compat; apply pshift_gen_pscal |].
  eapply peqT_trans; [apply scale10_pscal |].
  eapply peqT_trans; [apply pscal_compat; [apply scale10_compat; apply pshift_gen_ppow | exact zzIdR] |].
  eapply peqT_trans; [apply pscal_compat; [apply scale10_ppow | exact zzIdR] |].
  eapply peqT_trans; [apply pscal_compat; [apply ppow_compat; apply scale10_compat; apply pshift_zz2_pQ_pos | exact zzIdR] |].
  eapply peqT_trans; [apply pscal_compat; [apply ppow_compat; apply scale10_q5 | exact zzIdR] |].
  eapply peqT_trans; [apply pscal_compat; [apply ppow_pscal | exact zzIdR] |].
  eapply peqT_trans; [apply pscal_mul |].
  apply pscal_compat; [apply peqT_refl |].
  qred_goal.
  assert (H2000 : qpow 2000 (2 * n) == qpow 2 (2 * n) * qpow 10 (6 * n)).
  { set (c10 := qpow 10 3).
    assert (E2 : (2000 : Q) == 2 * c10) by (unfold c10; vm_compute; reflexivity).
    assert (Hbase : forall m, qpow 2000 m == qpow (2 * c10) m).
    { induction m as [| m' IH]; cbn [qpow]; [reflexivity | apply Qmult_comp; [exact E2 | exact IH]]. }
    rewrite Hbase.
    pose proof (qpow_mul 2 c10 (2 * n)) as Hm. qred_hyp Hm Em. rewrite Em.
    unfold c10.
    pose proof (qpow_pow 10 3 (2 * n)) as Hp. qred_hyp Hp Ep. rewrite Ep.
    replace (3 * (2 * n))%nat with (6 * n)%nat by lia. reflexivity. }
  setoid_rewrite H2000.
  assert (E2n : qpow 2 (2 * n) == 2 * qpow 2 (2 * n - 1)).
  { assert (He : (2 * n = S (2 * n - 1))%nat) by lia. rewrite He at 1. reflexivity. }
  setoid_rewrite E2n.
  replace (6 * n)%nat with (3 * n + 3 * n)%nat by lia.
  pose proof (qpow_add 10 (3 * n) (3 * n)) as Ha. qred_hyp Ha Ea. setoid_rewrite Ea.
  unfold k. replace (3 * n + 1)%nat with (S (3 * n))%nat by lia. cbn [qpow].
  ring.
Defined.

Lemma shm_eq_shp : forall n,
  peqT (planb4_g1_shm n) (planb4_g1_shp n).
Proof.
  intros n. unfold planb4_g1_shm, planb4_g1_shp, planb4_g1_np.
  eapply peqT_trans; [apply pshift_gen_pscal |].
  apply peqT_sym. eapply peqT_trans; [apply pshift_gen_pscal |].
  apply pscal_compat; [| exact zzIdR].
  apply peqT_sym.
  eapply peqT_trans; [apply pshift_gen_ppow |].
  apply peqT_sym. eapply peqT_trans; [apply pshift_gen_ppow |].
  eapply peqT_trans; [apply ppow_compat; apply pshift_zz2_pQ_pos |].
  apply peqT_sym.
  eapply peqT_trans; [apply ppow_compat; apply pshift_zz2_pQ_neg |].
  eapply peqT_trans; [apply ppow_pscal |].
  assert (Em1 : qpow (-1) (2 * n) == 1).
  { induction n as [| n' IH]; [reflexivity |].
    replace (2 * S n')%nat with (S (S (2 * n')))%nat by lia.
    cbn [qpow]. rewrite IH. ring. }
  eapply peqT_trans; [apply pscal_compat; [apply peqT_refl | qred_goal; exact Em1] |].
  apply pscal_1.
Defined.

Lemma fast_laur_shp_eq : forall n,
  zzId (1 <=? n)%nat true ->
  zzId (planb4_g1_laur (planb4_g1_shp n) (planb4_g1_denw n) (3 * n + 1))
       (rev (fast_pole n)).
Proof.
  intros n Hn. unfold planb4_g1_laur.
  set (k := (3 * n + 1)%nat).
  apply laur_go_unique.
  - pose proof (denw_hd_spec k) as Hhd. qred_hyp Hhd Ehd.
    pose proof (qpow10_nz k) as Hnz.
    apply zzId_from_eq.
    destruct (Qeq_bool (hd 0 (planb4_g1_denw n)) 0) eqn:Hb; [| reflexivity].
    exfalso. apply Qeq_bool_eq in Hb. unfold planb4_g1_denw in Hb. fold k in Hb.
    assert (Hz : qpow 10 k == 0) by (rewrite <- Ehd; exact Hb).
    apply Qeq_eq_bool in Hz.
    assert (Hf : Qeq_bool (qpow 10 k) 0 = false) by (destruct Hnz; reflexivity).
    rewrite Hz in Hf. discriminate.
  - exact zzIdR.
  - rewrite length_rev. exact (fast_pole_len n Hn).
  - apply rev_canonical. unfold fast_pole. apply scale_pow10_canonical.
  - exact (fast_pole_congruence n Hn).
Defined.

Lemma fast_laur_shm_eq : forall n,
  zzId (1 <=? n)%nat true ->
  zzId (planb4_g1_laur (planb4_g1_shm n) (planb4_g1_denw n) (3 * n + 1))
       (rev (fast_pole n)).
Proof.
  intros n Hn. unfold planb4_g1_laur.
  set (k := (3 * n + 1)%nat).
  apply laur_go_unique.
  - pose proof (denw_hd_spec k) as Hhd. qred_hyp Hhd Ehd.
    pose proof (qpow10_nz k) as Hnz.
    apply zzId_from_eq.
    destruct (Qeq_bool (hd 0 (planb4_g1_denw n)) 0) eqn:Hb; [| reflexivity].
    exfalso. apply Qeq_bool_eq in Hb. unfold planb4_g1_denw in Hb. fold k in Hb.
    assert (Hz : qpow 10 k == 0) by (rewrite <- Ehd; exact Hb).
    apply Qeq_eq_bool in Hz.
    assert (Hf : Qeq_bool (qpow 10 k) 0 = false) by (destruct Hnz; reflexivity).
    rewrite Hz in Hf. discriminate.
  - exact zzIdR.
  - rewrite length_rev. exact (fast_pole_len n Hn).
  - apply rev_canonical. unfold fast_pole. apply scale_pow10_canonical.
  - eapply peqT_trunc_trans.
    + exact (fast_pole_congruence n Hn).
    + apply peqT_trunc_sym. apply peqT_to_trunc. apply shm_eq_shp.
Defined.

Lemma map_nth_rev_seq : forall (L : list Q) (m : nat),
  zzId (length L) (S m) ->
  zzId (map (fun j => nth (m - j)%nat (rev L) 0) (seq 0 (S m))) L.
Proof.
  intros L m Hlen. apply zzId_from_eq.
  assert (El : length L = S m) by (destruct Hlen; reflexivity).
  apply nth_ext with (d := 0) (d' := 0).
  - rewrite length_map, length_seq. symmetry. exact El.
  - intros i Hi. rewrite length_map, length_seq in Hi.
    set (f := fun j => nth (m - j)%nat (rev L) 0).
    rewrite (nth_indep _ 0 (f 0%nat)) by (rewrite length_map, length_seq; exact Hi).
    rewrite map_nth, seq_nth by exact Hi.
    subst f; simpl. rewrite rev_nth by lia. f_equal. lia.
Defined.

Lemma fast_poleA_eq : forall n,
  zzId (1 <=? n)%nat true -> zzId (planb4_g1_poleA n) (fast_pole n).
Proof.
  intros n Hn. unfold planb4_g1_poleA.
  pose proof (fast_laur_shp_eq n Hn) as Hl.
  assert (El : planb4_g1_laur (planb4_g1_shp n) (planb4_g1_denw n) (3 * n + 1) =
               rev (fast_pole n)) by (destruct Hl; reflexivity).
  apply zzId_from_eq.
  transitivity (map (fun j => nth (3 * n - j)%nat (rev (fast_pole n)) 0) (seq 0 (S (3 * n)))).
  - replace (3 * n + 1)%nat with (S (3 * n)) by lia.
    apply map_ext. intros j. replace (S (3 * n)) with (3 * n + 1)%nat by lia.
    rewrite El. reflexivity.
  - assert (Hm : zzId (map (fun j => nth (3 * n - j)%nat (rev (fast_pole n)) 0)
                           (seq 0 (S (3 * n)))) (fast_pole n)).
    { apply map_nth_rev_seq. pose proof (fast_pole_len n Hn) as Hf.
      apply zzId_from_eq. zz_eq Hf Ef. lia. }
    zz_eq Hm Em. exact Em.
Defined.

Lemma fast_poleB_eq : forall n,
  zzId (1 <=? n)%nat true -> zzId (planb4_g1_poleB n) (fast_pole n).
Proof.
  intros n Hn. unfold planb4_g1_poleB.
  pose proof (fast_laur_shm_eq n Hn) as Hl. zz_eq Hl El.
  apply zzId_from_eq.
  transitivity (map (fun j => nth (3 * n - j)%nat (rev (fast_pole n)) 0) (seq 0 (S (3 * n)))).
  - replace (3 * n + 1)%nat with (S (3 * n)) by lia.
    apply map_ext. intros j. replace (S (3 * n)) with (3 * n + 1)%nat by lia.
    rewrite El. reflexivity.
  - assert (Hm : zzId (map (fun j => nth (3 * n - j)%nat (rev (fast_pole n)) 0)
                           (seq 0 (S (3 * n)))) (fast_pole n)).
    { apply map_nth_rev_seq. pose proof (fast_pole_len n Hn) as Hf.
      apply zzId_from_eq. zz_eq Hf Ef. lia. }
    zz_eq Hm Em. exact Em.
Defined.

(* ===================================================================== *)
(* Section 3. Fast polynomial quotient equivalence (planb4_g1_pq).       *)
(* ===================================================================== *)

Lemma zz_sumf_ext : forall f g m,
  (forall k, zzId (k <? m)%nat true -> zzId (Qred (f k)) (Qred (g k))) ->
  zzId (Qred (zz_sumf f m)) (Qred (zz_sumf g m)).
Proof.
  intros f g m. induction m as [| m' IH]; intros Hext; cbn [zz_sumf].
  - exact zzIdR.
  - assert (Hm : zzId (Qred (zz_sumf f m')) (Qred (zz_sumf g m'))).
    { apply IH. intros k Hk. apply Hext.
      apply zzId_from_eq. apply Nat.ltb_lt.
      zz_eq Hk Ek. apply Nat.ltb_lt in Ek. lia. }
    assert (Hlast : zzId (Qred (f m')) (Qred (g m'))).
    { apply Hext. apply zzId_from_eq. apply Nat.ltb_lt. lia. }
    qred_hyp Hm Em. qred_hyp Hlast El.
    qred_goal. rewrite Em, El. reflexivity.
Defined.

Lemma zz_sumf_0 : forall f m,
  (forall k, zzId (k <? m)%nat true -> zzId (Qred (f k)) (Qred 0)) ->
  zzId (Qred (zz_sumf f m)) (Qred 0).
Proof.
  intros f m. induction m as [| m' IH]; intros Hz; cbn [zz_sumf].
  - exact zzIdR.
  - assert (Hm : zzId (Qred (zz_sumf f m')) (Qred 0)).
    { apply IH. intros k Hk. apply Hz.
      apply zzId_from_eq. apply Nat.ltb_lt.
      zz_eq Hk Ek. apply Nat.ltb_lt in Ek. lia. }
    assert (Hl : zzId (Qred (f m')) (Qred 0)).
    { apply Hz. apply zzId_from_eq. apply Nat.ltb_lt. lia. }
    qred_hyp Hm Em. qred_hyp Hl El.
    qred_goal. rewrite Em, El. ring.
Defined.

Lemma zz_sumf_shift : forall f m,
  zzId (Qred (zz_sumf f (S m)))
       (Qred (f 0%nat + zz_sumf (fun k => f (S k)) m)).
Proof.
  intros f m. induction m as [| m' IH]; cbn [zz_sumf].
  - qred_goal. ring.
  - qred_hyp IH Eih. qred_goal. rewrite Eih. ring.
Defined.

Lemma zz_sumf_rev : forall f m,
  zzId (Qred (zz_sumf f m))
       (Qred (zz_sumf (fun k => f (m - 1 - k)%nat) m)).
Proof.
  intros f m. revert f. induction m as [| m' IH]; intros f; cbn [zz_sumf].
  - exact zzIdR.
  - pose proof (zz_sumf_shift (fun k => f (S m' - 1 - k)%nat) m') as Hs.
    qred_hyp Hs Ehs.
    assert (He : zzId (Qred (zz_sumf (fun k => f (S m' - 1 - S k)%nat) m'))
                      (Qred (zz_sumf (fun k => f (m' - 1 - k)%nat) m'))).
    { apply zz_sumf_ext. intros k Hk.
      replace (S m' - 1 - S k)%nat with (m' - 1 - k)%nat by lia. exact zzIdR. }
    qred_hyp He Ee.
    pose proof (IH f) as Hih. qred_hyp Hih Eih.
    qred_goal. rewrite Ehs, Ee, <- Eih.
    replace (S m' - 1 - 0)%nat with m' by lia. ring.
Defined.

Lemma zz_sumf_split : forall f a b,
  zzId (Qred (zz_sumf f (a + b)))
       (Qred (zz_sumf f a + zz_sumf (fun k => f (a + k)%nat) b)).
Proof.
  intros f a b. induction b as [| b' IH].
  - rewrite Nat.add_0_r. cbn [zz_sumf]. qred_goal. ring.
  - replace (a + S b')%nat with (S (a + b'))%nat by lia.
    cbn [zz_sumf]. qred_hyp IH Eih. qred_goal. rewrite Eih. ring.
Defined.

Lemma zz_sumf_scal : forall c f m,
  zzId (Qred (zz_sumf (fun k => c * f k) m))
       (Qred (c * zz_sumf f m)).
Proof.
  intros c f m. induction m as [| m' IH]; cbn [zz_sumf].
  - qred_goal. ring.
  - qred_hyp IH Eih. qred_goal. rewrite Eih. ring.
Defined.

(* Cauchy product formula for pmul. *)
Lemma nth_pmul_cauchy : forall p q i,
  zzId (Qred (nth i (pmul p q) 0))
       (Qred (zz_sumf (fun j => nth j p 0 * nth (i - j)%nat q 0) (S i))).
Proof.
  induction p as [| x p' IH]; intros q i; cbn [pmul].
  - assert (Hz : zzId (Qred (zz_sumf (fun j => nth j nil 0 * nth (i - j)%nat q 0) (S i))) (Qred 0)).
    { apply zz_sumf_0. intros k _. qred_goal. destruct k; cbn [nth]; ring. }
    qred_hyp Hz Ez. qred_goal. rewrite Ez. destruct i; cbn [nth]; reflexivity.
  - pose proof (nth_padd_Q (pscal q x) (0 :: pmul p' q) i) as A1. qred_hyp A1 EA1.
    pose proof (nth_pscal_Q q x i) as S1. qred_hyp S1 ES1.
    pose proof (zz_sumf_shift (fun j => nth j (x :: p') 0 * nth (i - j)%nat q 0) i) as Hs.
    qred_hyp Hs Ehs.
    destruct i as [| i'].
    + qred_goal. rewrite EA1, ES1, Ehs. cbn [zz_sumf nth Nat.sub]. ring.
    + specialize (IH q i'). qred_hyp IH Eih.
      assert (He : zzId (Qred (zz_sumf (fun k => nth (S k) (x :: p') 0 * nth (S i' - S k)%nat q 0) (S i')))
                        (Qred (zz_sumf (fun k => nth k p' 0 * nth (i' - k)%nat q 0) (S i')))).
      { apply zz_sumf_ext. intros k _. cbn [nth].
        replace (S i' - S k)%nat with (i' - k)%nat by lia. exact zzIdR. }
      qred_hyp He Ee.
      qred_goal. rewrite EA1. cbn [nth]. rewrite ES1, Eih, Ehs, Ee.
      cbn [nth]. replace (S i' - 0)%nat with (S i')%nat by lia. ring.
Defined.

(* Degree-two polynomial stretch y = x^2. *)
Fixpoint stretch2 (p : list Q) : list Q :=
  match p with
  | nil => nil
  | x :: t => x :: 0 :: stretch2 t
  end.

Lemma nth_stretch2_even : forall p k,
  zzId (nth (2 * k)%nat (stretch2 p) 0) (nth k p 0).
Proof.
  induction p as [| x t IH]; intros k; cbn [stretch2].
  - destruct k; cbn [nth]; exact zzIdR.
  - destruct k as [| k']; cbn [nth]; [exact zzIdR |].
    replace (2 * S k')%nat with (S (S (2 * k')))%nat by lia.
    cbn [nth]. exact (IH k').
Defined.

Lemma nth_stretch2_odd : forall p k,
  zzId (nth (2 * k + 1)%nat (stretch2 p) 0) 0.
Proof.
  induction p as [| x t IH]; intros k; cbn [stretch2].
  - destruct k; cbn [nth]; exact zzIdR.
  - destruct k as [| k'].
    + cbn [nth]. exact zzIdR.
    + replace (2 * S k' + 1)%nat with (S (S (2 * k' + 1)))%nat by lia.
      cbn [nth]. exact (IH k').
Defined.

Lemma stretch2_Z_eq : forall xs, peqT (stretch2_Z xs) (stretch2 (zlist_to_Q xs)).
Proof.
  induction xs as [| x t IH]; intros i; cbn [stretch2_Z zlist_to_Q map stretch2].
  - exact zzIdR.
  - destruct i as [|[|i']]; cbn [nth]; [exact zzIdR | exact zzIdR | exact (IH i')].
Defined.

Lemma stretch2_compat : forall p q, peqT p q -> peqT (stretch2 p) (stretch2 q).
Proof.
  intros p q H i.
  destruct (Nat.even i) eqn:Hev.
  - assert (Ei : i = (2 * Nat.div2 i)%nat).
    { apply Nat.even_spec in Hev. destruct Hev as [k Hk].
      rewrite Hk, Nat.div2_double. reflexivity. }
    rewrite Ei.
    pose proof (nth_stretch2_even p (Nat.div2 i)) as E1. zz_eq E1 Ee1.
    pose proof (nth_stretch2_even q (Nat.div2 i)) as E2. zz_eq E2 Ee2.
    rewrite Ee1, Ee2. exact (H (Nat.div2 i)).
  - assert (Ei : i = (2 * Nat.div2 i + 1)%nat).
    { assert (Ho : Nat.odd i = true) by (rewrite <- Nat.negb_even, Hev; reflexivity).
      apply Nat.odd_spec in Ho. destruct Ho as [k Hk].
      rewrite Hk. replace (2 * k + 1)%nat with (S (2 * k))%nat by lia.
      rewrite Nat.div2_succ_double. lia. }
    rewrite Ei.
    pose proof (nth_stretch2_odd p (Nat.div2 i)) as E1. zz_eq E1 Eo1.
    pose proof (nth_stretch2_odd q (Nat.div2 i)) as E2. zz_eq E2 Eo2.
    rewrite Eo1, Eo2. exact zzIdR.
Defined.

Lemma stretch2_padd : forall p q,
  peqT (stretch2 (padd p q)) (padd (stretch2 p) (stretch2 q)).
Proof.
  intros p q i.
  pose proof (nth_padd_Q (stretch2 p) (stretch2 q) i) as A1. qred_hyp A1 EA1.
  destruct (Nat.even i) eqn:Hev.
  - assert (Ei : i = (2 * Nat.div2 i)%nat).
    { apply Nat.even_spec in Hev. destruct Hev as [k Hk].
      rewrite Hk, Nat.div2_double. reflexivity. }
    rewrite Ei in *.
    pose proof (nth_stretch2_even (padd p q) (Nat.div2 i)) as E0. zz_eq E0 Ee0.
    pose proof (nth_stretch2_even p (Nat.div2 i)) as E1. zz_eq E1 Ee1.
    pose proof (nth_stretch2_even q (Nat.div2 i)) as E2. zz_eq E2 Ee2.
    pose proof (nth_padd_Q p q (Nat.div2 i)) as A0. qred_hyp A0 EA0.
    qred_goal. rewrite Ee0, EA1, Ee1, Ee2, EA0. reflexivity.
  - assert (Ei : i = (2 * Nat.div2 i + 1)%nat).
    { assert (Ho : Nat.odd i = true) by (rewrite <- Nat.negb_even, Hev; reflexivity).
      apply Nat.odd_spec in Ho. destruct Ho as [k Hk].
      rewrite Hk. replace (2 * k + 1)%nat with (S (2 * k))%nat by lia.
      rewrite Nat.div2_succ_double. lia. }
    rewrite Ei in *.
    pose proof (nth_stretch2_odd (padd p q) (Nat.div2 i)) as E0. zz_eq E0 Eo0.
    pose proof (nth_stretch2_odd p (Nat.div2 i)) as E1. zz_eq E1 Eo1.
    pose proof (nth_stretch2_odd q (Nat.div2 i)) as E2. zz_eq E2 Eo2.
    qred_goal. rewrite Eo0, EA1, Eo1, Eo2. ring.
Defined.

Lemma stretch2_pscal : forall p c,
  peqT (stretch2 (pscal p c)) (pscal (stretch2 p) c).
Proof.
  induction p as [| x t IH]; intros c i; cbn [pscal map stretch2].
  - exact zzIdR.
  - fold (pscal t c). destruct i as [|[|i']]; cbn [nth].
    + exact zzIdR.
    + qred_goal. ring.
    + exact (IH c i').
Defined.

Lemma stretch2_pmul : forall p q,
  peqT (stretch2 (pmul p q)) (pmul (stretch2 p) (stretch2 q)).
Proof.
  induction p as [| x t IH]; intros q; cbn [pmul stretch2].
  - apply peqT_refl.
  - eapply peqT_trans; [apply stretch2_padd |].
    apply padd_compat.
    + apply stretch2_pscal.
    + cbn [stretch2].
      apply peqT_cons; [exact zzIdR |].
      eapply peqT_trans; [| apply peqT_sym; apply pmul_0cons_l].
      apply peqT_cons; [exact zzIdR | exact (IH q)].
Defined.

Lemma stretch2_ppow : forall p m,
  peqT (stretch2 (ppow p m)) (ppow (stretch2 p) m).
Proof.
  induction m as [| m' IH]; cbn [ppow].
  - intros i. destruct i as [|[|i']]; cbn [stretch2 nth]; try destruct i'; exact zzIdR.
  - eapply peqT_trans; [apply stretch2_pmul | apply pmul_compat_l; exact IH].
Defined.

(* Specification of mul_Q2_go, pow_Q2, div_1m25t_go, div_1m25t_pow. *)
Definition Q2_poly : list Q := [1; 6; 25].

Lemma mul_Q2_go_spec : forall k c0 c1 xs,
  zzId (length (mul_Q2_go k c0 c1 xs)) k *
  peqT_trunc k (zlist_to_Q (mul_Q2_go k c0 c1 xs))
    (padd (pmul (zlist_to_Q xs) Q2_poly)
          [(6 * c0 + 25 * c1)%Z # 1; (25 * c0)%Z # 1]).
Proof.
  induction k as [| k' IH]; intros c0 c1 xs; split.
  - exact zzIdR.
  - intros i Hi. zz_contra Hi.
  - cbn [mul_Q2_go length].
    destruct (IH (match xs with nil => 0%Z | h :: _ => h end)
                 c0 (match xs with nil => nil | _ :: t => t end)) as [Hl _].
    zz_eq Hl El. apply zzId_from_eq. f_equal. exact El.
  - intros i Hi.
    set (x := match xs with nil => 0%Z | h :: _ => h end).
    set (t := match xs with nil => nil | _ :: t' => t' end).
    destruct (IH x c0 t) as [_ Hih].
    destruct i as [| i'].
    + qred_goal. destruct xs as [| x0 t0]; unfold x, zlist_to_Q, Q2_poly in *;
        cbn [mul_Q2_go map pmul pscal padd nth];
        unfold inject_Z, Qplus, Qmult, Qeq; cbn [Qnum Qden Pos.mul]; lia.
    + cbn [mul_Q2_go]. unfold zlist_to_Q at 1. cbn [map nth].
      fold x. fold t. fold (zlist_to_Q (mul_Q2_go k' x c0 t)).
      assert (Hi' : zzId (i' <? k')%nat true) by (simpl in Hi; exact Hi).
      specialize (Hih i' Hi'). qred_hyp Hih Eih.
      pose proof (nth_padd_Q (pmul (zlist_to_Q t) Q2_poly)
                    [(6 * x + 25 * c0)%Z # 1; (25 * x)%Z # 1] i') as A1. qred_hyp A1 EA1.
      pose proof (nth_padd_Q (pmul (zlist_to_Q xs) Q2_poly)
                    [(6 * c0 + 25 * c1)%Z # 1; (25 * c0)%Z # 1] (S i')) as A2. qred_hyp A2 EA2.
      qred_goal. rewrite Eih, EA1, EA2.
      destruct xs as [| x0 t0]; unfold x, t in *.
      * destruct i' as [|[|i'']]; unfold Q2_poly; cbn [zlist_to_Q map pmul nth];
          try (destruct i''; cbn [nth]);
          unfold Qplus, Qmult, Qeq; cbn [Qnum Qden Pos.mul]; lia.
      * unfold zlist_to_Q at 2; cbn [map pmul]. fold (zlist_to_Q t0).
        pose proof (nth_padd_Q (pscal Q2_poly (x0 # 1)) (0 :: pmul (zlist_to_Q t0) Q2_poly) (S i')) as A3.
        qred_hyp A3 EA3.
        pose proof (nth_pscal_Q Q2_poly (x0 # 1) (S i')) as S3. qred_hyp S3 ES3.
        rewrite EA3. cbn [nth]. rewrite ES3.
        destruct i' as [|[|i'']]; unfold Q2_poly; cbn [nth].
        -- set (u := nth 0 (pmul (zlist_to_Q t0) [1; 6; 25]) 0).
           destruct u as [un ud]. unfold Qplus, Qmult, Qeq; cbn [Qnum Qden Pos.mul]; nia.
        -- set (u := nth 1 (pmul (zlist_to_Q t0) [1; 6; 25]) 0).
           destruct u as [un ud]. unfold Qplus, Qmult, Qeq; cbn [Qnum Qden Pos.mul]; nia.
        -- destruct i''; cbn [nth]; ring.
Defined.

Lemma pow_Q2_spec : forall k m acc,
  (zzId (1 <=? m)%nat true -> zzId (length (pow_Q2 k m acc)) k) *
  peqT_trunc k (zlist_to_Q (pow_Q2 k m acc))
               (pmul (zlist_to_Q acc) (ppow Q2_poly m)).
Proof.
  intros k m. induction m as [| m' IH]; intros acc; split.
  - intros H. zz_contra H.
  - cbn [pow_Q2 ppow]. apply peqT_to_trunc. apply peqT_sym. apply pmul_1_r.
  - intros _. cbn [pow_Q2]. destruct m' as [| m''].
    + cbn [pow_Q2]. exact (fst (mul_Q2_go_spec k 0%Z 0%Z acc)).
    + exact (fst (IH (mul_Q2_go k 0%Z 0%Z acc)) zzIdR).
  - cbn [pow_Q2 ppow].
    destruct (IH (mul_Q2_go k 0%Z 0%Z acc)) as [_ Hih].
    eapply peqT_trunc_trans; [exact Hih |].
    eapply peqT_trunc_trans.
    + apply pmul_trunc_l with (p2 := pmul (zlist_to_Q acc) Q2_poly).
      eapply peqT_trunc_trans.
      * exact (snd (mul_Q2_go_spec k 0%Z 0%Z acc)).
      * apply peqT_to_trunc. intros i.
        replace [(6 * 0 + 25 * 0)%Z # 1; (25 * 0)%Z # 1] with [0; 0] by reflexivity.
        pose proof (nth_padd_Q (pmul (zlist_to_Q acc) Q2_poly) [0; 0] i) as A.
        qred_hyp A EA. qred_goal. rewrite EA.
        destruct i as [|[|i']]; cbn [nth]; try destruct i'; ring.
    + apply peqT_to_trunc.
      eapply peqT_trans; [apply pmul_assoc |].
      apply pmul_compat_r. apply pmul_comm.
Defined.

Lemma div_1m25t_go_len : forall acc xs,
  zzId (length (div_1m25t_go acc xs)) (length xs).
Proof.
  intros acc xs. generalize dependent acc.
  induction xs as [| x t IH]; intros acc; cbn [div_1m25t_go length]; [exact zzIdR |].
  specialize (IH (x + 25 * acc)%Z). zz_eq IH El. apply zzId_from_eq. f_equal. exact El.
Defined.

Lemma div_1m25t_go_spec : forall xs acc,
  peqT_trunc (length xs)
    (pmul (zlist_to_Q (div_1m25t_go acc xs)) [1; -25])
    (padd (zlist_to_Q xs) [(25 * acc)%Z # 1]).
Proof.
  induction xs as [| x t IH]; intros acc i Hi.
  - zz_contra Hi.
  - cbn [div_1m25t_go zlist_to_Q map pmul padd length] in *.
    fold (zlist_to_Q t). fold (zlist_to_Q (div_1m25t_go (x + 25 * acc) t)).
    pose proof (nth_padd_Q (pscal [1; -25] ((x + 25 * acc)%Z # 1))
                           (0 :: pmul (zlist_to_Q (div_1m25t_go (x + 25 * acc) t)) [1; -25]) i) as A1.
    qred_hyp A1 EA1.
    pose proof (nth_pscal_Q [1; -25] ((x + 25 * acc)%Z # 1) i) as S1. qred_hyp S1 ES1.
    destruct i as [| i'].
    + qred_goal. rewrite EA1, ES1. cbn [nth].
      unfold inject_Z, Qplus, Qmult, Qeq; cbn [Qnum Qden Pos.mul]; lia.
    + assert (Hi' : zzId (i' <? length t)%nat true) by (simpl in Hi; exact Hi).
      specialize (IH (x + 25 * acc)%Z i' Hi'). qred_hyp IH Eih.
      pose proof (nth_padd_Q (zlist_to_Q t) [(25 * (x + 25 * acc))%Z # 1] i') as A2. qred_hyp A2 EA2.
      pose proof (nth_padd_Q (zlist_to_Q t) nil i') as A3. qred_hyp A3 EA3.
      qred_goal. rewrite EA1. cbn [nth]. rewrite ES1, Eih, EA2, EA3.
      destruct i' as [| i'']; cbn [nth].
      * set (u := nth 0 (zlist_to_Q t) 0).
        destruct u as [un ud]. unfold Qplus, Qmult, Qeq; cbn [Qnum Qden Pos.mul]; nia.
      * destruct i''; cbn [nth]; ring.
Defined.

Lemma div_1m25t_pow_spec : forall m xs,
  zzId (length (div_1m25t_pow m xs)) (length xs) *
  peqT_trunc (length xs)
    (pmul (zlist_to_Q (div_1m25t_pow m xs)) (ppow [1; -25] m))
    (zlist_to_Q xs).
Proof.
  induction m as [| m' IH]; intros xs; split.
  - exact zzIdR.
  - cbn [div_1m25t_pow ppow]. apply peqT_to_trunc. apply pmul_1_r.
  - cbn [div_1m25t_pow]. destruct (IH (div_1m25t_go 0%Z xs)) as [Hl _].
    apply zzId_from_eq. zz_eq Hl E1.
    pose proof (div_1m25t_go_len 0%Z xs) as Hl2. zz_eq Hl2 E2. lia.
  - cbn [div_1m25t_pow ppow].
    destruct (IH (div_1m25t_go 0%Z xs)) as [_ Hih].
    pose proof (div_1m25t_go_len 0%Z xs) as Hl.
    assert (Hih' : peqT_trunc (length xs)
                     (pmul (zlist_to_Q (div_1m25t_pow m' (div_1m25t_go 0%Z xs))) (ppow [1; -25] m'))
                     (zlist_to_Q (div_1m25t_go 0%Z xs))).
    { zz_eq Hl El. rewrite El in Hih. exact Hih. }
    eapply peqT_trunc_trans; [apply peqT_to_trunc; apply peqT_sym; apply pmul_assoc |].
    eapply peqT_trunc_trans; [apply pmul_trunc_l; exact Hih' |].
    eapply peqT_trunc_trans; [apply div_1m25t_go_spec |].
    apply peqT_to_trunc. intros i.
    replace [(25 * 0)%Z # 1] with [0] by reflexivity.
    pose proof (nth_padd_Q (zlist_to_Q xs) [0] i) as A. qred_hyp A EA.
    qred_goal. rewrite EA. destruct i as [|[|i']]; cbn [nth]; ring.
Defined.

(* Reversal formulas for (25 - y)^m and (25 + 6y + y^2)^m. *)
Lemma nth_pmul_lin : forall p a b i,
  zzId (Qred (nth i (pmul p [a; b]) 0))
       (Qred (a * nth i p 0 + match i with O => 0 | S i' => b * nth i' p 0 end)).
Proof.
  intros p a b i.
  pose proof (pmul_comm p [a; b] i) as Hc. qred_hyp Hc Ec.
  pose proof (nth_padd_Q (pscal p a) (0 :: pmul [b] p) i) as A1. qred_hyp A1 EA1.
  pose proof (nth_pscal_Q p a i) as S1. qred_hyp S1 ES1.
  qred_goal. rewrite Ec. cbn [pmul]. rewrite EA1, ES1.
  destruct i as [| i']; cbn [nth]; [ring |].
  pose proof (nth_padd_Q (pscal p b) [0] i') as A2. qred_hyp A2 EA2.
  pose proof (nth_pscal_Q p b i') as S2. qred_hyp S2 ES2.
  rewrite EA2, ES2. destruct i' as [| i'']; cbn [nth]; [ring | destruct i''; ring].
Defined.

Lemma nth_pmul_quad : forall p a b c i,
  zzId (Qred (nth i (pmul p [a; b; c]) 0))
       (Qred (a * nth i p 0
              + match i with O => 0 | S i' => b * nth i' p 0 end
              + match i with O | S O => 0 | S (S i'') => c * nth i'' p 0 end)).
Proof.
  intros p a b c i.
  pose proof (pmul_comm p [a; b; c] i) as Hc. qred_hyp Hc Ec.
  pose proof (nth_padd_Q (pscal p a) (0 :: pmul [b; c] p) i) as A1. qred_hyp A1 EA1.
  pose proof (nth_pscal_Q p a i) as S1. qred_hyp S1 ES1.
  qred_goal. rewrite Ec. cbn [pmul]. rewrite EA1, ES1.
  destruct i as [| i']; cbn [nth]; [ring |].
  pose proof (nth_padd_Q (pscal p b) (0 :: pmul [c] p) i') as A2. qred_hyp A2 EA2.
  pose proof (nth_pscal_Q p b i') as S2. qred_hyp S2 ES2.
  rewrite EA2, ES2.
  destruct i' as [| i'']; cbn [nth]; [ring |].
  pose proof (nth_padd_Q (pscal p c) [0] i'') as A3. qred_hyp A3 EA3.
  pose proof (nth_pscal_Q p c i'') as S3. qred_hyp S3 ES3.
  rewrite EA3, ES3. destruct i'' as [| i''']; cbn [nth]; [ring | destruct i'''; ring].
Defined.

Lemma nth_ppow_dp_rev : forall m i,
  zzId (Qred (nth i (ppow [25; -1] m) 0))
       (Qred (if (i <=? m)%nat then qpow (-1) m * nth (m - i)%nat (ppow [1; -25] m) 0 else 0)).
Proof.
  induction m as [| m' IH]; intros i; cbn [ppow].
  - destruct i as [| i']; qred_goal; cbn [nth Nat.leb qpow Nat.sub]; [ring | destruct i'; reflexivity].
  - pose proof (nth_pmul_lin (ppow [25; -1] m') 25 (-1) i) as Hl. qred_hyp Hl El.
    qred_goal. rewrite El.
    pose proof (IH i) as H1. qred_hyp H1 E1. rewrite E1.
    destruct i as [| i'].
    + cbn [Nat.leb].
      pose proof (nth_pmul_lin (ppow [1; -25] m') 1 (-25) (S m')) as Hr. qred_hyp Hr Er.
      replace (S m' - 0)%nat with (S m')%nat by lia. rewrite Er.
      assert (Hz : nth (S m') (ppow [1; -25] m') 0 == 0).
      { assert (Hm : forall k j, (k < j)%nat -> nth j (ppow [1; -25] k) 0 == 0).
        { clear. induction k as [| k' IHk]; intros j Hj; cbn [ppow].
          - destruct j as [| [| j']]; [lia | reflexivity | reflexivity].
          - pose proof (nth_pmul_lin (ppow [1; -25] k') 1 (-25) j) as H. qred_hyp H E.
            rewrite E. destruct j as [| j']; [lia |].
            rewrite (IHk (S j') ltac:(lia)), (IHk j' ltac:(lia)). ring. }
        apply Hm; lia. }
      rewrite Hz. replace (m' - 0)%nat with m' by lia. cbn [qpow]. ring.
    + pose proof (IH i') as H2. qred_hyp H2 E2. rewrite E2.
      destruct (Nat.leb_spec0 (S i') (S m')) as [Hle | Hgt].
      * pose proof (nth_pmul_lin (ppow [1; -25] m') 1 (-25) (S m' - S i')) as Hr. qred_hyp Hr Er.
        rewrite Er.
        destruct (Nat.eq_dec i' m') as [Heq | Hne].
        -- subst i'. replace (S m' <=? m')%nat with false by (symmetry; apply Nat.leb_gt; lia).
           replace (m' <=? m')%nat with true by (symmetry; apply Nat.leb_le; lia).
           replace (S m' - S m')%nat with 0%nat by lia.
           replace (m' - m')%nat with 0%nat by lia. cbn [qpow]. ring.
        -- replace (S i' <=? m')%nat with true by (symmetry; apply Nat.leb_le; lia).
           replace (i' <=? m')%nat with true by (symmetry; apply Nat.leb_le; lia).
           replace (S m' - S i')%nat with (S (m' - S i'))%nat by lia.
           replace (m' - i')%nat with (S (m' - S i'))%nat by lia.
           replace (match S (m' - S i') with 0%nat => 0 | S k => (-25) * nth k (ppow [1; -25] m') 0 end)
             with ((-25) * nth (m' - S i') (ppow [1; -25] m') 0) by reflexivity.
           cbn [qpow]. ring.
      * replace (S i' <=? m')%nat with false by (symmetry; apply Nat.leb_gt; lia).
        replace (i' <=? m')%nat with false by (symmetry; apply Nat.leb_gt; lia).
        ring.
Defined.

Lemma nth_ppow_q2_rev : forall m i,
  zzId (Qred (nth i (ppow [25; 6; 1] m) 0))
       (Qred (if (i <=? 2 * m)%nat then nth (2 * m - i)%nat (ppow Q2_poly m) 0 else 0)).
Proof.
  assert (Hdeg : forall k j, (2 * k < j)%nat -> nth j (ppow Q2_poly k) 0 == 0).
  { induction k as [| k' IHk]; intros j Hj; cbn [ppow].
    - destruct j as [| [| j']]; [lia | reflexivity | reflexivity].
    - change (pmul (ppow Q2_poly k') Q2_poly) with (pmul (ppow Q2_poly k') [1; 6; 25]).
      pose proof (nth_pmul_quad (ppow Q2_poly k') 1 6 25 j) as H. qred_hyp H E.
      rewrite E.
      destruct j as [| [| j'']]; [lia | lia |].
      rewrite (IHk (S (S j'')) ltac:(lia)), (IHk (S j'') ltac:(lia)), (IHk j'' ltac:(lia)). ring. }
  induction m as [| m' IH]; intros i; cbn [ppow].
  - destruct i as [| i']; qred_goal; cbn [nth Nat.leb Nat.sub]; [reflexivity | destruct i'; reflexivity].
  - pose proof (nth_pmul_quad (ppow [25; 6; 1] m') 25 6 1 i) as Hl. qred_hyp Hl El.
    qred_goal. rewrite El.
    pose proof (IH i) as H0. qred_hyp H0 E0. rewrite E0.
    destruct i as [| [| i'']].
    + cbn [Nat.leb].
      pose proof (nth_pmul_quad (ppow Q2_poly m') 1 6 25 (2 * S m')) as Hr. qred_hyp Hr Er.
      replace (2 * S m' - 0)%nat with (2 * S m')%nat by lia.
      change (pmul (ppow Q2_poly m') Q2_poly) with (pmul (ppow Q2_poly m') [1; 6; 25]).
      rewrite Er.
      replace (2 * S m')%nat with (S (S (2 * m')))%nat by lia.
      rewrite (Hdeg m' (S (S (2 * m'))) ltac:(lia)), (Hdeg m' (S (2 * m')) ltac:(lia)).
      replace (2 * m' - 0)%nat with (2 * m')%nat by lia. ring.
    + pose proof (IH 0%nat) as H1. qred_hyp H1 E1. rewrite E1.
      replace (1 <=? 2 * S m')%nat with true by (symmetry; apply Nat.leb_le; lia).
      replace (0 <=? 2 * m')%nat with true by (symmetry; apply Nat.leb_le; lia).
      change (pmul (ppow Q2_poly m') Q2_poly) with (pmul (ppow Q2_poly m') [1; 6; 25]).
      pose proof (nth_pmul_quad (ppow Q2_poly m') 1 6 25 (2 * S m' - 1)) as Hr. qred_hyp Hr Er.
      rewrite Er.
      destruct m' as [| m''].
      * vm_compute; reflexivity.
      * replace (1 <=? 2 * S m'')%nat with true by (symmetry; apply Nat.leb_le; lia).
        replace (2 * S (S m'') - 1)%nat with (S (S (2 * S m'' - 1)))%nat by lia.
        cbn [nth].
        rewrite (Hdeg (S m'') (S (S (2 * S m'' - 1))) ltac:(lia)).
        replace (S (2 * S m'' - 1))%nat with (2 * S m'' - 0)%nat by lia. ring.
    + pose proof (IH (S i'')) as H1. qred_hyp H1 E1.
      pose proof (IH i'') as H2. qred_hyp H2 E2.
      rewrite E1, E2.
      destruct (Nat.leb_spec0 (S (S i'')) (2 * S m')) as [Hle | Hgt].
      * change (pmul (ppow Q2_poly m') Q2_poly) with (pmul (ppow Q2_poly m') [1; 6; 25]).
        pose proof (nth_pmul_quad (ppow Q2_poly m') 1 6 25 (2 * S m' - S (S i''))) as Hr. qred_hyp Hr Er.
        rewrite Er.
        destruct (Nat.leb_spec0 (S (S i'')) (2 * m')) as [H0le | H0gt];
        destruct (Nat.leb_spec0 (S i'') (2 * m')) as [H1le | H1gt];
        destruct (Nat.leb_spec0 i'' (2 * m')) as [H2le | H2gt]; try lia.
        -- replace (2 * S m' - S (S i''))%nat with (S (S (2 * m' - S (S i''))))%nat by lia.
           replace (2 * m' - S i'')%nat with (S (2 * m' - S (S i'')))%nat by lia.
           replace (2 * m' - i'')%nat with (S (S (2 * m' - S (S i''))))%nat by lia.
           ring.
        -- replace (2 * S m' - S (S i''))%nat with 1%nat by lia.
           replace (2 * m' - S i'')%nat with 0%nat by lia.
           replace (2 * m' - i'')%nat with 1%nat by lia.
           ring.
        -- replace (2 * S m' - S (S i''))%nat with 0%nat by lia.
           replace (2 * m' - i'')%nat with 0%nat by lia.
           ring.
      * replace (S (S i'') <=? 2 * m')%nat with false by (symmetry; apply Nat.leb_gt; lia).
        replace (S i'' <=? 2 * m')%nat with false by (symmetry; apply Nat.leb_gt; lia).
        replace (i'' <=? 2 * m')%nat with false by (symmetry; apply Nat.leb_gt; lia).
        ring.
Defined.

(* Multiplication by x^m = ppow [0; 1] m shifts coefficients by m. *)
Lemma nth_ppow_x : forall m p i,
  zzId (Qred (nth i (pmul (ppow [0; 1] m) p) 0))
       (Qred (if (m <=? i)%nat then nth (i - m)%nat p 0 else 0)).
Proof.
  induction m as [| m' IH]; intros p i; cbn [ppow].
  - pose proof (pmul_1_l p i) as H1. qred_hyp H1 E1.
    qred_goal. rewrite E1, Nat.sub_0_r. reflexivity.
  - pose proof (pmul_assoc (ppow [0; 1] m') [0; 1] p i) as Ha. qred_hyp Ha Ea.
    pose proof (pmul_compat_r (ppow [0; 1] m') _ _ (pmul_0cons_l [1] p) i) as H0. qred_hyp H0 E0.
    pose proof (pmul_compat_r (ppow [0; 1] m') _ _ (peqT_cons 0 0 (pmul [1] p) p zzIdR (pmul_1_l p)) i) as H2. qred_hyp H2 E2.
    specialize (IH (0 :: p) i). qred_hyp IH Eih.
    qred_goal. rewrite Ea, E0, E2, Eih.
    destruct (Nat.leb_spec0 (S m') i) as [Hle | Hgt];
    destruct (Nat.leb_spec0 m' i) as [Hle' | Hgt']; try lia.
    + replace (i - m')%nat with (S (i - S m'))%nat by lia. cbn [nth]. reflexivity.
    + replace (i - m')%nat with 0%nat by lia. cbn [nth]. reflexivity.
    + reflexivity.
Defined.

(* Top-degree matching in y = x^2 between rev(q_rev)*(25-y)^(3n+1) and 5*y^n*(25+6y+y^2)^(2n). *)
Lemma fast_pq_y_top_match : forall n i,
  zzId (1 <=? n)%nat true ->
  zzId (3 * n + 1 <=? i)%nat true ->
  let sgn := if Nat.even (3 * n + 1) then 5%Z else (-5)%Z in
  let q_rev := div_1m25t_pow (3 * n + 1) (pow_Q2 (2 * n) (2 * n) [sgn]) in
  zzId (Qred (nth i (pmul (zlist_to_Q (rev q_rev)) (ppow [25; -1] (3 * n + 1))) 0))
       (Qred (nth i (pscal (pmul (ppow [0; 1] n) (ppow [25; 6; 1] (2 * n))) 5) 0)).
Proof.
  intros n i Hn Hi sgn q_rev.
  assert (En : (1 <= n)%nat) by (apply Nat.leb_le; zz_eq Hn En0; exact En0).
  assert (Ei : (3 * n + 1 <= i)%nat) by (apply Nat.leb_le; zz_eq Hi Ei0; exact Ei0).
  assert (H2n : zzId (1 <=? 2 * n)%nat true) by (apply zzId_from_eq; apply Nat.leb_le; lia).
  pose proof (pow_Q2_spec (2 * n) (2 * n) [sgn]) as [Hlp Hpq2].
  specialize (Hlp H2n). zz_eq Hlp Elp.
  pose proof (div_1m25t_pow_spec (3 * n + 1) (pow_Q2 (2 * n) (2 * n) [sgn])) as [Hld Hdq].
  zz_eq Hld Eld.
  assert (Elq : length q_rev = (2 * n)%nat) by (unfold q_rev; lia).
  pose proof (nth_pmul_cauchy (zlist_to_Q (rev q_rev)) (ppow [25; -1] (3 * n + 1)) i) as Hc.
  qred_hyp Hc Ec.
  pose proof (nth_pscal_Q (pmul (ppow [0; 1] n) (ppow [25; 6; 1] (2 * n))) 5 i) as Hs.
  qred_hyp Hs Es.
  pose proof (nth_ppow_x n (ppow [25; 6; 1] (2 * n)) i) as Hx. qred_hyp Hx Ex.
  pose proof (nth_ppow_q2_rev (2 * n) (i - n)) as Hq2r. qred_hyp Hq2r Eq2r.
  qred_goal. rewrite Ec, Es, Ex.
  replace (n <=? i)%nat with true by (symmetry; apply Nat.leb_le; lia).
  rewrite Eq2r.
  destruct (Nat.lt_ge_cases (5 * n) i) as [Hbig | Hrng].
  - replace (i - n <=? 2 * (2 * n))%nat with false by (symmetry; apply Nat.leb_gt; lia).
    assert (Hz : zzId (Qred (zz_sumf (fun j => nth j (zlist_to_Q (rev q_rev)) 0 *
                                                nth (i - j) (ppow [25; -1] (3 * n + 1)) 0) (S i)))
                      (Qred 0)).
    { apply zz_sumf_0. intros k Hk.
      pose proof (nth_ppow_dp_rev (3 * n + 1) (i - k)) as Hdp. qred_hyp Hdp Edp.
      qred_goal. rewrite Edp.
      destruct (Nat.lt_ge_cases k (2 * n)) as [Hkl | Hkg].
      - replace (i - k <=? 3 * n + 1)%nat with false by (symmetry; apply Nat.leb_gt; lia). ring.
      - rewrite nth_overflow by (unfold zlist_to_Q; rewrite length_map, length_rev; lia). ring. }
    qred_hyp Hz Ez. rewrite Ez. ring.
  - set (r := (5 * n - i)%nat).
    replace (i - n <=? 2 * (2 * n))%nat with true by (symmetry; apply Nat.leb_le; lia).
    replace (2 * (2 * n) - (i - n))%nat with r by (unfold r; lia).
    replace (S i) with (2 * n + (S i - 2 * n))%nat by lia.
    pose proof (zz_sumf_split (fun j => nth j (zlist_to_Q (rev q_rev)) 0 *
                                        nth (i - j) (ppow [25; -1] (3 * n + 1)) 0)
                              (2 * n) (S i - 2 * n)) as Hspl. qred_hyp Hspl Espl.
    rewrite Espl.
    assert (Htail0 : zzId (Qred (zz_sumf (fun k => nth (2 * n + k) (zlist_to_Q (rev q_rev)) 0 *
                                                   nth (i - (2 * n + k)) (ppow [25; -1] (3 * n + 1)) 0)
                                        (S i - 2 * n))) (Qred 0)).
    { apply zz_sumf_0. intros k _. qred_goal.
      rewrite nth_overflow by (unfold zlist_to_Q; rewrite length_map, length_rev; lia). ring. }
    qred_hyp Htail0 Etail0. rewrite Etail0.
    pose proof (zz_sumf_rev (fun j => nth j (zlist_to_Q (rev q_rev)) 0 *
                                      nth (i - j) (ppow [25; -1] (3 * n + 1)) 0) (2 * n)) as Hrev.
    qred_hyp Hrev Erev. rewrite Erev.
    replace (2 * n)%nat with (S r + (2 * n - S r))%nat at 1 by (unfold r; lia).
    pose proof (zz_sumf_split
                  (fun u => nth (2 * n - 1 - u) (zlist_to_Q (rev q_rev)) 0 *
                            nth (i - (2 * n - 1 - u)) (ppow [25; -1] (3 * n + 1)) 0)
                  (S r) (2 * n - S r)) as Hspl2. qred_hyp Hspl2 Espl2.
    rewrite Espl2.
    assert (Htail2 : zzId (Qred (zz_sumf
                                   (fun k => nth (2 * n - 1 - (S r + k)) (zlist_to_Q (rev q_rev)) 0 *
                                             nth (i - (2 * n - 1 - (S r + k))) (ppow [25; -1] (3 * n + 1)) 0)
                                   (2 * n - S r))) (Qred 0)).
    { apply zz_sumf_0. intros k Hk. zz_eq Hk Ek. apply Nat.ltb_lt in Ek.
      pose proof (nth_ppow_dp_rev (3 * n + 1) (i - (2 * n - 1 - (S r + k)))) as Hdp.
      qred_hyp Hdp Edp. qred_goal. rewrite Edp.
      replace (i - (2 * n - 1 - (S r + k)) <=? 3 * n + 1)%nat with false
        by (symmetry; apply Nat.leb_gt; unfold r in *; lia).
      ring. }
    qred_hyp Htail2 Etail2. rewrite Etail2.
    assert (Hpre : zzId (Qred (zz_sumf
                                 (fun u => nth (2 * n - 1 - u) (zlist_to_Q (rev q_rev)) 0 *
                                           nth (i - (2 * n - 1 - u)) (ppow [25; -1] (3 * n + 1)) 0) (S r)))
                        (Qred (zz_sumf
                                 (fun u => qpow (-1) (3 * n + 1) *
                                           (nth u (zlist_to_Q q_rev) 0 *
                                            nth (r - u) (ppow [1; -25] (3 * n + 1)) 0)) (S r)))).
    { apply zz_sumf_ext. intros u Hu. zz_eq Hu Eu. apply Nat.ltb_lt in Eu.
      pose proof (nth_ppow_dp_rev (3 * n + 1) (i - (2 * n - 1 - u))) as Hdp. qred_hyp Hdp Edp.
      pose proof (nth_zlist_to_Q (rev q_rev) (2 * n - 1 - u)) as Hz1. zz_eq Hz1 Ez1.
      pose proof (nth_zlist_to_Q q_rev u) as Hz2. zz_eq Hz2 Ez2.
      qred_goal. rewrite Edp, Ez1, Ez2.
      rewrite rev_nth by (unfold r in *; lia).
      replace (length q_rev - S (2 * n - 1 - u))%nat with u by (unfold r in *; lia).
      replace (i - (2 * n - 1 - u) <=? 3 * n + 1)%nat with true
        by (symmetry; apply Nat.leb_le; unfold r in *; lia).
      replace (3 * n + 1 - (i - (2 * n - 1 - u)))%nat with (r - u)%nat by (unfold r in *; lia).
      ring. }
    qred_hyp Hpre Epre. rewrite Epre.
    pose proof (zz_sumf_scal (qpow (-1) (3 * n + 1))
                  (fun u => nth u (zlist_to_Q q_rev) 0 * nth (r - u) (ppow [1; -25] (3 * n + 1)) 0)
                  (S r)) as Hsc. qred_hyp Hsc Esc. rewrite Esc.
    pose proof (nth_pmul_cauchy (zlist_to_Q q_rev) (ppow [1; -25] (3 * n + 1)) r) as Hcr.
    qred_hyp Hcr Ecr. rewrite <- Ecr.
    assert (Hrlt : zzId (r <? 2 * n)%nat true) by (apply zzId_from_eq; apply Nat.ltb_lt; unfold r; lia).
    rewrite Elp in Hdq.
    pose proof (Hdq r Hrlt) as Hdqr. fold q_rev in Hdqr. qred_hyp Hdqr Edqr.
    pose proof (Hpq2 r Hrlt) as Hpq2r. qred_hyp Hpq2r Epq2r.
    rewrite Edqr, Epq2r.
    assert (Hsgn_mul : nth r (pmul (zlist_to_Q [sgn]) (ppow Q2_poly (2 * n))) 0 ==
                       inject_Z sgn * nth r (ppow Q2_poly (2 * n)) 0).
    { unfold zlist_to_Q; cbn [map pmul].
      pose proof (nth_padd_Q (pscal (ppow Q2_poly (2 * n)) (inject_Z sgn)) [0] r) as A0.
      qred_hyp A0 EA0.
      pose proof (nth_pscal_Q (ppow Q2_poly (2 * n)) (inject_Z sgn) r) as S0.
      qred_hyp S0 ES0.
      rewrite EA0, ES0. destruct r as [| [| r']]; cbn [nth]; ring. }
    rewrite Hsgn_mul.
    assert (Hsgn5 : qpow (-1) (3 * n + 1) * inject_Z sgn == 5).
    { assert (Hm1 : forall m, qpow (-1) m == if Nat.even m then 1 else -1).
      { clear. induction m as [| m' IHm]; cbn [qpow].
        - reflexivity.
        - rewrite IHm, Nat.even_succ, <- Nat.negb_even.
          destruct (Nat.even m'); simpl; ring. }
      rewrite Hm1. unfold sgn. destruct (Nat.even (3 * n + 1)); vm_compute; reflexivity. }
    setoid_replace (qpow (-1) (3 * n + 1) * (inject_Z sgn * nth r (ppow Q2_poly (2 * n)) 0) + 0 + 0)
      with ((qpow (-1) (3 * n + 1) * inject_Z sgn) * nth r (ppow Q2_poly (2 * n)) 0) by ring.
    rewrite Hsgn5. reflexivity.
Defined.

(* Soundness of pdiv_go / pdivmod and uniqueness of Euclidean polynomial quotient. *)
Lemma nth_psub_align : forall p q i,
  zzId (i <? length p)%nat true ->
  zzId (Qred (nth i (psub_align p q) 0)) (Qred (nth i p 0 - nth i q 0)).
Proof.
  induction p as [| x p' IH]; intros q i Hi.
  - zz_contra Hi.
  - destruct q as [| y q']; cbn [psub_align].
    + destruct i; cbn [nth]; qred_goal; ring.
    + destruct i as [| i']; cbn [nth]; [exact zzIdR |].
      apply IH. simpl in Hi. exact Hi.
Defined.

Lemma length_psub_align : forall p q, zzId (length (psub_align p q)) (length p).
Proof.
  induction p as [| x p' IH]; intros q; cbn [psub_align length]; [exact zzIdR |].
  destruct q as [| y q']; cbn [length]; [exact zzIdR |].
  specialize (IH q'). zz_eq IH E. apply zzId_from_eq. f_equal. exact E.
Defined.

Lemma nth_pdroplast : forall p i,
  zzId (i <? Nat.pred (length p))%nat true ->
  zzId (nth i (pdroplast p) 0) (nth i p 0).
Proof.
  intros p i Hi. zz_eq Hi Ei. apply Nat.ltb_lt in Ei.
  apply zzId_from_eq. unfold pdroplast.
  destruct (rev p) as [| h t] eqn:Hrev.
  - assert (Hl : length (rev p) = 0%nat) by (rewrite Hrev; reflexivity).
    rewrite length_rev in Hl. lia.
  - assert (Hl : length t = Nat.pred (length p)).
    { assert (E : length (rev p) = S (length t)) by (rewrite Hrev; reflexivity).
      rewrite length_rev in E. lia. }
    assert (Ep : p = rev t ++ [h]).
    { rewrite <- rev_involutive at 1. rewrite Hrev. reflexivity. }
    rewrite Ep. rewrite app_nth1 by (rewrite length_rev; lia). reflexivity.
Defined.

Lemma length_pdroplast : forall p,
  zzId (length (pdroplast p)) (Nat.pred (length p)).
Proof.
  intros p. apply zzId_from_eq. unfold pdroplast.
  rewrite length_rev, length_tl, length_rev. lia.
Defined.

Lemma plast_eq_nth : forall p,
  zzId (1 <=? length p)%nat true ->
  zzId (plast p) (nth (Nat.pred (length p)) p 0).
Proof.
  intros p Hp. zz_eq Hp Ep. apply Nat.leb_le in Ep.
  apply zzId_from_eq. unfold plast.
  destruct (rev p) as [| h t] eqn:Hrev.
  - assert (Hl : length (rev p) = 0%nat) by (rewrite Hrev; reflexivity).
    rewrite length_rev in Hl. lia.
  - assert (E0 : nth 0 (rev p) 0 = h) by (rewrite Hrev; reflexivity).
    rewrite rev_nth in E0 by lia.
    replace (length p - 1)%nat with (Nat.pred (length p)) in E0 by lia.
    symmetry. exact E0.
Defined.

Lemma nth_repeat0_app : forall s p i,
  zzId (nth i (repeat 0 s ++ p) 0)
       (if (s <=? i)%nat then nth (i - s)%nat p 0 else 0).
Proof.
  induction s as [| s' IH]; intros p i; cbn [repeat app].
  - rewrite Nat.sub_0_r. exact zzIdR.
  - destruct i as [| i']; cbn [nth Nat.leb]; [exact zzIdR | exact (IH p i')].
Defined.

Lemma pdiv_go_spec : forall den dd k rem,
  zzId (1 <=? length den)%nat true ->
  zzId (Qeq_bool dd 0) false ->
  zzId (Qred (plast den)) (Qred dd) ->
  zzId (length rem <? length den + k)%nat true ->
  peqT rem (padd (pmul (rev (fst (pdiv_go den dd k rem))) den) (snd (pdiv_go den dd k rem))) *
  zzId (length (snd (pdiv_go den dd k rem)) <? length den)%nat true *
  zzId (length (fst (pdiv_go den dd k rem)))
       (if (length den <=? length rem)%nat then S (length rem - length den) else 0%nat).
Proof.
  intros den dd k. induction k as [| k' IH]; intros rem Hdl Hnz Hdd Hk.
  - cbn [pdiv_go fst snd]. assert (Hlt : (length rem < length den)%nat).
    { zz_eq Hk Ek. apply Nat.ltb_lt in Ek. lia. }
    split; [split |].
    + apply peqT_sym. eapply peqT_trans; [apply padd_compat; [apply pmul_0_l | apply peqT_refl] |].
      apply peqT_refl.
    + apply zzId_from_eq. apply Nat.ltb_lt. exact Hlt.
    + apply zzId_from_eq. replace (length den <=? length rem)%nat with false
        by (symmetry; apply Nat.leb_gt; lia). reflexivity.
  - cbn [pdiv_go].
    destruct (Nat.leb_spec0 (length den) (length rem)) as [Hle | Hlt].
    + set (s := (length rem - length den)%nat).
      set (c := (nth (Nat.pred (length rem)) rem 0 / dd)%Q).
      set (sub := psub_align rem (repeat 0 s ++ pscal den c)).
      set (rem' := pdroplast sub).
      assert (Hls : length sub = length rem)
        by (pose proof (length_psub_align rem (repeat 0 s ++ pscal den c)) as H; zz_eq H E; exact E).
      assert (Hlr' : length rem' = Nat.pred (length rem))
        by (pose proof (length_pdroplast sub) as H; zz_eq H E; rewrite Hls in E; exact E).
      assert (Hk' : zzId (length rem' <? length den + k')%nat true).
      { apply zzId_from_eq. apply Nat.ltb_lt.
        zz_eq Hk Ek. apply Nat.ltb_lt in Ek. zz_eq Hdl Edl. apply Nat.leb_le in Edl. lia. }
      specialize (IH rem' Hdl Hnz Hdd Hk').
      destruct (pdiv_go den dd k' rem') as [qs r].
      cbn [fst snd] in IH |- *.
      destruct IH as [[Hpeq Hrl] Hql].
      assert (Elqs : length qs = s).
      { zz_eq Hql Eql. zz_eq Hdl Edl. apply Nat.leb_le in Edl.
        destruct (Nat.leb_spec0 (length den) (length rem')); unfold s; lia. }
      split; [split |].
      * assert (Hrem'_eq : peqT rem' sub).
        { intros i.
          destruct (Nat.ltb_spec0 i (Nat.pred (length sub))) as [Hit | Hge].
          - pose proof (nth_pdroplast sub i (zzId_from_eq (proj2 (Nat.ltb_lt _ _) Hit))) as Hn.
            zz_eq Hn En. unfold rem'. rewrite En. exact zzIdR.
          - qred_goal.
            rewrite nth_overflow with (l := rem') by (rewrite Hlr', Hls in *; lia).
            destruct (Nat.eq_dec i (Nat.pred (length rem))) as [Heq | Hne].
            + subst i.
              assert (Hilt : zzId (Nat.pred (length rem) <? length rem)%nat true)
                by (apply zzId_from_eq; apply Nat.ltb_lt; zz_eq Hdl Edl; apply Nat.leb_le in Edl; lia).
              pose proof (nth_psub_align rem (repeat 0 s ++ pscal den c) (Nat.pred (length rem)) Hilt) as Hsa.
              qred_hyp Hsa Esa. unfold sub. rewrite Esa.
              pose proof (nth_repeat0_app s (pscal den c) (Nat.pred (length rem))) as Hra.
              zz_eq Hra Era. rewrite Era.
              zz_eq Hdl Edl. apply Nat.leb_le in Edl.
              replace (s <=? Nat.pred (length rem))%nat with true
                by (symmetry; apply Nat.leb_le; unfold s; lia).
              pose proof (nth_pscal_Q den c (Nat.pred (length rem) - s)) as Hsc.
              qred_hyp Hsc Esc. rewrite Esc.
              replace (Nat.pred (length rem) - s)%nat with (Nat.pred (length den)) by (unfold s; lia).
              pose proof (plast_eq_nth den Hdl) as Hpl. zz_eq Hpl Epl.
              rewrite <- Epl. qred_hyp Hdd Edd. rewrite Edd.
              assert (Hdnz : ~ dd == 0).
              { intro Hz. apply Qeq_eq_bool in Hz. zz_eq Hnz Ef. rewrite Hz in Ef. discriminate. }
              unfold c. field. exact Hdnz.
            + rewrite nth_overflow with (l := sub) by (rewrite Hls in *; lia). reflexivity. }
        assert (Hsub_eq : peqT rem (padd sub (repeat 0 s ++ pscal den c))).
        { intros i.
          pose proof (nth_padd_Q sub (repeat 0 s ++ pscal den c) i) as Ha. qred_hyp Ha Ea.
          qred_goal. rewrite Ea.
          destruct (Nat.ltb_spec0 i (length rem)) as [Hit | Hge].
          - pose proof (nth_psub_align rem (repeat 0 s ++ pscal den c) i
                          (zzId_from_eq (proj2 (Nat.ltb_lt _ _) Hit))) as Hsa.
            qred_hyp Hsa Esa. unfold sub. rewrite Esa. ring.
          - rewrite nth_overflow with (l := rem) by lia.
            rewrite nth_overflow with (l := sub) by (rewrite Hls; lia).
            rewrite nth_overflow with (l := repeat 0 s ++ pscal den c)
              by (rewrite length_app, repeat_length; unfold pscal; rewrite length_map; unfold s; lia).
            ring. }
        assert (Hrev_c : peqT (pmul (rev (c :: qs)) den)
                              (padd (pmul (rev qs) den) (repeat 0 s ++ pscal den c))).
        { assert (Happ : peqT (rev (c :: qs)) (padd (rev qs) (repeat 0 s ++ [c]))).
          { intros i. cbn [rev].
            pose proof (nth_padd_Q (rev qs) (repeat 0 s ++ [c]) i) as Ha. qred_hyp Ha Ea.
            pose proof (nth_repeat0_app s [c] i) as Hr. zz_eq Hr Er.
            qred_goal. rewrite Ea, Er.
            destruct (Nat.lt_ge_cases i (length (rev qs))) as [H1 | H2].
            - rewrite app_nth1 by exact H1.
              rewrite length_rev, Elqs in H1.
              replace (s <=? i)%nat with false by (symmetry; apply Nat.leb_gt; lia). ring.
            - rewrite app_nth2 by exact H2.
              rewrite nth_overflow with (l := rev qs) by exact H2.
              rewrite length_rev, Elqs in H2.
              replace (s <=? i)%nat with true by (symmetry; apply Nat.leb_le; lia).
              rewrite length_rev, Elqs. ring. }
          eapply peqT_trans; [apply pmul_compat_l; exact Happ |].
          eapply peqT_trans; [apply pmul_padd_l |].
          apply padd_compat; [apply peqT_refl |].
          assert (Hshift_c : forall m, peqT (pmul (repeat 0 m ++ [c]) den) (repeat 0 m ++ pscal den c)).
          { clear. induction m as [| m' IHm]; cbn [repeat app].
            - eapply peqT_trans; [apply pmul_cons_l |].
              eapply peqT_trans; [apply padd_compat; [apply peqT_refl | apply peqT_cons; [exact zzIdR | apply pmul_0_l]] |].
              apply padd_0_r.
            - eapply peqT_trans; [apply pmul_0cons_l |].
              apply peqT_cons; [exact zzIdR | exact IHm]. }
          exact (Hshift_c s). }
        eapply peqT_trans; [exact Hsub_eq |].
        eapply peqT_trans; [apply padd_compat; [apply peqT_sym; exact Hrem'_eq | apply peqT_refl] |].
        eapply peqT_trans; [apply padd_compat; [exact Hpeq | apply peqT_refl] |].
        eapply peqT_trans; [apply padd_comm |].
        eapply peqT_trans; [apply peqT_sym; apply padd_assoc |].
        apply padd_compat; [| apply peqT_refl].
        eapply peqT_trans; [apply padd_comm | apply peqT_sym; exact Hrev_c].
      * exact Hrl.
      * cbn [length]. apply zzId_from_eq. rewrite Elqs. unfold s. lia.
    + cbn [fst snd]. split; [split |].
      * apply peqT_sym. eapply peqT_trans; [apply padd_compat; [apply pmul_0_l | apply peqT_refl] |].
        apply peqT_refl.
      * apply zzId_from_eq. apply Nat.ltb_lt. lia.
      * exact zzIdR.
Defined.

(* Uniqueness of polynomial quotient when divisor has exact degree d. *)
Lemma peq_div_unique : forall den d q1 q2,
  zzId (Qeq_bool (nth d den 0) 0) false ->
  (forall i, zzId (d <? i)%nat true -> zzId (Qred (nth i den 0)) (Qred 0)) ->
  (forall i, zzId (d <=? i)%nat true ->
     zzId (Qred (nth i (pmul q1 den) 0)) (Qred (nth i (pmul q2 den) 0))) ->
  peqT q1 q2.
Proof.
  intros den d q1 q2 Hnz Htop Heq.
  assert (Hdnz : ~ nth d den 0 == 0).
  { intro Hz. apply Qeq_eq_bool in Hz. zz_eq Hnz Ef. rewrite Hz in Ef. discriminate. }
  set (M := Nat.max (length q1) (length q2)).
  assert (Hdown : forall m j, (M - m <= j)%nat -> nth j q1 0 == nth j q2 0).
  { induction m as [| m' IH]; intros j Hj.
    - rewrite !nth_overflow by (unfold M in *; lia). reflexivity.
    - destruct (Nat.le_gt_cases (M - m') j) as [Hge | Hlt]; [apply IH; exact Hge |].
      assert (Hjd : zzId (d <=? j + d)%nat true) by (apply zzId_from_eq; apply Nat.leb_le; lia).
      pose proof (Heq (j + d)%nat Hjd) as Hmul. qred_hyp Hmul Emul.
      pose proof (nth_pmul_cauchy q1 den (j + d)) as C1. qred_hyp C1 EC1.
      pose proof (nth_pmul_cauchy q2 den (j + d)) as C2. qred_hyp C2 EC2.
      rewrite EC1, EC2 in Emul.
      replace (S (j + d))%nat with (j + S d)%nat in Emul by lia.
      pose proof (zz_sumf_split (fun t => nth t q1 0 * nth (j + d - t) den 0) j (S d)) as S1.
      qred_hyp S1 ES1.
      pose proof (zz_sumf_split (fun t => nth t q2 0 * nth (j + d - t) den 0) j (S d)) as S2.
      qred_hyp S2 ES2.
      rewrite ES1, ES2 in Emul.
      assert (Hz1 : zzId (Qred (zz_sumf (fun t => nth t q1 0 * nth (j + d - t) den 0) j)) (Qred 0)).
      { apply zz_sumf_0. intros t Ht. zz_eq Ht Et. apply Nat.ltb_lt in Et.
        assert (Hgt : zzId (d <? j + d - t)%nat true) by (apply zzId_from_eq; apply Nat.ltb_lt; lia).
        pose proof (Htop (j + d - t)%nat Hgt) as H0. qred_hyp H0 E0.
        qred_goal. rewrite E0. ring. }
      assert (Hz2 : zzId (Qred (zz_sumf (fun t => nth t q2 0 * nth (j + d - t) den 0) j)) (Qred 0)).
      { apply zz_sumf_0. intros t Ht. zz_eq Ht Et. apply Nat.ltb_lt in Et.
        assert (Hgt : zzId (d <? j + d - t)%nat true) by (apply zzId_from_eq; apply Nat.ltb_lt; lia).
        pose proof (Htop (j + d - t)%nat Hgt) as H0. qred_hyp H0 E0.
        qred_goal. rewrite E0. ring. }
      qred_hyp Hz1 Ez1. qred_hyp Hz2 Ez2.
      pose proof (zz_sumf_shift (fun k => nth (j + k) q1 0 * nth (j + d - (j + k)) den 0) d) as Sh1.
      qred_hyp Sh1 Esh1.
      pose proof (zz_sumf_shift (fun k => nth (j + k) q2 0 * nth (j + d - (j + k)) den 0) d) as Sh2.
      qred_hyp Sh2 Esh2.
      assert (Htail : zzId (Qred (zz_sumf (fun k => nth (j + S k) q1 0 * nth (j + d - (j + S k)) den 0) d))
                           (Qred (zz_sumf (fun k => nth (j + S k) q2 0 * nth (j + d - (j + S k)) den 0) d))).
      { apply zz_sumf_ext. intros k _. qred_goal. rewrite (IH (j + S k)%nat ltac:(lia)). reflexivity. }
      qred_hyp Htail Etail.
      rewrite Ez1, Ez2, Esh1, Esh2, Etail in Emul.
      replace (j + 0)%nat with j in Emul by lia.
      replace (j + d - j)%nat with d in Emul by lia.
      assert (Eprod : nth j q1 0 * nth d den 0 == nth j q2 0 * nth d den 0).
      { set (T := zz_sumf (fun k => nth (j + S k) q2 0 * nth (j + d - (j + S k)) den 0) d) in *.
        setoid_replace (nth j q1 0 * nth d den 0) with ((0 + (nth j q1 0 * nth d den 0 + T)) - T) by ring.
        rewrite Emul. ring. }
      setoid_replace (nth j q1 0) with (nth j q1 0 * nth d den 0 / nth d den 0) by (field; exact Hdnz).
      rewrite Eprod. field. exact Hdnz. }
  intros i. qred_goal. apply (Hdown M i). lia.
Defined.

(* Exact length and leading coefficient of planb4_g1_dp n = ppow zz2_pD (3*n + 1). *)
Lemma dp_len_lead : forall m,
  zzId (length (ppow zz2_pD m)) (2 * m + 1)%nat *
  zzId (Qred (nth (2 * m) (ppow zz2_pD m) 0)) (Qred (qpow (-1) m)).
Proof.
  assert (Hlen_padd : forall a b, length (padd a b) = Nat.max (length a) (length b)).
  { induction a as [| x a' IHa]; intros b; simpl; [reflexivity |].
    destruct b as [| y b']; simpl; [lia | rewrite IHa; lia]. }
  assert (Hlen_pmul_d : forall p, (1 <= length p)%nat ->
            length (pmul p zz2_pD) = (length p + 2)%nat).
  { induction p as [| x p' IHp]; intros Hp; cbn [pmul length] in *; [lia |].
    rewrite Hlen_padd. unfold pscal; rewrite length_map. cbn [length].
    change (length zz2_pD) with 3%nat.
    destruct p' as [| y p'']; [reflexivity |].
    rewrite IHp by (cbn [length]; lia). cbn [length]. lia. }
  induction m as [| m' IH]; cbn [ppow]; split.
  - exact zzIdR.
  - exact zzIdR.
  - destruct IH as [Hl _]. zz_eq Hl El. apply zzId_from_eq.
    rewrite Hlen_pmul_d by lia. lia.
  - destruct IH as [Hl Hlead]. zz_eq Hl El. qred_hyp Hlead Elead.
    pose proof (nth_pmul_quad (ppow zz2_pD m') 25 0 (-1) (2 * S m')) as Hq.
    change (pmul (ppow zz2_pD m') zz2_pD) with (pmul (ppow zz2_pD m') [25; 0; -1]).
    qred_hyp Hq Eq0. qred_goal. rewrite Eq0.
    replace (2 * S m')%nat with (S (S (2 * m')))%nat by lia.
    rewrite nth_overflow with (l := ppow zz2_pD m') (n := S (S (2 * m'))) by lia.
    rewrite nth_overflow with (l := ppow zz2_pD m') (n := S (2 * m')) by lia.
    rewrite Elead. cbn [qpow]. ring.
Defined.

Lemma qpow_m1_nz : forall m, zzId (Qeq_bool (qpow (-1) m) 0) false.
Proof.
  intros m. apply zzId_from_eq.
  destruct (Qeq_bool (qpow (-1) m) 0) eqn:Hb; [| reflexivity].
  exfalso. apply Qeq_bool_eq in Hb.
  induction m as [| m' IH]; cbn [qpow] in Hb; [discriminate |].
  destruct (Qmult_integral _ _ Hb) as [Hm | Hr]; [discriminate | exact (IH Hr)].
Defined.

(* Main theorem of Section 3: planb4_g1_pq n == fast_pq n for all n >= 1. *)
Lemma fast_pq_eq : forall n,
  zzId (1 <=? n)%nat true -> peqT (planb4_g1_pq n) (fast_pq n).
Proof.
  intros n Hn.
  assert (En : (1 <= n)%nat) by (apply Nat.leb_le; zz_eq Hn En0; exact En0).
  unfold planb4_g1_pq, pdivmod.
  set (num := planb4_g1_np n).
  set (den := planb4_g1_dp n).
  pose proof (dp_len_lead (3 * n + 1)) as [Hdl Hlead].
  change (ppow zz2_pD (3 * n + 1)) with den in Hdl, Hlead.
  zz_eq Hdl Edl. qred_hyp Hlead Elead.
  assert (Hdl1 : zzId (1 <=? length den)%nat true) by (apply zzId_from_eq; apply Nat.leb_le; lia).
  pose proof (plast_eq_nth den Hdl1) as Hpl. zz_eq Hpl Epl.
  assert (Hplast : plast den == qpow (-1) (3 * n + 1)).
  { rewrite Epl. replace (Nat.pred (length den)) with (2 * (3 * n + 1))%nat by lia. exact Elead. }
  assert (Hpnz : zzId (Qeq_bool (plast den) 0) false).
  { apply zzId_from_eq. destruct (Qeq_bool (plast den) 0) eqn:Hb; [| reflexivity].
    exfalso. apply Qeq_bool_eq in Hb.
    assert (Hz : qpow (-1) (3 * n + 1) == 0) by (rewrite <- Hplast; exact Hb).
    apply Qeq_eq_bool in Hz.
    pose proof (qpow_m1_nz (3 * n + 1)) as Hq. zz_eq Hq Ef. rewrite Hz in Ef. discriminate. }
  assert (Hkl : zzId (length num <? length den + S (length num - length den))%nat true)
    by (apply zzId_from_eq; apply Nat.ltb_lt; lia).
  pose proof (pdiv_go_spec den (plast den) (S (length num - length den)) num Hdl1 Hpnz zzIdR Hkl) as Hdiv.
  destruct (pdiv_go den (plast den) (S (length num - length den)) num) as [qs r].
  cbn [fst snd] in Hdiv |- *.
  destruct Hdiv as [[Hnum_eq Hrl] _].
  eapply peqT_trans; [apply ptrim_peqT |].
  apply peq_div_unique with (den := den) (d := (6 * n + 2)%nat).
  - apply zzId_from_eq. destruct (Qeq_bool (nth (6 * n + 2) den 0) 0) eqn:Hb; [| reflexivity].
    exfalso. apply Qeq_bool_eq in Hb.
    replace (6 * n + 2)%nat with (2 * (3 * n + 1))%nat in Hb by lia.
    assert (Hz : qpow (-1) (3 * n + 1) == 0) by (rewrite <- Elead; exact Hb).
    apply Qeq_eq_bool in Hz.
    pose proof (qpow_m1_nz (3 * n + 1)) as Hq. zz_eq Hq Ef. rewrite Hz in Ef. discriminate.
  - intros i Hi. zz_eq Hi Ei. apply Nat.ltb_lt in Ei.
    rewrite nth_overflow by lia. exact zzIdR.
  - intros i Hi. zz_eq Hi Ei. apply Nat.leb_le in Ei.
    assert (H1 : nth i (pmul (rev qs) den) 0 == nth i num 0).
    { specialize (Hnum_eq i). qred_hyp Hnum_eq Enum.
      pose proof (nth_padd_Q (pmul (rev qs) den) r i) as Ha. qred_hyp Ha Ea.
      zz_eq Hrl Erl. apply Nat.ltb_lt in Erl.
      rewrite nth_overflow with (l := r) in Ea by lia.
      rewrite Enum, Ea. ring. }
    assert (Hden_s2 : peqT den (stretch2 (ppow [25; -1] (3 * n + 1)))).
    { unfold den, planb4_g1_dp. apply peqT_sym.
      eapply peqT_trans; [apply stretch2_ppow | apply ppow_compat].
      intros j. destruct j as [|[|[|[|j']]]]; try (vm_compute; exact zzIdR);
        unfold zz2_pD; cbn [stretch2 nth]; destruct j'; exact zzIdR. }
    assert (Hnum_s2 : peqT num (stretch2 (pscal (pmul (ppow [0; 1] n) (ppow [25; 6; 1] (2 * n))) 5))).
    { unfold num, planb4_g1_np.
      eapply peqT_trans; [| apply peqT_sym; apply stretch2_pscal].
      apply pscal_compat; [| exact zzIdR].
      assert (HpQ : peqT zz2_pQ (pmul [0; 1] (stretch2 [25; 6; 1]))).
      { intros j. destruct j as [|[|[|[|[|[|[|j']]]]]]];
          try (vm_compute; exact zzIdR);
          unfold zz2_pQ; cbn [stretch2 pmul padd pscal map nth];
          destruct j'; exact zzIdR. }
      eapply peqT_trans; [apply ppow_compat; exact HpQ |].
      eapply peqT_trans; [apply ppow_pmul |].
      eapply peqT_trans; [apply pmul_compat; [| apply peqT_sym; apply stretch2_ppow] |].
      - assert (Hx2 : peqT (ppow [0; 1] (2 * n)) (stretch2 (ppow [0; 1] n))).
        { clear. induction n as [| n' IHn].
          - cbn [Nat.mul ppow stretch2]. intros j. destruct j as [|[|j']]; try destruct j'; exact zzIdR.
          - replace (2 * S n')%nat with (2 * n' + 2)%nat by lia.
            eapply peqT_trans; [apply ppow_add |].
            eapply peqT_trans; [apply pmul_compat_l; exact IHn |].
            eapply peqT_trans; [apply pmul_compat_r with (q2 := stretch2 [0; 1]) |].
            + intros j. destruct j as [|[|[|[|j']]]]; try (vm_compute; exact zzIdR);
                cbn [ppow stretch2 pmul padd pscal map nth]; destruct j'; exact zzIdR.
            + apply peqT_sym. cbn [ppow]. apply stretch2_pmul. }
        exact Hx2.
      - apply peqT_sym. apply stretch2_pmul. }
    unfold fast_pq.
    set (sgn := if Nat.even (3 * n + 1) then 5%Z else (-5)%Z).
    set (q_rev := div_1m25t_pow (3 * n + 1) (pow_Q2 (2 * n) (2 * n) [sgn])).
    assert (Hfpq_s2 : peqT (stretch2_Z (rev q_rev)) (stretch2 (zlist_to_Q (rev q_rev))))
      by apply stretch2_Z_eq.
    assert (Hprod_s2 : peqT (pmul (stretch2_Z (rev q_rev)) den)
                            (stretch2 (pmul (zlist_to_Q (rev q_rev)) (ppow [25; -1] (3 * n + 1))))).
    { eapply peqT_trans; [apply pmul_compat; [exact Hfpq_s2 | exact Hden_s2] |].
      apply peqT_sym. apply stretch2_pmul. }
    specialize (Hprod_s2 i). qred_hyp Hprod_s2 Eprod.
    specialize (Hnum_s2 i). qred_hyp Hnum_s2 Enum2.
    qred_goal. rewrite H1, Enum2, Eprod.
    destruct (Nat.even i) eqn:Hev.
    + assert (Eie : i = (2 * Nat.div2 i)%nat).
      { apply Nat.even_spec in Hev. destruct Hev as [k Hk].
        rewrite Hk, Nat.div2_double. reflexivity. }
      rewrite Eie.
      pose proof (nth_stretch2_even (pscal (pmul (ppow [0; 1] n) (ppow [25; 6; 1] (2 * n))) 5) (Nat.div2 i)) as E1.
      zz_eq E1 Ee1.
      pose proof (nth_stretch2_even (pmul (zlist_to_Q (rev q_rev)) (ppow [25; -1] (3 * n + 1))) (Nat.div2 i)) as E2.
      zz_eq E2 Ee2.
      rewrite Ee1, Ee2.
      assert (Hge : zzId (3 * n + 1 <=? Nat.div2 i)%nat true)
        by (apply zzId_from_eq; apply Nat.leb_le; lia).
      pose proof (fast_pq_y_top_match n (Nat.div2 i) Hn Hge) as Htm.
      cbv zeta in Htm. fold sgn in Htm. fold q_rev in Htm.
      qred_hyp Htm Etm. symmetry. exact Etm.
    + assert (Eio : i = (2 * Nat.div2 i + 1)%nat).
      { assert (Ho : Nat.odd i = true) by (rewrite <- Nat.negb_even, Hev; reflexivity).
        apply Nat.odd_spec in Ho. destruct Ho as [k Hk].
        rewrite Hk. replace (2 * k + 1)%nat with (S (2 * k))%nat by lia.
        rewrite Nat.div2_succ_double. lia. }
      rewrite Eio.
      pose proof (nth_stretch2_odd (pscal (pmul (ppow [0; 1] n) (ppow [25; 6; 1] (2 * n))) 5) (Nat.div2 i)) as E1.
      zz_eq E1 Eo1.
      pose proof (nth_stretch2_odd (pmul (zlist_to_Q (rev q_rev)) (ppow [25; -1] (3 * n + 1))) (Nat.div2 i)) as E2.
      zz_eq E2 Eo2.
      rewrite Eo1, Eo2. reflexivity.
Defined.

(* ===================================================================== *)
(* Section 4. Fast finite-sum equivalence and full assembly bridge.      *)
(* ===================================================================== *)

Lemma gz_mul_comm : forall z w : gz, zzId (gz_mul z w) (gz_mul w z).
Proof.
  intros [a b] [c d]. apply zzId_from_eq. unfold gz_mul; cbn [gre gim].
  f_equal; ring.
Defined.

Lemma gz_mul_assoc : forall x y z : gz,
  zzId (gz_mul (gz_mul x y) z) (gz_mul x (gz_mul y z)).
Proof.
  intros [a b] [c d] [e f]. apply zzId_from_eq. unfold gz_mul; cbn [gre gim].
  f_equal; ring.
Defined.

Lemma gz_mul_1_l : forall z : gz, zzId (gz_mul (mkz 1 0) z) z.
Proof.
  intros [a b]. apply zzId_from_eq. unfold gz_mul; cbn [gre gim].
  f_equal; ring.
Defined.

Lemma gnorm_mul : forall z w : gz,
  zzId (gnorm (gz_mul z w)) (gnorm z * gnorm w)%Z.
Proof.
  intros [a b] [c d]. apply zzId_from_eq. unfold gnorm, gz_mul; cbn [gre gim].
  ring.
Defined.

Lemma gz_pow_shift : forall pw e k,
  zzId (gz_mul (gz_mul pw e) (gz_pow e k)) (gz_mul pw (gz_pow e (S k))).
Proof.
  intros pw e k. apply zzId_from_eq.
  pose proof (gz_mul_assoc pw e (gz_pow e k)) as Ha. zz_eq Ha Ea. rewrite Ea.
  f_equal. cbn [gz_pow].
  pose proof (gz_mul_comm e (gz_pow e k)) as Hc. zz_eq Hc Ec. exact Ec.
Defined.

Lemma zz_phat_compat : forall p q,
  peqT p q -> zzId (Qred (zz_phat p)) (Qred (zz_phat q)).
Proof.
  intros p q Hpq. unfold zz_phat.
  set (M := Nat.max (length p) (length q)).
  assert (Hpad : forall r, (length r <= M)%nat ->
    zzId (Qred (zz_sumf (fun k => nth k r 0 * (gim (gz_pow (mkz (-1) 2) (S k)) # 1)
                                  / (Z.of_nat (S k) # 1)) (length r)))
         (Qred (zz_sumf (fun k => nth k r 0 * (gim (gz_pow (mkz (-1) 2) (S k)) # 1)
                                  / (Z.of_nat (S k) # 1)) M))).
  { intros r Hr.
    replace M with (length r + (M - length r))%nat by lia.
    pose proof (zz_sumf_split (fun k => nth k r 0 * (gim (gz_pow (mkz (-1) 2) (S k)) # 1)
                                        / (Z.of_nat (S k) # 1))
                              (length r) (M - length r)) as Hs. qred_hyp Hs Es.
    assert (Hz : zzId (Qred (zz_sumf (fun k => nth (length r + k) r 0 *
                                               (gim (gz_pow (mkz (-1) 2) (S (length r + k))) # 1)
                                               / (Z.of_nat (S (length r + k)) # 1))
                                     (M - length r))) (Qred 0)).
    { apply zz_sumf_0. intros k _. qred_goal.
      rewrite nth_overflow by lia.
      assert (Hnz : ~ (Z.of_nat (S (length r + k)) # 1) == 0).
      { intro H0. unfold Qeq in H0; cbn [Qnum Qden] in H0. lia. }
      field. exact Hnz. }
    qred_hyp Hz Ez. qred_goal. rewrite Es, Ez. ring. }
  pose proof (Hpad p ltac:(unfold M; lia)) as Hp. qred_hyp Hp Ep.
  pose proof (Hpad q ltac:(unfold M; lia)) as Hq. qred_hyp Hq Eq0.
  assert (Hm : zzId (Qred (zz_sumf (fun k => nth k p 0 * (gim (gz_pow (mkz (-1) 2) (S k)) # 1)
                                             / (Z.of_nat (S k) # 1)) M))
                    (Qred (zz_sumf (fun k => nth k q 0 * (gim (gz_pow (mkz (-1) 2) (S k)) # 1)
                                             / (Z.of_nat (S k) # 1)) M))).
  { apply zz_sumf_ext. intros k _. specialize (Hpq k). qred_hyp Hpq Ek.
    qred_goal. rewrite Ek. reflexivity. }
  qred_hyp Hm Em. qred_goal. rewrite Ep, Eq0, Em. reflexivity.
Defined.

Lemma fast_phat_go_spec : forall p j0 pw acc,
  zzId (Qred (fast_phat_go p (S j0) pw acc))
       (Qred (acc + zz_sumf (fun k => nth k p 0 *
                                      (gim (gz_mul pw (gz_pow (mkz (-1) 2) (S k))) # 1)
                                      / (Z.of_nat (S (j0 + k)) # 1)) (length p))).
Proof.
  induction p as [| c t IH]; intros j0 pw acc; cbn [fast_phat_go length zz_sumf].
  - qred_goal. ring.
  - set (pw' := gz_mul pw (mkz (-1) 2)).
    set (term := c * (gim pw' # 1) / (Z.of_nat (S j0) # 1)).
    specialize (IH (S j0) pw' (Qred (acc + term))). qred_hyp IH Eih.
    pose proof (zz_sumf_shift
                  (fun k => nth k (c :: t) 0 *
                            (gim (gz_mul pw (gz_pow (mkz (-1) 2) (S k))) # 1)
                            / (Z.of_nat (S (j0 + k)) # 1)) (length t)) as Hs.
    qred_hyp Hs Es.
    assert (Htail : zzId (Qred (zz_sumf (fun k => nth k t 0 *
                                                  (gim (gz_mul pw' (gz_pow (mkz (-1) 2) (S k))) # 1)
                                                  / (Z.of_nat (S (S j0 + k)) # 1)) (length t)))
                         (Qred (zz_sumf (fun k => nth (S k) (c :: t) 0 *
                                                  (gim (gz_mul pw (gz_pow (mkz (-1) 2) (S (S k)))) # 1)
                                                  / (Z.of_nat (S (j0 + S k)) # 1)) (length t)))).
    { apply zz_sumf_ext. intros k _.
      pose proof (gz_pow_shift pw (mkz (-1) 2) (S k)) as Hsh. zz_eq Hsh Esh.
      cbn [nth]. unfold pw'. rewrite Esh.
      replace (S j0 + k)%nat with (j0 + S k)%nat by lia. exact zzIdR. }
    qred_hyp Htail Etail.
    assert (Ht0 : nth 0 (c :: t) 0 * (gim (gz_mul pw (gz_pow (mkz (-1) 2) 1)) # 1)
                  / (Z.of_nat (S (j0 + 0)) # 1) == term).
    { cbn [nth]. unfold term, pw'.
      replace (gz_pow (mkz (-1) 2) 1) with (mkz (-1) 2) by reflexivity.
      rewrite Nat.add_0_r. reflexivity. }
    qred_goal. rewrite Eih, Qred_correct, Etail, Es, Ht0. ring.
Defined.

Lemma fast_phat_eq : forall p,
  zzId (Qred (fast_phat_go p 1%nat (mkz 1 0) 0)) (Qred (zz_phat p)).
Proof.
  intros p.
  pose proof (fast_phat_go_spec p 0%nat (mkz 1 0) 0) as H. qred_hyp H E.
  unfold zz_phat.
  assert (Hext : zzId (Qred (zz_sumf (fun k => nth k p 0 *
                                               (gim (gz_mul (mkz 1 0) (gz_pow (mkz (-1) 2) (S k))) # 1)
                                               / (Z.of_nat (S (0 + k)) # 1)) (length p)))
                      (Qred (zz_sumf (fun k => nth k p 0 *
                                               (gim (gz_pow (mkz (-1) 2) (S k)) # 1)
                                               / (Z.of_nat (S k) # 1)) (length p)))).
  { apply zz_sumf_ext. intros k _.
    pose proof (gz_mul_1_l (gz_pow (mkz (-1) 2) (S k))) as H1. zz_eq H1 E1.
    rewrite E1. exact zzIdR. }
  qred_hyp Hext Eext. qred_goal. change (Z.opp 1) with (-1)%Z. rewrite E, Eext. ring.
Defined.

Lemma fast_princ_go_spec : forall m cs e j0 pw nrm acc,
  zzId nrm (gnorm pw) ->
  zzId (Qred (fast_princ_go cs e (S j0) m pw nrm acc))
       (Qred (acc + zz_sumf (fun k => nth k cs 0 *
                                      ((gim (gz_mul pw (gz_pow e (S k))) # 1) /
                                       (gnorm (gz_mul pw (gz_pow e (S k))) # 1)) /
                                      (Z.of_nat (S (j0 + k)) # 1)) m)).
Proof.
  induction m as [| m' IH]; intros cs e j0 pw nrm acc Hnrm; cbn [fast_princ_go zz_sumf].
  - qred_goal. ring.
  - set (c := match cs with nil => 0 | h :: _ => h end).
    set (t := match cs with nil => nil | _ :: t' => t' end).
    set (pw' := gz_mul pw e).
    set (nrm' := (nrm * gnorm e)%Z).
    set (term := c * ((gim pw' # 1) / (nrm' # 1)) / (Z.of_nat (S j0) # 1)).
    assert (Hnrm' : zzId nrm' (gnorm pw')).
    { unfold nrm', pw'. zz_eq Hnrm En. rewrite En.
      pose proof (gnorm_mul pw e) as Hg. zz_eq Hg Eg. apply zzId_from_eq. symmetry. exact Eg. }
    specialize (IH t e (S j0) pw' nrm' (Qred (acc + term)) Hnrm'). qred_hyp IH Eih.
    pose proof (zz_sumf_shift
                  (fun k => nth k cs 0 *
                            ((gim (gz_mul pw (gz_pow e (S k))) # 1) /
                             (gnorm (gz_mul pw (gz_pow e (S k))) # 1)) /
                            (Z.of_nat (S (j0 + k)) # 1)) m') as Hs.
    qred_hyp Hs Es.
    assert (Htail : zzId (Qred (zz_sumf (fun k => nth k t 0 *
                                                  ((gim (gz_mul pw' (gz_pow e (S k))) # 1) /
                                                   (gnorm (gz_mul pw' (gz_pow e (S k))) # 1)) /
                                                  (Z.of_nat (S (S j0 + k)) # 1)) m'))
                         (Qred (zz_sumf (fun k => nth (S k) cs 0 *
                                                  ((gim (gz_mul pw (gz_pow e (S (S k)))) # 1) /
                                                   (gnorm (gz_mul pw (gz_pow e (S (S k)))) # 1)) /
                                                  (Z.of_nat (S (j0 + S k)) # 1)) m'))).
    { apply zz_sumf_ext. intros k _.
      pose proof (gz_pow_shift pw e (S k)) as Hsh. zz_eq Hsh Esh.
      assert (Et : nth k t 0 = nth (S k) cs 0) by (unfold t; destruct cs; [destruct k; reflexivity | reflexivity]).
      unfold pw'. rewrite Et, Esh.
      replace (S j0 + k)%nat with (j0 + S k)%nat by lia. exact zzIdR. }
    qred_hyp Htail Etail.
    assert (Ht0 : nth 0 cs 0 *
                  ((gim (gz_mul pw (gz_pow e 1)) # 1) / (gnorm (gz_mul pw (gz_pow e 1)) # 1)) /
                  (Z.of_nat (S (j0 + 0)) # 1) == term).
    { unfold term, c, pw'.
      pose proof (gz_mul_1_l e) as H1. zz_eq H1 E1.
      zz_eq Hnrm' En'. unfold pw' in En'.
      cbn [gz_pow]. unfold gz_one. rewrite E1, <- En', Nat.add_0_r.
      destruct cs; reflexivity. }
    qred_goal. rewrite Eih, Qred_correct, Etail, Es, Ht0. ring.
Defined.

Lemma fast_princ_eq : forall cs e m,
  zzId (Qred (fast_princ_go (tl cs) e 1%nat m (mkz 1 0) 1%Z 0))
       (Qred (zz_princ cs e m)).
Proof.
  intros cs e m.
  pose proof (fast_princ_go_spec m (tl cs) e 0%nat (mkz 1 0) 1%Z 0 zzIdR) as H.
  qred_hyp H E. unfold zz_princ.
  pose proof (zz_sumf_shift
                (fun jj => match jj with
                           | O => 0
                           | S j => nth (S j) cs 0 *
                                    ((Z.opp (fst (gz_im_neg_frac e (S j))) # 1) /
                                     (snd (gz_im_neg_frac e (S j)) # 1)) /
                                    (Z.of_nat (S j) # 1)
                           end) m) as Hs. qred_hyp Hs Es.
  assert (Hext : zzId (Qred (zz_sumf (fun k => nth k (tl cs) 0 *
                                               ((gim (gz_mul (mkz 1 0) (gz_pow e (S k))) # 1) /
                                                (gnorm (gz_mul (mkz 1 0) (gz_pow e (S k))) # 1)) /
                                               (Z.of_nat (S (0 + k)) # 1)) m))
                      (Qred (zz_sumf (fun k => nth (S k) cs 0 *
                                               ((Z.opp (fst (gz_im_neg_frac e (S k))) # 1) /
                                                (snd (gz_im_neg_frac e (S k)) # 1)) /
                                               (Z.of_nat (S k) # 1)) m))).
  { apply zz_sumf_ext. intros k _.
    pose proof (gz_mul_1_l (gz_pow e (S k))) as H1. zz_eq H1 E1.
    unfold gz_im_neg_frac; cbn [fst snd].
    rewrite E1, Z.opp_involutive.
    assert (Etl : nth k (tl cs) 0 = nth (S k) cs 0) by (destruct cs; [destruct k; reflexivity | reflexivity]).
    rewrite Etl. exact zzIdR. }
  qred_hyp Hext Eext. qred_goal. rewrite E, Eext, Es. ring.
Defined.

(* Main equivalence theorem: (planb4_abqA n, planb4_abqB n) = fast_abq_pair n for all n >= 1. *)
Theorem fast_abq_correct : forall n,
  zzId (1 <=? n)%nat true ->
  zzId (planb4_abqA n) (fst (fast_abq_pair n)) *
  zzId (planb4_abqB n) (snd (fast_abq_pair n)).
Proof.
  intros n Hn.
  pose proof (fast_poleA_eq n Hn) as HpA. zz_eq HpA EpA.
  pose proof (fast_poleB_eq n Hn) as HpB. zz_eq HpB EpB.
  pose proof (fast_pq_eq n Hn) as Hpq.
  pose proof (zz_phat_compat _ _ Hpq) as Hph1. qred_hyp Hph1 Eph1.
  pose proof (fast_phat_eq (fast_pq n)) as Hph2. qred_hyp Hph2 Eph2.
  pose proof (fast_princ_eq (fast_pole n) (mkz 4 2) (3 * n)) as Hpr4. qred_hyp Hpr4 Epr4.
  pose proof (fast_princ_eq (fast_pole n) (mkz 6 2) (3 * n)) as Hpr6. qred_hyp Hpr6 Epr6.
  unfold planb4_abqA, planb4_abqB, planb4_rs, planb4_ss, zz_linform_r, zz_linform_s, fast_abq_pair.
  cbn [fst snd].
  rewrite EpA, EpB.
  split; apply zzId_from_eq; apply Qred_complete.
  - rewrite !Qred_correct, Eph1, <- Eph2, <- Epr4, <- Epr6. ring.
  - rewrite !Qred_correct.
    assert (Eh : nth 0 (fast_pole n) 0 = hd 0 (fast_pole n)) by (destruct (fast_pole n); reflexivity).
    rewrite Eh. ring.
Defined.

(* ===================================================================== *)
(* Section 5. Shared point-wise vm_compute certificates (n = 31..36)     *)
(* and calibration anchors for groups (b) and (c).                       *)
(* ===================================================================== *)

Definition abq_pair_31 :
  zzId (fast_abq_pair 31) (inject_Z (planb3_g1_A 31), inject_Z (planb3_g1_B 31)).
Proof. vm_compute. exact zzIdR. Defined.

Definition abq_pair_32 :
  zzId (fast_abq_pair 32) (inject_Z (planb3_g1_A 32), inject_Z (planb3_g1_B 32)).
Proof. vm_compute. exact zzIdR. Defined.

Definition abq_pair_33 :
  zzId (fast_abq_pair 33) (inject_Z (planb3_g1_A 33), inject_Z (planb3_g1_B 33)).
Proof. vm_compute. exact zzIdR. Defined.

Definition abq_pair_34 :
  zzId (fast_abq_pair 34) (inject_Z (planb3_g1_A 34), inject_Z (planb3_g1_B 34)).
Proof. vm_compute. exact zzIdR. Defined.

Definition abq_pair_35 :
  zzId (fast_abq_pair 35) (inject_Z (planb3_g1_A 35), inject_Z (planb3_g1_B 35)).
Proof. vm_compute. exact zzIdR. Defined.

Definition abq_pair_36 :
  zzId (fast_abq_pair 36) (inject_Z (planb3_g1_A 36), inject_Z (planb3_g1_B 36)).
Proof. vm_compute. exact zzIdR. Defined.

(* Generic Set-carried dispatchers from a pair certificate to groups (b) and (c). *)
Definition abqA_int_of_pair (n : nat) (Hn : zzId (1 <=? n)%nat true)
  (Hp : zzId (fast_abq_pair n) (inject_Z (planb3_g1_A n), inject_Z (planb3_g1_B n))) :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA n))) (planb4_abqA n)) true.
Proof.
  pose proof (fst (fast_abq_correct n Hn)) as Hc. zz_eq Hc Ec.
  zz_eq Hp Ep.
  assert (EqA : planb4_abqA n = inject_Z (planb3_g1_A n))
    by (rewrite Ec, Ep; reflexivity).
  rewrite EqA. apply zzId_from_eq. apply Qeq_eq_bool. reflexivity.
Defined.

Definition abqB_int_of_pair (n : nat) (Hn : zzId (1 <=? n)%nat true)
  (Hp : zzId (fast_abq_pair n) (inject_Z (planb3_g1_A n), inject_Z (planb3_g1_B n))) :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB n))) (planb4_abqB n)) true.
Proof.
  pose proof (snd (fast_abq_correct n Hn)) as Hc. zz_eq Hc Ec.
  zz_eq Hp Ep.
  assert (EqB : planb4_abqB n = inject_Z (planb3_g1_B n))
    by (rewrite Ec, Ep; reflexivity).
  rewrite EqB. apply zzId_from_eq. apply Qeq_eq_bool. reflexivity.
Defined.

Definition ab_Acal_of_pair (n : nat) (Hn : zzId (1 <=? n)%nat true)
  (Hp : zzId (fast_abq_pair n) (inject_Z (planb3_g1_A n), inject_Z (planb3_g1_B n))) :
  zzId (Z.eqb (Qnum (planb4_abqA n)) (planb3_g1_A n)) true.
Proof.
  pose proof (fst (fast_abq_correct n Hn)) as Hc. zz_eq Hc Ec.
  zz_eq Hp Ep.
  assert (EqA : planb4_abqA n = inject_Z (planb3_g1_A n))
    by (rewrite Ec, Ep; reflexivity).
  rewrite EqA. apply zzId_from_eq. apply Z.eqb_refl.
Defined.

Definition ab_Bcal_of_pair (n : nat) (Hn : zzId (1 <=? n)%nat true)
  (Hp : zzId (fast_abq_pair n) (inject_Z (planb3_g1_A n), inject_Z (planb3_g1_B n))) :
  zzId (Z.eqb (Qnum (planb4_abqB n)) (planb3_g1_B n)) true.
Proof.
  pose proof (snd (fast_abq_correct n Hn)) as Hc. zz_eq Hc Ec.
  zz_eq Hp Ep.
  assert (EqB : planb4_abqB n = inject_Z (planb3_g1_B n))
    by (rewrite Ec, Ep; reflexivity).
  rewrite EqB. apply zzId_from_eq. apply Z.eqb_refl.
Defined.

(* Group (b): integer-valued rational round trip for both channels, n = 31..36. *)

Example planb4_abqA_int_31 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 31))) (planb4_abqA 31)) true.
Proof. exact (abqA_int_of_pair 31 zzIdR abq_pair_31). Defined.

Example planb4_abqB_int_31 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 31))) (planb4_abqB 31)) true.
Proof. exact (abqB_int_of_pair 31 zzIdR abq_pair_31). Defined.

Example planb4_abqA_int_32 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 32))) (planb4_abqA 32)) true.
Proof. exact (abqA_int_of_pair 32 zzIdR abq_pair_32). Defined.

Example planb4_abqB_int_32 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 32))) (planb4_abqB 32)) true.
Proof. exact (abqB_int_of_pair 32 zzIdR abq_pair_32). Defined.

Example planb4_abqA_int_33 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 33))) (planb4_abqA 33)) true.
Proof. exact (abqA_int_of_pair 33 zzIdR abq_pair_33). Defined.

Example planb4_abqB_int_33 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 33))) (planb4_abqB 33)) true.
Proof. exact (abqB_int_of_pair 33 zzIdR abq_pair_33). Defined.

Example planb4_abqA_int_34 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 34))) (planb4_abqA 34)) true.
Proof. exact (abqA_int_of_pair 34 zzIdR abq_pair_34). Defined.

Example planb4_abqB_int_34 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 34))) (planb4_abqB 34)) true.
Proof. exact (abqB_int_of_pair 34 zzIdR abq_pair_34). Defined.

Example planb4_abqA_int_35 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 35))) (planb4_abqA 35)) true.
Proof. exact (abqA_int_of_pair 35 zzIdR abq_pair_35). Defined.

Example planb4_abqB_int_35 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 35))) (planb4_abqB 35)) true.
Proof. exact (abqB_int_of_pair 35 zzIdR abq_pair_35). Defined.

Example planb4_abqA_int_36 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqA 36))) (planb4_abqA 36)) true.
Proof. exact (abqA_int_of_pair 36 zzIdR abq_pair_36). Defined.

Example planb4_abqB_int_36 :
  zzId (Qeq_bool (inject_Z (Qnum (planb4_abqB 36))) (planb4_abqB 36)) true.
Proof. exact (abqB_int_of_pair 36 zzIdR abq_pair_36). Defined.

(* Group (c): agreement of Qnum with frozen calibration tables, n = 31..36. *)

Example planb4_ab_Acal_31 :
  zzId (Z.eqb (Qnum (planb4_abqA 31)) (planb3_g1_A 31)) true.
Proof. exact (ab_Acal_of_pair 31 zzIdR abq_pair_31). Defined.

Example planb4_ab_Bcal_31 :
  zzId (Z.eqb (Qnum (planb4_abqB 31)) (planb3_g1_B 31)) true.
Proof. exact (ab_Bcal_of_pair 31 zzIdR abq_pair_31). Defined.

Example planb4_ab_Acal_32 :
  zzId (Z.eqb (Qnum (planb4_abqA 32)) (planb3_g1_A 32)) true.
Proof. exact (ab_Acal_of_pair 32 zzIdR abq_pair_32). Defined.

Example planb4_ab_Bcal_32 :
  zzId (Z.eqb (Qnum (planb4_abqB 32)) (planb3_g1_B 32)) true.
Proof. exact (ab_Bcal_of_pair 32 zzIdR abq_pair_32). Defined.

Example planb4_ab_Acal_33 :
  zzId (Z.eqb (Qnum (planb4_abqA 33)) (planb3_g1_A 33)) true.
Proof. exact (ab_Acal_of_pair 33 zzIdR abq_pair_33). Defined.

Example planb4_ab_Bcal_33 :
  zzId (Z.eqb (Qnum (planb4_abqB 33)) (planb3_g1_B 33)) true.
Proof. exact (ab_Bcal_of_pair 33 zzIdR abq_pair_33). Defined.

Example planb4_ab_Acal_34 :
  zzId (Z.eqb (Qnum (planb4_abqA 34)) (planb3_g1_A 34)) true.
Proof. exact (ab_Acal_of_pair 34 zzIdR abq_pair_34). Defined.

Example planb4_ab_Bcal_34 :
  zzId (Z.eqb (Qnum (planb4_abqB 34)) (planb3_g1_B 34)) true.
Proof. exact (ab_Bcal_of_pair 34 zzIdR abq_pair_34). Defined.

Example planb4_ab_Acal_35 :
  zzId (Z.eqb (Qnum (planb4_abqA 35)) (planb3_g1_A 35)) true.
Proof. exact (ab_Acal_of_pair 35 zzIdR abq_pair_35). Defined.

Example planb4_ab_Bcal_35 :
  zzId (Z.eqb (Qnum (planb4_abqB 35)) (planb3_g1_B 35)) true.
Proof. exact (ab_Bcal_of_pair 35 zzIdR abq_pair_35). Defined.

Example planb4_ab_Acal_36 :
  zzId (Z.eqb (Qnum (planb4_abqA 36)) (planb3_g1_A 36)) true.
Proof. exact (ab_Acal_of_pair 36 zzIdR abq_pair_36). Defined.

Example planb4_ab_Bcal_36 :
  zzId (Z.eqb (Qnum (planb4_abqB 36)) (planb3_g1_B 36)) true.
Proof. exact (ab_Bcal_of_pair 36 zzIdR abq_pair_36). Defined.

(* Assumption audit over the segment anchors. *)

Print Assumptions planb4_abqA_int_31.
Print Assumptions planb4_abqB_int_31.
Print Assumptions planb4_ab_Acal_31.
Print Assumptions planb4_ab_Bcal_31.
Print Assumptions planb4_abqA_int_32.
Print Assumptions planb4_abqB_int_32.
Print Assumptions planb4_ab_Acal_32.
Print Assumptions planb4_ab_Bcal_32.
Print Assumptions planb4_abqA_int_33.
Print Assumptions planb4_abqB_int_33.
Print Assumptions planb4_ab_Acal_33.
Print Assumptions planb4_ab_Bcal_33.
Print Assumptions planb4_abqA_int_34.
Print Assumptions planb4_abqB_int_34.
Print Assumptions planb4_ab_Acal_34.
Print Assumptions planb4_ab_Bcal_34.
Print Assumptions planb4_abqA_int_35.
Print Assumptions planb4_abqB_int_35.
Print Assumptions planb4_ab_Acal_35.
Print Assumptions planb4_ab_Bcal_35.
Print Assumptions planb4_abqA_int_36.
Print Assumptions planb4_abqB_int_36.
Print Assumptions planb4_ab_Acal_36.
Print Assumptions planb4_ab_Bcal_36.
