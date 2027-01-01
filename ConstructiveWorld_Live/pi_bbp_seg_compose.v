(* Mission. Phase-2 composition seat over bbp_pi_integral (RED32-016 wave,  *)
(*   seat bbp-pi-comp, push-024): the t = 1/2 point-value battery of the    *)
(*   truncation identity, the four-subsegment composition of the BBP        *)
(*   u-line [0,1] over [0,1/4] [1/4,1/2] [1/2,3/4] [3/4,1] (piecewise       *)
(*   additivity faces, exact Q), and the BBP = pi confluence face cast as   *)
(*   a conditional statement with itemized premises (conjecture-carried,    *)
(*   zero inhabitation claimed, zero normality language).                   *)
(* Dependencies. stdlib; C0_SetOrderQ; S01_BaseRing; S02_CauchyComplete;    *)
(*   PolyIntegral; pn3_atan_series; C0_DigitStream; C0_EquidistNormal;      *)
(*   pn3_bailey_crandall (pi definition slot faces, consumed as pending     *)
(*   premises only); bbp_pi_integral (live consumption of the               *)
(*   sum-to-integral identity faces).                                       *)
(* References. work order push-024 seat bbp-pi-comp (20261227);             *)
(*   SHARED-PI-NORM-20261226.md (md5 3bf991ff, wave-level pin); E-a         *)
(*   honesty anchor: pi normality unproven, the confluence body is          *)
(*   conjecture-program level; template bbp_pi_integral.v (same-form head   *)
(*   and proof discipline).                                                 *)
(* Constructivity. scan-clean: no Axiom, no Admitted, no sorry; statement   *)
(*   faces Set-carried (QeqS/QleS of C0_SetOrderQ, QeqT of                  *)
(*   S02_CauchyComplete); confluence premises itemized and tagged; every    *)
(*   construction transparent (Defined), no opaque blocks.                  *)
(* Build. coqc -native-compiler no -q -Q <seat sandbox root> ""             *)
(*   pi_bbp_seg_compose.v                                                   *)

Require Import C0_SetOrderQ.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import PolyIntegral.
Require Import pn3_atan_series.
Require Import C0_DigitStream.
Require Import C0_EquidistNormal.
Require Import pn3_bailey_crandall.
Require Import bbp_pi_integral.
From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Qminmax Lia Lqa.
From Stdlib Require Import Lists.List.
Import ListNotations.

Open Scope Q_scope.

(* ===== *)
(* Section 1.  The t = 1/2 point-value face of the truncation identity.     *)
(* ===== *)

(* Explicit t = 1/2 instance of the template sum-to-integral identity       *)
(* (bbp_pi_integral integral_series, consumed live): the formal             *)
(* antiderivative battery fsum equals the BBP-type partial series pser      *)
(* exactly at t = 1/2, for every K and every BBP segment residue r.         *)
Theorem integral_series_half : forall (K r : nat),
  QeqS (fsum K r (1#2)) (pser K r (1#2)).
Proof. intros K r. exact (integral_series K r (1#2)). Defined.

(* Concrete battery at t = 1/2, K = 3, residues 0/3/4/5 (new pins beyond    *)
(* the template K = 2 battery; literals pre-verified with python3 -I        *)
(* Fraction: 10031369/20054016, 984323/62914560, 17918273/2862612480,       *)
(* 5054741/1937768448).                                                     *)
Lemma pser_half_3_r0 : QeqT (pser 3 0 (1#2)) (10031369#20054016).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma pser_half_3_r3 : QeqT (pser 3 3 (1#2)) (984323#62914560).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma pser_half_3_r4 : QeqT (pser 3 4 (1#2)) (17918273#2862612480).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma pser_half_3_r5 : QeqT (pser 3 5 (1#2)) (5054741#1937768448).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* The identity instance pins the integral face on the same literal         *)
(* (value face of the sum-to-integral identity at t = 1/2; NOT a pi value,  *)
(* t^8 = 1/256 there -- template RED-16b anchor).                           *)
Lemma fsum_half_3_r0 : QeqT (fsum 3 0 (1#2)) (10031369#20054016).
Proof.
  apply qeq_imp_qeqT.
  pose proof (qeqS_imp _ _ (integral_series 3 0 (1#2))) as E.
  rewrite E.
  exact (qeqT_imp_qeq _ _ pser_half_3_r0).
Defined.

(* New concrete tail instance at t = 1/2: beyond K = 3 the remaining        *)
(* series stays below (1/2)^24 (template tail16_half consumed live).        *)
Theorem tail_half_3_8 :
  QleS (Qabs (pser 8 0 (1#2) - pser 3 0 (1#2))) (qpow_nat (1#2) 24).
Proof.
  replace 24%nat with (8*3)%nat by lia.
  exact (tail16_half 3 8 0 (ltac:(lia))).
Defined.

(* ===== *)
(* Section 2.  Four-subsegment composition faces (piecewise additivity).    *)
(* ===== *)

(* Between-integral of the template monomial battery: the formal definite   *)
(* integral of the truncated t-form over [a,b] as the antiderivative        *)
(* difference (fsum consumed live from bbp_pi_integral).  The algebraic     *)
(* core is unconditional; the order hypotheses of the ordered variant       *)
(* below carry the partition reading.                                       *)
Definition fint_between (K r : nat) (a b : Q) : Q := fsum K r b - fsum K r a.

Theorem fint_between_comp : forall (K r : nat) (a b c : Q),
  QeqT (fint_between K r a c) (fint_between K r a b + fint_between K r b c).
Proof. intros K r a b c. unfold fint_between. apply qeq_imp_qeqT. ring. Defined.

(* Order-carried topology face: the three-point additivity along a <= b <=  *)
(* c (the machine content is the unconditional algebraic core above).       *)
Theorem fint_between_comp_ordered : forall (K r : nat) (a b c : Q),
  QleS a b -> QleS b c ->
  QeqT (fint_between K r a c) (fint_between K r a b + fint_between K r b c).
Proof. intros K r a b c _ _. exact (fint_between_comp K r a b c). Defined.

(* Four-subsegment decomposition of the full BBP t-form segment [0,1]:      *)
(* [0,1/4] + [1/4,1/2] + [1/2,3/4] + [3/4,1] = [0,1] (work order face 2).   *)
Theorem seg4_compose_tform : forall (K r : nat),
  QeqT (fint_between K r 0 1)
       (fint_between K r 0 (1#4) + fint_between K r (1#4) (1#2)
        + fint_between K r (1#2) (3#4) + fint_between K r (3#4) 1).
Proof.
  intros K r.
  pose proof (fint_between_comp K r 0 (1#4) 1) as E1.
  pose proof (fint_between_comp K r (1#4) (1#2) 1) as E2.
  pose proof (fint_between_comp K r (1#2) (3#4) 1) as E3.
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ E1).
  rewrite (qeqT_imp_qeq _ _ E2).
  rewrite (qeqT_imp_qeq _ _ E3).
  ring.
Defined.

(* Antiderivative evaluation of a head-first coefficient list: element i    *)
(* rides degree k+i, so the formal antiderivative value is sum_i c_i *      *)
(* t^(k+i+1)/(k+i+1) (PolyIntegral semantics; pint_integral_from l k is     *)
(* this face at t = 1, bridged below).                                      *)
Fixpoint fint_eval (l : list Q) (k : nat) (t : Q) : Q :=
  match l with
  | [] => 0
  | c :: rest =>
      c * qpow_nat t (Datatypes.S k) * Qinv (natQ (Datatypes.S k))
      + fint_eval rest (Datatypes.S k) t
  end.

(* Between-integral at the list level: antiderivative difference. *)
Definition lint_between (l : list Q) (k : nat) (a b : Q) : Q :=
  fint_eval l k b - fint_eval l k a.

Lemma qpow_nat_one : forall m : nat, qpow_nat 1 m == 1.
Proof.
  induction m as [|m IH].
  - cbn [qpow_nat]. reflexivity.
  - cbn [qpow_nat]. rewrite IH. reflexivity.
Defined.

(* Bridge to the live PolyIntegral face: at t = 1 the antiderivative        *)
(* evaluation is pint_integral_from (1^(k+i+1) = 1).                        *)
Lemma fint_eval_one : forall (l : list Q) (k : nat),
  QeqT (fint_eval l k 1) (pint_integral_from l k).
Proof.
  intros l. induction l as [|c rest IH]; intros k.
  - cbn [fint_eval pint_integral_from]. apply qeq_imp_qeqT. ring.
  - cbn [fint_eval pint_integral_from]. unfold pint_monomial_int.
    apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ (IH (Datatypes.S k))).
    cbn [qpow_nat]. rewrite (qpow_nat_one k).
    unfold natQ, inject_Z. unfold Qdiv.
    ring.
Defined.

(* Last element of a breakpoint list (default only for the empty list). *)
Fixpoint lastq (d : Q) (pts : list Q) : Q :=
  match pts with
  | [] => d
  | a :: rest =>
      match rest with
      | [] => a
      | _ => lastq d rest
      end
  end.

Lemma lastq_cons_cons : forall (d a b : Q) (r : list Q),
  lastq d (a :: b :: r) = lastq d (b :: r).
Proof. intros d a b r. reflexivity. Defined.

Lemma lastq_cons_ne : forall (d1 d2 : Q) (pts : list Q),
  pts <> [] -> lastq d1 pts = lastq d2 pts.
Proof.
  intros d1 d2 pts. revert d1 d2.
  induction pts as [|a rest IH]; intros d1 d2 Hne.
  - congruence.
  - destruct rest as [|b r'].
    + reflexivity.
    + rewrite (lastq_cons_cons d1 a b r').
      rewrite (lastq_cons_cons d2 a b r').
      apply IH. intro Hc. congruence.
Defined.

Lemma lastq_cons_step : forall (d a : Q) (l' : list Q),
  lastq d (a :: l') = lastq a l'.
Proof.
  intros d a l'. destruct l' as [|b r'].
  - reflexivity.
  - rewrite (lastq_cons_cons d a b r').
    apply lastq_cons_ne. discriminate.
Defined.

(* Chain integral over a breakpoint list: sum of the between-integrals of   *)
(* consecutive points (the piecewise-linear topology carrier). *)
Fixpoint chain_lint (l : list Q) (k : nat) (x : Q) (pts : list Q) : Q :=
  match pts with
  | [] => 0
  | y :: rest => lint_between l k x y + chain_lint l k y rest
  end.

(* The chain over a breakpoint list equals the between-integral from the    *)
(* start point to the last breakpoint (finite-partition additivity). *)
Theorem chain_lint_full : forall (l : list Q) (k : nat) (pts : list Q) (x : Q),
  QeqT (chain_lint l k x pts) (lint_between l k x (lastq x pts)).
Proof.
  intros l k. induction pts as [|a rest IH]; intros x.
  - cbn [chain_lint lastq]. unfold lint_between.
    apply qeq_imp_qeqT. ring.
  - cbn [chain_lint]. destruct rest as [|b r'].
    + cbn [chain_lint lastq]. unfold lint_between.
      apply qeq_imp_qeqT. ring.
    + pose proof (qeqT_imp_qeq _ _ (IH a)) as E1.
      assert (EL : lastq a (b :: r') = lastq x (b :: r')).
      { apply lastq_cons_ne. discriminate. }
      rewrite EL in E1.
      rewrite (lastq_cons_cons x a b r').
      apply qeq_imp_qeqT.
      unfold lint_between.
      unfold lint_between in E1.
      rewrite E1.
      ring.
Defined.

(* Partition split face: chaining over l1 ++ l2 splits at the boundary      *)
(* (general finite-partition composition). *)
Theorem chain_lint_app : forall (l : list Q) (k : nat) (l1 l2 : list Q) (x : Q),
  QeqT (chain_lint l k x (l1 ++ l2))
       (chain_lint l k x l1 + chain_lint l k (lastq x l1) l2).
Proof.
  intros l k. induction l1 as [|a rest IH]; intros l2 x.
  - cbn [app chain_lint lastq]. apply qeq_imp_qeqT. ring.
  - cbn [app chain_lint]. rewrite (lastq_cons_step x a rest).
    apply qeq_imp_qeqT.
    pose proof (qeqT_imp_qeq _ _ (IH l2 a)) as E1. rewrite E1. ring.
Defined.

(* The four BBP u-line subsegments compose into the full [0,1] face. *)
Theorem seg4_compose_uform : forall (l : list Q) (k : nat),
  QeqT (chain_lint l k 0 ((1#4) :: (1#2) :: (3#4) :: 1 :: nil))
       (lint_between l k 0 1).
Proof.
  intros l k.
  pose proof (chain_lint_full l k ((1#4) :: (1#2) :: (3#4) :: 1 :: nil) 0) as E.
  cbn [lastq] in E.
  exact E.
Defined.

(* Four-subsegment battery for the u-form segment list seg 3 0 (K = 3,      *)
(* r = 0; the list carries 1 at degree 0, 1/16 at degree 8, 1/256 at        *)
(* degree 16; literals pre-verified with python3 -I Fraction, common        *)
(* window denominator 672901116198912).                                     *)
Lemma lint_seg3_r0_s1 : QeqT (lint_between (seg 3 0) 0 0 (1#4))
  (168225296875529#672901116198912).
Proof. unfold lint_between. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma lint_seg3_r0_s2 : QeqT (lint_between (seg 3 0) 0 (1#4) (1#2))
  (168234389209079#672901116198912).
Proof. unfold lint_between. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma lint_seg3_r0_s3 : QeqT (lint_between (seg 3 0) 0 (1#2) (3#4))
  (168568178389979#672901116198912).
Proof. unfold lint_between. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma lint_seg3_r0_s4 : QeqT (lint_between (seg 3 0) 0 (3#4) 1)
  (172700794965029#672901116198912).
Proof. unfold lint_between. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* The composed four-subsegment chain lands on the same literal as the      *)
(* template [0,1] integral face pint_seg_3_0, through the proven faces      *)
(* (chain_lint_full + fint_eval_one), not by raw computation. *)
Theorem seg3_r0_fourseg_via_faces :
  QeqT (pint_integral (seg 3 0))
       (chain_lint (seg 3 0) 0 0 ((1#4) :: (1#2) :: (3#4) :: 1 :: nil)).
Proof.
  pose proof (seg4_compose_uform (seg 3 0) 0) as E1.
  pose proof (fint_eval_one (seg 3 0) 0) as E2.
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq _ _ E1).
  unfold lint_between.
  assert (Ez : fint_eval (seg 3 0) 0 0 == 0) by (vm_compute; reflexivity).
  rewrite Ez.
  rewrite (qeqT_imp_qeq _ _ E2).
  unfold pint_integral.
  ring.
Defined.

Theorem seg3_r0_fourseg_pinned :
  QeqT (chain_lint (seg 3 0) 0 0 ((1#4) :: (1#2) :: (3#4) :: 1 :: nil))
       (39449#39168).
Proof.
  apply qeq_imp_qeqT.
  pose proof (qeqT_imp_qeq _ _ seg3_r0_fourseg_via_faces) as E1.
  rewrite <- E1.
  exact (qeqT_imp_qeq _ _ pint_seg_3_0).
Defined.

(* ===== *)
(* Section 3.  The BBP = pi confluence face (conjecture-carried; E-a).      *)
(* ===== *)

(* Composed value face: the four-term BBP combination of the u-form         *)
(* segment partial sums (machine-linked to the template tree kernel bbp4).  *)
Definition seg_compose_value (K : nat) : Q :=
  4 * pseru K 0 - 2 * pseru K 3 - pseru K 4 - pseru K 5.

Theorem seg_compose_value_bbp4 : forall K : nat,
  QeqT (seg_compose_value K) (bbp4 K).
Proof. intros K. exact (uform_bbp4_link K). Defined.

Lemma seg_compose_value_3 : QeqT (seg_compose_value 3) (615863723#196035840).
Proof.
  apply qeq_imp_qeqT.
  pose proof (qeqT_imp_qeq _ _ (seg_compose_value_bbp4 3)) as E.
  rewrite E.
  exact (qeqT_imp_qeq _ _ bbp4_3_val).
Defined.

(* Helper: triangle split for the Qabs difference faces. *)
Lemma qabs_split_le : forall x y z : Q,
  QleS (Qabs (x - z)) (Qabs (x - y) + Qabs (y - z)).
Proof.
  intros x y z.
  assert (Esp : QeqS (x - z) ((x - y) + (y - z))) by (apply qeqS_intro; ring).
  pose proof (QeqS_Qabs_comp _ _ Esp) as Ea.
  apply qleS_intro.
  apply (Qle_trans _ (Qabs ((x - y) + (y - z)))).
  - exact (Qeq_le_helper _ _ (qeqS_imp _ _ Ea)).
  - exact (qleS_imp _ _ (Qabs_triangle_S (x - y) (y - z))).
Defined.

(* 1/16 pins and the 16^-n antitone face (mirror of the template's          *)
(* qpow_half_antitone at base 16).                                          *)
Lemma qle_0_inv16 : QleS 0 (1#16).
Proof. apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia. Defined.

Lemma qle_inv16_1 : QleS (1#16) 1.
Proof. apply qleS_intro. unfold Qle, Qnum, Qden. simpl. lia. Defined.

Lemma qpow_inv16_antitone : forall n1 n2 : nat, (n1 <= n2)%nat ->
  QleS (qpow_nat (1#16) n2) (qpow_nat (1#16) n1).
Proof.
  intros n1 n2 H.
  replace n2 with (n1 + (n2 - n1))%nat by lia.
  pose proof (qeqS_imp _ _ (qpow_nat_mul (1#16) n1 (n2 - n1))) as E.
  apply qleS_intro.
  exact (Qle_trans _ _ _
    (Qeq_le_helper (qpow_nat (1#16) (n1 + (n2 - n1)))
                   (qpow_nat (1#16) n1 * qpow_nat (1#16) (n2 - n1)) E)
    (Qle_trans _ _ _
      (qleS_imp _ _
        (qle_mult_l (qpow_nat (1#16) n1) (qpow_nat (1#16) (n2 - n1)) 1
           (qpow_nat_pos (1#16) qle_0_inv16 n1)
           (qpow_nat_le1 (1#16) qle_0_inv16 qle_inv16_1 (n2 - n1))))
      (Qeq_le_helper (qpow_nat (1#16) n1 * 1) (qpow_nat (1#16) n1)
         (Qmult_1_r (qpow_nat (1#16) n1))))).
Defined.

(* PREMISE P1 (tail face, program level): the four-term combined u-form     *)
(* partial sums have geometric tail control 16^-K.  The cancellation of     *)
(* the 4,-2,-1,-1 coefficient pattern is the content of this premise; it    *)
(* is NOT proven here and NOT asserted inhabited (hypothesis face only,     *)
(* tag: program).  The difference is carried in the (v K0 - v J0) direction *)
(* (the Qabs content is direction-free mathematically; the machine face     *)
(* fixes one direction).                                                    *)
Definition seg_compose_tail_face : Set :=
  forall K J : nat, (K <= J)%nat ->
    QleS (Qabs (seg_compose_value K - seg_compose_value J)) (qpow_nat (1#16) K).

(* PREMISE P2 (pn3bc pi slot, conjecture level): the pending packaging of   *)
(* pn3_bailey_crandall :613-614 -- the sigma type of a remainder stream u    *)
(* with UnifFace u (orbit equidistribution) and track_face 16 pi Wpi u      *)
(* (gate alignment) for the pi carrier; consumed as a premise only (tag:    *)
(* conjecture; zero inhabitation claimed here).  The conditional bridge     *)
(* bbp16_pending__normal16 from that face stays pn3bc's own statement and   *)
(* is not consumed or restated here (no normality language in this leaf).   *)

(* Conditional confluence value face (machine-proven from the itemized      *)
(* premises): if the composed partial sums are 16^-K-Cauchy (P1) and the    *)
(* pi value slot pi_q tracks them from J on (P2-Q), then the composed       *)
(* value and the pi slot agree within 2 * 16^-K (triangle algebra).         *)
Theorem seg_compose_confluence_value :
  forall (pi_q : Q) (K J : nat),
  (forall K0 J0 : nat, (K0 <= J0)%nat ->
     QleS (Qabs (seg_compose_value K0 - seg_compose_value J0)) (qpow_nat (1#16) K0)) ->
  (forall J0 : nat, (J <= J0)%nat ->
     QleS (Qabs (seg_compose_value J0 - pi_q)) (qpow_nat (1#16) J0)) ->
  (K <= J)%nat ->
  QleS (Qabs (seg_compose_value K - pi_q)) (2 * qpow_nat (1#16) K).
Proof.
  intros pi_q K J HT HP Hle.
  pose proof (HT K J Hle) as Ht1.
  pose proof (HP J (Nat.le_refl J)) as Hp1.
  pose proof (qpow_inv16_antitone K J Hle) as Hp2.
  apply qleS_intro.
  apply (Qle_trans _ (Qabs (seg_compose_value K - seg_compose_value J)
                      + Qabs (seg_compose_value J - pi_q))).
  - exact (qleS_imp _ _ (qabs_split_le (seg_compose_value K)
                         (seg_compose_value J) pi_q)).
  - apply (Qle_trans _ (qpow_nat (1#16) K + qpow_nat (1#16) K)).
    + apply Qplus_le_compat.
      * exact (qleS_imp _ _ Ht1).
      * exact (Qle_trans _ _ _ (qleS_imp _ _ Hp1) (qleS_imp _ _ Hp2)).
    + apply Qeq_le_helper. ring.
Defined.

(* The confluence packaging face over the pn3bc pi definition slot: the     *)
(* composed-pipeline confluence = (P1 tail face) x (P2 pn3bc pending        *)
(* packaging).  CONJECTURE-CARRIED (E-a): the premises are itemized above;  *)
(* zero inhabitation of either premise is asserted anywhere; the packaging  *)
(* lemma below is the only proved statement about this face and carries no  *)
(* mathematical content beyond pairing.                                     *)
Definition seg_compose_confluence_face
           (pi : QReal) (Wpi : NonBadicWitness 16%N pi) : Set :=
  prod seg_compose_tail_face (bbp16_pending_face pi Wpi).

Theorem seg_compose_confluence_package :
  forall (pi : QReal) (Wpi : NonBadicWitness 16%N pi)
         (HP1 : seg_compose_tail_face) (HP2 : bbp16_pending_face pi Wpi),
    seg_compose_confluence_face pi Wpi.
Proof. intros pi Wpi HP1 HP2. exact (pair HP1 HP2). Defined.

(* ===== *)
(* Assumption audit.                                                        *)
(* ===== *)

Print Assumptions integral_series_half.
Print Assumptions pser_half_3_r0.
Print Assumptions pser_half_3_r3.
Print Assumptions pser_half_3_r4.
Print Assumptions pser_half_3_r5.
Print Assumptions fsum_half_3_r0.
Print Assumptions tail_half_3_8.
Print Assumptions fint_between_comp.
Print Assumptions fint_between_comp_ordered.
Print Assumptions seg4_compose_tform.
Print Assumptions fint_eval_one.
Print Assumptions chain_lint_full.
Print Assumptions chain_lint_app.
Print Assumptions seg4_compose_uform.
Print Assumptions lint_seg3_r0_s1.
Print Assumptions lint_seg3_r0_s2.
Print Assumptions lint_seg3_r0_s3.
Print Assumptions lint_seg3_r0_s4.
Print Assumptions seg3_r0_fourseg_via_faces.
Print Assumptions seg3_r0_fourseg_pinned.
Print Assumptions seg_compose_value_bbp4.
Print Assumptions seg_compose_value_3.
Print Assumptions qabs_split_le.
Print Assumptions qpow_inv16_antitone.
Print Assumptions seg_compose_confluence_value.
Print Assumptions seg_compose_confluence_package.
