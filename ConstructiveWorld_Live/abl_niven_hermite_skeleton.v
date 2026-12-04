(* ==================================================================== *)
(* Mission. abl_niven_hermite_skeleton: generic five-stage machine     *)
(*   Niven-Hermite irrationality proofs (pi tower: Hermite 1873        *)
(*   interpolation identity with the Niven 1947 core; ln 2 tower:      *)
(*   Beukers-type integral kernel). The statement face reads: a gap     *)
(*   family gapf : nat -> Q and a scaling family dscale : nat -> Z with *)
(*   dscale n * gapf n a rational integer lying in the open interval    *)
(*   (0,1) close the argument through the integer-in-(0,1) gate; the    *)
(*   four slot families (scaling D, gap G, bound B, integrality I) are  *)
(*   explicit premises. First binding: the ln 2 tower, with the core    *)
(*   evaluation laws, the lcm scaling integrality, and the geometric    *)
(*   tail bound.                                                       *)
(* Dependencies. Stdlib QArith/Qring/Qfield/ZArith/Lia/Extraction;      *)
(*   S01_BaseRing (Id, NatLe), S02_CauchyComplete (QeqT/QltT/QleT' and *)
(*   bridge lemmas), PolyIntegral (pint_eval), S03_QExp (q_pow,        *)
(*   sum_upto), HansonLcm (hl_lcm_upto), BeukersVariant (bv_p),         *)
(*   abl_ln2_numer_int (lni_bvp_lcm_int), abl_ln2_qpoly_consume (the   *)
(*   kernel code with its evaluation laws), abl_ln2_sharp_weight.      *)
(* References. C. Hermite, C. R. Acad. Sci. Paris 77 (1873); I. Niven,  *)
(*   Bull. Amer. Math. Soc. 53 (1947); F. Beukers (1980), ln 2 kernel.  *)
(* Constructivity. Every statement face is Set-carried: Id, sigT over   *)
(*   Z, the decision leaves QeqT/QltT/QleT', and NatLe premises on the *)
(*   tail bound. No Prop component enters any Set carrier or any        *)
(*   extraction unit, hence no Qlt-in-sigT mirror form arises. Prop     *)
(*   reasoning is confined to proof bodies through library bridge      *)
(*   lemmas and lia on Z. All definitions and proofs end Defined; no   *)
(*   Qed occurs, so the Qed exception is vacuous. Zero axioms, zero    *)
(*   admits, zero classical reasoning.                                 *)
(* Build. rocq c -native-compiler no -q -Q <live root> "", single shot. *)
(* ==================================================================== *)
From Stdlib Require Import QArith.QArith QArith.Qring QArith.Qfield.
From Stdlib Require Import ZArith.ZArith Lia Extraction.
Require Import S01_BaseRing S02_CauchyComplete.
Require Import PolyIntegral S03_QExp HansonLcm BeukersVariant.
Require Import abl_ln2_numer_int abl_ln2_qpoly_consume.
Require Import abl_ln2_sharp_weight.

(* ==================================================================== *)
(* Section 1. Common input of stage 2: integer witness for a finite     *)
(* rational sum. If every value of g : nat -> Q is a rational integer   *)
(* (carries a Z witness), then the finite sum nhs_qsum m g is again a   *)
(* rational integer.                                                   *)
(* ==================================================================== *)

Fixpoint nhs_qsum (m : nat) (g : nat -> Q) : Q :=
  match m with
  | Datatypes.O => 0%Q
  | Datatypes.S m' => (nhs_qsum m' g + g m')%Q
  end.

Theorem nhs_zsum_wit : forall (m : nat) (g : nat -> Q),
  (forall k : nat, sigT (fun z : Z => QeqT (g k) ((z # 1)%Q))) ->
  sigT (fun z : Z => QeqT (nhs_qsum m g) ((z # 1)%Q)).
Proof.
  intros m. induction m as [|m IHm]; intros g Hall.
  - exists 0%Z. apply qeq_imp_qeqT. reflexivity.
  - destruct (IHm g Hall) as [z1 H1].
    destruct (Hall m) as [z2 H2].
    exists (z1 + z2)%Z.
    cbn [nhs_qsum].
    apply qeq_imp_qeqT.
    rewrite (qeqT_imp_qeq _ _ H1).
    rewrite (qeqT_imp_qeq _ _ H2).
    unfold Qeq. cbn [Qnum Qden Qplus Pos.mul]. ring.
Defined.

(* ==================================================================== *)
(* Section 2. The contradiction gate of stage 5: no integer lies in the *)
(* open interval (0,1). Set-carried exit: the gate returns the          *)
(* uninhabited Id false true.                                          *)
(* ==================================================================== *)

Theorem nhs_int_gap_gate : forall z : Z,
  QltT 0 ((z # 1)%Q) -> QltT ((z # 1)%Q) 1 -> Id false true.
Proof.
  intros z Hpos Hlt.
  assert (H0 : Qlt 0 ((z # 1)%Q)) by exact (QltT_to_Qlt 0 ((z # 1)%Q) Hpos).
  assert (H1 : Qlt ((z # 1)%Q) 1) by exact (QltT_to_Qlt ((z # 1)%Q) 1 Hlt).
  unfold Qlt in H0, H1.
  cbn [Qnum Qden] in H0, H1.
  assert (Hc : False) by lia.
  destruct Hc.
Defined.

(* ==================================================================== *)
(* Section 3. The generic machine over the four slot families.          *)
(*   Slot D (scaling): dscale : nat -> Z, pointwise positive as a       *)
(*     rational; Slot G (gap): gapf : nat -> Q, pointwise positive;     *)
(*   Slot B (bound): bndf : nat -> Q with gapf n <= bndf n and          *)
(*     dscale n * bndf n < 1; Slot I (integrality): every scaled gap    *)
(*     dscale n * gapf n carries a Z witness.                          *)
(* ==================================================================== *)

Theorem nhs_scaled_gap_pos : forall (dscale : nat -> Z) (gapf : nat -> Q),
  (forall n : nat, QltT 0 ((dscale n # 1)%Q)) ->
  (forall n : nat, QltT 0 (gapf n)) ->
  forall n : nat, QltT 0 ((dscale n # 1)%Q * gapf n)%Q.
Proof.
  intros dscale gapf hD_pos hgap_pos n. apply qmult_ltT_0_compat.
  - apply hD_pos.
  - apply hgap_pos.
Defined.

Theorem nhs_scaled_gap_lt1 : forall (dscale : nat -> Z) (gapf : nat -> Q)
  (bndf : nat -> Q),
  (forall n : nat, QltT 0 ((dscale n # 1)%Q)) ->
  (forall n : nat, QleT' (gapf n) (bndf n)) ->
  (forall n : nat, QltT ((dscale n # 1)%Q * bndf n)%Q 1) ->
  forall n : nat, QltT ((dscale n # 1)%Q * gapf n)%Q 1.
Proof.
  intros dscale gapf bndf hD_pos hbnd hbnd_van n.
  apply (qleT'_ltT_ltT _ ((dscale n # 1)%Q * bndf n)%Q 1).
  - apply qleT'_mult_compat_l.
    + apply qltT_leT'. apply hD_pos.
    + apply hbnd.
  - apply hbnd_van.
Defined.

Theorem nhs_exit_machine : forall (dscale : nat -> Z) (gapf : nat -> Q)
  (bndf : nat -> Q),
  (forall n : nat, QltT 0 ((dscale n # 1)%Q)) ->
  (forall n : nat, QltT 0 (gapf n)) ->
  (forall n : nat, QleT' (gapf n) (bndf n)) ->
  (forall n : nat, QltT ((dscale n # 1)%Q * bndf n)%Q 1) ->
  (forall n : nat,
     sigT (fun z : Z => QeqT ((dscale n # 1)%Q * gapf n)%Q ((z # 1)%Q))) ->
  forall n : nat, Id false true.
Proof.
  intros dscale gapf bndf hD_pos hgap_pos hbnd hbnd_van hint n.
  destruct (hint n) as [z Hz].
  apply (nhs_int_gap_gate z).
  - pose proof (nhs_scaled_gap_pos dscale gapf hD_pos hgap_pos n) as Hp.
    apply QltT_to_Qlt in Hp.
    rewrite (qeqT_imp_qeq _ _ Hz) in Hp.
    apply Qlt_to_QltT. exact Hp.
  - pose proof (nhs_scaled_gap_lt1 dscale gapf bndf hD_pos hbnd hbnd_van n)
      as Hl.
    apply QltT_to_Qlt in Hl.
    rewrite (qeqT_imp_qeq _ _ Hz) in Hl.
    apply Qlt_to_QltT. exact Hl.
Defined.

(* ==================================================================== *)
(* Section 4. Concrete binding: the ln 2 tower. The core slot supplies  *)
(* the evaluation laws of the kernel t^n (1-t)^n / (1-t/2)^(n+1); the  *)
(* integrality slot scales the residual bv_p n by the lcm of the first  *)
(* n denominators; the bound slot is the geometric tail envelope of the *)
(* weight terms.                                                       *)
(* ==================================================================== *)

Theorem nhl2_kernel_num_eval : forall (n : nat) (x : Q),
  QeqT (pint_eval (lnc_bk_num n) x) (q_pow (x * (1 - x)) n).
Proof. intros n x. exact (lnc_bk_num_eval n x). Defined.

Theorem nhl2_kernel_den_eval : forall (n : nat) (x : Q),
  QeqT (pint_eval (lnc_bk_den n) x)
       (q_pow (1 + x * (-(1 # 2))) (Datatypes.S n)).
Proof. intros n x. exact (lnc_bk_den_eval n x). Defined.

Theorem nhl2_int_slot_product : forall n : nat,
  sigT (fun z : Z =>
    QeqT ((Z.of_nat (hl_lcm_upto n) # 1)%Q * bv_p n)%Q ((z # 1)%Q)).
Proof. intro n. exact (lni_bvp_lcm_int n). Defined.

Theorem nhl2_bound_slot : forall (n M d : nat),
  NatLe 1 n -> NatLe (2 * n) (M + 1) ->
  QleT' (sum_upto (Datatypes.S (M + d)) (fun k : nat => lnw_wterm n k))
        (sum_upto (Datatypes.S M) (fun k : nat => lnw_wterm n k)
           + (q_pow (2 # 1)%Q (Datatypes.S (Datatypes.S (Datatypes.S n)))
                * q_pow (3 # 4)%Q (Datatypes.S M - 2 * n))%Q)%Q.
Proof. intros n M d Hn HM. exact (lnw_wgap_geo n M d Hn HM). Defined.

(* ==================================================================== *)
(* Section 5. Extraction spot-check of the Set-carrier faces, then the  *)
(* assumption audit: one Print Assumptions per theorem.                 *)
(* ==================================================================== *)

Separate Extraction nhs_zsum_wit nhs_int_gap_gate nhs_exit_machine
  nhl2_kernel_num_eval nhl2_int_slot_product.

Print Assumptions nhs_zsum_wit.
Print Assumptions nhs_int_gap_gate.
Print Assumptions nhs_scaled_gap_pos.
Print Assumptions nhs_scaled_gap_lt1.
Print Assumptions nhs_exit_machine.
Print Assumptions nhl2_kernel_num_eval.
Print Assumptions nhl2_kernel_den_eval.
Print Assumptions nhl2_int_slot_product.
Print Assumptions nhl2_bound_slot.
