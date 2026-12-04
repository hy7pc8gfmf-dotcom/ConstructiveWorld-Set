(* ========================================================================= *)
(* Module   : u5c_ln2_seam4                                                 *)
(* Mission. Set-carrier casting of the fourth-seam content face of the ln2  *)
(*            supply chain: (1) the Q-layer denominator leg, k-th           *)
(*            coefficient of [1; -1/2]^(n+1) == (-1/2)^k * C(n+1,k);        *)
(*            (2) main face u5c_ln2_seam4_content: pointwise line-reading   *)
(*            identity plus residual squeeze yield real_eq of the           *)
(*            true-family carrier against |A_n * X - B_n|; (3) slot-filling *)
(*            certificate (fourth limb of the assembly slot, verbatim) and  *)
(*            weld-cascade insertion.                                       *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete (Real, real_eq, cauchy,   *)
(*            QeqT/QltT, real_eq_trans), S03_QExp (q_pow, real_abs),        *)
(*            UpReqBanachNormOpp, UpReqIrrationalCriterion,                 *)
(*            u5c_ln2_gap2_bridge, u5c_ln2_gap1_convbinom,                  *)
(*            u5c_ln2_assembly; Stdlib QArith, Qabs, ZArith, Arith, Lia,    *)
(*            Setoid, Qfield, List, Extraction.                             *)
(* References. u5c_ln2_gap2_bridge.v:109 (Qabs_wd + Qcompare transport),    *)
(*            u5c_ln2_gap1_convbinom.v:765, u5c_ln2_assembly.v:115 (slot);  *)
(*            baseline module u5c_ln2_seam4 of ConstructiveWorld-Main       *)
(*            (statement names carried over verbatim).                      *)
(* Constructivity. All faces Set-carried (QeqT/QltT boolean reflection,     *)
(*            NatLe, real_eq, sigT/And); the two main-theorem premises are  *)
(*            honest explicit parameters (Print Assumptions Closed); QltT   *)
(*            legs inside sigT mirror landed library forms. Everything      *)
(*            Defined-transparent (no pure Prop proof face, no Qed face);   *)
(*            eps/N witnesses, Qabs_wd guidance, Qcompare transport; zero   *)
(*            axioms, zero classical logic, no opaque holes.                *)
(* Build. coqc -native-compiler no -q -Q <ConstructiveWorld_Live root> ""   *)
(*            u5c_ln2_seam4.v (single shot, this directory as workdir).     *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import UpReqBanachNormOpp.
Require Import UpReqIrrationalCriterion.
Require Import u5c_ln2_gap2_bridge.
Require Import u5c_ln2_gap1_convbinom.
Require Import u5c_ln2_assembly.
From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith
  Arith.Arith.
From Stdlib Require Import Lia Setoid Qfield.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Extraction.

Open Scope nat_scope.

(* ==================== *)
(* Section 1: the Q-layer denominator leg and the reading faces. *)
(* ==================== *)

(* Concrete-carrier specialization: the k-th coefficient of the denominator
   power lnp_bk_den n = [1; -1/2]^(n+1) equals (-1/2)^k * C(n+1,k). This face
   instantiates the generic binomial-coefficient lemma onto the concrete
   denominator carrier (denominator side of the fourth-seam Q-layer content
   face, for the division-remainder coefficient arithmetic). *)
Theorem u5c_ln2_seam4_q_den_coeff : forall (n k : nat),
  QeqT (nth k (lnp_bk_den n) (0)%Q)
       (q_pow (-(1 # 2)) k * lncv_qz (bkC (Datatypes.S n) k))%Q.
Proof.
  intros n k. unfold lnp_bk_den, lnp_den_lin.
  apply (lncv_nth_pow_binom (-(1 # 2)) (Datatypes.S n) k).
Defined.

(* Signed k-th reading of the affine face A_n * X - B_n (the pointwise
   projection of the real-layer combination; closed form in sread_form). *)
Definition u5c_ln2_seam4_sread (X : Real) (A B : nat -> Z) (n k : nat) : Q :=
  projT1 (real_plus (real_mult (real_const ((A n) # 1)%Q) X)
                    (real_opp (real_const ((B n) # 1)%Q))) k.

(* Closed form of the reading: sread == A_n * X_k - B_n (a definitional
   conversion along the pointwise projections; the proof unfolds the
   real-layer definitions and closes by the Q equality reflection). *)
Lemma u5c_ln2_seam4_sread_form :
  forall (X : Real) (A B : nat -> Z) (n k : nat),
  QeqT (u5c_ln2_seam4_sread X A B n k)
       (((A n) # 1)%Q * projT1 X k + - ((B n) # 1)%Q)%Q.
Proof.
  intros X A B n k. unfold u5c_ln2_seam4_sread.
  destruct X as [u Hu].
  unfold real_plus, real_mult, real_const, real_opp. cbn [projT1].
  apply qeq_imp_qeqT. apply Qeq_refl.
Defined.

(* Closed form of the canonical line reading: the k-th reading of
   u5c_ln2b_line X A B n equals |A_n * X_k - B_n| (the Qabs of the signed
   reading; same definitional-conversion method as sread_form). *)
Lemma u5c_ln2_seam4_sline_form :
  forall (X : Real) (A B : nat -> Z) (n k : nat),
  QeqT (projT1 (u5c_ln2b_line X A B n) k)
       (Qabs (u5c_ln2_seam4_sread X A B n k)).
Proof.
  intros X A B n k. unfold u5c_ln2b_line, u5c_ln2_seam4_sread.
  destruct X as [u Hu].
  unfold real_abs, real_plus, real_mult, real_const, real_opp.
  cbn [projT1].
  apply qeq_imp_qeqT. apply Qeq_refl.
Defined.

(* ==================== *)
(* Section 2: the main content face (Q-layer premise pair yields the real_eq content face). *)
(* ==================== *)

(* The two premises are honest explicit parameters of the statement (Print
   Assumptions Closed): Hid fixes the partial-sum reading difference
   pointwise to the residual rho, Hr is the eps/N squeeze on rho. The proof
   builds an eps/N witness for real_eq, guides the goal with Qabs_wd and
   transports along Qcompare; no Qeq rewriting under the nat scope. *)
Theorem u5c_ln2_seam4_content :
  forall (X : Real) (Aface Bmod : nat -> Z)
         (bsum : nat -> nat -> Q) (Cb : forall p : nat, cauchy (bsum p))
         (rho : nat -> nat -> Q) (n : nat),
  (forall k : nat,
      QeqT ((bsum n k - projT1 (u5c_ln2b_line X Aface Bmod n) k)%Q)
           (rho n k)) ->
  (forall eps : Q, QltT 0 eps ->
     sigT (fun N : nat => forall k : nat, NatLe N k ->
             QltT (Qabs (rho n k)) eps)) ->
  real_eq (u5c_lns_Ibreal bsum Cb n) (u5c_ln2b_line X Aface Bmod n).
Proof.
  intros X Aface Bmod bsum Cb rho n Hid Hr eps Heps.
  destruct (Hr eps Heps) as [N HN].
  exists N. intros k Hk.
  unfold QltT, Qlt_bool in *.
  unfold u5c_lns_Ibreal, u5c_lnr_Ireal_pack. cbn [projT1].
  assert (HabsEq : (Qabs ((bsum n k
                          - projT1 (u5c_ln2b_line X Aface Bmod n) k)%Q)
                 == Qabs (rho n k))%Q).
  { apply Qabs_wd. apply qeqT_imp_qeq. exact (Hid k). }
  assert (Hcmp : Qcompare (Qabs ((bsum n k
                                  - projT1 (u5c_ln2b_line X Aface Bmod n) k)%Q)) eps
               = Qcompare (Qabs (rho n k)) eps).
  { apply (Qcompare_comp _ _ HabsEq eps eps).
    - apply Qeq_refl. }
  rewrite Hcmp.
  exact (HN k Hk).
Defined.

(* ==================== *)
(* Section 3: the slot-filling certificate and the weld-cascade insertion. *)
(* ==================== *)

(* Slot-filling certificate: the content face cast here is exactly the
   fourth limb of u5c_ln2_assembly_slot (the real_eq seam family), matched
   by direct term destructuring, not a paraphrase. *)
Theorem u5c_ln2_seam4_fills_slot4 :
  forall (X : Real) (Aface Amod Bmod : nat -> Z) (clo : nat -> Q)
         (I : nat -> Real),
  u5c_ln2_assembly_slot X Aface Amod Bmod clo I ->
  (forall n : nat, real_eq (I n) (u5c_ln2b_line X Aface Bmod n)).
Proof.
  intros X Aface Amod Bmod clo I Hs.
  unfold u5c_ln2_assembly_slot in Hs.
  destruct Hs as [Haf2 [HeqAM [Hclo [Hconv [Hdock [Hlo Hup]]]]]].
  exact Hconv.
Defined.

(* Weld-cascade readiness: the content face inserts directly into the Hconv
   position of u5c_ln2_weld_cascade; with the Hdock seam this reaches the
   canonical Amod line (both welds of the fourth limb). *)
Theorem u5c_ln2_seam4_to_weld :
  forall (X : Real) (Aface Amod Bmod : nat -> Z) (I : nat -> Real),
  (forall n : nat, real_eq (I n) (u5c_ln2b_line X Aface Bmod n)) ->
  (forall n : nat, real_eq (u5c_ln2b_line X Aface Bmod n)
                           (u5c_ln2b_line X Amod Bmod n)) ->
  forall n : nat, real_eq (I n) (u5c_ln2b_line X Amod Bmod n).
Proof.
  intros X Aface Amod Bmod I Hconv Hdock n.
  exact (u5c_ln2_weld_cascade X Aface Amod Bmod I Hconv Hdock n).
Defined.

(* ==================== *)
(* Section 4: extraction face and assumption audit. *)
(* ==================== *)

Separate Extraction u5c_ln2_seam4_q_den_coeff u5c_ln2_seam4_sread
  u5c_ln2_seam4_sread_form u5c_ln2_seam4_sline_form u5c_ln2_seam4_content
  u5c_ln2_seam4_fills_slot4 u5c_ln2_seam4_to_weld.

Print Assumptions u5c_ln2_seam4_q_den_coeff.
Print Assumptions u5c_ln2_seam4_sread.
Print Assumptions u5c_ln2_seam4_sread_form.
Print Assumptions u5c_ln2_seam4_sline_form.
Print Assumptions u5c_ln2_seam4_content.
Print Assumptions u5c_ln2_seam4_fills_slot4.
Print Assumptions u5c_ln2_seam4_to_weld.
