(* ========================================================================= *)
(* Module   : u5c_ln2_seam4                                                  *)
(* Mission. Cast the slot-4 content limb of the ln2 chain onto the real      *)
(*   layer: if the readings of a partial-sum line bsum differ from the       *)
(*   slot-4 line values pointwise by rho, and rho is squeezed below any      *)
(*   positive eps, then the cauchy-packed real of bsum is real_eq to         *)
(*   u5c_ln2b_line, with an explicit eps/N witness. Supporting results:      *)
(*   the denominator closed form (k-th coefficient of [1;-1/2]^(n+1) is      *)
(*   (-1/2)^k * C(n+1,k)), the reading closed forms                          *)
(*   sread = A_n * X_k - B_n and sline = |sread|, the slot-4 filling         *)
(*   certificate, and the weld cascade adapter.                              *)
(* Dependencies. S01_BaseRing S02_CauchyComplete S03_QExp                    *)
(*   UpReqBanachNormOpp UpReqIrrationalCriterion u5c_ln2_gap2_bridge         *)
(*   u5c_ln2_gap1_convbinom u5c_ln2_assembly.                                *)
(*   Stdlib: QArith Qabs ZArith Arith Lia Setoid Qfield List.                *)
(* References. abl_ln2_assembly2 lnb3_conv_slot (tree-side slot face);       *)
(*   binomial expansion of (1 - 1/2)^(n+1).                                  *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" u5c_ln2_seam4.v *)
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

Open Scope nat_scope.

(* ============================================================ *)
(* Section 1. Q-layer preamble: denominator closed form and     *)
(* reading closed forms.                                        *)
(* ============================================================ *)

(* Closed form for the denominator linear power: the k-th coefficient of
   den_n = [1;-1/2]^(n+1) equals (-1/2)^k * C(n+1,k). This carries the
   denominator side of the slot-4 Q-layer content limb (remainder
   coefficient arithmetic for division). One-shot use of
   lncv_nth_pow_binom from u5c_ln2_gap1_convbinom (registered
   auxiliary-face precedent). *)
Theorem u5c_ln2_seam4_q_den_coeff : forall (n k : nat),
  QeqT (nth k (lnp_bk_den n) (0)%Q)
       (q_pow (-(1 # 2)) k * lncv_qz (bkC (Datatypes.S n) k))%Q.
Proof.
  intros n k. unfold lnp_bk_den, lnp_den_lin.
  apply (lncv_nth_pow_binom (-(1 # 2)) (Datatypes.S n) k).
Defined.

(* Signed k-th reading of the line value (definitional face; closed form
   in sread_form below). *)
Definition u5c_ln2_seam4_sread (X : Real) (A B : nat -> Z) (n k : nat) : Q :=
  projT1 (real_plus (real_mult (real_const ((A n) # 1)%Q) X)
                    (real_opp (real_const ((B n) # 1)%Q))) k.

(* Reading closed form: sread equals A_n * X_k - B_n. This is a
   definitional conversion of the pooled proj lemma. The proof body
   avoids Qeq rewriting under nat_scope (neither rewrite nor
   setoid_rewrite can carry it there); it opens the definitions and
   transports through Qcompare, matching the technique of
   gap2_abs_pos_transfer in u5c_ln2_gap2_bridge. Independent audit-face
   item. *)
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

(* Slot-4 line reading closed form: the k-th reading of u5c_ln2b_line
   equals |A_n * X_k - B_n|, that is Qabs applied to sread. Independent
   audit-face item; the proof opens definitions as above. *)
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

(* ============================================================ *)
(* Section 2. Real-layer lifting, main theorem: the Q-layer     *)
(* preamble yields the real_eq content limb.                    *)
(* ============================================================ *)

(* The two hypotheses are explicit arguments of the statement, so the
   tree-side supply positions stay outside the Require closure and
   Print Assumptions remains Closed; this is explicit argument
   carrying, not a global assumption, and every use closes by
   substituting concrete supplies. Hid: pointwise identity of the
   reading difference, partial sum minus slot-4 line reading equals rho
   (the finite-M difference shape, limb by limb the same shape as the
   slot-4 limb). Hrho: squeeze on rho.
   Proof: eps/N witness construction, Qabs_wd goal guidance, and
   Qcompare transport (no Qeq rewriting, no solver). *)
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

(* ============================================================ *)
(* Section 3. Slot-4 join: filling certificate and weld         *)
(* cascade adapter.                                             *)
(* ============================================================ *)

(* Filling certificate: the content face cast here equals the fourth
   limb of u5c_ln2_assembly_slot (the slot-4 Hconv limb) verbatim; a
   machine-checked match, not a restatement. *)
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

(* Weld cascade adapter: the content limb cast here plugs directly into
   the Hconv position of u5c_ln2_weld_cascade; together with the Hdock
   joint the canonical Amod face is reached (both welds of the slot-4
   limb done end to end). *)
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

(* ============================================================ *)
(* Section 4. Extraction and assumption audit.                  *)
(* ============================================================ *)

Separate Extraction u5c_ln2_seam4_sread u5c_ln2_seam4_sread_form
  u5c_ln2_seam4_sline_form u5c_ln2_seam4_content
  u5c_ln2_seam4_fills_slot4 u5c_ln2_seam4_to_weld.

Print Assumptions u5c_ln2_seam4_q_den_coeff.
Print Assumptions u5c_ln2_seam4_sread.
Print Assumptions u5c_ln2_seam4_sread_form.
Print Assumptions u5c_ln2_seam4_sline_form.
Print Assumptions u5c_ln2_seam4_content.
Print Assumptions u5c_ln2_seam4_fills_slot4.
Print Assumptions u5c_ln2_seam4_to_weld.
