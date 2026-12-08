(* ========================================================================= *)
(* Mission:        Carrier conversion toolbox for the Set-layer order and    *)
(*                 equality carriers.  Six families: (1) NleS/NltS/NeqS      *)
(*                 bridges; (2) the N-to-Q injection injN with injectivity,  *)
(*                 monotonicity and arithmetic; (3) QleS/QeqS/QltS bridges   *)
(*                 to the standard faces; (4) inverse and product           *)
(*                 elimination for Q; (5) the rational power Qpow_N;        *)
(*                 (6) the base power bpw and the BoolEq reflection.         *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Lia), C0_SetOrderQ.                               *)
(* References:     Boolean-reflection methodology; stdlib carrier           *)
(*                 definitions (Qle_bool, Qeq_bool, inject_Z, Qle, Qeq).    *)
(* Constructivity: Zero assumption imports, zero proof abandonment, all carriers        *)
(*                 Set-held.  The                                           *)
(*                 stdlib iff lemmas Qle_bool_iff and Qeq_bool_iff are not  *)
(*                 used anywhere: every transfer closes from the unfolded   *)
(*                 Z.eqb / Z.leb cross-product definitions via lia, ring,   *)
(*                 or structural induction.  Lemmas with Set conclusions    *)
(*                 end in Defined; lemmas whose conclusion is a Prop face   *)
(*                 (x <= y, x == y, boolean equality) end in Qed as         *)
(*                 extraction-erased conversion bridges, each registered    *)
(*                 with an inline reason.  injN and bpw duplicate the       *)
(*                 definition bodies of the insertion-stability leaf by     *)
(*                 design, so that leaf can migrate to this toolbox with a  *)
(*                 pure Require swap.                                       *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q . "" pn0_carrier_toolbox.v                             *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Lia.
Require Import C0_SetOrderQ.

Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* 1. Boolean-Criteria Primitives (Qle_bool / Qeq_bool Cross Products)      *)
(*                                                                           *)
(* Qle_bool x y unfolds to Z.leb (Qnum x * QDen y) (Qnum y * QDen x) and     *)
(* Qeq_bool x y to the Z.eqb twin; Qle and Qeq are the same cross products  *)
(* without the boolean wrapper.  These four primitives are the only route   *)
(* between the standard faces and the boolean criteria in this file.        *)
(* ------------------------------------------------------------------------- *)

Lemma ctb_Qle_eqb : forall x y : Q, (x <= y)%Q -> Qle_bool x y = true.
Proof.
  intros x y H. unfold Qle_bool. apply Z.leb_le. exact H.
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

Lemma ctb_eqb_Qle : forall x y : Q, Qle_bool x y = true -> (x <= y)%Q.
Proof.
  intros x y H. unfold Qle_bool in H. apply Z.leb_le in H. exact H.
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

Lemma ctb_Qeq_eqb : forall x y : Q, (x == y)%Q -> Qeq_bool x y = true.
Proof.
  intros x y H. unfold Qeq_bool. apply Z.eqb_eq. exact H.
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

Lemma ctb_eqb_Qeq : forall x y : Q, Qeq_bool x y = true -> (x == y)%Q.
Proof.
  intros x y H. unfold Qeq_bool in H. apply Z.eqb_eq in H. exact H.
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

(* ------------------------------------------------------------------------- *)
(* 2. QleS / QeqS / QltS Carrier Intro-Elim (both directions per face)      *)
(* ------------------------------------------------------------------------- *)

Lemma ctb_qles_intro : forall x y : Q, (x <= y)%Q -> QleS x y.
Proof.
  intros x y H. unfold QleS.
  destruct (Qle_bool x y) eqn:E.
  - exact (booleq_refl true).
  - exfalso. pose proof (ctb_Qle_eqb x y H) as E2. rewrite E in E2. discriminate E2.
Defined.

Lemma ctb_qles_elim : forall x y : Q, QleS x y -> (x <= y)%Q.
Proof.
  intros x y H.
  assert (Hb : Qle_bool x y = true) by (destruct H; reflexivity).
  exact (ctb_eqb_Qle x y Hb).
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

Lemma ctb_qeqs_intro : forall x y : Q, (x == y)%Q -> QeqS x y.
Proof.
  intros x y H. unfold QeqS.
  destruct (Qeq_bool x y) eqn:E.
  - exact (booleq_refl true).
  - exfalso. pose proof (ctb_Qeq_eqb x y H) as E2. rewrite E in E2. discriminate E2.
Defined.

Lemma ctb_qeqs_elim : forall x y : Q, QeqS x y -> (x == y)%Q.
Proof.
  intros x y H.
  assert (Hb : Qeq_bool x y = true) by (destruct H; reflexivity).
  exact (ctb_eqb_Qeq x y Hb).
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

Lemma ctb_qlts_intro : forall x y : Q, (x < y)%Q -> QltS x y.
Proof.
  intros x y H. unfold QltS.
  destruct (Qle_bool y x) eqn:E.
  - exfalso. unfold Qle_bool in E. apply Z.leb_le in E.
    unfold Qlt in H. exact (Qlt_not_le _ _ H E).
  - exact (booleq_refl true).
Defined.

Lemma ctb_qlts_elim : forall x y : Q, QltS x y -> (x < y)%Q.
Proof.
  intros x y H.
  assert (Hb : negb (Qle_bool y x) = true) by (destruct H; reflexivity).
  destruct (Qle_bool y x) eqn:E; simpl in Hb.
  - discriminate Hb.
  - unfold Qle_bool in E. apply Z.leb_gt in E. unfold Qlt. exact E.
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

Lemma ctb_qlts_leb_false : forall x y : Q, QltS x y -> Qle_bool y x = false.
Proof.
  intros x y H.
  assert (Hb : negb (Qle_bool y x) = true) by (destruct H; reflexivity).
  destruct (Qle_bool y x) eqn:E; simpl in Hb.
  - discriminate Hb.
  - reflexivity.
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

Lemma ctb_leb_false_qlts : forall x y : Q, Qle_bool y x = false -> QltS x y.
Proof.
  intros x y H. unfold QltS. rewrite H. exact (booleq_refl true).
Defined.

Lemma ctb_qles_leb_true : forall x y : Q, QleS x y -> Qle_bool x y = true.
Proof.
  intros x y H. destruct H; reflexivity.
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

Lemma ctb_leb_true_qles : forall x y : Q, Qle_bool x y = true -> QleS x y.
Proof.
  intros x y H. unfold QleS. rewrite H. exact (booleq_refl true).
Defined.

Lemma ctb_qeqs_eqb_true : forall x y : Q, QeqS x y -> Qeq_bool x y = true.
Proof.
  intros x y H. destruct H; reflexivity.
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

Lemma ctb_eqb_true_qeqs : forall x y : Q, Qeq_bool x y = true -> QeqS x y.
Proof.
  intros x y H. unfold QeqS. rewrite H. exact (booleq_refl true).
Defined.

(* Cross-product normal form of QeqS, for consumers that reason on Qnum/Qden. *)

Lemma ctb_qeqs_num_den : forall x y : Q,
  QeqS x y -> (Qnum x * QDen y = Qnum y * QDen x)%Z.
Proof.
  intros x y H. pose proof (ctb_qeqs_elim x y H) as E. unfold Qeq in E. exact E.
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

Lemma ctb_num_den_qeqs : forall x y : Q,
  (Qnum x * QDen y = Qnum y * QDen x)%Z -> QeqS x y.
Proof.
  intros x y H. apply ctb_qeqs_intro. unfold Qeq. exact H.
Defined.

(* ------------------------------------------------------------------------- *)
(* 3. NleS / NltS / NeqS Family: Prop Faces, Boolean Criteria, Reflection   *)
(* ------------------------------------------------------------------------- *)

Lemma ctb_nles_intro : forall x y : N, (x <= y)%N -> NleS x y.
Proof.
  intros x y H. unfold NleS.
  destruct (N.leb x y) eqn:E.
  - exact (booleq_refl true).
  - exfalso. pose proof (proj2 (N.leb_le x y) H) as E2.
    rewrite E in E2. discriminate E2.
Defined.

Lemma ctb_nles_elim : forall x y : N, NleS x y -> (x <= y)%N.
Proof.
  intros x y H.
  assert (Hb : N.leb x y = true) by (destruct H; reflexivity).
  exact (proj1 (N.leb_le x y) Hb).
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

Lemma ctb_nlt_intro : forall x y : N, (x < y)%N -> NltS x y.
Proof.
  intros x y H. unfold NltS.
  destruct (N.ltb x y) eqn:E.
  - exact (booleq_refl true).
  - exfalso. pose proof (proj2 (N.ltb_lt x y) H) as E2.
    rewrite E in E2. discriminate E2.
Defined.

Lemma ctb_nlt_elim : forall x y : N, NltS x y -> (x < y)%N.
Proof.
  intros x y H.
  assert (Hb : N.ltb x y = true) by (destruct H; reflexivity).
  exact (proj1 (N.ltb_lt x y) Hb).
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

Lemma ctb_neq_intro : forall x y : N, x = y -> NeqS x y.
Proof.
  intros x y H. unfold NeqS. rewrite H, N.eqb_refl. exact (booleq_refl true).
Defined.

Lemma ctb_neq_elim : forall x y : N, NeqS x y -> x = y.
Proof.
  intros x y H.
  assert (Hb : N.eqb x y = true) by (destruct H; reflexivity).
  exact (proj1 (N.eqb_eq x y) Hb).
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

(* Boolean criteria: the carrier is literally the boolean witness, so the    *)
(* two directions below are the reflection core of the whole family.        *)

Lemma ctb_nles_leb : forall x y : N, NleS x y -> N.leb x y = true.
Proof.
  intros x y H. destruct H; reflexivity.
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

Lemma ctb_leb_nles : forall x y : N, N.leb x y = true -> NleS x y.
Proof.
  intros x y H. unfold NleS. rewrite H. exact (booleq_refl true).
Defined.

Lemma ctb_nlt_ltb : forall x y : N, NltS x y -> N.ltb x y = true.
Proof.
  intros x y H. destruct H; reflexivity.
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

Lemma ctb_ltb_nlt : forall x y : N, N.ltb x y = true -> NltS x y.
Proof.
  intros x y H. unfold NltS. rewrite H. exact (booleq_refl true).
Defined.

(* False-boolean forms: the failed comparison transfers to the flipped order. *)

Lemma ctb_leb_false_nlt : forall x y : N, N.leb x y = false -> NltS y x.
Proof.
  intros x y H. apply ctb_nlt_intro. exact (proj1 (N.leb_gt x y) H).
Defined.

Lemma ctb_ltb_false_nles : forall x y : N, N.ltb x y = false -> NleS y x.
Proof.
  intros x y H.
  destruct (N.leb y x) eqn:E2.
  - exact (ctb_leb_nles y x E2).
  - exfalso. pose proof (proj1 (N.leb_gt y x) E2) as Hlt.
    pose proof (proj2 (N.ltb_lt x y) Hlt) as E3.
    rewrite E3 in H. discriminate H.
Defined.

(* Reflection corollaries of the family. *)

Lemma ctb_nles_refl : forall x : N, NleS x x.
Proof.
  intros x. apply ctb_nles_intro. apply N.le_refl.
Defined.

Lemma ctb_neq_refl : forall x : N, NeqS x x.
Proof.
  intros x. apply ctb_neq_intro. reflexivity.
Defined.

(* ------------------------------------------------------------------------- *)
(* 4. BoolEq Reflection Family                                              *)
(* ------------------------------------------------------------------------- *)

Lemma ctb_booleq_to_eq : forall b1 b2 : bool, BoolEq b1 b2 -> b1 = b2.
Proof.
  intros b1 b2 H. destruct H. reflexivity.
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

Lemma ctb_eq_to_booleq : forall b1 b2 : bool, b1 = b2 -> BoolEq b1 b2.
Proof.
  intros b1 b2 H. rewrite H. exact (booleq_refl b2).
Defined.

(* ------------------------------------------------------------------------- *)
(* 5. QneS Carrier and Q Inverse / Product Elimination                      *)
(*                                                                           *)
(* QneS x y is the Set carrier of the rational disequality ~ x == y,        *)
(* mirroring ZneS of C0_SetOrderQ.                                          *)
(* ------------------------------------------------------------------------- *)

Definition QneS (x y : Q) : Set := BoolEq (negb (Qeq_bool x y)) true.

Lemma ctb_qnes_intro : forall x y : Q, Qeq_bool x y = false -> QneS x y.
Proof.
  intros x y H. unfold QneS. rewrite H. exact (booleq_refl true).
Defined.

Lemma ctb_qnes_elim : forall x y : Q, QneS x y -> Qeq_bool x y = false.
Proof.
  intros x y H.
  assert (Hb : negb (Qeq_bool x y) = true) by (destruct H; reflexivity).
  destruct (Qeq_bool x y) eqn:E; simpl in Hb.
  - discriminate Hb.
  - reflexivity.
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

Lemma ctb_ne_qnes : forall x y : Q, ~ (x == y)%Q -> QneS x y.
Proof.
  intros x y H. apply ctb_qnes_intro.
  destruct (Qeq_bool x y) eqn:E.
  - exfalso. apply H. exact (ctb_eqb_Qeq x y E).
  - reflexivity.
Defined.

Lemma ctb_qnes_ne : forall x y : Q, QneS x y -> ~ (x == y)%Q.
Proof.
  intros x y H Hc.
  pose proof (ctb_qnes_elim x y H) as E1.
  pose proof (ctb_Qeq_eqb x y Hc) as E2.
  rewrite E2 in E1. discriminate E1.
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

(* One-over-z is pointwise Qinv, unconditionally: both sides vanish at z = 0. *)

Lemma ctb_qdiv_is_qinv : forall z : Q, QeqS (1 / z) (Qinv z).
Proof.
  intro z. apply ctb_qeqs_intro. unfold Qdiv. apply Qmult_1_l.
Defined.

Lemma ctb_qinv_linv : forall z : Q, QneS z 0 -> QeqS (z * (1 / z)) 1.
Proof.
  intros z Hz. apply ctb_qeqs_intro.
  pose proof (ctb_qeqs_elim _ _ (ctb_qdiv_is_qinv z)) as E.
  rewrite E. apply Qmult_inv_r. exact (ctb_qnes_ne z 0 Hz).
Defined.

Lemma ctb_qinv_rinv : forall z : Q, QneS z 0 -> QeqS ((1 / z) * z) 1.
Proof.
  intros z Hz. apply ctb_qeqs_intro.
  pose proof (ctb_qeqs_elim _ _ (ctb_qdiv_is_qinv z)) as E.
  rewrite E, (Qmult_comm (Qinv z) z).
  apply Qmult_inv_r. exact (ctb_qnes_ne z 0 Hz).
Defined.

(* Splitting a product denominator holds unconditionally in Q: the boolean   *)
(* cross product of Qeq is insensitive to unreduced numerators.             *)

Lemma ctb_qinv_split_prod : forall x y : Q, QeqS (1 / (x * y)) ((1 / x) * (1 / y)).
Proof.
  intros x y. apply ctb_qeqs_intro.
  pose proof (ctb_qeqs_elim _ _ (ctb_qdiv_is_qinv (x * y))) as E1.
  pose proof (ctb_qeqs_elim _ _ (ctb_qdiv_is_qinv x)) as E2.
  pose proof (ctb_qeqs_elim _ _ (ctb_qdiv_is_qinv y)) as E3.
  rewrite E1, E2, E3. apply Qinv_mult_distr.
Defined.

Lemma ctb_qinv_split_prod_sym : forall x y : Q, QeqS ((1 / x) * (1 / y)) (1 / (x * y)).
Proof.
  intros x y. apply ctb_qeqs_intro. symmetry.
  exact (ctb_qeqs_elim _ _ (ctb_qinv_split_prod x y)).
Defined.

(* A product vanishing forces the vanishing of its one nonzero factor. *)

Lemma ctb_qmul_eq0_l : forall x y : Q, QneS y 0 -> QeqS (x * y) 0 -> QeqS x 0.
Proof.
  intros x y Hy Hxy.
  pose proof (ctb_qnes_ne y 0 Hy) as Hy0.
  pose proof (ctb_qeqs_elim _ _ Hxy) as Hc.
  pose proof (Qmult_inv_r y Hy0) as Hi.
  assert (E2 : (x * y * Qinv y == x)%Q).
  { rewrite <- Qmult_assoc, Hi. apply Qmult_1_r. }
  rewrite Hc in E2.
  apply ctb_qeqs_intro. rewrite <- E2. apply Qmult_0_l.
Defined.

Lemma ctb_qmul_eq0_r : forall x y : Q, QneS x 0 -> QeqS (x * y) 0 -> QeqS y 0.
Proof.
  intros x y Hx Hxy.
  pose proof (ctb_qeqs_elim _ _ Hxy) as Hc.
  rewrite (Qmult_comm x y) in Hc.
  exact (ctb_qmul_eq0_l y x Hx (ctb_qeqs_intro _ _ Hc)).
Defined.

Lemma ctb_qmul_nz : forall x y : Q, QneS x 0 -> QneS y 0 -> QneS (x * y) 0.
Proof.
  intros x y Hx Hy. unfold QneS.
  destruct (Qeq_bool (x * y) 0) eqn:E.
  - exfalso.
    pose proof (ctb_eqb_Qeq (x * y) 0 E) as Hc.
    pose proof (ctb_qeqs_elim _ _ (ctb_qmul_eq0_l x y Hy (ctb_qeqs_intro _ _ Hc))) as Hx0.
    pose proof (ctb_qnes_elim x 0 Hx) as Ex.
    pose proof (ctb_Qeq_eqb x 0 Hx0) as E2.
    rewrite E2 in Ex. discriminate Ex.
  - exact (booleq_refl true).
Defined.

Lemma ctb_qinv_rinv_prod :
  forall x y : Q, QneS x 0 -> QneS y 0 -> QeqS ((1 / (x * y)) * (x * y)) 1.
Proof.
  intros x y Hx Hy.
  exact (ctb_qinv_rinv (x * y) (ctb_qmul_nz x y Hx Hy)).
Defined.

(* ------------------------------------------------------------------------- *)
(* 6. injN Family: Injection, Monotonicity, Pins, Arithmetic                *)
(* ------------------------------------------------------------------------- *)

Definition injN (n : N) : Q := inject_Z (Z.of_N n).

Definition bpw (b n : N) : Q := inject_Z (Z.of_N (N.pow b n)).

Lemma ctb_injN_num : forall n : N, Qnum (injN n) = Z.of_N n.
Proof.
  intro n. unfold injN. reflexivity.
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

Lemma ctb_injN_den : forall n : N, Qden (injN n) = 1%positive.
Proof.
  intro n. unfold injN. reflexivity.
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

Lemma ctb_injN_eq_z : forall a b : N, (injN a == injN b)%Q -> (Z.of_N a = Z.of_N b)%Z.
Proof.
  intros a b H. unfold Qeq, injN, inject_Z in H. simpl in H. lia.
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

Lemma ctb_injN_eq_inj : forall a b : N, (injN a == injN b)%Q -> a = b.
Proof.
  intros a b H. apply (N2Z.inj a b). exact (ctb_injN_eq_z a b H).
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

Lemma ctb_injN_inj : forall a b : N, injN a = injN b -> a = b.
Proof.
  intros a b H.
  assert (Hq : (injN a == injN b)%Q) by (rewrite H; reflexivity).
  exact (ctb_injN_eq_inj a b Hq).
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

(* Order preservation, both directions. *)

Lemma ctb_injN_le_intro : forall a b : N, (a <= b)%N -> QleS (injN a) (injN b).
Proof.
  intros a b H.
  assert (P : (injN a <= injN b)%Q).
  { unfold injN, Qle, inject_Z. simpl.
    pose proof (proj1 (N2Z.inj_le a b) H). lia. }
  unfold QleS. destruct (Qle_bool (injN a) (injN b)) eqn:E.
  - exact (booleq_refl true).
  - exfalso. pose proof (ctb_Qle_eqb (injN a) (injN b) P) as E2.
    rewrite E in E2. discriminate E2.
Defined.

Lemma ctb_injN_le_elim : forall a b : N, QleS (injN a) (injN b) -> (a <= b)%N.
Proof.
  intros a b H.
  pose proof (ctb_qles_elim (injN a) (injN b) H) as P.
  unfold injN, Qle, inject_Z in P. simpl in P.
  apply (proj2 (N2Z.inj_le a b)). lia.
Qed. (* Qed: pure Prop-direction bridge; proof only, erased at extraction. *)

(* Positivity and pins. *)

Lemma ctb_injN_nonneg : forall n : N, QleS 0 (injN n).
Proof.
  intro n.
  assert (Hz : (0 <= Z.of_N n)%Z) by exact (N2Z.is_nonneg n).
  assert (P : (0 <= injN n)%Q).
  { unfold injN, Qle, inject_Z. simpl. lia. }
  unfold QleS. destruct (Qle_bool 0 (injN n)) eqn:E.
  - exact (booleq_refl true).
  - exfalso. pose proof (ctb_Qle_eqb 0 (injN n) P) as E2.
    rewrite E in E2. discriminate E2.
Defined.

Lemma ctb_injN_0 : QeqS (injN 0%N) 0.
Proof.
  apply ctb_qeqs_intro. unfold injN. reflexivity.
Defined.

Lemma ctb_injN_1 : QeqS (injN 1%N) 1.
Proof.
  apply ctb_qeqs_intro. unfold injN. reflexivity.
Defined.

Lemma ctb_injN_pos_intro : forall a : N, (0 < a)%N -> QltS 0 (injN a).
Proof.
  intros a H.
  assert (Hz : (0 < Z.of_N a)%Z) by exact (proj1 (N2Z.inj_lt 0%N a) H).
  assert (P : (0 < injN a)%Q).
  { unfold injN, Qlt, inject_Z. simpl. lia. }
  unfold QltS. destruct (Qle_bool (injN a) 0) eqn:E.
  - exfalso. unfold Qle_bool in E. apply Z.leb_le in E.
    unfold injN, inject_Z in E. simpl in E.
    unfold Qlt in P. unfold injN, inject_Z in P. simpl in P. lia.
  - exact (booleq_refl true).
Defined.

Lemma ctb_injN_ge1_intro : forall b : N, NleS 1%N b -> QleS 1 (injN b).
Proof.
  intros b H.
  assert (Hz : (1 <= Z.of_N b)%Z)
    by exact (proj1 (N2Z.inj_le 1%N b) (ctb_nles_elim 1%N b H)).
  assert (P : (1 <= injN b)%Q).
  { unfold injN, Qle, inject_Z. simpl. lia. }
  unfold QleS. destruct (Qle_bool 1 (injN b)) eqn:E.
  - exact (booleq_refl true).
  - exfalso. pose proof (ctb_Qle_eqb 1 (injN b) P) as E2.
    rewrite E in E2. discriminate E2.
Defined.

(* Arithmetic: addition and predecessor-of-positive. *)

Lemma ctb_injN_add : forall a b : N, QeqS (injN (a + b)%N) (injN a + injN b).
Proof.
  intros a b. apply ctb_qeqs_intro. unfold injN.
  rewrite <- inject_Z_plus, <- N2Z.inj_add. reflexivity.
Defined.

Lemma ctb_injN_sub_eq : forall b : N, NleS 1%N b -> QeqS (injN (b - 1)%N) (injN b - 1).
Proof.
  intros b H.
  pose proof (ctb_injN_add (b - 1)%N 1%N) as Hadd.
  pose proof (ctb_qeqs_elim _ _ Hadd) as Hp.
  rewrite (N.sub_add 1%N b (ctb_nles_elim 1%N b H)) in Hp.
  pose proof (ctb_qeqs_elim _ _ ctb_injN_1) as H1.
  rewrite H1 in Hp.
  apply ctb_qeqs_intro. rewrite Hp. ring.
Defined.

(* ------------------------------------------------------------------------- *)
(* 7. Qpow_N Family: Exponent Addition, Monotonicity, N.pow/injN Compat     *)
(* ------------------------------------------------------------------------- *)

Lemma ctb_Qpow_N_add :
  forall (q : Q) (k1 k2 : N), QneS q 0 ->
    QeqS (Qpow_N q (k1 + k2)%N) (Qpow_N q k1 * Qpow_N q k2).
Proof.
  intros q k1 k2 Hq.
  pose proof (ctb_qnes_ne q 0 Hq) as Hq0.
  apply ctb_qeqs_intro. unfold Qpow_N.
  rewrite N2Z.inj_add.
  rewrite (Qpower_plus q (Z.of_N k1) (Z.of_N k2) Hq0).
  reflexivity.
Defined.

(* Monotonicity in the base.  The strict positivity of the SMALLER base is   *)
(* required: for u = -1, v = 2 and k = 2 one has u <= v and 0 < v but        *)
(* Qpow_N u k > Qpow_N v k, so 0 < u is the honest premise.                 *)
Lemma ctb_Qpow_N_mono :
  forall (u v : Q) (k : N), QltS 0 u -> QleS u v -> QleS (Qpow_N u k) (Qpow_N v k).
Proof.
  intros u v k Hu Huv.
  pose proof (ctb_qlts_elim _ _ Hu) as Pu.
  pose proof (ctb_qles_elim _ _ Huv) as Puv.
  pose proof (Qlt_le_trans 0 u v Pu Puv) as Pvp.
  pose proof (Qlt_le_weak 0 v Pvp) as Pv.
  assert (Punz : ~ u == 0).
  { intro Hc. rewrite Hc in Pu. exact (Qlt_not_le 0 0 Pu (Qle_refl 0)). }
  assert (Pvnz : ~ v == 0).
  { intro Hc. rewrite Hc in Pvp. exact (Qlt_not_le 0 0 Pvp (Qle_refl 0)). }
  induction k as [| k IH] using N.peano_rect.
  - assert (P : (Qpow_N u 0%N <= Qpow_N v 0%N)%Q).
    { pose proof (ctb_qeqs_elim _ _ (Qpow_N_0 u)) as H0u.
      pose proof (ctb_qeqs_elim _ _ (Qpow_N_0 v)) as H0v.
      rewrite H0u, H0v. apply Qle_refl. }
    exact (ctb_qles_intro _ _ P).
  - pose proof (ctb_qles_elim _ _ IH) as Pih.
    assert (E1 : Qpow_N u (N.succ k) == Qpow_N u k * u).
    { unfold Qpow_N. rewrite <- N.add_1_r, N2Z.inj_add.
      change (Z.of_N 1%N) with 1%Z.
      rewrite (Qpower_plus u (Z.of_N k) 1%Z Punz), Qpower_1_r. reflexivity. }
    assert (E2 : Qpow_N v (N.succ k) == Qpow_N v k * v).
    { unfold Qpow_N. rewrite <- N.add_1_r, N2Z.inj_add.
      change (Z.of_N 1%N) with 1%Z.
      rewrite (Qpower_plus v (Z.of_N k) 1%Z Pvnz), Qpower_1_r. reflexivity. }
    assert (Pr : (Qpow_N u k * u <= Qpow_N v k * v)%Q).
    { eapply Qle_trans.
      - apply Qmult_le_compat_r; [exact Pih | exact (Qlt_le_weak 0 u Pu)].
      - rewrite (Qmult_comm (Qpow_N v k) u), (Qmult_comm (Qpow_N v k) v).
        apply Qmult_le_compat_r;
          [exact Puv | exact (Qpower_0_le v (Z.of_N k) Pv)]. }
    rewrite <- E1, <- E2 in Pr.
    exact (ctb_qles_intro _ _ Pr).
Defined.

(* Compatibility with N.pow and injN: definitional identity on the bpw side. *)

Lemma ctb_bpw_eq_injN_pow : forall b n : N, QeqS (bpw b n) (injN (N.pow b n)).
Proof.
  intros b n. apply ctb_qeqs_intro. unfold bpw, injN. reflexivity.
Defined.

Lemma ctb_bpw_Qpow_N : forall b n : N, QeqS (bpw b n) (Qpow_N (injN b) n).
Proof.
  intros b n. apply ctb_qeqs_intro. unfold bpw, injN, Qpow_N.
  rewrite N2Z.inj_pow.
  apply Zpower_Qpower. apply N2Z.is_nonneg.
Defined.

Lemma ctb_Qpow_N_injN_pow : forall b n : N, QeqS (Qpow_N (injN b) n) (injN (N.pow b n)).
Proof.
  intros b n.
  exact (QeqS_trans _ _ _ (QeqS_sym _ _ (ctb_bpw_Qpow_N b n)) (ctb_bpw_eq_injN_pow b n)).
Defined.

(* ------------------------------------------------------------------------- *)
(* 8. bpw Family: Positivity, Monotonicity, Exponent Arithmetic             *)
(* ------------------------------------------------------------------------- *)

Lemma ctb_bpw_ge1 : forall b n : N, NleS 2%N b -> QleS 1 (bpw b n).
Proof.
  intros b n Hb.
  assert (Hb0 : b <> 0%N) by (pose proof (ctb_nles_elim 2%N b Hb); lia).
  pose proof (N.pow_le_mono_r b 0%N n Hb0 (N.le_0_l n)) as Hm.
  rewrite N.pow_0_r in Hm.
  assert (Hz : (1 <= Z.of_N (N.pow b n))%Z)
    by exact (proj1 (N2Z.inj_le 1%N (N.pow b n)) Hm).
  apply ctb_qles_intro. unfold bpw, Qle, inject_Z. simpl. lia.
Defined.

Lemma ctb_bpw_pos : forall b n : N, NleS 2%N b -> QltS 0 (bpw b n).
Proof.
  intros b n Hb.
  assert (H01 : (0 < 1)%Q) by (unfold Qlt; simpl; lia).
  apply ctb_qlts_intro.
  exact (Qlt_le_trans 0 1 (bpw b n) H01 (ctb_qles_elim _ _ (ctb_bpw_ge1 b n Hb))).
Defined.

Lemma ctb_bpw_nz : forall b n : N, NleS 2%N b -> QneS (bpw b n) 0.
Proof.
  intros b n Hb. apply ctb_ne_qnes. intro Hc.
  pose proof (ctb_qlts_elim _ _ (ctb_bpw_pos b n Hb)) as Pp.
  rewrite Hc in Pp.
  apply (Qlt_not_le 0 0 Pp). apply Qle_refl.
Defined.

Lemma ctb_bpw_mono :
  forall (b M s : N), NleS 2%N b -> NleS M s -> QleS (bpw b M) (bpw b s).
Proof.
  intros b M s Hb HM.
  assert (Hb0 : b <> 0%N) by (pose proof (ctb_nles_elim 2%N b Hb); lia).
  pose proof (N.pow_le_mono_r b M s Hb0 (ctb_nles_elim M s HM)) as Hp.
  assert (Hz : (Z.of_N (N.pow b M) <= Z.of_N (N.pow b s))%Z)
    by exact (proj1 (N2Z.inj_le (N.pow b M) (N.pow b s)) Hp).
  apply ctb_qles_intro. unfold bpw, Qle, inject_Z. simpl. lia.
Defined.

Lemma ctb_bpw_0 : forall b : N, QeqS (bpw b 0%N) 1.
Proof.
  intro b. apply ctb_qeqs_intro. unfold bpw. reflexivity.
Defined.

Lemma ctb_bpw_add : forall (b n m : N), QeqS (bpw b (n + m)%N) (bpw b n * bpw b m).
Proof.
  intros b n m. apply ctb_qeqs_intro. unfold bpw.
  rewrite N.pow_add_r, N2Z.inj_mul, inject_Z_mult. reflexivity.
Defined.

Lemma ctb_bpw_succ : forall b n : N, QeqS (bpw b (N.succ n)) (bpw b n * injN b).
Proof.
  intros b n. apply ctb_qeqs_intro. unfold bpw, injN.
  pose proof (N.pow_succ_r b n (N.le_0_l n)) as Hp.
  rewrite Hp, (N.mul_comm b (N.pow b n)), N2Z.inj_mul, inject_Z_mult. reflexivity.
Defined.

(* ------------------------------------------------------------------------- *)
(* 9. Assumption Audit: Every Delivered Lemma                               *)
(* ------------------------------------------------------------------------- *)

Print Assumptions ctb_Qle_eqb.
Print Assumptions ctb_eqb_Qle.
Print Assumptions ctb_Qeq_eqb.
Print Assumptions ctb_eqb_Qeq.
Print Assumptions ctb_qles_intro.
Print Assumptions ctb_qles_elim.
Print Assumptions ctb_qeqs_intro.
Print Assumptions ctb_qeqs_elim.
Print Assumptions ctb_qlts_intro.
Print Assumptions ctb_qlts_elim.
Print Assumptions ctb_qlts_leb_false.
Print Assumptions ctb_leb_false_qlts.
Print Assumptions ctb_qles_leb_true.
Print Assumptions ctb_leb_true_qles.
Print Assumptions ctb_qeqs_eqb_true.
Print Assumptions ctb_eqb_true_qeqs.
Print Assumptions ctb_qeqs_num_den.
Print Assumptions ctb_num_den_qeqs.
Print Assumptions ctb_nles_intro.
Print Assumptions ctb_nles_elim.
Print Assumptions ctb_nlt_intro.
Print Assumptions ctb_nlt_elim.
Print Assumptions ctb_neq_intro.
Print Assumptions ctb_neq_elim.
Print Assumptions ctb_nles_leb.
Print Assumptions ctb_leb_nles.
Print Assumptions ctb_nlt_ltb.
Print Assumptions ctb_ltb_nlt.
Print Assumptions ctb_leb_false_nlt.
Print Assumptions ctb_ltb_false_nles.
Print Assumptions ctb_nles_refl.
Print Assumptions ctb_neq_refl.
Print Assumptions ctb_booleq_to_eq.
Print Assumptions ctb_eq_to_booleq.
Print Assumptions ctb_qnes_intro.
Print Assumptions ctb_qnes_elim.
Print Assumptions ctb_ne_qnes.
Print Assumptions ctb_qnes_ne.
Print Assumptions ctb_qdiv_is_qinv.
Print Assumptions ctb_qinv_linv.
Print Assumptions ctb_qinv_rinv.
Print Assumptions ctb_qinv_split_prod.
Print Assumptions ctb_qinv_split_prod_sym.
Print Assumptions ctb_qmul_eq0_l.
Print Assumptions ctb_qmul_eq0_r.
Print Assumptions ctb_qmul_nz.
Print Assumptions ctb_qinv_rinv_prod.
Print Assumptions ctb_injN_num.
Print Assumptions ctb_injN_den.
Print Assumptions ctb_injN_inj.
Print Assumptions ctb_injN_eq_z.
Print Assumptions ctb_injN_eq_inj.
Print Assumptions ctb_injN_le_intro.
Print Assumptions ctb_injN_le_elim.
Print Assumptions ctb_injN_nonneg.
Print Assumptions ctb_injN_0.
Print Assumptions ctb_injN_1.
Print Assumptions ctb_injN_pos_intro.
Print Assumptions ctb_injN_ge1_intro.
Print Assumptions ctb_injN_add.
Print Assumptions ctb_injN_sub_eq.
Print Assumptions ctb_Qpow_N_add.
Print Assumptions ctb_Qpow_N_mono.
Print Assumptions ctb_bpw_eq_injN_pow.
Print Assumptions ctb_bpw_Qpow_N.
Print Assumptions ctb_Qpow_N_injN_pow.
Print Assumptions ctb_bpw_ge1.
Print Assumptions ctb_bpw_pos.
Print Assumptions ctb_bpw_nz.
Print Assumptions ctb_bpw_mono.
Print Assumptions ctb_bpw_0.
Print Assumptions ctb_bpw_add.
Print Assumptions ctb_bpw_succ.
