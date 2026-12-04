(* ===================================================================== *)
(* Module   : u5c_zeta2_assembly11                                        *)
(* Mission. At the theta = 1/11 gauge: from four remainder certificates   *)
(*   (threshold NatLe 8 <= m, pointwise cap Hpw, telescoping step Hws,    *)
(*   Hanson entropy C(S m) <= 3^(S m)) build a denominator d (the Q       *)
(*   image of the Hanson lcm of 1..m+1) with 0 <= d, d <= 3^(m+1),        *)
(*   every prefix tail <= (1/4)(1/11)^m, and d^2 * tail < 1. The chain    *)
(*   is a sigT over a right-nested prod of QleT'/QeqT/QltT/NatLe faces;   *)
(*   no Prop component occupies a carrier position.                       *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp, HansonLcm,   *)
(*   abl_z2_itg_carrier, abl_z2_valbridge, abl_dmw2_sharpen_decay,        *)
(*   u5c_zeta2_a1_sign11, u5c_zeta2_a2_tail11, u5c_zeta2_gapB;            *)
(*   Stdlib QArith.QArith/ZArith.ZArith/Arith.Arith/Lia/Setoid.           *)
(* References. dmw2_dc_sep_small abl_dmw2_sharpen_decay:445;              *)
(*   zb2_ib_sep2_closed :321 / zb2_ib_C2_delivered :307                   *)
(*   (u5c_zeta2_a2_tail11); z2d_lcm_le_3pow :370 / zb2gb_natQ_ge0 :50     *)
(*   (u5c_zeta2_gapB); zb2_term :119 / zb2_Isum :125                      *)
(*   (abl_z2_itg_carrier); zb2_ia_W :118 / zb2_ia_Wsum :122 / zb2_ia_C1   *)
(*   :297 (u5c_zeta2_a1_sign11); z2v_C (abl_z2_valbridge:86);             *)
(*   QltT :150 / QleT' :201 / QeqT :227 / qeqT_imp_qeq :249               *)
(*   (S02_CauchyComplete); NatLe :88 / NatLe_drop :97 (S01_BaseRing);     *)
(*   q_pow (S03_QExp:48); hl_lcm_upto (HansonLcm:140); Beukers 1979.      *)
(* Constructivity. Statement face Prop-free; every face Set-carried;      *)
(*   theorem bodies Defined (no Qed face here). Strict order is the       *)
(*   bool-reflect QltT; Q comparisons in proofs pass between Prop and     *)
(*   Set faces only via the S02 bridges; zero axioms/admits/classical.    *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                 *)
(*   u5c_zeta2_assembly11.v (single shot, this directory as workdir; the  *)
(*   ten dependency modules are landed .vo files of the tree root).       *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
From Stdlib Require Import Setoid.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp.
Require Import HansonLcm.
Require Import abl_z2_itg_carrier.
Require Import abl_dmw2_sharpen_decay.
Require Import abl_z2_valbridge.
Require Import u5c_zeta2_a1_sign11.
Require Import u5c_zeta2_a2_tail11.
Require Import u5c_zeta2_gapB.

(* Dependency pieces close Q_scope on exit; this file re-opens it so the
   Q-layer statements are written globally, while nat spots carry local
   %nat annotations. *)
Open Scope Q_scope.

(* ============================================================ *)
(* Sec 0. Carrier layer: the separating denominator embedding and  *)
(* the four-layer zeta(2) supply chain, both pure Set faces.       *)
(* ============================================================ *)

(* Canonical embedding: the Q image of the Hanson lcm of 1..S m
   (the same left side as the gapB final bound z2d_lcm_le_3pow). *)
Definition u5c_z2_dmod (m : nat) : Q :=
  (Z.of_nat (hl_lcm_upto (Datatypes.S m)) # 1)%Q.

(* The supply chain: some denominator d with
   (0) 0 <= d; (1) d <= 3^(m+1); (2) every prefix tail <= (1/4)(1/11)^m;
   (3) d^2 * tail < 1.  Right-nested prod of decidable Set faces. *)
Definition u5c_z2_supply_chain (m M : nat) : Set :=
  sigT (fun d : Q =>
    prod (QleT' 0 d)
      (prod (QleT' d (q_pow 3 (Datatypes.S m)))
        (prod (QleT' (zb2_Isum (Datatypes.S m) M) ((1 # 4) * q_pow (1 # 11) m))
              (QltT (d * d * zb2_Isum (Datatypes.S m) M) 1)))).

(* ============================================================ *)
(* Sec 1. Head conversions: the q_pow vs nat-power bridge, then    *)
(* the two head layers of the chain.                               *)
(* ============================================================ *)

(* Power bridge in the Set equality face QeqT: q_pow at base 3 evaluates
   to the Q image of the nat power, level by level. *)
Lemma u5c_z2_qpow3_eq : forall k : nat,
  QeqT (q_pow 3 k) ((Z.of_nat (3 ^ k) # 1)%Q).
Proof.
  intro k. apply qeq_imp_qeqT.
  induction k as [| k IH].
  - reflexivity.
  - cbn [q_pow Nat.pow]. rewrite IH.
    unfold Qeq. cbn [Qnum Qden Qmult Pos.mul].
    rewrite Nat2Z.inj_mul. reflexivity.
Defined.

(* Head layer (0): the embedded denominator is nonnegative. *)
Theorem u5c_z2_head_d_ge0 : forall m : nat, QleT' 0 (u5c_z2_dmod m).
Proof.
  intro m. unfold u5c_z2_dmod.
  apply Qle_to_QleT'. exact (zb2gb_natQ_ge0 (hl_lcm_upto (Datatypes.S m))).
Defined.

(* Head layer (1): the Hanson entropy bound places the embedding under
   3^(m+1); the nat-power right side is retyped through the power bridge. *)
Theorem u5c_z2_head_d_bound : forall m : nat,
  (z2v_C (Datatypes.S m) <= 3 ^ (Datatypes.S m))%nat ->
  QleT' (u5c_z2_dmod m) (q_pow 3 (Datatypes.S m)).
Proof.
  intros m HC.
  assert (H1 : (1 <= Datatypes.S m)%nat) by lia.
  pose proof (z2d_lcm_le_3pow (Datatypes.S m) H1 HC) as Hq.
  apply Qle_to_QleT'.
  apply (Qle_trans _ ((Z.of_nat (3 ^ Datatypes.S m) # 1)%Q) _).
  - exact (QleT'_to_Qle _ _ Hq).
  - pose proof (qeqT_imp_qeq _ _ (u5c_z2_qpow3_eq (Datatypes.S m))) as Hq3.
    rewrite Hq3. apply Qle_refl.
Defined.

(* ============================================================ *)
(* Sec 1b. Budget piece: the constant face C1 + 1/11 <= 1/4 at     *)
(* the 1/11 gauge, carried in Set and delivered by the tail piece. *)
(* ============================================================ *)

Definition u5c_z2_budget_slot : Set := QleT' (zb2_ia_C1 + (1 # 11)) (1 # 4).

Theorem u5c_z2_budget_limb : u5c_z2_budget_slot.
Proof. exact zb2_ib_C2_delivered. Defined.

(* ============================================================ *)
(* Sec 2. Composition cascade: premise I (d <= 3^(m+1)) together   *)
(* with premise II (tail <= (1/4)(1/11)^m, delivered by the        *)
(* five-certificate closed form of the tail piece) gives the strict  *)
(* separation d^2 * tail < 1 through the sharpened m >= 5 piece.   *)
(* ============================================================ *)

Theorem u5c_z2_weld_cascade : forall (m M : nat),
  (8 <= m)%nat ->
  (forall j : nat, (j <= m * m + 2 * m)%nat ->
     QleT' (zb2_term (Datatypes.S m) j
            * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1))
           ((1 # 11) * q_pow (1 # 11) m)) ->
  (forall J' : nat, QeqT (zb2_ia_Wsum (Datatypes.S J'))
                         (zb2_ia_Wsum J' + zb2_ia_W J')) ->
  (z2v_C (Datatypes.S m) <= 3 ^ (Datatypes.S m))%nat ->
  QltT (u5c_z2_dmod m * u5c_z2_dmod m * zb2_Isum (Datatypes.S m) M) 1.
Proof.
  intros m M Hm Hpw Hws HC.
  assert (Hws' : forall J' : nat,
            zb2_ia_Wsum (Datatypes.S J') == zb2_ia_Wsum J' + zb2_ia_W J').
  { intro J'. apply qeqT_imp_qeq. apply Hws. }
  pose proof (zb2_ib_sep2_closed m M Hm Hpw Hws') as HII.
  pose proof (u5c_z2_head_d_bound m HC) as HI.
  assert (Hm5 : (5 <= m)%nat) by lia.
  exact (dmw2_dc_sep_small m M (u5c_z2_dmod m) Hm5 (u5c_z2_head_d_ge0 m) HI HII).
Defined.

(* ============================================================ *)
(* Sec 3. The remainder certificate slot: the four certificates,   *)
(* Set-carried (threshold and entropy bound in NatLe, pointwise    *)
(* cap in QleT', telescoping step upgraded to the QeqT face).      *)
(* ============================================================ *)

Definition u5c_z2_assembly_slot (m M : nat) : Set :=
  prod (NatLe 8 m)
    (prod (forall j : nat, (j <= m * m + 2 * m)%nat ->
             QleT' (zb2_term (Datatypes.S m) j
                    * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1))
                   ((1 # 11) * q_pow (1 # 11) m))
      (prod (forall J' : nat,
               QeqT (zb2_ia_Wsum (Datatypes.S J'))
                    (zb2_ia_Wsum J' + zb2_ia_W J'))
        (NatLe (z2v_C (Datatypes.S m)) (3 ^ (Datatypes.S m))))).

(* ============================================================ *)
(* Sec 4. Main theorem: the certificate slot inhabits the chain.   *)
(* The witness is the embedded denominator; the four layers fill   *)
(* in from the head layers, the closed tail form, and the cascade. *)
(* ============================================================ *)

Theorem u5c_zeta2_assembly : forall (m M : nat),
  u5c_z2_assembly_slot m M -> u5c_z2_supply_chain m M.
Proof.
  intros m M Hs.
  unfold u5c_z2_assembly_slot in Hs.
  destruct Hs as [Hm8 [Hpw [Hws HM2]]].
  pose proof (NatLe_drop _ _ Hm8) as Hm.
  pose proof (NatLe_drop _ _ HM2) as HC.
  assert (Hws' : forall J' : nat,
            zb2_ia_Wsum (Datatypes.S J') == zb2_ia_Wsum J' + zb2_ia_W J').
  { intro J'. apply qeqT_imp_qeq. apply Hws. }
  exact (existT _ (u5c_z2_dmod m)
    (@pair _ _ (u5c_z2_head_d_ge0 m)
      (@pair _ _ (u5c_z2_head_d_bound m HC)
        (@pair _ _ (zb2_ib_sep2_closed m M Hm Hpw Hws')
               (u5c_z2_weld_cascade m M Hm Hpw Hws HC))))).
Defined.

(* ============================================================ *)
(* Sec 5. Assumption audit: every named face, one line each.       *)
(* ============================================================ *)

Print Assumptions u5c_z2_dmod.
Print Assumptions u5c_z2_supply_chain.
Print Assumptions u5c_z2_qpow3_eq.
Print Assumptions u5c_z2_head_d_ge0.
Print Assumptions u5c_z2_head_d_bound.
Print Assumptions u5c_z2_budget_slot.
Print Assumptions u5c_z2_budget_limb.
Print Assumptions u5c_z2_weld_cascade.
Print Assumptions u5c_z2_assembly_slot.
Print Assumptions u5c_zeta2_assembly.
