(* ===================================================================== *)
(* Module   : u5c_zeta3_assembly                                         *)
(* Mission. Assemble the zeta(3) supply chain: from the three remainder  *)
(*   certificates (threshold NatLe 5 <= m, pointwise cap Hpw, telescoping*)
(*   step Hws) and the Hanson entropy certificate C(S m) <= 3^(S m),     *)
(*   build a denominator d (the Q image of the Hanson lcm of 1..m+1)     *)
(*   with 0 <= d, d <= 3^(m+1), prefix tail <= (1/4)(1/40)^m for every   *)
(*   M, and d^3 * tail < 1; a sigT over a right-nested prod of the       *)
(*   decidable QleT'/QeqT/QltT/NatLe faces, no Prop carrier component.   *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp, HansonLcm,  *)
(*   abl_z2_valbridge, u5c_zeta2_gapB, abl_z3_itg_carrier, abl_z3_decay, *)
(*   abl_z3_tail; Stdlib QArith.QArith/ZArith.ZArith/Arith.Arith/Lia.    *)
(* References. zb3_dc_sep3_small (abl_z3_decay:514); zb3_ib_sep3_closed  *)
(*   :590, zb3_ia_W :413, zb3_ia_Wsum :418 (abl_z3_tail);                *)
(*   z2d_lcm_le_3pow :370, zb2gb_natQ_ge0 :50 (u5c_zeta2_gapB);          *)
(*   z2v_C (abl_z2_valbridge:86); zb3_term :123, zb3_Isum :130           *)
(*   (abl_z3_itg_carrier); QltT :150, QleT' :201, QeqT :227,             *)
(*   qeq_imp_qeqT :233, qeqT_imp_qeq :249 (S02_CauchyComplete);          *)
(*   NatLe :88, NatLe_drop :97, Id :44 (S01_BaseRing); q_pow             *)
(*   (S03_QExp:48); hl_lcm_upto (HansonLcm:140); Beukers 1979.           *)
(* Constructivity. Statement face Prop-free: the three equality faces    *)
(*   in Prop Qeq on the source side (power bridge, weld premise, the two *)
(*   denominator anchors) are mirrored into the decidable QeqT face and  *)
(*   both conjunction carriers are Set prods; every body ends Defined    *)
(*   (no Qed face here); vm_compute confined to concrete numeral pins;   *)
(*   Prop steps in bodies pass only through the S02 bridges; zero        *)
(*   axioms, zero admits, zero classical logic.                          *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                *)
(*   u5c_zeta3_assembly.v (nine landed dependency .vo files).            *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp.
Require Import HansonLcm.
Require Import abl_z2_valbridge.
Require Import u5c_zeta2_gapB.
Require Import abl_z3_itg_carrier.
Require Import abl_z3_decay.
Require Import abl_z3_tail.

(* Dependency pieces close Q_scope on exit; this file re-opens it so the
   Q-layer statements are written globally, while nat spots carry local
   %nat annotations. *)
Open Scope Q_scope.

(* ============================================================ *)
(* Sec 0. Carrier layer: the separating denominator embedding and  *)
(* the four-layer zeta(3) supply chain, both pure Set faces.       *)
(* ============================================================ *)

(* Canonical embedding: the Q image of the Hanson lcm of 1..S m
   (the same left side as the gapB final bound z2d_lcm_le_3pow). *)
Definition u5c_z3_dmod (m : nat) : Q :=
  (Z.of_nat (hl_lcm_upto (Datatypes.S m)) # 1)%Q.

(* The supply chain: some denominator d with
   (0) 0 <= d; (1) d <= 3^(m+1); (2) every prefix tail <= (1/4)(1/40)^m;
   (3) d^3 * tail < 1.  Right-nested prod of decidable Set faces. *)
Definition u5c_z3_supply_chain (m M : nat) : Set :=
  sigT (fun d : Q =>
    prod (QleT' 0 d)
      (prod (QleT' d (q_pow 3 (Datatypes.S m)))
        (prod (QleT' (zb3_Isum (Datatypes.S m) M) ((1 # 4) * q_pow (1 # 40) m))
              (QltT (d * d * d * zb3_Isum (Datatypes.S m) M) 1)))).

(* ============================================================ *)
(* Sec 1. Head conversions: the q_pow vs nat-power bridge, then    *)
(* the two head layers of the chain.                               *)
(* ============================================================ *)

(* Power bridge in the Set equality face QeqT: q_pow at base 3 evaluates
   to the Q image of the nat power, level by level. *)
Lemma u5c_z3_qpow3_eq : forall k : nat,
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
Theorem u5c_z3_head_d_ge0 : forall m : nat, QleT' 0 (u5c_z3_dmod m).
Proof.
  intro m. unfold u5c_z3_dmod.
  apply Qle_to_QleT'. exact (zb2gb_natQ_ge0 (hl_lcm_upto (Datatypes.S m))).
Defined.

(* Head layer (1): the Hanson entropy bound places the embedding under
   3^(m+1); the nat-power right side is retyped through the power bridge. *)
Theorem u5c_z3_head_d_bound : forall m : nat,
  (z2v_C (Datatypes.S m) <= 3 ^ (Datatypes.S m))%nat ->
  QleT' (u5c_z3_dmod m) (q_pow 3 (Datatypes.S m)).
Proof.
  intros m HC.
  assert (H1 : (1 <= Datatypes.S m)%nat) by lia.
  pose proof (z2d_lcm_le_3pow (Datatypes.S m) H1 HC) as Hq.
  apply Qle_to_QleT'.
  apply (Qle_trans _ ((Z.of_nat (3 ^ Datatypes.S m) # 1)%Q) _).
  - exact (QleT'_to_Qle _ _ Hq).
  - pose proof (qeqT_imp_qeq _ _ (u5c_z3_qpow3_eq (Datatypes.S m))) as Hq3.
    rewrite Hq3. apply Qle_refl.
Defined.

(* ============================================================ *)
(* Sec 2. Composition cascade: premise I (d <= 3^(m+1)) together   *)
(* with premise II (tail <= (1/4)(1/40)^m, delivered by the        *)
(* closed form of the tail piece) gives the strict separation      *)
(* d^3 * tail < 1 through the m >= 5 decay piece. The telescoping  *)
(* step certificate rides along in its QeqT mirror; the landed     *)
(* tail piece derives the step internally, so it is not consumed.  *)
(* ============================================================ *)

Theorem u5c_z3_weld_cascade : forall (m M : nat),
  (5 <= m)%nat ->
  (forall j : nat, (j <= m * m + 2 * m)%nat ->
     QleT' (zb3_term (Datatypes.S m) j
            * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1))
           ((1 # 8) * q_pow (1 # 40) m)) ->
  (forall J' : nat, QeqT (zb3_ia_Wsum (Datatypes.S J'))
                         (zb3_ia_Wsum J' + zb3_ia_W J')) ->
  (z2v_C (Datatypes.S m) <= 3 ^ (Datatypes.S m))%nat ->
  QltT (u5c_z3_dmod m * u5c_z3_dmod m * u5c_z3_dmod m
        * zb3_Isum (Datatypes.S m) M) 1.
Proof.
  intros m M Hm Hpw Hws HC.
  pose proof (zb3_ib_sep3_closed m M Hm Hpw) as HII.
  pose proof (u5c_z3_head_d_bound m HC) as HI.
  exact (zb3_dc_sep3_small m M (u5c_z3_dmod m) Hm
           (u5c_z3_head_d_ge0 m) HI HII).
Defined.

(* ============================================================ *)
(* Sec 3. The remainder certificate slot: the four certificates,   *)
(* Set-carried (threshold and entropy bound in NatLe, pointwise    *)
(* cap in QleT', telescoping step in the QeqT face).               *)
(* ============================================================ *)

Definition u5c_z3_assembly_slot (m M : nat) : Set :=
  prod (NatLe 5 m)
    (prod (forall j : nat, (j <= m * m + 2 * m)%nat ->
             QleT' (zb3_term (Datatypes.S m) j
                    * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1))
                   ((1 # 8) * q_pow (1 # 40) m))
      (prod (forall J' : nat,
              QeqT (zb3_ia_Wsum (Datatypes.S J'))
                   (zb3_ia_Wsum J' + zb3_ia_W J'))
        (NatLe (z2v_C (Datatypes.S m)) (3 ^ (Datatypes.S m))))).

(* ============================================================ *)
(* Sec 4. Main theorem: the certificate slot inhabits the chain.   *)
(* The witness is the embedded denominator; the four layers fill   *)
(* in from the head layers, the closed tail form, and the decay    *)
(* piece.                                                          *)
(* ============================================================ *)

Theorem u5c_zeta3_assembly : forall (m M : nat),
  u5c_z3_assembly_slot m M -> u5c_z3_supply_chain m M.
Proof.
  intros m M Hs.
  unfold u5c_z3_assembly_slot in Hs.
  destruct Hs as [Hm5 [Hpw [Hws HM2]]].
  pose proof (NatLe_drop _ _ Hm5) as Hm.
  pose proof (NatLe_drop _ _ HM2) as HC.
  pose proof (zb3_ib_sep3_closed m M Hm Hpw) as HII.
  exact (existT _ (u5c_z3_dmod m)
    (@pair _ _ (u5c_z3_head_d_ge0 m)
      (@pair _ _ (u5c_z3_head_d_bound m HC)
        (@pair _ _ HII
          (zb3_dc_sep3_small m M (u5c_z3_dmod m) Hm
             (u5c_z3_head_d_ge0 m) (u5c_z3_head_d_bound m HC) HII))))).
Defined.

(* ============================================================ *)
(* Sec 5. Numeric anchors (concrete computation pins): the         *)
(* embedded denominators at m = 0 and m = 2, and the weight        *)
(* comparison (1/8)(1/40)^5 < (1/4)(1/40)^5 at the threshold       *)
(* level m = 5, all judged in the decidable QeqT / QltT faces.     *)
(* ============================================================ *)

Lemma u5c_z3_dmod_0_anchor : QeqT (u5c_z3_dmod 0) (1 # 1).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma u5c_z3_dmod_2_anchor : QeqT (u5c_z3_dmod 2) (6 # 1).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma u5c_z3_weight_5_anchor : QltT ((1 # 8) * q_pow (1 # 40) 5)
                                    ((1 # 4) * q_pow (1 # 40) 5).
Proof. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Sec 6. Extraction and assumption audit (one line per named      *)
(* face; zero global assumptions rechecked at compile time).       *)
(* ============================================================ *)

Separate Extraction u5c_zeta3_assembly u5c_z3_dmod u5c_z3_head_d_bound
  zb3_term zb3_Isum zb3_ia_W.

Print Assumptions u5c_z3_dmod.
Print Assumptions u5c_z3_supply_chain.
Print Assumptions u5c_z3_qpow3_eq.
Print Assumptions u5c_z3_head_d_ge0.
Print Assumptions u5c_z3_head_d_bound.
Print Assumptions u5c_z3_weld_cascade.
Print Assumptions u5c_z3_assembly_slot.
Print Assumptions u5c_zeta3_assembly.
Print Assumptions u5c_z3_dmod_0_anchor.
Print Assumptions u5c_z3_dmod_2_anchor.
Print Assumptions u5c_z3_weight_5_anchor.
