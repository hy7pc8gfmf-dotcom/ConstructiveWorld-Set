(* ========================================================================= *)
(* Module   : tlw1448_l2escape                                              *)
(* Mission. Tier-2 parameterized upper-bound assembly: given 0 < c and the distance certificate *)
(*   lw1m_dist_pt q c, the boolean separator lw5n_sep_dec q n0 leaves the criterion window at the *)
(*   explicit order n0 := S (pie_modulus (c / 2)), i.e. Id (lw5n_sep_dec q n0) true. Steps: *)
(*   pie_modulus_bound gives 4 * pie_mag P < c / 2 with P := pie_modulus (c / 2); Q arithmetic gives *)
(*   eps_{S P} = 1 / (P + 2) < 4 / (2P+1) = 4 * pie_mag P; lw1m_dist_outwin closes. The carrier *)
(*   tlw1448_l2_order packages the explicit order as a nat value. *)
(* Dependencies. Stdlib QArith/Qabs/Qround/List/Bool/Arith/Setoid/Morphisms/Lia/Qminmax/Extraction; *)
(*   landed modules S01_BaseRing S02_CauchyComplete S03_QExp PiEnvelope LW0MLicBridge *)
(*   LW0LeibWindow S10_KVQuantTrig S11_TP3B5 LW5SepComplexity LW0PiIrrational LW1PiMeasure. No name *)
(*   of this face resolves into Local.LW0LeibSeparation (not landed here), so it is not Required. *)
(* References. PiEnvelope.v :85 pie_mag, :52 QltT', :603 pie_modulus, :606 pie_modulus_bound; *)
(*   LW1PiMeasure.v :187 lw1m_dist_pt, :386 lw1m_dist_outwin; LW5SepComplexity.v :112 lw5n_eps, *)
(*   :380 lw5n_sep_dec; S01_BaseRing.v :41 Id; S02_CauchyComplete.v :153 QltT_to_Qlt. *)
(* Constructivity. Statement face fully Set-carried: hypotheses QltT' (Id + Qlt_bool) and *)
(*   lw1m_dist_pt (sigT + NatLe), conclusion Id (S01 :41); zero Prop statements shipped, zero *)
(*   axioms, zero admits, no Reals, no classical logic. Qed-terminated proofs carry Set faces *)
(*   (Qed affects proof-term transparency only); in-proof Q order steps (Qmult_lt_compat_r, *)
(*   Qlt_trans, lia on Qnum/Qden) are Prop scaffolding discharged inside the proofs. *)
(* Build. coqc -native-compiler no -q -Q <this tree root> "" tlw1448_l2escape.v (single shot, *)
(*   this directory as workdir). *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround
               Lists.List Bool.Bool Arith.Arith.
Import ListNotations.
From Stdlib Require Import Setoid Morphisms.
From Stdlib Require Import Lia QArith.Qminmax.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import PiEnvelope.
Require Import LW0MLicBridge.
Require Import LW0LeibWindow.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import LW5SepComplexity.
Require Import LW0PiIrrational.
Require Import LW1PiMeasure.

(* The tier-2 main theorem: a distance certificate forces the boolean
   separator out of the criterion window at the explicit order
   n0 := S (pie_modulus (c / 2)). *)
Theorem tlw1448_l2_escape : forall (q c : Q), QltT' 0 c ->
  lw1m_dist_pt q c ->
  Id (lw5n_sep_dec q (Datatypes.S (pie_modulus (c / 2)%Q))) true.
Proof.
  intros q c Hc Hd.
  apply (lw1m_dist_outwin q (Datatypes.S (pie_modulus (c / 2)%Q)) c).
  - (* window-family order: eps_{S P} < c, where P := pie_modulus (c/2) *)
    apply Qlt_to_QltT'.
    pose proof Hc as HcQ.
    apply QltT'_to_Qlt in HcQ. apply QltT_to_Qlt in HcQ.
    set (P := pie_modulus (c / 2)%Q).
    (* half positivity: 0 < c/2 *)
    assert (Hc2 : Qlt 0 (c / 2)%Q).
    { unfold Qdiv.
      apply (Qmult_lt_0_compat c (/ (2 # 1))).
      - exact HcQ.
      - apply Qinv_lt_0_compat. unfold Qlt. cbn [Qnum Qden]. lia. }
    (* envelope modulus bound: 4 * pie_mag P < c/2 (pie_modulus_bound) *)
    pose proof (pie_modulus_bound (c / 2)%Q Hc2) as Hpb.
    apply QltT_to_Qlt in Hpb.
    (* half step: c/2 < c (c * (1/2) < c * 1, monotone in the positive factor c) *)
    assert (Hhalf : Qlt (c / 2)%Q c).
    { unfold Qdiv.
      replace (Qinv (2 # 1)%Q) with (1 # 2)%Q by reflexivity.
      assert (Hq2 : Qlt (1 # 2)%Q (1 # 1)%Q)
        by (unfold Qlt; cbn [Qnum Qden]; lia).
      pose proof (Qmult_lt_compat_r (1 # 2)%Q (1 # 1)%Q c HcQ Hq2) as Hm.
      rewrite Qmult_1_l in Hm.
      rewrite (Qmult_comm c (1 # 2)%Q).
      exact Hm. }
    (* Q arithmetic step: eps_{S P} = 1/(P+2) < 4/(2P+1) = 4 * pie_mag P
       (the cross product 2P+1 < 4(P+2) holds for every P; the Z.of_nat form
       of the pie_mag denominator normalizes definitionally to the S shape
       and transports to Z.pos, then a Z linear decision closes) *)
    assert (Heps : Qlt (lw5n_eps (Datatypes.S P)) (4 * pie_mag P)).
    { unfold lw5n_eps, pie_mag.
      replace (Z.of_nat (2 * P + 1)) with (Z.pos (Pos.of_succ_nat (2 * P))).
      2: { replace (2 * P + 1)%nat with (Datatypes.S (2 * P))%nat by lia.
           reflexivity. }
      replace (4 * (1 / (Z.pos (Pos.of_succ_nat (2 * P)) # 1)))%Q
        with (4 # Pos.of_succ_nat (2 * P))%Q by reflexivity.
      unfold Qlt. cbn [Qnum Qden].
      replace (Z.pos (Pos.of_succ_nat (Datatypes.S P)))
        with (Z.of_nat (Datatypes.S (Datatypes.S P))) by reflexivity.
      replace (Z.pos (Pos.of_succ_nat (2 * P)))
        with (Z.of_nat (Datatypes.S (2 * P))) by reflexivity.
      lia. }
    exact (Qlt_trans (lw5n_eps (Datatypes.S P)) (4 * pie_mag P) c Heps
            (Qlt_trans (4 * pie_mag P) (c / 2)%Q c Hpb Hhalf)).
  - exact Hd.
Qed.

(* The tier-2 search-order carrier (nat-valued explicit window order; the q
   argument is carried for interface uniformity with the theorem face). *)
Definition tlw1448_l2_order (q : Q) (c : Q) : nat :=
  Datatypes.S (pie_modulus (c / 2)%Q).

(* computation spot-check: a concrete window width pin *)
Eval vm_compute in (tlw1448_l2_order (22 # 7) (1 # 10)%Q).

(* the extraction face: the concrete nat carrier and the boolean separator *)
From Stdlib Require Import Extraction.
Separate Extraction tlw1448_l2_order lw5n_sep_dec.

(* assumption audit *)
Print Assumptions tlw1448_l2_escape.
