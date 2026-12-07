(* ========================================================================= *)
(* Module   : u5c_zeta3_assembly6                                           *)
(* Mission. nat-level assembly face for the zeta(3) supply chain: one      *)
(*   symbolic tier bridge C(16) = 2*C(15) (G(16,16) = 8 folded back over   *)
(*   the four-tier truncated face; no vm_compute, no deep conversion)      *)
(*   carries the HM2 slot past the landed [1,15] segment (zb3j_base15)     *)
(*   to n = 16, extending the assumption-free supply segment to [5,15].    *)
(* Dependencies. zb3j_base15 (zb3j_C_vals_11_15 :74, zb3j_C15_le_anchor    *)
(*   :152, zb3j_HM2_face_15 :210), u5c_zeta2_gapB (zb2gb_C_step :232),     *)
(*   u5c_z3_m2p_ledger (zb3m_G_ext :113, zb3m_a4_gt42 :223,                *)
(*   zb3m_HM2_face :515), zb3p_hpw (zb3r_Hpw_closed :447),                 *)
(*   u5c_zeta3_assembly (u5c_z3_supply_chain :59), u5c_zeta3_assembly2     *)
(*   (:66); landed closure S01_BaseRing S02_CauchyComplete S03_QExp        *)
(*   HansonLcm abl_z2_valbridge abl_z3_itg_carrier abl_z3_decay            *)
(*   abl_z3_tail abl_z3_hws; Stdlib QArith/ZArith/Arith/Lia/Extraction.    *)
(* References. landing shape of NsepBudgetVerify.v and zb3j_base15.v.      *)
(* Constructivity. every conclusion face is a Set carrier (zb3m_HM2_face   *)
(*   and u5c_z3_supply_chain are Set definitions over the NatLe leb        *)
(*   certificate); order faces move only through NatLe_lift/NatLe_drop/    *)
(*   NatLe_drop_le.  The two Prop arithmetic bridges zb3p_C16_eq_2C15      *)
(*   and zb3p_C16_le_3pow16 (cancellation identity, symbolic order chain   *)
(*   over kernel arithmetic) close by Qed, staying out of the extraction   *)
(*   units; zero axioms, zero classical logic, the n = 16 dichotomy is     *)
(*   Nat.eq_dec; main theorems end Defined for extraction; 3^14/3^16       *)
(*   stay symbolic via mul_le_mono/pow_succ_r'/pow_le_mono_r.              *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                  *)
(*   u5c_zeta3_assembly6.v (single shot, this tree as workdir).             *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
From Stdlib Require Import Extraction.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp.
Require Import HansonLcm.
Require Import abl_z2_valbridge.
Require Import u5c_zeta2_gapB.
Require Import abl_z3_itg_carrier.
Require Import abl_z3_decay.
Require Import abl_z3_tail.
Require Import zb3p_hpw.
Require Import u5c_zeta3_assembly.
Require Import abl_z3_hws.
Require Import u5c_zeta3_assembly2.
Require Import u5c_z3_m2p_ledger.
Require Import zb3j_base15.

(* importing the world modules can leave Q_scope open on top of nat_scope;
   both lines below pin every numeral in this file to the nat face *)
Close Scope Q_scope.
Local Open Scope nat_scope.

(* ============================================================ *)
(* Section 1. the C(16) tier chain: C(16) * G(16,16) = 16 * C(15)    *)
(*            with G(16,16) = 8 (zb3m_G_ext folded back over the     *)
(*            four-tier truncated face), hence C(16) = 2 * C(15).    *)
(*            The multiplier alignment 16 = 8 * 2 runs through       *)
(*            associativity; the cancellation side is the proj1      *)
(*            face of Nat.mul_cancel_l (zb3j recipe).                *)
(* ============================================================ *)

Lemma zb3p_C16_eq_2C15 : (z2v_C 16 = 2 * (3 * (13 * (11 * 2520))))%nat.
Proof.
  pose proof zb3j_C_vals_11_15 as (_ & _ & _ & _ & WF).
  assert (WFp : (z2v_C 15 = 3 * (13 * (11 * 2520)))%nat)
    by (destruct WF; reflexivity).
  pose proof zb3m_a4_gt42 as Ha4.
  pose proof (zb2gb_C_step 15 ltac:(lia)) as E16.
  assert (G16 : (z2gb_G 16 16 = 8)%nat).
  { rewrite (zb3m_G_ext 16 4 16 ltac:(lia) ltac:(lia) ltac:(lia)).
    reflexivity. }
  rewrite G16 in E16. rewrite WFp in E16.
  rewrite (Nat.mul_comm (z2v_C 16) 8) in E16.
  assert (H16r : forall x : nat, (16 * x = 8 * (2 * x))%nat).
  { intros x. rewrite (Nat.mul_assoc 8 2 x). reflexivity. }
  rewrite (H16r (3 * (13 * (11 * 2520)))) in E16.
  assert (H8z : (8 <> 0)%nat) by discriminate.
  exact (proj1 (Nat.mul_cancel_l (z2v_C 16)
                  (2 * (3 * (13 * (11 * 2520)))) 8 H8z) E16).
Qed.

(* ============================================================ *)
(* Section 2. the HM2 comparison face at tier 16:                    *)
(*            C(16) = 2*C(15) <= 2*3^13 <= 3*3^13 = 3^14 <= 3^16.    *)
(*            All three hops stay symbolic (mul_le_mono on both      *)
(*            sides, pow_succ_r' rewrite, pow_le_mono_r); the deep   *)
(*            unary values of 3^13 and beyond never materialize      *)
(*            (the 3^13 anchor is the landed zb3j_C15_le_anchor).    *)
(* ============================================================ *)

Lemma zb3p_C16_le_3pow16 : (2 * (3 * (13 * (11 * 2520))) <= 3 ^ 16)%nat.
Proof.
  apply Nat.le_trans with (m := 2 * 3 ^ 13).
  - apply Nat.mul_le_mono_l. exact (NatLe_drop_le _ _ zb3j_C15_le_anchor).
  - apply Nat.le_trans with (m := 3 * 3 ^ 13).
    + apply Nat.mul_le_mono_r. lia.
    + rewrite <- (Nat.pow_succ_r' 3 13).
      apply Nat.pow_le_mono_r; lia.
Qed.

(* ============================================================ *)
(* Section 3. the single-tier instance and the [1,16] face:          *)
(*            the landed [1,15] segment (zb3j_HM2_face_15) plus the  *)
(*            new tier 16 give the [1,16] instance (constructive     *)
(*            dichotomy: n = 16 takes the new tier, the rest takes   *)
(*            the landed segment).                                   *)
(* ============================================================ *)

Theorem zb3p_HM2_face_16_pt : zb3m_HM2_face 16.
Proof.
  unfold zb3m_HM2_face. apply NatLe_lift.
  rewrite zb3p_C16_eq_2C15. exact zb3p_C16_le_3pow16.
Defined.

Theorem zb3p_HM2_face_16 : forall n : nat,
  (1 <= n)%nat -> (n <= 16)%nat -> zb3m_HM2_face n.
Proof.
  intros n H1 H16.
  destruct (Nat.eq_dec n 16) as [Hn | Hn].
  - subst n. exact zb3p_HM2_face_16_pt.
  - apply zb3j_HM2_face_15.
    + apply NatLe_lift. lia.
    + apply NatLe_lift. lia.
Defined.

(* ============================================================ *)
(* Section 4. the bounded main theorem: the HM2 [1,16] face plus     *)
(*            NatLe 5 m and NatLe m 15 yield the supply chain       *)
(*            (the HM2 slot lands at S m in [6,16] by one-step       *)
(*            substitution through the u5c_zeta3_assembly2 slot).    *)
(* ============================================================ *)

Theorem u5c_zeta3_assembly6 : forall (m M : nat),
  (forall n : nat, (1 <= n)%nat -> (n <= 16)%nat -> zb3m_HM2_face n) ->
  NatLe 5 m -> NatLe m 15 -> u5c_z3_supply_chain m M.
Proof.
  intros m M HM2b Hm5 Hm15.
  pose proof (NatLe_drop _ _ Hm5) as Hm5p.
  pose proof (NatLe_drop _ _ Hm15) as Hm15p.
  apply (u5c_zeta3_assembly2.u5c_zeta3_assembly2 m M).
  split.
  - exact Hm5.
  - split.
    + intros j Hj. apply (zb3r_Hpw_closed m j). lia.
    + apply HM2b; lia.
Defined.

(* ============================================================ *)
(* Section 5. the assumption-free exit: the HM2 slot is fed by       *)
(*            zb3p_HM2_face_16 with no hypotheses, so the supply    *)
(*            chain closes on m in [5,15] alone (the segment moves   *)
(*            from [5,14] to [5,15]; m >= 16 remains out of reach    *)
(*            in this unary representation and is untouched here).   *)
(* ============================================================ *)

Theorem u5c_zeta3_assembly6_base : forall (m M : nat),
  NatLe 5 m -> NatLe m 15 -> u5c_z3_supply_chain m M.
Proof.
  intros m M Hm5 Hm15.
  apply (u5c_zeta3_assembly6 m M zb3p_HM2_face_16 Hm5 Hm15).
Defined.

(* ============================================================ *)
(* Section 6. extraction and assumption audit                        *)
(* ============================================================ *)

Separate Extraction u5c_zeta3_assembly6 u5c_zeta3_assembly6_base.

Print Assumptions zb3p_C16_eq_2C15.
Print Assumptions zb3p_C16_le_3pow16.
Print Assumptions zb3p_HM2_face_16_pt.
Print Assumptions zb3p_HM2_face_16.
Print Assumptions u5c_zeta3_assembly6.
Print Assumptions u5c_zeta3_assembly6_base.
