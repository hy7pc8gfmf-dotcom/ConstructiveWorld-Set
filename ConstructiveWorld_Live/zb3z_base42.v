(* ========================================================================= *)
(* Module   : zb3z_base42                                                   *)
(* Mission. Hanson C-value order bound z2v_C n <= 3^n closed over the full  *)
(*            segment [1,42]: tiers 11..15 come from the landed base piece  *)
(*            zb3j_base15; tiers 16..42 chain the C-stepper zb2gb_C_step    *)
(*            with the diagonal increment products G(t,t), each folded back *)
(*            over the four-tier truncated face (42 < a_4); per tier one    *)
(*            gear step, one comparison pin and one unpacking step, with    *)
(*            the pins computed on the binary Z image, so 3^41 and 3^42    *)
(*            never materialize in unary.                                  *)
(* Dependencies. S01_BaseRing (Id/And/NatLe carriers, NatLe_drop/lift),     *)
(*            abl_z2_dub3, abl_z2_valbridge (z2v_C), u5c_zeta2_gapB         *)
(*            (z2gb_G, zb2gb_C_step), u5c_z3_m2p_ledger (zb3m_G_ext,        *)
(*            zb3m_a4_gt42, zb3m_HM2_face), zb3j_base15 ([1,15] leg),       *)
(*            HansonLcm, Hanson3Pow, S02_CauchyComplete;                   *)
(*            Stdlib ZArith.ZArith, Arith.Arith, Arith.PeanoNat,            *)
(*            Arith.Factorial, Lia.                                        *)
(* References. D. Hanson, lcm(1..n) < 3^n, Canad. Math. Bull. 15 (1972),    *)
(*            33-37; segment splits follow the landed ledger.               *)
(* Constructivity. every named conclusion face is a Set carrier: order      *)
(*            faces are NatLe (the Nat.leb boolean certificate), identity   *)
(*            faces are Id, conjunctions are the Set product And; all       *)
(*            proofs of Set faces end Defined.  Three Prop proof bridges    *)
(*            keep their Qed (zb3z_Zcmp, zb3z_inj_mul, zb3z_inj_pow): they  *)
(*            serve proof positions only and carry no conclusion face.     *)
(*            vm_compute is confined to concrete Z-side pins; zero axioms,  *)
(*            zero global assumptions, zero classical logic; the tail      *)
(*            audit prints one Closed line per statement.                  *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" zb3z_base42.v    *)
(* ========================================================================= *)

From Stdlib Require Import ZArith.ZArith Arith.Arith Arith.PeanoNat Lia.
From Stdlib Require Import Arith.Factorial.
Require Import HansonLcm.
Require Import Hanson3Pow.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import abl_z2_dub3.
Require Import abl_z2_valbridge.
Require Import u5c_zeta2_gapB.
Require Import u5c_z3_m2p_ledger.
Require Import zb3j_base15.

(* importing the world modules can leave Q_scope open on top of nat_scope;
   both lines below pin every numeral in this file to the nat face *)
Close Scope Q_scope.
Local Open Scope nat_scope.

(* nat-specialized eq-to-Id leaf: the concrete carrier specialization used
   at every identity leaf of the Set statement faces *)
Definition zb3z_id_eq (x y : nat) (H : x = y) : Id x y.
Proof. rewrite H. apply id_refl. Defined.

(* transparent Id-to-eq projection: converts an Id leaf back to its Prop
   equation at the type level only (no case analysis on the Id constant) *)
Definition zb3z_id_inv (x y : nat) (H : Id x y) : x = y.
Proof. exact (id_eq_SI nat x y H). Defined.

(* ====================================================================== *)
(* Section 0. the canonical Nat-to-Z transfer faces.  The three bridge     *)
(*            lemmas below are pure Prop proof bridges (Qed): they are     *)
(*            consumed only inside proof bodies and never carry a          *)
(*            conclusion face of this piece.                               *)
(* ====================================================================== *)

Lemma zb3z_Zcmp : forall a b : nat,
  (a <= b)%nat <-> (Z.of_nat a <=? Z.of_nat b)%Z = true.
Proof.
  intros a b. split.
  - intros Hn. apply Z.leb_le.
    exact (proj1 (Nat2Z.inj_le a b) Hn).
  - intros Hz. apply (proj2 (Nat2Z.inj_le a b)).
    apply Z.leb_le. exact Hz.
Qed.

Lemma zb3z_inj_mul : forall a b : nat,
  Z.of_nat (a * b) = (Z.of_nat a * Z.of_nat b)%Z.
Proof. intros a b. apply Nat2Z.inj_mul. Qed.

Lemma zb3z_inj_pow : forall a b : nat,
  Z.of_nat (a ^ b) = (Z.of_nat a ^ Z.of_nat b)%Z.
Proof. intros a b. apply Nat2Z.inj_pow. Qed.

(* backward transfer tactic shared by every comparison pin: the nat order
   face is lifted to NatLe, then re-read on the binary Z image, where the
   whole pin is one closed computation *)
Ltac zb3z_Zcmp_tac :=
  apply NatLe_lift; apply (proj2 (zb3z_Zcmp _ _));
  repeat rewrite zb3z_inj_mul; rewrite zb3z_inj_pow;
  vm_compute; reflexivity.

(* anchor pin: the factorized C(41) numerator side stays under 3^41 *)
Lemma zb3z_anchor41 : NatLe (3456 * 3675 * 2431 * 437 * 899 * 1517) (3 ^ 41).
Proof. zb3z_Zcmp_tac. Defined.

(* ====================================================================== *)
(* Section 1. diagonal increment products G(t,t) for t = 16..42, each      *)
(*            folded back over the four-tier truncated face (t < a_4):     *)
(*            identity faces are Id leaves built by zb3z_id_eq.            *)
(* ====================================================================== *)

Lemma z3z_G16 : Id (z2gb_G 16 16) 8.
Proof.
  assert (H : (z2gb_G 16 16 = 8)%nat).
  { rewrite (zb3m_G_ext 16 4 16 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G17 : Id (z2gb_G 17 17) 1.
Proof.
  assert (H : (z2gb_G 17 17 = 1)%nat).
  { rewrite (zb3m_G_ext 17 4 17 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G18 : Id (z2gb_G 18 18) 54.
Proof.
  assert (H : (z2gb_G 18 18 = 54)%nat).
  { rewrite (zb3m_G_ext 18 4 18 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G19 : Id (z2gb_G 19 19) 1.
Proof.
  assert (H : (z2gb_G 19 19 = 1)%nat).
  { rewrite (zb3m_G_ext 19 4 19 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G20 : Id (z2gb_G 20 20) 10.
Proof.
  assert (H : (z2gb_G 20 20 = 10)%nat).
  { rewrite (zb3m_G_ext 20 4 20 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G21 : Id (z2gb_G 21 21) 21.
Proof.
  assert (H : (z2gb_G 21 21 = 21)%nat).
  { rewrite (zb3m_G_ext 21 4 21 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G22 : Id (z2gb_G 22 22) 11.
Proof.
  assert (H : (z2gb_G 22 22 = 11)%nat).
  { rewrite (zb3m_G_ext 22 4 22 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G23 : Id (z2gb_G 23 23) 1.
Proof.
  assert (H : (z2gb_G 23 23 = 1)%nat).
  { rewrite (zb3m_G_ext 23 4 23 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G24 : Id (z2gb_G 24 24) 96.
Proof.
  assert (H : (z2gb_G 24 24 = 96)%nat).
  { rewrite (zb3m_G_ext 24 4 24 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G25 : Id (z2gb_G 25 25) 1.
Proof.
  assert (H : (z2gb_G 25 25 = 1)%nat).
  { rewrite (zb3m_G_ext 25 4 25 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G26 : Id (z2gb_G 26 26) 13.
Proof.
  assert (H : (z2gb_G 26 26 = 13)%nat).
  { rewrite (zb3m_G_ext 26 4 26 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G27 : Id (z2gb_G 27 27) 9.
Proof.
  assert (H : (z2gb_G 27 27 = 9)%nat).
  { rewrite (zb3m_G_ext 27 4 27 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G28 : Id (z2gb_G 28 28) 56.
Proof.
  assert (H : (z2gb_G 28 28 = 56)%nat).
  { rewrite (zb3m_G_ext 28 4 28 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G29 : Id (z2gb_G 29 29) 1.
Proof.
  assert (H : (z2gb_G 29 29 = 1)%nat).
  { rewrite (zb3m_G_ext 29 4 29 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G30 : Id (z2gb_G 30 30) 150.
Proof.
  assert (H : (z2gb_G 30 30 = 150)%nat).
  { rewrite (zb3m_G_ext 30 4 30 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G31 : Id (z2gb_G 31 31) 1.
Proof.
  assert (H : (z2gb_G 31 31 = 1)%nat).
  { rewrite (zb3m_G_ext 31 4 31 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G32 : Id (z2gb_G 32 32) 16.
Proof.
  assert (H : (z2gb_G 32 32 = 16)%nat).
  { rewrite (zb3m_G_ext 32 4 32 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G33 : Id (z2gb_G 33 33) 11.
Proof.
  assert (H : (z2gb_G 33 33 = 11)%nat).
  { rewrite (zb3m_G_ext 33 4 33 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G34 : Id (z2gb_G 34 34) 17.
Proof.
  assert (H : (z2gb_G 34 34 = 17)%nat).
  { rewrite (zb3m_G_ext 34 4 34 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G35 : Id (z2gb_G 35 35) 5.
Proof.
  assert (H : (z2gb_G 35 35 = 5)%nat).
  { rewrite (zb3m_G_ext 35 4 35 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G36 : Id (z2gb_G 36 36) 216.
Proof.
  assert (H : (z2gb_G 36 36 = 216)%nat).
  { rewrite (zb3m_G_ext 36 4 36 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G37 : Id (z2gb_G 37 37) 1.
Proof.
  assert (H : (z2gb_G 37 37 = 1)%nat).
  { rewrite (zb3m_G_ext 37 4 37 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G38 : Id (z2gb_G 38 38) 19.
Proof.
  assert (H : (z2gb_G 38 38 = 19)%nat).
  { rewrite (zb3m_G_ext 38 4 38 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G39 : Id (z2gb_G 39 39) 13.
Proof.
  assert (H : (z2gb_G 39 39 = 13)%nat).
  { rewrite (zb3m_G_ext 39 4 39 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G40 : Id (z2gb_G 40 40) 20.
Proof.
  assert (H : (z2gb_G 40 40 = 20)%nat).
  { rewrite (zb3m_G_ext 40 4 40 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G41 : Id (z2gb_G 41 41) 1.
Proof.
  assert (H : (z2gb_G 41 41 = 1)%nat).
  { rewrite (zb3m_G_ext 41 4 41 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

Lemma z3z_G42 : Id (z2gb_G 42 42) 1764.
Proof.
  assert (H : (z2gb_G 42 42 = 1764)%nat).
  { rewrite (zb3m_G_ext 42 4 42 ltac:(lia) ltac:(lia)
               ltac:(pose proof zb3m_a4_gt42; lia)).
    reflexivity. }
  exact (zb3z_id_eq _ _ H).
Defined.

(* ====================================================================== *)
(* Section 2. tier gear and unpacking links (conclusions carry Set faces;  *)
(*            all algebra runs as Prop reasoning in the bodies).           *)
(* ====================================================================== *)

Lemma zb3z_pos_mul : forall a b : nat,
  NatLe 1 a -> NatLe 1 b -> NatLe 1 (a * b).
Proof.
  intros a b Ha Hb.
  pose proof (NatLe_drop 1 a Ha) as Hap.
  pose proof (NatLe_drop 1 b Hb) as Hbp.
  apply NatLe_lift.
  pose proof (proj1 (Nat.mul_le_mono_pos_l 1 b a ltac:(lia)) ltac:(lia)) as H1.
  pose proof (proj1 (Nat.mul_le_mono_pos_l 0 1 a Hap) ltac:(lia)) as H2.
  lia.
Defined.

(* gear: given the stepper equation at tier n, the positivity of the new
   factor g and the accumulated identity and positivity at tier n, the
   accumulated identity and positivity lift to tier n+1 *)
Lemma zb3z_gear : forall n p g gm : nat,
  Id (z2v_C (Datatypes.S n) * g) (Datatypes.S n * z2v_C n) ->
  NatLe 1 g ->
  Id (z2v_C n * gm) (p * (3 * (13 * (11 * 2520)))) ->
  NatLe 1 gm ->
  And (Id (z2v_C (Datatypes.S n) * (gm * g))
           ((p * Datatypes.S n) * (3 * (13 * (11 * 2520)))))
      (NatLe 1 (gm * g)).
Proof.
  intros n p g gm E1 Hg E2 Hgm.
  assert (E1p : (z2v_C (Datatypes.S n) * g = Datatypes.S n * z2v_C n)%nat)
    by (destruct E1; reflexivity).
  assert (E2p : (z2v_C n * gm = p * (3 * (13 * (11 * 2520))))%nat)
    by (destruct E2; reflexivity).
  assert (I : (z2v_C (Datatypes.S n) * (gm * g) =
               (p * Datatypes.S n) * (3 * (13 * (11 * 2520))))%nat).
  { rewrite (Nat.mul_comm gm g).
    rewrite (Nat.mul_assoc (z2v_C (Datatypes.S n)) g gm).
    rewrite E1p.
    rewrite <- (Nat.mul_assoc (Datatypes.S n) (z2v_C n) gm).
    rewrite E2p.
    rewrite (Nat.mul_assoc (Datatypes.S n) p (3 * (13 * (11 * 2520)))).
    rewrite (Nat.mul_comm (Datatypes.S n) p).
    reflexivity. }
  exact (pair (zb3z_id_eq _ _ I) (zb3z_pos_mul gm g Hgm Hg)).
Defined.

(* unpacking link: from the accumulated identity, the positivity of the
   accumulated factor and the comparison pin, the order bound follows at
   the tier, with the multiplier unpacked on the nat side *)
Lemma zb3z_link15 : forall n p g : nat,
  NatLe 1 g ->
  Id (z2v_C n * g) (p * (3 * (13 * (11 * 2520)))) ->
  NatLe (p * (3 * (13 * (11 * 2520)))) (g * 3 ^ n) ->
  NatLe (z2v_C n) (3 ^ n).
Proof.
  intros n p g Hg Hid Hcmp.
  pose proof (NatLe_drop 1 g Hg) as Hgp.
  pose proof (NatLe_drop (p * (3 * (13 * (11 * 2520)))) (g * 3 ^ n) Hcmp) as Hcmpp.
  assert (Hidp : (z2v_C n * g = p * (3 * (13 * (11 * 2520))))%nat)
    by (destruct Hid; reflexivity).
  apply NatLe_lift.
  apply (proj2 (Nat.mul_le_mono_pos_l _ _ g ltac:(lia))).
  rewrite (Nat.mul_comm g (z2v_C n)). rewrite Hidp. exact Hcmpp.
Defined.

(* ====================================================================== *)
(* Section 3. ten tier blocks over 16..42; each block returns the order    *)
(*            faces of its tiers plus the accumulated identity and         *)
(*            positivity at its last tier, all on Set carriers.            *)
(* ====================================================================== *)

Lemma zb3z_blk1 :
  And (NatLe (z2v_C 16) (3 ^ 16)) (And (Id (z2v_C 16 * 8) (16 * (3 * (13 * (11 * 2520))))) (NatLe 1 8)).
Proof.
  pose proof zb3j_C_vals_11_15 as HV.
  destruct HV as (_ & _ & _ & _ & WF).
  assert (WFp : (z2v_C 15 = 3 * (13 * (11 * 2520)))%nat)
    by (destruct WF; reflexivity).
  pose proof (zb2gb_C_step 15 ltac:(lia)) as E16.
  assert (G16p : (z2gb_G 16 16 = 8)%nat) by exact (zb3z_id_inv _ _ z3z_G16).
  rewrite G16p in E16.
  rewrite WFp in E16.
  assert (Hp16 : NatLe 1 8) by (apply NatLe_lift; lia).
  assert (Hc16 : NatLe (16 * (3 * (13 * (11 * 2520)))) (8 * 3 ^ 16)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 16 16 8 Hp16 (zb3z_id_eq _ _ E16) Hc16) as B16.
  exact (pair B16 (pair (zb3z_id_eq _ _ E16) Hp16)).
Defined.

Lemma zb3z_blk2 :
  And (NatLe (z2v_C 17) (3 ^ 17)) (And (NatLe (z2v_C 18) (3 ^ 18)) (And (Id (z2v_C 18 * ((8 * 1) * 54)) (((16 * 17) * 18) * (3 * (13 * (11 * 2520))))) (NatLe 1 ((8 * 1) * 54)))).
Proof.
  pose proof zb3z_blk1 as HP1.
  destruct HP1 as (_ & (I16 & Hp16)).  pose proof (zb2gb_C_step 16 ltac:(lia)) as E17.
  assert (G17p : (z2gb_G 17 17 = 1)%nat) by exact (zb3z_id_inv _ _ z3z_G17).
  rewrite G17p in E17.
  destruct (zb3z_gear 16 16 1 8 (zb3z_id_eq _ _ E17) (NatLe_lift 1 1 ltac:(lia)) I16 Hp16) as (I17 & Hp17).
  assert (Hc17 : NatLe ((16 * 17) * (3 * (13 * (11 * 2520)))) ((8 * 1) * 3 ^ 17)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 17 (16 * 17) (8 * 1) Hp17 I17 Hc17) as B17.
  pose proof (zb2gb_C_step 17 ltac:(lia)) as E18.
  assert (G18p : (z2gb_G 18 18 = 54)%nat) by exact (zb3z_id_inv _ _ z3z_G18).
  rewrite G18p in E18.
  destruct (zb3z_gear 17 (16 * 17) 54 (8 * 1) (zb3z_id_eq _ _ E18) (NatLe_lift 1 54 ltac:(lia)) I17 Hp17) as (I18 & Hp18).
  assert (Hc18 : NatLe (((16 * 17) * 18) * (3 * (13 * (11 * 2520)))) (((8 * 1) * 54) * 3 ^ 18)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 18 ((16 * 17) * 18) ((8 * 1) * 54) Hp18 I18 Hc18) as B18.
  exact (pair B17 (pair B18 (pair I18 Hp18))).
Defined.

Lemma zb3z_blk3 :
  And (NatLe (z2v_C 19) (3 ^ 19)) (And (NatLe (z2v_C 20) (3 ^ 20)) (And (NatLe (z2v_C 21) (3 ^ 21)) (And (NatLe (z2v_C 22) (3 ^ 22)) (And (Id (z2v_C 22 * ((((((8 * 1) * 54) * 1) * 10) * 21) * 11)) (((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * (3 * (13 * (11 * 2520))))) (NatLe 1 ((((((8 * 1) * 54) * 1) * 10) * 21) * 11)))))).
Proof.
  pose proof zb3z_blk2 as HP2.
  destruct HP2 as (_ & _ & (I18 & Hp18)).  pose proof (zb2gb_C_step 18 ltac:(lia)) as E19.
  assert (G19p : (z2gb_G 19 19 = 1)%nat) by exact (zb3z_id_inv _ _ z3z_G19).
  rewrite G19p in E19.
  destruct (zb3z_gear 18 ((16 * 17) * 18) 1 ((8 * 1) * 54) (zb3z_id_eq _ _ E19) (NatLe_lift 1 1 ltac:(lia)) I18 Hp18) as (I19 & Hp19).
  assert (Hc19 : NatLe ((((16 * 17) * 18) * 19) * (3 * (13 * (11 * 2520)))) ((((8 * 1) * 54) * 1) * 3 ^ 19)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 19 (((16 * 17) * 18) * 19) (((8 * 1) * 54) * 1) Hp19 I19 Hc19) as B19.
  pose proof (zb2gb_C_step 19 ltac:(lia)) as E20.
  assert (G20p : (z2gb_G 20 20 = 10)%nat) by exact (zb3z_id_inv _ _ z3z_G20).
  rewrite G20p in E20.
  destruct (zb3z_gear 19 (((16 * 17) * 18) * 19) 10 (((8 * 1) * 54) * 1) (zb3z_id_eq _ _ E20) (NatLe_lift 1 10 ltac:(lia)) I19 Hp19) as (I20 & Hp20).
  assert (Hc20 : NatLe (((((16 * 17) * 18) * 19) * 20) * (3 * (13 * (11 * 2520)))) (((((8 * 1) * 54) * 1) * 10) * 3 ^ 20)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 20 ((((16 * 17) * 18) * 19) * 20) ((((8 * 1) * 54) * 1) * 10) Hp20 I20 Hc20) as B20.
  pose proof (zb2gb_C_step 20 ltac:(lia)) as E21.
  assert (G21p : (z2gb_G 21 21 = 21)%nat) by exact (zb3z_id_inv _ _ z3z_G21).
  rewrite G21p in E21.
  destruct (zb3z_gear 20 ((((16 * 17) * 18) * 19) * 20) 21 ((((8 * 1) * 54) * 1) * 10) (zb3z_id_eq _ _ E21) (NatLe_lift 1 21 ltac:(lia)) I20 Hp20) as (I21 & Hp21).
  assert (Hc21 : NatLe ((((((16 * 17) * 18) * 19) * 20) * 21) * (3 * (13 * (11 * 2520)))) ((((((8 * 1) * 54) * 1) * 10) * 21) * 3 ^ 21)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 21 (((((16 * 17) * 18) * 19) * 20) * 21) (((((8 * 1) * 54) * 1) * 10) * 21) Hp21 I21 Hc21) as B21.
  pose proof (zb2gb_C_step 21 ltac:(lia)) as E22.
  assert (G22p : (z2gb_G 22 22 = 11)%nat) by exact (zb3z_id_inv _ _ z3z_G22).
  rewrite G22p in E22.
  destruct (zb3z_gear 21 (((((16 * 17) * 18) * 19) * 20) * 21) 11 (((((8 * 1) * 54) * 1) * 10) * 21) (zb3z_id_eq _ _ E22) (NatLe_lift 1 11 ltac:(lia)) I21 Hp21) as (I22 & Hp22).
  assert (Hc22 : NatLe (((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * (3 * (13 * (11 * 2520)))) (((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 3 ^ 22)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 22 ((((((16 * 17) * 18) * 19) * 20) * 21) * 22) ((((((8 * 1) * 54) * 1) * 10) * 21) * 11) Hp22 I22 Hc22) as B22.
  exact (pair B19 (pair B20 (pair B21 (pair B22 (pair I22 Hp22))))).
Defined.

Lemma zb3z_blk4 :
  And (NatLe (z2v_C 23) (3 ^ 23)) (And (NatLe (z2v_C 24) (3 ^ 24)) (And (Id (z2v_C 24 * ((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96)) (((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * (3 * (13 * (11 * 2520))))) (NatLe 1 ((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96)))).
Proof.
  pose proof zb3z_blk3 as HP3.
  destruct HP3 as (_ & _ & _ & _ & (I22 & Hp22)).  pose proof (zb2gb_C_step 22 ltac:(lia)) as E23.
  assert (G23p : (z2gb_G 23 23 = 1)%nat) by exact (zb3z_id_inv _ _ z3z_G23).
  rewrite G23p in E23.
  destruct (zb3z_gear 22 ((((((16 * 17) * 18) * 19) * 20) * 21) * 22) 1 ((((((8 * 1) * 54) * 1) * 10) * 21) * 11) (zb3z_id_eq _ _ E23) (NatLe_lift 1 1 ltac:(lia)) I22 Hp22) as (I23 & Hp23).
  assert (Hc23 : NatLe ((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * (3 * (13 * (11 * 2520)))) ((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 3 ^ 23)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 23 (((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) (((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) Hp23 I23 Hc23) as B23.
  pose proof (zb2gb_C_step 23 ltac:(lia)) as E24.
  assert (G24p : (z2gb_G 24 24 = 96)%nat) by exact (zb3z_id_inv _ _ z3z_G24).
  rewrite G24p in E24.
  destruct (zb3z_gear 23 (((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) 96 (((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) (zb3z_id_eq _ _ E24) (NatLe_lift 1 96 ltac:(lia)) I23 Hp23) as (I24 & Hp24).
  assert (Hc24 : NatLe (((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * (3 * (13 * (11 * 2520)))) (((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 3 ^ 24)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 24 ((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) ((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) Hp24 I24 Hc24) as B24.
  exact (pair B23 (pair B24 (pair I24 Hp24))).
Defined.

Lemma zb3z_blk5 :
  And (NatLe (z2v_C 25) (3 ^ 25)) (And (NatLe (z2v_C 26) (3 ^ 26)) (And (NatLe (z2v_C 27) (3 ^ 27)) (And (NatLe (z2v_C 28) (3 ^ 28)) (And (Id (z2v_C 28 * ((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56)) (((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * (3 * (13 * (11 * 2520))))) (NatLe 1 ((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56)))))).
Proof.
  pose proof zb3z_blk4 as HP4.
  destruct HP4 as (_ & _ & (I24 & Hp24)).  pose proof (zb2gb_C_step 24 ltac:(lia)) as E25.
  assert (G25p : (z2gb_G 25 25 = 1)%nat) by exact (zb3z_id_inv _ _ z3z_G25).
  rewrite G25p in E25.
  destruct (zb3z_gear 24 ((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) 1 ((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) (zb3z_id_eq _ _ E25) (NatLe_lift 1 1 ltac:(lia)) I24 Hp24) as (I25 & Hp25).
  assert (Hc25 : NatLe ((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * (3 * (13 * (11 * 2520)))) ((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 3 ^ 25)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 25 (((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) (((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) Hp25 I25 Hc25) as B25.
  pose proof (zb2gb_C_step 25 ltac:(lia)) as E26.
  assert (G26p : (z2gb_G 26 26 = 13)%nat) by exact (zb3z_id_inv _ _ z3z_G26).
  rewrite G26p in E26.
  destruct (zb3z_gear 25 (((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) 13 (((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) (zb3z_id_eq _ _ E26) (NatLe_lift 1 13 ltac:(lia)) I25 Hp25) as (I26 & Hp26).
  assert (Hc26 : NatLe (((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * (3 * (13 * (11 * 2520)))) (((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 3 ^ 26)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 26 ((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) ((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) Hp26 I26 Hc26) as B26.
  pose proof (zb2gb_C_step 26 ltac:(lia)) as E27.
  assert (G27p : (z2gb_G 27 27 = 9)%nat) by exact (zb3z_id_inv _ _ z3z_G27).
  rewrite G27p in E27.
  destruct (zb3z_gear 26 ((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) 9 ((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) (zb3z_id_eq _ _ E27) (NatLe_lift 1 9 ltac:(lia)) I26 Hp26) as (I27 & Hp27).
  assert (Hc27 : NatLe ((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * (3 * (13 * (11 * 2520)))) ((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 3 ^ 27)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 27 (((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) (((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) Hp27 I27 Hc27) as B27.
  pose proof (zb2gb_C_step 27 ltac:(lia)) as E28.
  assert (G28p : (z2gb_G 28 28 = 56)%nat) by exact (zb3z_id_inv _ _ z3z_G28).
  rewrite G28p in E28.
  destruct (zb3z_gear 27 (((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) 56 (((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) (zb3z_id_eq _ _ E28) (NatLe_lift 1 56 ltac:(lia)) I27 Hp27) as (I28 & Hp28).
  assert (Hc28 : NatLe (((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * (3 * (13 * (11 * 2520)))) (((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 3 ^ 28)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 28 ((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) ((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) Hp28 I28 Hc28) as B28.
  exact (pair B25 (pair B26 (pair B27 (pair B28 (pair I28 Hp28))))).
Defined.

Lemma zb3z_blk6 :
  And (NatLe (z2v_C 29) (3 ^ 29)) (And (NatLe (z2v_C 30) (3 ^ 30)) (And (Id (z2v_C 30 * ((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150)) (((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * (3 * (13 * (11 * 2520))))) (NatLe 1 ((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150)))).
Proof.
  pose proof zb3z_blk5 as HP5.
  destruct HP5 as (_ & _ & _ & _ & (I28 & Hp28)).  pose proof (zb2gb_C_step 28 ltac:(lia)) as E29.
  assert (G29p : (z2gb_G 29 29 = 1)%nat) by exact (zb3z_id_inv _ _ z3z_G29).
  rewrite G29p in E29.
  destruct (zb3z_gear 28 ((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) 1 ((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) (zb3z_id_eq _ _ E29) (NatLe_lift 1 1 ltac:(lia)) I28 Hp28) as (I29 & Hp29).
  assert (Hc29 : NatLe ((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * (3 * (13 * (11 * 2520)))) ((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 3 ^ 29)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 29 (((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) (((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) Hp29 I29 Hc29) as B29.
  pose proof (zb2gb_C_step 29 ltac:(lia)) as E30.
  assert (G30p : (z2gb_G 30 30 = 150)%nat) by exact (zb3z_id_inv _ _ z3z_G30).
  rewrite G30p in E30.
  destruct (zb3z_gear 29 (((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) 150 (((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) (zb3z_id_eq _ _ E30) (NatLe_lift 1 150 ltac:(lia)) I29 Hp29) as (I30 & Hp30).
  assert (Hc30 : NatLe (((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * (3 * (13 * (11 * 2520)))) (((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 3 ^ 30)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 30 ((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) ((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) Hp30 I30 Hc30) as B30.
  exact (pair B29 (pair B30 (pair I30 Hp30))).
Defined.

Lemma zb3z_blk7 :
  And (NatLe (z2v_C 31) (3 ^ 31)) (And (NatLe (z2v_C 32) (3 ^ 32)) (And (NatLe (z2v_C 33) (3 ^ 33)) (And (NatLe (z2v_C 34) (3 ^ 34)) (And (Id (z2v_C 34 * ((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17)) (((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * (3 * (13 * (11 * 2520))))) (NatLe 1 ((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17)))))).
Proof.
  pose proof zb3z_blk6 as HP6.
  destruct HP6 as (_ & _ & (I30 & Hp30)).  pose proof (zb2gb_C_step 30 ltac:(lia)) as E31.
  assert (G31p : (z2gb_G 31 31 = 1)%nat) by exact (zb3z_id_inv _ _ z3z_G31).
  rewrite G31p in E31.
  destruct (zb3z_gear 30 ((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) 1 ((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) (zb3z_id_eq _ _ E31) (NatLe_lift 1 1 ltac:(lia)) I30 Hp30) as (I31 & Hp31).
  assert (Hc31 : NatLe ((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * (3 * (13 * (11 * 2520)))) ((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 3 ^ 31)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 31 (((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) (((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) Hp31 I31 Hc31) as B31.
  pose proof (zb2gb_C_step 31 ltac:(lia)) as E32.
  assert (G32p : (z2gb_G 32 32 = 16)%nat) by exact (zb3z_id_inv _ _ z3z_G32).
  rewrite G32p in E32.
  destruct (zb3z_gear 31 (((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) 16 (((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) (zb3z_id_eq _ _ E32) (NatLe_lift 1 16 ltac:(lia)) I31 Hp31) as (I32 & Hp32).
  assert (Hc32 : NatLe (((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * (3 * (13 * (11 * 2520)))) (((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 3 ^ 32)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 32 ((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) ((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) Hp32 I32 Hc32) as B32.
  pose proof (zb2gb_C_step 32 ltac:(lia)) as E33.
  assert (G33p : (z2gb_G 33 33 = 11)%nat) by exact (zb3z_id_inv _ _ z3z_G33).
  rewrite G33p in E33.
  destruct (zb3z_gear 32 ((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) 11 ((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) (zb3z_id_eq _ _ E33) (NatLe_lift 1 11 ltac:(lia)) I32 Hp32) as (I33 & Hp33).
  assert (Hc33 : NatLe ((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * (3 * (13 * (11 * 2520)))) ((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 3 ^ 33)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 33 (((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) (((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) Hp33 I33 Hc33) as B33.
  pose proof (zb2gb_C_step 33 ltac:(lia)) as E34.
  assert (G34p : (z2gb_G 34 34 = 17)%nat) by exact (zb3z_id_inv _ _ z3z_G34).
  rewrite G34p in E34.
  destruct (zb3z_gear 33 (((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) 17 (((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) (zb3z_id_eq _ _ E34) (NatLe_lift 1 17 ltac:(lia)) I33 Hp33) as (I34 & Hp34).
  assert (Hc34 : NatLe (((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * (3 * (13 * (11 * 2520)))) (((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 3 ^ 34)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 34 ((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) ((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) Hp34 I34 Hc34) as B34.
  exact (pair B31 (pair B32 (pair B33 (pair B34 (pair I34 Hp34))))).
Defined.

Lemma zb3z_blk8 :
  And (NatLe (z2v_C 35) (3 ^ 35)) (And (NatLe (z2v_C 36) (3 ^ 36)) (And (Id (z2v_C 36 * ((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216)) (((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) * (3 * (13 * (11 * 2520))))) (NatLe 1 ((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216)))).
Proof.
  pose proof zb3z_blk7 as HP7.
  destruct HP7 as (_ & _ & _ & _ & (I34 & Hp34)).  pose proof (zb2gb_C_step 34 ltac:(lia)) as E35.
  assert (G35p : (z2gb_G 35 35 = 5)%nat) by exact (zb3z_id_inv _ _ z3z_G35).
  rewrite G35p in E35.
  destruct (zb3z_gear 34 ((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) 5 ((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) (zb3z_id_eq _ _ E35) (NatLe_lift 1 5 ltac:(lia)) I34 Hp34) as (I35 & Hp35).
  assert (Hc35 : NatLe ((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * (3 * (13 * (11 * 2520)))) ((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 3 ^ 35)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 35 (((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) (((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) Hp35 I35 Hc35) as B35.
  pose proof (zb2gb_C_step 35 ltac:(lia)) as E36.
  assert (G36p : (z2gb_G 36 36 = 216)%nat) by exact (zb3z_id_inv _ _ z3z_G36).
  rewrite G36p in E36.
  destruct (zb3z_gear 35 (((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) 216 (((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) (zb3z_id_eq _ _ E36) (NatLe_lift 1 216 ltac:(lia)) I35 Hp35) as (I36 & Hp36).
  assert (Hc36 : NatLe (((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) * (3 * (13 * (11 * 2520)))) (((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 3 ^ 36)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 36 ((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) ((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) Hp36 I36 Hc36) as B36.
  exact (pair B35 (pair B36 (pair I36 Hp36))).
Defined.

Lemma zb3z_blk9 :
  And (NatLe (z2v_C 37) (3 ^ 37)) (And (NatLe (z2v_C 38) (3 ^ 38)) (And (NatLe (z2v_C 39) (3 ^ 39)) (And (NatLe (z2v_C 40) (3 ^ 40)) (And (Id (z2v_C 40 * ((((((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 1) * 19) * 13) * 20)) (((((((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) * 37) * 38) * 39) * 40) * (3 * (13 * (11 * 2520))))) (NatLe 1 ((((((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 1) * 19) * 13) * 20)))))).
Proof.
  pose proof zb3z_blk8 as HP8.
  destruct HP8 as (_ & _ & (I36 & Hp36)).  pose proof (zb2gb_C_step 36 ltac:(lia)) as E37.
  assert (G37p : (z2gb_G 37 37 = 1)%nat) by exact (zb3z_id_inv _ _ z3z_G37).
  rewrite G37p in E37.
  destruct (zb3z_gear 36 ((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) 1 ((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) (zb3z_id_eq _ _ E37) (NatLe_lift 1 1 ltac:(lia)) I36 Hp36) as (I37 & Hp37).
  assert (Hc37 : NatLe ((((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) * 37) * (3 * (13 * (11 * 2520)))) ((((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 1) * 3 ^ 37)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 37 (((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) * 37) (((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 1) Hp37 I37 Hc37) as B37.
  pose proof (zb2gb_C_step 37 ltac:(lia)) as E38.
  assert (G38p : (z2gb_G 38 38 = 19)%nat) by exact (zb3z_id_inv _ _ z3z_G38).
  rewrite G38p in E38.
  destruct (zb3z_gear 37 (((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) * 37) 19 (((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 1) (zb3z_id_eq _ _ E38) (NatLe_lift 1 19 ltac:(lia)) I37 Hp37) as (I38 & Hp38).
  assert (Hc38 : NatLe (((((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) * 37) * 38) * (3 * (13 * (11 * 2520)))) (((((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 1) * 19) * 3 ^ 38)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 38 ((((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) * 37) * 38) ((((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 1) * 19) Hp38 I38 Hc38) as B38.
  pose proof (zb2gb_C_step 38 ltac:(lia)) as E39.
  assert (G39p : (z2gb_G 39 39 = 13)%nat) by exact (zb3z_id_inv _ _ z3z_G39).
  rewrite G39p in E39.
  destruct (zb3z_gear 38 ((((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) * 37) * 38) 13 ((((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 1) * 19) (zb3z_id_eq _ _ E39) (NatLe_lift 1 13 ltac:(lia)) I38 Hp38) as (I39 & Hp39).
  assert (Hc39 : NatLe ((((((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) * 37) * 38) * 39) * (3 * (13 * (11 * 2520)))) ((((((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 1) * 19) * 13) * 3 ^ 39)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 39 (((((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) * 37) * 38) * 39) (((((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 1) * 19) * 13) Hp39 I39 Hc39) as B39.
  pose proof (zb2gb_C_step 39 ltac:(lia)) as E40.
  assert (G40p : (z2gb_G 40 40 = 20)%nat) by exact (zb3z_id_inv _ _ z3z_G40).
  rewrite G40p in E40.
  destruct (zb3z_gear 39 (((((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) * 37) * 38) * 39) 20 (((((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 1) * 19) * 13) (zb3z_id_eq _ _ E40) (NatLe_lift 1 20 ltac:(lia)) I39 Hp39) as (I40 & Hp40).
  assert (Hc40 : NatLe (((((((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) * 37) * 38) * 39) * 40) * (3 * (13 * (11 * 2520)))) (((((((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 1) * 19) * 13) * 20) * 3 ^ 40)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 40 ((((((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) * 37) * 38) * 39) * 40) ((((((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 1) * 19) * 13) * 20) Hp40 I40 Hc40) as B40.
  exact (pair B37 (pair B38 (pair B39 (pair B40 (pair I40 Hp40))))).
Defined.

Lemma zb3z_blk10 :
  And (NatLe (z2v_C 41) (3 ^ 41)) (And (NatLe (z2v_C 42) (3 ^ 42)) (And (Id (z2v_C 42 * ((((((((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 1) * 19) * 13) * 20) * 1) * 1764)) (((((((((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) * 37) * 38) * 39) * 40) * 41) * 42) * (3 * (13 * (11 * 2520))))) (NatLe 1 ((((((((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 1) * 19) * 13) * 20) * 1) * 1764)))).
Proof.
  pose proof zb3z_blk9 as HP9.
  destruct HP9 as (_ & _ & _ & _ & (I40 & Hp40)).  pose proof (zb2gb_C_step 40 ltac:(lia)) as E41.
  assert (G41p : (z2gb_G 41 41 = 1)%nat) by exact (zb3z_id_inv _ _ z3z_G41).
  rewrite G41p in E41.
  destruct (zb3z_gear 40 ((((((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) * 37) * 38) * 39) * 40) 1 ((((((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 1) * 19) * 13) * 20) (zb3z_id_eq _ _ E41) (NatLe_lift 1 1 ltac:(lia)) I40 Hp40) as (I41 & Hp41).
  assert (Hc41 : NatLe ((((((((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) * 37) * 38) * 39) * 40) * 41) * (3 * (13 * (11 * 2520)))) ((((((((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 1) * 19) * 13) * 20) * 1) * 3 ^ 41)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 41 (((((((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) * 37) * 38) * 39) * 40) * 41) (((((((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 1) * 19) * 13) * 20) * 1) Hp41 I41 Hc41) as B41.
  pose proof (zb2gb_C_step 41 ltac:(lia)) as E42.
  assert (G42p : (z2gb_G 42 42 = 1764)%nat) by exact (zb3z_id_inv _ _ z3z_G42).
  rewrite G42p in E42.
  destruct (zb3z_gear 41 (((((((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) * 37) * 38) * 39) * 40) * 41) 1764 (((((((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 1) * 19) * 13) * 20) * 1) (zb3z_id_eq _ _ E42) (NatLe_lift 1 1764 ltac:(lia)) I41 Hp41) as (I42 & Hp42).
  assert (Hc42 : NatLe (((((((((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) * 37) * 38) * 39) * 40) * 41) * 42) * (3 * (13 * (11 * 2520)))) (((((((((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 1) * 19) * 13) * 20) * 1) * 1764) * 3 ^ 42)) by zb3z_Zcmp_tac.
  pose proof (zb3z_link15 42 ((((((((((((((((((((((((((16 * 17) * 18) * 19) * 20) * 21) * 22) * 23) * 24) * 25) * 26) * 27) * 28) * 29) * 30) * 31) * 32) * 33) * 34) * 35) * 36) * 37) * 38) * 39) * 40) * 41) * 42) ((((((((((((((((((((((((((8 * 1) * 54) * 1) * 10) * 21) * 11) * 1) * 96) * 1) * 13) * 9) * 56) * 1) * 150) * 1) * 16) * 11) * 17) * 5) * 216) * 1) * 19) * 13) * 20) * 1) * 1764) Hp42 I42 Hc42) as B42.
  exact (pair B41 (pair B42 (pair I42 Hp42))).
Defined.

(* ====================================================================== *)
(* Section 4. the main statement: the full [1,42] C-value order bound      *)
(*            (the [1,15] leg is taken from zb3j_base15, zero redo).       *)
(* ====================================================================== *)

Theorem zb3z_base42 : forall n : nat,
  NatLe 1 n -> NatLe n 42 -> NatLe (z2v_C n) (3 ^ n).
Proof.
  intros n H1 H42.
  pose proof (NatLe_drop 1 n H1) as H1p.
  pose proof (NatLe_drop n 42 H42) as H42p.
  destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|n43]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  - exfalso. lia.
  - apply zb3j_base15; apply NatLe_lift; lia.
  - apply zb3j_base15; apply NatLe_lift; lia.
  - apply zb3j_base15; apply NatLe_lift; lia.
  - apply zb3j_base15; apply NatLe_lift; lia.
  - apply zb3j_base15; apply NatLe_lift; lia.
  - apply zb3j_base15; apply NatLe_lift; lia.
  - apply zb3j_base15; apply NatLe_lift; lia.
  - apply zb3j_base15; apply NatLe_lift; lia.
  - apply zb3j_base15; apply NatLe_lift; lia.
  - apply zb3j_base15; apply NatLe_lift; lia.
  - apply zb3j_base15; apply NatLe_lift; lia.
  - apply zb3j_base15; apply NatLe_lift; lia.
  - apply zb3j_base15; apply NatLe_lift; lia.
  - apply zb3j_base15; apply NatLe_lift; lia.
  - apply zb3j_base15; apply NatLe_lift; lia.
  - exact (fst zb3z_blk1).
  - exact (fst zb3z_blk2).
  - exact (fst (snd zb3z_blk2)).
  - exact (fst zb3z_blk3).
  - exact (fst (snd zb3z_blk3)).
  - exact (fst (snd (snd zb3z_blk3))).
  - exact (fst (snd (snd (snd zb3z_blk3)))).
  - exact (fst zb3z_blk4).
  - exact (fst (snd zb3z_blk4)).
  - exact (fst zb3z_blk5).
  - exact (fst (snd zb3z_blk5)).
  - exact (fst (snd (snd zb3z_blk5))).
  - exact (fst (snd (snd (snd zb3z_blk5)))).
  - exact (fst zb3z_blk6).
  - exact (fst (snd zb3z_blk6)).
  - exact (fst zb3z_blk7).
  - exact (fst (snd zb3z_blk7)).
  - exact (fst (snd (snd zb3z_blk7))).
  - exact (fst (snd (snd (snd zb3z_blk7)))).
  - exact (fst zb3z_blk8).
  - exact (fst (snd zb3z_blk8)).
  - exact (fst zb3z_blk9).
  - exact (fst (snd zb3z_blk9)).
  - exact (fst (snd (snd zb3z_blk9))).
  - exact (fst (snd (snd (snd zb3z_blk9)))).
  - exact (fst zb3z_blk10).
  - exact (fst (snd zb3z_blk10)).
  - exfalso. lia.
Defined.

(* ====================================================================== *)
(* Section 5. the Set-face exit: the [1,42] instance of the HM2 slot face  *)
(*            (NatLe carrier, extending zb3j_HM2_face_15).                 *)
(* ====================================================================== *)

Theorem zb3z_HM2_face_42 : forall n : nat,
  NatLe 1 n -> NatLe n 42 -> zb3m_HM2_face n.
Proof.
  intros n H1 H42. unfold zb3m_HM2_face.
  apply zb3z_base42; assumption.
Defined.

(* ====================================================================== *)
(* Section 6. assumption audit (one line per statement).                   *)
(* ====================================================================== *)

Print Assumptions zb3z_id_eq.
Print Assumptions zb3z_id_inv.
Print Assumptions zb3z_Zcmp.
Print Assumptions zb3z_inj_mul.
Print Assumptions zb3z_inj_pow.
Print Assumptions zb3z_anchor41.
Print Assumptions z3z_G16.
Print Assumptions z3z_G17.
Print Assumptions z3z_G18.
Print Assumptions z3z_G19.
Print Assumptions z3z_G20.
Print Assumptions z3z_G21.
Print Assumptions z3z_G22.
Print Assumptions z3z_G23.
Print Assumptions z3z_G24.
Print Assumptions z3z_G25.
Print Assumptions z3z_G26.
Print Assumptions z3z_G27.
Print Assumptions z3z_G28.
Print Assumptions z3z_G29.
Print Assumptions z3z_G30.
Print Assumptions z3z_G31.
Print Assumptions z3z_G32.
Print Assumptions z3z_G33.
Print Assumptions z3z_G34.
Print Assumptions z3z_G35.
Print Assumptions z3z_G36.
Print Assumptions z3z_G37.
Print Assumptions z3z_G38.
Print Assumptions z3z_G39.
Print Assumptions z3z_G40.
Print Assumptions z3z_G41.
Print Assumptions z3z_G42.
Print Assumptions zb3z_pos_mul.
Print Assumptions zb3z_gear.
Print Assumptions zb3z_link15.
Print Assumptions zb3z_blk1.
Print Assumptions zb3z_blk2.
Print Assumptions zb3z_blk3.
Print Assumptions zb3z_blk4.
Print Assumptions zb3z_blk5.
Print Assumptions zb3z_blk6.
Print Assumptions zb3z_blk7.
Print Assumptions zb3z_blk8.
Print Assumptions zb3z_blk9.
Print Assumptions zb3z_blk10.
Print Assumptions zb3z_base42.
Print Assumptions zb3z_HM2_face_42.
