(* ========================================================================= *)
(* Module   : zb3j_base15                                                   *)
(* Mission. Extension of the Hanson C-value chain bound z2v_C n <= 3^n from *)
(*            the closed opening segment [1,10] to [1,15]: the C-stepper    *)
(*            (zb2gb_C_step) is chained over tiers 11..15 on top of the     *)
(*            ledger's ten-tier constant table, with the diagonal increment *)
(*            product G(14,14) = 14 and G(15,15) = 5 folded back over the   *)
(*            four-tier truncated face (n <= 42 < a_4 = 1807).  The         *)
(*            comparison face anchors on 3^13 = 1594323; tiers 14/15 fold   *)
(*            through Nat.pow_le_mono_r and the fold-backs run on Nat.leb,  *)
(*            so no deep unary value ever leaves the VM heap.               *)
(* Dependencies. S01_BaseRing (Id/And/NatLe carriers, NatLe_drop/           *)
(*            NatLe_lift), abl_z2_dub3, abl_z2_valbridge (z2v_C),           *)
(*            u5c_zeta2_gapB (z2gb_G, zb2gb_C_step), u5c_z3_m2p_ledger      *)
(*            (zb3m_G_ext, zb3m_a4_gt42, zb3m_G_diag_vals,                  *)
(*            zb3m_C_vals_chain, zb3m_C_le_3pow_base, zb3m_HM2_face);       *)
(*            Stdlib Arith/Arith.Factorial/Lia.                             *)
(* References. D. Hanson, lcm(1..n) < 3^n, Canad. Math. Bull. 15 (1972),    *)
(*            33-37; base closure = u5c_z3_m2p_ledger ([1,10], verbatim).   *)
(* Constructivity. every statement face is a Set carrier: order faces are   *)
(*            NatLe (the Nat.leb boolean certificate), identity faces are   *)
(*            Id, conjunctions are the Set product And; zero Prop           *)
(*            statements, zero axioms, zero global assumptions, zero        *)
(*            classical logic.  Prop reasoning (assert ladders, lia,        *)
(*            Nat.leb_le, cancellation) stays in proof bodies; proofs end   *)
(*            Defined; vm_compute only at concrete pins <= 3^13; the        *)
(*            eq-to-Id leaf is the nat-specialized zb3j_id_eq.              *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" zb3j_base15.v    *)
(* ========================================================================= *)

From Stdlib Require Import Arith.Arith Arith.Factorial Lia.
Require Import S01_BaseRing.
Require Import abl_z2_dub3.
Require Import abl_z2_valbridge.
Require Import u5c_zeta2_gapB.
Require Import u5c_z3_m2p_ledger.

(* importing the world modules can leave Q_scope open on top of nat_scope;
   both lines below pin every numeral in this file to the nat face *)
Close Scope Q_scope.
Local Open Scope nat_scope.

(* nat-specialized eq-to-Id bridge: the concrete carrier specialization used
   at every leaf of the Set statement faces (no generic lemma reaches an
   extraction face) *)
Definition zb3j_id_eq (x y : nat) (H : x = y) : Id x y.
Proof. rewrite H. apply id_refl. Defined.

(* ============================================================ *)
(* Section 1. diagonal increment product at tiers 14 and 15, folded  *)
(*            back over the four-tier truncated face (a_4 = 1807)   *)
(* ============================================================ *)

Lemma zb3j_G_diag_14_15 : And (Id (z2gb_G 14 14) 14) (Id (z2gb_G 15 15) 5).
Proof.
  pose proof zb3m_a4_gt42 as Ha4.
  assert (H14 : z2gb_G 14 14 = 14).
  { rewrite (zb3m_G_ext 14 4 14 ltac:(lia) ltac:(lia) ltac:(lia)). reflexivity. }
  assert (H15 : z2gb_G 15 15 = 5).
  { rewrite (zb3m_G_ext 15 4 15 ltac:(lia) ltac:(lia) ltac:(lia)). reflexivity. }
  exact (pair (zb3j_id_eq _ _ H14) (zb3j_id_eq _ _ H15)).
Defined.

(* ============================================================ *)
(* Section 2. the C-value chain over tiers 11..15 (stepper chain,    *)
(*            factorized constant carriers, no factorial expansion): *)
(*            C(11)*1 = 11*C(10), C(12)*24 = 12*C(11),               *)
(*            C(13)*1 = 13*C(12), C(14)*14 = 14*C(13),               *)
(*            C(15)*5 = 15*C(14); the 24 = 12*2 and 15 = 5*3         *)
(*            multiplier alignment runs through associativity, and   *)
(*            the cancellation side uses Nat.mul_cancel_l (proj1).   *)
(* ============================================================ *)

Lemma zb3j_C_vals_11_15 :
  And (Id (z2v_C 11) (22 * 2520))
      (And (Id (z2v_C 12) (11 * 2520))
       (And (Id (z2v_C 13) (13 * (11 * 2520)))
        (And (Id (z2v_C 14) (13 * (11 * 2520)))
             (Id (z2v_C 15) (3 * (13 * (11 * 2520))))))).
Proof.
  pose proof zb3m_a4_gt42 as Ha4.
  assert (GE : z2gb_G 14 14 = 14).
  { rewrite (zb3m_G_ext 14 4 14 ltac:(lia) ltac:(lia) ltac:(lia)). reflexivity. }
  assert (GF : z2gb_G 15 15 = 5).
  { rewrite (zb3m_G_ext 15 4 15 ltac:(lia) ltac:(lia) ltac:(lia)). reflexivity. }
  pose proof zb3m_C_vals_chain
    as (V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8 & V9 & VA).
  destruct zb3m_G_diag_vals
    as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & GA & GB & GC & GD).
  pose proof (zb2gb_C_step 10 ltac:(lia)) as E11.
  pose proof (zb2gb_C_step 11 ltac:(lia)) as E12.
  pose proof (zb2gb_C_step 12 ltac:(lia)) as E13.
  pose proof (zb2gb_C_step 13 ltac:(lia)) as E14.
  pose proof (zb2gb_C_step 14 ltac:(lia)) as E15.
  rewrite GB in E11. rewrite GC in E12. rewrite GD in E13.
  rewrite GE in E14. rewrite GF in E15.
  rewrite VA in E11.
  assert (H2z : (2 <> 0)%nat) by discriminate.
  assert (H12z : (12 <> 0)%nat) by discriminate.
  assert (H14z : (14 <> 0)%nat) by discriminate.
  assert (H5z : (5 <> 0)%nat) by discriminate.
  assert (VAc : z2v_C 10 = 2 * 2520) by exact VA.
  assert (H24r : forall x : nat, (x * 24 = 12 * (2 * x))%nat).
  { intros x. rewrite (Nat.mul_comm x 24).
    rewrite (Nat.mul_assoc 12 2 x). reflexivity. }
  assert (H15d : forall x : nat, (15 * x = 5 * (3 * x))%nat).
  { intros x. rewrite (Nat.mul_assoc 5 3 x). reflexivity. }
  rewrite Nat.mul_1_r in E11.
  assert (HC11 : (11 * (2 * 2520) = 22 * 2520)%nat) by reflexivity.
  assert (W11 : z2v_C 11 = 22 * 2520).
  { transitivity (11 * (2 * 2520)); [exact E11 | exact HC11]. }
  rewrite W11 in E12.
  rewrite (H24r (z2v_C 12)) in E12.
  assert (W12a : (2 * z2v_C 12 = 22 * 2520)%nat)
    by exact (proj1 (Nat.mul_cancel_l (2 * z2v_C 12) (22 * 2520) 12 H12z)
                 E12).
  assert (HC12 : (22 * 2520 = 2 * (11 * 2520))%nat) by reflexivity.
  assert (W12 : z2v_C 12 = 11 * 2520)
    by exact (proj1 (Nat.mul_cancel_l (z2v_C 12) (11 * 2520) 2 H2z)
                 (eq_trans W12a HC12)).
  rewrite Nat.mul_1_r in E13.
  rewrite W12 in E13.
  assert (W13 : z2v_C 13 = 13 * (11 * 2520)) by exact E13.
  rewrite W13 in E14.
  rewrite (Nat.mul_comm (z2v_C 14) 14) in E14.
  assert (W14 : z2v_C 14 = 13 * (11 * 2520))
    by exact (proj1 (Nat.mul_cancel_l (z2v_C 14)
                       (13 * (11 * 2520)) 14 H14z) E14).
  rewrite W14 in E15.
  rewrite (Nat.mul_comm (z2v_C 15) 5) in E15.
  rewrite (H15d (13 * (11 * 2520))) in E15.
  assert (W15 : z2v_C 15 = 3 * (13 * (11 * 2520)))
    by exact (proj1 (Nat.mul_cancel_l (z2v_C 15)
                       (3 * (13 * (11 * 2520))) 5 H5z) E15).
  exact (pair (zb3j_id_eq _ _ W11)
              (pair (zb3j_id_eq _ _ W12)
               (pair (zb3j_id_eq _ _ W13)
                (pair (zb3j_id_eq _ _ W14) (zb3j_id_eq _ _ W15))))).
Defined.

(* ============================================================ *)
(* Section 3. the comparison anchors against the 3^13 base:          *)
(*            13*(11*2520) = 360360 <= 3^13 = 1594323 and            *)
(*            3*360360 = 1081080 <= 3^13 (the decider form computes  *)
(*            inside the Nat.leb face, so the deep unary values      *)
(*            never leave the VM heap)                               *)
(* ============================================================ *)

Lemma zb3j_C13_le_anchor : NatLe (13 * (11 * 2520)) (3 ^ 13).
Proof. apply NatLe_lift. apply Nat.leb_le. vm_compute. reflexivity. Defined.

Lemma zb3j_C15_le_anchor : NatLe (3 * (13 * (11 * 2520))) (3 ^ 13).
Proof. apply NatLe_lift. apply Nat.leb_le. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 4. the main statement: the full [1,15] C-value order      *)
(*            bound ([1,10] leg taken from the ledger base closure)  *)
(* ============================================================ *)

Theorem zb3j_base15 : forall n : nat,
  NatLe 1 n -> NatLe n 15 -> NatLe (z2v_C n) (3 ^ n).
Proof.
  intros n H1 H15.
  pose proof (NatLe_drop 1 n H1) as H1p.
  pose proof (NatLe_drop n 15 H15) as H15p.
  pose proof zb3j_C_vals_11_15 as (WB & WC & WD & WE & WF).
  (* Id-face inversion: the eliminator of Id replaces its index by its
     argument, so each face folds back to a Prop equation at zero
     computation cost (goal becomes x = x, closed by reflexivity) *)
  assert (WBp : z2v_C 11 = 22 * 2520) by (destruct WB; reflexivity).
  assert (WCp : z2v_C 12 = 11 * 2520) by (destruct WC; reflexivity).
  assert (WDp : z2v_C 13 = 13 * (11 * 2520)) by (destruct WD; reflexivity).
  assert (WEp : z2v_C 14 = 13 * (11 * 2520)) by (destruct WE; reflexivity).
  assert (WFp : z2v_C 15 = 3 * (13 * (11 * 2520))) by (destruct WF; reflexivity).
  destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|n16]]]]]]]]]]]]]]]].
  - exfalso. lia.
  - apply NatLe_lift. apply zb3m_C_le_3pow_base; lia.
  - apply NatLe_lift. apply zb3m_C_le_3pow_base; lia.
  - apply NatLe_lift. apply zb3m_C_le_3pow_base; lia.
  - apply NatLe_lift. apply zb3m_C_le_3pow_base; lia.
  - apply NatLe_lift. apply zb3m_C_le_3pow_base; lia.
  - apply NatLe_lift. apply zb3m_C_le_3pow_base; lia.
  - apply NatLe_lift. apply zb3m_C_le_3pow_base; lia.
  - apply NatLe_lift. apply zb3m_C_le_3pow_base; lia.
  - apply NatLe_lift. apply zb3m_C_le_3pow_base; lia.
  - apply NatLe_lift. apply zb3m_C_le_3pow_base; lia.
  - apply NatLe_lift. rewrite WBp.
    apply Nat.leb_le. vm_compute. reflexivity.
  - apply NatLe_lift. rewrite WCp.
    apply Nat.leb_le. vm_compute. reflexivity.
  - apply NatLe_lift. rewrite WDp.
    apply NatLe_drop. exact zb3j_C13_le_anchor.
  - apply NatLe_lift. rewrite WEp.
    apply Nat.le_trans with (m := 3 ^ 13).
    + apply NatLe_drop. exact zb3j_C13_le_anchor.
    + apply Nat.pow_le_mono_r; lia.
  - apply NatLe_lift. rewrite WFp.
    apply Nat.le_trans with (m := 3 ^ 13).
    + apply NatLe_drop. exact zb3j_C15_le_anchor.
    + apply Nat.pow_le_mono_r; lia.
  - exfalso. lia.
Defined.

(* ============================================================ *)
(* Section 5. the Set-face exit: the [1,15] instance of the HM2      *)
(*            slot face (NatLe carrier, extending the ledger's       *)
(*            [1,10] base instance zb3m_HM2_face_base)               *)
(* ============================================================ *)

Theorem zb3j_HM2_face_15 : forall n : nat,
  NatLe 1 n -> NatLe n 15 -> zb3m_HM2_face n.
Proof.
  intros n H1 H15. unfold zb3m_HM2_face.
  apply zb3j_base15; assumption.
Defined.

(* ============================================================ *)
(* Section 6. assumption audit (one line per theorem)                *)
(* ============================================================ *)

Print Assumptions zb3j_G_diag_14_15.
Print Assumptions zb3j_C_vals_11_15.
Print Assumptions zb3j_C13_le_anchor.
Print Assumptions zb3j_C15_le_anchor.
Print Assumptions zb3j_base15.
Print Assumptions zb3j_HM2_face_15.
