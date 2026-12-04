(* ========================================================================= *)
(* Module   : u5c_zeta2_assembly11                                           *)
(* Mission. Assembly of the zeta(2) supply chain at the theta = 1/11 step.  *)
(*   Given the four remainder certificates collected in one Set slot (a     *)
(*   threshold NatLe 8 m, a pointwise cap on term(S m, j)*(j+1)*(j+2), a    *)
(*   partial-fraction step on Wsum, and a Hanson entropy bound              *)
(*   z2v_C (S m) <= 3^(S m)), there exists a denominator d, the Q image of  *)
(*   the Hanson lcm of 1..S m, such that 0 <= d, d <= 3^(m+1), the partial  *)
(*   tail sum stays <= (1/4)*(1/11)^m for every M, and d*d*sum < 1, an      *)
(*   integral separation witness.                                          *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp, HansonLcm,     *)
(*   abl_z2_itg_carrier, abl_dmw2_sharpen_decay, abl_z2_valbridge,          *)
(*   u5c_zeta2_a1_sign11, u5c_zeta2_a2_tail11, u5c_zeta2_gapB;              *)
(*   Stdlib QArith, ZArith, Arith, Lia, Setoid.                             *)
(* References. Beukers 1979 series estimates; the theta = 1/11 certificate  *)
(*   set with competitive threshold m >= 5; the assembly threshold 8 <= m.  *)
(* Constructivity. All conclusions live in Set; proofs are constructive,    *)
(*   ending Defined; zero axioms, zero admits, no classical extensions;     *)
(*   the eight Print Assumptions checks stay Closed under the global        *)
(*   context, and Separate Extraction yields no Obj.magic.                  *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""               *)
(*   u5c_zeta2_assembly11.v                                                 *)
(* ========================================================================= *)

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

(* The gapB module closes Q_scope at its end, so this file reopens it:
   Q-level statements are written globally in the Q scope while nat
   arithmetic stays locally annotated with %nat. *)
Open Scope Q_scope.

(* ============================================================ *)
(* Section 0 : carrier layer. Canonical embedding of the        *)
(* separation denominator and the four faces of the zeta(2)     *)
(* supply chain.                                               *)
(* ============================================================ *)

(* Canonical embedding of the separation denominator: the Q image of
   the Hanson lcm of 1..S m, syntactically the left-hand side of the
   conclusion of z2d_lcm_le_3pow from the gapB module. *)
Definition u5c_z2_dmod (m : nat) : Q :=
  (Z.of_nat (hl_lcm_upto (Datatypes.S m)) # 1)%Q.

(* The four faces of the zeta(2) supply chain, carried in Set: there is
   a denominator d such that (1) 0 <= d; (2) d <= 3^(m+1) (integral
   supply, premise I); (3) for every M the partial tail sum satisfies
   sum_{k<=M} term(S m, k) <= (1/4)*(1/11)^m (premise II);
   (4) d*d*sum < 1 (integral separation witness). *)
Definition u5c_z2_supply_chain (m M : nat) : Set :=
  sigT (fun d : Q =>
    And (QleT' 0 d)
      (And (QleT' d (q_pow 3 (Datatypes.S m)))
        (And (QleT' (zb2_Isum (Datatypes.S m) M) ((1 # 4) * q_pow (1 # 11) m))
             (QltT (d * d * zb2_Isum (Datatypes.S m) M) 1)))).

(* ============================================================ *)
(* Section 1 : head limbs. A q_pow to nat power bridge, then    *)
(* the two supply faces of the head.                            *)
(* ============================================================ *)

(* Power bridge: q_pow at base 3 evaluates to the Q image of the nat
   power, proved by induction on k. *)
Lemma u5c_z2_qpow3_eq : forall k : nat,
  q_pow 3 k == (Z.of_nat (3 ^ k) # 1)%Q.
Proof.
  induction k as [| k IH].
  - reflexivity.
  - cbn [q_pow Nat.pow]. rewrite IH.
    unfold Qeq. cbn [Qnum Qden Qmult Pos.mul].
    rewrite Nat2Z.inj_mul. reflexivity.
Qed.

(* Head limb (1): the denominator embedding is nonnegative. The gapB
   base face is stated as a Qle and lifted to Set through Qle_to_QleT'. *)
Theorem u5c_z2_head_d_ge0 : forall m : nat, QleT' 0 (u5c_z2_dmod m).
Proof.
  intro m. unfold u5c_z2_dmod.
  apply Qle_to_QleT'. exact (zb2gb_natQ_ge0 (hl_lcm_upto (Datatypes.S m))).
Defined.

(* Head limb (2), supplying premise I: the Hanson entropy bound implies
   d <= 3^(m+1). The conversion chain runs z2d_lcm_le_3pow first, then a
   right-hand side conversion through the power bridge. *)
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
  - rewrite u5c_z2_qpow3_eq. apply Qle_refl.
Defined.

(* ============================================================ *)
(* Section 2 : budget hook. The a1/a2 total budget face in Set  *)
(* form, consumed once in the cascade below.                    *)
(* ============================================================ *)

Definition u5c_z2_budget_slot : Set := QleT' (zb2_ia_C1 + (1 # 11)) (1 # 4).

Theorem u5c_z2_budget_limb : u5c_z2_budget_slot.
Proof. exact zb2_ib_C2_delivered. Defined.

(* ============================================================ *)
(* Section 3 : composition cascade. Premise I and premise II,   *)
(* both carried in Set, together give the separation witness.   *)
(* Step one instantiates the five-argument closing statement of *)
(* a2_tail (m, M, 8 <= m, Hpw, Hws) to obtain premise II. Step  *)
(* two obtains premise I from the gapB chain plus the power     *)
(* bridge. With both premises at hand the decay tower of the    *)
(* sharpened module yields d*d*sum < 1 verbatim.                *)
(* ============================================================ *)

Theorem u5c_z2_weld_cascade : forall (m M : nat),
  (8 <= m)%nat ->
  (forall j : nat, (j <= m * m + 2 * m)%nat ->
     QleT' (zb2_term (Datatypes.S m) j
            * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1))
           ((1 # 11) * q_pow (1 # 11) m)) ->
  (forall J' : nat, zb2_ia_Wsum (Datatypes.S J') == zb2_ia_Wsum J' + zb2_ia_W J') ->
  (z2v_C (Datatypes.S m) <= 3 ^ (Datatypes.S m))%nat ->
  QltT (u5c_z2_dmod m * u5c_z2_dmod m * zb2_Isum (Datatypes.S m) M) 1.
Proof.
  intros m M Hm Hpw Hws HC.
  pose proof (zb2_ib_sep2_closed m M Hm Hpw Hws) as HII.
  pose proof (u5c_z2_head_d_bound m HC) as HI.
  assert (Hm5 : (5 <= m)%nat) by lia.
  exact (dmw2_dc_sep_small m M (u5c_z2_dmod m) Hm5 (u5c_z2_head_d_ge0 m) HI HII).
Defined.

(* ============================================================ *)
(* Section 4 : honest remainder slot. The four certificates at  *)
(* explicit argument positions, carried in Set. The threshold   *)
(* and the entropy bound travel as NatLe (the Set order face of *)
(* the S01 base); Hpw follows the closing form of a1/a2; Hws is *)
(* carried as QeqT, with content identical to the upstream      *)
(* green piece.                                                *)
(* ============================================================ *)

Definition u5c_z2_assembly_slot (m M : nat) : Set :=
  And (NatLe 8 m)
    (And (forall j : nat, (j <= m * m + 2 * m)%nat ->
            QleT' (zb2_term (Datatypes.S m) j
                   * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1))
                  ((1 # 11) * q_pow (1 # 11) m))
      (And (forall J' : nat,
              QeqT (zb2_ia_Wsum (Datatypes.S J'))
                   (zb2_ia_Wsum J' + zb2_ia_W J'))
        (NatLe (z2v_C (Datatypes.S m)) (3 ^ (Datatypes.S m))))).

(* ============================================================ *)
(* Section 5 : full assembly, the mission statement. The four   *)
(* remainder certificates given, the zeta(2) supply chain is    *)
(* inhabited. The proof destructures the four certificates,     *)
(* converts the two NatLe premises and the QeqT step through    *)
(* their Set to Q bridges, supplies d as the embedded lcm, and  *)
(* fills each limb in place.                                    *)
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
  exists (u5c_z2_dmod m).
  split.
  - (* Limb 1: 0 <= d, from head limb (1). *)
    exact (u5c_z2_head_d_ge0 m).
  - split.
    + (* Limb 2: d <= 3^(m+1), from the gapB chain plus the power bridge. *)
      exact (u5c_z2_head_d_bound m HC).
    + split.
      * (* Limb 3: tail sum <= (1/4)*(1/11)^m, from the five-argument
           instantiation of the a2_tail closing statement. *)
        exact (zb2_ib_sep2_closed m M Hm Hpw Hws').
      * (* Limb 4: d*d*sum < 1, from the composition cascade. *)
        exact (u5c_z2_weld_cascade m M Hm Hpw Hws' HC).
Defined.

(* ============================================================ *)
(* Section 6 : extraction and assumption audit.                 *)
(* ============================================================ *)

Separate Extraction u5c_zeta2_assembly u5c_z2_weld_cascade u5c_z2_head_d_bound.

Print Assumptions u5c_z2_dmod.
Print Assumptions u5c_z2_supply_chain.
Print Assumptions u5c_z2_qpow3_eq.
Print Assumptions u5c_z2_head_d_ge0.
Print Assumptions u5c_z2_head_d_bound.
Print Assumptions u5c_z2_budget_limb.
Print Assumptions u5c_z2_weld_cascade.
Print Assumptions u5c_zeta2_assembly.
