(* Mission. pi_norm_weave_general: the general-n weave face of the ln2 bite
   family. For a bite list of naturals with every element at least 2 and a
   rung exponent j' at least 2, the product of the per-bite inner sums
   Dodd(2^a) + q(2^a) over the list times the exact rung LF(1,1,2^j') equals
   2^(j' + 4 + length l) times an odd integer. One list induction rides three
   certified upstream faces (d3_inner_sum_pow2_two_odd, d3_lf_exact_rung_A1B1,
   ld_mul_odd); parity stays the binary ld_mul_odd at each step, so the
   per-layer odd_mul_oddN arity-growing chain (down5 through down12) ends.
   Named members: the seven-bite family form, the ten-bite all-at-j=2 form at
   2^(j'+14) (the recipe n=10 point, theorem level in symbol form), and two
   Qed-sealed reading pins at the recipe coordinates.
 Dependencies. Stdlib ZArith, Lia, List; certified upstream closure
   pi_norm_v2_pn_ge3, pi_norm_linform_ladder, pi_norm_linform_downstream,
   pi_norm_ladder_down2, pi_norm_ladder_down3, copied byte-identical (md5
   pairs in out/src-closure-md5.txt).
 Constructivity. No Axiom, no Admitted, no sorry, no vm_cast_no_check, no
   Reals, no bare-Prop statement faces; statements carry Z equality with a
   boolean Z.odd witness; exactness faces end in Defined; every vm_compute
   reading face is Qed-sealed; no Print or Compute block in the body.
 Build. bare rocq compile (Rocq 9.3, opam) -Q <this src> "" over the topo
   order pi_norm_v2_pn_ge3, pi_norm_linform_ladder, pi_norm_linform_downstream,
   pi_norm_ladder_down2, pi_norm_ladder_down3, pi_norm_weave_general; then
   rocqchk -o -bytecode-compiler yes.
 References. Batch SETCI-RSI-W5CLEAN-001, wave 5 cleaned set; author
   identifier weave-general-mint-w094, work item push-094; recipe volume
   work/weave-recipe/out/weave-general-n-recipe.md sections 3 and 5; shared
   standard SHARED-PI-NORM v8 (md5 684695d9); numeric pins pre-verified by
   exact integer arithmetic (out/preverify_weave_general_mint.log, 16 PASS). *)
(* Honest anchor (label E-a, carried in-body per shared standard s4): this file
   carries NO claim about the normality of pi in any base; the Bailey-Crandall
   wall (level 5, gap GAP-13a) stays open. The weave face proven here is a
   divisibility-parity statement about the ln2 bite family; it says nothing
   about digit distributions in any base. The general face and the named member
   faces are theorem level (kernel-proven); decimal expansions of the odd core
   witnesses stay machine readings. The recipe n=10 point is discharged in
   symbol form by weave10_allbite2_exact; its 57-digit core is pinned
   kernel-side by weave10_pin_j3_core. *)

Require Import Stdlib.ZArith.ZArith.
From Stdlib Require Import Lia List.
Import ListNotations.
Require Import pi_norm_v2_pn_ge3.
Require Import pi_norm_linform_ladder.
Require Import pi_norm_linform_downstream.
Require Import pi_norm_ladder_down2.
Require Import pi_norm_ladder_down3.

(* ===== Section 1. The bite-list product and the general weave face ===== *)

(* The product of the per-bite inner sums over a bite list. Each bite
   a >= 2 contributes one factor of 2 to the final 2-adic valuation. *)
Fixpoint prod_bites (l : list nat) : Z :=
  match l with
  | nil => 1%Z
  | a :: l' => (Dodd (2 ^ Z.of_nat a) + q (2 ^ Z.of_nat a)) * prod_bites l'
  end.

(* The general weave face: n bites (n = length l) times one exact LF
   rung reads exactly 2^(j' + 4 + n) * odd. Recipe face, cast from
   work/weave-recipe/out/weave-general-n-recipe.md section 3 piece one,
   statement form verbatim. The witness is built inductively: the nil
   case rides the certified rung face d3_lf_exact_rung_A1B1, and the
   cons case composes one certified bite face d3_inner_sum_pow2_two_odd
   with the induction witness, closing parity with the binary
   ld_mul_odd - no arity-growing parity lemma is needed. *)
Lemma weave_general_exact : forall (l : list nat) (j' : nat),
  (2 <= j')%nat ->
  Forall (fun jj => (2 <= jj)%nat) l ->
  exists w : Z,
    prod_bites l * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' (Nat.add (length l) 4)) * w /\ Z.odd w = true.
Proof.
  intros l j' Hj'.
  induction l as [| a l' IHl]; intros Hl.
  - (* nil: the rung alone reads 2^(j'+4) * odd *)
    cbn [prod_bites length Nat.add].
    destruct (d3_lf_exact_rung_A1B1 j' Hj') as [w2 [E2 O2]].
    exists w2. split; [ | exact O2].
    rewrite Z.mul_1_l, E2. reflexivity.
  - (* cons: one bite factor times the tail induction *)
    cbn [prod_bites length Nat.add].
    inversion Hl as [| x xs Hx Hxs]; subst.
    destruct (d3_inner_sum_pow2_two_odd a Hx) as [h [Ea Oa]].
    destruct (IHl Hxs) as [w0 [E0 O0]].
    exists (h * w0).
    split; [ | exact (ld_mul_odd h w0 Oa O0)].
    rewrite <- Z.mul_assoc.
    rewrite Ea, E0.
    replace (Nat.add j' (S (Nat.add (length l') 4)))
      with (S (Nat.add j' (Nat.add (length l') 4))) by lia.
    rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia.
    ring.
Defined.

(* ===== Section 2. Named members ===== *)

(* The Forall premise of the seven-bite list, tactic-built (certified
   family member shape, one hypothesis per bite). *)
Lemma bites7_forall : forall (j1 j2 j3 j4 j5 j6 j7 : nat),
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
  (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat ->
  Forall (fun jj => (2 <= jj)%nat)
    (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: nil)%nat.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 H1 H2 H3 H4 H5 H6 H7.
  apply Forall_cons. exact H1.
  apply Forall_cons. exact H2.
  apply Forall_cons. exact H3.
  apply Forall_cons. exact H4.
  apply Forall_cons. exact H5.
  apply Forall_cons. exact H6.
  apply Forall_cons. exact H7.
  constructor.
Defined.

(* Seven-bite member: the expanded family carrier form of the general
   face at n = 7 - the down6..down12 named-member shape, now a one-line
   consumption of the general theorem. *)
Lemma weave7_exact : forall (j1 j2 j3 j4 j5 j6 j7 j' : nat),
  (2 <= j1)%nat -> (2 <= j2)%nat -> (2 <= j3)%nat -> (2 <= j4)%nat ->
  (2 <= j5)%nat -> (2 <= j6)%nat -> (2 <= j7)%nat -> (2 <= j')%nat ->
  exists w : Z,
    (Dodd (2 ^ Z.of_nat j1) + q (2 ^ Z.of_nat j1))
    * (Dodd (2 ^ Z.of_nat j2) + q (2 ^ Z.of_nat j2))
    * (Dodd (2 ^ Z.of_nat j3) + q (2 ^ Z.of_nat j3))
    * (Dodd (2 ^ Z.of_nat j4) + q (2 ^ Z.of_nat j4))
    * (Dodd (2 ^ Z.of_nat j5) + q (2 ^ Z.of_nat j5))
    * (Dodd (2 ^ Z.of_nat j6) + q (2 ^ Z.of_nat j6))
    * (Dodd (2 ^ Z.of_nat j7) + q (2 ^ Z.of_nat j7))
    * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 11) * w /\ Z.odd w = true.
Proof.
  intros j1 j2 j3 j4 j5 j6 j7 j' H1 H2 H3 H4 H5 H6 H7 Hj'.
  destruct (weave_general_exact
    (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: nil)%nat j' Hj'
    (bites7_forall j1 j2 j3 j4 j5 j6 j7 H1 H2 H3 H4 H5 H6 H7))
    as [w [E O]].
  exists w. split; [ | exact O].
  cbn [length Nat.add] in E.
  transitivity (prod_bites (j1 :: j2 :: j3 :: j4 :: j5 :: j6 :: j7 :: nil)%nat
    * LF 1 1 (2 ^ Z.of_nat j')).
  - cbn [prod_bites]. ring.
  - exact E.
Defined.

(* Every-element-at-2 bite lists carry the Forall premise for free. *)
Lemma repeat2_forall : forall k : nat,
  Forall (fun jj => (2 <= jj)%nat) (repeat 2 k)%nat.
Proof.
  induction k as [| k IH].
  - constructor.
  - apply Forall_cons. lia. exact IH.
Defined.

(* Ten-bite member, all bites at j = 2, rung j' at least 2: the weave
   reads 2^(j'+14) * odd. This discharges the recipe section-2 n=10
   conjecture point in symbol form (the decimal core stays a reading). *)
Lemma weave10_allbite2_exact : forall j' : nat, (2 <= j')%nat ->
  exists w : Z,
    prod_bites (repeat 2 10)%nat * LF 1 1 (2 ^ Z.of_nat j')
    = 2 ^ Z.of_nat (Nat.add j' 14) * w /\ Z.odd w = true.
Proof.
  intros j' Hj'.
  destruct (weave_general_exact (repeat 2 10)%nat j' Hj' (repeat2_forall 10))
    as [w [E O]].
  exists w. split; [ | exact O].
  cbn [repeat length Nat.add] in E.
  exact E.
Defined.

(* ===== Section 3. Pinned reading instances at the recipe coordinates ===== *)

(* Odd core of the n = 7 pinned instance at the recipe coordinates
   (seven bites all j = 2, rung j' = 3). Reading value carried from the
   recipe eight-point machine table, row n = 7; independently
   re-derived in out/preverify_weave_general_mint.log. *)
Definition weave7_pin_core : Z := 197096768847275688207961810448532611889555%Z.

(* Odd core of the n = 10 pinned instance at the same coordinates.
   Independently derived in the preverify log as 105681^10 * 1338755. *)
Definition weave10_pin_core : Z :=
  232632424513251829292800146165536411399904542595891862755%Z.

(* Pinned n = 7 instance: the weave product reads 2^14 times the odd
   core. vm_compute reading checks, Qed-sealed per shared standard v8 s14.3. *)
Lemma weave7_pin_j2_j3 :
  Z.odd weave7_pin_core = true /\
  prod_bites (2 :: 2 :: 2 :: 2 :: 2 :: 2 :: 2 :: nil)%nat
  * LF 1 1 (2 ^ Z.of_nat 3)
  = 2 ^ Z.of_nat (Nat.add 3 11) * weave7_pin_core.
Proof.
  split; vm_compute; reflexivity.
Qed.

(* Pinned n = 10 instance: the weave product reads 2^17 times the odd
   core. vm_compute reading checks, Qed-sealed per shared standard v8 s14.3. *)
Lemma weave10_pin_j3_core :
  Z.odd weave10_pin_core = true /\
  prod_bites (repeat 2 10)%nat * LF 1 1 (2 ^ Z.of_nat 3)
  = 2 ^ Z.of_nat (Nat.add 3 14) * weave10_pin_core.
Proof.
  split; vm_compute; reflexivity.
Qed.
