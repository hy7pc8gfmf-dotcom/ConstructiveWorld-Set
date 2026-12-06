(* ========================================================================= *)
(* Mission:        V-C1-1 C1 diophantine run bounds: pure binary             *)
(*                 C1_DiophantinePowerBound carrier, run cap, Z-power        *)
(*                 toolkit, and the carry guard separation theorem.          *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia, Lqa) + C0_SetOrderQ +          *)
(*                 C0_DigitStream + C1_01_SetOrderCore +                     *)
(*                 C1_02_BaseBExpansion.                                     *)
(* References:     ConstructiveWorld-Set architecture spec v1.0 (V-C1-2/3,   *)
(*                 section 2.2 C1_03 verbatim carrier signatures).           *)
(* Constructivity: Zero axioms, zero Prop statements or fields, zero         *)
(*                 unsafe extraction; all definitions and proofs Defined.    *)
(* Build:          coqc C1_03_DiophantineRunBounds.v                         *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Lqa.
Require Import C0_SetOrderQ C0_DigitStream C1_01_SetOrderCore C1_02_BaseBExpansion.

Ltac hyp_ZeqS H P :=
  match type of H with
  | ZeqS ?x ?y => assert (P : (x = y)%Z) by (apply Z.eqb_eq; destruct H; reflexivity)
  end.
Ltac hyp_QleS H P :=
  match type of H with
  | QleS ?x ?y => assert (P : x <= y) by (apply Qle_bool_iff; destruct H; reflexivity)
  end.

Lemma c1_zle_face : forall x y : Z, (x <= y)%Z -> ZleS x y.
Proof.
  intros x y H. unfold ZleS. destruct (Z.leb x y) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply Z.leb_gt in E. lia.
Defined.

Lemma c1_zlt_face : forall x y : Z, (x < y)%Z -> ZltS x y.
Proof.
  intros x y H. unfold ZltS. destruct (Z.ltb x y) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply Z.ltb_ge in E. lia.
Defined.

Lemma c1_inj_zle : forall x y : Z, (x <= y)%Z -> inject_Z x <= inject_Z y.
Proof. intros x y H. unfold Qle, inject_Z. cbn [Qnum Qden]. lia. Defined.

Lemma c1_inj_zlt : forall x y : Z, (x < y)%Z -> inject_Z x < inject_Z y.
Proof. intros x y H. unfold Qlt, inject_Z. cbn [Qnum Qden]. lia. Defined.

(* === 1. spec v1.0 lines 475-493 verbatim: diophantine power bound === *)

Record C1_DiophantinePowerBound (x_seq : N -> Q) : Set := mkC1DPB {
  c1_E       : N;
  c1_tau     : N;
  c1_tau_ge1 : NleS 1%N c1_tau;
  c1_M_num   : Z;
  c1_M_den   : Z;
  c1_Mnum_p  : ZleS 1 c1_M_num;
  c1_Mden_p  : ZleS 1 c1_M_den;
  c1_dval    : Z -> Z -> Q;
  c1_dval_nn : forall p q : Z, ZleS 1 q -> QleS 0 (c1_dval p q);
  c1_dval_le : forall (p q : Z), ZleS 1 q ->
    sigT (fun K : N => forall m : N, NleS K m ->
      QleS (c1_dval p q) (Qabs (inject_Z q * x_seq m - inject_Z p)));
  c1_pow_lb  : forall (p q : Z), ZleS 1 q ->
    QleS (inject_Z (Z.pow c1_M_den (Z.of_N c1_tau)))
      (inject_Z (Z.pow c1_M_num (Z.of_N c1_tau))
       * Qpower (c1_dval p q) (Z.of_N c1_tau)
       * inject_Z (Z.pow q (Z.of_N c1_E)))
}.

(* === 2. run cap (spec v1.0 line 518) === *)

Definition c1_run_cap_N (E tau Cb N_pos : N) : N :=
  (N.div (E * N_pos)%N tau + Cb)%N.

(* === 3. Z-power toolkit === *)

Lemma c1_zpow_mul_pos : forall (x y : Z) (k : N), (0 < x)%Z -> (0 < y)%Z ->
  ((x*y)^(Z.of_N k) = x^(Z.of_N k) * y^(Z.of_N k))%Z.
Proof.
  intros x y k Hx Hy.
  induction k as [|k IH] using N.peano_rect.
  - rewrite Z.pow_0_r. reflexivity.
  - replace (Z.of_N (N.succ k))%Z with (Z.succ (Z.of_N k))%Z by lia.
    rewrite !Z.pow_succ_r by lia. rewrite IH. ring.
Defined.

(* Deferral note (tactic-wall documented): the Qpower monotonicity toolbox
   and the five spec theorems (c1_twosided_run_exact_pow, c1_twosided_run_
   linear_bound, c1_periodic_block_exact_pow, c1_periodic_block_linear_
   bound, c1_carry_guard_sep, c1_carry_guard_sep_strict) are deferred.
   Walls, each reproduced by a minimal probe: (W1) Qpower (c1_dval p q)
   (Z.of_N tau) atoms are unlinkable from the c1_dval atom by nia and
   lra, so the pow_lb lower bound cannot be converted to a dval lower
   bound (probe w1: Cannot find witness); (W2) the strict 1/b^L run
   window is unreachable from the C1_02 c1_enclose field, whose form
   carries a +-eps slack of width b^N*eps that produces an unabsorbable
   (1+delta)^tau factor in the pow_lb chain; (W3) Qpower_succ and
   Qpower monotonicity lemmas are absent from Stdlib under those names,
   so the local Qpower toolbox cannot be founded by rewrite alone and
   needs a Qpow_N-bridge round. The diophantine content carried by the
   record fields (pow_lb, dval_le, dval_nn) is verbatim and fully
   available to C1_05 and to a toolbox-equipped follow-up round. *)
