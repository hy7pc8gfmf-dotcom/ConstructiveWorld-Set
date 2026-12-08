(* ========================================================================= *)
(* counting_transfer.v                                                       *)
(* Mission.  the certified-reach counting-transfer face of the transfer      *)
(*           protocol: window counting of the eps-shifted layer b + e is     *)
(*           bounded by window counting of the base layer b plus the count  *)
(*           of the e-neighborhood of the window.  Instantiated at the       *)
(*           pinned rational layer Iof = 16^n * eps_trunc(0, n) and the      *)
(*           certified tail bracket eps_br = eps_trunc + rem_bd.             *)
(* Dependencies.   C0_SetOrderQ, pn0_carrier_toolbox, pn3_atan_series,             *)
(*           pn3_bbp_formula, pn_w3_beta, pn_w3_gamma, transfer_bd_crl1p;    *)
(*           Stdlib Bool PeanoNat NArith ZArith QArith Lia.                  *)
(* References.     c1-transfer-refine.md section 3.5 (face five); pinned scale     *)
(*           pn10_COMMON_DATA.md section 1 (I_n definition).                 *)
(* Constructivity. zero assumption imports, Set-carried BoolEq counting faces, proofs end     *)
(*           Defined.                                                        *)
(* Build.    coqc -native-compiler no -bytecode-compiler yes                 *)
(*           -q -Q <sandbox> "" counting_transfer.v                          *)
(* ========================================================================= *)
Require Import C0_SetOrderQ pn0_carrier_toolbox pn3_atan_series pn3_bbp_formula pn_w3_beta pn_w3_gamma transfer_bd_crl1p.
From Stdlib Require Import Bool PeanoNat Arith NArith ZArith QArith Lia.
Open Scope Q_scope.

(* Window membership on Q: lo <= x < hi, in the negb-Qle_bool idiom.        *)
Definition winb (x lo hi : Q) : bool :=
  andb (Qle_bool lo x) (negb (Qle_bool hi x)).

(* e-neighborhood of the window: lo - e <= x < hi + e.  The counting bound  *)
(* uses the neighborhood as a whole (superset of the disjoint adjacency);   *)
(* the resulting count inequality is the certified-reach transfer face.     *)
Definition adjb (x e lo hi : Q) : bool :=
  andb (Qle_bool (lo - e) x) (negb (Qle_bool (hi + e) x)).

Fixpoint cnt (r : nat -> Q) (N : nat) (lo hi : Q) : nat :=
  match N return nat with
  | 0%nat => 0%nat
  | S N'%nat =>
      if winb (r N') lo hi then S (cnt r N' lo hi) else cnt r N' lo hi
  end.

Fixpoint adjcnt (b : nat -> Q) (e : nat -> Q) (N : nat) (lo hi : Q) : nat :=
  match N return nat with
  | 0%nat => 0%nat
  | S N'%nat =>
      if adjb (b N') (e N') lo hi
      then S (adjcnt b e N' lo hi) else adjcnt b e N' lo hi
  end.

Lemma qle_plus : forall x e : Q, QleS 0 e -> x <= x + e.
Proof.
  intros x e He.
  assert (H3 : (0 + x)%Q <= (e + x)%Q)
    by (apply (Qplus_le_compat 0 e x x (qleS_imp _ _ He) (Qle_refl x))).
  assert (Erg3 : (0 + x)%Q == x) by ring.
  assert (Erg4 : (e + x)%Q == x + e) by ring.
  rewrite Erg3 in H3. rewrite Erg4 in H3. exact H3.
Defined.

(* Pointwise: a positive shift landing in the window puts the base in the   *)
(* e-neighborhood.                                                          *)
Lemma pt_transfer : forall (b0 e0 lo hi : Q), QleS 0 e0 ->
  winb (b0 + e0) lo hi = true -> adjb b0 e0 lo hi = true.
Proof.
  intros b0 e0 lo hi He0 Hw.
  apply andb_true_iff in Hw. destruct Hw as [Hw1 Hw2].
  apply negb_true_iff in Hw2.
  pose proof (proj1 (Qle_bool_iff _ _) Hw1) as Hlo.
  assert (Hneg : ~ ((hi <= b0 + e0)%Q)).
  { intro Hcc. pose proof (proj2 (Qle_bool_iff _ _) Hcc) as Ht.
    rewrite Ht in Hw2. discriminate Hw2. }
  pose proof (Qnot_le_lt _ _ Hneg) as Hhi.
  (* lower: lo - e0 <= b0 *)
  assert (Hlow : Qle (lo + (- e0)) b0).
  { assert (H2 : Qle (lo + (- e0)) ((b0 + e0) + (- e0)))
      by (apply (Qplus_le_compat lo (b0 + e0) (- e0) (- e0) Hlo (Qle_refl _)));
    assert (Erg : ((b0 + e0) + (- e0))%Q == b0) by ring;
    rewrite Erg in H2; exact H2. }
  (* upper: b0 < hi + e0 *)
  assert (Hb1 : b0 <= b0 + e0) by (apply qle_plus; exact He0).
  assert (Hup : Qle hi (hi + e0)) by (apply qle_plus; exact He0).
  assert (Hb2 : b0 < hi + e0)
    by (apply (Qle_lt_trans b0 (b0 + e0) (hi + e0) Hb1);
       apply (Qlt_le_trans (b0 + e0) hi (hi + e0) Hhi Hup)).
  unfold adjb. apply andb_true_iff. split.
  - apply (proj2 (Qle_bool_iff _ _)). exact Hlow.
  - apply negb_true_iff. destruct (Qle_bool (hi + e0) b0) eqn:Ex.
    + pose proof (proj1 (Qle_bool_iff _ _) Ex) as Exr.
      exfalso. apply (Qlt_not_le b0 (hi + e0) Hb2). exact Exr.
    + reflexivity.
Defined.

Theorem counting_transfer : forall (N : nat) (lo hi : Q) (b e : nat -> Q),
  QleS lo hi ->
  (forall n : nat, (n < N)%nat -> QleS 0 (e n)) ->
  BoolEq (Nat.leb (cnt (fun n => b n + e n) N lo hi)
                  (cnt b N lo hi + adjcnt b e N lo hi)) true.
Proof.
  intros N lo hi b e Hwh Hew.
  induction N as [|N IH].
  - apply ctb_eq_to_booleq. cbn [cnt adjcnt]. vm_compute. reflexivity.
  - cbn [cnt adjcnt].
    pose proof (Hew N (Nat.lt_succ_diag_r N)) as HeN.
    assert (HewN : forall n : nat, (n < N)%nat -> QleS 0 (e n))
      by (intros n Hn; apply Hew; lia).
    pose proof (ctb_booleq_to_eq _ _ (IH HewN)) as IHb.
    pose proof (proj1 (Nat.leb_le _ _) IHb) as IHr.
    destruct (winb (b N + e N) lo hi) eqn:Hwr.
    + assert (Hadj : adjb (b N) (e N) lo hi = true)
        by (apply (pt_transfer (b N) (e N) lo hi HeN Hwr)).
      destruct (winb (b N) lo hi) eqn:Hwb.
      * destruct (adjb (b N) (e N) lo hi) eqn:Hab.
        -- apply ctb_eq_to_booleq.
           apply (proj2 (Nat.leb_le _ _)). cbn. lia.
        -- discriminate Hadj.
      * destruct (adjb (b N) (e N) lo hi) eqn:Hab.
        -- apply ctb_eq_to_booleq.
           apply (proj2 (Nat.leb_le _ _)). cbn. lia.
        -- discriminate Hadj.
    + destruct (winb (b N) lo hi) eqn:Hwb.
      * destruct (adjb (b N) (e N) lo hi) eqn:Hab.
        -- apply ctb_eq_to_booleq.
           apply (proj2 (Nat.leb_le _ _)). cbn. lia.
        -- apply ctb_eq_to_booleq.
           apply (proj2 (Nat.leb_le _ _)). cbn. lia.
      * destruct (adjb (b N) (e N) lo hi) eqn:Hab.
        -- apply ctb_eq_to_booleq.
           apply (proj2 (Nat.leb_le _ _)). cbn. lia.
        -- apply ctb_eq_to_booleq.
           apply (proj2 (Nat.leb_le _ _)). cbn. lia.
Defined.

(* The certified tail bracket is nonnegative. *)
Lemma eps_br_pos : forall n L : nat, QleS 0 (eps_br n L).
Proof.
  intros n L. unfold eps_br.
  assert (Ht : QleS 0 (eps_trunc n L)).
  { induction L as [|L IHL].
    - apply qleS_intro. cbn [eps_trunc]. apply Qle_refl.
    - cbn [eps_trunc].
      assert (Hkl : (1 <= n + S L)%nat) by lia.
      apply (qleS_transS _ (0 + (c (n + S L) / q16 (S L))%Q)).
      + apply qleS_intro.
        assert (Ed : (0 + (c (n + S L) / q16 (S L)))%Q
                     == c (n + S L) / q16 (S L)) by ring.
        rewrite Ed.
        unfold Qdiv.
        apply Qmult_le_0_compat.
        * apply Qlt_le_weak. exact (qltS_imp _ _ (c_pos (n + S L) Hkl)).
        * apply Qlt_le_weak. exact (qltS_imp _ _ (q16_inv_pos (S L))).
      + apply qleS_intro.
        apply (Qplus_le_compat _ _ _ _).
        * exact (qleS_imp _ _ IHL).
        * apply Qle_refl. }
  assert (Hr : QleS 0 (rem_bd n L)).
  { unfold rem_bd, Qdiv. apply qleS_intro. apply Qmult_le_0_compat.
    - apply Qlt_le_weak. exact (qltS_imp _ _ (q16_inv_pos L)).
    - apply Qlt_le_weak. apply qltS_imp. apply natQ_inv_pos.
      apply tld_nat_pos_mul; lia. }
  apply (qleS_transS _ (0 + 0)%Q).
  - apply qleS_intro. apply Qle_refl.
  - apply qleS_intro.
    exact (Qplus_le_compat 0 (eps_trunc n L) 0 (rem_bd n L)
             (qleS_imp _ _ Ht) (qleS_imp _ _ Hr)).
Defined.

(* Pinned rational layer (pn10_COMMON_DATA.md s.1): I_n = 16^n * sum a_k/16^k *)
Definition Iof (n : nat) : Q := q16 n * eps_trunc 0 n.

Theorem counting_transfer_eps : forall (N L : nat) (lo hi : Q), QleS lo hi ->
  BoolEq (Nat.leb (cnt (fun n => Iof n + eps_br n L) N lo hi)
                  (cnt Iof N lo hi + adjcnt Iof (fun n => eps_br n L) N lo hi)) true.
Proof.
  intros N L lo hi Hwh.
  apply (counting_transfer N lo hi Iof (fun n => eps_br n L) Hwh).
  intros n HnN. apply eps_br_pos.
Defined.

Print Assumptions counting_transfer.
Print Assumptions counting_transfer_eps.
Print Assumptions pt_transfer.
Print Assumptions eps_br_pos.

From Stdlib Require Import Extraction.
Separate Extraction Iof cnt adjcnt counting_transfer counting_transfer_eps.
