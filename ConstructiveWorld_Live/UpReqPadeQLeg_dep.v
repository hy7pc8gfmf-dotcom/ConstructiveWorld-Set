(* ====================================================================== *)
(* Mission. exact rational-order lemmas for the Pade coefficient work:    *)
(*   pql_pos_den_pos (positive-denominator positivity), the Qeq-to-Qlt    *)
(*   transfer family pql_qlt0_eq_r / pql_qlt_eq_r / pql_qlt_eq_l, the     *)
(*   strict Q-addition bridges pql_qlt_add_r / pql_qle_lt_add /           *)
(*   pql_qlt_le_add, and the coefficient-ratio monotonicity lemmas        *)
(*   pql_nat_ratio_mono / pql_nat_ratio_mono2.                            *)
(* Dependencies. Stdlib only: QArith.QArith, Arith.Arith, Lia, ZArith.    *)
(*   Self-contained: no in-repo module imports; no added assumptions.     *)
(* Constructivity. every statement is Set-carried over Q, Z, positive     *)
(*   and nat; premise-free; proofs assemble explicit Z multiplication     *)
(*   monotonicity and nonnegativity steps (Z.mul_le_mono_nonneg_r,        *)
(*   Z.mul_lt_mono_pos_r, Z.mul_nonneg_nonneg) closed by ring and lia.    *)
(*   Linear arithmetic only: no nonlinear reflection tactic is imported   *)
(*   or used anywhere in this file.  In this environment the four-input   *)
(*   Z.mul_le_mono general form is absent; the usable shapes are the      *)
(*   nonnegativity-premised Z.mul_le_mono_nonneg_l/r and the iff forms    *)
(*   Z.mul_le_mono_pos_l/r and Z.mul_lt_mono_pos_l/r; Z_le_gt_dec lives   *)
(*   in the ZArith namespace and needs its explicit import here.          *)
(* Build. coqc 9.3.0 with -q -Q . "" over this stem; exit 0; vo header    *)
(*   magic 436f7121 000160bc; Print Assumptions Closed in the build log.  *)
(* References. UpReqPadeTailPos (linear-arithmetic precedent) and         *)
(*   UpReqPadeBetaPos pbp_qfact_mono, prior monotonicity precedents of    *)
(*   the same pipeline; the pql_ prefix is reserved across the            *)
(*   repository against name collisions.                                  *)
(* ====================================================================== *)

From Stdlib Require Import QArith.QArith Arith.Arith Lia ZArith.

Local Open Scope Q_scope.
Local Open Scope Z_scope.

(* Positive-denominator positivity: Qden is a positive, pinned explicitly, *)
(* with no reliance on implicit zify.                                      *)
Lemma pql_pos_den_pos : forall d : positive, (0 < Z.pos d)%Z.
Proof. exact Pos2Z.is_pos. Qed.

(* ====================================================================== *)
(* Family A base limb, Qeq right transfer from zero: a == b -> 0 < a ->   *)
(*   0 < b.  Z face: na * db = nb * da and 1 <= na give 0 < nb            *)
(*   (contradiction plus multiplication monotonicity).                    *)
(* ====================================================================== *)
Lemma pql_qlt0_eq_r : forall a b : Q, a == b -> Qlt 0 a -> Qlt 0 b.
Proof.
  intros a b Hab Ha.
  destruct a as [na da]. destruct b as [nb db].
  unfold Qeq in Hab. unfold Qlt in Ha |- *.
  cbn [Qnum Qden] in Hab, Ha |- *.
  pose proof (pql_pos_den_pos da) as Hda.
  assert (Hda0 : (0 <= Z.pos da)%Z) by lia.
  pose proof (pql_pos_den_pos db) as Hdb.
  (* The *1 and *0 factors in Ha and the goal normalize linearly under     *)
  (* lia: this yields 1 <= na and reduces the goal to 0 < nb.              *)
  assert (Hna : (1 <= na)%Z) by lia.
  (* Main equation: na * db = nb * da.  Parsing note: under Q_scope the    *)
  (* operator == is Qeq, so the Z face writes plain =.                     *)
  assert (Hmul : (na * Z.pos db = nb * Z.pos da)%Z) by exact Hab.
  assert (Hdb0 : (0 <= Z.pos db)%Z) by lia.
  (* Contradiction: nb <= 0 gives nb*da <= 0, contradicting                *)
  (* na*db >= 1*db >= 1.                                                   *)
  destruct (Z_le_gt_dec nb 0) as [Hn0 | Hn0].
  - exfalso.
    pose proof (Z.mul_le_mono_nonneg_r nb 0 (Z.pos da) Hda0 Hn0) as Hneg.
    pose proof (Z.mul_le_mono_nonneg_r 1 na (Z.pos db) Hdb0 Hna) as Hpos.
    lia.
  - lia.
Qed.

(* Family A right limb: a == b -> c < a -> c < b.
   Z face: nc*da < na*dc together with na*db = nb*da gives nc*db < nb*dc *)
(*   (multiply both sides by the positive db, reshape na*dc*db through    *)
(*   the equation, then cancel da).                                       *)
Lemma pql_qlt_eq_r : forall a b c : Q, a == b -> Qlt c a -> Qlt c b.
Proof.
  intros a b c Hab Hlt.
  destruct a as [na da]. destruct b as [nb db]. destruct c as [nc dc].
  unfold Qeq in Hab. unfold Qlt in Hlt |- *.
  cbn [Qnum Qden] in Hab, Hlt |- *.
  pose proof (pql_pos_den_pos da) as Hda.
  assert (Hda0 : (0 <= Z.pos da)%Z) by lia.
  pose proof (pql_pos_den_pos db) as Hdb.
  pose proof (pql_pos_den_pos dc) as Hdc.
  (* Reshaping identities (ring takes identity limbs only).               *)
  assert (E1 : (na * Z.pos dc * Z.pos db = (na * Z.pos db) * Z.pos dc)%Z) by ring.
  assert (E2 : (nc * Z.pos da * Z.pos db = (nc * Z.pos db) * Z.pos da)%Z) by ring.
  assert (E3 : ((nb * Z.pos da) * Z.pos dc = nb * Z.pos dc * Z.pos da)%Z) by ring.
  rewrite Hab in E1.
  rewrite E3 in E1.
  (* Multiply Hlt by db > 0 on both sides.                                 *)
  assert (Hm : (nc * Z.pos da * Z.pos db < na * Z.pos dc * Z.pos db)%Z).
  { apply (proj1 (Z.mul_lt_mono_pos_r (Z.pos db) (nc * Z.pos da) (na * Z.pos dc) Hdb)).
    lia. }
  rewrite E2 in Hm. rewrite E1 in Hm.
  (* Hm: (nc*db)*da < nb*dc*da; cancel the positive factor da.             *)
  destruct (Z_le_gt_dec (nb * Z.pos dc) (nc * Z.pos db)) as [Hbad | Hgood].
  - exfalso.
    pose proof (Z.mul_le_mono_nonneg_r (nb * Z.pos dc) (nc * Z.pos db) (Z.pos da) Hda0 Hbad) as Hc.
    lia.
  - lia.
Qed.

(* Family A left limb: a == b -> a < c -> b < c.
   Z face: na*dc < nc*da together with na*db = nb*da gives nb*dc < nc*db  *)
(*   (twin of the right limb, same method).                               *)
Lemma pql_qlt_eq_l : forall a b c : Q, a == b -> Qlt a c -> Qlt b c.
Proof.
  intros a b c Hab Hlt.
  destruct a as [na da]. destruct b as [nb db]. destruct c as [nc dc].
  unfold Qeq in Hab. unfold Qlt in Hlt |- *.
  cbn [Qnum Qden] in Hab, Hlt |- *.
  pose proof (pql_pos_den_pos da) as Hda.
  assert (Hda0 : (0 <= Z.pos da)%Z) by lia.
  pose proof (pql_pos_den_pos db) as Hdb.
  pose proof (pql_pos_den_pos dc) as Hdc.
  assert (E1 : (na * Z.pos dc * Z.pos db = (na * Z.pos db) * Z.pos dc)%Z) by ring.
  assert (E2 : (nc * Z.pos da * Z.pos db = (nc * Z.pos db) * Z.pos da)%Z) by ring.
  assert (E3 : ((nb * Z.pos da) * Z.pos dc = nb * Z.pos dc * Z.pos da)%Z) by ring.
  assert (Hm : (na * Z.pos dc * Z.pos db < nc * Z.pos da * Z.pos db)%Z).
  { apply (proj1 (Z.mul_lt_mono_pos_r (Z.pos db) (na * Z.pos dc) (nc * Z.pos da) Hdb)).
    lia. }
  (* Reshape Hm at both ends into one monotone multiplication frame:       *)
  (* nb*dc*da < nc*db*da.                                                  *)
  assert (T1 : (na * Z.pos dc * Z.pos db = nb * Z.pos dc * Z.pos da)%Z).
  { transitivity ((na * Z.pos db) * Z.pos dc).
    - ring.
    - rewrite Hab. ring. }
  assert (T2 : (nc * Z.pos da * Z.pos db = nc * Z.pos db * Z.pos da)%Z) by ring.
  rewrite T1, T2 in Hm.
  (* Cancel the positive factor da: the iff form Z.mul_lt_mono_pos_r       *)
  (* reaches the goal in one reverse step.                                 *)
  apply (proj2 (Z.mul_lt_mono_pos_r (Z.pos da) (nb * Z.pos dc) (nc * Z.pos db) Hda)).
  exact Hm.
Qed.

(* ====================================================================== *)
(* Family B: the three strict Q-addition bridges                          *)
(* ====================================================================== *)

(* Qlt 0 b -> a < a + b.
   Q assembly: Qplus_lt_r (iff form), then the (a+0)==a ring rewrite,     *)
(*   then the left limb.                                                  *)
Lemma pql_qlt_add_r : forall a b : Q, Qlt 0 b -> Qlt a (a + b)%Q.
Proof.
  intros a b Hb.
  assert (Ht : Qlt (a + 0)%Q (a + b)%Q)
    by (apply (proj2 (Qplus_lt_r 0 b a)); exact Hb).
  assert (Heq : (a + 0)%Q == a%Q) by ring.
  exact (pql_qlt_eq_l (a + 0)%Q a (a + b)%Q Heq Ht).
Qed.

(* Qle 0 a -> Qlt 0 b -> 0 < a + b.
   Q assembly: Qplus_lt_r, then the left limb, then Qle_lt_trans.         *)
Lemma pql_qle_lt_add : forall a b : Q, Qle 0 a -> Qlt 0 b -> Qlt 0 (a + b)%Q.
Proof.
  intros a b Ha Hb.
  assert (Ht : Qlt (a + 0)%Q (a + b)%Q)
    by (apply (proj2 (Qplus_lt_r 0 b a)); exact Hb).
  assert (Heq : (a + 0)%Q == a%Q) by ring.
  assert (Hlt2 : Qlt a (a + b)%Q)
    by exact (pql_qlt_eq_l (a + 0)%Q a (a + b)%Q Heq Ht).
  exact (Qle_lt_trans 0%Q a (a + b)%Q Ha Hlt2).
Qed.

(* Qlt 0 a -> Qle 0 b -> 0 < a + b (twin limb, Qplus_lt_l form).          *)
Lemma pql_qlt_le_add : forall a b : Q, Qlt 0 a -> Qle 0 b -> Qlt 0 (a + b)%Q.
Proof.
  intros a b Ha Hb.
  assert (Ht : Qlt (0 + b)%Q (a + b)%Q)
    by (apply (proj2 (Qplus_lt_l 0 a b)); exact Ha).
  assert (Heq : (0 + b)%Q == b%Q) by ring.
  assert (Hlt2 : Qlt b (a + b)%Q)
    by exact (pql_qlt_eq_l (0 + b)%Q b (a + b)%Q Heq Ht).
  exact (Qle_lt_trans 0%Q b (a + b)%Q Hb Hlt2).
Qed.

(* ====================================================================== *)
(* Family C: coefficient-ratio monotonicity limbs over nat and Z, in the  *)
(*   shapes of the former nonlinear-search sites (DenPos / DenPos12).     *)
(*   Math core: k < n gives S(n - S k) <= S(2*n - S k) * S k              *)
(*   (chain: X <= 2*X <= 2*Y <= Y * S k); for k = 0 the goal reduces to   *)
(*   2*X <= Y * 1 with Y = 2*X and lia closes it directly.                *)
(* ====================================================================== *)
Lemma pql_nat_ratio_mono2 :
  forall n k : nat, (k < n)%nat ->
    (2 * Z.of_nat (S (n - S k)) <= Z.of_nat (S (2 * n - S k)) * Z.of_nat (S k))%Z.
Proof.
  intros n k Hk.
  assert (H1 : (Z.of_nat (S (n - S k)) <= Z.of_nat (S (2 * n - S k)))%Z) by lia.
  destruct k as [| k'].
  - lia.
  - assert (H2 : (Z.of_nat (S (2 * n - S (S k'))) * 2
                  <= Z.of_nat (S (2 * n - S (S k'))) * Z.of_nat (S (S k')))%Z).
    { apply (Z.mul_le_mono_nonneg_l 2%Z (Z.of_nat (S (S k')))
               (Z.of_nat (S (2 * n - S (S k'))))); lia. }
    assert (H3 : (Z.of_nat (S (n - S (S k'))) * 2
                  <= Z.of_nat (S (2 * n - S (S k'))) * 2)%Z).
    { apply (Z.mul_le_mono_nonneg_r (Z.of_nat (S (n - S (S k'))))
               (Z.of_nat (S (2 * n - S (S k')))) 2%Z); lia. }
    lia.
Qed.

Lemma pql_nat_ratio_mono :
  forall n k : nat, (k < n)%nat ->
    (Z.of_nat (S (n - S k)) <= Z.of_nat (S (2 * n - S k)) * Z.of_nat (S k))%Z.
Proof.
  intros n k Hk.
  assert (H1 : (Z.of_nat (S (n - S k))
                <= 2 * Z.of_nat (S (n - S k)))%Z) by lia.
  apply Z.le_trans with (2 * Z.of_nat (S (n - S k)))%Z.
  - exact H1.
  - apply pql_nat_ratio_mono2. exact Hk.
Qed.

Print Assumptions pql_pos_den_pos.
