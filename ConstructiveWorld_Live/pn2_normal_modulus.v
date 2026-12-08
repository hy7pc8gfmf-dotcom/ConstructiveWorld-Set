(* ========================================================================= *)
(* Mission.        Constructive normality specification leaf with an         *)
(*                 explicit convergence modulus (layer 2).  Single-digit    *)
(*                 frequency carrier over an abstract base-b digit stream,  *)
(*                 the IsNormalWithModulus face (for each digit a the       *)
(*                 deviation |freq - 1/b| of the length-N0 prefix is        *)
(*                 bounded by mu N0 on QleS carriers), the epsilon-threshold*)
(*                 face IsNormalThreshold, remark-level SimplyNormalLB      *)
(*                 (single-digit lower-bound form) and BlockNormalWithModulus*)
(*                 faces, the mu monotonization theorems, the two-face      *)
(*                 conversions with explicit modulus conversion, and the    *)
(*                 definitional bridges to the C0 counting machinery and    *)
(*                 the C0 NormalModulus face at word length 1.              *)
(* Dependencies.   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,       *)
(*                 Qpower, Qabs, Qround, Lia, Lqa) + C0_SetOrderQ +         *)
(*                 C0_DigitStream + C0_EquidistNormal.                      *)
(* References.     Borel on normal numbers; Kuipers-Niederreiter, Uniform   *)
(*                 Distribution of Sequences (discrepancy modulus shape);   *)
(*                 the orbit-randomness premise of Bailey-Crandall       *)
(*                 (Experimental Mathematics); ConstructiveWorld-Set C0     *)
(*                 NormalModulus carrier specification (V-C0-2).            *)
(* Constructivity. Zero axioms, zero Prop statements or fields (every       *)
(*                 statement is carried by the BoolEq-based QleS/NleS/NltS  *)
(*                 Set carriers), zero Obj.magic, every proof ends in       *)
(*                 Defined.  The modulus mu : N -> Q is indexed by the      *)
(*                 codebase-wide stream position type N used by every C0    *)
(*                 counting carrier.                                        *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes          *)
(*                 -Q <sandbox root> "" pn2_normal_modulus.v                *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Lqa.
Require Import C0_SetOrderQ.
Require Import C0_DigitStream.
Require Import C0_EquidistNormal.

Open Scope Q_scope.

(* -- *)
(* 1. Small N-scope and Q-scope helper lemmas                               *)
(* -- *)

(* The installed N library exposes add_0_l/add_0_r/add_succ_l/add_comm but  *)
(* no one-right lemma, so the one-step facts are derived here.              *)

Lemma Nadd_1_r : forall k : N, (k + 1)%N = N.succ k.
Proof.
  intro k.
  rewrite (N.add_comm k 1%N).
  rewrite N.one_succ.
  rewrite (N.add_succ_l 0%N k).
  rewrite (N.add_0_l k).
  reflexivity.
Defined.

Lemma Nmul_1_r : forall b : N, (b * 1)%N = b%N.
Proof.
  intro b.
  assert (E0 : (1%N) = N.succ 0%N) by reflexivity.
  rewrite (N.mul_comm b 1%N), E0, (N.mul_succ_l 0%N b).
  rewrite (N.mul_0_l b).
  apply N.add_0_l.
Defined.

Lemma Npow_1_r : forall b : N, (b ^ 1)%N = b%N.
Proof.
  intro b.
  assert (E0 : (1%N) = N.succ 0%N) by reflexivity.
  rewrite E0.
  rewrite (N.pow_succ_r b 0%N (N.le_0_l 0%N)).
  rewrite (N.pow_0_r b).
  apply Nmul_1_r.
Defined.

Lemma Nlt_of_lt : forall (a c : N), (a < c)%N -> NltS a c.
Proof.
  intros a c H. unfold NltS.
  destruct (N.ltb a c) eqn:E; [exact (booleq_refl true) | exfalso].
  rewrite (proj2 (N.ltb_lt a c) H) in E. discriminate E.
Defined.

Lemma QeqS_leS_congr_l : forall x y z : Q, QeqS x y -> QleS x z -> QleS y z.
Proof.
  intros x y z Hxy Hxz.
  pose proof (QeqS_sym x y Hxy) as Hyx.
  pose proof (QeqS_leS y x Hyx) as Hyxle.
  exact (QleS_trans y x z Hyxle Hxz).
Defined.

Lemma QeqS_leS_congr_r : forall x y z : Q, QeqS x y -> QleS z x -> QleS z y.
Proof.
  intros x y z Hxy Hzx.
  pose proof (QeqS_leS x y Hxy) as Hxyle.
  exact (QleS_trans z x y Hzx Hxyle).
Defined.

Lemma QeqS_QleS_congr_rl : forall x y z : Q, QeqS x y -> QleS z y -> QleS z x.
Proof.
  intros x y z Hxy Hzy.
  pose proof (QeqS_sym x y Hxy) as Hyx.
  pose proof (QeqS_leS y x Hyx) as Hyle.
  exact (QleS_trans z y x Hzy Hyle).
Defined.

Lemma Qpow_N_1_S : forall q : Q, QeqS (Qpow_N q 1%N) q.
Proof.
  intro q.
  assert (Hq : (Qpow_N q 1%N == q)%Q) by reflexivity.
  goal_QeqS_from Hq.
Defined.

(* -- *)
(* 1b. Local verbatim mirrors of the C0 record faces (registered)           *)
(* -- *)

(* The sandbox C0_EquidistNormal.vo predates the record section of its own  *)
(* source (the loaded module carries the counting helpers but not           *)
(* QOrbitOk/EquidistModulus/NormalModulus/peano_count_f0).  C0 sources are  *)
(* read-only for this leaf, so the two record faces are mirrored here       *)
(* verbatim, field for field, from the C0 source text; the bridges below    *)
(* are stated against the mirrors and are one-shot replaceable by the C0    *)
(* originals once the C0 module is recompiled.  This is the same            *)
(* registered-mirror pattern the champernowne leaf uses for its CbINM face. *)
(* Round note: the sandbox C0 vo has since been rebuilt (fresh 9.3 magic;   *)
(* a first-hand vo byte probe now carries the records), so the mirrors are  *)
(* retained as registered aliases only; the bridges stay pointed at them    *)
(* and can be re-pointed to the C0 originals in one later sweep. *)

Module EqSpec.
Record EquidistModulus (u : N -> Q) : Set := mkEquidistModulus {
  em_mod     : Q -> N;
  em_mod_pos : forall eps : Q, QltS 0 eps -> NleS 1 (em_mod eps);
  em_disc    : forall (eps : Q), QltS 0 eps ->
    forall (N0 : N), NleS (em_mod eps) N0 ->
    forall (t : Q), QleS 0 t -> QleS t 1 ->
      QleS (Qabs (inject_Z (Z.of_N (count_lt u N0 t)) / inject_Z (Z.of_N N0) - t)) eps
}.
End EqSpec.

Module NMSpec.
Record NormalModulus (b : N) (x : QReal) (W : NonBadicWitness b x) : Set := mkNormalModulus {
  nm_mod     : N -> Q -> N;
  nm_mod_pos : forall (L : N) (eps : Q), NleS 1 L -> QltS 0 eps -> NleS 1 (nm_mod L eps);
  nm_freq    : forall (L : N) (eps : Q), NleS 1 L -> QltS 0 eps ->
    forall (N0 : N), NleS (nm_mod L eps) N0 ->
    forall (w : N), NltS w (N.pow b L) ->
      QleS (Qabs (inject_Z (Z.of_N (count_word b x W N0 L w)) / inject_Z (Z.of_N N0)
                  - (1 # 1) / Qpow_N (inject_Z (Z.of_N b)) L)) eps
}.
End NMSpec.

(* Sandbox-local replacement for the C0 peano_count_f0 lemma, for the same  *)
(* vo-staleness reason; proof text follows the C0 original.                 *)
Lemma peano_count_zero : forall (g : N -> N) (N0 : N),
  NeqS (peano_count (fun k => N.ltb (g k) 0%N) N0) 0%N.
Proof.
  intros g N0.
  induction N0 as [| k IH] using N.peano_rect.
  - assert (Pz : peano_count (fun k => N.ltb (g k) 0%N) 0%N = 0%N) by reflexivity.
    goal_NeqS_eq Pz.
  - pose proof (peano_count_succ (fun k => N.ltb (g k) 0%N) k) as S.
    hyp_NeqS S E. hyp_NeqS IH Ei.
    rewrite E, Ei.
    destruct (N.ltb (g k) 0%N) eqn:Ex.
    + exfalso. apply (proj1 (N.ltb_lt (g k) 0%N)) in Ex. lia.
    + cbn. exact (booleq_refl true).
Defined.

(* -- *)
(* 2. Single-digit frequency carrier over an abstract digit stream          *)
(* -- *)

Definition digit_count (digits : N -> N) (a N0 : N) : N :=
  peano_count (fun k => N.eqb (digits k) a) N0.

Lemma digit_count_succ : forall (digits : N -> N) (a k : N),
  NeqS (digit_count digits a (N.succ k))
       ((digit_count digits a k + (if N.eqb (digits k) a then 1%N else 0%N))%N).
Proof.
  intros digits a k.
  pose proof (peano_count_succ (fun k => N.eqb (digits k) a) k) as S.
  unfold digit_count.
  exact S.
Defined.

Lemma digit_count_le : forall (digits : N -> N) (a N0 : N),
  NleS (digit_count digits a N0) N0.
Proof.
  intros digits a.
  induction N0 as [| k IH] using N.peano_rect.
  - assert (Pz : digit_count digits a 0%N = 0%N) by reflexivity.
    rewrite Pz. apply Nle_le_NleS. lia.
  - pose proof (digit_count_succ digits a k) as S. hyp_NeqS S E.
    apply Nle_le_NleS.
    rewrite E.
    hyp_Nle IH Hle.
    destruct (N.eqb (digits k) a) eqn:Eb; cbn; lia.
Defined.

Lemma digit_count_succ_ge : forall (digits : N -> N) (a k : N),
  NleS (digit_count digits a k) (digit_count digits a (N.succ k)).
Proof.
  intros digits a k.
  pose proof (digit_count_succ digits a k) as S. hyp_NeqS S E.
  apply Nle_le_NleS. rewrite E.
  destruct (N.eqb (digits k) a) eqn:Eb; cbn; lia.
Defined.

Lemma digit_count_mono : forall (digits : N -> N) (a N1 N2 : N),
  NleS N1 N2 -> NleS (digit_count digits a N1) (digit_count digits a N2).
Proof.
  intros digits a N1.
  induction N2 as [| k IH] using N.peano_rect; intro Hle.
  - hyp_Nle Hle P0.
    assert (E : N1 = 0%N) by lia.
    rewrite E. apply NleS_refl.
  - hyp_Nle Hle P0.
    destruct (N.eq_dec N1 (N.succ k)) as [E1 | Hne].
    + rewrite E1. apply NleS_refl.
    + assert (Hkm : NleS N1 k) by (apply Nle_le_NleS; lia).
      apply (NleS_trans (digit_count digits a N1) (digit_count digits a k)
               (digit_count digits a (N.succ k))).
      * exact (IH Hkm).
      * apply digit_count_succ_ge.
Defined.

Lemma digit_count_ext : forall (d1 d2 : N -> N) (a N0 : N),
  (forall k : N, NltS k N0 -> BoolEq (N.eqb (d1 k) a) (N.eqb (d2 k) a)) ->
  NeqS (digit_count d1 a N0) (digit_count d2 a N0).
Proof.
  intros d1 d2 a N0 H.
  unfold digit_count.
  apply peano_count_ext.
  exact H.
Defined.

(* Prefix mass: sum of the per-digit counts over the first n digit values.  *)

Definition digit_count_sum (digits : N -> N) (N0 n : N) : N :=
  N.peano_rect (fun _ => N) 0%N
    (fun a acc => (acc + digit_count digits a N0)%N) n.

Lemma digit_count_sum_succ : forall (digits : N -> N) (N0 n : N),
  NeqS (digit_count_sum digits N0 (N.succ n))
       ((digit_count_sum digits N0 n + digit_count digits n N0)%N).
Proof.
  intros digits N0 n.
  unfold digit_count_sum.
  pose proof (N.peano_rect_succ (fun _ : N => N) 0%N
    (fun a acc => (acc + digit_count digits a N0)%N) n) as Hps.
  rewrite Hps.
  cbn beta.
  apply NeqS_refl.
Defined.

Lemma digit_count_sum_eq : forall (digits : N -> N) (N0 n : N),
  NeqS (digit_count_sum digits N0 n)
       (peano_count (fun k => N.ltb (digits k) n) N0).
Proof.
  intros digits N0.
  induction n as [| m IH] using N.peano_rect.
  - pose proof (peano_count_zero digits N0) as H0.
    hyp_NeqS H0 E0.
    assert (Pz : digit_count_sum digits N0 0%N = 0%N) by reflexivity.
    rewrite Pz, E0.
    apply NeqS_refl.
  - pose proof (digit_count_sum_succ digits N0 m) as S1. hyp_NeqS S1 E1.
    hyp_NeqS IH E2.
    pose proof (peano_count_split digits m N0) as S2. hyp_NeqS S2 E3.
    assert (P : digit_count_sum digits N0 (N.succ m)
             = (peano_count (fun k => N.ltb (digits k) m) N0
               + peano_count (fun k => N.eqb (digits k) m) N0)%N)
      by (rewrite E1, E2; reflexivity).
    rewrite P.
    rewrite E3.
    apply NeqS_refl.
Defined.

Lemma peano_count_all : forall (p : N -> bool) (N0 : N),
  (forall k : N, NltS k N0 -> BoolEq (p k) true) ->
  NeqS (peano_count p N0) N0.
Proof.
  intros p N0.
  induction N0 as [| k IH] using N.peano_rect; intro Hall.
  - assert (Pz : peano_count p 0%N = 0%N) by reflexivity.
    goal_NeqS_eq Pz.
  - pose proof (peano_count_succ p k) as S. hyp_NeqS S E.
    pose proof (IH (fun j Hj => Hall j (NltS_leS_succ j k Hj))) as Hi.
    hyp_NeqS Hi Ei.
    pose proof (Hall k (NltS_succ_diag k)) as Hk.
    rewrite E, Ei.
    destruct (p k) eqn:Ep; cbn.
    + assert (P1 : (k + 1%N = N.succ k)%N) by apply Nadd_1_r.
      goal_NeqS_eq P1.
    + exfalso. destruct (BoolEq_false_true_empty Hk).
Defined.

(* Frequency carrier well-definedness: if every stream position carries a   *)
(* digit below the base, the per-digit prefix counts add up to the prefix   *)
(* length, so the frequency vector is a genuine probability vector.         *)

Theorem digit_count_mass : forall (b : N) (digits : N -> N) (N0 : N),
  (forall k : N, NltS (digits k) b) ->
  NeqS (digit_count_sum digits N0 b) N0.
Proof.
  intros b digits N0 Hd.
  pose proof (digit_count_sum_eq digits N0 b) as H. hyp_NeqS H E.
  rewrite E.
  apply (peano_count_all (fun k => N.ltb (digits k) b) N0).
  intros k Hk. exact (Hd k).
Defined.

Definition digit_freq (b : N) (digits : N -> N) (a N0 : N) : Q :=
  inject_Z (Z.of_N (digit_count digits a N0)) / inject_Z (Z.of_N N0).

Definition digit_dev (b : N) (digits : N -> N) (a N0 : N) : Q :=
  Qabs (digit_freq b digits a N0 - (1 # 1) / Qpow_N (inject_Z (Z.of_N b)) 1%N).

(* The deviation carrier is bounded by one whenever both the base and the   *)
(* prefix length are at least one.                                          *)

Theorem digit_dev_le1 : forall (b : N) (digits : N -> N) (a N0 : N),
  NleS 1%N b -> NleS 1%N N0 -> QleS (digit_dev b digits a N0) (1 # 1).
Proof.
  intros b digits a N0 Hb Hn.
  pose proof (digit_count_le digits a N0) as Hc. hyp_Nle Hc Pc.
  assert (Pcz : (0 <= Z.of_N (digit_count digits a N0))%Z).
  { apply (proj1 (N2Z.inj_le 0%N (digit_count digits a N0))). apply N.le_0_l. }
  assert (Pcle : (Z.of_N (digit_count digits a N0) <= Z.of_N N0)%Z).
  { apply (proj1 (N2Z.inj_le (digit_count digits a N0) N0)). exact Pc. }
  assert (Pbz : (1 <= Z.of_N b)%Z).
  { apply (proj1 (N2Z.inj_le 1%N b)). apply NleS_leb_le. exact Hb. }
  unfold digit_dev, digit_freq.
  (* Qpow_N z 1 reduces to z; the rewrite below is a reflexivity-level       *)
  (* conversion, so the whole proof stays in the plain inject_Z form, which  *)
  (* is the certified C0 unfold pattern.                                     *)
  assert (Et : ((1 # 1) / Qpow_N (inject_Z (Z.of_N b)) 1%N)
             = ((1 # 1) / inject_Z (Z.of_N b))%Q)
    by reflexivity.
  rewrite Et.
  hyp_Nle Hn Pn0.
  assert (HPn : (0 < inject_Z (Z.of_N N0))%Q)
    by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (Hn0 : ~ inject_Z (Z.of_N N0) == 0)
    by (apply Qnot_eq_sym; apply Qlt_not_eq; exact HPn).
  assert (HPb : (0 < inject_Z (Z.of_N b))%Q)
    by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (Hb0 : ~ inject_Z (Z.of_N b) == 0)
    by (apply Qnot_eq_sym; apply Qlt_not_eq; exact HPb).
  assert (Hf1 : (inject_Z (Z.of_N (digit_count digits a N0))
                 / inject_Z (Z.of_N N0) <= 1 # 1)%Q).
  { apply (Qmult_lt_0_le_reg_r
             (inject_Z (Z.of_N (digit_count digits a N0)) / inject_Z (Z.of_N N0))
             (1 # 1) (inject_Z (Z.of_N N0)) HPn).
    rewrite (Qmult_comm (inject_Z (Z.of_N (digit_count digits a N0))
                          / inject_Z (Z.of_N N0)) (inject_Z (Z.of_N N0))).
    rewrite (Qmult_div_r (inject_Z (Z.of_N (digit_count digits a N0)))
              (inject_Z (Z.of_N N0)) Hn0).
    unfold Qle, inject_Z. cbn [Qnum Qden Qmult]. lia. }
  assert (Hf0 : (0 <= inject_Z (Z.of_N (digit_count digits a N0))
                 / inject_Z (Z.of_N N0))%Q).
  { apply (Qmult_lt_0_le_reg_r 0
             (inject_Z (Z.of_N (digit_count digits a N0)) / inject_Z (Z.of_N N0))
             (inject_Z (Z.of_N N0)) HPn).
    rewrite (Qmult_comm (inject_Z (Z.of_N (digit_count digits a N0))
                          / inject_Z (Z.of_N N0)) (inject_Z (Z.of_N N0))).
    rewrite (Qmult_div_r (inject_Z (Z.of_N (digit_count digits a N0)))
              (inject_Z (Z.of_N N0)) Hn0).
    unfold Qle, inject_Z. cbn [Qnum Qden Qmult]. lia. }
  assert (Ht1 : ((1 # 1) / inject_Z (Z.of_N b) <= 1 # 1)%Q).
  { apply (Qmult_lt_0_le_reg_r ((1 # 1) / inject_Z (Z.of_N b))
             (1 # 1) (inject_Z (Z.of_N b)) HPb).
    rewrite (Qmult_comm ((1 # 1) / inject_Z (Z.of_N b)) (inject_Z (Z.of_N b))).
    rewrite (Qmult_div_r (1 # 1) (inject_Z (Z.of_N b)) Hb0).
    unfold Qle, inject_Z. cbn [Qnum Qden Qmult]. lia. }
  assert (Ht0 : (0 <= (1 # 1) / inject_Z (Z.of_N b))%Q).
  { apply (Qmult_lt_0_le_reg_r 0 ((1 # 1) / inject_Z (Z.of_N b))
             (inject_Z (Z.of_N b)) HPb).
    rewrite (Qmult_comm ((1 # 1) / inject_Z (Z.of_N b)) (inject_Z (Z.of_N b))).
    rewrite (Qmult_div_r (1 # 1) (inject_Z (Z.of_N b)) Hb0).
    unfold Qle, inject_Z. cbn [Qnum Qden Qmult]. lia. }
  assert (Hc1 : (Qabs (inject_Z (Z.of_N (digit_count digits a N0))
                  / inject_Z (Z.of_N N0)
                  - (1 # 1) / inject_Z (Z.of_N b))
                 <= 1 # 1)%Q).
  { apply (proj2 (Qabs_Qle_condition (inject_Z (Z.of_N (digit_count digits a N0))
                      / inject_Z (Z.of_N N0)
                      - (1 # 1) / inject_Z (Z.of_N b)) (1 # 1))).
    split; lra. }
  goal_QleS_from Hc1.
Defined.

(* -- *)
(* 3. Specification faces (all Set-carried)                                 *)
(* -- *)

(* Main face: explicit convergence modulus.  For each digit a below the     *)
(* base b and each prefix length N0 at least one, the deviation of the      *)
(* single-digit frequency from 1/b is bounded by the modulus value mu N0.   *)

Definition IsNormalWithModulus (b : N) (digits : N -> N) (mu : N -> Q) : Set :=
  forall (a N0 : N), NltS a b -> NleS 1%N N0 ->
    QleS (digit_dev b digits a N0) (mu N0).

(* Threshold face: the epsilon-threshold shape of the C0 NormalModulus      *)
(* carrier specialized to word length one, with the threshold Nth : Q -> N. *)

Definition IsNormalThreshold (b : N) (digits : N -> N) (Nth : Q -> N) : Set :=
  forall (eps : Q) (a N0 : N),
    QltS 0 eps -> NleS (Nth eps) N0 -> NltS a b -> NleS 1%N N0 ->
    QleS (digit_dev b digits a N0) eps.

(* Convergence remark face: the modulus value at position n is below eps    *)
(* on the whole tail from n on.  A convergence face is obtained at eps once *)
(* a position n with this property is supplied; inm_to_threshold_with_witness*)
(* consumes exactly this shape.                                             *)

Definition MuConvergesAt (mu : N -> Q) (n : N) (eps : Q) : Set :=
  forall N0 : N, NleS n N0 -> QleS (mu N0) eps.

(* Remark face: simple normality in the single-digit lower-bound form.      *)

Definition SimplyNormalLB (b : N) (digits : N -> N) (mu : N -> Q) : Set :=
  forall (a N0 : N), NltS a b -> NleS 1%N N0 ->
    QleS ((1 # 1) / Qpow_N (inject_Z (Z.of_N b)) 1%N - mu N0)
         (digit_freq b digits a N0).

(* Remark face machinery: value and count of the length-L block starting at *)
(* position k; the first digit of the block is the most significant one.    *)

Definition block_val (b : N) (digits : N -> N) (L k : N) : N :=
  N.peano_rect (fun _ => N) 0%N
    (fun i acc => (digits (k + i)%N + b * acc)%N) L.

Definition block_count (b : N) (digits : N -> N) (L a N0 : N) : N :=
  peano_count (fun j => N.eqb (block_val b digits L j) a) N0.

(* Remark face: block normality with an explicit two-index modulus muB.     *)
(* Mirrors the C0 nm_freq quantifier shape for all word lengths L.          *)

Definition BlockNormalWithModulus (b : N) (digits : N -> N)
  (muB : N -> N -> Q) : Set :=
  forall (L a N0 : N), NleS 1%N L -> NltS a (N.pow b L) -> NleS 1%N N0 ->
    QleS (Qabs (inject_Z (Z.of_N (block_count b digits L a N0))
                / inject_Z (Z.of_N N0)
                - (1 # 1) / Qpow_N (inject_Z (Z.of_N b)) L))
         (muB L N0).

(* Remark face: conversion shape from the C0 EquidistModulus face to the    *)
(* digit-normality threshold form.  Interval discrepancy eps on the tracked *)
(* orbit yields per-digit deviation eps once the threshold is placed at     *)
(* em_mod u EM ((1 # 2) * eps); the halving is the modulus conversion.      *)
(* This records the conversion shape only; it is not asserted as a theorem  *)
(* here because the two-count decomposition of the digit count is left to   *)
(* a later leaf.                                                            *)

Definition EquidistToNormalShape (u : N -> Q) (b : N) (digits : N -> N) : Set :=
  forall (Htrack : forall (a k : N), NltS a b ->
            BoolEq (N.eqb (digits k) a)
                   (andb (negb (Qle_bool (inject_Z (Z.of_N a)
                                          / inject_Z (Z.of_N b)) (u k)))
                         (Qle_bool (inject_Z (Z.of_N (N.succ a))
                                      / inject_Z (Z.of_N b)) (u k)))),
  forall (EM : EqSpec.EquidistModulus u) (eps : Q), QltS 0 eps ->
  forall (a N0 : N), NltS a b -> NleS 1%N N0 ->
  NleS (EqSpec.em_mod u EM ((1 # 2) * eps)) N0 ->
  QleS (digit_dev b digits a N0) eps.

(* -- *)
(* 4. Modulus closure face: monotonization and pointwise replacement        *)
(* -- *)

Definition qmaxN (x y : Q) : Q := if Qle_bool x y then y else x.

Lemma qmaxN_ge_l : forall x y : Q, QleS x (qmaxN x y).
Proof.
  intros x y. unfold qmaxN. destruct (Qle_bool x y) eqn:E; cbn.
  - assert (P : x <= y) by (apply Qle_bool_iff; exact E).
    goal_QleS_from P.
  - apply QleS_refl.
Defined.

Lemma qmaxN_ge_r : forall x y : Q, QleS y (qmaxN x y).
Proof.
  intros x y. unfold qmaxN. destruct (Qle_bool x y) eqn:E; cbn.
  - apply QleS_refl.
  - assert (P : y <= x).
    { destruct (Qlt_le_dec y x) as [Hlt | Hle].
      - exact (Qlt_le_weak y x Hlt).
      - apply Qle_bool_iff in Hle. rewrite Hle in E. discriminate E. }
    goal_QleS_from P.
Defined.

Lemma qmaxN_le : forall x y z : Q, QleS x z -> QleS y z -> QleS (qmaxN x y) z.
Proof.
  intros x y z Hx Hy. unfold qmaxN. destruct (Qle_bool x y) eqn:E; cbn.
  - exact Hy.
  - exact Hx.
Defined.

(* Monotone envelope of a modulus: the running maximum of mu over the       *)
(* prefix positions 0..N0.                                                  *)

Definition mono_modulus (mu : N -> Q) (N0 : N) : Q :=
  N.peano_rect (fun _ => Q) (mu 0%N)
    (fun k acc => qmaxN acc (mu (N.succ k))) N0.

Lemma mono_modulus_succ : forall (mu : N -> Q) (n : N),
  QeqS (mono_modulus mu (N.succ n)) (qmaxN (mono_modulus mu n) (mu (N.succ n))).
Proof.
  intros mu n.
  assert (Hq : (mono_modulus mu (N.succ n)
              == qmaxN (mono_modulus mu n) (mu (N.succ n)))%Q).
  { unfold mono_modulus.
    pose proof (N.peano_rect_succ (fun _ : N => Q) (mu 0%N)
      (fun k acc => qmaxN acc (mu (N.succ k))) n) as Hps.
    rewrite Hps.
    reflexivity. }
  goal_QeqS_from Hq.
Defined.

Lemma mono_modulus_ge : forall (mu : N -> Q) (k N0 : N),
  NleS k N0 -> QleS (mu k) (mono_modulus mu N0).
Proof.
  intros mu k.
  induction N0 as [| m IH] using N.peano_rect; intro Hle.
  - hyp_Nle Hle P0.
    assert (E : k = 0%N) by lia.
    rewrite E. apply QleS_refl.
  - hyp_Nle Hle P0.
    pose proof (mono_modulus_succ mu m) as Eq.
    destruct (N.eq_dec k (N.succ m)) as [E1 | Hne].
    + rewrite E1.
      exact (QeqS_QleS_congr_rl (mono_modulus mu (N.succ m))
               (qmaxN (mono_modulus mu m) (mu (N.succ m))) (mu (N.succ m)) Eq
               (qmaxN_ge_r (mono_modulus mu m) (mu (N.succ m)))).
    + assert (Hkm : NleS k m) by (apply Nle_le_NleS; hyp_Nle Hle P; lia).
      pose proof (IH Hkm) as Hi.
      pose proof (qmaxN_ge_l (mono_modulus mu m) (mu (N.succ m))) as Hl.
      exact (QeqS_QleS_congr_rl (mono_modulus mu (N.succ m))
               (qmaxN (mono_modulus mu m) (mu (N.succ m))) (mu k) Eq
               (QleS_trans (mu k) (mono_modulus mu m)
                  (qmaxN (mono_modulus mu m) (mu (N.succ m))) Hi Hl)).
Defined.

Lemma mono_modulus_mono : forall (mu : N -> Q) (N1 N2 : N),
  NleS N1 N2 -> QleS (mono_modulus mu N1) (mono_modulus mu N2).
Proof.
  intros mu N1.
  induction N2 as [| m IH] using N.peano_rect; intro Hle.
  - hyp_Nle Hle P0.
    assert (E : N1 = 0%N) by lia.
    rewrite E. apply QleS_refl.
  - hyp_Nle Hle P0.
    pose proof (mono_modulus_succ mu m) as Eq.
    destruct (N.eq_dec N1 (N.succ m)) as [E1 | Hne].
    + rewrite E1. apply QleS_refl.
    + assert (H1m : NleS N1 m) by (apply Nle_le_NleS; hyp_Nle Hle P; lia).
      pose proof (IH H1m) as Hi.
      pose proof (qmaxN_ge_l (mono_modulus mu m) (mu (N.succ m))) as Hl.
      exact (QeqS_QleS_congr_rl (mono_modulus mu (N.succ m))
               (qmaxN (mono_modulus mu m) (mu (N.succ m))) (mono_modulus mu N1)
               Eq
               (QleS_trans (mono_modulus mu N1) (mono_modulus mu m)
                  (qmaxN (mono_modulus mu m) (mu (N.succ m))) Hi Hl)).
Defined.

(* Monotonization: the monotone envelope mu' = mono_modulus mu carries the  *)
(* same normality assertion, since mu' dominates mu at every position.      *)

Theorem isnormal_modulus_mono : forall (b : N) (digits : N -> N) (mu : N -> Q),
  IsNormalWithModulus b digits mu ->
  IsNormalWithModulus b digits (mono_modulus mu).
Proof.
  intros b digits mu HI.
  unfold IsNormalWithModulus in *.
  intros a N0 Ha Hn.
  pose proof (mono_modulus_ge mu N0 N0 (NleS_refl N0)) as Hg.
  exact (QleS_trans (digit_dev b digits a N0) (mu N0) (mono_modulus mu N0)
           (HI a N0 Ha Hn) Hg).
Defined.

(* Pointwise modulus replacement: a pointwise larger modulus carries the    *)
(* same normality assertion.                                                *)

Theorem isnormal_modulus_weaken : forall (b : N) (digits : N -> N)
  (mu1 mu2 : N -> Q),
  (forall N0 : N, NleS 1%N N0 -> QleS (mu1 N0) (mu2 N0)) ->
  IsNormalWithModulus b digits mu1 -> IsNormalWithModulus b digits mu2.
Proof.
  intros b digits mu1 mu2 Hle HI.
  unfold IsNormalWithModulus in *.
  intros a N0 Ha Hn.
  exact (QleS_trans (digit_dev b digits a N0) (mu1 N0) (mu2 N0)
           (HI a N0 Ha Hn) (Hle N0 Hn)).
Defined.

(* -- *)
(* 5. Two-face conversions with explicit modulus conversion                 *)
(* -- *)

(* Canonical uniform modulus of a stream: the largest per-digit deviation   *)
(* over the digits below the base, at prefix length N0.  dev_fold folds it  *)
(* over m steps; max_dev evaluates the fold up to the base minus one.       *)

Definition dev_fold (b : N) (digits : N -> N) (N0 m : N) : Q :=
  N.peano_rect (fun _ => Q) (digit_dev b digits 0%N N0)
    (fun i acc => qmaxN acc (digit_dev b digits (N.succ i) N0)) m.

Definition max_dev (b : N) (digits : N -> N) (N0 : N) : Q :=
  dev_fold b digits N0 (N.pred b).

Lemma dev_fold_succ : forall (b : N) (digits : N -> N) (N0 m : N),
  QeqS (dev_fold b digits N0 (N.succ m))
       (qmaxN (dev_fold b digits N0 m) (digit_dev b digits (N.succ m) N0)).
Proof.
  intros b digits N0 m.
  assert (Hq : (dev_fold b digits N0 (N.succ m)
             == qmaxN (dev_fold b digits N0 m)
                (digit_dev b digits (N.succ m) N0))%Q).
  { unfold dev_fold.
    pose proof (N.peano_rect_succ (fun _ : N => Q) (digit_dev b digits 0%N N0)
      (fun i acc => qmaxN acc (digit_dev b digits (N.succ i) N0)) m) as Hps.
    rewrite Hps.
    reflexivity. }
  goal_QeqS_from Hq.
Defined.

Theorem max_dev_ge_aux : forall (b : N) (digits : N -> N) (N0 m a : N),
  NltS a (N.succ m) -> NleS m (N.pred b) ->
  QleS (digit_dev b digits a N0) (dev_fold b digits N0 m).
Proof.
  intros b digits N0 m.
  induction m as [| m IH] using N.peano_rect; intros a Hlt Hle.
  - hyp_Nlt Hlt Pa.
    assert (E : a = 0%N) by lia.
    rewrite E. apply QleS_refl.
  - pose proof (dev_fold_succ b digits N0 m) as Eq.
    destruct (Nlt_dec a (N.succ m)) as [Hlt1 | Hge1].
    + assert (Hle' : NleS m (N.pred b))
        by (apply Nle_le_NleS; hyp_Nle Hle P; lia).
      pose proof (IH a (Nlt_of_lt a (N.succ m) Hlt1) Hle') as Hi.
      pose proof (qmaxN_ge_l (dev_fold b digits N0 m)
                  (digit_dev b digits (N.succ m) N0)) as Hl.
      exact (QeqS_QleS_congr_rl (dev_fold b digits N0 (N.succ m))
               (qmaxN (dev_fold b digits N0 m)
                  (digit_dev b digits (N.succ m) N0))
               (digit_dev b digits a N0) Eq
               (QleS_trans (digit_dev b digits a N0) (dev_fold b digits N0 m)
                  (qmaxN (dev_fold b digits N0 m)
                     (digit_dev b digits (N.succ m) N0)) Hi Hl)).
    + assert (Ea : a = N.succ m)
        by (hyp_Nlt Hlt Pa; lia).
      rewrite Ea.
      exact (QeqS_QleS_congr_rl (dev_fold b digits N0 (N.succ m))
               (qmaxN (dev_fold b digits N0 m)
                  (digit_dev b digits (N.succ m) N0))
               (digit_dev b digits (N.succ m) N0) Eq
               (qmaxN_ge_r (dev_fold b digits N0 m)
                  (digit_dev b digits (N.succ m) N0))).
Defined.

Lemma succ_pred_NeqS : forall b : N, NltS 0%N b -> NeqS (N.succ (N.pred b)) b.
Proof.
  intros b H. destruct b as [| n].
  - exfalso. hyp_Nlt H P0. lia.
  - cbn [N.pred].
    pose proof (N.succ_pos_pred n) as Hp.
    rewrite Hp.
    apply NeqS_refl.
Defined.

Theorem max_dev_ge : forall (b : N) (digits : N -> N) (N0 a : N),
  NltS a b -> QleS (digit_dev b digits a N0) (max_dev b digits N0).
Proof.
  intros b digits N0 a Hlt. hyp_Nlt Hlt Pa.
  assert (P0b : (0 < b)%N) by lia.
  pose proof (succ_pred_NeqS b (Nlt_of_lt 0%N b P0b)) as Hsp.
  hyp_NeqS Hsp Esp.
  unfold max_dev.
  apply (max_dev_ge_aux b digits N0 (N.pred b) a).
  - apply (Nlt_of_lt a (N.succ (N.pred b))).
    pose proof Pa as Pa2. rewrite <- Esp in Pa2. exact Pa2.
  - apply NleS_refl.
Defined.

(* Threshold face to modulus face: the canonical uniform modulus is the     *)
(* max-deviation carrier, and the threshold premise is not even needed   *)
(* for this direction.  The conversion is content-preserving in the sense   *)
(* that max_dev is the tightest uniform modulus the carrier exposes; the    *)
(* threshold face is strictly stronger (it asserts the deviation is         *)
(* eventually small).                                                       *)

Theorem threshold_to_inm : forall (b : N) (digits : N -> N) (Nth : Q -> N),
  IsNormalThreshold b digits Nth ->
  IsNormalWithModulus b digits (max_dev b digits).
Proof.
  intros b digits Nth HT.
  unfold IsNormalWithModulus.
  intros a N0 Ha Hn.
  apply (max_dev_ge b digits N0 a Ha).
Defined.

(* Modulus face to threshold face: given a placement Nth of the tolerance   *)
(* such that the modulus value is below eps beyond Nth eps, the modulus     *)
(* face yields the threshold face.  The premise is the modulus           *)
(* conversion step: it converts the explicit convergence modulus into an    *)
(* epsilon-threshold placement.                                             *)

Theorem inm_to_threshold : forall (b : N) (digits : N -> N) (mu : N -> Q)
  (Nth : Q -> N),
  IsNormalWithModulus b digits mu ->
  (forall (eps : Q) (N0 : N),
     QltS 0 eps -> NleS (Nth eps) N0 -> QleS (mu N0) eps) ->
  IsNormalThreshold b digits Nth.
Proof.
  intros b digits mu Nth HI HNth.
  unfold IsNormalThreshold.
  intros eps a N0 He Hle Ha Hn.
  unfold IsNormalWithModulus in HI.
  pose proof (HI a N0 Ha Hn) as Hd.
  pose proof (HNth eps N0 He Hle) as Hmu.
  exact (QleS_trans (digit_dev b digits a N0) (mu N0) eps Hd Hmu).
Defined.

(* The same conversion packaged with the remark convergence face: a         *)
(* modulus mu whose values fall below eps on tails starting at wit eps      *)
(* gives the threshold placement Nth := wit.                                *)

Theorem inm_to_threshold_with_witness :
  forall (b : N) (digits : N -> N) (mu : N -> Q) (wit : Q -> N),
  IsNormalWithModulus b digits mu ->
  (forall (eps : Q), QltS 0 eps -> MuConvergesAt mu (wit eps) eps) ->
  IsNormalThreshold b digits wit.
Proof.
  intros b digits mu wit HI Hw.
  apply (inm_to_threshold b digits mu wit HI).
  intros eps' N0' He' Hle'.
  exact (Hw eps' He' N0' Hle').
Defined.

(* -- *)
(* 6. Definitional bridges to the C0 faces                                  *)
(* -- *)

(* At word length one the C0 block extractor coincides with the digit at    *)
(* the stream position, so the C0 word counting carrier and this leaf's     *)
(* digit counting carrier count the same thing.                            *)

Lemma word_at_1_eq_digit_at :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (k : N),
  NeqS (word_at b x W k 1%N) (digit_at b x W k).
Proof.
  intros b x W k.
  assert (P : word_at b x W k 1%N = digit_at b x W k).
  { unfold word_at, digit_at.
    rewrite Nadd_1_r.
    rewrite Npow_1_r.
    reflexivity. }
  goal_NeqS_from P.
Defined.

Lemma word1_count_eq_digit_count :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (a N0 : N),
  NeqS (count_word b x W N0 1%N a)
       (digit_count (DigitStream b x W) a N0).
Proof.
  intros b x W a N0.
  assert (Pcw : count_word b x W N0 1%N a
             = peano_count (fun k => N.eqb (word_at b x W k 1%N) a) N0)
    by reflexivity.
  rewrite Pcw.
  unfold digit_count.
  apply peano_count_ext.
  intros k _.
  pose proof (word_at_1_eq_digit_at b x W k) as Hk. hyp_NeqS Hk E.
  rewrite E.
  exact (booleq_refl (N.eqb (digit_at b x W k) a)).
Defined.

(* The C0 NormalModulus frequency field at word length one is exactly the   *)
(* deviation bound of this leaf, on the concrete stream DigitStream b x W.  *)
(* This is the definitional-equivalence bridge: no incompatible same-name   *)
(* concept is introduced, the two carriers are literally the same counting. *)

Lemma nm_freq_at_1 : forall (b : N) (x : QReal) (W : NonBadicWitness b x)
  (NM : NMSpec.NormalModulus b x W) (eps : Q) (a N0 : N),
  QltS 0 eps -> NleS (NMSpec.nm_mod b x W NM 1%N eps) N0 -> NltS a b ->
  QleS (digit_dev b (DigitStream b x W) a N0) eps.
Proof.
  intros b x W NM eps a N0 He Hn Ha.
  assert (Eb : N.pow b 1%N = b%N) by apply Npow_1_r.
  assert (Ha' : NltS a (N.pow b 1%N)) by (rewrite Eb; exact Ha).
  pose proof (NMSpec.nm_freq b x W NM 1%N eps (NleS_refl 1%N) He N0 Hn a Ha') as Hf.
  pose proof (word1_count_eq_digit_count b x W a N0) as Hcw.
  hyp_NeqS Hcw Ecw.
  rewrite Ecw in Hf.
  unfold digit_dev, digit_freq.
  exact Hf.
Defined.

Theorem nm_to_threshold : forall (b : N) (x : QReal) (W : NonBadicWitness b x)
  (NM : NMSpec.NormalModulus b x W),
  IsNormalThreshold b (DigitStream b x W)
    (fun eps => NMSpec.nm_mod b x W NM 1%N eps).
Proof.
  intros b x W NM.
  unfold IsNormalThreshold.
  intros eps a N0 He Hle Ha Hn.
  exact (nm_freq_at_1 b x W NM eps a N0 He Hle Ha).
Defined.

Theorem nm_to_inm : forall (b : N) (x : QReal) (W : NonBadicWitness b x)
  (NM : NMSpec.NormalModulus b x W),
  IsNormalWithModulus b (DigitStream b x W)
    (max_dev b (DigitStream b x W)).
Proof.
  intros b x W NM.
  exact (threshold_to_inm b (DigitStream b x W)
           (fun eps => NMSpec.nm_mod b x W NM 1%N eps)
           (nm_to_threshold b x W NM)).
Defined.

(* Honest direction note: single-digit normality does not imply block       *)
(* normality (streams with frequency-regular single digits but irregular    *)
(* blocks exist), so no bridge from IsNormalWithModulus or                  *)
(* IsNormalThreshold to the full C0 NormalModulus or to the remark          *)
(* BlockNormalWithModulus face is claimed.                                  *)

(* -- *)
(* 7. Remark-face closure: the main face implies the lower-bound form       *)
(* -- *)

Theorem inm_to_simply : forall (b : N) (digits : N -> N) (mu : N -> Q),
  IsNormalWithModulus b digits mu -> SimplyNormalLB b digits mu.
Proof.
  intros b digits mu HI.
  unfold SimplyNormalLB.
  unfold IsNormalWithModulus in HI.
  unfold digit_dev in HI.
  set (t := (1 # 1) / Qpow_N (inject_Z (Z.of_N b)) 1%N).
  intros a N0 Ha Hn.
  pose proof (HI a N0 Ha Hn) as Hd.
  pose proof (Qabs_nonneg_S (digit_freq b digits a N0 - t)) as Hnn.
  pose proof (QleS_trans 0 (Qabs (digit_freq b digits a N0 - t)) (mu N0)
              Hnn Hd) as Hmu0.
  destruct (Qabs_le_cases (digit_freq b digits a N0 - t) (mu N0) Hmu0 Hd)
    as [Hlo Hhi].
  pose proof (QleS_plus_compat (- mu N0) (digit_freq b digits a N0 - t) t t
              Hlo (QleS_refl t)) as H1.
  assert (E1 : QeqS (- mu N0 + t) (t - mu N0)).
  { assert (Hq : (- mu N0 + t == t - mu N0)%Q) by ring.
    goal_QeqS_from Hq. }
  assert (E2 : QeqS (digit_freq b digits a N0 - t + t)
                    (digit_freq b digits a N0)).
  { assert (Hq : (digit_freq b digits a N0 - t + t
                 == digit_freq b digits a N0)%Q) by ring.
    goal_QeqS_from Hq. }
  exact (QeqS_leS_congr_r _ _ _ E2 (QeqS_leS_congr_l _ _ _ E1 H1)).
Defined.

(* -- *)
(* 8. Assumption certificates for the closure and conversion theorems       *)
(* -- *)

Print Assumptions digit_count_mass.
Print Assumptions digit_dev_le1.
Print Assumptions max_dev_ge.
Print Assumptions mono_modulus_ge.
Print Assumptions mono_modulus_mono.
Print Assumptions isnormal_modulus_mono.
Print Assumptions isnormal_modulus_weaken.
Print Assumptions threshold_to_inm.
Print Assumptions inm_to_threshold.
Print Assumptions inm_to_threshold_with_witness.
Print Assumptions nm_freq_at_1.
Print Assumptions nm_to_threshold.
Print Assumptions nm_to_inm.
Print Assumptions inm_to_simply.
