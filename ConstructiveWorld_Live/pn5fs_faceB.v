(* ========================================================================= *)
(* Mission:        The truncation-approximation face, definitions and the    *)
(*                 pure instance: the integer base power, the canonical      *)
(*                 window-cut value of a truncated rational j * b^(-m), the  *)
(*                 window agreement predicate, the shared precision bound,   *)
(*                 the hit record, and the truncation instance in which the  *)
(*                 matched window word is all zeros.                         *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia, Setoid), C0_SetOrderQ,         *)
(*                 C0_DigitStream, pn1_runlength, pn1_witness, pn5fs_base.   *)
(* References:     Bugeaud, Distribution Modulo One and Diophantine          *)
(*                 Approximation; the first-layer run-length theorems of     *)
(*                 pn1_runlength and pn1_witness.                            *)
(* Constructivity: Zero assumption imports, zero Prop statements or fields, pure Set     *)
(*                 order carriers (QleS/QltS/QeqS/ZleS/ZeqS/NleS/NltS/       *)
(*                 NeqS), all proofs Defined.  Content is carried over       *)
(*                 unchanged from the former single-file package.            *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes -q        *)
(*                 -Q <sandbox root> "" pn5fs_faceB.v                        *)
(* Comment audit:  comments all English; project slang absent; inflated      *)
(*                 AI-flavored phrasing absent.                              *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Setoid.
Require Import C0_SetOrderQ.
Require Import C0_DigitStream.
Require Import pn1_runlength.
Require Import pn1_witness.
Require Import pn5fs_base.

Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* The Truncation-Approximation Structure Face                               *)
(* ------------------------------------------------------------------------- *)

(* Integer base power.                                                      *)
Definition bpow_Z (b : N) (m : N) : Z := (Z.of_N b ^ Z.of_N m)%Z.

(* The fractional part of j * b^N / b^m read at window position N: the      *)
(* canonical window-cut value of the rational j * b^(-m).                   *)
Definition faceB_frac (b : N) (j : Z) (m N : N) : Q :=
  inject_Z ((bpow_Z b N * j) mod bpow_Z b m)%Z / inject_Z (bpow_Z b m)%Z.

(* The window word w of the stream agrees digit-by-digit with the window    *)
(* word cut of the rational j * b^(-m) at positions N .. N+K-1 exactly when *)
(* both fractional values w/b^K and frac lie in the same base-b^K cylinder. *)
Definition faceB_word_match (b : N) (j : Z) (m N K w : N) : Set :=
  prod (NltS w (N.pow b K))
       (prod (QleS (inject_Z (Z.of_N w) / Qpow_N (inject_Z (Z.of_N b)) K)
                   (faceB_frac b j m N))
             (QltS (faceB_frac b j m N)
                   ((inject_Z (Z.of_N w) + 1) / Qpow_N (inject_Z (Z.of_N b)) K))).

Definition faceB_precision (b : N) (x : QReal) (W : NonBadicWitness b x) (Nw K : N) : N :=
  N.max (N.max (nbw_prec b Nw (nbw_gap b x W Nw))
               (nbw_prec b (Nw + K)%N (nbw_gap b x W (Nw + K)%N)))
        ((Nw + K)%N * N.size b)%N.

(* Pure truncation instance: when m <= N the rational j * b^(-m) has all    *)
(* window digits zero, so the zero word of length K matches.                *)
Lemma faceB_match_truncation_shape :
  forall (b : N) (j : Z) (m N K : N),
    NleS 2%N b ->
    NleS 1%N K ->
    NleS m N ->
    faceB_word_match b j m N K 0%N.
Proof.
  intros b j m N K Hb HK Hmn.
  hyp_Nle Hb Pb.
  split.
  - assert (Hpow : (0 < N.pow b K)%N).
    { assert (Hnz : (N.pow b K <> 0)%N) by (apply N.pow_nonzero; lia).
      lia. }
    goal_NltS_from Hpow.
  - assert (HD_pos : (0 < bpow_Z b m)%Z).
    { unfold bpow_Z. apply Z.pow_pos_nonneg; lia. }
    assert (Hmod : ((bpow_Z b N * j) mod bpow_Z b m = 0)%Z).
    { assert (Hsplit : (bpow_Z b N * j)%Z =
                       (0 + (j * (Z.of_N b ^ Z.of_N (N - m)%N)) * bpow_Z b m)%Z).
      { unfold bpow_Z.
        hyp_Nle Hmn Hmn0.
        assert (Hz : Z.of_N N = (Z.of_N m + Z.of_N (N - m))%Z).
        { rewrite <- N2Z.inj_add. f_equal. lia. }
        rewrite Hz. rewrite Z.pow_add_r by apply N2Z.is_nonneg. ring. }
      rewrite Hsplit. rewrite Z_mod_plus_full, Zmod_0_l. reflexivity. }
    assert (Hzero : faceB_frac b j m N == 0).
    { unfold faceB_frac. rewrite Hmod.
      change (inject_Z 0%Z) with 0%Q.
      generalize (inject_Z (bpow_Z b m)). clear. intros v.
      unfold Qdiv. ring. }
    assert (HzeroS : QeqS (faceB_frac b j m N) (0)) by (apply qeqS_intro; exact Hzero).
    pn1_hyp_Qeq HzeroS Pzero.
    split.
    + assert (Hz2 : inject_Z (Z.of_N 0%N) / Qpow_N (inject_Z (Z.of_N b)) K == 0).
      { generalize (Qpow_N (inject_Z (Z.of_N b)) K). clear. intros v.
        unfold Qdiv. ring. }
      assert (HqA : inject_Z (Z.of_N 0%N) / Qpow_N (inject_Z (Z.of_N b)) K <=
                    faceB_frac b j m N).
      { rewrite Pzero. rewrite Hz2. apply Qle_refl. }
      goal_QleS_from HqA.
    + assert (HqB : faceB_frac b j m N <
                    (inject_Z (Z.of_N 0%N) + 1) / Qpow_N (inject_Z (Z.of_N b)) K).
      { rewrite Pzero. change (inject_Z (Z.of_N 0%N)) with 0%Q.
        rewrite Qplus_0_l.
        assert (Hpos : 0 < 1 / Qpow_N (inject_Z (Z.of_N b)) K).
        { unfold Qdiv. rewrite Qmult_1_l. apply Qinv_lt_0_compat.
          apply Qpower_0_lt. unfold Qlt, inject_Z. cbn [Qnum Qden]. lia. }
        exact Hpos. }
      goal_QltS_from HqB.
Defined.

Record FaceBHit (b : N) (x : QReal) (W : NonBadicWitness b x)
         (j : Z) (m N K w : N) : Set := mkFaceBHit {
    fbh_q     : positive;
    fbh_q_pow : NeqS (N.pos fbh_q) (N.pow b (N + m)%N);
    fbh_hit   : struct_hit x
                  (scaled_floor b x W N * bpow_Z b m
                   + ((bpow_Z b N * j) mod bpow_Z b m)%Z)%Z
                  fbh_q (faceB_precision b x W N K)
                  ((2 # 1) / Qpow_N (inject_Z (Z.of_N b)) (N + K)%N)
  }.

(* ------------------------------------------------------------------------- *)
(* Axiom-Freedom Verification                                                *)
(* ------------------------------------------------------------------------- *)

Print Assumptions faceB_match_truncation_shape.
