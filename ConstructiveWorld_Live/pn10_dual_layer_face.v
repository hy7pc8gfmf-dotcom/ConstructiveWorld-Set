(* ========================================================================= *)
(* pn10_dual_layer_face.v                                                    *)
(* Mission:        The pn10 dual-layer decomposition faces D1-D4 (the        *)
(*                 pinned statement set of pn10_COMMON_DATA.md section 2,    *)
(*                 PA target >= 6): the tail split identity D1, the          *)
(*                 transfer bound D2 in the adopted C-RL1-prime form, the    *)
(*                 recurrence duality D3 of the natural extended coordinate  *)
(*                 pair (I_n, eps_n), and the certified gap die-off D4.      *)
(* Statement faces: D1  QeqS (eps_trunc (S n) L)                            *)
(*                     (q16 1 * eps_trunc n (S L) - c (S n))                *)
(*                  D2  QleS (eps_trunc n L + rem_bd n L)                   *)
(*                     (Qinv (natQ 64) / natQ ((n+1) * (n+1))),  n >= 1     *)
(*                  D2' QleS (Qinv (natQ 64) / natQ ((n+1)*(n+1)))          *)
(*                     (eps_bd n),  n >= 1  (dominance into the W3 form)    *)
(*                  D3  QeqS (I_rec (S n) + eps_trunc (S n) L)              *)
(*                     (q16 1 * (I_rec n + eps_trunc n (S L)))              *)
(*                  D4  QleS (rem_bd n (S L) * q16 1) (rem_bd n L), n >= 1  *)
(* Source routing: Certified inputs consumed as [certified input]:          *)
(*   transfer_bd_crl1p (the C-RL1-prime bound, f3 leaf), rl1p_le_w3 (the    *)
(*   dominance bridge, f3 leaf), pn_w3_beta (the BBP window weight c),      *)
(*   pn_w3_gamma (eps_trunc), pn_w3_delta (eps_bd, the W3 reference form),  *)
(*   pn3_bbp_formula (q16), pn3_atan_series (natQ, the Set-face bridges).   *)
(*   pn10_COMMON_DATA.md section 1 pins the notation; the closed form       *)
(*   a_k = P(k)/D(k) with P(k) = 120k^2+151k+47 and                         *)
(*   D(k) = (8k+1)(2k+1)(8k+5)(4k+3) equals the machine carrier c k at the  *)
(*   data level (run-3 witness X-A, the nmath-operate-20261207 two-layer    *)
(*   gate check script); the   *)
(*   pins a0_pin and a1_pin lock the k = 0 and k = 1 values (the k = 0      *)
(*   term is part of the carrier: omitting it desyncs the digit gate).      *)
(* References:     Bailey-Borwein-Plouffe, Math. Comp. 66 (1997) 903-913;   *)
(*   pn10_COMMON_DATA.md; c1-transfer-refine.md section 2.4 (the two        *)
(*   constants coexist and are never mixed in one derivation chain: the     *)
(*   adopted C-RL1-prime form 1/(64*(n+1)^2) is quoted here, the W3 form    *)
(*   121/(7680*n^2) stays the certified reference face, and the flip        *)
(*   safety is carried by the dominance bridge D2').                       *)
(* Constructivity: Zero assumption imports, Set-carried statement faces only            *)
(*   (QeqS/QleS over Q), proofs end Defined, no classical machinery.        *)
(* Build:          python gate_recipe.py pn10_dual_layer_face to1assembly   *)
(*   (coqc -native-compiler no -bytecode-compiler yes -q -Q sandbox "").    *)
(* ========================================================================= *)

Require Import C0_SetOrderQ pn0_carrier_toolbox pn3_atan_series pn3_bbp_formula pn_w3_alpha pn_w3_beta pn_w3_gamma pn_w3_delta transfer_bd_crl1p rl1p_le_w3.
From Stdlib Require Import Bool PeanoNat Arith NArith ZArith QArith Lia List.

Open Scope Q_scope.

(* ----------------------------------------------------------------- *)
(* Section A.  q16 helper bridges (positivity, nonzero, succ law)     *)
(* ----------------------------------------------------------------- *)

Lemma q16_pos : forall K : nat, QltS 0 (q16 K).
Proof.
  intro K. induction K as [|K' IH].
  - vm_compute. reflexivity.
  - apply qltS_of_lt.
    change (q16 (S K')) with ((q16 K') * (16 # 1))%Q.
    apply (Qmult_lt_0_compat (q16 K') (16 # 1)).
    + exact (qltS_imp _ _ IH).
    + vm_compute. reflexivity.
Defined.

Lemma q16_1_nz : ~ (q16 1 == 0)%Q.
Proof.
  intro Hz. apply (qlt_neq0 (q16 1)).
  - vm_compute. reflexivity.
  - exact Hz.
Defined.

Lemma q16_nz : forall K : nat, ~ (q16 K == 0)%Q.
Proof.
  intros K Hz. apply (qlt_neq0 (q16 K)).
  - exact (q16_pos K).
  - exact Hz.
Defined.

Lemma q16_succ : forall K : nat, QeqS (q16 (S K)) (q16 K * q16 1).
Proof.
  intro K. apply qeqS_intro. reflexivity.
Defined.

(* ----------------------------------------------------------------- *)
(* Section B.  The rational layer carrier with the k = 0 term         *)
(* ----------------------------------------------------------------- *)

(* I_0 = a_0 (the BBP k = 0 term is carried), I_{n+1} = 16*I_n + a_{n+1} *)
(* (pn10_COMMON_DATA.md:13; run-3 lesson E3: the k = 0 seed is a_0 and   *)
(* frac(16^n * a_0) = 2/15 is a nonzero constant carrier shift).         *)

Fixpoint I_rec (n : nat) : Q :=
  match n return Q with
  | 0%nat => c 0
  | S n'%nat => q16 1 * I_rec n' + c (S n')
  end.

Lemma I_rec_succ : forall n : nat,
  QeqS (I_rec (S n)) (q16 1 * I_rec n + c (S n)).
Proof.
  intro n. apply qeqS_intro. reflexivity.
Defined.

Lemma a0_pin : QeqS (c 0) (47 # 15).
Proof. vm_compute. reflexivity. Defined.

Lemma a1_pin : QeqS (c 1) (318 # 2457).
Proof. vm_compute. reflexivity. Defined.

(* ----------------------------------------------------------------- *)
(* Section C.  D1: the tail split identity (eps_{n+1} = 16 eps_n -    *)
(* a_{n+1} in machine form on the certified truncated tail)           *)
(* ----------------------------------------------------------------- *)

(* Division-transfer bridge: multiplying a q16 (S K) denominator by 16  *)
(* drops the divisor one level.  Rewrites only, no ring over inverses.  *)
Lemma qdiv_lmul : forall (u : Q) (K : nat),
  QeqS (q16 1 * (u / q16 (S K))) (u / q16 K).
Proof.
  intros u K. apply qeqS_intro. unfold Qdiv.
  rewrite Qmult_assoc.
  rewrite (Qmult_comm (q16 1) u).
  rewrite <- Qmult_assoc.
  rewrite (qeqS_imp _ _ (q16_succ K)).
  rewrite Qinv_mult_distr.
  assert (Ecan : QeqS (Qinv (q16 1) * q16 1) 1%Q).
  { apply qeqS_intro.
    rewrite (Qmult_comm (Qinv (q16 1)) (q16 1)).
    rewrite (Qmult_inv_r (q16 1) q16_1_nz). reflexivity. }
  assert (Efin : QeqS (q16 1 * (Qinv (q16 K) * Qinv (q16 1))) (Qinv (q16 K))).
  { apply qeqS_intro.
    rewrite (Qmult_comm (q16 1) (Qinv (q16 K) * Qinv (q16 1))).
    rewrite <- Qmult_assoc.
    rewrite (qeqS_imp _ _ Ecan).
    rewrite Qmult_1_r. reflexivity. }
  rewrite (qeqS_imp _ _ Efin). reflexivity.
Defined.

Theorem D1_tail_split : forall (n L : nat),
  QeqS (eps_trunc (S n) L) (q16 1 * eps_trunc n (S L) - c (S n)).
Proof.
  intros n L. induction L as [|L' IH].
  - apply qeqS_intro.
    change (eps_trunc (S n) 0) with 0%Q.
    change (eps_trunc n 1) with (eps_trunc n 0 + c (n + 1) / q16 1).
    change (eps_trunc n 0) with 0%Q.
    rewrite Qplus_0_l.
    assert (Eidx : (n + 1)%nat = S n) by lia. rewrite Eidx.
    assert (Ecan : QeqS (q16 1 * (c (S n) / q16 1)) (c (S n))).
    { apply qeqS_intro. unfold Qdiv.
      rewrite Qmult_assoc.
      rewrite (Qmult_comm (q16 1) (c (S n))).
      rewrite <- Qmult_assoc.
      rewrite (Qmult_inv_r (q16 1) q16_1_nz).
      rewrite Qmult_1_r. reflexivity. }
    rewrite (qeqS_imp _ _ Ecan). ring.
  - apply qeqS_intro.
    change (eps_trunc (S n) (S L'))
      with (eps_trunc (S n) L' + c (S n + S L') / q16 (S L')).
    change (eps_trunc n (S (S L')))
      with (eps_trunc n (S L') + c (n + S (S L')) / q16 (S (S L'))).
    rewrite (qeqS_imp _ _ IH).
    assert (Eidx : (S n + S L')%nat = (n + S (S L'))%nat) by lia.
    rewrite Eidx.
    rewrite (Qmult_plus_distr_r (q16 1) (eps_trunc n (S L'))
               (c (n + S (S L')) / q16 (S (S L')))).
    rewrite (qeqS_imp _ _ (qdiv_lmul (c (n + S (S L'))) (S L'))).
    unfold Qminus. ring.
Defined.

(* ----------------------------------------------------------------- *)
(* Section D.  D2: the transfer bound in the adopted C-RL1-prime      *)
(* form, consumed from the certified f3 leaf [certified input]        *)
(* ----------------------------------------------------------------- *)

Definition eps_bd_crl1p (n L : nat) : Q := eps_trunc n L + rem_bd n L.

Theorem D2_transfer_bound : forall (n L : nat), (1 <= n)%nat ->
  QleS (eps_bd_crl1p n L) (Qinv (natQ 64) / natQ ((n + 1) * (n + 1))).
Proof.
  intros n L Hn. exact (transfer_bd_crl1p n L Hn).
Defined.

(* Dominance into the W3 reference form: the two constants coexist and  *)
(* the flip is certified by the dominance bridge [certified input].     *)
Theorem D2_dominance_w3 : forall n : nat, (1 <= n)%nat ->
  QleS (Qinv (natQ 64) / natQ ((n + 1) * (n + 1))) (eps_bd n).
Proof.
  intros n Hn. exact (rl1p_le_w3 n Hn).
Defined.

(* ----------------------------------------------------------------- *)
(* Section E.  D3: recurrence duality of the extended coordinate pair *)
(* ----------------------------------------------------------------- *)

Theorem D3_recurrence_duality : forall (n L : nat),
  QeqS (I_rec (S n) + eps_trunc (S n) L)
       (q16 1 * (I_rec n + eps_trunc n (S L))).
Proof.
  intros n L.
  apply qeqS_intro.
  change (I_rec (S n)) with (q16 1 * I_rec n + c (S n)).
  rewrite (qeqS_imp _ _ (D1_tail_split n L)).
  unfold Qminus. ring.
Defined.

(* ----------------------------------------------------------------- *)
(* Section F.  D4: the certified gap die-off (the remainder bound     *)
(* dies geometrically in the truncation depth)                        *)
(* ----------------------------------------------------------------- *)

Theorem D4_gap_dieoff : forall (n L : nat), (1 <= n)%nat ->
  QleS (rem_bd n (S L) * q16 1) (rem_bd n L).
Proof.
  intros n L Hn.
  assert (Ecan : QeqS (Qinv (q16 1) * q16 1) 1%Q).
  { apply qeqS_intro.
    rewrite (Qmult_comm (Qinv (q16 1)) (q16 1)).
    rewrite (Qmult_inv_r (q16 1) q16_1_nz).
    reflexivity. }
  assert (Eshape : QeqS (rem_bd n (S L) * q16 1)
             (Qinv (q16 L)
               * Qinv (natQ (64 * (n + S L + 1) * (n + S L + 1))))).
  { apply qeqS_intro. unfold rem_bd, Qdiv.
    rewrite (qeqS_imp _ _ (q16_succ L)). rewrite Qinv_mult_distr.
    assert (E1 : ((Qinv (q16 L) * Qinv (q16 1))
                   * Qinv (natQ (64 * (n + S L + 1) * (n + S L + 1))))
                  * q16 1
              == Qinv (q16 L) * ((Qinv (q16 1) * q16 1)
                   * Qinv (natQ (64 * (n + S L + 1) * (n + S L + 1))))) by ring.
    rewrite E1. rewrite (qeqS_imp _ _ Ecan). ring. }
  apply (qleS_transS _ (Qinv (q16 L)
          * Qinv (natQ (64 * (n + S L + 1) * (n + S L + 1))))).
  - exact (QeqS_leS _ _ Eshape).
  - apply qleS_intro.
    apply (qle_mult_l_le (Qinv (q16 L))).
    + apply Qlt_le_weak. exact (qltS_imp _ _ (q16_inv_pos L)).
    + apply qleS_imp.
      * apply (natQ_inv_antitone
                 (64 * (n + L + 1) * (n + L + 1))
                 (64 * (n + S L + 1) * (n + S L + 1))).
        -- lia.
        -- lia.
Defined.

(* ----------------------------------------------------------------- *)
(* Section G.  Witness computation rows (o1 closer recast, additive)  *)
(* ----------------------------------------------------------------- *)

(* The rows below carry the recast witness computation face required by *)
(* the value gate: concrete first values of the rational layer and of   *)
(* the certified tail bound, computed through this leaf's own symbols   *)
(* (I_rec, eps_bd_crl1p).  Expected-value pins follow the a0_pin form;  *)
(* the exact expected values were recomputed independently by exact     *)
(* integer arithmetic (fractions.Fraction, zero floating point) in the  *)
(* recomputation script scripts/o1closer_witness_values.py.             *)

Definition wI_head : list Q :=
  I_rec 0 :: I_rec 1 :: I_rec 2 :: I_rec 3 :: I_rec 4
    :: I_rec 5 :: I_rec 6 :: I_rec 7 :: nil.

Definition wEpsBd_head : list Q :=
  eps_bd_crl1p 1 1 :: eps_bd_crl1p 1 2 :: eps_bd_crl1p 1 3
    :: eps_bd_crl1p 1 4 :: eps_bd_crl1p 2 4 :: eps_bd_crl1p 3 4 :: nil.

Lemma wI_head_pin3 : QeqS (I_rec 3) (1428806141948 # 111035925).
Proof. vm_compute. reflexivity. Defined.

Lemma wI_head_pin5 : QeqS (I_rec 5) (80827484660698633414 # 24536311574775).
Proof. vm_compute. reflexivity. Defined.

Lemma wEpsBd_pin_1_1 : QleS (eps_bd_crl1p 1 1) (1 # 256).
Proof. vm_compute. reflexivity. Defined.

Lemma wEpsBd_dieoff_pin :
  BoolEq (andb (Qle_bool (eps_bd_crl1p 1 2) (eps_bd_crl1p 1 1))
               (Qle_bool (eps_bd_crl1p 1 3) (eps_bd_crl1p 1 2))) true.
Proof. vm_compute. reflexivity. Defined.

Print Assumptions D1_tail_split.
Print Assumptions D2_transfer_bound.
Print Assumptions D2_dominance_w3.
Print Assumptions D3_recurrence_duality.
Print Assumptions D4_gap_dieoff.
Print Assumptions a0_pin.
Print Assumptions a1_pin.
Print Assumptions wI_head_pin3.
Print Assumptions wI_head_pin5.
Print Assumptions wEpsBd_pin_1_1.
Print Assumptions wEpsBd_dieoff_pin.
