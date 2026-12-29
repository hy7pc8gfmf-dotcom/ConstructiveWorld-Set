(* Mission. stats_u2 module (Zeng-side pi-normality, batch SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library; local modules: C0_SetOrderQ pn3_atan_series pn3_bbp_formula.
   References. pi-normality source packs of batch SETCI-RSI-MINT2-PI-ZENG;
     provenance: the statistics upgrade subtree under the artifact root cited below.
   Constructivity. scan-clean: admission-free and postulate-free; statements
     carried on Set-compatible faces; no conditional carriers in this file.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Ticket-ID:      SETCI-RSI-MINT2-PI-ZENG second stats upgrade     *)
(* Origin:         upgrade minting unit 2 (U1 mint face)                     *)
(* Batch:          SETCI-RSI-MINT2-PI-ZENG                          *)
(* Criterion:      U1 row of the batch verdict verdict.md:111, minted from   *)
(*                 the survey draft in topics.md:43-51 of this write domain  *)
(* Artifact-Root:  D:/ComplexAnalysis/_zeng_setci_mint2_20261221/            *)
(*                 statistics upgrade subtree, batch SETCI-RSI-MINT2-PI-ZENG *)
(* ========================================================================= *)
(* Mission.        Two statement-face lemmas for candidate U1:               *)
(*                 (1) bbp_comb_seg_two_forms, the exact QeqS equality       *)
(*                 between the two forms of the BBP bracket combination at   *)
(*                 cutoff K and window M: the B-face difference form         *)
(*                 bbp_B (K + M) - bbp_B K, and the per-j segment            *)
(*                 combination form built from bbp_seg at j = 1, 4, 5, 6.    *)
(*                 This equality is used inline inside bbp_B_tail            *)
(*                 (pn3_bbp_formula.v:796-797) but is never stated as a      *)
(*                 standalone lemma in the current file, which carries       *)
(*                 only the per-j shape bbp_S_diff (:217-240) and the        *)
(*                 inequality shape bbp_B_tail (:786-817).                   *)
(*                 (2) bbp_term_strict_pos, per-term strict positivity at    *)
(*                 the QltS face for the summand of bbp_seg at window index  *)
(*                 S k and residue j with 1 <= j <= 6, upgrading the         *)
(*                 summation-level QleS face bbp_seg_pos (:200-215) whose    *)
(*                 per-term step (:206-213) is only Qle-level nonnegative.   *)
(* Honesty anchor. Pi normality is unproven (Bailey-Crandall;                *)
(*                 the main level-5 open problem). This file adds            *)
(*                 only machine-checkable steps toward it: both lemmas are   *)
(*                 finite-index Q faces over Set; no limit, distribution,    *)
(*                 or normality claim of any kind. The 360-digit hex         *)
(*                 table of the statistics verdict is consumed by reference  *)
(*                 only (the batch verdict record verdict.md:24-26,          *)
(*                 md5 d72e3ed9aa8593a742657a92aaa178de), never transcribed; *)
(*                 the three BBP anchor scores of SHARED-COMMON :23 are      *)
(*                 value-layer downgraded forms and are not consumed here.   *)
(* Dependencies.   C0_SetOrderQ; pn3_atan_series (natQ, natQ_inv_pos, and    *)
(*                 the qeqS/qleS/qltS toolkits); pn3_bbp_formula (q16,       *)
(*                 q16_inv_pos, bbp_S, bbp_seg, bbp_B, bbp_S_diff); Stdlib   *)
(*                 Bool, PeanoNat, NArith, ZArith, QArith, Qabs, Qminmax,    *)
(*                 Lia, Lqa.  All dependencies are in-registry compiled      *)
(*                 (.vo present in ConstructiveWorld_Live, census row of     *)
(*                 topics.md:25-27 re-checked at intake:                     *)
(*                 C0_SetOrderQ.vo, pn3_atan_series.vo, pn3_bbp_formula.vo   *)
(*                 all present).                                             *)
(* Constructivity. Zero assumption imports; both statements are QeqS/QltS    *)
(*                 over Set; the proofs are pure symbolic combination of     *)
(*                 in-registry lemmas plus ring, with zero new numeric       *)
(*                 computation (U1 needs no vm_compute leg); both proofs     *)
(*                 Defined; Print Assumptions on both lemmas closes the      *)
(*                 zero-axiom ledger.                                        *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes           *)
(*                   -Q <ConstructiveWorld_Live root> "" stats_u2.v          *)
(*                 run inside this write domain; the .vo is written here and *)
(*                 the LIVE tree stays read-only.                            *)
(* ========================================================================= *)

Require Import C0_SetOrderQ pn3_atan_series pn3_bbp_formula.
From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Qminmax Lia Lqa.

Open Scope Q_scope.

(* -- *)
(* U1 lemma 1.  The bracket combination in two exact forms.                  *)
(*                                                                           *)
(* Form B (B-face difference form):  bbp_B (K + M) - bbp_B K.                *)
(* Form S (per-j segment form):      4 * bbp_seg 1 K M - 2 * bbp_seg 4 K M   *)
(*                                   - bbp_seg 5 K M - bbp_seg 6 K M.        *)
(*                                                                           *)
(* Proof face: one QeqS transitivity through the middle form built from the  *)
(* per-j differences of bbp_S.  Step 1 is the inline ring step of            *)
(* bbp_B_tail (pn3_bbp_formula.v:796-797) restated standalone; step 2        *)
(* consumes bbp_S_diff (:217-240) four times, once per residue, then ring.   *)
(* Pure symbol, zero numeric computation.                                    *)
(* -- *)

Lemma bbp_comb_seg_two_forms : forall (K M : nat),
  QeqS (bbp_B (K + M) - bbp_B K)
       (4 * bbp_seg 1 K M - 2 * bbp_seg 4 K M
        - bbp_seg 5 K M - bbp_seg 6 K M).
Proof.
  intros K M.
  apply (qeqS_trans _
          (4 * (bbp_S 1 (K + M) - bbp_S 1 K)
             - 2 * (bbp_S 4 (K + M) - bbp_S 4 K)
             - (bbp_S 5 (K + M) - bbp_S 5 K)
             - (bbp_S 6 (K + M) - bbp_S 6 K))).
  - apply qeqS_intro. unfold bbp_B. ring.
  - apply qeqS_intro.
    pose proof (qeqS_imp _ _ (bbp_S_diff 1 K M)) as E1.
    pose proof (qeqS_imp _ _ (bbp_S_diff 4 K M)) as E4.
    pose proof (qeqS_imp _ _ (bbp_S_diff 5 K M)) as E5.
    pose proof (qeqS_imp _ _ (bbp_S_diff 6 K M)) as E6.
    rewrite E1, E4, E5, E6. ring.
Defined.

(* -- *)
(* U1 lemma 2.  Per-term strict positivity at the QltS face.                 *)
(*                                                                           *)
(* The summand term of bbp_seg at window index S k and residue j, for any    *)
(* concrete finite k and j with 1 <= j <= 6, is strictly positive.  The      *)
(* current file carries the summation-level QleS face bbp_seg_pos            *)
(* (:200-215), whose per-term step (:206-213) is only Qle-level              *)
(* nonnegative; this lemma lifts the per-term face to QltS strictness.       *)
(* Finite-index face only: k and j are finite indices, so this is the        *)
(* k = 0..N window face for any N by instantiation; no limit face and no     *)
(* digit-frequency claim.                                                    *)
(* -- *)

Lemma bbp_term_strict_pos : forall (k j : nat),
  (1 <= j)%nat -> (j <= 6)%nat ->
  QltS 0 (Qinv (q16 (S k)) * Qinv (natQ (8 * S k + j))).
Proof.
  intros k j Hj1 Hj6.
  apply qltS_of_lt.
  apply Qmult_lt_0_compat.
  - exact (qltS_imp _ _ (q16_inv_pos (S k))).
  - assert (Hn : (1 <= 8 * S k + j)%nat) by lia.
    exact (qltS_imp _ _ (natQ_inv_pos (8 * S k + j) Hn)).
Defined.

(* Zero-axiom ledger closure: both U1 lemmas must print closed. *)
Print Assumptions bbp_comb_seg_two_forms.
Print Assumptions bbp_term_strict_pos.
