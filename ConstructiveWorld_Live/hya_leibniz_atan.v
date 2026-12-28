(* ========================================================================= *)
(* Mission.        The Leibniz seat of wave-red32-021 (C1 seat).            *)
(*                 The alternating-series remainder lemma for the atan      *)
(*                 series at the endpoint x = 1: for every N and every      *)
(*                 segment length L the alternating tail segment            *)
(*                 Σ_{k=N+1}^{N+L} (-1)^k/(2k+1) has absolute value at most *)
(*                 1/(2N+3), the magnitude of the first omitted term.       *)
(*                 The proof is the classical monotone-decreasing           *)
(*                 alternating argument rendered constructively in the      *)
(*                 pure-Q layer: a normalized segment sum leib_alt with the *)
(*                 one-step identity leib_alt N (S L) = a_{N+1} - leib_alt  *)
(*                 (S N) L and the antitone denominator comparison.         *)
(*                 On top of it, the 4*atan(1) Q-interval bracket face:     *)
(*                 one-sided parity brackets [leib4_lo N, leib4_hi N] of    *)
(*                 width exactly 4/(2N+3) containing every later Leibniz   *)
(*                 partial sum 4*atan_part 1 M (M >= N), the width          *)
(*                 certificate, an N-ladder of VALUE rungs, and two         *)
(*                 negative-control teeth showing that the exact bound      *)
(*                 constants 2N+3 are load-bearing (shifting the            *)
(*                 denominator to 2N+5 breaks both the segment bound and    *)
(*                 the bracket).                                            *)
(* Scope honesty.  This file brackets the Leibniz partial sums themselves.  *)
(*                 It makes NO claim that the bracketed limit equals pi:    *)
(*                 the identification 4*atan(1) = pi is the G-a endpoint    *)
(*                 identification face (open, see wave-red32-020/verdict.md *)
(*                 section 3).  Zero regularity claims, zero distribution   *)
(*                 claims: identity is not normality, the main wall         *)
(*                 (Bailey-Crandall) stands untouched.                      *)
(* Dependencies.   C0_SetOrderQ (QleS/QltS/QeqS carriers); pn3_atan_series  *)
(*                 (sgn, natQ, qpow_nat, atan_term, atan_part, atan_seg,    *)
(*                 natQ_inv_antitone, atan_part_diff, qleS toolkit);        *)
(*                 Stdlib Bool, PeanoNat, NArith, ZArith, QArith, Qabs,     *)
(*                 Qminmax, Lia, Lqa.                                       *)
(* References.     G. W. Leibniz / J. Gregory alternating series; the       *)
(*                 alternating-series remainder estimate.                   *)
(* Constructivity. Zero assumption imports; no Reals imports.  Statements   *)
(*                 quantify over partial sums and finite segments only, so  *)
(*                 every theorem is a finite rational identity or           *)
(*                 inequality (pn3_atan_series header discipline).  All     *)
(*                 proofs Defined; every main face is unconditional.        *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes          *)
(*                   -Q <LIVE root> "" hya_leibniz_atan.v                   *)
(* ========================================================================= *)

Require Import C0_SetOrderQ.
Require Import pn3_atan_series.
From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Qminmax Lia Lqa.

Open Scope Q_scope.

(* -- *)
(* Section A.  Endpoint helpers on the x = 1 atan series                    *)
(* -- *)

Lemma qpow_nat_one : forall k : nat, QeqS (qpow_nat 1 k) 1.
Proof.
  induction k as [|k IH].
  - apply qeqS_intro. cbn [qpow_nat]. ring.
  - apply qeqS_intro. cbn [qpow_nat]. rewrite (qeqS_imp _ _ IH). ring.
Defined.

Lemma atan_term_one : forall k : nat,
  QeqS (atan_term 1 k) (sgn k * Qinv (natQ (2*k+1))).
Proof.
  intro k. apply qeqS_intro.
  pose proof (qeqS_imp _ _ (atan_term_form 1 k)) as EF.
  pose proof (qeqS_imp _ _ (qpow_nat_one (2*k+1))) as EP.
  rewrite EP in EF. rewrite Qmult_1_r in EF. exact EF.
Defined.

Lemma sgn_add : forall (a b : nat), QeqS (sgn (a + b)) (sgn a * sgn b).
Proof.
  intros a b. induction b as [|b IH].
  - apply qeqS_intro. replace (a + 0)%nat with a by lia. cbn [sgn]. ring.
  - apply qeqS_intro.
    replace (a + S b)%nat with (S (a + b))%nat by lia.
    cbn [sgn].
    rewrite (qeqS_imp _ _ IH). ring.
Defined.

Lemma sgn_sq : forall k : nat, QeqS (sgn k * sgn k) 1.
Proof.
  intro k. apply qeqS_intro.
  destruct (sgn_cases k) as [Hs|Hs];
    rewrite Hs; ring.
Defined.

Lemma qabs_sgn : forall k : nat, QeqS (Qabs (sgn k)) 1.
Proof.
  intro k. apply qeqS_intro.
  destruct (sgn_cases k) as [Hs|Hs];
    rewrite Hs; vm_compute; reflexivity.
Defined.

(* -- *)
(* Section B.  The two segment faces: leib_tail (the x=1 atan tail) and     *)
(* leib_alt (the normalized alternating segment starting with plus)         *)
(* -- *)

Fixpoint leib_tail (N L : nat) : Q :=
  match L return Q with
  | 0%nat => 0
  | S L'%nat => leib_tail N L' + sgn (S N + L') * Qinv (natQ (2*(S N + L')+1))
  end.

Fixpoint leib_alt (N L : nat) : Q :=
  match L return Q with
  | 0%nat => 0
  | S L'%nat => leib_alt N L' + sgn L' * Qinv (natQ (2*(N + L')+3))
  end.

Lemma leib_tail_S : forall (N L : nat),
  QeqS (leib_tail N (S L))
       (leib_tail N L + sgn (S N + L) * Qinv (natQ (2*(S N + L)+1))).
Proof.
  intros N L. apply qeqS_intro. cbn [leib_tail]. ring.
Defined.

Lemma leib_alt_S : forall (N L : nat),
  QeqS (leib_alt N (S L))
       (leib_alt N L + sgn L * Qinv (natQ (2*(N + L)+3))).
Proof.
  intros N L. apply qeqS_intro. cbn [leib_alt]. ring.
Defined.

Lemma atan_seg_one : forall (N L : nat), QeqS (atan_seg 1 (S N) L) (leib_tail N L).
Proof.
  intros N L. induction L as [|L IH].
  - apply qeqS_intro. cbn [atan_seg leib_tail]. ring.
  - apply qeqS_intro.
    cbn [atan_seg].
    rewrite (qeqS_imp _ _ IH).
    rewrite (qeqS_imp _ _ (leib_tail_S N L)).
    rewrite (qeqS_imp _ _ (atan_term_one (S N + L))).
    ring.
Defined.

Lemma leib_tail_alt : forall (N L : nat),
  QeqS (leib_tail N L) (sgn (S N) * leib_alt N L).
Proof.
  intros N L. induction L as [|L IH].
  - apply qeqS_intro. cbn [leib_tail leib_alt]. ring.
  - apply qeqS_intro.
    rewrite (qeqS_imp _ _ (leib_tail_S N L)).
    rewrite (qeqS_imp _ _ (sgn_add (S N) L)).
    rewrite (qeqS_imp _ _ IH).
    rewrite (qeqS_imp _ _ (leib_alt_S N L)).
    replace (2*(S N + L)+1)%nat with (2*(N + L)+3)%nat by lia.
    ring.
Defined.

(* -- *)
(* Section C.  The alternating one-step identity and the Leibniz bounds.    *)
(* leib_alt N (S L) = a_{N+1} - leib_alt (S N) L is the classical           *)
(* alternating identity; combined with the monotone decrease of 1/(2k+1)    *)
(* (natQ_inv_antitone) it yields 0 <= leib_alt N L <= a_{N+1} = 1/(2N+3).   *)
(* -- *)

Lemma leib_alt_step : forall (L N : nat),
  QeqS (leib_alt N (S L)) (Qinv (natQ (2*N+3)) - leib_alt (S N) L).
Proof.
  induction L as [|L IH]; intro N.
  - apply qeqS_intro. cbn [leib_alt sgn].
    replace (2*(N+0)+3)%nat with (2*N+3)%nat by lia.
    ring.
  - apply qeqS_intro.
    rewrite (qeqS_imp _ _ (leib_alt_S N (S L))).
    rewrite (qeqS_imp _ _ (leib_alt_S (S N) L)).
    rewrite (qeqS_imp _ _ (sgn_S L)).
    rewrite (qeqS_imp _ _ (IH N)).
    replace (2*(N + S L)+3)%nat with (2*(N+L)+5)%nat by lia.
    replace (2*(S N + L)+3)%nat with (2*(N+L)+5)%nat by lia.
    ring.
Defined.

Lemma leib_alt_bounds : forall (L N : nat),
  prod (QleS 0 (leib_alt N L))
       (QleS (leib_alt N L) (Qinv (natQ (2*N+3)))).
Proof.
  induction L as [|L IH]; intros N.
  - assert (H31 : (1 <= 2*N+3)%nat) by lia.
    split.
    + apply qleS_intro. cbn [leib_alt]. unfold Qle. simpl. lia.
    + apply qleS_intro. cbn [leib_alt].
      apply (Qlt_le_weak 0 (Qinv (natQ (2*N+3)))).
      apply Qinv_lt_0_compat.
      exact (qltS_imp _ _ (natQ_pos (2*N+3) H31)).
  - destruct (IH (S N)) as [IH0 IH1].
    pose proof (qleS_imp _ _ IH0) as H0.
    pose proof (qleS_imp _ _ IH1) as H1.
    replace (2*(S N)+3)%nat with (2*N+5)%nat in H1 by lia.
    assert (H31 : (1 <= 2*N+3)%nat) by lia.
    assert (H35 : (2*N+3 <= 2*N+5)%nat) by lia.
    pose proof (qleS_imp _ _ (natQ_inv_antitone (2*N+3) (2*N+5) H31 H35)) as Hanti.
    split.
    + apply (qleS_comp_l (leib_alt N (S L)) (Qinv (natQ (2*N+3)) - leib_alt (S N) L)).
      * exact (leib_alt_step L N).
      * apply qleS_intro. lra.
    + apply (qleS_comp_r (leib_alt N (S L)) (Qinv (natQ (2*N+3)) - leib_alt (S N) L)
                         (Qinv (natQ (2*N+3)))).
      * exact (leib_alt_step L N).
      * apply qleS_intro. lra.
Defined.

(* -- *)
(* Section D.  The Leibniz remainder lemma at the endpoint x = 1.           *)
(* |sum_{k=N+1}^{N+L} (-1)^k/(2k+1)| <= 1/(2N+3), unconditional, Q layer.   *)
(* -- *)

Lemma hya_leibniz_remainder : forall (N L : nat),
  QleS (Qabs (atan_seg 1 (S N) L)) (Qinv (natQ (2*N+3))).
Proof.
  intros N L.
  apply (qleS_comp_r (Qabs (atan_seg 1 (S N) L)) (leib_alt N L) (Qinv (natQ (2*N+3)))).
  - apply qeqS_intro.
    pose proof (QeqS_Qabs_comp _ _ (atan_seg_one N L)) as HA.
    pose proof (QeqS_Qabs_comp _ _ (leib_tail_alt N L)) as HB.
    pose proof (Qabs_Qmult (sgn (S N)) (leib_alt N L)) as HMC.
    pose proof (qeqS_eq_arg (Qabs (sgn (S N))) 1 (qabs_sgn (S N))) as HD.
    pose proof (qabs_eq_id (leib_alt N L) (fst (leib_alt_bounds L N))) as HE.
    rewrite (qeqS_eq_arg _ _ HA).
    rewrite (qeqS_eq_arg _ _ HB).
    rewrite HMC.
    rewrite HD.
    rewrite HE.
    rewrite Qmult_1_l.
    reflexivity.
  - exact (snd (leib_alt_bounds L N)).
Defined.

Lemma hya_leibniz_part_rem : forall (N M : nat), (N <= M)%nat ->
  QleS (Qabs (atan_part 1 M - atan_part 1 N)) (Qinv (natQ (2*N+3))).
Proof.
  intros N M HNM.
  assert (HM : M = (N + (M - N))%nat) by lia.
  pose proof (qeqS_imp _ _ (atan_part_diff 1 N (M - N))) as Ed.
  rewrite <- HM in Ed.
  apply (qleS_comp_r (Qabs (atan_part 1 M - atan_part 1 N))
                     (Qabs (atan_seg 1 (S N) (M - N)))
                     (Qinv (natQ (2*N+3)))).
  - exact (QeqS_Qabs_comp _ _ (qeqS_intro _ _ Ed)).
  - exact (hya_leibniz_remainder N (M - N)).
Defined.

(* -- *)
(* Section E.  The 4*atan(1) one-sided parity bracket of width 4/(2N+3).    *)
(* The tail after N has the sign of sgn (S N) and magnitude at most         *)
(* 1/(2N+3), so the bracket is taken one-sided by parity: for N even the    *)
(* lower edge is 4*L_N - 4/(2N+3) and the upper edge is 4*L_N; for N odd    *)
(* the reverse.  Width is exactly 4/(2N+3).                                 *)
(* -- *)

Definition leib4_part (N : nat) : Q := 4 * atan_part 1 N.

Definition leib4_lo (N : nat) : Q :=
  leib4_part N + (1#2) * 4 * (sgn (S N) - 1) * Qinv (natQ (2*N+3)).

Definition leib4_hi (N : nat) : Q :=
  leib4_part N + (1#2) * 4 * (sgn (S N) + 1) * Qinv (natQ (2*N+3)).

Definition leib4_lo_tight (N : nat) : Q :=
  leib4_part N + (1#2) * 4 * (sgn (S N) - 1) * Qinv (natQ (2*N+5)).

Lemma leib4_width_eq : forall N : nat,
  QeqS (leib4_hi N - leib4_lo N) (4 * Qinv (natQ (2*N+3))).
Proof.
  intro N. apply qeqS_intro. unfold leib4_hi, leib4_lo, leib4_part.
  destruct (sgn_cases (S N)) as [Hs|Hs]; rewrite Hs; ring.
Defined.

Lemma leib4_width_le : forall N : nat,
  QleS (leib4_hi N - leib4_lo N) (4 * Qinv (natQ (2*N+3))).
Proof.
  intro N.
  apply (qleS_comp_r (leib4_hi N - leib4_lo N)
                     (4 * Qinv (natQ (2*N+3))) (4 * Qinv (natQ (2*N+3)))).
  - exact (leib4_width_eq N).
  - apply qleS_intro. apply Qle_refl.
Defined.

Lemma leib4_bracket : forall (N M : nat), (N <= M)%nat ->
  prod (QleS (leib4_lo N) (leib4_part M))
       (QleS (leib4_part M) (leib4_hi N)).
Proof.
  intros N M HNM.
  assert (HM : M = (N + (M - N))%nat) by lia.
  pose proof (qeqS_imp _ _ (atan_part_diff 1 N (M - N))) as Ed.
  rewrite <- HM in Ed.
  pose proof (qeqS_trans _ _ _
    (qeqS_intro _ _ Ed)
    (qeqS_trans _ _ _ (atan_seg_one N (M - N)) (leib_tail_alt N (M - N)))) as Echain.
  pose proof (qeqS_imp _ _ Echain) as Ec.
  assert (E4 : leib4_part M - leib4_part N == 4 * (atan_part 1 M - atan_part 1 N))
    by (unfold leib4_part; ring).
  assert (Ekey : sgn (S N) * (leib4_part M - leib4_part N) == 4 * leib_alt N (M - N)).
  { rewrite E4. rewrite Ec.
    destruct (sgn_cases (S N)) as [Hs|Hs]; rewrite Hs; ring. }
  assert (Hlow : QleS 0 (sgn (S N) * (leib4_part M - leib4_part N))).
  { apply (qleS_comp_l (sgn (S N) * (leib4_part M - leib4_part N))
                       (4 * leib_alt N (M - N)) (qeqS_intro _ _ Ekey)).
    apply qleS_intro.
    pose proof (qleS_imp _ _ (fst (leib_alt_bounds (M - N) N))) as Hx.
    lra. }
  assert (Hhigh : QleS (sgn (S N) * (leib4_part M - leib4_part N))
                       (4 * Qinv (natQ (2*N+3)))).
  { apply (qleS_comp_r (sgn (S N) * (leib4_part M - leib4_part N))
                       (4 * leib_alt N (M - N)) (4 * Qinv (natQ (2*N+3)))
                       (qeqS_intro _ _ Ekey)).
    apply qleS_intro.
    pose proof (qleS_imp _ _ (snd (leib_alt_bounds (M - N) N))) as Hx1.
    lra. }
  split.
  - unfold leib4_lo. apply qleS_intro.
    destruct (sgn_cases (S N)) as [Hs|Hs];
      pose proof (qleS_imp _ _ Hlow) as Hl;
      pose proof (qleS_imp _ _ Hhigh) as Hh;
      rewrite Hs in Hl;
      rewrite Hs in Hh;
      rewrite Hs;
      lra.
  - unfold leib4_hi. apply qleS_intro.
    destruct (sgn_cases (S N)) as [Hs|Hs];
      pose proof (qleS_imp _ _ Hlow) as Hl;
      pose proof (qleS_imp _ _ Hhigh) as Hh;
      rewrite Hs in Hl;
      rewrite Hs in Hh;
      rewrite Hs;
      lra.
Defined.

(* -- *)
(* Section F.  VALUE rungs: the N-ladder battery mirror in Coq.             *)
(* Each rung is an independent vm_compute witness that the bracket at rung  *)
(* N contains the later partial sum 4*L_{N+3}.  Readings only, no upgrade.  *)
(* -- *)

Lemma rung_leib4_0 : prod (QleS (leib4_lo 0) (leib4_part 3))
                          (QleS (leib4_part 3) (leib4_hi 0)).
Proof. split; vm_compute; reflexivity. Defined.

Lemma rung_leib4_1 : prod (QleS (leib4_lo 1) (leib4_part 4))
                          (QleS (leib4_part 4) (leib4_hi 1)).
Proof. split; vm_compute; reflexivity. Defined.

Lemma rung_leib4_2 : prod (QleS (leib4_lo 2) (leib4_part 5))
                          (QleS (leib4_part 5) (leib4_hi 2)).
Proof. split; vm_compute; reflexivity. Defined.

Lemma rung_leib4_3 : prod (QleS (leib4_lo 3) (leib4_part 6))
                          (QleS (leib4_part 6) (leib4_hi 3)).
Proof. split; vm_compute; reflexivity. Defined.

(* -- *)
(* Section G.  Negative-control teeth (fail-loud): the bound constants      *)
(* 2N+3 are load-bearing.  Shifting the denominator to 2N+5 breaks the      *)
(* segment bound at N=0, L=1 (1/3 > 1/5) and breaks the bracket at N=0      *)
(* (the too-tight lower edge 16/5 sits above 4*L_1 = 8/3).                  *)
(* -- *)

Lemma hya_nc_seg_too_tight : QltS (Qinv (natQ 5)) (Qabs (atan_seg 1 1 1)).
Proof. apply qltS_of_lt. vm_compute. reflexivity. Defined.

Lemma hya_nc_seg_neg : ~ (Qabs (atan_seg 1 1 1) <= Qinv (natQ 5))%Q.
Proof.
  intro H.
  pose proof (qltS_imp _ _ hya_nc_seg_too_tight) as HT.
  lra.
Defined.

Lemma hya_nc_bracket_too_tight : QltS (leib4_part 1) (leib4_lo_tight 0).
Proof. apply qltS_of_lt. vm_compute. reflexivity. Defined.

Lemma hya_nc_bracket_neg : ~ (leib4_lo_tight 0 <= leib4_part 1)%Q.
Proof.
  intro H.
  pose proof (qltS_imp _ _ hya_nc_bracket_too_tight) as HT.
  lra.
Defined.

(* Print the assumption audit of the main faces of this leaf. *)
Print Assumptions leib_alt_step.
Print Assumptions leib_alt_bounds.
Print Assumptions hya_leibniz_remainder.
Print Assumptions hya_leibniz_part_rem.
Print Assumptions leib4_width_eq.
Print Assumptions leib4_width_le.
Print Assumptions leib4_bracket.
Print Assumptions rung_leib4_0.
Print Assumptions rung_leib4_1.
Print Assumptions rung_leib4_2.
Print Assumptions rung_leib4_3.
Print Assumptions hya_nc_seg_too_tight.
Print Assumptions hya_nc_seg_neg.
Print Assumptions hya_nc_bracket_too_tight.
Print Assumptions hya_nc_bracket_neg.
