(* ========================================================================= *)
(* Module   : abl_div_tv_kl_channel                                         *)
(* Mission.  Two-point TV2-KL strait closure: lower arm TV2 <=_B KL2 (one-  *)
(*   fold transport of the two-point Pinsker core), upper arm KL2 <=_B      *)
(*   2*TV2/m (the KL2 <=_B chi2 main bridge pinned to the chi2 <=_B 2*TV2/m *)
(*   conditional arm), the sandwich package, the four-piece chain           *)
(*   TV2 <= KL2 <= chi2 <= 2*TV2/m, the quarter-step constant bridge        *)
(*   2*inv(4) == 8 with the conditional 8*TV2 arm (no uniform m exists as   *)
(*   q approaches zero, so it runs under 1/4 <= q and 1/4 <= 1-q), and the  *)
(*   Doeblin window access face: an iterate mass bound mk (0 < mk, mk <= q, *)
(*   mk <= 1-q) closes all three windows at once.                           *)
(* Dependencies. abl_div_chisq_twopoint (d2_*/div2_cs family, d2_ring_eq),  *)
(*   abl_div_kl_chisq_twopoint (dkc_kl2_le_cs), PinskerTwoPoint (p2 family),*)
(*   UpReqPinskerCore (pnk2_pinsker_one), UpRealLeB/B2/B3 (real_le_b,       *)
(*   real_le_b_trans, leb3_le_b_eq_l/eq_r), S01/S02/S03/S07/S08 backbone;  *)
(*   Stdlib QArith.Qring/QArith.Qfield (Q ring/field tactic base).          *)
(* References. ConstructiveWorld-Main baseline module of the same name      *)
(*   (statement names and proof bodies carried verbatim).                   *)
(* Constructivity. Every statement face is Set-carried: real_lt/real_eq are *)
(*   Set-sorted witness bundles, the exit order is the Bishop real_le_b,    *)
(*   the disjunctive premise is the Set-sorted Or, and the three sigT       *)
(*   carriers (sandwich / channel chain / Doeblin window) embed real_le_b   *)
(*   faces only, so zero Prop component enters a Set carrier (Or-face       *)
(*   precedent: the in-service p2_kl2_pos).  Proof bodies may use           *)
(*   constructive Prop reasoning and carry no conclusion face; Qed closures *)
(*   are proof-only (Definitions stay transparent); zero axioms, zero       *)
(*   admission-style statements; the tail Print Assumptions audit closes.   *)
(* Build. python3 -I r237_compile.py <sandbox>/abl_div_tv_kl_channel.v      *)
(*   (rocq c -native-compiler no -q -Q <Set Live root> ""); machine-judged. *)
(* ========================================================================= *)

From Stdlib Require Import QArith.Qring QArith.Qfield.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import PinskerTwoPoint.
Require Import UpRealLeB.
Require Import UpRealLeB2.
Require Import UpRealLeB3.
Require Import UpReqPinskerCore.
Require Import abl_div_chisq_twopoint.
Require Import abl_div_kl_chisq_twopoint.

(* ---- 1. Lower arm, two-point form: TV2 <=_B KL2 (one-fold transport of the
           two-point Pinsker core) ---- *)

(* One-fold identity: 1*X == X (comm plus real_mult_one, a pure ring chain). *)
Lemma dtv_one_mult_eq : forall (X : Real),
  real_eq (real_mult real_one X) X.
Proof.
  intros X.
  apply (real_eq_trans (real_mult real_one X) (real_mult X real_one) X).
  - apply real_mult_comm.
  - apply real_mult_one.
Qed.

(* Lower arm two-point form: under the disjunctive certificate Hne,
   TV2 <=_B KL2.
   (The core exit pnk2_pinsker_one carries the one-fold shell;
   leb3_le_b_eq_l transports it away on the left.) *)
Theorem dtv_tvsq_le_kl2 : forall (p q : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q))
  (Hne : Or (real_lt p q) (real_lt q p)),
  real_le_b (p2_tvsq p q) (p2_kl2 p q Hp Hq Hp1 Hq1).
Proof.
  intros p q Hp Hq Hp1 Hq1 Hne.
  apply (leb3_le_b_eq_l (real_mult real_one (p2_tvsq p q))
           (p2_tvsq p q) (p2_kl2 p q Hp Hq Hp1 Hq1)).
  - exact (dtv_one_mult_eq (p2_tvsq p q)).
  - exact (pnk2_pinsker_one p q Hp Hq Hp1 Hq1 Hne).
Qed.

(* ---- 2. Upper arm (inverse Pinsker two-point form): KL2 <=_B 2*TV2/m ----
   Two closed arms pinned in one step: the KL2 <=_B chi2 main bridge
   (dkc_kl2_le_cs) and the conditional upper arm chi2 <=_B 2*TV2/m
   (div2_cs_le_tvsq_over_m) merge through real_le_b_trans -- no new
   analysis.  The meaning of m matches div2_cs_le_tvsq_over_m verbatim
   (the same minimal-mass certificate positions Hm/Hmq/Hmq1). *)

Theorem dtv_kl2_le_tvsq_over_m : forall (p q m : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q))
  (Hm : real_lt real_zero m)
  (Hmq : real_le m q) (Hmq1 : real_le m (p2_one_minus q)),
  real_le_b (p2_kl2 p q Hp Hq Hp1 Hq1)
            (real_mult d2_two
               (real_mult (p2_tvsq p q) (real_inv_pos m Hm))).
Proof.
  intros p q m Hp Hq Hp1 Hq1 Hm Hmq Hmq1.
  apply (real_le_b_trans (p2_kl2 p q Hp Hq Hp1 Hq1)
           (div2_cs p q Hq Hq1)
           (real_mult d2_two
              (real_mult (p2_tvsq p q) (real_inv_pos m Hm)))).
  - exact (dkc_kl2_le_cs p q Hp Hq Hp1 Hq1).
  - exact (div2_cs_le_tvsq_over_m p q m Hq Hq1 Hm Hmq Hmq1).
Qed.

(* ---- 3. Upper arm, eps-form exit: KL2 < 2*TV2/m + eps, per-eps explicit
           form ---- *)

Theorem dtv_kl2_le_tvsq_over_m_eps : forall (p q m : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q))
  (Hm : real_lt real_zero m)
  (Hmq : real_le m q) (Hmq1 : real_le m (p2_one_minus q))
  (eps : Real) (Heps : real_lt real_zero eps),
  real_lt (p2_kl2 p q Hp Hq Hp1 Hq1)
          (real_plus (real_mult d2_two
                        (real_mult (p2_tvsq p q) (real_inv_pos m Hm)))
                     eps).
Proof.
  intros p q m Hp Hq Hp1 Hq1 Hm Hmq Hmq1 eps Heps.
  exact (dtv_kl2_le_tvsq_over_m p q m Hp Hq Hp1 Hq1 Hm Hmq Hmq1 eps Heps).
Qed.

(* ---- 4. Sandwich package: TV2 <=_B KL2 <=_B 2*TV2/m (nested sigT load) ---- *)

Definition dtv_sandwich : Set :=
  forall (p q m : Real)
    (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
    (Hp1 : real_lt real_zero (p2_one_minus p))
    (Hq1 : real_lt real_zero (p2_one_minus q))
    (Hne : Or (real_lt p q) (real_lt q p))
    (Hm : real_lt real_zero m)
    (Hmq : real_le m q) (Hmq1 : real_le m (p2_one_minus q)),
    sigT (fun _ : real_le_b (p2_tvsq p q) (p2_kl2 p q Hp Hq Hp1 Hq1) =>
          real_le_b (p2_kl2 p q Hp Hq Hp1 Hq1)
                    (real_mult d2_two
                       (real_mult (p2_tvsq p q) (real_inv_pos m Hm)))).

Lemma dtv_sandwich_def : dtv_sandwich.
Proof.
  intros p q m Hp Hq Hp1 Hq1 Hne Hm Hmq Hmq1.
  exact (existT
           (fun _ : real_le_b (p2_tvsq p q) (p2_kl2 p q Hp Hq Hp1 Hq1) =>
            real_le_b (p2_kl2 p q Hp Hq Hp1 Hq1)
                      (real_mult d2_two
                         (real_mult (p2_tvsq p q) (real_inv_pos m Hm))))
           (dtv_tvsq_le_kl2 p q Hp Hq Hp1 Hq1 Hne)
           (dtv_kl2_le_tvsq_over_m p q m Hp Hq Hp1 Hq1 Hm Hmq Hmq1)).
Qed.

(* ---- 5. Four-piece channel chain: TV2 <=_B KL2 <=_B chi2 <=_B 2*TV2/m ----
   (Assembled by segment-wise quotation: the KL2 <=_B chi2 span is the
   main bridge verbatim and the right span is the conditional upper arm
   verbatim -- no new analysis.) *)

Definition dtv_channel_chain : Set :=
  forall (p q m : Real)
    (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
    (Hp1 : real_lt real_zero (p2_one_minus p))
    (Hq1 : real_lt real_zero (p2_one_minus q))
    (Hne : Or (real_lt p q) (real_lt q p))
    (Hm : real_lt real_zero m)
    (Hmq : real_le m q) (Hmq1 : real_le m (p2_one_minus q)),
    sigT (fun _ : real_le_b (p2_tvsq p q) (p2_kl2 p q Hp Hq Hp1 Hq1) =>
          sigT (fun _ : real_le_b (p2_kl2 p q Hp Hq Hp1 Hq1)
                             (div2_cs p q Hq Hq1) =>
                real_le_b (div2_cs p q Hq Hq1)
                          (real_mult d2_two
                             (real_mult (p2_tvsq p q)
                                        (real_inv_pos m Hm))))).

Lemma dtv_channel_chain_def : dtv_channel_chain.
Proof.
  intros p q m Hp Hq Hp1 Hq1 Hne Hm Hmq Hmq1.
  exact (existT
           (fun _ : real_le_b (p2_tvsq p q) (p2_kl2 p q Hp Hq Hp1 Hq1) =>
            sigT (fun _ : real_le_b (p2_kl2 p q Hp Hq Hp1 Hq1)
                               (div2_cs p q Hq Hq1) =>
                  real_le_b (div2_cs p q Hq Hq1)
                            (real_mult d2_two
                               (real_mult (p2_tvsq p q)
                                          (real_inv_pos m Hm)))))
           (dtv_tvsq_le_kl2 p q Hp Hq Hp1 Hq1 Hne)
           (existT
              (fun _ : real_le_b (p2_kl2 p q Hp Hq Hp1 Hq1)
                                 (div2_cs p q Hq Hq1) =>
               real_le_b (div2_cs p q Hq Hq1)
                         (real_mult d2_two
                            (real_mult (p2_tvsq p q)
                                       (real_inv_pos m Hm))))
              (dkc_kl2_le_cs p q Hp Hq Hp1 Hq1)
              (div2_cs_le_tvsq_over_m p q m Hq Hq1 Hm Hmq Hmq1))).
Qed.

(* ---- 6. Quarter step: the constant bridge 2*inv(4) == 8 and the
           conditional upper arm 8*TV2 ----
   The arm is conditional on the mass certificates 1/4 <= q and
   1/4 <= 1-q; it is the constant-step sample of the upper arm at
   m := 1/4. *)

Definition dtv_quarter : Real := real_inv_pos d2_four d2_four_pos.
Definition dtv_quarter_pos : real_lt real_zero dtv_quarter :=
  real_inv_pos_pos d2_four d2_four_pos.
Definition dtv_eight : Real := real_plus d2_four d2_four.

(* Constant bridge: 2*inv(4) == 8.
   Route: inv(inv 4) == 4 (uniqueness of the inverse: multiplying both
   sides by the common factor 4 yields 1); after substituting the
   1/4 identity the remainder is a pure ring computation.  The inv term
   is never expanded -- it stays a closed atom inside the ring. *)
Lemma dtv_two_inv_quarter_eq :
  real_eq (real_mult d2_two (real_inv_pos dtv_quarter dtv_quarter_pos))
          dtv_eight.
Proof.
  assert (L : real_eq (real_inv_pos dtv_quarter dtv_quarter_pos) d2_four).
  { apply (real_inv_unique dtv_quarter
             (real_inv_pos dtv_quarter dtv_quarter_pos) d2_four).
    - exact (real_inv_pos_correct dtv_quarter dtv_quarter_pos).
    - (* the comm shape of 4*inv(4) == 1 (i.e. dtv_quarter*4 == 1) *)
      apply (real_eq_trans (real_mult dtv_quarter d2_four)
               (real_mult d2_four dtv_quarter) real_one).
      + apply real_mult_comm.
      + exact (real_inv_pos_correct d2_four d2_four_pos). }
  apply (real_eq_trans
           (real_mult d2_two (real_inv_pos dtv_quarter dtv_quarter_pos))
           (real_mult d2_two d2_four)
           dtv_eight).
  - apply (RealSetoid.real_eq_mult_compat d2_two
             (real_inv_pos dtv_quarter dtv_quarter_pos) d2_two d2_four).
    + apply real_eq_refl.
    + exact L.
  - unfold dtv_eight. d2_ring_eq.
Qed.

(* Small all-variable reshaping piece: a*(T*J) == (a*J)*T
   (a compound-term-avoiding independent pure ring piece; at call sites
   the compound term is substituted directly for the argument, and when
   J is an inv term it is an opaque atom inside the ring). *)
Lemma dtv_swap_scale : forall (a T J : Real),
  real_eq (real_mult a (real_mult T J))
          (real_mult (real_mult a J) T).
Proof.
  intros a T J. d2_ring_eq.
Qed.

(* Conditional upper arm 8*TV2: 1/4 <= q and 1/4 <= 1-q give KL2 <=_B 8*TV2.
   (Instantiate the upper arm at m := 1/4 and transport on the right
   through the constant bridge; d2_ring_eq leaves the inv term alone.) *)
Theorem dtv_kl2_le_eight_tvsq : forall (p q : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q))
  (Hq4l : real_le dtv_quarter q)
  (Hq4r : real_le dtv_quarter (p2_one_minus q)),
  real_le_b (p2_kl2 p q Hp Hq Hp1 Hq1)
            (real_mult dtv_eight (p2_tvsq p q)).
Proof.
  intros p q Hp Hq Hp1 Hq1 Hq4l Hq4r.
  apply (leb3_le_b_eq_r (p2_kl2 p q Hp Hq Hp1 Hq1)
           (real_mult d2_two
              (real_mult (p2_tvsq p q)
                         (real_inv_pos dtv_quarter dtv_quarter_pos)))
           (real_mult dtv_eight (p2_tvsq p q))).
  - exact (dtv_kl2_le_tvsq_over_m p q dtv_quarter Hp Hq Hp1 Hq1
             dtv_quarter_pos Hq4l Hq4r).
  - apply (real_eq_trans
             (real_mult d2_two
                (real_mult (p2_tvsq p q)
                           (real_inv_pos dtv_quarter dtv_quarter_pos)))
             (real_mult
                (real_mult d2_two
                   (real_inv_pos dtv_quarter dtv_quarter_pos))
                (p2_tvsq p q))
             (real_mult dtv_eight (p2_tvsq p q))).
    + exact (dtv_swap_scale d2_two (p2_tvsq p q)
               (real_inv_pos dtv_quarter dtv_quarter_pos)).
    + apply (RealSetoid.real_eq_mult_compat
               (real_mult d2_two
                  (real_inv_pos dtv_quarter dtv_quarter_pos))
               (p2_tvsq p q)
               dtv_eight
               (p2_tvsq p q)).
      * exact dtv_two_inv_quarter_eq.
      * apply real_eq_refl.
Qed.

(* ---- 7. Doeblin window access face (statement-level mount; the window is
           supplied by the companion piece) ----
   Window shape: given a two-point coordinate-wise minorization mass
   bound mk for the iterated Doeblin chain (0 < mk, mk <= q,
   mk <= 1-q; the explicit iteration algebra of mk := 1-(1-d)^k lives
   in the companion face and is not built here), all three windows
   close at once: lower arm TV2 <=_B KL2, upper arm KL2 <=_B 2*TV2/mk,
   and chi2 <=_B 2*TV2/mk.  This is the mount point where a one-sided
   quantitative face upgrades to two-sided. *)

Definition dtv_doeblin_kl_window : Set :=
  forall (p q mk : Real)
    (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
    (Hp1 : real_lt real_zero (p2_one_minus p))
    (Hq1 : real_lt real_zero (p2_one_minus q))
    (Hne : Or (real_lt p q) (real_lt q p))
    (Hmk : real_lt real_zero mk)
    (Hmq : real_le mk q) (Hmq1 : real_le mk (p2_one_minus q)),
    sigT (fun _ : real_le_b (p2_tvsq p q) (p2_kl2 p q Hp Hq Hp1 Hq1) =>
          sigT (fun _ : real_le_b (p2_kl2 p q Hp Hq Hp1 Hq1)
                     (real_mult d2_two
                        (real_mult (p2_tvsq p q) (real_inv_pos mk Hmk))) =>
                real_le_b (div2_cs p q Hq Hq1)
                          (real_mult d2_two
                             (real_mult (p2_tvsq p q)
                                        (real_inv_pos mk Hmk))))).

Lemma dtv_doeblin_kl_window_def : dtv_doeblin_kl_window.
Proof.
  intros p q mk Hp Hq Hp1 Hq1 Hne Hmk Hmq Hmq1.
  exact (existT
           (fun _ : real_le_b (p2_tvsq p q) (p2_kl2 p q Hp Hq Hp1 Hq1) =>
            sigT (fun _ : real_le_b (p2_kl2 p q Hp Hq Hp1 Hq1)
                       (real_mult d2_two
                          (real_mult (p2_tvsq p q)
                                     (real_inv_pos mk Hmk))) =>
                  real_le_b (div2_cs p q Hq Hq1)
                            (real_mult d2_two
                               (real_mult (p2_tvsq p q)
                                          (real_inv_pos mk Hmk)))))
           (dtv_tvsq_le_kl2 p q Hp Hq Hp1 Hq1 Hne)
           (existT
              (fun _ : real_le_b (p2_kl2 p q Hp Hq Hp1 Hq1)
                          (real_mult d2_two
                             (real_mult (p2_tvsq p q)
                                        (real_inv_pos mk Hmk))) =>
               real_le_b (div2_cs p q Hq Hq1)
                         (real_mult d2_two
                            (real_mult (p2_tvsq p q)
                                       (real_inv_pos mk Hmk))))
              (dtv_kl2_le_tvsq_over_m p q mk Hp Hq Hp1 Hq1 Hmk Hmq Hmq1)
              (div2_cs_le_tvsq_over_m p q mk Hq Hq1 Hmk Hmq Hmq1))).
Qed.

(* ---- 99. tail audit: one Print Assumptions line per named result ---- *)
Print Assumptions dtv_one_mult_eq.
Print Assumptions dtv_tvsq_le_kl2.
Print Assumptions dtv_kl2_le_tvsq_over_m.
Print Assumptions dtv_kl2_le_tvsq_over_m_eps.
Print Assumptions dtv_sandwich_def.
Print Assumptions dtv_channel_chain_def.
Print Assumptions dtv_two_inv_quarter_eq.
Print Assumptions dtv_swap_scale.
Print Assumptions dtv_kl2_le_eight_tvsq.
Print Assumptions dtv_doeblin_kl_window_def.
