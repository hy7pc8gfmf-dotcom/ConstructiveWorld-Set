(* ========================================================================= *)
(* Module      : UpAblMetaEngine_qana                                        *)
(* Mission.    Cauchy-slot and Q-layer analysis witness family: the sb0      *)
(*             pair (degenerate branch at the S10 archimedean call sites,    *)
(*             pure-Q band), the five ucm items (zero/constant-input         *)
(*             Cauchy slots and the sin/cos zero Cauchy), the fourteen keh   *)
(*             items (kernel-difference interface preparation, entropy       *)
(*             half-share amortization, KV absolute triangle over list_eps,  *)
(*             Real layer), the fifteen uaq2 items (Qabs-family S10          *)
(*             call-site corollary pack), the four qfd items (Q-layer        *)
(*             floor-depth archimedean witnesses and the pi margin), and     *)
(*             the ten ucl items (harmonic-sequence real_lim completeness    *)
(*             and limit-to-zero).                                           *)
(* References. ConstructiveWorld_Live/UpAblMetaEngine.v lines 1953-2807      *)
(*             (dispatch band 1953-2810; 2809-2810 is the next block's       *)
(*             banner comment, not carried), verbatim with all fixes; no     *)
(*             statement or proof edits; the Check probe lines of the band   *)
(*             are not carried (sibling-leaf precedent); the per-block       *)
(*             Require preambles are merged into the single Require block    *)
(*             below; the keh block has no Print Assumptions lines in the    *)
(*             source, so the 13 keh named-theorem PA lines are supplied     *)
(*             here per the leaf spec (one line per named theorem).          *)
(* Dependencies. Stdlib List, QArith.QArith/Qabs/Qring, Lia, Lqa, Setoid,    *)
(*             Arith.PeanoNat; modules S01_BaseRing through S15_TailFEPUp;   *)
(*             UpAblAbsSumLeB2 and UpAblAbsQFeed of this development.        *)
(*             No sibling leaf of the UpAblMetaEngine decomposition is       *)
(*             required (dispatch: dependency leaves: none).                 *)
(* Constructivity. zero axioms, zero admits, zero aborts; every output face  *)
(*             to be gated by Print Assumptions (46 named-theorem lines at   *)
(*             the tail) reading Closed under the global context; the gate   *)
(*             compile is run by the main loop, not by this seat.            *)
(* Build.      rocq c -native-compiler no -q with the development root       *)
(*             mapped empty, under the thermal-guard wrapper.                *)
(* Custodian.  recorded in the dispatch ledger of the decomposition run;     *)
(*             identity is kept out of the source per the comment gate.      *)
(* ========================================================================= *)
(* ---- Cauchy-slot and Q-layer analysis witness family ---- *)
From Stdlib Require Import List.
From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qring.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.
From Stdlib Require Import Setoid.
From Stdlib Require Import Arith.PeanoNat.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import S14_B5BatchBlock.
Require Import S15_TailFEPUp.
Require Import UpAblAbsSumLeB2.
Require Import UpAblAbsQFeed.

(* ---- degenerate branch for the S10 archimedean call sites: witness N := 0 under the doubled-bound nonpositive assumption ---- *)

Lemma sb0_arch_geom_degen : forall B : Q,
  QleT' (Qmult (1 + 1)%Q B) 0 ->
  sigT (fun N : nat => forall t : nat, NatLe N t ->
    QleT' (Qmult (1 + 1)%Q B) (Z.of_nat (t + 1) # 1)).
Proof.
  intros B HB.
  exists 0%nat.
  intros t Ht.
  apply Qle_to_QleT'.
  apply (Qle_trans _ 0).
  - exact (QleT'_to_Qle _ _ HB).
  - apply QleT'_to_Qle. apply (Qle_of_nat 0 (t + 1)). clear Ht. induction t as [| t IHt]. + apply le_S. apply le_n. + apply le_S. exact IHt.
Qed.

Corollary sb0_arch_geom_zero_merge : forall B : Q,
  QleT' 0 B -> QleT' B 0 ->
  sigT (fun N : nat => forall t : nat, NatLe N t ->
    QleT' (Qmult (1 + 1)%Q B) (Z.of_nat (t + 1) # 1)).
Proof.
  intros B HBpos HBneg.
  apply (sb0_arch_geom_degen B).
  apply qeq_le.
  apply qeq_imp_qeqT.
  assert (HBeq : B == 0).
  { apply Qle_antisym.
    - exact (QleT'_to_Qle _ _ HBneg).
    - exact (QleT'_to_Qle _ _ HBpos). }
  apply (Qeq_trans ((1 + 1) * B)%Q ((1 + 1) * 0)%Q 0%Q).
  - apply Qmult_comp.
    + apply Qeq_refl.
    + exact HBeq.
  - exact (Qmult_0_r (1 + 1)%Q).
Qed.

(* ---- input Cauchy-modulus dependency module for cauchy_real_sin/cos at the zero and constant input faces ---- *)

Definition ucm_zero_seq : Qseq := fun _ : nat => 0%Q.

Corollary ucm_input_slot_zero : forall (eps C : Q),
  QltT 0 eps -> QltT 0 C ->
  sigT (fun N1 : nat => forall m n : nat, NatLe N1 m -> NatLe N1 n ->
    QltT (Qabs (ucm_zero_seq m - ucm_zero_seq n)) (eps / (2 * C))).
Proof.
  intros eps C Heps HC.
  exists O.
  intros m n Hm Hn.
  unfold ucm_zero_seq.
  simpl.
  apply (qltT_div_pos eps (2 * C)).
  - exact Heps.
  - apply Qlt_to_QltT.
    apply (Qmult_lt_0_compat 2 C).
    + unfold Qlt. simpl. lia.
    + apply QltT_to_Qlt. exact HC.
Qed.

Corollary ucm_input_slot_const : forall (c eps C : Q),
  QltT 0 eps -> QltT 0 C ->
  sigT (fun N1 : nat => forall m n : nat, NatLe N1 m -> NatLe N1 n ->
    QltT (Qabs (c - c)) (eps / (2 * C))).
Proof.
  intros c eps C Heps HC.
  exists O.
  intros m n Hm Hn.
  apply (qltT_eq_compat_l 0 (Qabs (c - c))).
  - exact (qeq_imp_qeqT 0 (Qabs (c - c))
             (Qeq_sym (Qabs (c - c)) 0
                (qeqT_imp_qeq (Qabs (c - c)) 0 (q_abs_self_zero c)))).
  - apply (qltT_div_pos eps (2 * C)).
    + exact Heps.
    + apply Qlt_to_QltT.
      apply (Qmult_lt_0_compat 2 C).
      * unfold Qlt. simpl. lia.
      * apply QltT_to_Qlt. exact HC.
Qed.

Corollary ucm_sin_zero_cauchy :
  cauchy (fun n : nat => sin_partial n (projT1 real_zero n)).
Proof.
  intros eps Heps.
  exists O.
  intros m n Hm Hn.
  change (sin_partial m (projT1 real_zero m)) with (sin_partial m 0).
  change (sin_partial n (projT1 real_zero n)) with (sin_partial n 0).
  assert (Hz1 : sin_partial m 0 == 0).
  { apply qeqT_imp_qeq. apply sc_sin_partial_zero. }
  assert (Hz2 : sin_partial n 0 == 0).
  { apply qeqT_imp_qeq. apply sc_sin_partial_zero. }
  assert (H1 : sin_partial m 0 - sin_partial n 0 == 0).
  { rewrite Hz1. rewrite Hz2. ring. }
  apply Qlt_to_QltT.
  apply (Qle_lt_trans _ 0 _).
  - apply QleT'_to_Qle.
    apply qeq_le.
    apply qeq_imp_qeqT.
    apply (Qabs_wd (sin_partial m 0 - sin_partial n 0) 0).
    exact H1.
  - apply QltT_to_Qlt. exact Heps.
Qed.

Corollary ucm_cos_zero_cauchy :
  cauchy (fun n : nat => cos_partial n (projT1 real_zero n)).
Proof.
  intros eps Heps.
  exists O.
  intros m n Hm Hn.
  change (cos_partial m (projT1 real_zero m)) with (cos_partial m 0).
  change (cos_partial n (projT1 real_zero n)) with (cos_partial n 0).
  assert (Hz1 : cos_partial m 0 == 1).
  { apply qeqT_imp_qeq. apply sc_cos_partial_one. }
  assert (Hz2 : cos_partial n 0 == 1).
  { apply qeqT_imp_qeq. apply sc_cos_partial_one. }
  assert (H1 : cos_partial m 0 - cos_partial n 0 == 0).
  { rewrite Hz1. rewrite Hz2. ring. }
  apply Qlt_to_QltT.
  apply (Qle_lt_trans _ 0 _).
  - apply QleT'_to_Qle.
    apply qeq_le.
    apply qeq_imp_qeqT.
    apply (Qabs_wd (cos_partial m 0 - cos_partial n 0) 0).
    exact H1.
  - apply QltT_to_Qlt. exact Heps.
Qed.

(* ---- coefficient-parameterized half-quantity reconstruction identity and the eps/2 forward-backward amortization lemma ---- *)

Lemma keh_plus_zero_l : forall a : Real, real_eq (real_plus real_zero a) a.
Proof.
  intro a.
  exact (real_eq_trans (real_plus real_zero a) (real_plus a real_zero) a
           (real_plus_comm real_zero a) (real_plus_zero a)).
Qed.

Lemma keh_one_mult_l : forall a : Real, real_eq (real_mult real_one a) a.
Proof.
  intro a.
  exact (real_eq_trans (real_mult real_one a) (real_mult a real_one) a
           (real_mult_comm real_one a) (real_mult_one a)).
Qed.

Lemma keh_distrib_r : forall a b c0 : Real,
  real_eq (real_mult (real_plus a b) c0)
          (real_plus (real_mult a c0) (real_mult b c0)).
Proof.
  intros a b c0.
  apply (real_eq_trans (real_mult (real_plus a b) c0)
                       (real_mult c0 (real_plus a b)) _).
  - apply real_mult_comm.
  - apply (real_eq_trans (real_mult c0 (real_plus a b))
             (real_plus (real_mult c0 a) (real_mult c0 b)) _).
    + exact (real_distrib c0 a b).
    + apply (RealSetoid.real_eq_plus_compat (real_mult c0 a) (real_mult c0 b)
               (real_mult a c0) (real_mult b c0)
               (real_mult_comm c0 a) (real_mult_comm c0 b)).
Qed.

Lemma keh_two_pos : real_lt real_zero (real_plus real_one real_one).
Proof.
  apply (RealSetoid.real_lt_id_l real_zero
           (real_plus real_zero real_zero)
           (real_plus real_one real_one)).
  - apply real_eq_sym. apply real_plus_zero.
  - apply real_lt_plus_compat; exact real_lt_zero_one.
Qed.

Lemma keh_self_two : forall t : Real,
  real_eq (real_plus t t) (real_mult (real_plus real_one real_one) t).
Proof.
  intro t.
  apply (real_eq_trans
           (real_plus t t)
           (real_plus (real_mult t real_one) (real_mult t real_one))
           (real_mult (real_plus real_one real_one) t)).
  - apply (RealSetoid.real_eq_plus_compat t t (real_mult t real_one)
             (real_mult t real_one)
             (real_eq_sym (real_mult t real_one) t (real_mult_one t))
             (real_eq_sym (real_mult t real_one) t (real_mult_one t))).
  - apply (real_eq_trans
             (real_plus (real_mult t real_one) (real_mult t real_one))
             (real_plus (real_mult real_one t) (real_mult real_one t))
             (real_mult (real_plus real_one real_one) t)).
    + apply (RealSetoid.real_eq_plus_compat (real_mult t real_one)
               (real_mult t real_one) (real_mult real_one t) (real_mult real_one t)
               (real_mult_comm t real_one) (real_mult_comm t real_one)).
    + exact (real_eq_sym _ _ (keh_distrib_r real_one real_one t)).
Qed.

Lemma keh_split_reconst : forall c eps : Real,
  real_eq (real_plus c c) real_one ->
  real_eq (real_plus (real_mult c eps) (real_mult c eps)) eps.
Proof.
  intros c eps Hcc.
  apply (real_eq_trans
           (real_plus (real_mult c eps) (real_mult c eps))
           (real_mult (real_plus c c) eps)
           eps).
  - apply real_eq_sym. apply keh_distrib_r.
  - apply (real_eq_trans
             (real_mult (real_plus c c) eps)
             (real_mult real_one eps)
             eps).
    + apply (RealSetoid.real_eq_mult_compat
               (real_plus c c) eps real_one eps
               Hcc (real_eq_refl eps)).
    + apply keh_one_mult_l.
Qed.

Lemma keh_split_pos : forall c eps : Real,
  real_lt real_zero c ->
  real_lt real_zero eps ->
  real_lt real_zero (real_mult c eps).
Proof.
  intros c eps Hc Heps. exact (real_mult_pos_compat c eps Hc Heps).
Qed.

Lemma keh_eps_half_amort : forall a b B c eps : Real,
  real_lt real_zero eps ->
  real_eq (real_plus c c) real_one ->
  real_lt real_zero c ->
  real_le (real_abs (real_plus a b))
          (real_plus (real_plus (real_abs a) (real_abs b)) (real_mult c eps)) ->
  real_le (real_abs b) (real_plus B (real_mult c eps)) ->
  real_le (real_abs (real_plus a b))
          (real_plus (real_plus (real_abs a) B) eps).
Proof.
  intros a b B c eps Heps Hcc Hc Htri Hib.
  apply (real_le_trans
           (real_abs (real_plus a b))
           (real_plus (real_plus (real_abs a) (real_abs b)) (real_mult c eps))
           (real_plus (real_plus (real_abs a) B) eps)
           Htri).
  apply (real_le_trans
           (real_plus (real_plus (real_abs a) (real_abs b)) (real_mult c eps))
           (real_plus
              (real_plus (real_abs a) (real_plus B (real_mult c eps)))
              (real_mult c eps))
           (real_plus (real_plus (real_abs a) B) eps)).
  - apply real_le_plus_compat.
    + apply real_le_plus_compat.
      * apply real_le_refl.
      * exact Hib.
    + apply real_le_refl.
  - apply (RealSetoid.real_eq_le _ _
             (real_eq_trans
                (real_plus
                   (real_plus (real_abs a) (real_plus B (real_mult c eps)))
                   (real_mult c eps))
                (real_plus
                   (real_plus (real_plus (real_abs a) B) (real_mult c eps))
                   (real_mult c eps))
                (real_plus (real_plus (real_abs a) B) eps)
                (RealSetoid.real_eq_plus_compat
                   (real_plus (real_abs a) (real_plus B (real_mult c eps)))
                   (real_mult c eps)
                   (real_plus (real_plus (real_abs a) B) (real_mult c eps))
                   (real_mult c eps)
                   (real_plus_assoc (real_abs a) B (real_mult c eps))
                   (real_eq_refl (real_mult c eps)))
                (real_eq_trans
                   (real_plus
                      (real_plus (real_plus (real_abs a) B) (real_mult c eps))
                      (real_mult c eps))
                   (real_plus
                      (real_plus (real_abs a) B)
                      (real_plus (real_mult c eps) (real_mult c eps)))
                   (real_plus (real_plus (real_abs a) B) eps)
                   (real_eq_sym _ _
                      (real_plus_assoc (real_plus (real_abs a) B)
                         (real_mult c eps) (real_mult c eps)))
                   (RealSetoid.real_eq_plus_compat
                      (real_plus (real_abs a) B)
                      (real_plus (real_mult c eps) (real_mult c eps))
                      (real_plus (real_abs a) B) eps
                      (real_eq_refl (real_plus (real_abs a) B))
                      (keh_split_reconst c eps Hcc))))).
Qed.

Definition keh_half : Real :=
  real_inv_pos (real_plus real_one real_one) keh_two_pos.

Lemma keh_half_pos : real_lt real_zero keh_half.
Proof.
  exact (real_inv_pos_pos (real_plus real_one real_one) keh_two_pos).
Qed.

Lemma keh_half_double : real_eq (real_plus keh_half keh_half) real_one.
Proof.
  apply (real_eq_trans
           (real_plus keh_half keh_half)
           (real_mult (real_plus real_one real_one) keh_half)
           real_one).
  - exact (keh_self_two keh_half).
  - exact (real_inv_pos_correct (real_plus real_one real_one) keh_two_pos).
Qed.

Lemma keh_half_share_pos : forall eps : Real,
  real_lt real_zero eps -> real_lt real_zero (real_mult keh_half eps).
Proof.
  intros eps Heps. exact (keh_split_pos keh_half eps keh_half_pos Heps).
Qed.

Lemma keh_half_share_reconst : forall eps : Real,
  real_eq (real_plus (real_mult keh_half eps) (real_mult keh_half eps)) eps.
Proof.
  intros eps. exact (keh_split_reconst keh_half eps keh_half_double).
Qed.

Corollary keh_kv_abs_triangle_list_eps : forall (X : Set) (f : X -> Real)
  (l : list X) (eps : Real),
  real_lt real_zero eps ->
  real_le (real_abs (real_list_sum X f l))
          (real_plus (real_list_sum X (fun x : X => real_abs (f x)) l) eps).
Proof.
  intros X f l. induction l as [| w rest IH]; intros eps Heps.
  - apply (real_le_trans
             (real_abs (real_list_sum X f (@nil X))) real_zero
             (real_plus real_zero eps)).
    + apply RealSetoid.real_eq_le. exact real_abs_zero_req.
    + apply real_le_from_lt_aux.
      apply (RealSetoid.real_lt_id_r real_zero eps (real_plus real_zero eps)
               (real_eq_sym _ _ (keh_plus_zero_l eps)) Heps).
  - cbn [real_list_sum].
    apply (keh_eps_half_amort (f w) (real_list_sum X f rest)
             (real_list_sum X (fun x : X => real_abs (f x)) rest)
             keh_half eps Heps keh_half_double keh_half_pos).
    + exact (real_abs_triangle_le_eps (f w) (real_list_sum X f rest)
               (real_mult keh_half eps) (keh_half_share_pos eps Heps)).
    + exact (IH (real_mult keh_half eps) (keh_half_share_pos eps Heps)).
Qed.

(* ---- second Qabs-family absolute-value triangle dependency module for the fifteen S10 call sites ---- *)

Corollary uaq2_s10_6282_band : forall xs ys : Q,
  QleT' (Qabs (xs + ys)) (Qabs xs + Qabs ys).
Proof.
  intros xs ys.

  apply Qle_to_QleT'. apply Qabs_triangle.
Qed.

Corollary uaq2_s10_7633_mid_err : forall x q : Q,
  QleT' (Qabs ((x - q) + q)) (Qabs (x - q) + Qabs q).
Proof. intros x q. apply uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_8224_inv_pt : forall a b c : Q,
  QleT' (Qabs ((a - c) + (c - b))) (Qabs (a - c) + Qabs (c - b)).
Proof.
  intros a b c.

  apply Qle_to_QleT'. apply Qabs_triangle.
Qed.

Corollary uaq2_s10_8485_root_cauchy : forall p m z : Q,
  QleT' (Qabs ((p - m) + (m - z))) (Qabs (p - m) + Qabs (m - z)).
Proof.
  intros p m z.

  apply Qle_to_QleT'. apply Qabs_triangle.
Qed.

Corollary uaq2_s10_10642_h4 : forall b1 b2 b3 b4 : Q,
  QleT' (Qabs (((b1 + b2) + b3) + b4)) (Qabs ((b1 + b2) + b3) + Qabs b4).
Proof.
  intros b1 b2 b3 b4.

  apply Qle_to_QleT'. apply Qabs_triangle.
Qed.

Corollary uaq2_s10_10643_h3 : forall b1 b2 b3 : Q,
  QleT' (Qabs ((b1 + b2) + b3)) (Qabs (b1 + b2) + Qabs b3).
Proof. intros b1 b2 b3. apply uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_10644_h2 : forall b1 b2 : Q,
  QleT' (Qabs (b1 + b2)) (Qabs b1 + Qabs b2).
Proof. exact uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_10852_bands : forall up r : Q,
  QleT' (Qabs (up + r)) (Qabs up + Qabs r).
Proof. exact uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_11009_d1d2 : forall d1 d2 : Q,
  QleT' (Qabs (d1 + d2)) (Qabs d1 + Qabs d2).
Proof. exact uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_11195_seq_plus : forall un vn : Q,
  QleT' (Qabs (un + vn)) (Qabs un + Qabs vn).
Proof. exact uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_11220_split : forall e1 e2 : Q,
  QleT' (Qabs (e1 + e2)) (Qabs e1 + Qabs e2).
Proof. exact uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_11938_outer : forall dc ds an : Q,
  QleT' (Qabs ((dc - ds) + an)) (Qabs (dc - ds) + Qabs an).
Proof.
  intros dc ds an.

  apply Qle_to_QleT'. apply Qabs_triangle.
Qed.

Corollary uaq2_s10_11944_inner : forall dc ds : Q,
  QleT' (Qabs (dc + Qopp ds)) (Qabs dc + Qabs (Qopp ds)).
Proof.
  intros dc ds.

  apply Qle_to_QleT'. apply Qabs_triangle.
Qed.

Corollary uaq2_s10_12138_seq_plus : forall un vn : Q,
  QleT' (Qabs (un + vn)) (Qabs un + Qabs vn).
Proof. exact uaq_abs_triangle_plus. Qed.

Corollary uaq2_s10_12168_split : forall e1 e2 : Q,
  QleT' (Qabs (e1 + e2)) (Qabs e1 + Qabs e2).
Proof. exact uaq_abs_triangle_plus. Qed.

(* ---- Q-layer floor-depth archimedean witnesses: unit fractions 1/(N+2)#1 approaching any positive rational ---- *)

Lemma qfd_arch_inv_core : forall u : Q, QltT 0 u ->
  QltT (1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2) # 1)) u.
Proof.
  intros u Hu.
  assert (Hzk : Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2)
                = Z.pos (Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1))).
  { rewrite uabS4b_pos_succ_Z. lia. }
  assert (Hstep : 1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2) # 1)
                  == (1#(Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1)))%Q).
  { rewrite Hzk. reflexivity. }
  apply (qltT_eq_compat_l
           (1#(Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1)))
           (1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2) # 1))
           u
           (qeq_imp_qeqT _ _ (Qeq_sym _ _ Hstep))).
  apply (qleT'_ltT_ltT
           (1#(Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1)))
           (1#(Pos.of_succ_nat (uabS4b_arch_N u)))
           u).
  - apply Qle_to_QleT'. apply uabS4b_null_mono. generalize (uabS4b_arch_N u) as n. intro n. apply le_S. induction n as [| n IHn]. + apply le_S. apply le_n. + apply le_n_S. exact IHn.
  - exact (uabS4b_null_lt u Hu).
Qed.

Corollary qfd_arch_inv_instT : forall u : Q, QltT 0 u ->
  sigT (fun N : nat => QltT (1 / (Z.of_nat (N + 2) # 1)) u).
Proof.
  intros u Hu.
  exists (Datatypes.S (uabS4b_arch_N u)).
  apply qfd_arch_inv_core.
  exact Hu.
Qed.

Corollary qfd_pi_margin_absT : forall u : Q, QltT 0 u ->
  QltT (Qabs (1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2) # 1))) u.
Proof.
  intros u Hu.
  assert (Hstep : QleT' (Qabs (1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2) # 1)))
                        (Qabs (1#(Pos.of_succ_nat (uabS4b_arch_N u))))).
  { apply Qle_to_QleT'.
    apply (Qle_trans _ (1#(Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1)))).
    - apply QleT'_to_Qle.
      apply qeq_le.
      apply qeq_imp_qeqT.
      apply (Qeq_trans _ (Qabs (1#(Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1))))).
      + apply Qabs_wd.
        assert (Hzk1 : 1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2) # 1)
                       == (1#(Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1)))%Q).
        { assert (Hzk : Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2)
                        = Z.pos (Pos.of_succ_nat (Datatypes.S (uabS4b_arch_N u) + 1))).
          { rewrite uabS4b_pos_succ_Z. lia. }
          rewrite Hzk. reflexivity. }
        exact Hzk1.
      + apply Qabs_pos. apply uabS4b_null_nonneg.
    - apply (Qle_trans _ (1#(Pos.of_succ_nat (uabS4b_arch_N u)))).
      + apply uabS4b_null_mono. generalize (uabS4b_arch_N u) as n. intro n. apply le_S. induction n as [| n IHn]. * apply le_S. apply le_n. * apply le_n_S. exact IHn.
      + apply QleT'_to_Qle.
        apply qeq_le.
        apply qeq_imp_qeqT.
        apply (Qeq_sym (Qabs (1#(Pos.of_succ_nat (uabS4b_arch_N u))))
                       (1#(Pos.of_succ_nat (uabS4b_arch_N u)))).
        apply Qabs_pos. apply uabS4b_null_nonneg. }
  apply (qleT'_ltT_ltT
           (Qabs (1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N u) + 2) # 1)))
           (Qabs (1#(Pos.of_succ_nat (uabS4b_arch_N u))))
           u).
  - exact Hstep.
  - exact (uaq_qfloor_abs_margin u Hu).
Qed.

Corollary qfd_pi_four_marginT : forall eps : Q, QltT 0 eps ->
  QltT (lp_four * (1 / (Z.of_nat (Datatypes.S (uabS4b_arch_N (eps / lp_four)) + 2) # 1))) eps.
Proof.
  intros eps Hep.
  assert (Hq4 : QltT 0 (eps / lp_four)).
  { apply Qlt_to_QltT. unfold Qdiv.
    apply (Qmult_lt_0_compat eps (Qinv lp_four)).
    - apply QltT_to_Qlt. exact Hep.
    - apply Qinv_lt_0_compat. apply QltT_to_Qlt. exact sc_lp_four_pos. }
  apply (sc_lp_four_arch_lt eps (Datatypes.S (uabS4b_arch_N (eps / lp_four)))).
  - exact (QltT_to_Qlt _ _ Hep).
  - apply QltT_to_Qlt. apply (qfd_arch_inv_core (eps / lp_four) Hq4).
Qed.

(* ---- completeness of the harmonic-type sequence with limit zero: nontrivial concrete input instance for the real_lim face ---- *)

Definition ucl_harm (n : nat) : Q := (1 / (Z.of_nat (n + 2) # 1))%Q.

Definition ucl_harm_seq : nat -> Real := fun n => real_const (ucl_harm n).

Lemma ucl_harm_pos : forall n : nat, Qlt 0 (ucl_harm n).
Proof. intro n. exact (QltT_to_Qlt _ _ (q_arch_inv_pos n)). Qed.

Lemma ucl_harm_mono : forall n m : nat, (n <= m)%nat -> Qle (ucl_harm m) (ucl_harm n).
Proof.
  intros n m Hle.
  destruct (Nat.eq_dec n m) as [Heq | Hne].
  - subst. apply Qle_refl.
  - assert (Hlt : (n < m)%nat) by lia.
    apply Qlt_le_weak.
    setoid_replace (ucl_harm m) with (/ (Z.of_nat (m + 2) # 1))
      by (unfold ucl_harm, Qdiv; apply Qmult_1_l).
    setoid_replace (ucl_harm n) with (/ (Z.of_nat (n + 2) # 1))
      by (unfold ucl_harm, Qdiv; apply Qmult_1_l).
    assert (HposN : Qlt 0 (Z.of_nat (n + 2) # 1)) by (unfold Qlt; simpl; lia).
    assert (HposM : Qlt 0 (Z.of_nat (m + 2) # 1)) by (unfold Qlt; simpl; lia).
    apply (proj1 (Qinv_lt_contravar (Z.of_nat (n + 2) # 1) (Z.of_nat (m + 2) # 1)
                  HposN HposM)).
    unfold Qlt. simpl. lia.
Qed.

Lemma ucl_harm_tail_lt : forall (eps : Q) (N n : nat),
  (N <= n)%nat -> Qlt (ucl_harm N) eps -> Qlt (ucl_harm n) eps.
Proof.
  intros eps N n Hn Hlt.
  apply (Qle_lt_trans (ucl_harm n) (ucl_harm N) eps).
  - apply ucl_harm_mono. exact Hn.
  - exact Hlt.
Qed.

Lemma ucl_harm_diff_abs_lt : forall (a b e : Q),
  Qlt 0 e -> Qle 0 a -> Qle 0 b -> Qlt a e -> Qlt b e -> Qlt (Qabs (a - b)) e.
Proof.
  intros a b e He Hap Hbp Hae Hbe.
  apply QltT_to_Qlt.
  apply (q_abs_lt_two_sided (a - b) e (Qlt_to_QltT _ _ He)).
  - 
    assert (H1 : Qlt (- e) (- b)) by (apply Qopp_lt_compat; exact Hbe).
    assert (H2 : Qle ((- b) + 0) ((- b) + a)).
    { apply (Qplus_le_compat (- b) (- b) 0 a).
      - apply Qle_refl.
      - exact Hap. }
    setoid_replace ((- b) + 0) with (- b) in H2 by ring.
    setoid_replace ((- b) + a) with (a - b) in H2 by ring.
    exact (Qlt_to_QltT _ _ (Qlt_le_trans (- e) (- b) (a - b) H1 H2)).
  - 
    assert (H3 : Qle ((- b) + 0) ((- b) + b)).
    { apply (Qplus_le_compat (- b) (- b) 0 b).
      - apply Qle_refl.
      - exact Hbp. }
    setoid_replace ((- b) + 0) with (- b) in H3 by ring.
    setoid_replace ((- b) + b) with 0 in H3 by ring.
    assert (H4 : Qle (a + (- b)) (a + 0)).
    { apply (Qplus_le_compat a a (- b) 0).
      - apply Qle_refl.
      - exact H3. }
    setoid_replace (a + (- b)) with (a - b) in H4 by ring.
    setoid_replace (a + 0) with a in H4 by ring.
    exact (Qlt_to_QltT _ _ (Qle_lt_trans (a - b) a e H4 Hae)).
Qed.

Corollary ucl_harm_cauchy :
  forall eps : Q, QltT 0 eps ->
    sigT (fun N : nat => forall m n : nat,
      (N <= m)%nat -> (N <= n)%nat ->
      And (real_lt (real_plus (ucl_harm_seq m) (real_opp (ucl_harm_seq n))) (real_const eps))
          (real_lt (real_plus (ucl_harm_seq n) (real_opp (ucl_harm_seq m))) (real_const eps))).
Proof.
  intros eps Heps.
  assert (Heps2 : QltT 0 (eps / 2)%Q).
  { apply Qlt_to_QltT. apply Qlt_shift_div_l.
    - reflexivity.
    - simpl. apply QltT_to_Qlt. exact Heps. }
  assert (Hepsq : Qlt 0 eps) by (apply QltT_to_Qlt; exact Heps).
  assert (Heps2q : Qlt 0 (eps / 2)) by (apply QltT_to_Qlt; exact Heps2).
  destruct (q_arch_inv (eps / 2)%Q Heps2) as [N0 HN0].
  exists N0.
  intros m n Hm Hn.
  assert (Hmb : Qlt (ucl_harm m) (eps / 2)%Q)
    by (apply (ucl_harm_tail_lt (eps / 2)%Q N0 m Hm (QltT_to_Qlt _ _ HN0))).
  assert (Hnb : Qlt (ucl_harm n) (eps / 2)%Q)
    by (apply (ucl_harm_tail_lt (eps / 2)%Q N0 n Hn (QltT_to_Qlt _ _ HN0))).
  assert (Hmpos : Qle 0 (ucl_harm m)) by (apply Qlt_le_weak; apply ucl_harm_pos).
  assert (Hnpos : Qle 0 (ucl_harm n)) by (apply Qlt_le_weak; apply ucl_harm_pos).
  assert (Habs : Qlt (Qabs (ucl_harm m - ucl_harm n)) (eps / 2)%Q)
    by (apply (ucl_harm_diff_abs_lt (ucl_harm m) (ucl_harm n) (eps / 2)%Q
               Heps2q Hmpos Hnpos Hmb Hnb)).
  assert (Habs2 : Qlt (Qabs (ucl_harm n - ucl_harm m)) (eps / 2)%Q)
    by (apply (ucl_harm_diff_abs_lt (ucl_harm n) (ucl_harm m) (eps / 2)%Q
               Heps2q Hnpos Hmpos Hnb Hmb)).
  split.
  - 
    exists (eps / 2)%Q. split.
    + exact Heps2.
    + exists O. intros k Hk.
      change (projT1 (real_plus (ucl_harm_seq m) (real_opp (ucl_harm_seq n))) k)
        with (ucl_harm m - ucl_harm n)%Q.
      change (projT1 (real_const eps) k) with eps.
      apply Qlt_to_QltT.
      setoid_replace (eps - (ucl_harm m - ucl_harm n))
        with ((ucl_harm n - ucl_harm m) + eps) by ring.
      exact (QltT_to_Qlt _ _
           (q_bound_eps_half (ucl_harm n - ucl_harm m) eps Heps
              (Qlt_to_QltT _ _ Habs2))).
  - 
    exists (eps / 2)%Q. split.
    + exact Heps2.
    + exists O. intros k Hk.
      change (projT1 (real_plus (ucl_harm_seq n) (real_opp (ucl_harm_seq m))) k)
        with (ucl_harm n - ucl_harm m)%Q.
      change (projT1 (real_const eps) k) with eps.
      apply Qlt_to_QltT.
      setoid_replace (eps - (ucl_harm n - ucl_harm m))
        with ((ucl_harm m - ucl_harm n) + eps) by ring.
      exact (QltT_to_Qlt _ _
           (q_bound_eps_half (ucl_harm m - ucl_harm n) eps Heps
              (Qlt_to_QltT _ _ Habs))).
Qed.

Corollary ucl_harm_complete :
  sigT (fun l : Real => real_lim ucl_harm_seq l).
Proof. exact (real_cauchy_complete ucl_harm_seq ucl_harm_cauchy). Qed.

Corollary ucl_harm_lim_zero : real_lim ucl_harm_seq (real_const 0).
Proof.
  intros eps Heps.
  assert (Heps2 : QltT 0 (eps / 2)%Q).
  { apply Qlt_to_QltT. apply Qlt_shift_div_l.
    - reflexivity.
    - simpl. apply QltT_to_Qlt. exact Heps. }
  assert (Hepsq : Qlt 0 eps) by (apply QltT_to_Qlt; exact Heps).
  assert (Heps2q : Qlt 0 (eps / 2)) by (apply QltT_to_Qlt; exact Heps2).
  destruct (q_arch_inv (eps / 2)%Q Heps2) as [N0 HN0].
  exists N0.
  intros n Hn.
  assert (Hnb : Qlt (ucl_harm n) (eps / 2)%Q)
    by (apply (ucl_harm_tail_lt (eps / 2)%Q N0 n Hn (QltT_to_Qlt _ _ HN0))).
  assert (Hnpos : Qle 0 (ucl_harm n)) by (apply Qlt_le_weak; apply ucl_harm_pos).
  assert (HabsC : Qlt (Qabs (ucl_harm n - 0)) (eps / 2)%Q)
    by (apply (ucl_harm_diff_abs_lt (ucl_harm n) 0 (eps / 2)%Q
               Heps2q Hnpos (Qle_refl 0) Hnb Heps2q)).
  assert (HabsC2 : Qlt (Qabs (0 - ucl_harm n)) (eps / 2)%Q)
    by (apply (ucl_harm_diff_abs_lt 0 (ucl_harm n) (eps / 2)%Q
               Heps2q (Qle_refl 0) Hnpos Heps2q Hnb)).
  split.
  - 
    exists (eps / 2)%Q. split.
    + exact Heps2.
    + exists O. intros k Hk.
      change (projT1 (ucl_harm_seq n) k) with (ucl_harm n).
      change (projT1 (real_plus (real_const 0) (real_const eps)) k) with (0 + eps)%Q.
      apply Qlt_to_QltT.
      setoid_replace ((0 + eps) - ucl_harm n) with ((0 - ucl_harm n) + eps) by ring.
      exact (QltT_to_Qlt _ _
           (q_bound_eps_half (0 - ucl_harm n) eps Heps
              (Qlt_to_QltT _ _ HabsC2))).
  - 
    exists (eps / 2)%Q. split.
    + exact Heps2.
    + exists O. intros k Hk.
      change (projT1 (ucl_harm_seq n) k) with (ucl_harm n).
      change (projT1 (real_plus (real_const 0) (real_opp (real_const eps))) k)
        with (0 + - eps)%Q.
      apply Qlt_to_QltT.
      setoid_replace (ucl_harm n - (0 + - eps))
        with ((ucl_harm n - 0) + eps) by ring.
      exact (QltT_to_Qlt _ _
           (q_bound_eps_half (ucl_harm n - 0) eps Heps
              (Qlt_to_QltT _ _ HabsC))).
Qed.

Corollary ucl_harm_limit_eq_zero :
  real_eq (projT1 ucl_harm_complete) (real_const 0).
Proof.
  exact (real_lim_unique ucl_harm_seq (projT1 ucl_harm_complete) (real_const 0)
         (projT2 ucl_harm_complete) ucl_harm_lim_zero).
Qed.

Print Assumptions sb0_arch_geom_degen.
Print Assumptions sb0_arch_geom_zero_merge.
Print Assumptions ucm_input_slot_zero.
Print Assumptions ucm_input_slot_const.
Print Assumptions ucm_sin_zero_cauchy.
Print Assumptions ucm_cos_zero_cauchy.
Print Assumptions keh_plus_zero_l.
Print Assumptions keh_one_mult_l.
Print Assumptions keh_distrib_r.
Print Assumptions keh_two_pos.
Print Assumptions keh_self_two.
Print Assumptions keh_split_reconst.
Print Assumptions keh_split_pos.
Print Assumptions keh_eps_half_amort.
Print Assumptions keh_half_pos.
Print Assumptions keh_half_double.
Print Assumptions keh_half_share_pos.
Print Assumptions keh_half_share_reconst.
Print Assumptions keh_kv_abs_triangle_list_eps.
Print Assumptions uaq2_s10_6282_band.
Print Assumptions uaq2_s10_7633_mid_err.
Print Assumptions uaq2_s10_8224_inv_pt.
Print Assumptions uaq2_s10_8485_root_cauchy.
Print Assumptions uaq2_s10_10642_h4.
Print Assumptions uaq2_s10_10643_h3.
Print Assumptions uaq2_s10_10644_h2.
Print Assumptions uaq2_s10_10852_bands.
Print Assumptions uaq2_s10_11009_d1d2.
Print Assumptions uaq2_s10_11195_seq_plus.
Print Assumptions uaq2_s10_11220_split.
Print Assumptions uaq2_s10_11938_outer.
Print Assumptions uaq2_s10_11944_inner.
Print Assumptions uaq2_s10_12138_seq_plus.
Print Assumptions uaq2_s10_12168_split.
Print Assumptions qfd_arch_inv_core.
Print Assumptions qfd_arch_inv_instT.
Print Assumptions qfd_pi_margin_absT.
Print Assumptions qfd_pi_four_marginT.
Print Assumptions ucl_harm_pos.
Print Assumptions ucl_harm_mono.
Print Assumptions ucl_harm_tail_lt.
Print Assumptions ucl_harm_diff_abs_lt.
Print Assumptions ucl_harm_cauchy.
Print Assumptions ucl_harm_complete.
Print Assumptions ucl_harm_lim_zero.
Print Assumptions ucl_harm_limit_eq_zero.
