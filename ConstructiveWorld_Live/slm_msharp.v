(* ===================================================================== *)
(* Module      : slm_msharp                                              *)
(* Mission.    : slack-selection mixing over the Real layer: the         *)
(*               budget-halving join of the geometric half and the       *)
(*               linear half (slm_pow_mult_nonneg, slm_rpow_tvpow,       *)
(*               slm_slack_select, slm_slack_select_le, slm_omd_lt_one,  *)
(*               slm_cf2_mixing_full, slm_cf2_le_of_full), plus tight    *)
(*               evaluation-count bounds for the monotone binary         *)
(*               selector (msharp_bsearch_c_le, msharp_sel_count,        *)
(*               msharp_bsearch_account, msharp_sel_scale).              *)
(* Source      : verbatim copy of ConstructiveWorld_Live/UpAblMetaEngine *)
(*               .v lines 3858-4087 and 5460-5629 (all fixes included;   *)
(*               byte-identical body; only the file ownership and one    *)
(*               sibling Require were added).                            *)
(* Dependencies. : S01_BaseRing through S15_TailFEPUp, then UpReqAlgebra, *)
(*               UpReqDist, UpReqSampling, UpTVDoeblin, UpReqIterGeomRate,*)
(*               UpReqConcFin2, UpReqMixingTime, UpReqMixLogB, plus the  *)
(*               sibling leaf UpAblMetaEngine_rap (mixb_mono).           *)
(* Constructivity. : axiom-free; all ten Print Assumptions faces print    *)
(*               "Closed under the global context". Cure declaration      *)
(*               (Dec 7 2026): same-form face re-grounding — file-head    *)
(*               notations bind lt/le/req to real_lt/real_le/real_eq,     *)
(*               statement text byte-preserved, extraction magic 22 -> 0. *)
(* Build.      : rocq c -native-compiler no -Q <Live-tree> "" wrapped in  *)
(*               the thermal guard; gate = rc 0 + PA Closed x10 + vo      *)
(*               magic 436f7121 000160bc + extraction probe Obj.magic     *)
(*               0/0.                                                     *)
(* Custodian   : leaf seat slm_msharp, leafification run 345,             *)
(*               Dec 7 2026.                                              *)
(* ===================================================================== *)

Require Import UpAblMetaEngine_rap.
(* ---- abstract slack combination theorem: budget halving joins the geometric half and the linear half ---- *)
From Stdlib Require Import List.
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
Require Import UpReqAlgebra.
Require Import UpReqDist.
Require Import UpReqSampling.
Require Import UpTVDoeblin.
Require Import UpReqIterGeomRate.
Require Import UpReqConcFin2.
Require Import UpReqMixingTime.
Import RealInterfaceEnhancedMod.

(* Face-carrier rebinding (same-form cure, Dec 7 2026): the interface
   module's class-projection families lt/le/req lower to the
   unrepresentable token in extraction, so statement faces typed by them
   forced an Obj.magic bridge at every extraction site. The fixed global
   instance binds those projections to exactly these concrete informative
   families, so the file-local notations below preserve every statement
   byte and every body typecheck under conversion. *)
Notation lt := real_lt.
Notation le := real_le.
Notation req := real_eq.

Lemma slm_pow_mult_nonneg : forall (kappa A : Real),
  le zero kappa -> le kappa one -> le zero A ->
  forall (n : nat), le zero (mult (req_r_pow kappa n) A).
Proof.
  intros kappa A Hk0 Hk1 HA n.
  induction n as [| m IH].
  - exact (le_id_r zero A (mult (req_r_pow kappa 0%nat) A)
             (req_sym _ _ (cf2_mult_one_l A)) HA).
  - assert (Hmid : le (mult kappa (mult (req_r_pow kappa m) A))
                      (mult (req_r_pow kappa m) A))
      by (exact (cf2_le_mult_one kappa (mult (req_r_pow kappa m) A) IH Hk1)).
    assert (Hz : le zero (mult kappa (mult (req_r_pow kappa m) A)))
      by (exact (le_id_l zero (mult zero (mult (req_r_pow kappa m) A))
                   (mult kappa (mult (req_r_pow kappa m) A))
                   (req_sym _ _
                      (req_trans (mult zero (mult (req_r_pow kappa m) A))
                                 (mult (mult (req_r_pow kappa m) A) zero)
                                 zero
                                 (mult_comm zero
                                    (mult (req_r_pow kappa m) A))
                                 (mult_zero (mult (req_r_pow kappa m) A))))
                   (le_mult_compat_weak zero kappa
                      (mult (req_r_pow kappa m) A) IH Hk0))).
    exact (le_id_r zero (mult kappa (mult (req_r_pow kappa m) A))
             (mult (mult kappa (req_r_pow kappa m)) A)
             (mult_assoc kappa (req_r_pow kappa m) A) Hz).
Defined.

Lemma slm_rpow_tvpow : forall (kappa : Real) (n : nat),
  req (req_r_pow kappa n) (tv_rpow kappa n).
Proof.
  intros kappa n.
  induction n as [| m IH].
  - exact (req_refl (tv_rpow kappa 0%nat)).
  - exact (req_mult_compat kappa kappa (req_r_pow kappa m)
             (tv_rpow kappa m) (req_refl kappa) IH).
Defined.

Theorem slm_slack_select : forall (rate : nat -> Real) (kappa A budget : Real),
  lt zero kappa -> lt kappa one ->
  le zero A -> lt zero budget ->
  (forall (n : nat) (eps : Real), lt zero eps ->
     le (rate n) (plus (mult (req_r_pow kappa n) A)
                       (mult (reqd_nat_to_R n) eps))) ->
  sigT (fun k : nat => lt (rate (Datatypes.S k)) budget).
Proof.
  intros rate kappa A budget Hk1 Hk2 HA Hbudget Hsl.
  assert (Hk0 : le zero kappa)
    by (exact (lt_le_iff zero kappa (inl Hk1))).
  assert (Hk2le : le kappa one)
    by (exact (lt_le_iff kappa one (inl Hk2))).
  assert (Hinv2pos : lt zero cf2_inv_two)
    by (exact (inv_pos_pos (plus one one) req_two_pos)).
  assert (HX0 : lt zero (mult cf2_inv_two budget))
    by (exact (mult_positive cf2_inv_two budget Hinv2pos Hbudget)).
  assert (HY0 : lt zero (mult cf2_inv_two (mult cf2_inv_two budget)))
    by (exact (mult_positive cf2_inv_two (mult cf2_inv_two budget)
                Hinv2pos HX0)).
  
  destruct (mix_k_select kappa A (mult cf2_inv_two budget) Hk1 Hk2 HA HX0)
    as [kg Hkg].
  
  assert (HkgI : lt (mult (req_r_pow kappa kg) A)
                    (mult cf2_inv_two budget)).
  { exact (req_lt_compat (mult (tv_rpow kappa kg) A)
             (mult (req_r_pow kappa kg) A)
             (mult cf2_inv_two budget) (mult cf2_inv_two budget)
             (req_mult_compat (tv_rpow kappa kg) (req_r_pow kappa kg) A A
                (req_sym _ _ (slm_rpow_tvpow kappa kg)) (req_refl A))
             (req_refl (mult cf2_inv_two budget))
             Hkg). }
  
  assert (Hshr : le (mult (req_r_pow kappa (Datatypes.S kg)) A)
                    (mult (req_r_pow kappa kg) A)).
  { exact (le_id_l (mult (mult kappa (req_r_pow kappa kg)) A)
             (mult kappa (mult (req_r_pow kappa kg) A))
             (mult (req_r_pow kappa kg) A)
             (req_sym _ _ (mult_assoc kappa (req_r_pow kappa kg) A))
             (cf2_le_mult_one kappa (mult (req_r_pow kappa kg) A)
                (slm_pow_mult_nonneg kappa A Hk0 Hk2le HA kg) Hk2le)). }
  assert (Hgeolt : lt (mult (req_r_pow kappa (Datatypes.S kg)) A)
                      (mult cf2_inv_two budget))
    by (exact (le_lt_trans _ _ _ Hshr HkgI)).
  
  assert (Heps : lt zero (mult (inv_pos (reqd_nat_to_R (Datatypes.S kg))
                                          (reqd_nat_to_R_pos kg))
                               (mult cf2_inv_two (mult cf2_inv_two budget))))
    by (exact (mult_positive (inv_pos (reqd_nat_to_R (Datatypes.S kg))
                                       (reqd_nat_to_R_pos kg))
                             (mult cf2_inv_two (mult cf2_inv_two budget))
                             (inv_pos_pos (reqd_nat_to_R (Datatypes.S kg))
                                          (reqd_nat_to_R_pos kg))
                             HY0)).
  assert (Hiter : le (rate (Datatypes.S kg))
                    (plus (mult (req_r_pow kappa (Datatypes.S kg)) A)
                          (mult cf2_inv_two (mult cf2_inv_two budget)))).
  { exact (le_id_r (rate (Datatypes.S kg))
             (plus (mult (req_r_pow kappa (Datatypes.S kg)) A)
                   (mult (reqd_nat_to_R (Datatypes.S kg))
                      (mult (inv_pos (reqd_nat_to_R (Datatypes.S kg))
                                     (reqd_nat_to_R_pos kg))
                            (mult cf2_inv_two (mult cf2_inv_two budget)))))
             (plus (mult (req_r_pow kappa (Datatypes.S kg)) A)
                   (mult cf2_inv_two (mult cf2_inv_two budget)))
             (req_plus_compat
                (mult (req_r_pow kappa (Datatypes.S kg)) A)
                (mult (req_r_pow kappa (Datatypes.S kg)) A)
                (mult (reqd_nat_to_R (Datatypes.S kg))
                   (mult (inv_pos (reqd_nat_to_R (Datatypes.S kg))
                                  (reqd_nat_to_R_pos kg))
                         (mult cf2_inv_two (mult cf2_inv_two budget))))
                (mult cf2_inv_two (mult cf2_inv_two budget))
                (req_refl (mult (req_r_pow kappa (Datatypes.S kg)) A))
                (cf2_inv_cancel (mult cf2_inv_two (mult cf2_inv_two budget))
                   kg))
             (Hsl (Datatypes.S kg) _ Heps)). }
  
  assert (HYX : lt (mult cf2_inv_two (mult cf2_inv_two budget))
                   (mult cf2_inv_two budget)).
  { exact (lt_id_r (mult cf2_inv_two (mult cf2_inv_two budget))
             (mult one (mult cf2_inv_two budget))
             (mult cf2_inv_two budget)
             (cf2_mult_one_l (mult cf2_inv_two budget))
             (lt_mult_compat cf2_inv_two one (mult cf2_inv_two budget)
                HX0 cf2_inv2_lt_one)). }
  assert (Hcomb : lt (plus (mult (req_r_pow kappa (Datatypes.S kg)) A)
                           (mult cf2_inv_two (mult cf2_inv_two budget)))
                     (plus (mult cf2_inv_two budget)
                           (mult cf2_inv_two budget))).
  { exact (cf2_lt_plus_compat_lt_le
             (mult (req_r_pow kappa (Datatypes.S kg)) A)
             (mult cf2_inv_two budget)
             (mult cf2_inv_two (mult cf2_inv_two budget))
             (mult cf2_inv_two budget)
             Hgeolt (lt_le_iff (mult cf2_inv_two (mult cf2_inv_two budget))
                        (mult cf2_inv_two budget) (inl HYX))). }
  exact (existT (fun k : nat => lt (rate (Datatypes.S k)) budget)
           kg
           (le_lt_trans (rate (Datatypes.S kg))
              (plus (mult (req_r_pow kappa (Datatypes.S kg)) A)
                    (mult cf2_inv_two (mult cf2_inv_two budget)))
              budget Hiter
              (lt_id_r (plus (mult (req_r_pow kappa (Datatypes.S kg)) A)
                             (mult cf2_inv_two (mult cf2_inv_two budget)))
                       (plus (mult cf2_inv_two budget)
                             (mult cf2_inv_two budget))
                       budget (cf2_two_inv_budget budget) Hcomb))).
Defined.

Corollary slm_slack_select_le :
  forall (rate : nat -> Real) (kappa A budget : Real),
  lt zero kappa -> lt kappa one ->
  le zero A -> lt zero budget ->
  (forall (n : nat) (eps : Real), lt zero eps ->
     le (rate n) (plus (mult (req_r_pow kappa n) A)
                       (mult (reqd_nat_to_R n) eps))) ->
  sigT (fun k : nat => le (rate (Datatypes.S k)) budget).
Proof.
  intros rate kappa A budget Hk1 Hk2 HA Hbudget Hsl.
  destruct (slm_slack_select rate kappa A budget Hk1 Hk2 HA Hbudget Hsl)
    as [k Hk].
  exact (existT (fun k : nat => le (rate (Datatypes.S k)) budget) k
           (lt_le_iff (rate (Datatypes.S k)) budget (inl Hk))).
Defined.

Lemma slm_omd_lt_one : lt cf2_omd one.
Proof.
  exact (lt_id_r cf2_omd (plus cf2_omd cf2_delta_star) one           (req_trans (plus cf2_omd cf2_delta_star)                      (plus cf2_delta_star cf2_omd) one                      (plus_comm cf2_omd cf2_delta_star)                      cf2_aux_ds_omd)           (igr_lt_plus_r cf2_omd cf2_delta_star cf2_ds_pos)).
Defined.

Theorem slm_cf2_mixing_full : forall budget : Real,
  lt zero budget ->
  sigT (fun k : nat =>
        lt (cf2_tv (cf2_titer k cf2_mu0) (cf2_titer k cf2_nu0)) budget).
Proof.
  intros budget Hbudget.
  destruct (slm_slack_select
              (fun n : nat => cf2_tv (cf2_titer n cf2_mu0)
                                     (cf2_titer n cf2_nu0))
              cf2_omd (cf2_tv cf2_mu0 cf2_nu0) budget
              cf2_omd_pos slm_omd_lt_one cf2_tv_nonneg Hbudget
              cf2_tv_iter_mu0) as [k Hk].
  exact (existT (fun k : nat =>
            lt (cf2_tv (cf2_titer k cf2_mu0) (cf2_titer k cf2_nu0)) budget)
           (Datatypes.S k) Hk).
Defined.

Corollary slm_cf2_le_of_full : forall (budget : Real) (k0 : nat),
  lt zero budget ->
  le (mult (req_r_pow cf2_omd k0) (cf2_tv cf2_mu0 cf2_nu0))
     (mult cf2_inv_two budget) ->
  sigT (fun k : nat =>
        lt (cf2_tv (cf2_titer k cf2_mu0) (cf2_titer k cf2_nu0)) budget).
Proof.
  intros budget k0 Hbudget Hgeo.
  exact (slm_cf2_mixing_full budget Hbudget).
Defined.

Print Assumptions slm_pow_mult_nonneg.
Print Assumptions slm_slack_select.
Print Assumptions slm_slack_select_le.
Print Assumptions slm_omd_lt_one.
Print Assumptions slm_cf2_mixing_full.
Print Assumptions slm_cf2_le_of_full.
(* ---- tight evaluation-count bounds for mixb_bsearch/mixb_sel and the tight scale theorem ---- *)
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
Require Import UpReqMixLogB.

Lemma msharp_bsearch_c_le : forall (test : nat -> bool) (f lo hi : nat),
  (snd (mixb_bsearch test f lo hi) <= f)%nat.
Proof.
  intros test f. induction f as [| f IH]; intros lo hi.
  - cbn [mixb_bsearch fst snd]. lia.
  - cbn [mixb_bsearch]. destruct (Nat.ltb lo (Nat.div2 (lo + hi)%nat)).
    + destruct (test (Nat.div2 (lo + hi)%nat)).
      * cbv zeta. cbn [fst snd].
        specialize (IH lo (Nat.div2 (lo + hi)%nat)). cbn [fst snd] in IH. lia.
      * cbv zeta. cbn [fst snd].
        specialize (IH (Nat.div2 (lo + hi)%nat) hi). cbn [fst snd] in IH. lia.
    + cbn [fst snd]. lia.
Qed.

Theorem msharp_sel_count : forall (test : nat -> bool) (f1 f2 : nat),
  (snd (mixb_sel test f1 f2) <= (f1 + f2))%nat.
Proof.
  intros test f1 f2.
  destruct (mixb_gallop test f1 0%nat 1%nat) as [[l h] c1] eqn:Eg.
  destruct (mixb_bsearch test f2 l h) as [r c2] eqn:Eb.
  pose proof (mixb_gallop_c_le test f1 0%nat 1%nat) as H1.
  rewrite Eg in H1. cbn [fst snd] in H1.
  pose proof (msharp_bsearch_c_le test f2 l h) as H2.
  rewrite Eb in H2. cbn [fst snd] in H2.
  assert (Hs : mixb_sel test f1 f2 = (r, (c1 + c2)%nat))
    by exact (mixb_sel_eq test f1 f2 l h c1 r c2 Eg Eb).
  rewrite Hs. cbn [snd]. lia.
Qed.

Lemma msharp_bsearch_account : forall (test : nat -> bool) (f k lo hi r c : nat),
  mixb_mono test -> (lo < hi)%nat -> test lo = false -> test hi = true ->
  test k = true -> (forall j : nat, (j < k)%nat -> test j = false) ->
  (hi - lo <= 2 ^ f)%nat ->
  mixb_bsearch test f lo hi = (r, c) ->
  (r = k /\ c <= f)%nat.
Proof.
  intros test f. induction f as [| f IH]; intros k lo hi r c
    Hmono Hlt Hlo Hhi Htk Hmin Hw Heq.
  - assert (Hklo : (lo < k)%nat).
    { destruct (Nat.le_gt_cases k lo) as [Hc | Hc].
      - exfalso. rewrite (Hmono k lo Hc Htk) in Hlo. discriminate Hlo.
      - exact Hc. }
    assert (Hkhi : (k <= hi)%nat).
    { destruct (Nat.le_gt_cases k hi) as [Hc | Hc].
      - exact Hc.
      - exfalso. rewrite (Hmin hi Hc) in Hhi. discriminate Hhi. }
    cbn [Nat.pow] in Hw. cbn [mixb_bsearch] in Heq.
    injection Heq; intros; subst.
    split; [lia | lia].
  - assert (Hklo : (lo < k)%nat).
    { destruct (Nat.le_gt_cases k lo) as [Hc | Hc].
      - exfalso. rewrite (Hmono k lo Hc Htk) in Hlo. discriminate Hlo.
      - exact Hc. }
    assert (Hkhi : (k <= hi)%nat).
    { destruct (Nat.le_gt_cases k hi) as [Hc | Hc].
      - exact Hc.
      - exfalso. rewrite (Hmin hi Hc) in Hhi. discriminate Hhi. }
    assert (H2 : (2 <> 0)%nat) by lia.
    pose proof (Nat.div_mod (lo + hi)%nat 2%nat H2) as Hdm.
    pose proof (Nat.mod_upper_bound (lo + hi)%nat 2%nat H2) as Hm.
    rewrite mixb_bsearch_S in Heq.
    destruct (Nat.ltb lo (Nat.div2 (lo + hi)%nat)) eqn:Eltb.
    + assert (Hmidlo : (lo < Nat.div2 (lo + hi)%nat)%nat)
        by (apply Nat.ltb_lt; exact Eltb).
      assert (Hmidhi : (Nat.div2 (lo + hi)%nat < hi)%nat).
      { rewrite Nat.div2_div. lia. }
      assert (Hwd : (hi - lo <= 2 * 2 ^ f)%nat).
      { replace (2 ^ Datatypes.S f)%nat with (2 * 2 ^ f)%nat in Hw
          by (cbn [Nat.pow]; lia).
        lia. }
      destruct (test (Nat.div2 (lo + hi)%nat)) eqn:Emid.
      * assert (Hkmid : (k <= Nat.div2 (lo + hi)%nat)%nat).
        { destruct (Nat.le_gt_cases k (Nat.div2 (lo + hi)%nat)) as [Hc | Hc].
          - exact Hc.
          - exfalso. rewrite (Hmin (Nat.div2 (lo + hi)%nat) Hc) in Emid.
            discriminate Emid. }
        assert (Hw2 : (Nat.div2 (lo + hi)%nat - lo <= 2 ^ f)%nat).
        { assert (Hsh : (Nat.div2 (lo + hi)%nat = lo + Nat.div2 (hi - lo)%nat)%nat).
          { replace (lo + hi)%nat with (2 * lo + (hi - lo))%nat by lia.
            apply mixb_div2_shift. }
          rewrite Hsh.
          replace (lo + Nat.div2 (hi - lo) - lo)%nat
            with (Nat.div2 (hi - lo))%nat by lia.
          apply mixb_div2_le. exact Hwd. }
        destruct (mixb_bsearch test f lo (Nat.div2 (lo + hi)%nat))
          as [r1 c1] eqn:E1.
        cbv zeta in Heq. cbn [fst snd] in Heq.
        injection Heq as Eqr Eqc.
        destruct (IH k lo (Nat.div2 (lo + hi)%nat) r1 c1
                    Hmono Hmidlo Hlo Emid Htk Hmin Hw2 E1) as [Hr1 Hc1].
        rewrite <- Eqr, <- Eqc.
        split; [exact Hr1 | lia].
      * assert (Hmidk : (Nat.div2 (lo + hi)%nat < k)%nat).
        { destruct (Nat.le_gt_cases k (Nat.div2 (lo + hi)%nat)) as [Hc | Hc].
          - exfalso. rewrite (Hmono k (Nat.div2 (lo + hi)%nat) Hc Htk) in Emid.
            discriminate Emid.
          - exact Hc. }
        assert (Hw2 : (hi - Nat.div2 (lo + hi)%nat <= 2 ^ f)%nat).
        { assert (Hsh : (Nat.div2 (lo + hi)%nat = lo + Nat.div2 (hi - lo)%nat)%nat).
          { replace (lo + hi)%nat with (2 * lo + (hi - lo))%nat by lia.
            apply mixb_div2_shift. }
          rewrite Hsh.
          replace (hi - (lo + Nat.div2 (hi - lo)))%nat
            with ((hi - lo) - Nat.div2 (hi - lo))%nat by lia.
          apply mixb_div2_split. exact Hwd. }
        destruct (mixb_bsearch test f (Nat.div2 (lo + hi)%nat) hi)
          as [r2 c2] eqn:E2.
        cbv zeta in Heq. cbn [fst snd] in Heq.
        injection Heq as Eqr Eqc.
        destruct (IH k (Nat.div2 (lo + hi)%nat) hi r2 c2
                    Hmono Hmidhi Emid Hhi Htk Hmin Hw2 E2) as [Hr2 Hc2].
        rewrite <- Eqr, <- Eqc.
        split; [exact Hr2 | lia].
    + assert (Hmle : (Nat.div2 (lo + hi)%nat <= lo)%nat)
        by (apply Nat.ltb_ge; exact Eltb).
      rewrite Nat.div2_div in Hmle.
      assert (Hheq : (hi = lo + 1)%nat) by lia.
      cbn [fst snd] in Heq. injection Heq; intros; subst.
      split; [lia | lia].
Qed.

Theorem msharp_sel_scale : forall (test : nat -> bool) (K k r c : nat),
  mixb_mono test -> test 0%nat = false ->
  test k = true -> (forall j : nat, (j < k)%nat -> test j = false) ->
  (1 <= k -> k <= K -> 2 <= K ->
  mixb_sel test (Datatypes.S (Datatypes.S (Nat.log2 K)))
           (Datatypes.S (Datatypes.S (Nat.log2 K))) = (r, c) ->
  r = k /\ c <= 2 * (Nat.log2 K) + 4)%nat.
Proof.
  intros test K k r c Hmono H0 Htk Hmin Hk1 HkK HK2 Hsel.
  pose proof (Nat.log2_spec K) as Hspec.
  assert (HK0 : (0 < K)%nat) by lia.
  specialize (Hspec HK0).
  assert (Hlt01 : (0 < 1)%nat) by exact (Nat.lt_0_succ 0).
  destruct (mixb_gallop test (Datatypes.S (Datatypes.S (Nat.log2 K))) 0%nat 1%nat)
    as [[l h] c1] eqn:Eg.
  destruct (mixb_bsearch test (Datatypes.S (Datatypes.S (Nat.log2 K))) l h)
    as [r2 c2] eqn:Eb.
  assert (Hselc : mixb_sel test (Datatypes.S (Datatypes.S (Nat.log2 K)))
                    (Datatypes.S (Datatypes.S (Nat.log2 K))) = (r2, (c1 + c2)%nat))
    by exact (mixb_sel_eq test (Datatypes.S (Datatypes.S (Nat.log2 K)))
                (Datatypes.S (Datatypes.S (Nat.log2 K))) l h c1 r2 c2 Eg Eb).
  rewrite Hselc in Hsel. injection Hsel; intros; subst.
  assert (Hreach : (k <= 1 + (1 - 0) * 2 ^ (Datatypes.S (Nat.log2 K)))%nat).
  { replace (2 ^ Datatypes.S (Nat.log2 K))%nat
      with (2 * 2 ^ Nat.log2 K)%nat by (cbn [Nat.pow]; lia).
    destruct Hspec as [_ Hup]. cbn [Nat.pow] in Hup. lia. }
  pose proof (mixb_gallop_account test (Datatypes.S (Nat.log2 K)) k 0%nat 1%nat
                l h c1 Hmono Hlt01 H0 Htk Hmin Hreach Eg) as Hgl.
  destruct Hgl as [Hgl1 [Hgl2 [Hgl3 Hgl4]]].
  pose proof (mixb_gallop_width_le test (Datatypes.S (Nat.log2 K)) 0%nat 1%nat
                l h c1 Hlt01 Eg) as Hwd.
  replace (1 - 0)%nat with 1%nat in Hwd by lia.
  replace (2 ^ Datatypes.S (Datatypes.S (Nat.log2 K)) * 1)%nat
    with (2 ^ Datatypes.S (Datatypes.S (Nat.log2 K)))%nat in Hwd by lia.
  pose proof (msharp_bsearch_account test (Datatypes.S (Datatypes.S (Nat.log2 K)))
                k l h r c2 Hmono Hgl1 Hgl3 Hgl2 Htk Hmin Hwd Eb) as Hbs.
  destruct Hbs as [Hbs1 Hbs2].
  split; [exact Hbs1 | lia].
Qed.

Print Assumptions msharp_bsearch_c_le.
Print Assumptions msharp_sel_count.
Print Assumptions msharp_bsearch_account.
Print Assumptions msharp_sel_scale.
