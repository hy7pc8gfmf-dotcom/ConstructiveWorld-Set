(* ===================================================================== *)
(* Module   : abl_redischarge_kv_bool2                                    *)
(* Mission. Zero-argument closed-form discharge of the KV drift          *)
(*            saturation bounds at the minimal two-state world: Tok :=   *)
(*            bool, states := [true; false], constant symmetric kernel   *)
(*            K(s,s') := 1/2 (row-stochastic by constant sum plus        *)
(*            inverse absorption), always-true keep mask, delta := 1,    *)
(*            c := 0 (row error tv_row == 0: splitting, kept-branch      *)
(*            scaling, tail zero, doubled-tail absorption; minorization  *)
(*            by the one-mult and inverse-transport bridges).            *)
(*            Corollaries kvs_drift_sat_bool2 and its tvL twin           *)
(*            kvs_drift_sat_tv_bool2 follow by hard instantiation.       *)
(* Dependencies. S01_BaseRing (Id/And/Not/InT Set faces);                *)
(*            S02_CauchyComplete (real_eq/real_lt/real_le algebra);      *)
(*            S03_QExp (real_inv_pos_pos/correct); S07_RealSetoidExpLog  *)
(*            (real_inv_pos_ext, real_lt_zero_one, RealSetoid bridges);  *)
(*            S08_RealMainlineDPO (real_list_sum/real_of_nat);           *)
(*            S12_B5RecycleSF (real_minus_r); UpKVDrift_P2 (kernel row,  *)
(*            tv_row, tvL face); abl_kv_sat_drift (kvs_drift_sat/_tv).   *)
(* References. abl_kv_sat_drift (two-branch Doeblin saturation bound);   *)
(*            UpKVDrift_P2 kv_tvrow_split/kv_gsum_scaled/kv_scaledZ_tail.*)
(* Constructivity. All statement faces Set-carried: Real is sigT over    *)
(*            Qseq; predicates are the QltT-faced real_eq/real_lt/       *)
(*            real_le valued in Set; sigT faces embed Id/InT/And only    *)
(*            (no Qlt-in-sigT, no Prop component). All proofs close      *)
(*            Defined-transparent (no pure Prop bridge face here, hence  *)
(*            no opaque close); constructive, zero axioms, zero admits.  *)
(* Build. rocq c -native-compiler no -q -Q <Set world root> ""          *)
(*            abl_redischarge_kv_bool2.v (this directory as workdir).    *)
(* ===================================================================== *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S12_B5RecycleSF.
Require Import UpKVDrift_P2.
Require Import abl_kv_sat_drift.

(* ---------- 0. Minimal world data: two bool states, constant symmetric kernel ---------- *)

Definition bp_states : list bool := (true :: false :: nil).

(* Nonemptiness carried by the Set-encoded Not (A -> Empty_set); the
   cons-versus-nil index clash closes on the empty constructor branch. *)
Definition bp_states_ne : Not (Id bp_states nil).
Proof.
  intros H. inversion H.
Defined.

(* The explicit constant symmetric kernel: K(s,s') := 1/2; symmetry is
   trivial for a constant kernel. *)
Definition bp_half : Real :=
  real_inv_pos (real_of_nat 2) (kv_ofnat_S_pos 1).

Definition bp_K : bool -> bool -> Real := fun _ _ => bp_half.

(* The always-true keep mask and its nonemptiness contract, carried by
   sigT + And + Id + InT with both components built explicitly. *)
Definition bp_keep : bool -> bool := fun _ => true.

Definition bp_keep_nonempty :
  {s : bool & And (Id (bp_keep s) true) (InT s bp_states)} :=
  existT _ true (pair id_refl (@InT_here bool true (false :: nil))).

(* ---------- 1. Kernel row certificate: the row sum of K equals 1 ---------- *)

Lemma bp_Krow : forall s : bool,
  real_eq (real_list_sum bool (fun s' : bool => bp_K s s') bp_states) real_one.
Proof.
  intro s.
  apply (real_eq_trans
           (real_list_sum bool (fun s' : bool => bp_K s s') bp_states)
           (real_mult (real_of_nat (length bp_states)) bp_half)
           real_one).
  - exact (kv_sum_const_list bool bp_half bp_states).
  - exact (real_inv_pos_correct (real_of_nat 2) (kv_ofnat_S_pos 1)).
Defined.

Lemma bp_Kpos : forall s s' : bool, real_lt real_zero (bp_K s s').
Proof.
  intros s s'.
  exact (real_inv_pos_pos (real_of_nat 2) (kv_ofnat_S_pos 1)).
Defined.

(* ---------- 2. delta := 1 certificate and the pointwise minorization ---------- *)

Definition bp_delta : Real := real_one.

Lemma bp_delta_pos : real_lt real_zero bp_delta.
Proof. exact real_lt_zero_one. Defined.

Lemma bp_delta_le : real_le bp_delta real_one.
Proof. exact (real_le_refl real_one). Defined.

Lemma bp_delta_minor : forall s s' : bool,
  real_le
    (real_mult bp_delta
       (kvs_UU bool bp_states bp_states_ne bp_K bp_Krow bp_keep
          bp_keep_nonempty s'))
    (bp_K s s').
Proof.
  intros s s'.
  apply (real_le_trans
           (real_mult real_one
              (kvs_UU bool bp_states bp_states_ne bp_K bp_Krow bp_keep
                 bp_keep_nonempty s'))
           (kvs_UU bool bp_states bp_states_ne bp_K bp_Krow bp_keep
              bp_keep_nonempty s')
           (bp_K s s')).
  - apply (RealSetoid.real_eq_le _ _ (kv_one_mult_l
             (kvs_UU bool bp_states bp_states_ne bp_K bp_Krow bp_keep
                bp_keep_nonempty s'))).
  - (* kvs_UU s' == 1/2: transport along real_inv_pos_ext between the two
       positivity certificates of the same base real_of_nat 2 (the length
       of bp_states reduces to 2). *)
    apply (RealSetoid.real_eq_le _ _ (real_inv_pos_ext
             (real_of_nat 2) (real_of_nat 2)
             (kv_N_pos bool bp_states bp_states_ne bp_K bp_Krow bp_keep
                bp_keep_nonempty)
             (kv_ofnat_S_pos 1)
             (real_eq_refl (real_of_nat 2)))).
Defined.

(* ---------- 3. c := 0 certificate: the per-row error tv_row == 0 ---------- *)

Definition bp_c : Real := real_zero.

(* Tail sum zero: with the mask always true, tail_row s is a sum of zeros,
   that is 2 * 0 == 0 by the constant-sum and multiply-by-zero bridges. *)
Lemma bp_tail_zero : forall s : bool,
  real_eq
    (tail_row bool bp_states bp_K bp_keep s)
    real_zero.
Proof.
  intro s. unfold tail_row.
  apply (real_eq_trans
           (real_list_sum bool
              (fun s' : bool =>
                 if bp_keep s' then real_zero else bp_K s s')
              bp_states)
           (real_mult (real_of_nat 2) real_zero)
           real_zero).
  - exact (kv_sum_const_list bool real_zero bp_states).
  - exact (real_mult_zero (real_of_nat 2)).
Defined.

(* tv_row == 0: the splitting bridge kv_tvrow_split, then both the kept
   branch and the dropped branch collapse onto the tail row (kv_gsum_scaled
   followed by kv_scaledZ_tail), and the doubled tail row is absorbed by
   tail_row + tail_row == 0 + 0 == 0. *)
Lemma bp_tvrow_zero : forall s : bool,
  real_eq
    (tv_row bool bp_states bp_K bp_Kpos bp_keep bp_keep_nonempty s)
    real_zero.
Proof.
  intro s.
  eapply real_eq_trans.
  - exact (kv_tvrow_split bool bp_states bp_K bp_Krow bp_Kpos bp_keep
             bp_keep_nonempty s).
  - eapply real_eq_trans.
    + apply (RealSetoid.real_eq_plus_compat
               (real_list_sum bool
                  (fun w : bool =>
                     if bp_keep w
                     then real_minus_r
                            (K_ev bool bp_states bp_K bp_Kpos bp_keep
                               bp_keep_nonempty s w)
                            (bp_K s w)
                     else real_zero)
                  bp_states)
               (tail_row bool bp_states bp_K bp_keep s)
               (tail_row bool bp_states bp_K bp_keep s)
               (tail_row bool bp_states bp_K bp_keep s)).
      * eapply real_eq_trans.
        -- exact (kv_gsum_scaled bool bp_states bp_K bp_Kpos bp_keep
                    bp_keep_nonempty s).
        -- exact (kv_scaledZ_tail bool bp_states bp_K bp_Krow bp_Kpos bp_keep
                    bp_keep_nonempty s).
      * apply real_eq_refl.
    + apply (real_eq_trans
               (real_plus (tail_row bool bp_states bp_K bp_keep s)
                          (tail_row bool bp_states bp_K bp_keep s))
               (real_plus real_zero real_zero)
               real_zero).
      * apply (RealSetoid.real_eq_plus_compat
                 (tail_row bool bp_states bp_K bp_keep s)
                 (tail_row bool bp_states bp_K bp_keep s)
                 real_zero real_zero).
        -- exact (bp_tail_zero s).
        -- exact (bp_tail_zero s).
      * apply real_plus_zero.
Defined.

Lemma bp_Hrow : forall s : bool,
  real_le
    (tv_row bool bp_states bp_K bp_Kpos bp_keep bp_keep_nonempty s)
    bp_c.
Proof.
  intro s. apply (RealSetoid.real_eq_le _ _ (bp_tvrow_zero s)).
Defined.

(* ---------- 4. Zero-argument closed-form corollaries ---------- *)

Theorem kvs_drift_sat_bool2 : forall (n : nat) (mu : bool -> Real) (eps : Real),
  real_eq (real_list_sum bool mu bp_states) real_one ->
  (forall s : bool, real_le real_zero (mu s)) ->
  real_lt real_zero eps ->
  And
    (real_le
       (kvs_DD bool bp_states
          (kvs_kevI bool bp_states bp_K bp_Kpos bp_keep bp_keep_nonempty n mu)
          (kvs_kI bool bp_states bp_K n mu))
       (real_plus (real_mult (real_of_nat n) bp_c) eps))
    (real_le
       (kvs_DD bool bp_states
          (kvs_kevI bool bp_states bp_K bp_Kpos bp_keep bp_keep_nonempty n mu)
          (kvs_kI bool bp_states bp_K n mu))
       (real_plus (kvs_board bp_delta bp_delta_pos bp_c) eps)).
Proof.
  intros n mu eps Hnorm Hnn Heps.
  exact (kvs_drift_sat bool bp_states bp_states_ne bp_K bp_Krow bp_Kpos
           bp_keep bp_keep_nonempty bp_delta bp_delta_pos bp_delta_le
           bp_delta_minor bp_c bp_Hrow n mu eps Hnorm Hnn Heps).
Defined.

(* The tvL twin (half-sum form); same instance, same certificates. *)
Theorem kvs_drift_sat_tv_bool2 : forall (n : nat) (mu : bool -> Real) (eps : Real),
  real_eq (real_list_sum bool mu bp_states) real_one ->
  (forall s : bool, real_le real_zero (mu s)) ->
  real_lt real_zero eps ->
  real_le
    (tvL bool bp_states
       (kvs_kevI bool bp_states bp_K bp_Kpos bp_keep bp_keep_nonempty n mu)
       (kvs_kI bool bp_states bp_K n mu))
    (real_mult
       (real_inv_pos (real_plus real_one real_one) kv_two_R_pos)
       (real_plus (kvs_board bp_delta bp_delta_pos bp_c) eps)).
Proof.
  intros n mu eps Hnorm Hnn Heps.
  exact (kvs_drift_sat_tv bool bp_states bp_states_ne bp_K bp_Krow bp_Kpos
           bp_keep bp_keep_nonempty bp_delta bp_delta_pos bp_delta_le
           bp_delta_minor bp_c bp_Hrow n mu eps Hnorm Hnn Heps).
Defined.

(* ---------- 5. Assumption audit: one Print Assumptions per theorem ---------- *)

Print Assumptions kvs_drift_sat_bool2.
Print Assumptions kvs_drift_sat_tv_bool2.
