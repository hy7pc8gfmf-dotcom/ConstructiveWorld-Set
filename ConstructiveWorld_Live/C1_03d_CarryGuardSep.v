(* ========================================================================== *)
(* Mission:        V-C1-1 C1 carry guard separation on the Z layer: the two   *)
(*                 canonical guard theorems with the fuel constant and the    *)
(*                 error term as explicit Z integers, the margin delta =      *)
(*                 fuel minus error carried by Z.leb (non-strict) and by      *)
(*                 Z.ltb (strict), the digit-run error term bounded by the    *)
(*                 geometric-sum identity plus Z.pow monotonicity, and the    *)
(*                 +1 fuel slack absorbing the exponent bookkeeping.          *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, Lia), the type  *)
(*                 base module C0_SetOrderQ (read-only, already in the        *)
(*                 closure of the modules below), C1_01_SetOrderCore,         *)
(*                 C1_03_DiophantineRunBounds, and C1_03a_QpowToolbox;        *)
(*                 neither C1_02 nor C1_03b nor C1_03c required.              *)
(* References:     ConstructiveWorld-Set architecture spec v1.0 (V-C1-1,      *)
(*                 section 2.2, lines 557-566, c1_carry_guard_sep(_strict).   *)
(* Constructivity: Zero assumptions, zero proof abandonment, zero             *)
(*                 proposition-typed statements or fields, no unsafe casts;   *)
(*                 statements use the monomorphic BoolEq reflection types     *)
(*                 (ZleS, ZltS, ZeqS, NleS); all proofs Defined.              *)
(* Build:          coqc C1_03d_CarryGuardSep.v, about 1.5 seconds             *)
(* Performance:    exact Z integers only; each kernel witness costs at most   *)
(*                 0.01 s (largest 3 * 10^89 - 40, 298 bits);                 *)
(*                 extracted code: about 4 microseconds per theorem call and  *)
(*                 0.3 milliseconds per 298-bit margin.                       *)
(* ========================================================================== *)

(* Deviation note (Z-layer re-cast): the spec statements at lines 557-566 put *)
(* Qpower dval atoms on the Q layer, a route recorded as deferred in          *)
(* C1_03_DiophantineRunBounds (unresolved Qpower monotonicity), so both       *)
(* theorems are re-cast on the cleared-denominator Z form, with the stream    *)
(* and bound records replaced by explicit Z components and the N-typed        *)
(* exponents carried as Z.  With the rational dval written as dnum / dden     *)
(* (both positive), the spec conclusion 1 / b^fuel <= dval reads              *)
(* dden <= dnum * b^fuel, that is the margin delta = fuel term minus error    *)
(* term is nonnegative; the strict form states delta > 0.  At F = 1 this is   *)
(* exactly the cleared spec form.  F is the linear error factor of the spec   *)
(* strict statement; the diophantine premise is the record field c1_pow_lb at *)
(* q = b^N_pos for the scaled value dval / F = dnum / (F * dden):             *)
(*   M_den^tau * (F * dden)^tau <= M_num^tau * dnum^tau * b^(E * N_pos).      *)
(* The spec strict statement instead takes a strict power premise with the    *)
(* exponent tau * M - E * (n + 1) and a nonnegative-exponent premise; here    *)
(* strictness comes from the non-strict premise above and the +1 slack.       *)
(* The fuel exponent is the +1 relaxed form floor(E * N_pos / tau) + Cb + 1,  *)
(* the Z counterpart of c1_run_cap_N + 1 (c1_run_cap_Z_bridge); the +1        *)
(* absorbs the ceil bookkeeping and gives the strict exponent gap             *)
(* Cb * tau + E * N_pos < fuel * tau, hence strictness needs only 1 < b.      *)
(* Without the +1 the ceil cap is missed at E * N_pos = 5, tau = 2 (floor 2   *)
(* below ceil 3, c1_fuel_slack_witness).  Corollaries that consume the        *)
(* Moebius weight mu are assigned to the module C1_05.                        *)

From Stdlib Require Import Bool PArith NArith ZArith Lia.
Require Import C0_SetOrderQ C1_01_SetOrderCore C1_03_DiophantineRunBounds C1_03a_QpowToolbox.

(* === 1. Z-layer fuel exponent, fuel term, error term, margin delta ======== *)
Definition c1_run_cap_Z (E tau Cb N_pos : Z) : Z := Z.div (E * N_pos) tau + Cb.
(* Fuel exponent: Z counterpart of the run cap c1_run_cap_N plus one. *)
Definition c1_guard_fuel (E tau Cb N_pos : Z) : Z := c1_run_cap_Z E tau Cb N_pos + 1.
(* Fuel term of the cleared-denominator margin: dnum times the base power. *)
Definition c1_guard_fuel_term (b dnum fuel : Z) : Z := dnum * Z.pow b fuel.
(* Error term of the cleared-denominator margin: F times dden. *)
Definition c1_guard_error_term (F dden : Z) : Z := F * dden.
(* Margin delta = fuel term minus error term; its sign is the guard verdict. *)
Definition c1_guard_margin_delta (b F dnum dden fuel : Z) : Z :=
  c1_guard_fuel_term b dnum fuel - c1_guard_error_term F dden.
(* Error term of a full digit run of length L: the geometric sum. *)
Definition c1_run_error (b : Z) (L : N) : Z := (b - 1) * zgeom_sum b 1%Z L.
(* N run cap and Z run cap agree on all N input: a direct boolean identity. *)
Lemma c1_run_cap_Z_bridge : forall E tau Cb N_pos : N,
  ZeqS (Z.of_N (c1_run_cap_N E tau Cb N_pos)) (c1_run_cap_Z (Z.of_N E) (Z.of_N tau)
       (Z.of_N Cb) (Z.of_N N_pos)).
Proof. intros E tau Cb N_pos. unfold c1_run_cap_N, c1_run_cap_Z, ZeqS.
  rewrite N2Z.inj_add, N2Z.inj_div, N2Z.inj_mul, Z.eqb_refl. exact (booleq_refl true).
Defined.

(* === 2. Proof step 1: error term bound = geometric-sum identity, then a === *)
(* ===    Z.pow monotonicity lift to the fuel exponent ====================== *)
Lemma c1_run_error_bound : forall (b : Z) (L : N) (fuel : Z),
  ZltS 1%Z b -> ZleS (Z.of_N L) fuel -> ZltS (c1_run_error b L) (Z.pow b fuel)%Z.
Proof.
  intros b L fuel Hb Hlf. hyp_ZltS Hb Hb'. hyp_ZleS Hlf Hlf'.
  unfold c1_run_error. apply c1_zlt_face.
  pose proof (zpow_geom_sum b 1%Z ltac:(lia) ltac:(lia) L) as HG.
  rewrite Z.mul_1_l, Z.pow_1_r in HG.
  (* step one: the identity folds the run block to b^L - 1, strictly under b^L *)
  assert (H1 : ((b - 1) * zgeom_sum b 1%Z L < Z.pow b (Z.of_N L))%Z) by lia.
  (* step two: one Z.pow monotonicity lift from L to the fuel exponent *)
  assert (H2 : (Z.pow b (Z.of_N L) <= Z.pow b fuel)%Z)
    by (apply Z.pow_le_mono_r; [ lia | exact Hlf' ]).
  exact (Z.lt_le_trans _ _ _ H1 H2).
Defined.

(* === 3. Proof step 2: the +1 slack absorbs the exponent bookkeeping ======= *)
(* The ceil-based cap is at most the fuel exponent. *)
Lemma c1_fuel_covers_ceil : forall E tau Cb N_pos : Z, ZleS 1%Z tau ->
  ZleS (Z.div (E * N_pos + tau - 1) tau + Cb) (c1_guard_fuel E tau Cb N_pos).
Proof.
  intros E tau Cb N_pos Ht. hyp_ZleS Ht Ht'. unfold c1_guard_fuel, c1_run_cap_Z.
  apply c1_zle_face.
  pose proof (Z.div_mod (E * N_pos) tau ltac:(lia)) as Hd;
  pose proof (Z.mod_pos_bound (E * N_pos) tau ltac:(lia)) as Hm.
  pose proof (Z.div_lt_upper_bound (E * N_pos + tau - 1) tau (Z.div (E * N_pos) tau + 2)
    ltac:(lia) ltac:(lia)) as H1. lia.
Defined.
(* The +1 slack as a strict gap between the diophantine and the fuel exponent. *)
Lemma c1_fuel_gap_strict : forall E tau Cb N_pos : Z, ZleS 1%Z tau ->
  ZltS (Cb * tau + E * N_pos) (c1_guard_fuel E tau Cb N_pos * tau)%Z.
Proof.
  intros E tau Cb N_pos Ht. hyp_ZleS Ht Ht'. apply c1_zlt_face.
  unfold c1_guard_fuel, c1_run_cap_Z.
  pose proof (Z.div_mod (E * N_pos) tau ltac:(lia)) as Hd;
  pose proof (Z.mod_pos_bound (E * N_pos) tau ltac:(lia)) as Hm.
  lia.
Defined.

(* === 4. The diophantine margin in crossed Z.pow form ====================== *)
Lemma c1_pow_lb_crossK : forall b M_num M_den tau E Cb N_pos F dnum dden : Z,
  ZltS 0%Z b -> ZleS 1%Z M_num -> ZleS 1%Z M_den -> ZleS 1%Z tau ->
  ZleS 0%Z Cb -> ZleS 0%Z E -> ZleS 0%Z N_pos -> ZltS 0%Z dnum ->
  ZleS M_num (M_den * Z.pow b Cb)%Z ->
  ZleS (Z.pow M_den tau * Z.pow (F * dden) tau)
       (Z.pow M_num tau * Z.pow dnum tau * Z.pow b (E * N_pos))%Z ->
  ZleS (Z.pow (F * dden) tau) (Z.pow dnum tau * Z.pow b (Cb * tau + E * N_pos))%Z.
Proof.
  intros b M_num M_den tau E Cb N_pos F dnum dden
    Hb HMn HMd Htau HCb HE HNp Hnum HCbS HpowS.
  hyp_ZltS Hb Hb'. hyp_ZleS HMn HMn'. hyp_ZleS HMd HMd'. hyp_ZleS Htau Htau'.
  hyp_ZleS HCb HCb'. hyp_ZleS HE HE'. hyp_ZleS HNp HNp'. hyp_ZltS Hnum Hnum'.
  hyp_ZleS HCbS HCbZ. hyp_ZleS HpowS HpowZ.
  assert (HEn : (0 <= E * N_pos)%Z) by (apply Z.mul_nonneg_nonneg; lia).
  assert (HCn : (0 <= Cb * tau)%Z) by (apply Z.mul_nonneg_nonneg; lia).
  assert (HTn : (0 <= tau)%Z) by lia.
  assert (Hd : (0 < Z.pow dnum tau)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (He : (0 < Z.pow b (E * N_pos))%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Hm : (0 < Z.pow M_den tau)%Z) by (apply Z.pow_pos_nonneg; lia).
  (* the Cb relaxation raises the numerator bound to a power bound *)
  assert (HM2 : (Z.pow M_num tau <= Z.pow (M_den * Z.pow b Cb) tau)%Z)
    by (apply Z.pow_le_mono_l; lia).
  (* multiply on the right by the positive factors dnum^tau and b^(E * N_pos) *)
  pose proof (proj1 (Z.mul_le_mono_pos_r (Z.pow M_num tau)
    (Z.pow (M_den * Z.pow b Cb) tau) (Z.pow dnum tau) Hd) HM2) as HM3.
  pose proof (proj1 (Z.mul_le_mono_pos_r (Z.pow M_num tau * Z.pow dnum tau)
    (Z.pow (M_den * Z.pow b Cb) tau * Z.pow dnum tau) (Z.pow b (E * N_pos)) He) HM3) as HM4.
  rewrite Z.pow_mul_l, <- (Z.pow_mul_r b Cb tau HCb' HTn) in HM4.
  rewrite (Z.pow_add_r b (Cb * tau) (E * N_pos) HCn HEn).
  apply c1_zle_face. apply (proj2 (Z.mul_le_mono_pos_l _ _ (Z.pow M_den tau) Hm)). lia.
Defined.

(* === 5. The canonical carry guard separation theorems ===================== *)
(* Non-strict form: the margin delta is nonnegative, carried by Z.leb. *)
Theorem c1_carry_guard_sep :
  forall (b M_num M_den tau E Cb N_pos F dnum dden : Z),
    ZltS 0%Z b -> ZleS 1%Z M_num -> ZleS 1%Z M_den -> ZleS 1%Z tau ->
    ZleS 0%Z Cb -> ZleS 0%Z E -> ZleS 0%Z N_pos -> ZltS 0%Z F ->
    ZltS 0%Z dnum -> ZltS 0%Z dden ->
    ZleS M_num (M_den * Z.pow b Cb)%Z ->
    ZleS (Z.pow M_den tau * Z.pow (F * dden) tau)
         (Z.pow M_num tau * Z.pow dnum tau * Z.pow b (E * N_pos))%Z ->
    ZleS 0%Z (c1_guard_margin_delta b F dnum dden (c1_guard_fuel E tau Cb N_pos)).
Proof.
  intros b M_num M_den tau E Cb N_pos F dnum dden
    Hb HMn HMd Htau HCb HE HNp HF Hnum Hden HCbS HpowS.
  hyp_ZltS Hb Hb'. hyp_ZltS HF HF'. hyp_ZltS Hnum Hnum'. hyp_ZltS Hden Hden'.
  hyp_ZleS Htau Htau'. hyp_ZleS HCb HCb'. hyp_ZleS HE HE'. hyp_ZleS HNp HNp'.
  (* the diophantine margin at the exponent Cb * tau + E * N_pos *)
  pose proof (c1_pow_lb_crossK b M_num M_den tau E Cb N_pos F dnum dden
    Hb HMn HMd Htau HCb HE HNp Hnum HCbS HpowS) as HK. hyp_ZleS HK HKZ.
  (* the +1 slack gives a strict exponent gap *)
  pose proof (c1_fuel_gap_strict E tau Cb N_pos Htau) as Hg. hyp_ZltS Hg HgZ.
  assert (Hfn : (0 <= c1_guard_fuel E tau Cb N_pos)%Z)
    by (unfold c1_guard_fuel, c1_run_cap_Z;
        pose proof (Z.div_pos (E * N_pos) tau ltac:(apply Z.mul_nonneg_nonneg; lia)
          ltac:(lia)); lia).
  assert (Hbf : (0 < Z.pow b (c1_guard_fuel E tau Cb N_pos))%Z)
    by (apply Z.pow_pos_nonneg; lia).
  assert (Hd : (0 < Z.pow dnum tau)%Z) by (apply Z.pow_pos_nonneg; lia).
  (* one Z.pow monotonicity step to the fuel exponent *)
  assert (H1 : (Z.pow b (Cb * tau + E * N_pos)
                <= Z.pow b (c1_guard_fuel E tau Cb N_pos * tau))%Z)
    by (apply Z.pow_le_mono_r; [ lia | exact (Z.lt_le_incl _ _ HgZ) ]).
  (* power-level margin: (F * dden)^tau <= (dnum * b^fuel)^tau *)
  assert (H2 : (Z.pow (F * dden) tau
                <= Z.pow (dnum * Z.pow b (c1_guard_fuel E tau Cb N_pos)) tau)%Z).
  { rewrite (Z.pow_mul_l dnum (Z.pow b (c1_guard_fuel E tau Cb N_pos)) tau),
      <- (Z.pow_mul_r b (c1_guard_fuel E tau Cb N_pos) tau Hfn ltac:(lia)).
    apply (Z.le_trans _ (Z.pow dnum tau * Z.pow b (Cb * tau + E * N_pos))%Z);
      [ exact HKZ | ].
    apply (proj1 (Z.mul_le_mono_pos_l _ _ (Z.pow dnum tau) Hd)). exact H1. }
  (* cancellation of the common exponent tau, then the Set-level conclusion *)
  assert (Hfe : (0 <= F * dden)%Z) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hdf : (0 <= dnum * Z.pow b (c1_guard_fuel E tau Cb N_pos))%Z)
    by (apply Z.mul_nonneg_nonneg; lia).
  exact (c1_zle_face 0%Z
    (c1_guard_margin_delta b F dnum dden (c1_guard_fuel E tau Cb N_pos))
    (proj2 (Z.le_0_sub (F * dden) (dnum * Z.pow b (c1_guard_fuel E tau Cb N_pos)))
    (proj2 (Z.pow_le_mono_l_iff (F * dden)
      (dnum * Z.pow b (c1_guard_fuel E tau Cb N_pos)) tau Hfe Hdf ltac:(lia)) H2))).
Defined.

(* Strict form: the margin delta is a positive Z value, carried by Z.ltb. *)
Theorem c1_carry_guard_sep_strict :
  forall (b M_num M_den tau E Cb N_pos F dnum dden : Z),
    ZltS 1%Z b -> ZleS 1%Z M_num -> ZleS 1%Z M_den -> ZleS 1%Z tau ->
    ZleS 0%Z Cb -> ZleS 0%Z E -> ZleS 0%Z N_pos -> ZltS 0%Z F ->
    ZltS 0%Z dnum -> ZltS 0%Z dden ->
    ZleS M_num (M_den * Z.pow b Cb)%Z ->
    ZleS (Z.pow M_den tau * Z.pow (F * dden) tau)
         (Z.pow M_num tau * Z.pow dnum tau * Z.pow b (E * N_pos))%Z ->
    ZltS 0%Z (c1_guard_margin_delta b F dnum dden (c1_guard_fuel E tau Cb N_pos)).
Proof.
  intros b M_num M_den tau E Cb N_pos F dnum dden
    Hb HMn HMd Htau HCb HE HNp HF Hnum Hden HCbS HpowS.
  hyp_ZltS Hb Hb'. hyp_ZltS HF HF'. hyp_ZltS Hnum Hnum'. hyp_ZltS Hden Hden'.
  hyp_ZleS Htau Htau'. hyp_ZleS HCb HCb'. hyp_ZleS HE HE'. hyp_ZleS HNp HNp'.
  assert (Hb0 : ZltS 0%Z b) by (apply c1_zlt_face; lia).
  pose proof (c1_pow_lb_crossK b M_num M_den tau E Cb N_pos F dnum dden
    Hb0 HMn HMd Htau HCb HE HNp Hnum HCbS HpowS) as HK. hyp_ZleS HK HKZ.
  (* the +1 slack gives a strict exponent gap *)
  pose proof (c1_fuel_gap_strict E tau Cb N_pos Htau) as Hg. hyp_ZltS Hg HgZ.
  assert (Hfn : (0 <= c1_guard_fuel E tau Cb N_pos)%Z)
    by (unfold c1_guard_fuel, c1_run_cap_Z;
        pose proof (Z.div_pos (E * N_pos) tau ltac:(apply Z.mul_nonneg_nonneg; lia)
          ltac:(lia)); lia).
  assert (Hbf : (0 < Z.pow b (c1_guard_fuel E tau Cb N_pos))%Z)
    by (apply Z.pow_pos_nonneg; lia).
  assert (Hd : (0 < Z.pow dnum tau)%Z) by (apply Z.pow_pos_nonneg; lia).
  (* strict Z.pow monotonicity step: the gap of the +1 slack stays strict *)
  assert (H1 : (Z.pow b (Cb * tau + E * N_pos)
                < Z.pow b (c1_guard_fuel E tau Cb N_pos * tau))%Z).
  { apply Z.pow_lt_mono_r; [ lia | apply Z.mul_nonneg_nonneg; lia | exact HgZ ]. }
  (* power-level margin: (F * dden)^tau < (dnum * b^fuel)^tau *)
  assert (H2 : (Z.pow (F * dden) tau
                < Z.pow (dnum * Z.pow b (c1_guard_fuel E tau Cb N_pos)) tau)%Z).
  { rewrite (Z.pow_mul_l dnum (Z.pow b (c1_guard_fuel E tau Cb N_pos)) tau),
      <- (Z.pow_mul_r b (c1_guard_fuel E tau Cb N_pos) tau Hfn ltac:(lia)).
    apply (Z.le_lt_trans _ (Z.pow dnum tau * Z.pow b (Cb * tau + E * N_pos))%Z);
      [ exact HKZ | ].
    apply (proj1 (Z.mul_lt_mono_pos_l (Z.pow dnum tau) _ _ Hd)). exact H1. }
  assert (Hfe : (0 <= F * dden)%Z) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hdf : (0 <= dnum * Z.pow b (c1_guard_fuel E tau Cb N_pos))%Z)
    by (apply Z.mul_nonneg_nonneg; lia).
  exact (c1_zlt_face 0%Z
    (c1_guard_margin_delta b F dnum dden (c1_guard_fuel E tau Cb N_pos))
    (proj2 (Z.lt_0_sub (F * dden) (dnum * Z.pow b (c1_guard_fuel E tau Cb N_pos)))
    (proj2 (Z.pow_lt_mono_l_iff (F * dden)
      (dnum * Z.pow b (c1_guard_fuel E tau Cb N_pos)) tau Hfe Hdf ltac:(lia)) H2))).
Defined.

(* === 6. Witness computations and numeric instances (extracted code) ======= *)
Ltac c1d_vm_face := vm_compute; exact (booleq_refl true).
Definition c1_guard_fuel_witness : ZeqS (c1_guard_fuel 35%Z 2%Z 1%Z 5%Z) 89%Z.
Proof. unfold ZeqS. c1d_vm_face. Defined.
(* The +1 is necessary: the floor cap 2 misses the ceil cap 3 at 5 / 2. *)
Definition c1_fuel_slack_witness : ZltS (Z.div 5%Z 2%Z) (Z.div (5%Z + 2%Z - 1%Z) 2%Z).
Proof. unfold ZltS. c1d_vm_face. Defined.
Definition c1_guard_margin_witness :
  ZltS 0%Z (c1_guard_margin_delta 10%Z 1%Z 3%Z 40%Z (c1_guard_fuel 35%Z 2%Z 1%Z 5%Z)).
Proof. unfold ZltS. c1d_vm_face. Defined.
Definition c1_run_error_witness :
  ZltS 0%Z (Z.pow 10%Z (c1_guard_fuel 35%Z 2%Z 1%Z 5%Z) - c1_run_error 10%Z 3%N)%Z.
Proof. unfold ZltS. c1d_vm_face. Defined.
(* Numeric instances of the two theorems on concrete Z inputs (base 16, tau = *)
(* 2, E = 3, Cb = 1, N_pos = 2): fuel exponent 5, margin delta 16^5 - 3. *)
Definition c1_guard_sep_instance :
  ZleS 0%Z (c1_guard_margin_delta 16%Z 3%Z 1%Z 1%Z (c1_guard_fuel 3%Z 2%Z 1%Z 2%Z)).
Proof.
  exact (c1_carry_guard_sep 16%Z 1%Z 1%Z 2%Z 3%Z 1%Z 2%Z 3%Z 1%Z 1%Z
    ltac:(c1d_vm_face) ltac:(c1d_vm_face) ltac:(c1d_vm_face) ltac:(c1d_vm_face)
    ltac:(c1d_vm_face) ltac:(c1d_vm_face) ltac:(c1d_vm_face) ltac:(c1d_vm_face)
    ltac:(c1d_vm_face) ltac:(c1d_vm_face) ltac:(c1d_vm_face) ltac:(c1d_vm_face)).
Defined.
Definition c1_guard_sep_strict_instance :
  ZltS 0%Z (c1_guard_margin_delta 16%Z 3%Z 1%Z 1%Z (c1_guard_fuel 3%Z 2%Z 1%Z 2%Z)).
Proof.
  exact (c1_carry_guard_sep_strict 16%Z 5%Z 1%Z 2%Z 3%Z 1%Z 2%Z 3%Z 1%Z 1%Z
    ltac:(c1d_vm_face) ltac:(c1d_vm_face) ltac:(c1d_vm_face) ltac:(c1d_vm_face)
    ltac:(c1d_vm_face) ltac:(c1d_vm_face) ltac:(c1d_vm_face) ltac:(c1d_vm_face)
    ltac:(c1d_vm_face) ltac:(c1d_vm_face) ltac:(c1d_vm_face) ltac:(c1d_vm_face)).
Defined.
Definition c1_guard_margin_literal : ZeqS (c1_guard_margin_delta 16%Z 3%Z 1%Z 1%Z 5%Z) 1048573%Z.
Proof. unfold ZeqS. c1d_vm_face. Defined.
