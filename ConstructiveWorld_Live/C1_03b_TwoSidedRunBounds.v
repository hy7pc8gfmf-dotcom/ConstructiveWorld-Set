(* ========================================================================= *)
(* Mission:        V-C1-1 C1_03 two-sided run bounds on the Z layer: the     *)
(*                 zero-run and full-run exact power identities, the edge    *)
(*                 distance pinch, the exact integer power bound, and the    *)
(*                 linear run-length cap over c1_run_cap_N.                  *)
(* Dependencies:   Stdlib (Bool PArith NArith ZArith Ring Lia) plus leaves   *)
(*                 C0_SetOrderQ, C1_01_SetOrderCore, C1_02_BaseBExpansion,   *) (*                 C1_03_DiophantineRunBounds, C1_03a_QpowToolbox.           *)
(* References:     ConstructiveWorld-Set architecture spec v1.0 (V-C1-2,     *) (*                 lines 476-493); desk adjudication 20261205: Z.pow re-cast. *)
(* Constructivity: Zero assumptions, zero proof abandonment, zero props     *) (*                 at statement faces; Set carriers ZeqS, ZleS, ZltS, NleS;  *) (*                 transparent Defined; Z-layer witnesses in statement.      *)
(* Build:          coqc C1_03b_TwoSidedRunBounds.v                           *)
(* ========================================================================= *)

(* Deviation note (per desk adjudication 20261205): the spec statements at   *) (* lines 476-493 consume Qpower dval atoms and an enclosure field whose      *) (* +-eps slack cannot absorb the pinch window, so both theorems are re-cast  *)
(* on explicit Z.pow premises.  The diophantine premise below is the Z       *)
(* realization of the spec pow_lb at denominator b^N_pos with the dval       *) (* factor realized by the run-distance numerator Dd:                        *) (*   M_den^(2*tau) <= M_num^tau * Dd^tau * b^(E*N_pos).                      *)
(* The bare form M_den^tau <= M_num^tau * b^E does not suffice: with the Cb  *) (* relaxation M_num <= M_den * b^Cb it leaves M_den^tau uncancelled, so no   *)
(* linear cap follows.  The mu-consuming corollary family is supplied by     *) (* C1_05.  The run window is [N_pos, N_pos+L), matching the C1_02 shift      *)
(* identities.  The base premise is ZltS 1 b since Z.pow_lt_mono_r needs     *) (* 1 < b (at b = 1 the cap claim is false).  The linear cap uses the +1      *) (* relaxed form L <= c1_run_cap_N + 1: the spec contraction premise          *) (* tau >= tau*Cb + (E*N_pos mod tau) is falsified at Cb >= 1.                *)

From Stdlib Require Import Bool PArith NArith ZArith Ring Lia.
Require Import C0_SetOrderQ C1_01_SetOrderCore C1_02_BaseBExpansion.
Require Import C1_03_DiophantineRunBounds C1_03a_QpowToolbox.

Section C1bTwoSidedRunBounds.

(* Edge distance numerator: the zero-side gap M_num * b^N_pos - A * M_den   *) (* for edge = false, the full-side (A + 1) * M_den - M_num * b^N_pos gap.   *)
Definition c1_run_edge_dist (b d0 : Z) (dg : N -> Z) (M_num M_den : Z)
  (N_pos : N) (edge : bool) : Z :=
  (if edge
   then (c1_prefix_num b d0 dg N_pos + 1) * M_den - M_num * Z.pow b (Z.of_N N_pos)
   else M_num * Z.pow b (Z.of_N N_pos) - c1_prefix_num b d0 dg N_pos * M_den)%Z.

Definition c1b_dgw : N -> Z := fun k : N => match k with N0 => 1%Z | Npos _ => 0%Z end.  Lemma c1b_pow_pos : forall b : Z, (1 < b)%Z -> forall k : N, (0 < Z.pow b (Z.of_N k))%Z.
Proof. intros b Hb k. assert (Hbp : (0 < b)%Z) by lia.
  assert (Hk0 : (0 <= Z.of_N k)%Z) by lia.
  pose proof (Z.pow_pos_nonneg b (Z.of_N k) Hbp Hk0) as K. exact K.
Defined.

(* Zero run exact power identity A_{s+L} = b^L * A_s, by induction on L.    *)
Lemma c1b_zero_run_pow :
  forall (b d0 : Z) (dg : N -> Z) (s L : N),
    (forall j : N, NltS j L -> ZeqS (dg (s + j)%N) 0%Z) ->
ZeqS (c1_prefix_num b d0 dg (s + L)%N) (Z.pow b (Z.of_N L) * c1_prefix_num b d0 dg s)%Z.
Proof.
  intros b d0 dg s L Hdz. revert Hdz.
  induction L as [|L IH] using N.peano_rect; intros Hdz.
  - apply c1_zeq_face. rewrite N.add_0_r. rewrite Z.pow_0_r. ring.
  - replace (s + N.succ L)%N with (N.succ (s + L))%N by lia.
    pose proof (c1_prefix_succ b d0 dg (s + L)) as HS. hyp_ZeqS HS E1.
    assert (HdL : ZeqS (dg (s + L)%N) 0%Z).
{ apply Hdz. unfold NltS. destruct (N.ltb L (N.succ L)) eqn:E5; [exact (booleq_refl true) | exfalso; apply N.ltb_ge in E5; lia]. }
    hyp_ZeqS HdL EdL.
    assert (HdzL : forall j : N, NltS j L -> ZeqS (dg (s + j)%N) 0%Z).
    { intros j Hj. apply Hdz. apply c1_NltS_succ. exact Hj. }
pose proof (IH HdzL) as IHZ. hyp_ZeqS IHZ EIH. rewrite E1. rewrite EdL. rewrite EIH. apply c1_zeq_face.
replace (Z.of_N (N.succ L))%Z with (Z.succ (Z.of_N L))%Z by lia. rewrite Z.pow_succ_r by lia. ring.
Defined.

(* Full run exact power identity: A_{s+L} = b^L * A_s + (b-1) * geom sum.   *)
Lemma c1b_full_run_pow :
  forall (b d0 : Z) (dg : N -> Z) (s L : N),
    (0 < b)%Z ->
    (forall j : N, NltS j L -> ZeqS (dg (s + j)%N) (b - 1)%Z) ->
    ZeqS (c1_prefix_num b d0 dg (s + L)%N)
(Z.pow b (Z.of_N L) * c1_prefix_num b d0 dg s + (b - 1) * zgeom_sum b 1%Z L)%Z.
Proof.
  intros b d0 dg s L Hb Hdz.
  pose proof (c1_full_run_prefix b d0 dg s L Hdz) as HF. hyp_ZeqS HF EHF.
  assert (Hp1 : (0 < 1)%Z) by lia.
  pose proof (zpow_geom_sum b 1%Z Hb Hp1 L) as HG.
  rewrite Z.mul_1_l in HG. rewrite Z.pow_1_r in HG.
  apply c1_zeq_face. rewrite EHF. rewrite HG. ring.
Defined.

(* Two-sided pinch: either edge run pins the value within b^L * Dd of the   *)
(* cylinder endpoint and forces Dd >= 1.                                    *)
Lemma c1b_run_pinch :
  forall (b d0 : Z) (dg : N -> Z) (M_num M_den Dd : Z) (N_pos L : N) (edge : bool),
    (1 < b)%Z ->
    (forall j : N, NltS j L -> ZeqS (dg (N_pos + j)%N) (if edge then (b - 1)%Z else 0%Z)) ->
    ZeqS Dd (c1_run_edge_dist b d0 dg M_num M_den N_pos edge) ->
ZltS (c1_prefix_num b d0 dg (N_pos + L)%N * M_den) (M_num * Z.pow b (Z.of_N (N_pos + L)%N)) ->
ZltS (M_num * Z.pow b (Z.of_N (N_pos + L)%N)) ((c1_prefix_num b d0 dg (N_pos + L)%N + 1) * M_den) ->
    prod (ZleS 1%Z Dd) (ZltS (Z.pow b (Z.of_N L) * Dd) M_den).
Proof.
  intros b d0 dg M_num M_den Dd N_pos L edge Hb Hrun Hdef Hlo Hhi.
  hyp_ZltS Hhi Hhiz. hyp_ZltS Hlo Hloz.
assert (HPow : Z.pow b (Z.of_N (N_pos + L)%N) = (Z.pow b (Z.of_N N_pos) * Z.pow b (Z.of_N L))%Z) by (rewrite N2Z.inj_add; apply Z.pow_add_r; lia).
assert (E1U : (Z.pow b (Z.of_N L) * Dd = (if edge then (c1_prefix_num b d0 dg (N_pos + L)%N + 1) * M_den - M_num * Z.pow b (Z.of_N (N_pos + L)%N) else M_num * Z.pow b (Z.of_N (N_pos + L)%N) - c1_prefix_num b d0 dg (N_pos + L)%N * M_den))%Z). { unfold c1_run_edge_dist in Hdef. destruct edge eqn:Ed.
- cbn [c1_run_edge_dist] in Hdef. hyp_ZeqS Hdef HdefZ. pose proof (c1_full_run_prefix b d0 dg N_pos L Hrun) as HF. hyp_ZeqS HF EHF.
      rewrite HdefZ. rewrite EHF. rewrite HPow. ring.
- cbn [c1_run_edge_dist] in Hdef. hyp_ZeqS Hdef HdefZ. pose proof (c1_zero_run_prefix b d0 dg N_pos L Hrun) as HZ. hyp_ZeqS HZ EHZ.
      rewrite HdefZ. rewrite EHZ. rewrite HPow. ring. }
  assert (HGE : (1 <= Z.pow b (Z.of_N L) * Dd)%Z) by (rewrite E1U; destruct edge; lia).
  assert (HPLT : (Z.pow b (Z.of_N L) * Dd < M_den)%Z) by (rewrite E1U; destruct edge; lia).
  assert (HBL1 : (1 <= Z.pow b (Z.of_N L))%Z) by (pose proof (c1b_pow_pos b Hb L) as K; lia).
  split.
  + apply c1_zle_face. destruct (Z.leb 1%Z Dd) eqn:Ed2.
    * apply Z.leb_le in Ed2. exact Ed2.
    * exfalso. apply Z.leb_gt in Ed2. nia.
  + apply c1_zlt_face. exact HPLT.
Defined.

(* V-C1-2 exact integer power bound (spec v1.0 line 476 shape, Z layer).    *)
Theorem c1_twosided_run_exact_pow :
  forall (b d0 : Z) (dg : N -> Z) (M_num M_den Dd : Z) (E tau N_pos L : N) (edge : bool),
    ZltS 1 b -> ZleS 1 M_num -> ZleS 1 M_den ->
    ZeqS Dd (c1_run_edge_dist b d0 dg M_num M_den N_pos edge) ->
    ZleS (Z.pow M_den (Z.of_N tau) * Z.pow M_den (Z.of_N tau))
(Z.pow M_num (Z.of_N tau) * Z.pow Dd (Z.of_N tau) * Z.pow b (Z.of_N (E * N_pos)%N)) ->
    (forall j : N, NltS j L -> ZeqS (dg (N_pos + j)%N)
       (if edge then (b - 1)%Z else 0%Z)) ->
ZltS (c1_prefix_num b d0 dg (N_pos + L)%N * M_den) (M_num * Z.pow b (Z.of_N (N_pos + L)%N)) ->
ZltS (M_num * Z.pow b (Z.of_N (N_pos + L)%N)) ((c1_prefix_num b d0 dg (N_pos + L)%N + 1) * M_den) ->
    ZleS (Z.pow M_den (Z.of_N tau) * Z.pow b (Z.of_N (tau * L)%N))
         (Z.pow M_num (Z.of_N tau) * Z.pow b (Z.of_N (E * N_pos)%N)).
Proof.
  intros b d0 dg M_num M_den Dd E tau N_pos L edge Hb HMn HMd Hdef HHyp Hrun Hlo Hhi.
  hyp_ZltS Hb Hb1.
destruct (c1b_run_pinch b d0 dg M_num M_den Dd N_pos L edge Hb1 Hrun Hdef Hlo Hhi) as [HD1f HPltf].
  hyp_ZleS HD1f HD1. hyp_ZltS HPltf HPlt. hyp_ZleS HHyp HHypz.
  assert (HbLp : (0 < Z.pow b (Z.of_N L))%Z) by (pose proof (c1b_pow_pos b Hb1 L) as K; exact K).
  assert (HDp : (0 < Dd)%Z) by lia. assert (HMdp : (0 < M_den)%Z) by lia.
assert (HMdT : (0 < Z.pow M_den (Z.of_N tau))%Z) by (assert (HkT : (0 <= Z.of_N tau)%Z) by lia; pose proof (Z.pow_pos_nonneg M_den (Z.of_N tau) HMdp HkT) as K; lia).
assert (HK1b : (Z.pow (Z.pow b (Z.of_N L)) (Z.of_N tau) * Z.pow Dd (Z.of_N tau) <= Z.pow M_den (Z.of_N tau))%Z).
  { assert (HBDp : (0 < Z.pow b (Z.of_N L) * Dd)%Z) by nia.
    assert (HBDle : (Z.pow b (Z.of_N L) * Dd <= M_den)%Z) by (apply Z.lt_le_incl; exact HPlt).
pose proof (Z.pow_le_mono (Z.pow b (Z.of_N L) * Dd) (Z.of_N tau) M_den (Z.of_N tau) (conj HBDp HBDle) (Z.le_refl (Z.of_N tau))) as K.
    rewrite (c1_zpow_mul_pos (Z.pow b (Z.of_N L)) Dd tau HbLp HDp) in K. exact K. }
  assert (HBT : (Z.pow b (Z.of_N (tau * L)%N) = Z.pow (Z.pow b (Z.of_N L)) (Z.of_N tau))%Z)
by (rewrite N2Z.inj_mul; rewrite (Z.mul_comm (Z.of_N tau) (Z.of_N L)); apply Z.pow_mul_r; lia).
  assert (HK3 : (Z.pow M_den (Z.of_N tau)
* (Z.pow (Z.pow b (Z.of_N L)) (Z.of_N tau) * Z.pow Dd (Z.of_N tau)) <= Z.pow M_num (Z.of_N tau) * Z.pow Dd (Z.of_N tau) * Z.pow b (Z.of_N (E * N_pos)%N))%Z)
by (apply Z.le_trans with (Z.pow M_den (Z.of_N tau) * Z.pow M_den (Z.of_N tau))%Z; [apply (proj1 (Z.mul_le_mono_pos_l _ _ _ HMdT)); exact HK1b | exact HHypz]).
  assert (HK4 : (Z.pow M_den (Z.of_N tau) * Z.pow b (Z.of_N (tau * L)%N)
* Z.pow Dd (Z.of_N tau) <= Z.pow M_num (Z.of_N tau) * Z.pow Dd (Z.of_N tau) * Z.pow b (Z.of_N (E * N_pos)%N))%Z).
  { rewrite HBT.
replace (Z.pow M_den (Z.of_N tau) * Z.pow (Z.pow b (Z.of_N L)) (Z.of_N tau) * Z.pow Dd (Z.of_N tau))%Z
with (Z.pow M_den (Z.of_N tau) * (Z.pow (Z.pow b (Z.of_N L)) (Z.of_N tau) * Z.pow Dd (Z.of_N tau)))%Z by ring.
    exact HK3. }
  assert (HDTP : (0 < Z.pow Dd (Z.of_N tau))%Z) by lia.
  apply c1_zle_face.
apply (proj2 (Z.mul_le_mono_pos_r (Z.pow M_den (Z.of_N tau) * Z.pow b (Z.of_N (tau * L)%N)) (Z.pow M_num (Z.of_N tau) * Z.pow b (Z.of_N (E * N_pos)%N)) (Z.pow Dd (Z.of_N tau)) HDTP)).
  replace (Z.pow M_num (Z.of_N tau) * Z.pow b (Z.of_N (E * N_pos)%N) * Z.pow Dd (Z.of_N tau))%Z
with (Z.pow M_num (Z.of_N tau) * Z.pow Dd (Z.of_N tau) * Z.pow b (Z.of_N (E * N_pos)%N))%Z by ring.
  exact HK4.
Defined.

(* V-C1-2 linear run cap (spec v1.0 line 486 shape, Z layer): L <= cap + 1. *)
Theorem c1_twosided_run_linear_bound :
  forall (b d0 : Z) (dg : N -> Z) (M_num M_den Dd : Z) (E tau Cb N_pos L : N) (edge : bool),
    ZltS 1 b -> ZleS 1 M_num -> ZleS 1 M_den -> NleS 1%N tau ->
    ZeqS Dd (c1_run_edge_dist b d0 dg M_num M_den N_pos edge) ->
ZleS (Z.pow M_den (Z.of_N tau) * Z.pow M_den (Z.of_N tau)) (Z.pow M_num (Z.of_N tau) * Z.pow Dd (Z.of_N tau) * Z.pow b (Z.of_N (E * N_pos)%N)) ->
    ZleS M_num (M_den * Z.pow b (Z.of_N Cb)) ->
(forall j : N, NltS j L -> ZeqS (dg (N_pos + j)%N) (if edge then (b - 1)%Z else 0%Z)) ->
ZltS (c1_prefix_num b d0 dg (N_pos + L)%N * M_den) (M_num * Z.pow b (Z.of_N (N_pos + L)%N)) ->
ZltS (M_num * Z.pow b (Z.of_N (N_pos + L)%N)) ((c1_prefix_num b d0 dg (N_pos + L)%N + 1) * M_den) ->
    ZleS (Z.of_N L) (Z.of_N (c1_run_cap_N E tau Cb N_pos + 1)%N).
Proof.
  intros b d0 dg M_num M_den Dd E tau Cb N_pos L edge Hb HMn HMd Htau Hdef HHyp HCb Hrun Hlo Hhi.
pose proof (c1_twosided_run_exact_pow b d0 dg M_num M_den Dd E tau N_pos L edge Hb HMn HMd Hdef HHyp Hrun Hlo Hhi) as HE.
  hyp_ZleS HE HEz. hyp_ZleS HCb HCbz. hyp_ZleS HMn HMnz. hyp_ZleS HMd HMdz.
  hyp_NleS Htau Htauz. hyp_ZltS Hb Hb1.
  assert (HMnp : (0 < M_num)%Z) by lia. assert (HMdp : (0 < M_den)%Z) by lia.
  assert (HbCbp : (0 < Z.pow b (Z.of_N Cb))%Z)
    by (pose proof (c1b_pow_pos b Hb1 Cb) as K; exact K).
  assert (HbENp : (0 < Z.pow b (Z.of_N (E * N_pos)%N))%Z)
    by (pose proof (c1b_pow_pos b Hb1 (E * N_pos)%N) as K; exact K).
assert (HMdT : (0 < Z.pow M_den (Z.of_N tau))%Z) by (assert (HkT : (0 <= Z.of_N tau)%Z) by lia; pose proof (Z.pow_pos_nonneg M_den (Z.of_N tau) HMdp HkT) as K; lia).
assert (HCbT : (Z.pow M_num (Z.of_N tau) <= Z.pow M_den (Z.of_N tau) * Z.pow (Z.pow b (Z.of_N Cb)) (Z.of_N tau))%Z).
  { assert (Hmdcb : (0 < M_den * Z.pow b (Z.of_N Cb))%Z) by nia.
pose proof (Z.pow_le_mono M_num (Z.of_N tau) (M_den * Z.pow b (Z.of_N Cb)) (Z.of_N tau) (conj HMnp HCbz) (Z.le_refl (Z.of_N tau))) as K.
    rewrite (c1_zpow_mul_pos M_den (Z.pow b (Z.of_N Cb)) tau HMdp HbCbp) in K. exact K. }
  assert (Hpre : (Z.pow b (Z.of_N (tau * L)%N) * Z.pow M_den (Z.of_N tau)
                  <= (Z.pow (Z.pow b (Z.of_N Cb)) (Z.of_N tau)
                      * Z.pow b (Z.of_N (E * N_pos)%N)) * Z.pow M_den (Z.of_N tau))%Z).
  { replace (Z.pow b (Z.of_N (tau * L)%N) * Z.pow M_den (Z.of_N tau))%Z
      with (Z.pow M_den (Z.of_N tau) * Z.pow b (Z.of_N (tau * L)%N))%Z by ring.
replace ((Z.pow (Z.pow b (Z.of_N Cb)) (Z.of_N tau) * Z.pow b (Z.of_N (E * N_pos)%N)) * Z.pow M_den (Z.of_N tau))%Z with (Z.pow M_den (Z.of_N tau) * (Z.pow (Z.pow b (Z.of_N Cb)) (Z.of_N tau) * Z.pow b (Z.of_N (E * N_pos)%N)))%Z by ring.
    apply Z.le_trans with (Z.pow M_num (Z.of_N tau) * Z.pow b (Z.of_N (E * N_pos)%N))%Z.
    - exact HEz.
- replace (Z.pow M_den (Z.of_N tau) * (Z.pow (Z.pow b (Z.of_N Cb)) (Z.of_N tau) * Z.pow b (Z.of_N (E * N_pos)%N)))%Z with (Z.pow M_den (Z.of_N tau) * Z.pow (Z.pow b (Z.of_N Cb)) (Z.of_N tau) * Z.pow b (Z.of_N (E * N_pos)%N))%Z by ring.
exact (proj1 (Z.mul_le_mono_pos_r (Z.pow M_num (Z.of_N tau)) (Z.pow M_den (Z.of_N tau) * Z.pow (Z.pow b (Z.of_N Cb)) (Z.of_N tau)) (Z.pow b (Z.of_N (E * N_pos)%N)) HbENp) HCbT). }
  assert (HCANCEL : (Z.pow b (Z.of_N (tau * L)%N)
                    <= Z.pow (Z.pow b (Z.of_N Cb)) (Z.of_N tau)
                       * Z.pow b (Z.of_N (E * N_pos)%N))%Z)
    by (apply (proj2 (Z.mul_le_mono_pos_r (Z.pow b (Z.of_N (tau * L)%N))
              (Z.pow (Z.pow b (Z.of_N Cb)) (Z.of_N tau) * Z.pow b (Z.of_N (E * N_pos)%N))
              (Z.pow M_den (Z.of_N tau)) HMdT)); exact Hpre).
  assert (HCbTz : (Z.pow (Z.pow b (Z.of_N Cb)) (Z.of_N tau)
                   = Z.pow b (Z.of_N tau * Z.of_N Cb))%Z)
    by (symmetry; rewrite (Z.mul_comm (Z.of_N tau) (Z.of_N Cb));
        apply Z.pow_mul_r; lia).
  rewrite HCbTz in HCANCEL.
  assert (HkEN : (0 <= Z.of_N (E * N_pos)%N)%Z) by lia.
  assert (HkTC : (0 <= Z.of_N tau * Z.of_N Cb)%Z) by nia.
  pose proof (Z.pow_add_r b (Z.of_N tau * Z.of_N Cb) (Z.of_N (E * N_pos)%N) HkTC HkEN) as KADD.
  assert (HC2 : (Z.pow b (Z.of_N (tau * L)%N)
                 <= Z.pow b (Z.of_N tau * Z.of_N Cb + Z.of_N (E * N_pos)%N))%Z)
    by (rewrite KADD; exact HCANCEL).
  assert (HEXP : ZleS (Z.of_N (tau * L)%N)
                   (Z.of_N tau * Z.of_N Cb + Z.of_N (E * N_pos)%N)).
  { assert (Hq0 : (0 <= Z.of_N tau * Z.of_N Cb + Z.of_N (E * N_pos)%N)%Z) by lia.
    apply c1_zle_face.
    apply (proj2 (Z.pow_le_mono_r_iff b (Z.of_N (tau * L)%N)
              (Z.of_N tau * Z.of_N Cb + Z.of_N (E * N_pos)%N) Hb1 Hq0)).
    exact HC2. }
  hyp_ZleS HEXP HEXPz.
  assert (HLt : (Z.of_N (tau * L)%N = (Z.of_N tau * Z.of_N L)%Z))
    by (rewrite N2Z.inj_mul; reflexivity).
  rewrite HLt in HEXPz.
  assert (Htaunz : tau <> 0%N) by (intros Hc; rewrite Hc in Htauz; lia).
  pose proof (N.div_mod (E * N_pos)%N tau Htaunz) as HDM.
  pose proof (N.mod_upper_bound (E * N_pos)%N tau Htaunz) as HMR.
  assert (HDMz : (Z.of_N (E * N_pos)%N = Z.of_N tau * Z.of_N (N.div (E * N_pos)%N tau)
                  + Z.of_N (N.modulo (E * N_pos)%N tau))%Z)
    by (rewrite <- N2Z.inj_mul; rewrite <- N2Z.inj_add; rewrite <- HDM; reflexivity).
  assert (HMRz : (Z.of_N (N.modulo (E * N_pos)%N tau) < Z.of_N tau)%Z)
    by (apply (proj1 (N2Z.inj_lt (N.modulo ((E * N_pos)%N) tau) tau)); exact HMR).
  apply c1_zle_face. unfold c1_run_cap_N.
  replace (Z.of_N ((N.div (E * N_pos)%N tau + Cb)%N + 1)%N)
    with (Z.of_N (N.div (E * N_pos)%N tau) + Z.of_N Cb + 1)%Z
    by (rewrite !N2Z.inj_add; reflexivity).
  destruct (Z.leb (Z.of_N L) (Z.of_N (N.div (E * N_pos)%N tau) + Z.of_N Cb + 1)) eqn:EZ.
  - apply Z.leb_le in EZ. exact EZ.
  - exfalso. apply Z.leb_gt in EZ.
    assert (HTt : (1 <= Z.of_N tau)%Z)
      by (apply (proj1 (N2Z.inj_le 1%N tau)); exact Htauz).
    assert (Hkey : (Z.of_N tau * Z.of_N L
                    < Z.of_N tau * (Z.of_N (N.div (E * N_pos)%N tau) + Z.of_N Cb + 1))%Z)
      by nia.
    assert (HK2 : (Z.of_N tau * (Z.of_N (N.div (E * N_pos)%N tau) + Z.of_N Cb + 1)
                   <= Z.of_N tau * Z.of_N L)%Z)
by (assert (HTp : (0 < Z.of_N tau)%Z) by lia; apply (proj1 (Z.mul_le_mono_pos_l (Z.of_N (N.div (E * N_pos)%N tau) + Z.of_N Cb + 1) (Z.of_N L) (Z.of_N tau) HTp)); lia). set (QA := (Z.of_N tau * (Z.of_N (N.div (E * N_pos)%N tau) + Z.of_N Cb + 1))%Z) in *.
    set (QB := (Z.of_N tau * Z.of_N L)%Z) in *.
    lia.
Defined.

(* Witness: x = 700070001 / 700000 = 1000.10001428... in base 10 has digits *)
Definition c1b_two_sided_witness :
  prod (ZeqS (c1_run_edge_dist 10%Z 1000%Z c1b_dgw 700070001%Z 700000%Z 1%N false) 10%Z)
       (prod (ZeqS (c1_prefix_num 10%Z 1000%Z c1b_dgw 5%N)
                   (Z.pow 10%Z (Z.of_N 4%N) * c1_prefix_num 10%Z 1000%Z c1b_dgw 1%N))
(ZltS (Z.pow 10%Z (Z.of_N 4%N) * c1_run_edge_dist 10%Z 1000%Z c1b_dgw 700070001%Z 700000%Z 1%N false)
                   700000%Z)).
Proof. unfold ZeqS, ZltS. vm_compute.
  repeat split; exact (booleq_refl true). Defined.

End C1bTwoSidedRunBounds.
