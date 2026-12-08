(* ================================================================== *)
(* ucreal_eq_creal_to_real.v                                          *)
(* Mission. Transport stdlib CReal equality (CRealEq, Prop face owned *)
(*   by the stdlib definition itself) to library real equality        *)
(*   real_eq: if the ucreal_of_real images of X and Y are CRealEq     *)
(*   equal, then the pointwise tails of X and Y are eventually below  *)
(*   every positive eps. Mirror piece: ucreal_eq_real_to_creal.       *)
(* Dependencies. Stdlib QArith Qpower Qabs ZArith Lia Lqa QExtra      *)
(*   ConstructiveCauchyReals; tree S01_BaseRing S02_CauchyComplete    *)
(*   ucreal_bridge.                                                   *)
(* References. Stdlib.Reals.Cauchy.ConstructiveCauchyReals            *)
(*   (CRealEq_diff, QarchimedeanLowExp2_Z).                           *)
(* Constructivity. Conclusions carried on Set faces (QltT/sigT/NatLe/ *)
(*   real_eq). The premise CRealEq is the stdlib Prop equality, kept  *)
(*   verbatim (statement-face conservation, no J8 rewrite declared);  *)
(*   it is consumed only positively via CRealEq_diff as a pointwise   *)
(*   quantified bound inside the proof body, never to build data      *)
(*   from Prop. Zero axioms, zero admits, zero classical logic, no    *)
(*   excluded middle.                                                 *)
(* Build. cpu_guard wrapped: rocq c -native-compiler no -q -Q . ""    *)
(*   ucreal_eq_creal_to_real.v                                        *)
(* ================================================================== *)

From Stdlib Require Import QArith.
From Stdlib Require Import Qpower.
From Stdlib Require Import Qabs.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.
From Stdlib Require Import QExtra.
From Stdlib Require Import ConstructiveCauchyReals.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import ucreal_bridge.

(* ================= Section 1. Depth witness of negative powers of two ================= *)

(** Depth witness: for every positive rational [e], there is a natural
    [K] with [2 ^ (- K)] below [e], conclusion carried by sigT and
    QltT. Strategy: take the exponent [z] from the stdlib Archimedean
    lemma [QarchimedeanLowExp2_Z], take the depth as
    [Z.to_nat (Z.max (- z) 0)], and align the two exponents by the
    power monotonicity [ucreal_pow2_le_mono]. *)

Lemma ucreal_eq_depth_down :
  forall e : Q, QltT 0 e ->
    sigT (fun K : nat => QltT (2 ^ Z.opp (Z.of_nat K)) e).
Proof.
  intros e Hpos.
  destruct (QarchimedeanLowExp2_Z e (QltT_to_Qlt _ _ Hpos)) as [z Hz].
  exists (Z.to_nat (Z.max (Z.opp z) 0)).
  assert (Hznat : Z.of_nat (Z.to_nat (Z.max (Z.opp z) 0)) = Z.max (Z.opp z) 0)
    by (apply Z2Nat.id; lia).
  assert (Hle : (Z.opp (Z.of_nat (Z.to_nat (Z.max (Z.opp z) 0))) <= z)%Z)
    by (rewrite Hznat; lia).
  pose proof (ucreal_pow2_le_mono _ _ Hle) as Hmono.
  apply Qlt_to_QltT. lra.
Qed.

(* ================= Section 2. Tail bound and the equality transport theorem ================= *)

(** Per-eps tail witness: if the images of [X] and [Y] under the
    conversion [ucreal_of_real] satisfy [CRealEq], then for every
    positive rational [eps] there is a tail index [N] such that beyond
    [N] the same-index tail difference is below [eps], conclusion
    carried by sigT and QltT. Strategy: take the common depth [K] as
    the maximum of the Cauchy moduli and the depth-witness threshold;
    the samples of the conversion at index [- K], [mx = ucreal_mod ux
    cx K] and [my = ucreal_mod uy cy K], double as common Cauchy deep
    points; for any [n >= max mx my] the triangle inequality gives the
    tail difference [< eps/4 + 2 * 2 ^ (- K) + eps/4 < eps]; the
    pointwise absolute bound at index [- K] comes from instantiating
    [CRealEq_diff] positively inside the proof body. *)

Lemma ucreal_eq_tail_eps :
  forall X Y : Real,
    CRealEq (ucreal_of_real X) (ucreal_of_real Y) ->
    forall eps : Q, QltT 0 eps ->
    sigT (fun N : nat => forall n : nat, NatLe N n ->
        QltT (Qabs (projT1 X n - projT1 Y n)) eps).
Proof.
  intros X Y Hceq eps Hpos.
  destruct X as [ux cx]. destruct Y as [uy cy].
  apply QltT_to_Qlt in Hpos.
  assert (Hpos4 : QltT 0 (eps * (1 # 4))%Q) by (apply Qlt_to_QltT; lra).
  destruct (cx (eps * (1 # 4))%Q Hpos4) as [Nu HNu].
  destruct (cy (eps * (1 # 4))%Q Hpos4) as [Nv HNv].
  destruct (ucreal_eq_depth_down (eps * (1 # 4))%Q Hpos4) as [K0 HK0].
  apply QltT_to_Qlt in HK0.
  remember (Nat.max K0 (Nat.max Nu Nv)) as K eqn:HKdef.
  assert (HK0le : (K0 <= K)%nat) by lia.
  assert (HNuK : (Nu <= K)%nat) by lia.
  assert (HNvK : (Nv <= K)%nat) by lia.
  pose proof ((proj1 (CRealEq_diff
              (ucreal_of_real (existT (fun u : Qseq => cauchy u) ux cx))
              (ucreal_of_real (existT (fun u : Qseq => cauchy u) uy cy))))
             Hceq (Z.opp (Z.of_nat K))) as Hmg.
  assert (Hsx : seq (ucreal_of_real (existT (fun u : Qseq => cauchy u) ux cx))
                    (Z.opp (Z.of_nat K))
                = ux (ucreal_mod ux cx (Z.to_nat (Z.abs (Z.opp (Z.of_nat K))))))
    by reflexivity.
  assert (Hsy : seq (ucreal_of_real (existT (fun u : Qseq => cauchy u) uy cy))
                    (Z.opp (Z.of_nat K))
                = uy (ucreal_mod uy cy (Z.to_nat (Z.abs (Z.opp (Z.of_nat K))))))
    by reflexivity.
  rewrite Hsx, Hsy in Hmg.
  assert (Hidx : Z.to_nat (Z.abs (Z.opp (Z.of_nat K))) = K).
  { assert (H0 : (0 <= Z.of_nat K)%Z) by lia.
    rewrite Z.abs_opp. rewrite (Z.abs_eq (Z.of_nat K) H0).
    apply Nat2Z.id. }
  rewrite Hidx in Hmg.
  assert (HZle : (Z.opp (Z.of_nat K) <= Z.opp (Z.of_nat K0))%Z) by lia.
  pose proof (ucreal_pow2_le_mono _ _ HZle) as Hmono.
  apply Qabs_Qle_condition in Hmg. destruct Hmg as [Hmg1 Hmg2].
  assert (Hmxge : (K <= ucreal_mod ux cx K)%nat)
    by (unfold ucreal_mod; apply Nat.le_max_r).
  assert (Hmyge : (K <= ucreal_mod uy cy K)%nat)
    by (unfold ucreal_mod; apply Nat.le_max_r).
  remember (ucreal_mod ux cx K) as mx eqn:Hmxdef.
  remember (ucreal_mod uy cy K) as my eqn:Hmydef.
  exists (Nat.max mx my).
  intros n Hn.
  cbn [projT1].
  assert (Hnle : (Nat.max mx my <= n)%nat) by (apply NatLe_drop; exact Hn).
  assert (Hnmx : (mx <= n)%nat) by lia.
  assert (Hnmy : (my <= n)%nat) by lia.
  assert (Hnumx : (Nu <= mx)%nat) by lia.
  assert (Hnumn : (Nu <= n)%nat) by lia.
  assert (Hnymy : (Nv <= my)%nat) by lia.
  assert (Hnynn : (Nv <= n)%nat) by lia.
  pose proof (HNu n mx (NatLe_lift _ _ Hnumn) (NatLe_lift _ _ Hnumx)) as Hs1.
  pose proof (HNv n my (NatLe_lift _ _ Hnynn) (NatLe_lift _ _ Hnymy)) as Hs2.
  apply QltT_to_Qlt in Hs1. apply Qabs_Qlt_condition in Hs1.
  destruct Hs1 as [Hs1 Hs1'].
  apply QltT_to_Qlt in Hs2. apply Qabs_Qlt_condition in Hs2.
  destruct Hs2 as [Hs2 Hs2'].
  apply Qlt_to_QltT.
  apply (proj2 (Qabs_Qlt_condition (ux n - uy n) eps)).
  split; lra.
Qed.

(** Main theorem: the stdlib [CReal] equality [CRealEq] transports
    through the conversion map [ucreal_of_real] to the library real
    equality [real_eq], assembled from the per-eps tail witness
    [ucreal_eq_tail_eps] by definition. *)

Theorem ucreal_eq_creal_to_real :
  forall X Y : Real,
    CRealEq (ucreal_of_real X) (ucreal_of_real Y) -> real_eq X Y.
Proof.
  intros X Y Hceq eps Hpos.
  exact (ucreal_eq_tail_eps X Y Hceq eps Hpos).
Qed.

(* ================= Section 3. Audit and extraction statements ================= *)

Print Assumptions ucreal_eq_depth_down.
Print Assumptions ucreal_eq_tail_eps.
Print Assumptions ucreal_eq_creal_to_real.

From Stdlib Require Import Extraction.
Extraction "ucreal_eq_creal_to_real_extract.ml" ucreal_eq_creal_to_real.
