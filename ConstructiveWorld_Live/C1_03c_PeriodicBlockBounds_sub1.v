(* Mission:      V-C1-3 periodic block bounds, part 1 of the secondary      *)
(*               split: the periodic-block Z expansion identity            *)
(*               A_{s+p*k} = A_s*b^(p*k) + B*zgeom_sum(b,p,k) with the     *)
(*               zpow_geom_sum geometric sum, and the canonical theorem    *)
(*               c1_periodic_block_exact_pow closing HP1 * HP2.            *)
(* Dependencies: Rocq Stdlib (Bool PArith NArith ZArith Lia) +             *)
(*               C0_SetOrderQ + C1_01_SetOrderCore + C1_02_BaseBExpansion  *)
(*               + C1_03_DiophantineRunBounds + C1_03a_QpowToolbox.        *)
(* References:   architecture spec v1.0 V-C1-3 (section 2.2); desk         *)
(*               adjudications of 20261205 (Z-layer re-cast) and 20261206  *)
(*               (secondary split of the parent leaf).                     *)
(* Constructivity: zero axioms, zero Prop statements or fields, zero unsafe*)
(*               extraction; no Q, no Qpower, no eps slack; conclusions    *)
(*               carried by ZeqS / ZleS (BoolEq over Z.eqb / Z.leb); all   *)
(*               proofs transparent (Defined).                             *)
(* Build:        coqc C1_03c_PeriodicBlockBounds_sub1.v (single pass, a    *)
(*               few seconds; Separate Extraction magic 0/0 both faces).   *)

From Stdlib Require Import Bool PArith NArith ZArith Lia.
Require Import C0_SetOrderQ C1_01_SetOrderCore C1_02_BaseBExpansion
  C1_03_DiophantineRunBounds C1_03a_QpowToolbox.

Open Scope Z_scope.

(* Deviation note. Z-layer bypass: the spec statements of V-C1-3 consume   *)
(* the Qpower-face record field c1_pow_lb (the documented Qpower wall);    *)
(* per the desk adjudication of 20261205 the theorem is re-cast on Z with  *)
(* explicit Z-power premises HP1 (M_den^tau <= M_num^tau*(b^p-1)^E) and    *)
(* HP2 (b^(tau*W) <= b^(E*s)*(b^p-1)^tau), conclusion face unchanged,      *)
(* carried by ZleS over Z.leb. Secondary split per desk adjudication       *)
(* 20261206: the parent leaf was too heavy for one gate cycle; this leaf   *)
(* salvages its compiled exact-identity section verbatim (periodic        *)
(* telescoping, the A_{s+p*k} identity, c1_periodic_block_exact_pow) and   *)
(* adds only the identity witness; the block cap and the linear bound      *)
(* move to the sibling leaf.                                               *)

(* === 1. periodic telescoping and the A_{s+p*k} expansion identity ======== *)

Lemma c1_NleS_0 : forall x : N, NleS 0%N x.
Proof.
  intros x. unfold NleS. destruct (N.leb 0%N x) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply N.leb_gt in E. lia.
Defined.

Lemma c1_NleS_diag : forall p : N, NleS p (N.succ p).
Proof.
  intros p. unfold NleS. destruct (N.leb p (N.succ p)) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply N.leb_gt in E. lia.
Defined.

Lemma c1_NleS_succ : forall p i : N, NleS i p -> NleS i (N.succ p).
Proof.
  intros p i Hi. unfold NleS. destruct (N.leb i (N.succ p)) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply N.leb_gt in E. hyp_NleS Hi Hiz. lia.
Defined.

Lemma c1_NleS_mul_succ : forall p j k : N, NleS j (p * k)%N -> NleS j (p * N.succ k)%N.
Proof.
  intros p j k Hj. unfold NleS. destruct (N.leb j (p * k)) eqn:E1.
  - destruct (N.leb j (p * N.succ k)) eqn:E2.
    + exact (booleq_refl true).
    + exfalso. apply N.leb_gt in E2. hyp_NleS Hj Hjz.
      assert (Hc : (p * N.succ k = p * k + p)%N) by (rewrite N.mul_succ_r; reflexivity).
      rewrite Hc in E2. lia.
  - exfalso. apply N.leb_gt in E1. hyp_NleS Hj Hjz. lia.
Defined.

Lemma c1_block_val_ext : forall (b : Z) (dg : N -> Z) (t u p : N),
  (forall i : N, NleS i p -> ZeqS (dg (t + i)%N) (dg (u + i)%N)) ->
  ZeqS (c1_block_val b dg t p) (c1_block_val b dg u p).
Proof.
  intros b dg t u p H.
  induction p as [|p IH] using N.peano_rect.
  - apply c1_zeq_face. reflexivity.
  - apply c1_zeq_face.
    pose proof (c1_block_succ b dg t p) as HA. hyp_ZeqS HA EA.
    pose proof (c1_block_succ b dg u p) as HB. hyp_ZeqS HB EB.
    pose proof (H p (c1_NleS_diag p)) as HDp.
    pose proof (IH (fun i Hi => H i (c1_NleS_succ p i Hi))) as HIP.
    hyp_ZeqS HDp EDp. hyp_ZeqS HIP EIP.
    rewrite EA, EB, EDp, EIP. reflexivity.
Defined.

Lemma c1_periodic_telescoping : forall (dg : N -> Z) (s p k i : N),
  (forall j : N, NleS 0%N j -> NleS j (p * k)%N ->
     ZeqS (dg (s + j + p)%N) (dg (s + j)%N)) ->
  NleS i p -> ZeqS (dg (s + p * k + i)%N) (dg (s + i)%N).
Proof.
  intros dg s p k i Hper Hi.
  induction k as [|k IH] using N.peano_rect.
  - replace (p * N0)%N with 0%N by lia. rewrite !N.add_0_r.
    apply c1_zeq_face. reflexivity.
  - assert (Hwin : NleS (p * k + i)%N (p * N.succ k)%N).
    { unfold NleS. destruct (N.leb (p * k + i) (p * N.succ k)) eqn:E.
      - exact (booleq_refl true).
      - exfalso. apply N.leb_gt in E. hyp_NleS Hi Hiz.
        assert (Hc : (p * N.succ k = p * k + p)%N) by (rewrite N.mul_succ_r; reflexivity).
        rewrite Hc in E. lia. }
    pose proof (Hper (p * k + i)%N (c1_NleS_0 _) Hwin) as H1.
    pose proof (IH (fun j H0j Hlej => Hper j H0j (c1_NleS_mul_succ p j k Hlej))) as H2.
    hyp_ZeqS H1 E1. hyp_ZeqS H2 E2. apply c1_zeq_face.
    replace (s + p * N.succ k + i)%N with ((s + (p * k + i)) + p)%N by lia.
    rewrite E1.
    replace (s + (p * k + i))%N with (s + p * k + i)%N by lia.
    rewrite E2. reflexivity.
Defined.
(* The A_{s+p*k} identity: A_{s+p*k} = A_s*b^(p*k) + B*zgeom_sum(b,p,k). *)
Lemma c1_periodic_prefix_geom : forall (b d0 : Z) (dg : N -> Z) (s p k : N),
  (0 < b)%Z -> NleS 1%N p ->
  (forall j : N, NleS 0%N j -> NleS j (p * k)%N ->
     ZeqS (dg (s + j + p)%N) (dg (s + j)%N)) ->
  ZeqS (c1_prefix_num b d0 dg (s + p * k)%N)
       (c1_prefix_num b d0 dg s * Z.pow b (Z.of_N (p * k))
        + c1_block_val b dg s p * zgeom_sum b (Z.of_N p) k)%Z.
Proof.
  intros b d0 dg s p k Hb Hp1 Hper.
  hyp_NleS Hp1 Hp1N. assert (Hp0 : (0 < Z.of_N p)%Z) by lia.
  induction k as [|k IH] using N.peano_rect.
  - apply c1_zeq_face. replace (p * N0)%N with 0%N by lia.
    rewrite N.add_0_r, Z.pow_0_r.
    change (zgeom_sum b (Z.of_N p) N0) with 0%Z. ring.
  - apply c1_zeq_face.
    replace (s + p * N.succ k)%N with ((s + p * k) + p)%N by lia.
    rewrite (c1_prefix_block b d0 dg (s + p * k)%N p).
    assert (Hext : forall i : N, NleS i p -> ZeqS (dg (s + p * k + i)%N) (dg (s + i)%N))
      by (intros i Hi; exact (c1_periodic_telescoping dg s p k i
            (fun j H0j Hlej => Hper j H0j (c1_NleS_mul_succ p j k Hlej)) Hi)).
    pose proof (c1_block_val_ext b dg (s + p * k)%N s p Hext) as HBx.
    pose proof (IH (fun j H0j Hlej => Hper j H0j (c1_NleS_mul_succ p j k Hlej))) as IHx.
    hyp_ZeqS HBx EBx. hyp_ZeqS IHx EIH. rewrite EBx, EIH.
    replace (Z.of_N (p * N.succ k))%Z with (Z.of_N p * Z.of_N k + Z.of_N p)%Z by lia.
    replace (Z.of_N (p * k))%Z with (Z.of_N p * Z.of_N k)%Z
      by (rewrite N2Z.inj_mul; reflexivity).
    assert (Hpk0 : (0 <= Z.of_N p * Z.of_N k)%Z).
    { apply Z.mul_nonneg_nonneg;
        [destruct p as [|q]; cbn; lia | destruct k as [|q]; cbn; lia]. }
    assert (Hpp0 : (0 <= Z.of_N p)%Z) by (destruct p as [|q]; cbn; lia).
    rewrite Z.pow_add_r by assumption. rewrite zgeom_sum_succ.
    assert (HBS0 : (zgeom_sum b (Z.of_N p) k * (Z.pow b (Z.of_N p) - 1)
                  = Z.pow b (Z.of_N p * Z.of_N k) - 1)%Z).
    { pose proof (zpow_geom_sum b (Z.of_N p) Hb Hp0 k) as HZ.
      replace ((b ^ Z.of_N p - 1) * zgeom_sum b (Z.of_N p) k)%Z
        with (zgeom_sum b (Z.of_N p) k * (Z.pow b (Z.of_N p) - 1))%Z in HZ by ring.
      exact (eq_sym HZ). }
    assert (HBS : (Z.pow b (Z.of_N p * Z.of_N k)
                 = zgeom_sum b (Z.of_N p) k * (Z.pow b (Z.of_N p) - 1) + 1)%Z) by lia.
    rewrite HBS. ring.
Defined.

(* === 2. witness and the canonical exact-power theorem ==================== *)

(* Witness: for b = 10, d0 = 3, constant digit stream dg = 2 (a 1-periodic
   stream), the multiplicative identity at s = 1, p = 3, k = 2 computes
   A_7 * 999 = 32189999778 = (32 * 999 + 222) * 10^6 - 222, and the block
   cap holds on the computed value 32190 <= 100 * 999. *)
Definition c1_periodic_block_witness :
  prod (ZeqS (c1_prefix_num 10%Z 3%Z (fun _ => 2%Z) 7%N
               * (Z.pow 10%Z (Z.of_N 3%N) - 1))
             ((c1_prefix_num 10%Z 3%Z (fun _ => 2%Z) 1%N
               * (Z.pow 10%Z (Z.of_N 3%N) - 1)
               + c1_block_val 10%Z (fun _ => 2%Z) 1%N 3%N)
              * Z.pow 10%Z (Z.of_N (3 * 2)%N)
              - c1_block_val 10%Z (fun _ => 2%Z) 1%N 3%N))
       (ZleS (c1_prefix_num 10%Z 3%Z (fun _ => 2%Z) 1%N
              * (Z.pow 10%Z (Z.of_N 3%N) - 1)
              + c1_block_val 10%Z (fun _ => 2%Z) 1%N 3%N)
             (Z.pow 10%Z (Z.succ (Z.of_N 1%N)) * (Z.pow 10%Z (Z.of_N 3%N) - 1))).
Proof.
  split; unfold ZeqS, ZleS; vm_compute; exact (booleq_refl true).
Defined.

(* The canonical exact-power bound: HP1 * HP2 closes by monotone
   multiplication after splitting the exponent E + tau. *)
Theorem c1_periodic_block_exact_pow :
  forall (b d0 : Z) (dg : N -> Z) (M_num M_den : Z) (E tau s p W : N),
    (0 < b)%Z -> (0 < M_num)%Z -> (0 < M_den)%Z ->
    NleS 1%N tau -> NleS 1%N p -> NleS p W ->
    (forall j : N, NleS 0%N j -> NleS j (W - p)%N ->
       ZeqS (dg (s + j + p)%N) (dg (s + j)%N)) ->
    ZleS (Z.pow M_den (Z.of_N tau))
         (Z.pow M_num (Z.of_N tau)
          * Z.pow (Z.pow b (Z.of_N p) - 1) (Z.of_N E)) ->
    ZleS (Z.pow b (Z.of_N (tau * W)))
         (Z.pow b (Z.of_N (E * s))
          * Z.pow (Z.pow b (Z.of_N p) - 1) (Z.of_N tau)) ->
    ZleS (Z.pow M_den (Z.of_N tau) * Z.pow b (Z.of_N (tau * W)))
         (Z.pow M_num (Z.of_N tau) * Z.pow b (Z.of_N (E * s))
          * Z.pow (Z.pow b (Z.of_N p) - 1) (Z.of_N (E + tau))).
Proof.
  intros b d0 dg M_num M_den E tau s p W Hb HMn HMd Htau Hp1 HpW Hper HP1 HP2.
  apply c1_zle_face.
  hyp_ZleS HP1 HP1z. hyp_ZleS HP2 HP2z.
  assert (Ht0 : (0 <= Z.of_N tau)%Z) by (destruct tau as [|q]; cbn; lia).
  assert (HE0 : (0 <= Z.of_N E)%Z) by (destruct E as [|q]; cbn; lia).
  assert (HEp : Z.pow (Z.pow b (Z.of_N p) - 1) (Z.of_N (E + tau))
              = Z.pow (Z.pow b (Z.of_N p) - 1) (Z.of_N E)
                * Z.pow (Z.pow b (Z.of_N p) - 1) (Z.of_N tau)).
  { assert (HEa : (Z.of_N (E + tau))%Z = (Z.of_N E + Z.of_N tau)%Z)
      by (apply N2Z.inj_add).
    rewrite HEa. apply Z.pow_add_r; assumption. }
  rewrite HEp.
  assert (HA : (0 <= Z.pow M_den (Z.of_N tau))%Z)
    by (pose proof (Z.pow_pos_nonneg M_den (Z.of_N tau) HMd Ht0); lia).
  assert (HC : (0 <= Z.pow b (Z.of_N (tau * W)))%Z).
  { assert (Htw0 : (0 <= Z.of_N (tau * W))%Z)
      by (destruct (tau * W)%N as [|q]; cbn; lia).
    pose proof (Z.pow_pos_nonneg b (Z.of_N (tau * W)) Hb Htw0). lia. }
  replace (Z.pow M_num (Z.of_N tau) * Z.pow b (Z.of_N (E * s))
           * (Z.pow (Z.pow b (Z.of_N p) - 1) (Z.of_N E)
              * Z.pow (Z.pow b (Z.of_N p) - 1) (Z.of_N tau)))
    with ((Z.pow M_num (Z.of_N tau) * Z.pow (Z.pow b (Z.of_N p) - 1) (Z.of_N E))
          * (Z.pow b (Z.of_N (E * s)) * Z.pow (Z.pow b (Z.of_N p) - 1) (Z.of_N tau)))
    by ring.
  exact (Z.mul_le_mono_nonneg _ _ _ _ HA HP1z HC HP2z).
Defined.

Print Assumptions c1_periodic_block_exact_pow.
