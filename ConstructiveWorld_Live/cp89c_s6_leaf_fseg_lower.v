(* Mission. cp89 closure stage face (structural).
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith QArith List Lia Lqa.

Require Import cp89n_div_kit.
Require Import cp89c_s6_leaf_ppow.
Require Import leaf_replay.
Require Import cp89c_s6_leaf_fseg_clscan.
Require Import cp89c_s6_leaf_fseg_scans.
Require Import cp89c_s6_leaf_fseg_wfa.
Require Import cp89c_s6_leaf_fseg_wfb.
Require Import cp89c_s6_leaf_fseg_wfc.
Require Import cp89c_s6_leaf_fseg_wfd.
Require Import cp89c_s6_leaf_fseg_wfe.
Require Import cp89c_s6_leaf_fseg_cle.

Local Open Scope N_scope.
(* The Q scope is deliberately not opened: every rational operation and
   literal in this leaf is fully qualified (Qmult, Qplus, Qdiv, Qle_bool,
   (a # b)%Q), matching the data-leaf style, so that the division and
   power notations stay on the N scope. *)

(* ==================== the Set-carried Q order face ==================== *)

Inductive fsId (A : Set) (x : A) : A -> Set :=
| fsid_refl : fsId A x x.

Definition fsQleT (x y : Q) : Set := fsId bool (Qle_bool x y) true.

Lemma fsqle_of : forall x y : Q, Qle_bool x y = true -> fsQleT x y.
Proof. intros x y H. unfold fsQleT. rewrite H. apply fsid_refl. Qed.

Lemma fsqle_imp : forall x y : Q, fsQleT x y -> Qle_bool x y = true.
Proof. intros x y H. unfold fsQleT in H. inversion H. reflexivity. Qed.

(* ==================== parity helpers ==================== *)

Lemma fseg_two_divide_of_mod0 :
  forall m : N, N.modulo m 2%N = 0%N -> (2 | m)%N.
Proof.
  intros m Hm. exists (m / 2%N).
  pose proof (N.div_mod m 2%N ltac:(lia)) as Hd.
  rewrite Hm in Hd.
  rewrite N.mul_comm. lia.
Qed.

Lemma fseg_mod2_one :
  forall m : N, N.modulo m 2%N <> 0%N -> N.modulo m 2%N = 1%N.
Proof.
  intros m Hne.
  destruct (N.eq_dec (N.modulo m 2%N) 0%N) as [E0 | _];
    [exfalso; apply Hne; exact E0 |].
  assert (Hhi : (N.modulo m 2%N < 2%N)%N)
    by (apply N.mod_upper_bound; lia).
  assert (Hlo : (0 <= N.modulo m 2%N)%N) by apply N.le_0_l.
  lia.
Qed.

(* lia does not link N.of_nat to nat in this configuration, so the two
   bridges below carry nat inequalities into N explicitly. *)
Lemma fseg_zto_nat_N : forall a : N, (Z.to_nat (Z.of_N a) = N.to_nat a)%nat.
Proof.
  intros [|pz].
  - reflexivity.
  - cbn [Z.of_N N.to_nat]. rewrite Z2Nat.inj_pos. lia.
Qed.

Lemma fseg_nat_le_of_N : forall a b : N, (a <= b)%N -> (N.to_nat a <= N.to_nat b)%nat.
Proof.
  intros a b Hab.
  rewrite <- !fseg_zto_nat_N.
  apply (proj1 (Z2Nat.inj_le (Z.of_N a) (Z.of_N b) (N2Z.is_nonneg a) (N2Z.is_nonneg b))).
  apply (proj1 (N2Z.inj_le a b)).
  exact Hab.
Qed.

Lemma fseg_nat_le_N : forall n m : nat, (n <= m)%nat ->
  (N.of_nat n <= N.of_nat m)%N.
Proof.
  intros n m H.
  induction m as [|m' IH].
  - assert (En : n = 0%nat) by lia. subst n.
    cbn [N.of_nat]. apply N.le_refl.
  - destruct (Nat.eq_dec n (S m')) as [E | NE].
    + rewrite E, Nat2N.inj_succ. apply N.le_refl.
    + assert (Hle : (n <= m')%nat) by lia.
      specialize (IH Hle).
      rewrite Nat2N.inj_succ. lia.
Qed.

Lemma fseg_nat_lt_N : forall n m : nat, (n < m)%nat ->
  (N.of_nat n < N.of_nat m)%N.
Proof.
  intros n m H.
  assert (Hle : (S n <= m)%nat) by lia.
  pose proof (fseg_nat_le_N (S n) m Hle) as Hs.
  rewrite Nat2N.inj_succ in Hs.
  lia.
Qed.

Lemma fseg_neq0_of_ge2 : forall x : N, (2 <= x)%N -> x <> 0%N.
Proof.
  intros [|pz] H.
  - lia.
  - intro C. discriminate C.
Qed.

Lemma fseg_pred_nonzero : forall n : N, (2 <= n)%N -> (N.pred n <> 0)%N.
Proof.
  intros [|pz] H2 C.
  - lia.
  - destruct pz as [pz1 | pz2 |].
    + exfalso. cbn [N.pred] in C. discriminate C.
    + exfalso. cbn [N.pred] in C. discriminate C.
    + exfalso. cbn [N.pred] in H2. lia.
Qed.

Lemma fseg_prime2 : cp89c_primespec 2%N.
Proof.
  split.
  - lia.
  - intros d e Hd He Hde.
    destruct (N.eq_dec d 1%N) as [Ed1 | NE1].
    { left. rewrite Ed1. reflexivity. }
    destruct (N.eq_dec e 1%N) as [Ee1 | NE1e].
    { right. rewrite Ee1. reflexivity. }
    exfalso.
    assert (Hge : (2 * 2 <= d * e)%N) by (apply N.mul_le_mono; lia).
    rewrite Hde in Hge. lia.
Qed.

(* ==================== the prime-power search kit ==================== *)

(* The kit definitions fseg_spf_odd, fseg_spf, fseg_strip_f and fseg_ispp
   live in cp89c_s6_leaf_fseg_scans and are imported above; this section
   carries their correctness proofs. *)

(* the common contradiction core: m = q*e, e | m with 2 <= e and the
   small-divisor invariant, under m < d^2 *)
Lemma fseg_small_factor :
  forall (m d e q : N), (2 <= m)%N -> (2 <= e)%N -> (d <= e)%N ->
  (m = q * e)%N -> (e < m)%N -> (m < d * d)%N -> (2 <= q)%N /\ (q < d)%N.
Proof.
  intros m d e q Hm He Hgt Hq Hem Hlt.
  assert (Hq2 : (2 <= q)%N).
  { destruct (N.eq_dec q 1%N) as [E1 | NE1].
    { exfalso. rewrite E1, N.mul_1_l in Hq. lia. }
    destruct (N.eq_dec q 0%N) as [E0 | NE0].
    { exfalso. rewrite E0, N.mul_0_l in Hq. lia. }
    assert (Hq0 : (0 <= q)%N) by apply N.le_0_l.
    lia. }
  assert (Hqd : (q < d)%N).
  { assert (Hde1 : (q * d <= q * e)%N) by (apply N.mul_le_mono_l; lia).
    assert (Hlt2 : (q * d < d * d)%N) by lia.
    destruct (N.le_gt_cases d q) as [Hc | Hc]; [exfalso | exact Hc].
    assert (Hle2 : (d * d <= q * d)%N) by (apply N.mul_le_mono_r; lia).
    lia. }
  split; [exact Hq2 | exact Hqd].
Qed.

Lemma fseg_spf_odd_correct :
  forall (fuel : nat) (d m : N), (2 <= m)%N -> (2 <= d)%N ->
  N.modulo d 2%N = 1%N ->
  (forall e, (2 <= e)%N -> (e < d)%N -> ~ (e | m)%N) ->
  (m < (d + 2 * N.of_nat fuel) * (d + 2 * N.of_nat fuel))%N ->
  (fseg_spf_odd fuel d m = m /\
   (forall e, (2 <= e)%N -> (e < m)%N -> ~ (e | m)%N))
  \/ ((2 <= fseg_spf_odd fuel d m)%N /\
      (fseg_spf_odd fuel d m < d + 2 * N.of_nat fuel)%N /\
      (fseg_spf_odd fuel d m | m)%N /\
      (forall e, (2 <= e)%N -> (e < fseg_spf_odd fuel d m)%N -> ~ (e | m)%N)).
Proof.
  induction fuel as [|f IH]; intros d m Hm Hd Hd2 Hlow Hguard.
  - left. split; [reflexivity |].
    intros e He Hem Hdvm.
    destruct (N.le_gt_cases e d) as [Hed | Hgt].
    + destruct (N.eq_dec e d) as [Eed | NEed].
      * exfalso.
        destruct Hdvm as [q Hq].
        destruct (fseg_small_factor m d e q Hm He (eq_ind_r (fun x => (d <= x)%N) (N.le_refl d) Eed)
          Hq Hem ltac:(cbn [N.of_nat] in Hguard; lia)) as [Hq2 Hqd].
        exact (Hlow q Hq2 Hqd ltac:(exists e; rewrite N.mul_comm; exact Hq)).
      * exfalso. exact (Hlow e He ltac:(lia) Hdvm).
    + exfalso.
      destruct Hdvm as [q Hq].
      destruct (fseg_small_factor m d e q Hm He ltac:(lia) Hq Hem
        ltac:(cbn [N.of_nat] in Hguard; lia)) as [Hq2 Hqd].
      exact (Hlow q Hq2 Hqd ltac:(exists e; rewrite N.mul_comm; exact Hq)).
  - cbn [fseg_spf_odd].
    destruct (N.ltb m (N.mul d d)) eqn:Ex.
    + apply N.ltb_lt in Ex.
      left. split; [reflexivity |].
      intros e He Hem Hdvm.
      destruct (N.le_gt_cases e d) as [Hed | Hgt].
      * destruct (N.eq_dec e d) as [Eed | NEed].
        -- exfalso.
           destruct Hdvm as [q Hq].
           destruct (fseg_small_factor m d e q Hm He (eq_ind_r (fun x => (d <= x)%N) (N.le_refl d) Eed)
             Hq Hem Ex) as [Hq2 Hqd].
           exact (Hlow q Hq2 Hqd ltac:(exists e; rewrite N.mul_comm; exact Hq)).
        -- exfalso. exact (Hlow e He ltac:(lia) Hdvm).
      * exfalso.
        destruct Hdvm as [q Hq].
        destruct (fseg_small_factor m d e q Hm He ltac:(lia) Hq Hem Ex) as [Hq2 Hqd].
        exact (Hlow q Hq2 Hqd ltac:(exists e; rewrite N.mul_comm; exact Hq)).
    + destruct (N.eqb (N.modulo m d) 0%N) eqn:Ed.
      * apply N.eqb_eq in Ed.
        assert (Hdm : m = d * (m / d%N) + 0%N).
        { pose proof (N.div_mod m d ltac:(lia)) as Hdm0.
          rewrite Ed in Hdm0. exact Hdm0. }
        right.
        split; [lia | split; [lia | split; [exists (m / d%N); rewrite N.mul_comm; lia |]]].
        intros e He Hed Hdvm. exfalso. exact (Hlow e He Hed Hdvm).
      * apply N.eqb_neq in Ed.
        assert (Hdm : d = 2%N * (d / 2%N) + 1%N).
        { pose proof (N.div_mod d 2%N ltac:(lia)) as Hdv.
          rewrite Hd2 in Hdv. exact Hdv. }
        assert (Hd2' : N.modulo (N.succ (N.succ d)) 2%N = 1%N).
        { replace (N.succ (N.succ d)) with (1%N + (d / 2%N + 1%N) * 2%N)%N
            by lia.
          rewrite N.Div0.mod_add by lia.
          reflexivity. }
        assert (Hlow' : (forall e, (2 <= e)%N -> (e < N.succ (N.succ d))%N ->
                         ~ (e | m)%N)).
        { intros e He Hed2 Hdvm.
          destruct (N.eq_dec e d) as [E | NE].
          - rewrite E in Hdvm. exfalso. apply Ed.
            destruct Hdvm as [q Hq]. rewrite Hq, N.mod_mul by lia. reflexivity.
          - destruct (N.eq_dec e (N.succ d)) as [E2 | NE2].
            + exfalso.
              rewrite E2 in Hdvm.
              assert (H2sd : (2 | N.succ d)%N).
              { exists (d / 2%N + 1). lia. }
              apply (Hlow 2%N ltac:(lia) ltac:(lia)).
              apply N.divide_trans with (N.succ d);
                [exact H2sd | exact Hdvm].
            + apply (Hlow e He ltac:(lia) Hdvm). }
        assert (Hgd : (m < (N.succ (N.succ d)
                            + 2 * N.of_nat f)
                           * (N.succ (N.succ d) + 2 * N.of_nat f))%N)
          by (rewrite Nat2N.inj_succ in Hguard; lia).
        destruct (IH (N.succ (N.succ d)) m Hm ltac:(lia) Hd2' Hlow' Hgd)
          as [Hleft | Hright].
        { destruct Hleft as [Eres Hres]. left. split; [exact Eres | exact Hres]. }
        { destruct Hright as [H1 [H2 [H3 H4]]].
          right. split; [exact H1 | split; [lia | split; [exact H3 |]]].
          intros e0 He0 He0s Hdvm.
          destruct (N.le_gt_cases e0 d) as [Hc | Hc].
          -- destruct (N.eq_dec e0 d) as [E0d | NE0d].
             ++ exfalso. rewrite E0d in Hdvm.
                destruct Hdvm as [q Hq].
                apply Ed.
                rewrite Hq, N.mod_mul by lia. reflexivity.
             ++ exfalso. exact (Hlow e0 He0 ltac:(lia) Hdvm).
          -- assert (He1 : e0 = d \/ e0 = N.succ d
                            \/ (d + 2 <= e0 < d + 2 * N.of_nat (S f))%N)
               by lia.
             destruct He1 as [E | [E | Hc2]].
             ** exfalso. apply Ed.
                rewrite E in Hdvm.
                destruct Hdvm as [q Hq].
                rewrite Hq, N.mod_mul by lia. reflexivity.
             ** exfalso.
                rewrite E in Hdvm.
                assert (H2sd : (2 | N.succ d)%N).
                { exists (d / 2%N + 1). lia. }
                apply (Hlow 2%N ltac:(lia) ltac:(lia)).
                apply N.divide_trans with (N.succ d);
                  [exact H2sd | exact Hdvm].
             ** exact (H4 e0 He0 He0s Hdvm). }
Qed.

(* the caller-side facts of fseg_spf on the scan domain *)
Lemma fseg_spf_props :
  forall m : N, (2 <= m)%N -> (m < 100489)%N ->
  (2 <= fseg_spf m <= m)%N /\
  ((fseg_spf m | m)%N
   \/ (fseg_spf m = m /\ (forall e, (2 <= e)%N -> (e < m)%N -> ~ (e | m)%N))) /\
  (forall e, (2 <= e)%N -> (e < fseg_spf m)%N -> ~ (e | m)%N).
Proof.
  intros m Hm Hguard.
  unfold fseg_spf.
  destruct (N.eqb (N.modulo m 2%N) 0%N) eqn:E2.
  - apply N.eqb_eq in E2.
    assert (H2m : (2 | m)%N) by (apply (fseg_two_divide_of_mod0 m E2)).
    repeat split; [lia | lia | left; exact H2m |].
    intros e He Hes. exfalso. lia.
  - apply N.eqb_neq in E2.
    assert (H2n : ~ (2 | m)%N).
    { intros Hd. apply E2.
      destruct Hd as [k Hk].
      rewrite Hk, N.mod_mul by lia. reflexivity. }
    assert (Hd2 : N.modulo 3%N 2%N = 1%N) by reflexivity.
    destruct (fseg_spf_odd_correct 158 3%N m Hm ltac:(lia) Hd2
      ltac:(intros e0 He0 He0d Hdvm; exfalso;
            assert (Ee : e0 = 2%N) by lia; subst e0; exact (H2n Hdvm))) as
      [Hleft | Hright];
      [ lia | | ].
    + destruct Hleft as [Eres Hres]. repeat split.
      * rewrite Eres. lia.
      * rewrite Eres. lia.
      * right. split; [exact Eres | exact Hres].
      * intros e He Hes. rewrite Eres in Hes. exact (Hres e He Hes).
    + destruct Hright as [H1 [H2 [H3 H4]]].
      assert (Hrle : (fseg_spf_odd 158 3%N m <= m)%N).
      { pose proof H3 as H3'.
        destruct H3' as [w Hw].
        rewrite N.mul_comm in Hw.
        assert (Hrw : (fseg_spf_odd 158 3%N m * 1
                       <= fseg_spf_odd 158 3%N m * w)%N)
          by (apply N.mul_le_mono_l; lia).
        rewrite N.mul_1_r in Hrw. lia. }
      repeat split; [lia | lia | left; exact H3 | exact H4].
Qed.

Lemma fseg_strip_ok :
  forall (fuel : nat) (m l : N), (2 <= l)%N -> fseg_strip_f fuel m l = true ->
  exists e : N, (e <= N.of_nat fuel)%N /\ m = N.pow l e.
Proof.
  induction fuel as [|f IH]; intros m l Hl Htrue.
  - discriminate Htrue.
  - cbn [fseg_strip_f] in Htrue.
    destruct (N.eqb m 1%N) eqn:E1.
    + apply N.eqb_eq in E1. exists 0%N. rewrite N.pow_0_r.
      split; [cbn; lia | exact E1].
    + destruct (N.eqb (N.modulo m l) 0%N) eqn:Ed.
      * apply N.eqb_eq in Ed.
        destruct (IH (N.div m l) l Hl Htrue) as [e [He Hem]].
        exists (N.succ e). split.
        { rewrite Nat2N.inj_succ. cbn [N.of_nat]. lia. }
        { rewrite cp89c_pow_succ.
          rewrite (N.div_mod m l) by (destruct l as [|lz]; [lia |]; lia).
          rewrite Ed. rewrite Hem. lia. }
      * discriminate Htrue.
Qed.

(* the N-exponent forms of the strip, base-mono and two-pow facts *)


(* every divisor of p^e is a power p^s with s <= e *)
Lemma fseg_divisor_ppow :
  forall (p : N) (e : N), cp89c_primespec p ->
  forall d : N, (d | N.pow p e)%N ->
  exists s : N, (s <= e)%N /\ d = N.pow p s.
Proof.
  intros p e Hp.
  induction e as [|e IH] using N.peano_ind; intros d Hd.
  - exists 0%N. rewrite N.pow_0_r in Hd.
    apply N.divide_1_r in Hd. split; [lia | exact Hd].
  - destruct (cp89_divisor_pp p (N.succ e) d Hp Hd) as [H1 | H2].
    + exists 0%N. split; [lia | exact H1].
    + assert (Hp2 : (2 <= p)%N) by (destruct Hp as [Hp2 _]; exact Hp2).
      destruct Hd as [u Hu].
      destruct H2 as [t Ht].
      assert (Hdt : (t | N.pow p e)%N).
      { apply (cp89_div_cancel_l p); [lia |].
        exists u.
        rewrite Ht, cp89c_pow_succ in Hu.
        rewrite Hu. ring. }
      destruct (IH t Hdt) as [s [Hs Hds]].
      exists (N.succ s). split.
      * lia.
      * rewrite Ht, Hds, cp89c_pow_succ, N.mul_comm. reflexivity.
Qed.
Lemma fseg_spf_prime_pow :
  forall (p k : N), cp89c_primespec p -> (1 <= k)%N ->
  (N.pow p k <= 99999)%N -> fseg_spf (N.pow p k) = p.
Proof.
  intros p k Hp Hk Hm.
  destruct (N.eq_dec p 2%N) as [E2 | NE2].
  - rewrite E2.
    replace k with (N.succ (N.pred k)) at 1
      by (apply N.succ_pred; lia).
    unfold fseg_spf.
    rewrite cp89c_pow_succ, N.mul_comm, N.mod_mul by lia.
    reflexivity.
  - assert (Hp2 : (2 <= p)%N) by (destruct Hp as [H _]; exact H).
    assert (Hmo : N.modulo p 2%N = 1%N).
    { destruct (N.eq_dec (N.modulo p 2%N) 1%N) as [E1 | NE1]; [exact E1 |].
      destruct (N.eq_dec (N.modulo p 2%N) 0%N) as [E0 | NE0].
      + exfalso.
        apply NE1.
        assert (H2p : (2 | p)%N) by (apply (fseg_two_divide_of_mod0 p E0)).
        destruct (cp89n_divisor_of_prime p 2%N Hp H2p) as [H1 | H1].
        * lia.
        * rewrite H1 in NE1.
          assert (E22 : N.modulo 2%N 2%N = 0%N) by reflexivity.
          lia.
      + exfalso.
        assert (Hhi : (N.modulo p 2%N < 2%N)%N) by (apply N.mod_upper_bound; lia).
        assert (Hlo : (0 <= N.modulo p 2%N)%N) by apply N.le_0_l.
        lia. }
    assert (Hmp : (2 <= N.pow p k)%N).
    { pose proof (N.pow_le_mono_r p 1%N k ltac:(lia) Hk) as Hp1.
      rewrite N.pow_1_r in Hp1. lia. }
    assert (Hpno : ~ (2 | N.pow p k)%N).
    { intros Hd.
      destruct (cp89n_prime_divides_pow p Hp k 2%N fseg_prime2 Hd)
        as [H1 | H1].
      - exfalso. rewrite H1 in Hmo. lia.
      - exfalso. rewrite H1 in Hmo.
        assert (E22 : N.modulo 2%N 2%N = 0%N) by reflexivity.
        lia. }
    unfold fseg_spf.
    destruct (N.eqb (N.modulo (N.pow p k) 2%N) 0%N) eqn:Ep.
    + exfalso.
      apply Hpno. apply (fseg_two_divide_of_mod0 (N.pow p k)).
      apply N.eqb_eq. exact Ep.
    + assert (Hlowinv :
        (forall e, (2 <= e)%N -> (e < 3%N)%N -> ~ (e | N.pow p k)%N)).
      { intros e He He3 Hdvm. exfalso.
        assert (Ee : e = 2%N) by lia. subst e. exact (Hpno Hdvm). }
      destruct (fseg_spf_odd_correct 158 3%N (N.pow p k) Hmp
        ltac:(lia) ltac:(reflexivity) Hlowinv) as [Hleft | Hright];
        [ lia | | ].
      * destruct (N.le_gt_cases k 1%N) as [Hc | Hc].
        -- assert (Ek : k = 1%N) by lia.
           rewrite Ek in Hleft |- *.
           rewrite N.pow_1_r in Hleft |- *.
           destruct Hleft as [Eres _]. exact Eres.
        -- exfalso.
           destruct Hleft as [_ Hres].
           assert (Hlt2 : (p < N.pow p k)%N).
           { pose proof (proj1 (N.pow_lt_mono_r_iff p 1%N k ltac:(lia))) as Hpm2.
             assert (Hn1 : (1 < k)%N) by lia.
             rewrite N.pow_1_r in Hpm2.
             apply Hpm2. exact Hn1. }
           apply (Hres p ltac:(lia) Hlt2).
           exists (N.pow p (N.pred k)).
           replace k with (N.succ (N.pred k)) at 1
             by (apply N.succ_pred; lia).
           rewrite cp89c_pow_succ, N.mul_comm. reflexivity.
      * destruct Hright as [H1 [H2 [H3 H4]]].
        destruct (fseg_divisor_ppow p k Hp
          (fseg_spf_odd 158 3%N (N.pow p k)) H3)
          as [s [Hs Hse]].
        destruct (N.eq_dec s 0%N) as [Es0 | NEs0].
        -- exfalso. rewrite Es0, N.pow_0_r in Hse. rewrite Hse in H1. lia.
        -- destruct (N.le_gt_cases s 1%N) as [Hc | Hc].
           ++ assert (Hs1 : s = 1%N) by lia.
              rewrite Hs1, N.pow_1_r in Hse. exact Hse.
           ++ exfalso.
              assert (Hplt : (p < N.pow p s)%N).
              { pose proof (proj1 (N.pow_lt_mono_r_iff p 1%N s ltac:(lia))) as Hpm2.
                assert (Hn1 : (1 < s)%N) by lia.
                rewrite N.pow_1_r in Hpm2.
                apply Hpm2. exact Hn1. }
              rewrite <- Hse in Hplt.
              apply (H4 p ltac:(lia) Hplt).
              exists (N.pow p (N.pred k)).
              replace k with (N.succ (N.pred k)) at 1
                by (apply N.succ_pred; lia).
              rewrite cp89c_pow_succ, N.mul_comm. reflexivity.
Qed.

Lemma fseg_ispp_true_ppow :
  forall m : N, (m <= 99999)%N -> fseg_ispp m = true ->
  (2 <= m)%N /\ exists e : N, (1 <= e)%N /\ m = N.pow (fseg_spf m) e.
Proof.
  intros m Hb Ht.
  unfold fseg_ispp in Ht.
  destruct m as [|pz]; [discriminate Ht |].
  destruct (N.ltb (Npos pz) 2%N) eqn:El.
  - discriminate Ht.
  - apply N.ltb_ge in El.
    assert (Hm2 : (2 <= Npos pz)%N) by lia.
    assert (Hst : fseg_strip_f 17 (Npos pz) (fseg_spf (Npos pz)) = true)
      by exact Ht.
    assert (Hspb : (2 <= fseg_spf (Npos pz) <= Npos pz)%N).
    { assert (Hgd : (Npos pz < 100489)%N) by lia.
      apply (proj1 (fseg_spf_props (Npos pz) Hm2 Hgd)). }
    destruct (fseg_strip_ok 17 (Npos pz) (fseg_spf (Npos pz)) (proj1 Hspb)
      Hst) as [e [He Hem]].
    destruct (N.eq_dec e 0%N) as [Ee0 | Ee0].
    { exfalso. rewrite Ee0, N.pow_0_r in Hem. lia. }
    { split; [exact Hm2 |].
      exists e.
      cbn [N.of_nat] in He.
      split; [lia | exact Hem]. }
Qed.

Lemma fseg_ispp_unfold : forall m : N, (2 <= m)%N ->
  fseg_ispp m = fseg_strip_f 17 m (fseg_spf m).
Proof.
  intros [|pz] Hm.
  - lia.
  - unfold fseg_ispp.
    rewrite (proj2 (N.ltb_ge (Npos pz) 2%N) Hm).
    reflexivity.
Qed.

Lemma fseg_pow_base_mono_N :
  forall (a b k : N), (a <= b)%N -> (N.pow a k <= N.pow b k)%N.
Proof.
  intros a b k Hab.
  induction k as [|k IH] using N.peano_ind.
  - rewrite !N.pow_0_r. apply N.le_refl.
  - rewrite !cp89c_pow_succ.
    apply N.mul_le_mono; [exact Hab | exact IH].
Qed.

Lemma fseg_strip_pow_N :
  forall (fuel : nat) (l k : N), (2 <= l)%N ->
  (k < N.of_nat fuel)%N -> fseg_strip_f fuel (N.pow l k) l = true.
Proof.
  induction fuel as [|fuel' IH].
  - intros l k Hl Hklt. cbn [N.of_nat] in Hklt.
    assert (Hk0 : (0 <= k)%N) by apply N.le_0_l.
    exfalso. lia.
  - intros l k Hl Hklt.
    destruct (N.eq_dec k 0%N) as [Ek | NEk].
    + rewrite Ek, N.pow_0_r. cbn [fseg_strip_f]. reflexivity.
    + assert (Hks : (N.succ (N.pred k) = k)%N)
        by (apply N.succ_pred; lia).
      assert (Hlt' : (N.pred k < N.of_nat fuel')%N).
      { rewrite Nat2N.inj_succ in Hklt.
        replace (N.succ (N.of_nat fuel')) with (N.of_nat fuel' + 1)%N
          in Hklt by exact (N.add_1_r (N.of_nat fuel')).
        replace (N.succ (N.pred k)) with (N.pred k + 1)%N in Hklt
          by exact (N.add_1_r (N.pred k)).
        lia. }
      replace k with (N.succ (N.pred k)) in Hklt by exact Hks.
      replace k with (N.succ (N.pred k)) by exact Hks.
      cbn [fseg_strip_f].
      rewrite !cp89c_pow_succ.
      destruct (N.eqb (N.mul l (N.pow l (N.pred k))) 1%N) eqn:E1.
      * exfalso.
        assert (H2 : (2 <= N.mul l (N.pow l (N.pred k)))%N).
        { apply (N.mul_le_mono 2%N l 1%N (N.pow l (N.pred k))).
          - lia.
          - assert (Hp0 : (1 <= N.pow l (N.pred k))%N).
            { assert (Hne : l <> 0%N) by lia.
              assert (Hle0 : (0 <= N.pred k)%N) by apply N.le_0_l.
              pose proof (N.pow_le_mono_r l 0%N (N.pred k) Hne Hle0) as Hpz.
              rewrite N.pow_0_r in Hpz. exact Hpz. }
            exact Hp0. }
        apply N.eqb_eq in E1. lia.
      * destruct (N.eqb (N.modulo (N.mul l (N.pow l (N.pred k))) l) 0%N)
          eqn:Ed.
        { rewrite N.mul_comm, N.div_mul by lia.
          apply (IH l (N.pred k) Hl Hlt'). }
        { exfalso. apply N.eqb_neq in Ed.
          assert (Hmod0 : N.modulo (N.mul l (N.pow l (N.pred k))) l = 0%N).
          { rewrite N.mul_comm, N.mod_mul by lia. reflexivity. }
          apply Ed. exact Hmod0. }
Qed.

Lemma fseg_two_pow17_N :
  forall (p k : N), (2 <= p)%N ->
  (N.pow p k <= 99999)%N -> (k <= 16)%N.
Proof.
  intros p k Hp Hm.
  destruct (N.le_gt_cases k 16%N) as [Hc | Hc]; [exact Hc |].
  exfalso.
  assert (Hn : (17 <= k)%N) by lia.
  assert (H1 : (N.pow 2%N 17%N <= N.pow 2%N k)%N)
    by exact (N.pow_le_mono_r 2%N 17%N k ltac:(lia) Hn).
  assert (H2 : (N.pow 2%N k <= N.pow p k)%N)
    by (apply fseg_pow_base_mono_N; lia).
  assert (H13 : (N.pow 2%N 17%N = 131072%N)%N) by (vm_compute; reflexivity).
  rewrite H13 in H1. lia.
Qed.

Lemma fseg_ispp_powl_true :
  forall (p k : N), cp89c_primespec p -> (1 <= k)%N ->
  (N.pow p k <= 99999)%N -> fseg_ispp (N.pow p k) = true.
Proof.
  intros p k Hp Hk Hm.
  assert (Hs : fseg_spf (N.pow p k) = p)
    by exact (fseg_spf_prime_pow p k Hp Hk Hm).
  assert (Hp2 : (2 <= p)%N) by (destruct Hp as [Hp2 _]; exact Hp2).
  pose proof (fseg_two_pow17_N p k Hp2 Hm) as Hb.
  assert (Hm2 : (2 <= N.pow p k)%N).
  { pose proof (N.pow_le_mono_r p 1%N k ltac:(lia) Hk) as Hp1.
    rewrite N.pow_1_r in Hp1. lia. }
  rewrite fseg_ispp_unfold by exact Hm2.
  rewrite Hs.
  apply fseg_strip_pow_N; [exact Hp2 | lia].
Qed.

(* ==================== lcm monotonicity and divisor tools ==================== *)

Lemma fseg_lcm_upto_mono :
  forall a b : N, (a <= b)%N -> (lcm_upto a | lcm_upto b)%N.
Proof.
  intros a b Hab.
  induction b as [|b IH] using N.peano_ind.
  - assert (Ea : a = 0%N) by lia. subst a.
    unfold lcm_upto. apply N.divide_1_l.
  - destruct (N.eq_dec a (N.succ b)) as [Ea | NEa].
    + rewrite Ea. apply N.divide_refl.
    + assert (Hle : (a <= b)%N) by lia.
      rewrite cp89_lcm_upto_succ.
      apply N.divide_trans with (lcm_upto b);
        [apply IH; exact Hle | apply N.divide_lcm_l].
Qed.

(* the gcd of lcm_upto (pred (p^e)) and p^e is exactly p^(e-1) *)
Lemma fseg_gcd_ppow_pred :
  forall (p : N) (e : N), cp89c_primespec p -> (1 <= e)%N ->
  N.gcd (lcm_upto (N.pred (N.pow p e))) (N.pow p e) = N.pow p (N.pred e).
Proof.
  intros p e Hp He.
  assert (Hp2 : (2 <= p)%N) by (destruct Hp as [H _]; exact H).
  assert (Hnz : N.pow p (N.pred e) <> 0%N)
    by (apply N.pow_nonzero; lia).
  assert (Hq : (N.pow p (N.pred e) * p = N.pow p e)%N).
  { assert (Heq : e = N.succ (N.pred e)) by lia.
    rewrite Heq at 2.
    rewrite cp89c_pow_succ, N.mul_comm. reflexivity. }
  assert (Ha : (N.pow p (N.pred e)
                | lcm_upto (N.pred (N.pow p e)))%N).
  { assert (Hle : (N.pow p (N.pred e)
                   <= N.pred (N.pow p e))%N).
    { destruct (N.eq_dec (N.pred e) 0%N) as [E0 | NE0].
      - rewrite E0, N.pow_0_r.
        pose proof (N.succ_pred (N.pow p e) ltac:(apply N.pow_nonzero; lia)) as Hsp.
        lia.
      - assert (Hge : (N.pow p (N.pred e) * 2
                       <= N.pow p (N.pred e) * p)%N)
          by (apply N.mul_le_mono_l; lia).
        pose proof (N.succ_pred (N.pow p e) ltac:(apply N.pow_nonzero; lia)) as Hsp.
        rewrite Hq in Hge. lia. }
    apply divide_lcm_upto; [lia | exact Hle]. }
  assert (Hb : ~ (N.pow p e | lcm_upto (N.pred (N.pow p e)))%N)
    by exact (cp89_ppow_notdivides_below p e Hp He).
  assert (Hgp : (N.pow p (N.pred e)
                 | N.gcd (lcm_upto (N.pred (N.pow p e))) (N.pow p e))%N).
  { apply N.gcd_greatest; [exact Ha |].
    apply cp89_pow_divide_mono. lia. }
  assert (Hgq : (N.gcd (lcm_upto (N.pred (N.pow p e))) (N.pow p e)
                 | N.pow p e)%N) by apply N.gcd_divide_r.
  destruct (fseg_divisor_ppow p e Hp
    (N.gcd (lcm_upto (N.pred (N.pow p e))) (N.pow p e)) Hgq)
    as [s [Hs Hgs]].
  assert (Hse : (s <= N.pred e)%N).
  { destruct (N.le_gt_cases s (N.pred e)) as [Hc | Hc]; [exact Hc |].
    exfalso.
    assert (Hpow : (N.pow p e | N.pow p s)%N)
      by (apply cp89_pow_divide_mono; lia).
    assert (Hglcm : (N.gcd (lcm_upto (N.pred (N.pow p e))) (N.pow p e)
                     | lcm_upto (N.pred (N.pow p e)))%N)
      by apply N.gcd_divide_l.
    rewrite Hgs in Hglcm.
    exact (Hb (N.divide_trans (N.pow p e) (N.pow p s)
      (lcm_upto (N.pred (N.pow p e))) Hpow Hglcm)). }
  assert (Eg : N.gcd (lcm_upto (N.pred (N.pow p e))) (N.pow p e)
               = N.pow p (N.pred e)).
  { rewrite Hgs. apply N.divide_antisym.
    - apply cp89_pow_divide_mono. lia.
    - rewrite Hgs in Hgp. exact Hgp. }
  exact Eg.
Qed.

(* coprime divisors combine: a | A, b | A, gcd a b = 1 gives a*b | A *)
Lemma fseg_coprime_combine :
  forall a b A : N, (a | A)%N -> (b | A)%N -> N.gcd a b = 1%N ->
  (a * b | A)%N.
Proof.
  intros a b A Ha Hb Hg.
  destruct Ha as [u Hu].
  assert (Hbu : (b | u)%N).
  { apply (cp89_gauss_coprime b a u).
    - rewrite N.gcd_comm. exact Hg.
    - destruct Hb as [v0 Hv0].
      exists v0. rewrite <- Hv0, N.mul_comm, <- Hu. reflexivity. }
  destruct Hbu as [v Hv].
  assert (Hfin : (A = v * (a * b))%N).
  { replace (v * (a * b))%N with ((v * b) * a)%N by ring.
    rewrite <- Hv, <- Hu. reflexivity. }
  exists v. exact Hfin.
Qed.

(* every non-prime-power m in [2, 99999] divides lcm_upto (pred m) *)
Lemma fseg_nonpp_div_aux :
  forall n : N, (forall k : N, (k < n)%N -> (2 <= k)%N -> (k <= 99999)%N ->
                   fseg_ispp k = false -> (k | lcm_upto (N.pred k))%N) ->
  (2 <= n)%N -> (n <= 99999)%N -> fseg_ispp n = false ->
  (n | lcm_upto (N.pred n))%N.
Proof.
  intros n IH H2n Hb Hnp.
  destruct (cp89c_prime_divisor n H2n) as [p [Hp Hpn]].
  destruct (cp89_pex_exists p Hp n n ltac:(lia) (N.le_refl n))
    as [fd Hfd].
  destruct Hfd as [Hfd1 Hfd2].
  destruct (cp89_pex_split p fd n Hp (conj Hfd1 Hfd2) ltac:(lia))
    as [Hsplit Hpt].
  destruct (N.eq_dec (n / N.pow p fd) 1%N) as [Et1 | NEt1].
  - exfalso.
    rewrite Et1, N.mul_1_r in Hsplit.
    destruct (N.eq_dec fd 0%N) as [Efd | NEfd].
    { rewrite Efd, N.pow_0_r in Hsplit. rewrite Hsplit in H2n. lia. }
    rewrite Hsplit in Hnp.
    rewrite (fseg_ispp_powl_true p fd Hp ltac:(lia)
      ltac:(rewrite Hsplit in Hb; exact Hb)) in Hnp.
    discriminate Hnp.
  - assert (Hpos : (1 <= n / N.pow p fd)%N).
    { destruct (N.eq_dec (n / N.pow p fd) 0%N) as [E0 | E0].
      - exfalso. rewrite E0, N.mul_0_r in Hsplit. rewrite Hsplit in H2n. lia.
      - assert (Hne : n / N.pow p fd <> 0%N) by lia.
        assert (Hne2 : n / N.pow p fd <> 1%N) by lia.
        destruct (N.le_gt_cases (n / N.pow p fd) 1%N) as [Hc | Hc].
        + exfalso. apply Hne2. lia.
        + lia. }
    assert (Ht2 : (2 <= n / N.pow p fd)%N) by lia.
    assert (Hfdge : (1 <= fd)%N).
    { destruct (N.eq_dec fd 0%N) as [Efd | NEfd].
      - exfalso.
        rewrite Efd, cp89c_pow_succ, N.pow_0_r, N.mul_1_r in Hfd2.
        exact (Hfd2 Hpn).
      - lia. }
    assert (Hp2 : (2 <= p)%N) by (pose proof Hp as [Hp2 _]; exact Hp2).
    assert (Hpn0 : p <> 0%N) by (intro C; rewrite C in Hp2; lia).
    assert (Htn : (n / N.pow p fd < n)%N).
    { assert (Hpf2 : (2 <= N.pow p fd)%N).
      { pose proof (N.pow_le_mono_r p 1%N fd Hpn0 Hfdge) as Hp1.
        rewrite N.pow_1_r in Hp1. lia. }
      nia. }
    assert (Htb : (n / N.pow p fd <= 99999)%N) by lia.
    assert (Hns : N.succ (N.pred n) = n) by (apply N.succ_pred; lia).
    assert (Htle : (n / N.pow p fd <= N.pred n)%N) by lia.
    assert (H22 : (2 * N.pow p fd <= n)%N).
    { rewrite Hsplit, (N.mul_comm (N.pow p fd) (n / N.pow p fd)).
      apply (N.mul_le_mono_r 2%N (n / N.pow p fd) (N.pow p fd)).
      lia. }
    assert (Hpfle : (N.pow p fd <= N.pred n)%N) by lia.
    assert (Hg1 : N.gcd (N.pow p fd) (n / N.pow p fd) = 1%N).
    { destruct (cp89_divisor_pp p fd (N.gcd (N.pow p fd) (n / N.pow p fd)) Hp
        (N.gcd_divide_l (N.pow p fd) (n / N.pow p fd))) as [H1 | H2].
      - exact H1.
      - exfalso. apply Hpt.
        apply N.divide_trans with (N.gcd (N.pow p fd) (n / N.pow p fd));
          [exact H2 | apply N.gcd_divide_r]. }
    destruct (fseg_ispp (n / N.pow p fd)) eqn:Eit.
    + rewrite Hsplit.
      assert (Hns' : (N.pred n + 1 = n)%N).
      { rewrite (N.add_1_r (N.pred n)).
        apply N.succ_pred.
        lia. }
      assert (Hsprod : (N.succ (N.pred (N.pow p fd * (n / N.pow p fd)))
                        = N.pow p fd * (n / N.pow p fd))%N).
      { apply N.succ_pred.
        assert (Hprod2 : (2 <= N.pow p fd * (n / N.pow p fd))%N) by nia.
        apply (fseg_neq0_of_ge2 _ Hprod2). }
      rewrite <- N.add_1_r in Hsprod.
      assert (Hpd : (N.pred (N.pow p fd * (n / N.pow p fd)) = N.pred n)%N).
      { rewrite Hsplit in Hsprod. lia. }
      destruct (fseg_ispp_true_ppow _ Htb Eit) as [_ [s [Hs1 Hts]]].
      destruct s as [|s'].
      { exfalso. rewrite N.pow_0_r in Hts. rewrite Hts in Ht2. lia. }
      rewrite Hpd.
      apply (fseg_coprime_combine (N.pow p fd) (n / N.pow p fd)
               (lcm_upto (N.pred n))).
      * apply divide_lcm_upto; [lia | exact Hpfle].
      * apply divide_lcm_upto; [lia | exact Htle].
      * exact Hg1.
    + pose proof (IH _ Htn Ht2 Htb Eit) as tdiv.
      assert (Hsx : (N.pred (n / N.pow p fd) + 1 = n / N.pow p fd)%N).
      { rewrite (N.add_1_r (N.pred (n / N.pow p fd))).
        apply N.succ_pred.
        apply (fseg_neq0_of_ge2 _ Ht2). }
      assert (Hns' : (N.pred n + 1 = n)%N).
      { rewrite (N.add_1_r (N.pred n)).
        apply N.succ_pred.
        apply (fseg_neq0_of_ge2 _ H2n). }
      assert (Hmono : (N.pred (n / N.pow p fd) <= N.pred n)%N) by lia.
      assert (Hsprod : (N.succ (N.pred (N.pow p fd * (n / N.pow p fd)))
                        = N.pow p fd * (n / N.pow p fd))%N).
      { apply N.succ_pred.
        assert (Hprod2 : (2 <= N.pow p fd * (n / N.pow p fd))%N) by nia.
        apply (fseg_neq0_of_ge2 _ Hprod2). }
      rewrite <- N.add_1_r in Hsprod.
      assert (Hpd : (N.pred (N.pow p fd * (n / N.pow p fd)) = N.pred n)%N).
      { rewrite Hsplit in Hsprod. lia. }
      assert (Hmono2 : (N.pred (n / N.pow p fd)
                        <= N.pred (N.pow p fd * (n / N.pow p fd)))%N) by lia.
      rewrite Hsplit.
      rewrite Hpd.
      apply (fseg_coprime_combine (N.pow p fd) (n / N.pow p fd)
               (lcm_upto (N.pred n))).
      * apply divide_lcm_upto; [lia | exact Hpfle].
      * apply N.divide_trans
          with (lcm_upto (N.pred (n / N.pow p fd)));
          [exact tdiv | apply fseg_lcm_upto_mono; exact Hmono].
      * exact Hg1.
Qed.

Lemma fseg_nonpp_div :
  forall m : N, (2 <= m)%N -> (m <= 99999)%N -> fseg_ispp m = false ->
  (m | lcm_upto (N.pred m))%N.
Proof.
  exact (well_founded_induction N.lt_wf_0
           (fun m => (2 <= m)%N -> (m <= 99999)%N -> fseg_ispp m = false ->
                     (m | lcm_upto (N.pred m))%N)
           fseg_nonpp_div_aux).
Qed.


(* ==================== the psi step machinery ==================== *)

(* The new part of step m: the factor m / gcd(lcm_upto (pred m), m). *)
Definition fseg_newpart (m : N) : N :=
  N.div m (N.gcd (lcm_upto (N.pred m)) m).

(* The step weight: the certified atanh lower bracket of ln of the new
   part; the unit new part contributes zero (fseg_logp_lb_1 below). *)
Definition fseg_w (m : N) : Q := cp89_data_logp_lb (fseg_newpart m).

(* The psi step-sum at nat grain, Q-valued. *)
Fixpoint fseg_psiN_step (k : nat) : Q :=
  match k with
  | O => cp89_data_Q0
  | S k1 => Qplus (fseg_psiN_step k1) (fseg_w (N.of_nat (S k1)))
  end.

Definition psiN (x : nat) : Q := fseg_psiN_step x.

Lemma psiN_Nnat : forall (x y : nat), x = y -> psiN x = psiN y.
Proof. intros x y E. rewrite E. reflexivity. Qed.

Lemma psiN_0 : psiN 0 = cp89_data_Q0.
Proof. reflexivity. Qed.

Lemma psiN_S : forall k : nat,
  psiN (S k) = Qplus (psiN k) (fseg_w (N.of_nat (S k))).
Proof. reflexivity. Qed.

(* the N-grain step equation *)
Lemma fseg_w_step_bridge : forall q : N, q <> 0%N ->
  fseg_w (N.succ (N.of_nat (Nat.pred (N.to_nat q)))) = fseg_w q.
Proof.
  intros q Hq. apply (f_equal fseg_w).
  rewrite <- (Nat2N.inj_succ (Nat.pred (N.to_nat q))).
  rewrite <- (N2Nat.inj_pred q).
  rewrite Nat2N.inj_succ.
  rewrite !N2Nat.id.
  exact (N.succ_pred q Hq).
Qed.

Lemma fseg_to_nat_succ : forall n : N, N.to_nat (N.succ n) = S (N.to_nat n).
Proof. intros n. rewrite N2Nat.inj_succ. reflexivity. Qed.

Lemma psiN_NsuccN :
  forall q : N, q <> 0%N ->
  psiN (N.to_nat q) = Qplus (psiN (Nat.pred (N.to_nat q))) (fseg_w q).
Proof.
  intros q Hq.
  assert (Hs : N.to_nat q = S (Nat.pred (N.to_nat q))).
  { remember (N.pred q) as pk eqn:Ep.
    rewrite <- (N.succ_pred q Hq), fseg_to_nat_succ, <- Ep. reflexivity. }
  rewrite Hs at 1.
  rewrite <- (fseg_w_step_bridge q Hq).
  rewrite <- Nat2N.inj_succ.
  apply psiN_S.
Qed.


(* ==================== the psiN constancy over prime-power-free stretches ==== *)

Lemma fseg_nat_N_nat : forall m : N, N.of_nat (N.to_nat m) = m%N.
Proof.
  induction m as [| m IH] using N.peano_ind.
  - reflexivity.
  - rewrite fseg_to_nat_succ, Nat2N.inj_succ, IH. reflexivity.
Qed.

Lemma fseg_logp_lb_1 : cp89_data_logp_lb 1%N = cp89_data_Q0.
Proof. vm_compute. reflexivity. Qed.

Lemma fseg_newpart_one : fseg_newpart 1%N = 1%N.
Proof. reflexivity. Qed.

Lemma fseg_newpart_nonpp : forall m : N, (2 <= m)%N -> (m <= 99999)%N ->
  fseg_ispp m = false -> fseg_newpart m = 1%N.
Proof.
  intros m H2 Hb Hnp.
  assert (Hd : (m | lcm_upto (N.pred m))%N)
    by exact (fseg_nonpp_div m H2 Hb Hnp).
  assert (Hg : N.gcd (lcm_upto (N.pred m)) m = m%N).
  { apply N.divide_antisym.
    - apply N.gcd_divide_r.
    - apply N.gcd_greatest; [exact Hd | apply N.divide_refl]. }
  unfold fseg_newpart. rewrite Hg.
  assert (Hm0 : m <> 0%N) by exact (fseg_neq0_of_ge2 m H2).
  rewrite <- (N.mul_1_l m) at 1.
  rewrite (N.div_mul 1%N m Hm0).
  reflexivity.
Qed.

Lemma fseg_newpart_pbase : forall (p e : N), cp89c_primespec p -> (1 <= e)%N ->
  fseg_newpart (N.pow p e) = p%N.
Proof.
  intros p e Hp He.
  assert (Hg : N.gcd (lcm_upto (N.pred (N.pow p e))) (N.pow p e)
               = N.pow p (N.pred e))
    by exact (fseg_gcd_ppow_pred p e Hp He).
  destruct Hp as [Hp2 _].
  assert (Hpe0 : (N.pow p (N.pred e) <> 0%N)) by (apply N.pow_nonzero; lia).
  assert (Hq : (p * N.pow p (N.pred e) = N.pow p e)%N).
  { rewrite <- cp89c_pow_succ. f_equal. apply N.succ_pred. lia. }
  unfold fseg_newpart. rewrite Hg, <- Hq.
  rewrite (N.div_mul p (N.pow p (N.pred e)) Hpe0).
  reflexivity.
Qed.

Lemma fseg_psiN_const_aux : forall (a : nat) (b : nat), (a <= b)%nat ->
  (forall k : nat, (a < k <= b)%nat -> fseg_w (N.of_nat k) = cp89_data_Q0) ->
  (psiN a == psiN b)%Q.
Proof.
  intros a b. revert a. induction b as [| b1 IH]; intros a Hab Hw.
  - assert (E : a = 0%nat) by lia. subst a. reflexivity.
  - destruct (Nat.eq_dec a (S b1)) as [Ea | NEa].
    + rewrite Ea. reflexivity.
    + assert (Ha : (a <= b1)%nat) by lia.
      assert (Hpre : (psiN a == psiN b1)%Q).
      { apply IH; [exact Ha |]. intros k Hk. apply Hw. lia. }
      assert (Hw1 : (a < S b1 <= S b1)%nat) by lia.
      pose proof (Hw (S b1) Hw1) as Hwb.
      rewrite psiN_S, Hwb.
      unfold cp89_data_Q0.
      lra.
Qed.

Lemma fseg_psiN_const_ispp : forall (a b : N), (a <= b)%N -> (b <= 99999)%N ->
  (forall m : N, (a < m <= b)%N -> fseg_ispp m = false) ->
  (psiN (N.to_nat a) == psiN (N.to_nat b))%Q.
Proof.
  intros a b Hab Hb Hispp.
  apply fseg_psiN_const_aux.
  - apply fseg_nat_le_of_N. exact Hab.
  - intros k Hk.
    assert (Hlt : (N.to_nat a < k)%nat) by lia.
    pose proof (fseg_nat_lt_N (N.to_nat a) k Hlt) as HltN.
    rewrite N2Nat.id in HltN.
    assert (Hle2 : (k <= N.to_nat b)%nat) by lia.
    pose proof (fseg_nat_le_N k (N.to_nat b) Hle2) as HleN.
    rewrite N2Nat.id in HleN.
    destruct (N.eq_dec (N.of_nat k) 1%N) as [E1 | NE1].
    + rewrite E1. unfold fseg_w. rewrite fseg_newpart_one.
      apply fseg_logp_lb_1.
    + assert (H2 : (2 <= N.of_nat k)%N) by lia.
      assert (Hnp : fseg_ispp (N.of_nat k) = false) by (apply Hispp; lia).
      assert (Hnw : fseg_newpart (N.of_nat k) = 1%N)
        by exact (fseg_newpart_nonpp (N.of_nat k) H2 ltac:(lia) Hnp).
      unfold fseg_w. rewrite Hnw. apply fseg_logp_lb_1.
Qed.

(* ==================== the gap cover over the pinned event list ============== *)

Definition fseg_qof (e : N * N * N * N) : N :=
  match e with (q, _, _, _) => q end.
Definition fseg_pof (e : N * N * N * N) : N :=
  match e with (_, p, _, _) => p end.
Definition fseg_clof (e : N * N * N * N) : N :=
  match e with (_, _, _, cl) => cl end.

(* the next event point after a prefix: the head q, or 100000 at the end *)
Definition fseg_nextq (evs : list (N * N * N * N)) : N :=
  match evs with
  | nil => 100000%N
  | (q2, _, _, _) :: _ => q2
  end.

Lemma fseg_nat_lt_of_N : forall a b : N, (a < b)%N -> (N.to_nat a < N.to_nat b)%nat.
Proof.
  intros a b Hab.
  apply (proj1 (N2Z.inj_lt a b)) in Hab.
  assert (H1 : (0 <= Z.of_N a)%Z) by apply N2Z.is_nonneg.
  assert (H2 : (0 <= Z.of_N b)%Z) by lia.
  rewrite <- !fseg_zto_nat_N.
  apply (proj1 (Z2Nat.inj_lt (Z.of_N a) (Z.of_N b) H1 H2)).
  exact Hab.
Qed.

Lemma fseg_gapwalk_sem : forall (f : nat) (a b : N), fseg_gapwalk f a b = true ->
  (a < b)%N ->
  forall m : N, (a < m < b)%N -> (m <= a + N.of_nat f)%N -> fseg_ispp m = false.
Proof.
  induction f as [| f IH]; intros a b Hw Hab m Hm Hle.
  - exfalso. cbn in Hle. lia.
  - cbn [fseg_gapwalk] in Hw.
    destruct (N.eqb (N.succ a) b) eqn:Eb.
    + apply N.eqb_eq in Eb.
      exfalso. rewrite <- N.add_1_r in Eb. lia.
    + apply andb_true_iff in Hw. destruct Hw as [Hhead Hwalk].
      apply negb_true_iff in Hhead.
      destruct (N.eq_dec m (N.succ a)) as [Em | NE].
      * rewrite Em. exact Hhead.
      * assert (Hs : (N.succ a < b)%N).
        { rewrite <- N.add_1_r in Eb. rewrite <- N.add_1_r. lia. }
        apply (IH (N.succ a) b Hwalk Hs m).
        -- lia.
        -- rewrite Nat2N.inj_succ in Hle. rewrite <- N.add_1_r. lia.
Qed.

Lemma fseg_gapscan_sem :
  forall a b m : N, (a < b)%N -> fseg_gapscan a b = true ->
  (a < m)%N -> (m < b)%N -> fseg_ispp m = false.
Proof.
  intros a b m Hab Hscan H1 H2.
  unfold fseg_gapscan in Hscan.
  apply (fseg_gapwalk_sem (N.to_nat (N.sub b a)) a b Hscan Hab m (conj H1 H2)).
  rewrite (fseg_nat_N_nat (N.sub b a)).
  assert (Hab2 : (a <= b)%N) by lia.
  pose proof (N.sub_add a b Hab2) as Hs.
  lia.
Qed.

Lemma fseg_sortedb_sem : forall (evs : list (N * N * N * N)) (prev : N),
  fseg_sortedb evs prev = true ->
  forall e, In e evs -> (prev < fseg_qof e)%N.
Proof.
  intros evs.
  induction evs as [| ev rest IH]; intros prev Hs e He.
  - destruct He.
  - destruct ev as [e3 cl]. destruct e3 as [e2 cu]. destruct e2 as [q p].
    cbn [fseg_sortedb] in Hs. apply andb_true_iff in Hs.
    destruct Hs as [H1 H2]. apply andb_true_iff in H1.
    destruct H1 as [H11 _].
    destruct He as [Ee | He'].
    + rewrite <- Ee. cbn [fseg_qof]. apply N.ltb_lt. exact H11.
    + apply N.ltb_lt in H11.
      pose proof (IH q H2 e He') as Hlt.
      lia.
Qed.

Lemma fseg_sortedb_bounded : forall (evs : list (N * N * N * N)) (prev : N),
  fseg_sortedb evs prev = true ->
  forall e, In e evs -> (fseg_qof e < 100000)%N.
Proof.
  intros evs.
  induction evs as [| ev rest IH]; intros prev Hs e He.
  - destruct He.
  - destruct ev as [e3 cl]. destruct e3 as [e2 cu]. destruct e2 as [q p].
    cbn [fseg_sortedb] in Hs. apply andb_true_iff in Hs.
    destruct Hs as [H1 H2]. apply andb_true_iff in H1.
    destruct H1 as [_ H12].
    destruct He as [Ee | He'].
    + rewrite <- Ee. cbn [fseg_qof]. apply N.ltb_lt. exact H12.
    + apply (IH q H2 e He').
Qed.

Lemma fseg_nextq_gt : forall (rest : list (N * N * N * N)) (prev : N),
  fseg_sortedb rest prev = true -> (prev < 100000)%N ->
  (prev < fseg_nextq rest)%N.
Proof.
  intros rest prev Hs Hb.
  destruct rest as [| ev rest2].
  - cbn [fseg_nextq]. exact Hb.
  - destruct ev as [e3 cl]. destruct e3 as [e2 cu]. destruct e2 as [q2 p2].
    cbn [fseg_nextq].
    apply (fseg_sortedb_sem ((q2, p2, cu, cl) :: rest2) prev Hs
             (q2, p2, cu, cl)).
    left. reflexivity.
Qed.

Lemma fseg_gapwf_head_scan : forall (rest : list (N * N * N * N)) (prev : N),
  fseg_gapwf rest prev = true -> (prev < fseg_nextq rest)%N ->
  fseg_gapscan prev (fseg_nextq rest) = true.
Proof.
  intros rest prev Hs Hlt.
  destruct rest as [| ev rest2].
  - exact Hs.
  - destruct ev as [e3 cl]. destruct e3 as [e2 cu]. destruct e2 as [q2 p2].
    cbn [fseg_gapwf fseg_nextq] in Hs |- *.
    apply andb_true_iff in Hs. destruct Hs as [H1 _].
    exact H1.
Qed.

Lemma fseg_le_pred : forall z t : N, (z < t)%N -> (z <= N.pred t)%N.
Proof. intros z t H. apply N.lt_le_pred. exact H. Qed.

Lemma fseg_gapwf_sem : forall (evs : list (N * N * N * N)) (q0 : N),
  fseg_gapwf evs q0 = true -> fseg_sortedb evs q0 = true -> (q0 < 100000)%N ->
  forall m : N, (q0 < m < 100000)%N ->
  (forall e, In e evs -> fseg_qof e <> m) -> fseg_ispp m = false.
Proof.
  intros evs.
  induction evs as [| ev rest IH]; intros q0 Hscan Hsort Hb m Hrange Hnot.
  - apply (fseg_gapscan_sem q0 100000%N m);
      [exact Hb | exact Hscan | lia | lia].
  - destruct ev as [e3 cl]. destruct e3 as [e2 cu]. destruct e2 as [q p].
    cbn [fseg_gapwf fseg_sortedb] in Hscan.
    cbn [fseg_gapwf fseg_sortedb] in Hsort.
    apply andb_true_iff in Hscan. destruct Hscan as [Hsc Hrest].
    apply andb_true_iff in Hsort. destruct Hsort as [H1 Hrs].
    apply andb_true_iff in H1. destruct H1 as [Hhs _].
    assert (Hq0q : (q0 < q)%N) by (apply N.ltb_lt; exact Hhs).
    destruct (N.lt_ge_cases m q) as [Hlt | Hge].
    + apply (fseg_gapscan_sem q0 q m);
        [exact Hq0q | exact Hsc | lia | exact Hlt].
    + destruct (N.eq_dec m q) as [Emq | Hgt].
      * exfalso. apply (Hnot (q, p, cu, cl) (or_introl eq_refl)).
        cbn [fseg_qof]. symmetry. exact Emq.
      * apply (IH q Hrest).
        -- exact Hrs.
        -- lia.
        -- lia.
        -- intros e' He'. apply Hnot. right. exact He'.
Qed.

(* ==================== the per-event well-formedness kit ===================== *)

Lemma fseg_primeaux_none :
  forall (f : nat) (d n : N), (2 <= d)%N ->
  cp89_data_prime_aux f d n = true ->
  forall e : N, (d <= e)%N -> (e * e <= n)%N -> ~ (e | n)%N.
Proof.
  induction f as [| f IH]; intros d n Hd Ht e He Hsq Hdiv.
  - cbn [cp89_data_prime_aux] in Ht. discriminate Ht.
  - cbn [cp89_data_prime_aux] in Ht.
    destruct (N.ltb n (N.mul d d)) eqn:El.
    + exfalso. apply N.ltb_lt in El.
      assert (Hdd : (d * d <= e * e)%N) by (apply N.mul_le_mono; exact He).
      lia.
    + destruct (N.eqb (N.modulo n d) 0%N) eqn:Em.
      * discriminate Ht.
      * assert (Hne : N.modulo n d <> 0%N) by (apply N.eqb_neq; exact Em).
        destruct (N.eq_dec e d) as [Ed | NE].
        -- subst e. destruct Hdiv as [k Hk].
           apply Hne. rewrite Hk, <- (N.add_0_l (k * d)), N.Div0.mod_add.
           reflexivity.
        -- apply (IH (N.succ d) n ltac:(lia) Ht e).
           ++ lia.
           ++ exact Hsq.
           ++ exact Hdiv.
Qed.

Lemma fseg_sqrt_le_mono : forall p a : N, (a * a <= p)%N -> (a <= N.sqrt p)%N.
Proof.
  intros p a Hsq.
  destruct (N.le_gt_cases a (N.sqrt p)) as [Hle | Hgt]; [exact Hle |].
  exfalso.
  pose proof (N.sqrt_spec p (N.le_0_l p)) as Hspec.
  cbv zeta in Hspec.
  assert (Hge : (N.succ (N.sqrt p) <= a)%N) by lia.
  assert (Hss : (N.succ (N.sqrt p) * N.succ (N.sqrt p) <= a * a)%N)
    by (apply N.mul_le_mono; exact Hge).
  lia.
Qed.

Lemma fseg_primeb_primespec : forall p : N, cp89_data_primeb p = true ->
  cp89c_primespec p.
Proof.
  intros p Ht. unfold cp89_data_primeb in Ht.
  apply andb_true_iff in Ht. destruct Ht as [H1 H2].
  apply N.ltb_lt in H1.
  split; [lia |].
  intros d e Hd He Hde.
  destruct (N.le_gt_cases d e) as [Hde2 | Hed].
  - destruct (N.le_gt_cases d 1%N) as [Hd1 | Hd2].
    + left. lia.
    + exfalso.
      assert (Hsq : (d * d <= p)%N).
      { assert (Hm : (d * d <= d * e)%N) by (apply N.mul_le_mono_l; exact Hde2).
        rewrite Hde in Hm. exact Hm. }
      apply (fseg_primeaux_none (N.to_nat (N.sqrt p)) 2%N p ltac:(lia) H2 d
           ltac:(lia) Hsq).
      exists e. rewrite <- Hde. apply N.mul_comm.
  - destruct (N.le_gt_cases e 1%N) as [He1 | He2].
    + right. lia.
    + exfalso.
      assert (Hsq : (e * e <= p)%N).
      { assert (Hm : (e * e <= e * d)%N) by (apply N.mul_le_mono_l; lia).
        rewrite (N.mul_comm e d) in Hm. rewrite Hde in Hm. exact Hm. }
      apply (fseg_primeaux_none (N.to_nat (N.sqrt p)) 2%N p ltac:(lia) H2 e
           ltac:(lia) Hsq).
      exists d. symmetry. exact Hde.
Qed.

Lemma fseg_powcheck_sem : forall (f : nat) (q p : N), (1 <= p)%N ->
  cp89_data_powcheck f q p = true ->
  exists j : N, (1 <= j <= N.of_nat f)%N /\ q = N.pow p j.
Proof.
  induction f as [| f IH]; intros q p Hp Ht.
  - cbn [cp89_data_powcheck] in Ht. discriminate Ht.
  - cbn [cp89_data_powcheck] in Ht.
    destruct (N.eqb q 1%N) eqn:Eq1.
    + discriminate Ht.
    + assert (Hpn0 : p <> 0%N) by lia.
      destruct (N.eqb (N.modulo q p) 0%N) eqn:Em.
      * apply N.eqb_eq in Em.
        pose proof (N.div_mod q p Hpn0) as Hdm.
        destruct (N.eqb (N.div q p) 1%N) eqn:Ed.
        -- apply N.eqb_eq in Ed.
           rewrite Ed, Em in Hdm.
           rewrite N.mul_1_r, N.add_0_r in Hdm.
           exists 1%N. split.
           ++ rewrite Nat2N.inj_succ, <- !N.add_1_r. lia.
           ++ rewrite Hdm, N.pow_1_r. reflexivity.
        -- assert (Ht2 : cp89_data_powcheck f (N.div q p) p = true) by exact Ht.
           destruct (IH (N.div q p) p Hp Ht2) as [j [Hj Hqj]].
           exists (N.succ j). split.
           ++ rewrite Nat2N.inj_succ, <- !N.add_1_r. lia.
           ++ rewrite Hdm, Hqj, Em, N.add_0_r.
              rewrite <- cp89c_pow_succ. reflexivity.
      * discriminate Ht.
Qed.

Lemma fseg_wfchk_sem : forall e : N * N * N * N, fseg_wfchk e = true ->
  exists j : N, (1 <= j <= 20)%N /\
    fseg_qof e = N.pow (fseg_pof e) j /\ cp89c_primespec (fseg_pof e).
Proof.
  intros ev Ht.
  unfold fseg_wfchk in Ht.
  destruct ev as [e3 cl]. destruct e3 as [e2 cu]. destruct e2 as [q p].
  cbn in Ht.
  apply andb_true_iff in Ht. destruct Ht as [Hpr Hrest].
  apply andb_true_iff in Hrest. destruct Hrest as [_ Hpck].
  assert (Hp2 : (2 <= p)%N)
    by (destruct (fseg_primeb_primespec p Hpr) as [H2 _]; exact H2).
  destruct (fseg_powcheck_sem 20 q p ltac:(lia) Hpck) as [j [Hj Hqj]].
  exists j. split; [exact Hj |]. split.
  - exact Hqj.
  - exact (fseg_primeb_primespec p Hpr).
Qed.

(* ==================== the lower accumulator and the grid-to-psi bridges ===== *)

(* the fixed 2^40 grid scale, as a literal rational and its reciprocal *)
Definition fseg_two40Q : Q := (1099511627776 # 1)%Q.
Definition fseg_two40inv : Q := (1 # 1099511627776)%Q.

(* the lower accumulator: the per-event grid value cl scaled down by 2^40 *)
Definition fseg_accQ (c : N) : Q := Qmult (cp89_data_qN c) fseg_two40inv.

(* the explicit Q-valued accumulator function of the event list: the sum of
   the grid values cl / 2^40 of the events up to m *)
Fixpoint fseg_sminus (evs : list (N * N * N * N)) (m : N) : Q :=
  match evs with
  | nil => cp89_data_Q0
  | (q, p, cu, cl) :: rest =>
      if N.leb q m
      then Qplus (fseg_accQ cl) (fseg_sminus rest m)
      else fseg_sminus rest m
  end.

(* the psi-side companion: the sum of the certified bracket weights
   logp_lb p of the events up to m *)
Fixpoint fseg_taillogp (evs : list (N * N * N * N)) (m : N) : Q :=
  match evs with
  | nil => cp89_data_Q0
  | (q, p, cu, cl) :: rest =>
      if N.leb q m
      then Qplus (fseg_w p) (fseg_taillogp rest m)
      else fseg_taillogp rest m
  end.

Lemma fseg_two40Q_eq : Qeq_bool (cp89_data_qN cp89_data_two40) fseg_two40Q = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fseg_qnplus : forall a b : N,
  ((Qmake (Z.of_N a) xH + Qmake (Z.of_N b) xH)%Q
   == (Qmake (Z.of_N (N.add a b)) xH)%Q)%Q.
Proof.
  intros a b. unfold Qeq, Qplus. cbn [Qnum Qden].
  change (1 * 1)%positive with 1%positive.
  lia.
Qed.

Lemma fseg_accQ_plus : forall a b : N,
  (fseg_accQ (N.add a b) == Qplus (fseg_accQ a) (fseg_accQ b))%Q.
Proof.
  intros a b. unfold fseg_accQ, cp89_data_qN.
  rewrite N2Z.inj_add.
  unfold Qeq, Qplus, Qmult. cbn [Qnum Qden].
  change (1 * 1099511627776)%positive with 1099511627776%positive.
  change (1 * 1)%positive with 1%positive.
  rewrite !Z.mul_1_r.
  lia.
Qed.

Lemma fseg_accQ_nonneg : forall c : N, (0 <= fseg_accQ c)%Q.
Proof.
  intros c. unfold fseg_accQ, cp89_data_qN, Qle, Qmult, fseg_two40inv.
  cbn [Qnum Qden].
  change (1 * 1099511627776)%positive with 1099511627776%positive.
  assert (Hz : (0 <= Z.of_N c)%Z) by apply N2Z.is_nonneg.
  lia.
Qed.

Lemma fseg_sminus_zero : forall (evs : list (N * N * N * N)) (m : N),
  (forall e, In e evs -> (m < fseg_qof e)%N) ->
  (fseg_sminus evs m == cp89_data_Q0)%Q.
Proof.
  intros evs m.
  induction evs as [| ev rest IH]; intros Hall.
  - reflexivity.
  - destruct ev as [e3 cl]. destruct e3 as [e2 cu]. destruct e2 as [q p].
    cbn [fseg_sminus].
    assert (Hb : N.leb q m = false).
    { apply (proj2 (N.leb_gt q m)).
      exact (Hall (q, p, cu, cl) (or_introl eq_refl)). }
    rewrite Hb. apply IH. intros e' He'. apply Hall. right. exact He'.
Qed.

Lemma fseg_taillogp_zero : forall (evs : list (N * N * N * N)) (m : N),
  (forall e, In e evs -> (m < fseg_qof e)%N) ->
  (fseg_taillogp evs m == cp89_data_Q0)%Q.
Proof.
  intros evs m.
  induction evs as [| ev rest IH]; intros Hall.
  - reflexivity.
  - destruct ev as [e3 cl]. destruct e3 as [e2 cu]. destruct e2 as [q p].
    cbn [fseg_taillogp].
    assert (Hb : N.leb q m = false).
    { apply (proj2 (N.leb_gt q m)).
      exact (Hall (q, p, cu, cl) (or_introl eq_refl)). }
    rewrite Hb. apply IH. intros e' He'. apply Hall. right. exact He'.
Qed.

(* the per-event bridge: cl / 2^40 <= logp_lb p, hence cl / 2^40 <= fseg_w p
   once the new part of p is p itself *)
Lemma fseg_cl_bridge : forall (c : N) (P : Q),
  Qle_bool (cp89_data_qN c) (Qmult (cp89_data_qN cp89_data_two40) P) = true ->
  Qle_bool (fseg_accQ c) P = true.
Proof.
  intros c P H.
  assert (Qt : (cp89_data_qN cp89_data_two40 == fseg_two40Q)%Q)
    by (apply Qeq_bool_eq; exact fseg_two40Q_eq).
  rewrite Qt in H.
  apply (proj1 (Qle_bool_iff _ _)) in H.
  apply (proj2 (Qle_bool_iff _ _)).
  unfold fseg_accQ.
  unfold fseg_two40Q, fseg_two40inv in *.
  lra.
Qed.

Lemma fseg_nle_Q : forall B C : N, (B <= C)%N ->
  (cp89_data_qN B <= cp89_data_qN C)%Q.
Proof.
  intros B C H. unfold cp89_data_qN. unfold Qle. cbn [Qnum Qden].
  apply (proj1 (N2Z.inj_le _ _)) in H. lia.
Qed.

Lemma fseg_qle_scale : forall x y : Q,
  Qle_bool x y = true ->
  Qle_bool (Qmult x fseg_two40inv) (Qmult y fseg_two40inv) = true.
Proof.
  intros x y H.
  apply (proj1 (Qle_bool_iff _ _)) in H.
  apply (proj2 (Qle_bool_iff _ _)).
  unfold fseg_two40inv.
  lra.
Qed.

Lemma fseg_Lmul_mono : forall B C : N, (B <= C)%N ->
  Qle_bool (Qmult Lminus_cert (cp89_data_qN B))
           (Qmult Lminus_cert (cp89_data_qN C)) = true.
Proof.
  intros B C H.
  apply (proj2 (Qle_bool_iff _ _)).
  apply fseg_nle_Q in H.
  unfold Lminus_cert.
  lra.
Qed.

(* the replay check at one event, lifted from the 2^40 grid to the unit
   scale: 9617766067 * (next - 1) * 2^40 <= 10^10 * acc  gives
   Lminus_cert * (next - 1) <= acc / 2^40 *)
Lemma fseg_replay_Q : forall B C : N,
  (N.mul 9617766067 (N.mul B cp89_data_two40) <= N.mul 10000000000 C)%N ->
  Qle_bool (Qmult Lminus_cert (cp89_data_qN B)) (fseg_accQ C) = true.
Proof.
  intros B C H.
  apply (proj2 (Qle_bool_iff _ _)).
  unfold fseg_accQ.
  unfold cp89_data_qN, fseg_two40inv, Lminus_cert.
  unfold Qle. cbn [Qnum Qden Qmult Pos.mul].
  apply (proj1 (N2Z.inj_le _ _)) in H.
  rewrite !N2Z.inj_mul in H.
  unfold cp89_data_two40 in H.
  change (Z.of_N (N.pow 2 40)) with (1099511627776%Z) in H.
  change (Z.of_N (9617766067%N)) with (9617766067%Z) in H.
  change (Z.of_N (10000000000%N)) with (10000000000%Z) in H.
  lia.
Qed.

(* the per-step sum relation: the accumulator plus one grid value equals
   the accumulator of the sum *)
Lemma fseg_sminus_cons : forall (q p cu cl : N) (rest : list (N * N * N * N)) (m : N),
  (q <= m)%N ->
  (fseg_sminus ((q, p, cu, cl) :: rest) m
   == Qplus (fseg_accQ cl) (fseg_sminus rest m))%Q.
Proof.
  intros q p cu cl rest m Hle. cbn [fseg_sminus].
  assert (Hb : N.leb q m = true) by (apply N.leb_le; exact Hle).
  rewrite Hb. reflexivity.
Qed.

(* the replay walker of leaf_replay, decoded one step *)
Lemma fseg_replay_sem : forall (evs : list (N * N * N * N)) (acc_u acc_l : N),
  cp89_data_acc_replay evs acc_u acc_l = true ->
  match evs with
  | nil => True
  | (q, p, cu, cl) :: rest =>
      (if N.leb 227%N q
       then andb (N.leb (N.mul 9617766067
                            (N.mul (N.pred (fseg_nextq rest)) cp89_data_two40))
                    (N.mul 10000000000 (N.add acc_l cl)))
                 (N.leb (N.mul 25
                            (N.mul (N.pred (fseg_nextq rest)) cp89_data_two40))
                    (N.mul 26 (N.add acc_l cl)))
       else true) = true
      /\ cp89_data_acc_replay rest (N.add acc_u cu) (N.add acc_l cl) = true
  end.
Proof.
  intros evs acc_u acc_l H. destruct evs as [| ev rest].
  - exact I.
  - destruct ev as [e3 cl]. destruct e3 as [e2 cu]. destruct e2 as [q p].
    cbn [cp89_data_acc_replay fseg_nextq] in H |- *.
    destruct (N.leb 227%N q) eqn:Eg.
    + apply andb_true_iff in H. destruct H as [Hu Hr].
      apply andb_true_iff in Hr. destruct Hr as [Hl Hrec].
      split; [exact Hl | exact Hrec].
    + apply andb_true_iff in H. destruct H as [Hu Hr].
      apply andb_true_iff in Hr. destruct Hr as [_ Hrec].
      split; [reflexivity | exact Hrec].
Qed.

Lemma fseg_ispp_227 : fseg_ispp 227%N = true.
Proof. vm_compute. reflexivity. Qed.

(* ==================== the connection identity: psiN equals psiN q0 plus ======
   ==================== the bracket sum of the pinned events ================== *)

Lemma fseg_taillogp_aux : forall (evs : list (N * N * N * N)) (q0 : N),
  fseg_gapwf evs q0 = true ->
  fseg_sortedb evs q0 = true ->
  (forall e, In e evs -> exists j, (1 <= j <= 20)%N /\
     fseg_qof e = N.pow (fseg_pof e) j /\ cp89c_primespec (fseg_pof e)) ->
  (q0 < 100000)%N ->
  forall m : N, (q0 <= m < 100000)%N ->
  (psiN (N.to_nat m) == Qplus (psiN (N.to_nat q0)) (fseg_taillogp evs m))%Q.
Proof.
  intros evs.
  induction evs as [| ev rest IH]; intros q0 Hg Hs Hw Hb m Hm.
  - (* the final gap: every integer above q0 fails the prime-power test *)
    cbn [fseg_taillogp].
    assert (Hc : (psiN (N.to_nat q0) == psiN (N.to_nat m))%Q).
    { apply fseg_psiN_const_ispp; [lia | lia |].
      intros x Hx.
      apply (fseg_gapscan_sem q0 100000%N x); [lia | exact Hg | lia | lia]. }
    unfold cp89_data_Q0.
    lra.
  - destruct ev as [e3 cl]. destruct e3 as [e2 cu]. destruct e2 as [q p].
    cbn [fseg_gapwf fseg_sortedb] in Hg.
    cbn [fseg_gapwf fseg_sortedb] in Hs.
    apply andb_true_iff in Hg. destruct Hg as [Hgc Hgr].
    apply andb_true_iff in Hs. destruct Hs as [H1 Hsr].
    apply andb_true_iff in H1. destruct H1 as [Hsh _].
    assert (Hq0q : (q0 < q)%N) by (apply N.ltb_lt; exact Hsh).
    destruct (Hw (q, p, cu, cl) (or_introl eq_refl)) as [j [Hj [Hqp Hpp]]].
    cbn [fseg_qof fseg_pof] in Hqp.
    (* the step weight at the event point q equals the bracket of p *)
    assert (Hwq : fseg_w q = fseg_w p).
    { assert (Ep1 : N.pow p 1%N = p%N) by apply N.pow_1_r.
      pose proof (fseg_newpart_pbase p 1%N Hpp ltac:(lia)) as Hpb.
      rewrite Ep1 in Hpb.
      pose proof (fseg_newpart_pbase p j Hpp ltac:(lia)) as Hpb2.
      unfold fseg_w. rewrite Hqp, Hpb2, Hpb. reflexivity. }
    pose proof (psiN_NsuccN q ltac:(lia)) as Hjump.
    assert (Hqeq : (psiN (N.to_nat q)
                    == Qplus (psiN (Nat.pred (N.to_nat q))) (fseg_w p))%Q).
    { rewrite Hjump, Hwq. reflexivity. }
    assert (Hqdec : (q = N.succ (N.pred q))%N) by (symmetry; apply N.succ_pred; lia).
    assert (Hq0pd : (q0 <= N.pred q)%N).
    { pose proof Hq0q as Hcopy.
      rewrite Hqdec in Hcopy. rewrite <- N.add_1_r in Hcopy. lia. }
    assert (Hwrest : forall e, In e rest ->
      exists j2, (1 <= j2 <= 20)%N /\
        fseg_qof e = N.pow (fseg_pof e) j2 /\ cp89c_primespec (fseg_pof e)).
    { intros e He. apply Hw. right. exact He. }
    cbn [fseg_taillogp].
    destruct rest as [| ev2 rest2].
    + destruct (N.leb q m) eqn:Eb.
      * (* m in [q, 100000): the final gap is prime-power-free *)
        apply N.leb_le in Eb.
        assert (Hmd : (q <= m < 100000)%N) by lia.
        assert (Hq4 : (q < 100000)%N) by lia.
        assert (Hgr2 : fseg_gapscan q 100000%N = true)
          by exact (fseg_gapwf_head_scan nil q Hgr
                      (fseg_nextq_gt nil q Hsr Hq4)).
        assert (Hqc : (psiN (N.to_nat q) == psiN (N.to_nat m))%Q).
        { apply fseg_psiN_const_ispp; [lia | lia |].
          intros x Hx.
          apply (fseg_gapscan_sem q 100000%N x);
            [exact Hq4 | exact Hgr2 | lia | lia]. }
        assert (Hb2 : (N.pred q <= 99999)%N).
        { rewrite Hqdec in Hq4. rewrite <- N.add_1_r in Hq4. lia. }
        assert (Hconst1 : (psiN (N.to_nat q0) == psiN (N.to_nat (N.pred q)))%Q).
        { apply (fseg_psiN_const_ispp q0 (N.pred q));
            [exact Hq0pd | exact Hb2 |].
          intros x Hx.
          apply (fseg_gapscan_sem q0 q x); [exact Hq0q | exact Hgc | lia |].
          destruct Hx as [Hx1 Hx2].
          rewrite Hqdec.
          rewrite <- N.add_1_r.
          lia. }
        rewrite N2Nat.inj_pred in Hconst1.
        change (fseg_taillogp nil m) with cp89_data_Q0.
        unfold cp89_data_Q0.
        lra.
      * (* m in [q0, q): the gap (q0, q) is prime-power-free *)
        apply (proj1 (N.leb_gt q m)) in Eb.
        assert (Hc1 : (psiN (N.to_nat q0) == psiN (N.to_nat m))%Q).
        { apply fseg_psiN_const_ispp; [lia | lia |].
          intros x Hx.
          apply (fseg_gapscan_sem q0 q x); [exact Hq0q | exact Hgc | lia | lia]. }
        change (fseg_taillogp nil m) with cp89_data_Q0.
        unfold cp89_data_Q0.
        lra.
    + destruct (N.leb q m) eqn:Eb.
      * (* m in [q, 100000): the recursion carries the bracket sum *)
        apply N.leb_le in Eb.
        assert (Hmd : (q <= m < 100000)%N) by lia.
        assert (Hq4 : (q < 100000)%N) by lia.
        pose proof (IH q Hgr Hsr Hwrest Hq4 m Hmd) as IHm.
        assert (Hb2 : (N.pred q <= 99999)%N).
        { rewrite Hqdec in Hq4. rewrite <- N.add_1_r in Hq4. lia. }
        assert (Hconst1 : (psiN (N.to_nat q0) == psiN (N.to_nat (N.pred q)))%Q).
        { apply (fseg_psiN_const_ispp q0 (N.pred q));
            [exact Hq0pd | exact Hb2 |].
          intros x Hx.
          apply (fseg_gapscan_sem q0 q x); [exact Hq0q | exact Hgc | lia |].
          destruct Hx as [Hx1 Hx2].
          rewrite Hqdec.
          rewrite <- N.add_1_r.
          lia. }
        rewrite N2Nat.inj_pred in Hconst1.
        lra.
      * (* m in [q0, q): the head term drops, the rest contributes zero *)
        apply (proj1 (N.leb_gt q m)) in Eb.
        assert (Hz : (fseg_taillogp (ev2 :: rest2) m == cp89_data_Q0)%Q).
        { apply fseg_taillogp_zero. intros e' He'.
          pose proof (fseg_sortedb_sem (ev2 :: rest2) q Hsr e' He') as Hlt.
          lia. }
        assert (Hc1 : (psiN (N.to_nat q0) == psiN (N.to_nat m))%Q).
        { apply fseg_psiN_const_ispp; [lia | lia |].
          intros x Hx.
          apply (fseg_gapscan_sem q0 q x); [exact Hq0q | exact Hgc | lia | lia]. }
        unfold cp89_data_Q0 in Hz.
        lra.
Qed.

(* ==================== the master induction over the pinned event list ======== *)

Definition fseg_hdq (evs : list (N * N * N * N)) : N :=
  match evs with
  | nil => 100000%N
  | (q, _, _, _) :: _ => q
  end.

Lemma fseg_sminus_nonneg : forall (evs : list (N * N * N * N)) (m : N),
  (0 <= fseg_sminus evs m)%Q.
Proof.
  intros evs m.
  induction evs as [| ev rest IH].
  - cbn [fseg_sminus]. unfold cp89_data_Q0. unfold Qle. cbn [Qnum Qden]. lia.
  - destruct ev as [e3 cl]. destruct e3 as [e2 cu]. destruct e2 as [q p].
    cbn [fseg_sminus]. destruct (N.leb q m).
    + pose proof IH. pose proof (fseg_accQ_nonneg cl). lra.
    + exact IH.
Qed.

Lemma fseg_sminus_le : forall (evs : list (N * N * N * N)) (m : N),
  (forall e, In e evs ->
     Qle_bool (cp89_data_qN (fseg_clof e))
              (Qmult (cp89_data_qN cp89_data_two40) (fseg_w (fseg_pof e))) = true) ->
  Qle_bool (fseg_sminus evs m) (fseg_taillogp evs m) = true.
Proof.
  intros evs m.
  induction evs as [| ev rest IH]; intros Hall.
  - reflexivity.
  - destruct ev as [e3 cl]. destruct e3 as [e2 cu]. destruct e2 as [q p].
    cbn [fseg_sminus fseg_taillogp fseg_clof fseg_pof].
    destruct (N.leb q m) eqn:Eb.
    + apply (proj2 (Qle_bool_iff _ _)).
      assert (Hh : (fseg_accQ cl <= fseg_w p)%Q).
      { apply (proj1 (Qle_bool_iff _ _)).
        apply (fseg_cl_bridge cl).
        exact (Hall (q, p, cu, cl) (or_introl eq_refl)). }
      assert (Hr : (fseg_sminus rest m <= fseg_taillogp rest m)%Q).
      { apply (proj1 (Qle_bool_iff _ _)). apply IH. intros e' He'.
        apply Hall. right. exact He'. }
      lra.
    + apply IH. intros e' He'. apply Hall. right. exact He'.
Qed.

Lemma fseg_master_aux : forall (evs : list (N * N * N * N)),
  forall q0 acc_u acc_l : N, forall vacc : Q,
  fseg_gapwf evs q0 = true ->
  fseg_sortedb evs q0 = true ->
  (forall e, In e evs -> exists j, (1 <= j <= 20)%N /\
     fseg_qof e = N.pow (fseg_pof e) j /\ cp89c_primespec (fseg_pof e)) ->
  cp89_data_acc_replay evs acc_u acc_l = true ->
  (forall e, In e evs ->
     Qle_bool (cp89_data_qN (fseg_clof e))
              (Qmult (cp89_data_qN cp89_data_two40) (fseg_w (fseg_pof e))) = true) ->
  Qle_bool (fseg_accQ acc_l) vacc = true ->
  (forall z : N, (q0 <= z)%N -> (z < fseg_hdq evs)%N -> (227 <= z)%N ->
     Qle_bool (Qmult Lminus_cert (cp89_data_qN z)) vacc = true) ->
  forall x : nat, (q0 <= N.of_nat x < 100000)%N -> (227 <= N.of_nat x)%N ->
  Qle_bool (Qmult Lminus_cert (cp89_data_qN (N.of_nat x)))
           (Qplus vacc (fseg_sminus evs (N.of_nat x))) = true.
Proof.
  intros evs.
  induction evs as [| ev rest IH];
    intros q0 acc_u acc_l vacc Hg Hs Hw Hrep Hcl Hab Hprev x Hx Hx227.
  - cbn [fseg_sminus].
    pose proof (Hprev (N.of_nat x) (proj1 Hx) (proj2 Hx) Hx227) as Hpv.
    apply (proj1 (Qle_bool_iff _ _)) in Hpv.
    apply (proj2 (Qle_bool_iff _ _)).
    unfold cp89_data_Q0.
    lra.
  - destruct ev as [e3 cl]. destruct e3 as [e2 cu]. destruct e2 as [q p].
    cbn [fseg_hdq fseg_sminus].
    apply andb_true_iff in Hg. destruct Hg as [Hgc Hgr].
    apply andb_true_iff in Hs. destruct Hs as [H1 Hsr].
    apply andb_true_iff in H1. destruct H1 as [Hsh Hbnd].
    assert (Hq0q : (q0 < q)%N) by (apply N.ltb_lt; exact Hsh).
    assert (Hq4 : (q < 100000)%N) by (apply N.ltb_lt; exact Hbnd).
    pose proof (fseg_replay_sem ((q, p, cu, cl) :: rest) acc_u acc_l Hrep)
      as Hrs.
    destruct Hrs as [Hchk Hrec].
    assert (Hab' : Qle_bool (fseg_accQ (N.add acc_l cl))
                            (Qplus vacc (fseg_accQ cl)) = true).
    { apply (proj2 (Qle_bool_iff _ _)).
      pose proof (fseg_accQ_plus acc_l cl) as Hp.
      apply (proj1 (Qle_bool_iff _ _)) in Hab.
      lra. }
    assert (Hqnext : (q < fseg_nextq rest)%N)
      by exact (fseg_nextq_gt rest q Hsr Hq4).
    assert (Hscanhead : fseg_gapscan q (fseg_nextq rest) = true)
      by exact (fseg_gapwf_head_scan rest q Hgr Hqnext).
    assert (Hispp227 : fseg_ispp 227%N = true) by (vm_compute; reflexivity).
    assert (Hprev' : forall z : N, (q <= z)%N -> (z < fseg_nextq rest)%N ->
      (227 <= z)%N ->
      Qle_bool (Qmult Lminus_cert (cp89_data_qN z))
               (Qplus vacc (fseg_accQ cl)) = true).
    { intros z Hz1 Hz2 Hz227.
      destruct (N.le_gt_cases (fseg_nextq rest) 227%N) as [Hn227 | Hg227].
      - exfalso. lia.
      - assert (Hq227 : (227 <= q)%N).
        { destruct (N.le_gt_cases 227%N q) as [Hle | Hgt]; [exact Hle |].
          exfalso.
          pose proof (fseg_gapscan_sem q (fseg_nextq rest) 227%N
            Hqnext Hscanhead ltac:(lia) ltac:(lia)) as Hf.
          rewrite Hispp227 in Hf. discriminate Hf. }
        assert (Eg2 : N.leb 227%N q = true) by (apply N.leb_le; exact Hq227).
        rewrite Eg2 in Hchk. apply andb_true_iff in Hchk.
        destruct Hchk as [Hl1 _].
        apply N.leb_le in Hl1.
        pose proof (fseg_replay_Q (N.pred (fseg_nextq rest))
                      (N.add acc_l cl) Hl1) as Hq1.
        assert (Hzpn : (z <= N.pred (fseg_nextq rest))%N)
          by exact (fseg_le_pred z (fseg_nextq rest) Hz2).
        pose proof (fseg_Lmul_mono z (N.pred (fseg_nextq rest)) Hzpn) as Hmono.
        apply (proj1 (Qle_bool_iff _ _)) in Hmono.
        apply (proj1 (Qle_bool_iff _ _)) in Hq1.
        pose proof (fseg_accQ_plus acc_l cl) as Hp2.
        apply (proj1 (Qle_bool_iff _ _)) in Hab.
        apply (proj2 (Qle_bool_iff _ _)).
        lra. }
    destruct (N.leb q (N.of_nat x)) eqn:Ex.
    + (* x at or after the head event *)
      destruct (N.lt_ge_cases (N.of_nat x) (fseg_nextq rest)) as [Hxlt | Hxge].
      * (* the segment [q, next): the replay check at q certifies it *)
        assert (Hq227 : (227 <= q)%N).
        { destruct (N.le_gt_cases 227%N q) as [Hle | Hgt]; [exact Hle |].
          exfalso.
          pose proof (fseg_gapscan_sem q (fseg_nextq rest) 227%N
            Hqnext Hscanhead ltac:(lia) ltac:(lia)) as Hf.
          rewrite Hispp227 in Hf. discriminate Hf. }
        assert (Eg2 : N.leb 227%N q = true) by (apply N.leb_le; exact Hq227).
        rewrite Eg2 in Hchk. apply andb_true_iff in Hchk.
        destruct Hchk as [Hl1 _].
        apply N.leb_le in Hl1.
        pose proof (fseg_replay_Q (N.pred (fseg_nextq rest))
                      (N.add acc_l cl) Hl1) as Hq1.
        assert (Hxn : (N.of_nat x <= N.pred (fseg_nextq rest))%N)
          by exact (fseg_le_pred (N.of_nat x) (fseg_nextq rest) Hxlt).
        pose proof (fseg_Lmul_mono (N.of_nat x)
                      (N.pred (fseg_nextq rest)) Hxn) as Hmono.
        apply (proj1 (Qle_bool_iff _ _)) in Hmono.
        apply (proj1 (Qle_bool_iff _ _)) in Hq1.
        apply (proj1 (Qle_bool_iff _ _)) in Hab.
        pose proof (fseg_accQ_plus acc_l cl) as Hp2.
        pose proof (fseg_sminus_nonneg rest (N.of_nat x)) as Htnn.
        apply (proj2 (Qle_bool_iff _ _)).
        lra.
      * (* x at or after the next event: recurse *)
        assert (Hrec2 : Qle_bool (Qmult Lminus_cert (cp89_data_qN (N.of_nat x)))
                          (Qplus (Qplus vacc (fseg_accQ cl))
                                 (fseg_sminus rest (N.of_nat x))) = true).
        { apply (IH q (N.add acc_u cu) (N.add acc_l cl)
                   (Qplus vacc (fseg_accQ cl))).
          - exact Hgr.
          - exact Hsr.
          - intros e' He'. apply Hw. right. exact He'.
          - exact Hrec.
          - intros e' He'. apply Hcl. right. exact He'.
          - exact Hab'.
          - exact Hprev'.
          - split; lia.
          - exact Hx227. }
        apply (proj1 (Qle_bool_iff _ _)) in Hrec2.
        apply (proj2 (Qle_bool_iff _ _)).
        lra.
    + (* x before the head event: the parent mid-gap certificate covers it *)
      apply (proj1 (N.leb_gt q (N.of_nat x))) in Ex.
      assert (Htnz : (fseg_sminus rest (N.of_nat x) == cp89_data_Q0)%Q).
      { apply fseg_sminus_zero. intros e' He'.
        pose proof (fseg_sortedb_sem rest q Hsr e' He') as Hlt.
        lia. }
      pose proof (Hprev (N.of_nat x) (proj1 Hx) Ex Hx227) as Hpv.
      apply (proj1 (Qle_bool_iff _ _)) in Hpv.
      apply (proj2 (Qle_bool_iff _ _)).
      unfold cp89_data_Q0 in Htnz.
      lra.
Qed.

(* ==================== the pinned scans at the application form ============== *)

(* the scan truths of the scans leaf are stated over run constants; every
   consumer below needs the scans directly at the pinned list, and a proof
   must never convert a run constant against its defining scan, because
   the kernel-side conversion walks the pinned list in the lazy machine.
   The three faces are therefore discharged here by vm_compute, whose
   cast is checked by the kernel on the virtual machine. *)
Lemma fseg_gapwf_true : fseg_gapwf events_scaled 0%N = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fseg_sortedb_true : fseg_sortedb events_scaled 0%N = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fseg_replay_true : cp89_data_acc_replay events_scaled 0%N 0%N = true.
Proof. vm_compute. reflexivity. Qed.

(* ==================== the per-event cl bridge from the chunk faces ========== *)

(* the per-event cl face over the whole pinned list, assembled from the
   five chunk cl faces: the list unfolds to the chunk concatenation, so
   the membership routes to the owning chunk by in_app_or and every
   conversion stays at chunk granularity *)
Lemma fseg_cl_of : forall e, In e events_scaled -> cl_check e = true.
Proof.
  intros e He.
  unfold events_scaled in He.
  destruct (in_app_or _ _ _ He) as [Hea | Hebcd].
  - exact (fseg_cl_of_a e Hea).
  - destruct (in_app_or _ _ _ Hebcd) as [Heb | Hecd].
    + exact (fseg_cl_of_b e Heb).
    + destruct (in_app_or _ _ _ Hecd) as [Hec | Hed].
      * exact (fseg_cl_of_c e Hec).
      * destruct (in_app_or _ _ _ Hed) as [Hed1 | Hed2].
        -- exact (fseg_cl_of_d e Hed1).
        -- exact (fseg_cl_of_e e Hed2).
Qed.

(* the per-event bridge of the master induction: the grid value cl of the
   event is at most 2^40 times the step weight fseg_w of its base prime,
   because the new part of a prime is the prime itself *)
Lemma fseg_clinst : forall e : N * N * N * N,
  In e events_scaled ->
  cp89c_primespec (fseg_pof e) ->
  Qle_bool (cp89_data_qN (fseg_clof e))
           (Qmult (cp89_data_qN cp89_data_two40) (fseg_w (fseg_pof e))) = true.
Proof.
  intros [[[q p] cu] clv] He Hpp.
  pose proof (fseg_cl_of (q, p, cu, clv) He) as Hc0.
  unfold cl_check in Hc0.
  cbn [fseg_clof fseg_pof] in Hc0 |- *.
  pose proof (fseg_newpart_pbase p 1%N Hpp ltac:(lia)) as Hpb1.
  assert (Ep1 : N.pow p 1%N = p%N) by apply N.pow_1_r.
  rewrite Ep1 in Hpb1.
  unfold fseg_w. rewrite Hpb1.
  exact Hc0.
Qed.

(* ==================== the deliverable faces ================================= *)

(* the finite-segment lower bound: for every natural x in the certified
   window, Lminus_cert = 9617766067 / 10^10 of leaf_constants (the
   PROOF-SPEC line 255 literal) times x is at most the psi step sum at x *)
Theorem psi_lower_finite_segment : forall x : nat, (227 <= x < 100000)%nat ->
  fsQleT (Qmult Lminus_cert (cp89_data_qN (N.of_nat x))) (psiN x).
Proof.
  intros x Hx. destruct Hx as [Hx1 Hx2].
  assert (HxN1 : (227 <= N.of_nat x)%N)
    by exact (fseg_nat_le_N 227%nat x Hx1).
  assert (HxN2 : (N.of_nat x < 100000)%N)
    by exact (fseg_nat_lt_N x 100000%nat Hx2).
  assert (Hwinst : forall e, In e events_scaled ->
    exists j, (1 <= j <= 20)%N /\
      fseg_qof e = N.pow (fseg_pof e) j /\ cp89c_primespec (fseg_pof e)).
  { intros e He.
    unfold events_scaled in He.
    destruct (in_app_or _ _ _ He) as [Hea | Hebcd].
    - apply fseg_wfchk_sem. exact (fseg_wf_true_a e Hea).
    - destruct (in_app_or _ _ _ Hebcd) as [Heb | Hecd].
      + apply fseg_wfchk_sem. exact (fseg_wf_true_b e Heb).
      + destruct (in_app_or _ _ _ Hecd) as [Hec | Hed].
        * apply fseg_wfchk_sem. exact (fseg_wf_true_c e Hec).
        * destruct (in_app_or _ _ _ Hed) as [Hed1 | Hed2].
          -- apply fseg_wfchk_sem. exact (fseg_wf_true_d e Hed1).
          -- apply fseg_wfchk_sem. exact (fseg_wf_true_e e Hed2). }
  assert (Hclinst : forall e, In e events_scaled ->
    Qle_bool (cp89_data_qN (fseg_clof e))
             (Qmult (cp89_data_qN cp89_data_two40) (fseg_w (fseg_pof e)))
             = true).
  { intros e He. destruct (Hwinst e He) as [j [_ [_ Hpp]]].
    exact (fseg_clinst e He Hpp). }
  assert (Hab : Qle_bool (fseg_accQ 0%N) cp89_data_Q0 = true).
  { vm_compute. reflexivity. }
  assert (Hhd : (fseg_hdq events_scaled = 2%N)).
  { vm_compute. reflexivity. }
  assert (Hprev : forall z : N, (0 <= z)%N ->
    (z < fseg_hdq events_scaled)%N -> (227 <= z)%N ->
    Qle_bool (Qmult Lminus_cert (cp89_data_qN z)) cp89_data_Q0 = true).
  { intros z Hz1 Hz2 Hz227.
    rewrite Hhd in Hz2.
    exfalso. lia. }
  pose proof (fseg_master_aux events_scaled 0%N 0%N 0%N cp89_data_Q0
    fseg_gapwf_true fseg_sortedb_true Hwinst fseg_replay_true Hclinst Hab
    Hprev x (conj (N.le_0_l (N.of_nat x)) HxN2) HxN1) as Hbound.
  apply (proj1 (Qle_bool_iff _ _)) in Hbound.
  assert (Hid : (psiN (N.to_nat (N.of_nat x))
                 == Qplus (psiN (N.to_nat 0%N))
                         (fseg_taillogp events_scaled (N.of_nat x)))%Q).
  { apply (fseg_taillogp_aux events_scaled 0%N fseg_gapwf_true
      fseg_sortedb_true Hwinst ltac:(lia)
      (N.of_nat x) (conj (N.le_0_l (N.of_nat x)) HxN2)). }
  rewrite Nat2N.id in Hid.
  change (N.to_nat 0%N) with 0%nat in Hid.
  rewrite psiN_0 in Hid.
  assert (Htsl : Qle_bool (fseg_sminus events_scaled (N.of_nat x))
                          (fseg_taillogp events_scaled (N.of_nat x)) = true)
    by (apply fseg_sminus_le; exact Hclinst).
  apply (proj1 (Qle_bool_iff _ _)) in Htsl.
  apply fsqle_of.
  apply (proj2 (Qle_bool_iff _ _)).
  lra.
Qed.

(* the twin face at the 25/26 literal: the certified lower literal
   Lminus_cert dominates 25/26, and the grid value is nonnegative, so the
   multiplication by the pinned quantity preserves the order *)
Theorem psi_lower_fseg_25_26 : forall x : nat, (227 <= x < 100000)%nat ->
  fsQleT (Qmult (25 # 26)%Q (cp89_data_qN (N.of_nat x))) (psiN x).
Proof.
  intros x Hx.
  pose proof (psi_lower_finite_segment x Hx) as H1.
  apply fsqle_imp in H1.
  apply (proj1 (Qle_bool_iff _ _)) in H1.
  assert (Hqx : (0 <= cp89_data_qN (N.of_nat x))%Q).
  { apply (fseg_nle_Q 0%N (N.of_nat x)). apply N.le_0_l. }
  assert (Hgt : ((25 # 26)%Q <= Lminus_cert)%Q).
  { (* the strict order of the two pinned literals; the same order is
       independently vm_compute-certified in leaf_constants as
       Lminus_gt_25_26, and the two-rational comparison here is
       discharged exactly by linear arithmetic *)
    unfold cp89_data_c41l, Lminus_cert. lra. }
  apply fsqle_of.
  apply (proj2 (Qle_bool_iff _ _)).
  pose proof (Qmult_le_compat_r (25 # 26)%Q Lminus_cert
                (cp89_data_qN (N.of_nat x)) Hgt Hqx) as H2.
  lra.
Qed.

(* the audit prints: every statement of this leaf is closed under the *)
(* global context; the data faces it consumes are closed in their own *)
(* leaves (cp89c_s6_leaf_fseg_scans, cp89c_s6_leaf_fseg_wfa..d,       *)
(* cp89c_s6_leaf_fseg_cle, cp89c_s6_leaf_fseg_clscan)                 *)
Print Assumptions psiN_NsuccN.
Print Assumptions fseg_psiN_const_ispp.
Print Assumptions fseg_gapscan_sem.
Print Assumptions fseg_gapwf_sem.
Print Assumptions fseg_replay_sem.
Print Assumptions fseg_taillogp_aux.
Print Assumptions fseg_master_aux.
Print Assumptions fseg_gapwf_true.
Print Assumptions fseg_sortedb_true.
Print Assumptions fseg_replay_true.
Print Assumptions fseg_cl_of.
Print Assumptions fseg_clinst.
Print Assumptions psi_lower_finite_segment.
Print Assumptions psi_lower_fseg_25_26.
