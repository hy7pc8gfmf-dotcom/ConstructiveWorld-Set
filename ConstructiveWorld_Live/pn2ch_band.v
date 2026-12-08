(* ========================================================================= *)
(* Mission:        Band counting inside base-b digit positions: the block    *)
(*                 q*(b*c') <= n < (q+1)*(b*c') carries exactly one          *)
(*                 representative of each residue digit, giving the exact    *)
(*                 per-block count band_full and the clamped global bound    *)
(*                 band_clamped consumed by the Champernowne tail estimate.  *)
(* Dependencies:   pn2ch_base (tactic kit, Nsum/Ncnt engine) + Rocq Stdlib   *)
(*                 (Bool, PArith, NArith, ZArith, QArith, Qpower, Qabs,      *)
(*                 Qround, Qfield, Lia, Lqa) + C0_SetOrderQ.                 *)
(* References:     Constructive digit-band counting; ConstructiveWorld-Set   *)
(*                 specification.                                            *)
(* Constructivity: Zero assumption imports, zero Prop statements or fields, zero         *)
(*                 Obj.magic, zero Admitted; all proofs Defined.             *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                   -Q <sandbox> "" pn2ch_band.v                            *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Qfield Lia Lqa.
Require Import C0_SetOrderQ.
Require Import pn2ch_base.

Open Scope Q_scope.
Open Scope N_scope.

(* ------------------------------------------------------------------------- *)
(* 6. Band Counting inside Base-b Digit Positions                            *)
(* ------------------------------------------------------------------------- *)

Definition nmin (x y : N) : N := if N.leb x y then x else y.

Lemma nmin_eq_left : forall x y : N, NleS x y -> nmin x y = x.
Proof.
  intros x y H. hypNle2 H Hle.
  unfold nmin. rewrite (proj2 (N.leb_le x y) Hle). reflexivity.
Defined.

Lemma nmin_eq_right : forall x y : N, NleS y x -> nmin x y = y.
Proof.
  intros x y H. hypNle2 H Hle.
  unfold nmin.
  destruct (x <=? y) eqn:Exy.
  - pose proof (proj1 (N.leb_le x y) Exy). lia.
  - reflexivity.
Defined.

Definition band_clamp (len c' a : N) : N :=
  (nmin len ((a + 1) * c') - nmin len (a * c'))%N.

Lemma band_clamp_succ : forall (len c' a : N),
  NeqS (band_clamp (N.succ len) c' a)
       ((band_clamp len c' a
        + (if N.leb (a * c') len then if N.ltb len ((a + 1) * c') then 1%N else 0%N else 0%N))%N).
Proof.
  intros len c' a.
  destruct (N.leb (a * c') len) eqn:I1.
  - apply N.leb_le in I1.
    destruct (N.ltb len ((a + 1) * c')) eqn:I4.
    + apply N.ltb_lt in I4.
      unfold band_clamp.
      assert (Hv1 : nmin (N.succ len) ((a + 1) * c') = (N.succ len)%N)
        by (apply nmin_eq_left; goalNle2).
      assert (Hv2 : nmin (N.succ len) (a * c') = (a * c')%N)
        by (apply nmin_eq_right; goalNle2).
      assert (Hv3 : nmin len ((a + 1) * c') = len) by (apply nmin_eq_left; goalNle2).
      assert (Hv4 : nmin len (a * c') = (a * c')%N) by (apply nmin_eq_right; goalNle2).
      rewrite Hv1, Hv2, Hv3, Hv4. goalNeq2lia.
    + apply N.ltb_ge in I4.
      unfold band_clamp.
      assert (Hv1 : nmin (N.succ len) ((a + 1) * c') = ((a + 1) * c')%N)
        by (apply nmin_eq_right; goalNle2).
      assert (Hv2 : nmin (N.succ len) (a * c') = (a * c')%N)
        by (apply nmin_eq_right; goalNle2).
      assert (Hv3 : nmin len ((a + 1) * c') = ((a + 1) * c')%N)
        by (apply nmin_eq_right; goalNle2).
      assert (Hv4 : nmin len (a * c') = (a * c')%N)
        by (apply nmin_eq_right; goalNle2).
      rewrite Hv1, Hv2, Hv3, Hv4. goalNeq2lia.
  - apply N.leb_gt in I1.
    destruct (N.ltb len ((a + 1) * c')) eqn:I4.
    + apply N.ltb_lt in I4.
      unfold band_clamp.
      assert (Hv1 : nmin (N.succ len) ((a + 1) * c') = (N.succ len)%N)
        by (apply nmin_eq_left; goalNle2).
      assert (Hv2 : nmin (N.succ len) (a * c') = (N.succ len)%N)
        by (apply nmin_eq_left; goalNle2).
      assert (Hv3 : nmin len ((a + 1) * c') = len) by (apply nmin_eq_left; goalNle2).
      assert (Hv4 : nmin len (a * c') = len) by (apply nmin_eq_left; goalNle2).
      rewrite Hv1, Hv2, Hv3, Hv4. goalNeq2lia.
    + apply N.ltb_ge in I4.
      unfold band_clamp.
      assert (Hv1 : nmin (N.succ len) ((a + 1) * c') = ((a + 1) * c')%N)
        by (apply nmin_eq_right; goalNle2).
      assert (Hv2 : nmin (N.succ len) (a * c') = (N.succ len)%N)
        by (apply nmin_eq_left; goalNle2).
      assert (Hv3 : nmin len ((a + 1) * c') = ((a + 1) * c')%N)
        by (apply nmin_eq_right; goalNle2).
      assert (Hv4 : nmin len (a * c') = len) by (apply nmin_eq_left; goalNle2).
      rewrite Hv1, Hv2, Hv3, Hv4. goalNeq2lia.
Defined.

Lemma band_point : forall (b c' q a k : N), NleS 2 b -> NleS 1 c' -> NltS a b ->
  NltS k (b * c') ->
  BoolEq (N.eqb (N.modulo ((q * (b * c') + k) / c') b) a)
         (andb (N.leb (a * c') k) (N.ltb k ((a + 1) * c'))).
Proof.
  intros b c' q a k Hb Hc'1 Hab Hk.
  hypNle2 Hb Pb. hypNle2 Hc'1 Pc1. hypNlt2 Hab Pab. hypNlt2 Hk Pk.
  assert (Hb0 : b <> 0%N) by lia.
  assert (Hc0 : c' <> 0%N) by lia.
  assert (Hassoc : (((q * b) * c' + k)%N = (q * (b * c') + k)%N))
    by (rewrite N.mul_assoc; reflexivity).
  assert (Hdiv : ((q * (b * c') + k) / c')%N = (q * b + k / c')%N).
  { rewrite (N.mul_assoc q b c').
    rewrite (N.div_add_l (q * b) c' k Hc0). reflexivity. }
  rewrite Hdiv.
  assert (Hwlt : (k / c' < b)%N).
  { apply (N.div_lt_upper_bound k c' b Hc0).
    rewrite N.mul_comm. exact Pk. }
  rewrite (N.add_comm (q * b) (k / c')).
  rewrite (N.mod_add (k / c') q b Hb0).
  rewrite (N.mod_small (k / c') b Hwlt).
  destruct (N.leb (a * c') k) eqn:EA; destruct (N.ltb k ((a + 1) * c')) eqn:EB; cbn.
  - destruct (N.eqb (k / c') a) eqn:E1.
    + exact (booleq_refl true).
    + exfalso.
      apply N.eqb_neq in E1.
      assert (Hge : (a <= k / c')%N).
      { apply (N.div_le_lower_bound k c' a Hc0).
        rewrite N.mul_comm. apply N.leb_le in EA. exact EA. }
      assert (Hle2 : (k / c' <= a)%N).
      { assert (Hlt2 : (k / c' < (a + 1))%N).
        { apply (N.div_lt_upper_bound k c' (a + 1) Hc0).
          rewrite (N.mul_comm c' (a + 1)). apply N.ltb_lt in EB. exact EB. }
        lia. }
      lia.
  - destruct (N.eqb (k / c') a) eqn:E1.
    + exfalso.
      pose proof (N.div_mod k c' Hc0) as Hdm.
      pose proof (N.mod_lt k c' Hc0) as Hml.
      apply N.eqb_eq in E1. rewrite E1 in Hdm.
      apply N.ltb_ge in EB. lia.
    + exact (booleq_refl false).
  - destruct (N.eqb (k / c') a) eqn:E1.
    + exfalso.
      pose proof (N.mul_div_le k c' Hc0) as Hmd.
      apply N.eqb_eq in E1. rewrite E1 in Hmd.
      apply N.leb_gt in EA. lia.
    + exact (booleq_refl false).
  - destruct (N.eqb (k / c') a) eqn:E1.
    + exfalso.
      pose proof (N.mul_div_le k c' Hc0) as Hmd.
      apply N.eqb_eq in E1. rewrite E1 in Hmd.
      apply N.leb_gt in EA. lia.
    + exact (booleq_refl false).
Defined.

Lemma Ncnt_split : forall (lo m1 m2 : N) (P : N -> bool),
  NeqS (Ncnt lo (m1 + m2) P) ((Ncnt lo m1 P + Ncnt (lo + m1) m2 P)%N).
Proof.
  intros lo m1 m2 P. unfold Ncnt.
  pose proof (Nsum_split lo m1 m2 (fun x => if P x then 1%N else 0%N)) as Hs.
  hypNeq2 Hs Es. goalNeq2_eq Es.
Defined.

Lemma band_aux : forall (b c' q a len : N), NleS 2 b -> NleS 1 c' -> NltS a b ->
  NleS len (b * c') ->
  NeqS (Ncnt (q * (b * c')) len (fun n => N.eqb (N.modulo (n / c') b) a))
       (band_clamp len c' a).
Proof.
  intros b c' q a len Hb Hc'1 Hab. hypNle2 Hb Pb. hypNle2 Hc'1 Pc1. hypNlt2 Hab Pab.
  induction len as [| n IH] using N.peano_rect; intros Hlen.
  - assert (Hz : Ncnt (q * (b * c')) 0%N (fun n => N.eqb (N.modulo (n / c') b) a) = 0%N)
      by reflexivity.
    rewrite Hz. unfold band_clamp.
    assert (Hv1 : nmin 0%N ((a + 1) * c') = 0%N).
    { unfold nmin. destruct (N.leb 0 ((a + 1) * c')) eqn:Exy.
      - reflexivity.
      - exfalso. apply N.leb_gt in Exy. lia. }
    assert (Hv2 : nmin 0%N (a * c') = 0%N).
    { unfold nmin. destruct (N.leb 0 (a * c')) eqn:Exy.
      - reflexivity.
      - exfalso. apply N.leb_gt in Exy. lia. }
    rewrite Hv1, Hv2.
    assert (Pz : 0%N = (0 - 0)%N) by reflexivity.
    goalNeq2_eq Pz.
  - hypNle2 Hlen Hlen2.
    pose proof (Nsum_succ (q * (b * c')) n
      (fun x => if N.eqb (N.modulo (x / c') b) a then 1%N else 0%N)) as Hs.
    unfold Ncnt.
    hypNeq2 Hs Es. rewrite Es. cbn beta.
    assert (Hbpk : NltS n (b * c')) by goalNlt2.
    pose proof (band_point b c' q a n Hb Hc'1 Hab Hbpk) as Hbp.
    pose proof (band_clamp_succ n c' a) as Hbc. hypNeq2 Hbc Ebc. rewrite Ebc.
    assert (Hbq : N.eqb (N.modulo ((q * (b * c') + n) / c') b) a
                = andb (N.leb (a * c') n) (N.ltb n ((a + 1) * c')))
      by (destruct Hbp; reflexivity).
    destruct (N.leb (a * c') n) eqn:EA2; destruct (N.ltb n ((a + 1) * c')) eqn:EB2; cbn; rewrite Hbq; cbn.
    + assert (Hlenn : NleS n (b * c')) by goalNle2.
      hypNeq2 (IH Hlenn) Ei. unfold Ncnt in Ei.
      assert (P : (Nsum (q * (b * c')) n
                     (fun x => if N.eqb (N.modulo (x / c') b) a then 1%N else 0%N) + 1%N)%N
               = (band_clamp n c' a + 1%N)%N) by lia.
      goalNeq2_eq P.
    + assert (Hlenn : NleS n (b * c')) by goalNle2.
      hypNeq2 (IH Hlenn) Ei. unfold Ncnt in Ei.
      assert (P : (Nsum (q * (b * c')) n
                     (fun x => if N.eqb (N.modulo (x / c') b) a then 1%N else 0%N) + 0%N)%N
               = (band_clamp n c' a + 0%N)%N) by lia.
      goalNeq2_eq P.
    + assert (Hlenn : NleS n (b * c')) by goalNle2.
      hypNeq2 (IH Hlenn) Ei. unfold Ncnt in Ei.
      assert (P : (Nsum (q * (b * c')) n
                     (fun x => if N.eqb (N.modulo (x / c') b) a then 1%N else 0%N) + 0%N)%N
               = (band_clamp n c' a + 0%N)%N) by lia.
      goalNeq2_eq P.
    + assert (Hlenn : NleS n (b * c')) by goalNle2.
      hypNeq2 (IH Hlenn) Ei. unfold Ncnt in Ei.
      assert (P : (Nsum (q * (b * c')) n
                     (fun x => if N.eqb (N.modulo (x / c') b) a then 1%N else 0%N) + 0%N)%N
               = (band_clamp n c' a + 0%N)%N) by lia.
      goalNeq2_eq P.
Defined.

Lemma band_full : forall (b c' q a : N), NleS 2 b -> NleS 1 c' -> NltS a b ->
  NeqS (Ncnt (q * (b * c')) (b * c') (fun n => N.eqb (N.modulo (n / c') b) a)) c'.
Proof.
  intros b c' q a Hb Hc'1 Hab. hypNle2 Hb Pb. hypNle2 Hc'1 Pc1. hypNlt2 Hab Pab.
  assert (Hle0 : NleS (b * c') (b * c')) by apply NleS_refl.
  pose proof (band_aux b c' q a (b * c') Hb Hc'1 Hab Hle0) as Hx. hypNeq2 Hx Ex.
  assert (Hfc : band_clamp (b * c') c' a = c').
  { unfold band_clamp.
    assert (H1p : ((a + 1) * c' <= b * c')%N)
      by (apply N.mul_le_mono_nonneg_r; [apply N.le_0_l | lia]).
    assert (Hc1 : NleS ((a + 1) * c') (b * c')) by goalNle2.
    assert (Hc2 : NleS (a * c') (b * c')) by goalNle2.
    rewrite (nmin_eq_right (b * c') ((a + 1) * c') Hc1).
    rewrite (nmin_eq_right (b * c') (a * c') Hc2).
    assert (Hd : (((a + 1) * c' - a * c')%N = c')) by nia.
    rewrite Hd. reflexivity. }
  rewrite Ex, Hfc.
  assert (P : c'%N = c'%N) by reflexivity.
  goalNeq2_eq P.
Defined.

Lemma Ncnt_blocks : forall (c Q0 Q : N) (P : N -> bool),
  NeqS (Ncnt (Q0 * c) (Q * c) P) (Nsum 0%N Q (fun i => Ncnt ((Q0 + i) * c) c P)).
Proof.
  intros c Q0 Q P.
  induction Q as [| n IH] using N.peano_rect.
  - assert (P0 : Ncnt (Q0 * c) (0 * c) P
              = Nsum 0%N 0%N (fun i => Ncnt ((Q0 + i) * c) c P)) by reflexivity.
    goalNeq2_eq P0.
  - pose proof (Nsum_succ 0%N n (fun i => Ncnt ((Q0 + i) * c) c P)) as Hs.
    hypNeq2 Hs Es. rewrite Es.
    hypNeq2 IH Ei.
    assert (Hlen : (N.succ n * c)%N = (n * c + c)%N) by (rewrite N.mul_succ_l; lia).
    pose proof (Ncnt_split (Q0 * c) (n * c) c P) as Hx. hypNeq2 Hx Ex.
    assert (Hlo : ((Q0 * c) + n * c)%N = ((Q0 + n) * c)%N)
      by (rewrite N.mul_add_distr_r; reflexivity).
    rewrite Hlen, Ex, Hlo.
    assert (Ht : (fun i => Ncnt ((Q0 + i) * c) c P) (0 + n) = Ncnt ((Q0 + n) * c) c P)
      by reflexivity.
    rewrite Ht.
    assert (Pq : (Ncnt (Q0 * c) (n * c) P + Ncnt ((Q0 + n) * c) c P)%N
             = (Nsum 0%N n (fun i => Ncnt ((Q0 + i) * c) c P)
              + Ncnt ((Q0 + n) * c) c P)%N).
    { rewrite Ei. reflexivity. }
    goalNeq2_eq Pq.
Defined.

Lemma Nmul_le_split : forall (b x u v : N), NleS 2 b -> NleS x u -> NleS x v ->
  NleS (b * x) ((u + (b - 1) * v)%N).
Proof.
  intros b x u v Hb Hxu Hxv. hypNle2 Hb Pb. hypNle2 Hxu P1. hypNle2 Hxv P2.
  assert (Hbp : (0 <= b - 1)%N) by lia.
  destruct (NleS_dec u v) as [Huv | Hvu].
  - hypNle2 Huv Huv2.
    assert (Hm : (b * x <= b * u)%N)
      by (apply N.mul_le_mono_nonneg_l; [apply N.le_0_l | exact P1]).
    assert (Hbu : (b * u <= (u + (b - 1) * u))%N).
    { assert (Hbsucc : b = N.succ (b - 1)%N) by lia.
      rewrite Hbsucc, N.mul_succ_l. nia. }
    assert (Hmv : ((b - 1) * u <= (b - 1) * v)%N)
      by (apply N.mul_le_mono_nonneg_l; [lia | exact Huv2]).
    goalNle2.
  - apply NltS_leS in Hvu. hypNle2 Hvu Hvu2.
    assert (Hm : (b * x <= b * v)%N)
      by (apply N.mul_le_mono_nonneg_l; [apply N.le_0_l | exact P2]).
    assert (Hbv : (b * v <= (v + (b - 1) * v))%N).
    { assert (Hbsucc : b = N.succ (b - 1)%N) by lia.
      rewrite Hbsucc, N.mul_succ_l. nia. }
    goalNle2.
Defined.

Lemma band_clamped : forall (b c' lo len a : N), NleS 2 b -> NleS 1 c' -> NltS a b ->
  NleS (b * Ncnt lo len (fun n => N.eqb (N.modulo (n / c') b) a))
       ((len + 2 * ((b - 1) * c'))%N).
Proof.
  intros b c' lo len a Hb Hc'1 Hab.
  hypNle2 Hb Pb. hypNle2 Hc'1 Pc1. hypNlt2 Hab Pab.
  assert (Hb0 : b <> 0%N) by lia.
  assert (Hcz : ((b * c') <> 0)%N) by lia.
  pose proof (N.div_mod lo (b * c') Hcz) as Hdm.
  remember (lo / (b * c')) as q1 eqn:Eq1.
  remember (lo mod (b * c')) as rho eqn:Eq2.
  pose proof (N.mod_lt lo (b * c') Hcz) as Hmr.
  assert (Hrho : (rho < b * c')%N) by (rewrite <- Eq2 in Hmr; exact Hmr).
  assert (Hlo_eq : lo = (q1 * (b * c') + rho)%N) by lia.
  destruct (N.leb len ((b * c') - rho)) eqn:Ecase.
  - apply N.leb_le in Ecase.
    assert (Hcnt1 : NleS (Ncnt lo len (fun n => N.eqb (N.modulo (n / c') b) a)) len)
      by (apply Ncnt_len_bound).
    assert (Hcnt2 : NleS (Ncnt lo len (fun n => N.eqb (N.modulo (n / c') b) a)) c').
    { assert (Hs1 : NleS (q1 * (b * c')) lo) by goalNle2.
      assert (Hs2 : NleS (lo + len) (q1 * (b * c') + b * c')) by goalNle2.
      pose proof (Ncnt_subint_mono (q1 * (b * c')) (b * c') lo len
        (fun n => N.eqb (N.modulo (n / c') b) a) Hs1 Hs2) as Hx.
      pose proof (band_full b c' q1 a Hb Hc'1 Hab) as Hf. hypNeq2 Hf Hf2.
      rewrite Hf2 in Hx. exact Hx. }
    assert (Hfin : NleS (b * Ncnt lo len (fun n => N.eqb (N.modulo (n / c') b) a))
                          ((len + (b - 1) * c')%N))
      by (apply (Nmul_le_split b (Ncnt lo len (fun n => N.eqb (N.modulo (n / c') b) a)) len c');
          [exact Hb | exact Hcnt1 | exact Hcnt2]).
    hypNle2 Hfin Hfin2.
    goalNle2.
  - apply N.leb_gt in Ecase.
    assert (HlenRH : len = ((b * c') - rho + (len - ((b * c') - rho)))%N) by lia.
    rewrite HlenRH.
    pose proof (Ncnt_split lo ((b * c') - rho) (len - ((b * c') - rho))
      (fun n => N.eqb (N.modulo (n / c') b) a)) as Hs1. hypNeq2 Hs1 Es1. rewrite Es1.
    remember (len - ((b * c') - rho)) as R eqn:EqR.
    pose proof (N.div_mod R (b * c') Hcz) as HdmR.
    remember (R / (b * c')) as q2 eqn:Eq3.
    remember (R mod (b * c')) as tl eqn:Eq4.
    pose proof (N.mod_lt R (b * c') Hcz) as Hmr2.
    assert (Htl : (tl < b * c')%N) by (rewrite <- Eq4 in Hmr2; exact Hmr2).
    assert (HR : R = (q2 * (b * c') + tl)%N) by lia.
    rewrite HR.
    pose proof (Ncnt_split (lo + ((b * c') - rho)) (q2 * (b * c')) tl
      (fun n => N.eqb (N.modulo (n / c') b) a)) as Hs2. hypNeq2 Hs2 Es2. rewrite Es2.
    assert (Hhead_end : (lo + ((b * c') - rho))%N = ((q1 + 1) * (b * c'))%N) by lia.
    rewrite Hhead_end.
    assert (Htail_start : ((q1 + 1) * (b * c') + q2 * (b * c'))%N
                       = ((q1 + 1 + q2) * (b * c'))%N)
      by (rewrite <- N.mul_add_distr_r; reflexivity).
    rewrite Htail_start.
    assert (Hint : Ncnt ((q1 + 1) * (b * c')) (q2 * (b * c'))
                     (fun n => N.eqb (N.modulo (n / c') b) a) = (q2 * c')%N).
    { pose proof (Ncnt_blocks (b * c') (q1 + 1) q2
        (fun n => N.eqb (N.modulo (n / c') b) a)) as Hb1. hypNeq2 Hb1 Eb1. rewrite Eb1.
      assert (Hpt : forall i : N, NltS i q2 ->
        Ncnt (((q1 + 1) + i) * (b * c')) (b * c')
          (fun n => N.eqb (N.modulo (n / c') b) a) = c').
      { intros i Hi. hypNlt2 Hi Pi.
        pose proof (band_full b c' ((q1 + 1) + i) a Hb Hc'1 Hab) as Hf.
        hypNeq2 Hf Ef. exact Ef. }
      pose proof (Nsum_ext q2 0%N
        (fun i => Ncnt (((q1 + 1) + i) * (b * c')) (b * c')
                    (fun n => N.eqb (N.modulo (n / c') b) a))
        (fun _ => c') Hpt) as Hx1. hypNeq2 Hx1 Ex1. rewrite Ex1.
      pose proof (Nsum_const 0%N q2 c') as Hx2. hypNeq2 Hx2 Ex2. rewrite Ex2.
      reflexivity. }
    rewrite Hint.
    assert (Hhlen : NleS (Ncnt lo ((b * c') - rho)
                            (fun n => N.eqb (N.modulo (n / c') b) a))
                           ((b * c') - rho)%N)
      by (apply Ncnt_len_bound).
    assert (Hhblk : NleS (Ncnt lo ((b * c') - rho)
                            (fun n => N.eqb (N.modulo (n / c') b) a)) c').
    { assert (Hs1b : NleS (q1 * (b * c')) lo) by goalNle2.
      assert (Hs2b : NleS (lo + ((b * c') - rho)) (q1 * (b * c') + b * c')) by goalNle2.
      pose proof (Ncnt_subint_mono (q1 * (b * c')) (b * c') lo ((b * c') - rho)
        (fun n => N.eqb (N.modulo (n / c') b) a) Hs1b Hs2b) as Hx.
      pose proof (band_full b c' q1 a Hb Hc'1 Hab) as Hf. hypNeq2 Hf Hf2.
      rewrite Hf2 in Hx. exact Hx. }
    assert (Htlen : NleS (Ncnt ((q1 + 1 + q2) * (b * c')) tl
                            (fun n => N.eqb (N.modulo (n / c') b) a)) tl)
      by (apply Ncnt_len_bound).
    assert (Htblk : NleS (Ncnt ((q1 + 1 + q2) * (b * c')) tl
                            (fun n => N.eqb (N.modulo (n / c') b) a)) c').
    { assert (Hs2c : NleS (((q1 + 1 + q2) * (b * c')) + tl)
                           (((q1 + 1 + q2) * (b * c')) + (b * c'))) by goalNle2.
      pose proof (Ncnt_subint_mono ((q1 + 1 + q2) * (b * c')) (b * c')
        ((q1 + 1 + q2) * (b * c')) tl
        (fun n => N.eqb (N.modulo (n / c') b) a) (NleS_refl ((q1 + 1 + q2) * (b * c'))) Hs2c) as Hx.
      pose proof (band_full b c' (q1 + 1 + q2) a Hb Hc'1 Hab) as Hf.
      hypNeq2 Hf Hf2. rewrite Hf2 in Hx. exact Hx. }
    assert (Hfin_h : NleS (b * Ncnt lo ((b * c') - rho)
                              (fun n => N.eqb (N.modulo (n / c') b) a))
                                 (((b * c') - rho + (b - 1) * c')%N))
      by (apply (Nmul_le_split b (Ncnt lo ((b * c') - rho)
              (fun n => N.eqb (N.modulo (n / c') b) a)) ((b * c') - rho) c');
          [exact Hb | exact Hhlen | exact Hhblk]).
    assert (Hfin_t : NleS (b * Ncnt ((q1 + 1 + q2) * (b * c')) tl
                              (fun n => N.eqb (N.modulo (n / c') b) a))
                                 ((tl + (b - 1) * c')%N))
      by (apply (Nmul_le_split b (Ncnt ((q1 + 1 + q2) * (b * c')) tl
              (fun n => N.eqb (N.modulo (n / c') b) a)) tl c');
          [exact Hb | exact Htlen | exact Htblk]).
    assert (Him : (b * (q2 * c'))%N = (q2 * (b * c'))%N) by lia.
    rewrite N.mul_add_distr_l, N.mul_add_distr_l, Him.
    hypNle2 Hfin_h Hfh. hypNle2 Hfin_t Hft.
    goalNle2.
Defined.
