(* ========================================================================= *)
(* Mission:        Base-b representation length and concatenation mass for   *)
(*                 the Champernowne constant C_b: the cn_len/cn_len_aux      *)
(*                 digit-length characterization, the segment total          *)
(*                 cn_total with tier accounting (cn_total_tier,             *)
(*                 cn_total_lower_tier), geometric sum helpers ending in     *)
(*                 sum2_le, and the band-growth equality cn_total_band_eq    *)
(*                 used by the counting and sandwich leaves.                 *)
(* Dependencies:   pn2ch_base (tactic kit, Nsum/Ncnt engine) + Rocq Stdlib   *)
(*                 (Bool, PArith, NArith, ZArith, QArith, Qpower, Qabs,      *)
(*                 Qround, Qfield, Lia, Lqa) + C0_SetOrderQ +                *)
(*                 C0_EquidistNormal (NltS_succ_diag).                       *)
(* References:     Champernowne 1933 (C_b normal); constructive concat       *)
(*                 argument; ConstructiveWorld-Set specification.            *)
(* Constructivity: Zero assumption imports, zero Prop statements or fields, zero         *)
(*                 Obj.magic, zero Admitted; all proofs Defined.             *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                   -Q <sandbox> "" pn2ch_len.v                             *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Qfield Lia Lqa.
Require Import C0_SetOrderQ C0_EquidistNormal.
Require Import pn2ch_base.

Open Scope Q_scope.
Open Scope N_scope.

(* ------------------------------------------------------------------------- *)
(* 2. Base-b Representation Length                                           *)
(* ------------------------------------------------------------------------- *)

Definition cn_len_aux (b n fuel : N) : N :=
  N.peano_rect (fun _ => N) 1%N
    (fun f acc => if N.ltb n (N.pow b f) then acc else N.succ f)
    fuel.

Definition cn_len (b n : N) : N := cn_len_aux b n (N.succ n).

Lemma Npow_ge_succ : forall (b f : N), NleS 2 b -> NleS (N.succ f) (N.pow b f).
Proof.
  intros b f Hb. hypNle2a Hb.
  induction f as [| k IH] using N.peano_rect.
  - rewrite N.pow_0_r. goalNle2.
  - hypNle2 IH Hi.
    rewrite (N.pow_succ_r b k (N.le_0_l k)).
    assert (Hm : (2 * N.pow b k <= b * N.pow b k)%N)
      by (apply N.mul_le_mono_nonneg_r; [apply N.le_0_l | exact H]).
    goalNle2.
Defined.

Lemma Nlt_pow_succ : forall (b n : N), NleS 2 b -> NltS n (N.pow b (N.succ n)).
Proof.
  intros b n Hb. hypNle2a Hb.
  induction n as [| k IH] using N.peano_rect.
  - rewrite (N.pow_succ_r b 0%N (N.le_0_l 0%N)). rewrite N.pow_0_r, N.mul_1_r. goalNlt2.
  - hypNlt2 IH Hi.
    rewrite (N.pow_succ_r b (N.succ k) (N.le_0_l (N.succ k))).
    pose proof (Npow_ge_succ b (N.succ k) Hb) as Hg. hypNle2a Hg.
    assert (Hm : (2 * N.pow b (N.succ k) <= b * N.pow b (N.succ k))%N)
      by (apply N.mul_le_mono_nonneg_r; [apply N.le_0_l | exact H]).
    goalNlt2.
Defined.

Lemma cn_len_aux_le : forall (fuel b n : N), NleS (cn_len_aux b n fuel) (N.succ fuel).
Proof.
  intros fuel b n.
  induction fuel as [| k IH] using N.peano_rect.
  - assert (H0 : cn_len_aux b n 0%N = 1%N) by reflexivity.
    rewrite H0. goalNle2.
  - assert (Hred : cn_len_aux b n (N.succ k)
                 = if N.ltb n (N.pow b k) then cn_len_aux b n k else N.succ k).
    { unfold cn_len_aux. rewrite N.peano_rect_succ. reflexivity. }
    rewrite Hred.
    destruct (N.ltb n (N.pow b k)).
    + hypNle2 IH Hi. goalNle2.
    + goalNle2.
Defined.

Lemma cn_len_aux_spec : forall (fuel b n e : N),
  NleS 2 b -> NleS 1 e -> NltS n (N.pow b e) ->
  (forall e' : N, NleS 1 e' -> NltS e' e -> NleS (N.pow b e') n) ->
  NleS e fuel ->
  NeqS (cn_len_aux b n fuel) e.
Proof.
  intros fuel b n e.
  induction fuel as [| k IH] using N.peano_rect; intros Hb He1 Hlt Hmin Hle.
  - exfalso. hypNle2a Hle. hypNle2a He1. lia.
  - hypNle2 Hb Pb. hypNle2 He1 Pe1. hypNlt2 Hlt PltMain. hypNle2 Hle Ple.
    destruct (N.leb e k) eqn:Ek.
    + assert (HleS : NleS e k).
      { unfold NleS. rewrite Ek. exact (booleq_refl true). }
      apply N.leb_le in Ek.
      assert (Hmono : (N.pow b e <= N.pow b k)%N) by (apply N.pow_le_mono_r; lia).
      assert (Hlt_kS : NltS n (N.pow b k)) by goalNlt2.
      pose proof (IH Hb He1 Hlt Hmin HleS) as Hspec. hypNeq2 Hspec Hsp.
      assert (Hred : cn_len_aux b n (N.succ k)
                   = if N.ltb n (N.pow b k) then cn_len_aux b n k else N.succ k).
      { unfold cn_len_aux. rewrite N.peano_rect_succ. reflexivity. }
      rewrite Hred.
      destruct (N.ltb n (N.pow b k)) eqn:Ebr.
      * change (if true then cn_len_aux b n k else N.succ k) with (cn_len_aux b n k).
        goalNeq2_eq Hsp.
      * exfalso. apply (proj1 (N.ltb_ge n (N.pow b k))) in Ebr. lia.
    + apply N.leb_gt in Ek.
      assert (Ees : e = N.succ k) by lia.
      assert (Hred : cn_len_aux b n (N.succ k)
                   = if N.ltb n (N.pow b k) then cn_len_aux b n k else N.succ k).
      { unfold cn_len_aux. rewrite N.peano_rect_succ. reflexivity. }
      rewrite Hred.
      destruct (N.ltb n (N.pow b k)) eqn:Ebr.
      * destruct k as [| k'].
        -- change (cn_len_aux b n 0%N) with (N.succ 0%N).
           rewrite Ees.
           assert (Hrr : (N.succ 0%N = N.succ 0%N)%N) by reflexivity.
           goalNeq2_eq Hrr.
        -- exfalso.
           assert (H1k : NleS 1%N (N.pos k')).
           { destruct k' as [p | q | r].
             - change (N.leb 1%N (N.pos (xI p))) with true.
               exact (booleq_refl true).
             - change (N.leb 1%N (N.pos (xO q))) with true.
               exact (booleq_refl true).
             - change (N.leb 1%N (N.pos xH)) with true.
               exact (booleq_refl true). }
           assert (Hks : NltS (N.pos k') e).
           { rewrite Ees. goalNlt2. }
           pose proof (Hmin (N.pos k') H1k Hks) as Hmn. hypNle2a Hmn.
           pose proof (proj1 (N.ltb_lt n (N.pow b (N.pos k'))) Ebr) as Hlt2. lia.
      * change (if false then cn_len_aux b n k else N.succ k) with (N.succ k).
        rewrite Ees.
        assert (Hrk : (N.succ k = N.succ k)%N) by reflexivity.
        goalNeq2_eq Hrk.
Defined.

Lemma Nlt_self_pow : forall (b n : N), NleS 2 b -> NltS n (N.pow b n).
Proof.
  intros b n Hb. hypNle2a Hb.
  induction n as [| k IH] using N.peano_rect.
  - rewrite N.pow_0_r. goalNlt2.
  - hypNlt2 IH Hi.
    rewrite (N.pow_succ_r b k (N.le_0_l k)).
    assert (Hm : (2 * N.pow b k <= b * N.pow b k)%N)
      by (apply N.mul_le_mono_nonneg_r; [apply N.le_0_l | exact H]).
    goalNlt2.
Defined.

Lemma cn_len_aux_props_pow : forall (fuel b n : N), NleS 2 b ->
  NltS n (N.pow b fuel) ->
  prod (NleS 1%N (cn_len_aux b n fuel)) (NltS n (N.pow b (cn_len_aux b n fuel))).
Proof.
  intros fuel b n.
  induction fuel as [| k IH] using N.peano_rect; intros Hb Hlt; hypNle2a Hb.
  - assert (Haux : cn_len_aux b n 0%N = 1%N) by reflexivity.
    rewrite Haux. split; [goalNle2 |].
    rewrite N.pow_1_r. rewrite N.pow_0_r in Hlt. hypNlt2a Hlt. goalNlt2.
  - assert (Hred : cn_len_aux b n (N.succ k)
                 = if N.ltb n (N.pow b k) then cn_len_aux b n k else N.succ k)
      by (unfold cn_len_aux; rewrite N.peano_rect_succ; reflexivity).
    rewrite Hred.
    destruct (N.ltb n (N.pow b k)) eqn:Ebr.
    + apply IH.
      * exact Hb.
      * unfold NltS. rewrite Ebr. exact (booleq_refl true).
    + split; [goalNle2 | exact Hlt].
Defined.

Lemma cn_len_aux_props : forall (fuel b n : N), NleS 2 b -> NleS n fuel ->
  prod (NleS 1%N (cn_len_aux b n fuel)) (NltS n (N.pow b (cn_len_aux b n fuel))).
Proof.
  intros fuel b n Hb Hn. hypNle2a Hb. hypNle2a Hn.
  pose proof (Nlt_self_pow b n Hb) as Hsp. hypNlt2a Hsp.
  assert (Hmono : (N.pow b n <= N.pow b fuel)%N) by (apply N.pow_le_mono_r; lia).
  assert (Hlt2 : (n < N.pow b fuel)%N) by lia.
  apply (cn_len_aux_props_pow fuel b n Hb). goalNlt2.
Defined.

Lemma cn_len_pos : forall (b n : N), NleS 1%N (cn_len b n).
Proof.
  intros b n.
  assert (Hgen : forall f : N, NleS 1%N (cn_len_aux b n f)).
  { induction f as [| k IH] using N.peano_rect.
    - assert (Haux : cn_len_aux b n 0%N = 1%N) by reflexivity.
      rewrite Haux. goalNle2.
    - assert (Hred : cn_len_aux b n (N.succ k)
                 = if N.ltb n (N.pow b k) then cn_len_aux b n k else N.succ k)
        by (unfold cn_len_aux; rewrite N.peano_rect_succ; reflexivity).
      rewrite Hred.
      destruct (N.ltb n (N.pow b k)).
      + exact IH.
      + goalNle2. }
  exact (Hgen (N.succ n)).
Defined.

Lemma cn_len_lt : forall (b n : N), NleS 2 b -> NltS n (N.pow b (cn_len b n)).
Proof.
  intros b n Hb.
  pose proof (NltS_leS n (N.succ n) (NltS_succ_diag n)) as Hn.
  pose proof (cn_len_aux_props (N.succ n) b n Hb Hn) as Hp.
  exact (snd Hp).
Defined.

Lemma cn_len_aux_min_pow : forall (fuel b n e' : N), NleS 2 b ->
  NltS n (N.pow b fuel) -> NleS 1%N e' -> NltS e' (cn_len_aux b n fuel) ->
  NleS (N.pow b e') n.
Proof.
  intros fuel b n e'.
  induction fuel as [| k IH] using N.peano_rect; intros Hb Hlt He1 He'lt.
  - exfalso. hypNle2a He1.
    assert (Haux : cn_len_aux b n 0%N = 1%N) by reflexivity.
    rewrite Haux in He'lt. hypNlt2a He'lt. lia.
  - hypNle2a Hb.
    assert (Hred : cn_len_aux b n (N.succ k)
                 = if N.ltb n (N.pow b k) then cn_len_aux b n k else N.succ k)
      by (unfold cn_len_aux; rewrite N.peano_rect_succ; reflexivity).
    destruct (N.ltb n (N.pow b k)) eqn:Ebr.
    + rewrite Hred in He'lt.
      apply IH.
      * exact Hb.
      * unfold NltS. rewrite Ebr. exact (booleq_refl true).
      * exact He1.
      * exact He'lt.
    + rewrite Hred in He'lt.
      hypNlt2a He'lt.
      pose proof (proj1 (N.ltb_ge n (N.pow b k)) Ebr) as Hge.
      assert (Hmono : (N.pow b e' <= N.pow b k)%N) by (apply N.pow_le_mono_r; lia).
      goalNle2.
Defined.

Lemma cn_len_aux_min : forall (fuel b n : N), NleS 2 b -> NleS n fuel ->
  forall e' : N, NleS 1 e' -> NltS e' (cn_len_aux b n fuel) -> NleS (N.pow b e') n.
Proof.
  intros fuel b n.
  induction fuel as [| k IH] using N.peano_rect; intros Hb Hn e' He'1 He'lt.
  - exfalso. hypNle2 He'1 Pe1.
    assert (Haux : cn_len_aux b n 0%N = 1%N) by reflexivity.
    rewrite Haux in He'lt. hypNlt2 He'lt Plt. lia.
  - hypNle2 Hb Pb. hypNle2 Hn Pn.
    assert (Hred : cn_len_aux b n (N.succ k)
                 = if N.ltb n (N.pow b k) then cn_len_aux b n k else N.succ k)
      by (unfold cn_len_aux; rewrite N.peano_rect_succ; reflexivity).
    destruct (N.ltb n (N.pow b k)) eqn:Ebr.
    + rewrite Hred in He'lt.
      apply (cn_len_aux_min_pow k b n e' Hb).
      * unfold NltS. rewrite Ebr. exact (booleq_refl true).
      * exact He'1.
      * exact He'lt.
    + rewrite Hred in He'lt.
      hypNle2 He'1 Pe1. hypNlt2 He'lt Plt.
      pose proof (proj1 (N.ltb_ge n (N.pow b k)) Ebr) as Hge.
      assert (Hmono : (N.pow b e' <= N.pow b k)%N) by (apply N.pow_le_mono_r; lia).
      goalNle2.
Defined.

Lemma cn_len_anti : forall (b n e : N), NleS 2 b -> NleS 1 e -> NltS n (N.pow b e) ->
  NleS (cn_len b n) e.
Proof.
  intros b n e Hb He1 Hlt.
  destruct (NleS_dec (cn_len b n) e) as [Hle | Hgt].
  - exact Hle.
  - exfalso.
    pose proof (NltS_leS n (N.succ n) (NltS_succ_diag n)) as Hn.
    pose proof (cn_len_aux_min (N.succ n) b n Hb Hn e He1 Hgt) as Hmn.
    hypNle2a Hmn. hypNlt2a Hlt. lia.
Defined.

Lemma cn_len_spec : forall (b n e : N), NleS 2 b -> NleS 1 e ->
  NleS (N.pow b (N.pred e)) n -> NltS n (N.pow b e) -> NeqS (cn_len b n) e.
Proof.
  intros b n e Hb He1 Hlo Hhi.
  pose proof (cn_len_anti b n e Hb He1 Hhi) as Hle. hypNle2 Hle Hle2.
  destruct (NleS_dec e (cn_len b n)) as [Hge | Hgt].
  - hypNle2 Hge Hge2.
    assert (P : cn_len b n = e) by lia.
    goalNeq2_eq P.
  - exfalso.
    pose proof (cn_len_lt b n Hb) as Hlt. hypNlt2 Hlt Hlt2.
    hypNle2 Hlo Hlo2.
    hypNle2a Hb.
    hypNlt2a Hgt.
    assert (Hmono : (N.pow b (cn_len b n) <= N.pow b (N.pred e))%N)
      by (apply N.pow_le_mono_r; lia).
    lia.
Defined.

Lemma cn_len_ge : forall (b n e : N), NleS 2 b -> NleS 1 e ->
  NleS (N.pow b (N.pred e)) n -> NleS e (cn_len b n).
Proof.
  intros b n e Hb He1 Hlo.
  destruct (NleS_dec e (cn_len b n)) as [H | Hgt].
  - exact H.
  - exfalso.
    pose proof (cn_len_lt b n Hb) as Hlt. hypNlt2 Hlt Hlt2.
    hypNle2 Hlo Hlo2.
    hypNle2a Hb.
    hypNlt2a Hgt.
    assert (Hmono : (N.pow b (cn_len b n) <= N.pow b (N.pred e))%N)
      by (apply N.pow_le_mono_r; lia).
    lia.
Defined.

(* ------------------------------------------------------------------------- *)
(* 3. Total Length of the Concatenation of 1..m and Tier Accounting          *)
(* ------------------------------------------------------------------------- *)

Definition cn_total (b m : N) : N := Nsum 0%N m (fun k => cn_len b (N.succ k)).

Lemma cn_total_succ : forall (b m : N),
  NeqS (cn_total b (N.succ m)) ((cn_total b m + cn_len b (N.succ m))%N).
Proof.
  intros b m. unfold cn_total.
  pose proof (Nsum_succ 0%N m (fun k => cn_len b (N.succ k))) as S. hypNeq2 S Es.
  cbn beta in Es. rewrite N.add_0_l in Es.
  goalNeq2_eq Es.
Defined.

Lemma cn_total_split : forall (b x y : N),
  NeqS (cn_total b (x + y)%N)
       ((cn_total b x + Nsum x y (fun k => cn_len b (N.succ k)))%N).
Proof.
  intros b x y. unfold cn_total.
  pose proof (Nsum_split 0%N x y (fun k => cn_len b (N.succ k))) as S. hypNeq2 S Es.
  assert (Hidx : (Nsum (0 + x) y (fun k => cn_len b (N.succ k)))%N
              = Nsum x y (fun k => cn_len b (N.succ k))) by reflexivity.
  rewrite Hidx in Es. goalNeq2_eq Es.
Defined.

Lemma cn_total_mono : forall (b n m : N), NleS n m -> NleS (cn_total b n) (cn_total b m).
Proof.
  intros b n m H. hypNle2 H Hle.
  assert (Hsplit : m = (n + (m - n))%N) by lia.
  rewrite Hsplit.
  pose proof (cn_total_split b n (m - n)) as Hs. hypNeq2 Hs Es. rewrite Es. goalNle2.
Defined.

Lemma cn_total_ge : forall (b m : N), NleS m (cn_total b m).
Proof.
  intros b m.
  assert (Hle : NleS (Nsum 0%N m (fun _ => 1%N)) (cn_total b m)).
  { unfold cn_total. apply (Nsum_le m 0%N (fun _ => 1%N) (fun k => cn_len b (N.succ k))).
    intros k Hk. exact (cn_len_pos b (N.succ k)). }
  pose proof (Nsum_const 0%N m 1%N) as Hc. hypNeq2 Hc Ec.
  assert (Hm1 : (m * 1)%N = m) by (rewrite N.mul_1_r; reflexivity).
  rewrite Hm1 in Ec.
  hypNle2 Hle Hle2.
  goalNle2.
Defined.

Definition tier_len (b e : N) : N := ((b - 1)%N * N.pow b (N.pred e))%N.
Definition tier_digits (b e : N) : N := (e * tier_len b e)%N.

Lemma cn_total_tier : forall (b e : N), NleS 2 b -> NleS 1 e ->
  NeqS (cn_total b (N.pow b e - 1)%N)
       ((cn_total b (N.pow b (N.pred e) - 1) + tier_digits b e)%N).
Proof.
  intros b e Hb He1. hypNle2 Hb Pb. hypNle2 He1 Pe1.
  assert (Hps : (N.succ (N.pred e))%N = e) by (apply N.succ_pred_pos; lia).
  assert (HX : (N.pow b e)%N = (b * N.pow b (N.pred e))%N).
  { rewrite <- Hps at 1.
    rewrite (N.pow_succ_r b (N.pred e) (N.le_0_l (N.pred e))). reflexivity. }
  assert (Hb0 : b <> 0%N) by lia.
  pose proof (N.pow_nonzero b (N.pred e) Hb0) as Hnz.
  assert (HX1 : (1 <= N.pow b (N.pred e))%N) by lia.
  assert (Hsplit : ((N.pow b (N.pred e) - 1) + tier_len b e)%N = (N.pow b e - 1)%N).
  { unfold tier_len. rewrite HX. lia. }
  rewrite <- Hsplit.
  pose proof (cn_total_split b (N.pow b (N.pred e) - 1) (tier_len b e)) as Hs.
  hypNeq2 Hs Es. rewrite Es.
  assert (Hsum : Nsum (N.pow b (N.pred e) - 1) (tier_len b e)
                   (fun k => cn_len b (N.succ k)) = tier_digits b e).
  { pose proof (Nsum_add_lo (N.pow b (N.pred e) - 1) (tier_len b e)
      (fun k => cn_len b (N.succ k))) as Ha. hypNeq2 Ha Ea.
    assert (Hpt : forall k : N, NltS k (tier_len b e) ->
      cn_len b (N.succ ((N.pow b (N.pred e) - 1) + k)) = e).
    { intros k Hk. hypNlt2 Hk Pk. unfold tier_len in Pk.
      assert (Hidx : (N.succ ((N.pow b (N.pred e) - 1) + k))%N
                  = (N.pow b (N.pred e) + k)%N) by lia.
      rewrite Hidx.
      assert (Hlo : NleS (N.pow b (N.pred e)) (N.pow b (N.pred e) + k)) by goalNle2.
      assert (Hhi : NltS (N.pow b (N.pred e) + k) (N.pow b e)) by goalNlt2.
      pose proof (cn_len_spec b (N.pow b (N.pred e) + k) e Hb He1 Hlo Hhi) as Hsp.
      hypNeq2 Hsp Esp. exact Esp. }
    pose proof (Nsum_ext (tier_len b e) 0%N
      (fun k => cn_len b (N.succ ((N.pow b (N.pred e) - 1) + k)))
      (fun _ => e) Hpt) as Hb2. hypNeq2 Hb2 Eb2.
    pose proof (Nsum_const 0%N (tier_len b e) e) as Hb3. hypNeq2 Hb3 Eb3.
    assert (Hcomm : (tier_len b e * e)%N = (e * tier_len b e)%N) by (apply N.mul_comm).
    rewrite Ea, Eb2, Eb3, Hcomm. reflexivity. }
  assert (P : (cn_total b (N.pow b (N.pred e) - 1) + Nsum (N.pow b (N.pred e) - 1)
                 (tier_len b e) (fun k => cn_len b (N.succ k)))%N
            = (cn_total b (N.pow b (N.pred e) - 1) + tier_digits b e)%N).
  { rewrite Hsum. reflexivity. }
  goalNeq2_eq P.
Defined.


Lemma cn_total_lower_tier : forall (b k : N), NleS 2 b -> NleS 1 k ->
  NleS (k * tier_len b k) (cn_total b (N.pow b k - 1)%N).
Proof.
  intros b k Hb Hk1.
  pose proof (cn_total_tier b k Hb Hk1) as Ht. hypNeq2 Ht Et.
  rewrite Et. unfold tier_digits. goalNle2.
Defined.

(* ------------------------------------------------------------------------- *)
(* 4. Geometric Sum Helpers                                                  *)
(* ------------------------------------------------------------------------- *)

Definition geo_sum (b k : N) : N := Nsum 0%N k (fun j => (b - 1)%N * N.pow b j).

Lemma geo_sum_pow : forall (b k : N), NleS 2 b -> NeqS ((1 + geo_sum b k)%N) (N.pow b k).
Proof.
  intros b k Hb. hypNle2 Hb Pb.
  induction k as [| n IH] using N.peano_rect.
  - assert (P0 : (1 + geo_sum b 0%N)%N = N.pow b 0%N) by reflexivity.
    goalNeq2_eq P0.
  - pose proof (Nsum_succ 0%N n (fun j => (b - 1)%N * N.pow b j)) as S. hypNeq2 S Es.
    cbn beta in Es. rewrite N.add_0_l in Es.
    hypNeq2 IH Ei.
    assert (P : (1 + geo_sum b (N.succ n))%N = N.pow b (N.succ n)).
    { unfold geo_sum. rewrite Es. rewrite N.add_assoc.
      assert (Heq : (1 + Nsum 0 n (fun j => (b - 1)%N * N.pow b j))%N
                  = (1 + geo_sum b n)%N) by reflexivity.
      rewrite Heq. rewrite Ei.
      rewrite (N.pow_succ_r b n (N.le_0_l n)).
      assert (Hs2 : (N.pow b n + (b - 1)%N * N.pow b n)%N = (b * N.pow b n)%N) by nia.
      rewrite Hs2. reflexivity. }
    goalNeq2_eq P.
Defined.

Lemma geo_sum_le_pow : forall (b k : N), NleS 2 b -> NleS (geo_sum b k) (N.pow b k).
Proof.
  intros b k Hb. hypNle2 Hb Pb.
  induction k as [| n IH] using N.peano_rect.
  - assert (Hz : geo_sum b 0%N = 0%N) by reflexivity.
    assert (Hz2 : N.pow b 0%N = 1%N) by reflexivity.
    goalNle2.
  - pose proof (geo_sum_pow b (N.succ n) Hb) as Sp. hypNeq2 Sp Esp.
    rewrite (N.pow_succ_r b n (N.le_0_l n)).
    rewrite (N.pow_succ_r b n (N.le_0_l n)) in Esp.
    goalNle2.
Defined.

Lemma pow_rev_geo : forall (b K : N), NleS 2 b ->
  NeqS (Nsum 1%N K (fun t => ((b - 1)%N * N.pow b (K - t)%N))) (geo_sum b K).
Proof.
  intros b K Hb. hypNle2 Hb Pb.
  induction K as [| n IH] using N.peano_rect.
  - assert (P0 : Nsum 1%N 0%N (fun t => ((b - 1)%N * N.pow b (0 - t)%N))
              = geo_sum b 0%N) by reflexivity.
    goalNeq2_eq P0.
  - pose proof (Nsum_succ 1%N n (fun t => ((b - 1)%N * N.pow b (N.succ n - t)%N))) as S1.
    assert (E1 : Nsum 1%N (N.succ n) (fun t => ((b - 1)%N * N.pow b (N.succ n - t)%N))
              = (Nsum 1%N n (fun t => ((b - 1)%N * N.pow b (N.succ n - t)%N))
                + (b - 1)%N * 1%N)%N).
    { hypNeq2 S1 E1r. rewrite E1r.
      assert (Hz : (N.succ n - (1 + n))%N = 0%N) by lia.
      cbn beta. rewrite Hz, N.pow_0_r. reflexivity. }
    pose proof (Nsum_add_lo 1%N n (fun t => ((b - 1)%N * N.pow b (N.succ n - t)%N))) as H2.
    hypNeq2 H2 E2.
    assert (Hpt : forall k : N, NltS k n ->
      ((b - 1)%N * N.pow b (N.succ n - (1 + k)))%N
   = (b * ((b - 1)%N * N.pow b (n - (1 + k))%N))%N).
    { intros k Hk. hypNlt2 Hk Pk.
      assert (Hexp : (N.succ n - (1 + k))%N = N.succ ((n - (1 + k))%N)) by lia.
      rewrite Hexp, (N.pow_succ_r b (n - (1 + k)) (N.le_0_l (n - (1 + k)))). nia. }
    pose proof (Nsum_ext n 0%N (fun k => ((b - 1)%N * N.pow b (N.succ n - (1 + k))%N))
                            (fun k => (b * ((b - 1)%N * N.pow b (n - (1 + k))%N))%N)
      Hpt) as H3. hypNeq2 H3 E3.
    assert (E4 : Nsum 0%N n (fun k => (b * ((b - 1)%N * N.pow b (n - (1 + k))%N))%N)
              = (b * Nsum 0%N n (fun k => ((b - 1)%N * N.pow b (n - (1 + k))%N)))%N).
    { pose proof (Nsum_mul_l b n 0%N (fun k => ((b - 1)%N * N.pow b (n - (1 + k))%N))) as Hm.
      hypNeq2 Hm Em. symmetry. exact Em. }
    pose proof (Nsum_add_lo 1%N n (fun t => ((b - 1)%N * N.pow b (n - t)%N))) as H5.
    hypNeq2 H5 E5.
    hypNeq2 IH Ei.
    pose proof (Nsum_succ 0%N n (fun j => ((b - 1)%N * N.pow b j))) as H6. hypNeq2 H6 E6.
    assert (Hidx : ((fun j => ((b - 1)%N * N.pow b j)) (0 + n))%N
                = ((b - 1)%N * N.pow b n)%N) by reflexivity.
    cbn beta in E6. rewrite N.add_0_l in E6.
    pose proof (geo_sum_pow b n Hb) as Hg. hypNeq2 Hg Eg.
    assert (P : Nsum 1%N (N.succ n) (fun t => ((b - 1)%N * N.pow b (N.succ n - t)%N))
             = geo_sum b (N.succ n)).
    { rewrite E1, E2, E3, E4, <- E5, Ei.
      pose proof (geo_sum_pow b (N.succ n) Hb) as Hgs. hypNeq2 Hgs Egs.
      rewrite (N.pow_succ_r b n (N.le_0_l n)) in Egs.
      nia. }
    goalNeq2_eq P.
Defined.

Lemma sum2_le : forall (b d : N), NleS 2 b ->
  NleS (Nsum 1%N (N.pred d) (fun t => (2 * ((b - 1)%N) * N.pow b ((d - 1 - t)%N))))
       ((2 * N.pow b (N.pred d))%N).
Proof.
  intros b d Hb. hypNle2 Hb Pb.
  induction d as [| n IHd] using N.peano_rect.
  - assert (Hz : Nsum 1%N 0%N (fun t => (2 * ((b - 1)%N) * N.pow b ((0 - 1 - t)%N))) = 0%N)
      by reflexivity.
    assert (Hz3 : N.pred 0%N = 0%N) by reflexivity.
    assert (Hz2 : N.pow b 0%N = 1%N) by reflexivity.
    rewrite Hz3, Hz2, Hz. goalNle2.
  - assert (Hpd : (N.pred (N.succ n))%N = n) by (apply N.pred_succ).
    assert (Hs1 : (N.succ n - 1)%N = n) by lia.
    rewrite Hpd, Hs1.
    assert (Ebody : Nsum 1%N n (fun t => (2 * ((b - 1)%N) * N.pow b (n - t)%N))
              = Nsum 1%N n (fun k => 2 * ((b - 1)%N * N.pow b (n - k)%N))).
    { pose proof (Nsum_ext n 1%N
        (fun t => (2 * ((b - 1)%N) * N.pow b (n - t)%N))
        (fun k => 2 * ((b - 1)%N * N.pow b (n - k)%N))) as Hx.
      assert (Hpt : forall k : N, NltS k n ->
        (2 * ((b - 1)%N) * N.pow b (n - (1 + k))%N)
        = (2 * ((b - 1)%N * N.pow b (n - (1 + k))%N))).
      { intros k0 Hk0. rewrite <- N.mul_assoc. reflexivity. }
      hypNeq2 (Hx Hpt) Ex. exact Ex. }
    assert (Eml : Nsum 1%N n (fun k => 2 * ((b - 1)%N * N.pow b (n - k)%N))
               = (2 * Nsum 1%N n (fun t => ((b - 1)%N * N.pow b (n - t)%N)))%N).
    { pose proof (Nsum_mul_l 2%N n 1%N (fun t => ((b - 1)%N * N.pow b (n - t)%N))) as Hm.
      hypNeq2 Hm Em. symmetry. exact Em. }
    rewrite Ebody, Eml.
    pose proof (pow_rev_geo b n Hb) as Hg. hypNeq2 Hg Eg. rewrite Eg.
    pose proof (geo_sum_le_pow b n Hb) as Hl. hypNle2 Hl Hl2.
    goalNle2.
Defined.

(* Band-growth equality: within the top tier [X, b*X), each of the s1     *)
(* numbers X..owner carries exactly d digits, so the digit-mass of the    *)
(* band grows by s1*d on top of the prefix total; stated subtraction-free *)
(* so the final step closes by lia.                                       *)
Lemma cn_total_band_eq : forall (b d X s1 : N),
  NleS 2 b -> NleS 1 d -> NleS 1 X -> NleS 1 s1 ->
  X = N.pow b (N.pred d) ->
  ((X - 1) + s1 < b * X)%N ->
  NeqS (cn_total b (N.pred ((X - 1) + s1)) + d)
       ((cn_total b (X - 1) + s1 * d)%N).
Proof.
  intros b d X s1 Hb Hd1 HX1 Hs11 XE Hlt.
  hypNle2 Hb Pb. hypNle2 Hd1 Pd1. hypNle2 HX1 PX1. hypNle2 Hs11 Ps11.
  assert (Hb0 : b <> 0%N) by lia.
  assert (Hdp : N.succ (N.pred d) = d) by (apply N.succ_pred_pos; lia).
  assert (Hbd : (N.pow b d)%N = (b * X)%N).
  { rewrite <- Hdp.
    rewrite (N.pow_succ_r b (N.pred d) (N.le_0_l (N.pred d))).
    rewrite <- XE. reflexivity. }
  assert (Hlen : forall k : N, NltS k (s1 - 1) ->
    (cn_len b (N.succ ((X - 1) + k)) = d)%N).
  { intros k Hk. hypNlt2 Hk Pk.
    assert (Hlo : NleS (N.pow b (N.pred d)) (N.succ ((X - 1) + k))) by goalNle2.
    assert (Hhi : NltS (N.succ ((X - 1) + k)) (N.pow b d))
      by (rewrite Hbd; goalNlt2).
    pose proof (cn_len_spec b (N.succ ((X - 1) + k)) d Hb Hd1 Hlo Hhi) as Hr.
    hypNeq2 Hr Er. exact Er. }
  assert (Hj : (N.pred ((X - 1) + s1))%N = ((X - 1) + (s1 - 1))%N) by lia.
  rewrite Hj.
  pose proof (cn_total_split b (X - 1) (s1 - 1)) as Hs. hypNeq2 Hs Es.
  rewrite Es.
  pose proof (Nsum_ext (s1 - 1) (X - 1)
    (fun j => cn_len b (N.succ j)) (fun _ : N => d) Hlen) as Hx.
  hypNeq2 Hx Ex. rewrite Ex.
  pose proof (Nsum_const (X - 1) (s1 - 1) d) as Hc. hypNeq2 Hc Ec.
  rewrite Ec.
  assert (Hs1s : N.succ (s1 - 1) = s1).
  { rewrite N.sub_1_r. apply N.succ_pred_pos. lia. }
  assert (Hmul : (s1 * d)%N = ((s1 - 1) * d + d)%N).
  { rewrite <- Hs1s at 1. rewrite N.mul_succ_l. reflexivity. }
  assert (P : (cn_total b (X - 1) + (s1 - 1) * d + d)%N
           = (cn_total b (X - 1) + s1 * d)%N).
  { rewrite Hmul. rewrite N.add_assoc. reflexivity. }
  goalNeq2_eq P.
Defined.
