(* ========================================================================= *)
(* Mission:        The Champernowne stream as data: owner/offset decoding,   *)
(*                 the digit stream cn_stream, per-number and cumulative     *)
(*                 digit counts (rep_cnt, cn_cnt_le, digit_count), the       *)
(*                 tier-counting sandwich pieces, and the tail-sum bound     *)
(*                 cn_tail_tsum_bound with the grid bound cn_cnt_le_grid.    *)
(*                 Known defect carried verbatim: the Hc1j step inside       *)
(*                 cn_tail_tsum_bound (monolith L1975-1976) is expected to   *)
(*                 be this leaf's first failure.                             *)
(* Dependencies:   pn2ch_base + pn2ch_len + pn2ch_band + Rocq Stdlib         *)
(*                 (Bool, PArith, NArith, ZArith, QArith, Qpower, Qabs,      *)
(*                 Qround, Qfield, Lia, Lqa) + C0_SetOrderQ.                 *)
(* References:     Champernowne 1933 (C_b normal); constructive concat       *)
(*                 argument; ConstructiveWorld-Set specification.            *)
(* Constructivity: Zero assumption imports, zero Prop statements or fields, zero         *)
(*                 Obj.magic, zero Admitted; all proofs Defined.             *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                   -Q <sandbox> "" pn2ch_count.v                           *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Qfield Lia Lqa.
Require Import C0_SetOrderQ.
Require Import pn2ch_base pn2ch_len pn2ch_band.

Open Scope Q_scope.
Open Scope N_scope.

(* ------------------------------------------------------------------------- *)
(* 5. Owner, Offset, and the Champernowne Stream                             *)
(* ------------------------------------------------------------------------- *)

Definition cn_owner_aux (b p fuel : N) : N :=
  N.peano_rect (fun _ => N) 1%N
    (fun f acc => if N.ltb p (cn_total b f) then acc else N.succ f)
    fuel.

Definition cn_owner (b p : N) : N := cn_owner_aux b p (N.succ p).

Definition cn_offset (b p : N) : N := (p - cn_total b (N.pred (cn_owner b p)))%N.

Definition cn_digit_left (b n t : N) : N :=
  N.modulo (n / N.pow b ((cn_len b n - 1 - t)%N)) b.

Definition cn_stream (b p : N) : N := cn_digit_left b (cn_owner b p) (cn_offset b p).

Definition rep_cnt (b n a : N) : N :=
  Nsum 0%N (cn_len b n) (fun t => if N.eqb (cn_digit_left b n t) a then 1%N else 0%N).

Definition cn_cnt_le (b m a : N) : N :=
  Nsum 0%N m (fun k => rep_cnt b (N.succ k) a).

Definition digit_count (digits : N -> N) (T a : N) : N :=
  Nsum 0%N T (fun p => if N.eqb (digits p) a then 1%N else 0%N).

Lemma cn_owner_aux_spec : forall (fuel b p m : N),
  NleS 2 b -> NltS p (cn_total b m) ->
  (forall k : N, NleS 1 k -> NltS k m -> NleS (cn_total b k) p) ->
  NleS m fuel ->
  NeqS (cn_owner_aux b p fuel) m.
Proof.
  intros fuel b p m.
  induction fuel as [| k IH] using N.peano_rect; intros Hb Hgt Hmin Hle.
  - exfalso. hypNle2 Hle Hle2.
    assert (Hm0 : m = 0%N) by lia.
    rewrite Hm0 in Hgt.
    assert (Hz : cn_total b 0%N = 0%N) by reflexivity.
    rewrite Hz in Hgt. hypNlt2 Hgt Pgt. lia.
  - hypNle2 Hb Pb. hypNlt2 Hgt Pgt. hypNle2 Hle Ple.
    assert (Hred : cn_owner_aux b p (N.succ k)
                 = if N.ltb p (cn_total b k) then cn_owner_aux b p k else N.succ k)
      by (unfold cn_owner_aux; rewrite N.peano_rect_succ; reflexivity).
    destruct (N.leb m k) eqn:Emk.
    + apply N.leb_le in Emk.
      assert (Hmono : NleS (cn_total b m) (cn_total b k)) by (apply cn_total_mono; goalNle2).
      hypNle2a Hmono.
      assert (Hgtk : NltS p (cn_total b k)) by goalNlt2.
      assert (Hmk : NleS m k) by goalNle2.
      pose proof (IH Hb Hgt Hmin Hmk) as Hsp. hypNeq2 Hsp Hsp2.
      destruct (N.ltb p (cn_total b k)) eqn:Ebr.
      * assert (P : cn_owner_aux b p (N.succ k) = m).
        { rewrite Hred, Hsp2. reflexivity. }
        goalNeq2_eq P.
      * exfalso. apply (proj1 (N.ltb_ge p (cn_total b k))) in Ebr. lia.
    + apply N.leb_gt in Emk.
      assert (Ees : m = N.succ k) by lia.
      destruct (N.ltb p (cn_total b k)) eqn:Ebr.
      * exfalso.
        destruct k as [| k'].
        -- assert (Hz : cn_total b 0%N = 0%N) by reflexivity.
           rewrite Hz in Ebr.
           pose proof (proj1 (N.ltb_lt p 0%N) Ebr) as Hlt2. lia.
        -- assert (H1k : NleS 1%N (N.pos k')) by goalNle2.
           assert (Hks : NltS (N.pos k') m).
           { rewrite Ees. goalNlt2. }
           pose proof (Hmin (N.pos k') H1k Hks) as Hmn. hypNle2 Hmn Hmn2.
           pose proof (proj1 (N.ltb_lt p (cn_total b (N.pos k'))) Ebr) as Hlt2. lia.
      * assert (P : cn_owner_aux b p (N.succ k) = m).
        { rewrite Hred, Ees. reflexivity. }
        goalNeq2_eq P.
Defined.

Lemma cn_owner_aux_props : forall (fuel b p : N), NleS 2 b -> NltS p (cn_total b fuel) ->
  prod (NleS 1%N (cn_owner_aux b p fuel))
       (prod (NltS p (cn_total b (cn_owner_aux b p fuel)))
             (forall k : N, NleS 1 k -> NltS k (cn_owner_aux b p fuel)
                -> NleS (cn_total b k) p)).
Proof.
  intros fuel b p.
  induction fuel as [| k IH] using N.peano_rect; intros Hb Hgt.
  - exfalso. hypNlt2 Hgt Pgt.
    assert (Hz : cn_total b 0%N = 0%N) by reflexivity.
    rewrite Hz in Pgt. lia.
  - hypNle2 Hb Pb. hypNlt2 Hgt Pgt.
    assert (Hred : cn_owner_aux b p (N.succ k)
                 = if N.ltb p (cn_total b k) then cn_owner_aux b p k else N.succ k)
      by (unfold cn_owner_aux; rewrite N.peano_rect_succ; reflexivity).
    destruct (N.ltb p (cn_total b k)) eqn:Ebr.
    + assert (Hgtk : NltS p (cn_total b k)).
      { pose proof (proj1 (N.ltb_lt p (cn_total b k)) Ebr) as Hlt2. goalNlt2. }
      pose proof (IH Hb Hgtk) as Hp. destruct Hp as [H1 [H2 H3]].
      rewrite Hred. exact (pair H1 (pair H2 H3)).
    + apply (proj1 (N.ltb_ge p (cn_total b k))) in Ebr.
      rewrite Hred.
      assert (Hs : NeqS (cn_total b (N.succ k))
                ((cn_total b k + cn_len b (N.succ k))%N)) by apply cn_total_succ.
      hypNeq2 Hs Hs2.
      split; [goalNle2 |].
      split.
      * goalNlt2.
      * intros k' Hk1 Hk2. hypNle2 Hk1 P1. hypNlt2 Hk2 P2.
        assert (Hmono : NleS (cn_total b k') (cn_total b k))
          by (apply cn_total_mono; goalNle2).
        hypNle2 Hmono Hm2. goalNle2.
Defined.

Lemma cn_owner_props : forall (b p : N), NleS 2 b ->
  prod (NltS p (cn_total b (cn_owner b p)))
       (forall k : N, NleS 1 k -> NltS k (cn_owner b p) -> NleS (cn_total b k) p).
Proof.
  intros b p Hb.
  pose proof (cn_total_ge b (N.succ p)) as Hg.
  assert (Hadeq : NltS p (cn_total b (N.succ p))) by (hypNle2 Hg Hg2; goalNlt2).
  pose proof (cn_owner_aux_props (N.succ p) b p Hb Hadeq) as Hp.
  destruct Hp as [H1 [H2 H3]]. exact (pair H2 H3).
Defined.

Lemma cn_stream_owner_offset : forall (b m t : N), NleS 2 b ->
  NltS t (cn_len b (N.succ m)) ->
  NeqS (cn_stream b (cn_total b m + t)) (cn_digit_left b (N.succ m) t).
Proof.
  intros b m t Hb Ht. hypNle2 Hb Pb. hypNlt2 Ht Pt.
  unfold cn_stream.
  assert (Hgt : NltS (cn_total b m + t) (cn_total b (N.succ m))).
  { pose proof (cn_total_succ b m) as Hs. hypNeq2 Hs Es. rewrite Es. goalNlt2. }
  assert (Hmin : forall k : N, NleS 1 k -> NltS k (N.succ m) ->
    NleS (cn_total b k) (cn_total b m + t)).
  { intros k Hk1 Hk2. hypNle2 Hk1 P1. hypNlt2 Hk2 P2.
    assert (Hmono : NleS (cn_total b k) (cn_total b m)) by (apply cn_total_mono; goalNle2).
    hypNle2 Hmono Hm2. goalNle2. }
  pose proof (cn_total_ge b m) as Hg2. hypNle2 Hg2 Hg3.
  assert (Hfuel : NleS (N.succ m) (N.succ (cn_total b m + t))) by goalNle2.
  pose proof (cn_owner_aux_spec (N.succ (cn_total b m + t)) b (cn_total b m + t)
    (N.succ m) Hb Hgt Hmin Hfuel) as Hsp. hypNeq2 Hsp Eo.
  unfold cn_owner. rewrite Eo.
  assert (Hoff : cn_offset b (cn_total b m + t) = t).
  { unfold cn_offset, cn_owner. rewrite Eo, N.pred_succ. lia. }
  rewrite Hoff. unfold NeqS. rewrite N.eqb_refl. exact (booleq_refl true).
Defined.

Lemma cn_digit_left_lt : forall (b n t : N), NleS 2 b -> NltS (cn_digit_left b n t) b.
Proof.
  intros b n t Hb. hypNle2 Hb Pb.
  unfold cn_digit_left.
  assert (Hb0 : b <> 0%N) by lia.
  pose proof (N.mod_lt (n / N.pow b ((cn_len b n - 1 - t)%N)) b Hb0) as Hlt.
  goalNlt2.
Defined.

Lemma cn_stream_lt : forall (b p : N), NleS 2 b -> NltS (cn_stream b p) b.
Proof.
  intros b p Hb. unfold cn_stream. apply cn_digit_left_lt. exact Hb.
Defined.

Lemma digit_ind_sum : forall (x b : N), NltS x b ->
  NeqS (Nsum 0%N b (fun a => if N.eqb x a then 1%N else 0%N)) 1%N.
Proof.
  intros x b.
  induction b as [| n IH] using N.peano_rect; intros Hx.
  - exfalso. hypNlt2 Hx Px. lia.
  - hypNlt2 Hx Px.
    pose proof (Nsum_succ 0%N n (fun a => if N.eqb x a then 1%N else 0%N)) as S.
    hypNeq2 S Es.
    destruct (N.eq_dec x n) as [Ex | Ene].
    + rewrite Ex in Es. rewrite Ex.
      assert (Hz : Nsum 0%N n (fun a => if N.eqb n a then 1%N else 0%N) = 0%N).
      { assert (Hpt0 : forall x0 : N, NltS x0 n -> BoolEq (N.eqb n (0 + x0)) false).
        { intros x0 Hx0. rewrite N.add_0_l.
          destruct (N.eqb n x0) eqn:E; [| exact (booleq_refl false)].
          exfalso. apply N.eqb_eq in E. hypNlt2 Hx0 Px0. lia. }
        pose proof (Ncnt_zero 0%N n (fun a => N.eqb n a) Hpt0) as H0b.
        unfold Ncnt in H0b. cbn beta in H0b. hypNeq2 H0b Ez0. exact Ez0. }
      assert (P2 : Nsum 0%N (N.succ n) (fun a => if N.eqb n a then 1%N else 0%N) = 1%N).
      { rewrite Es, Hz. cbn. rewrite N.eqb_refl. reflexivity. }
      goalNeq2_eq P2.
    + assert (Hxn : (x < n)%N) by lia.
      assert (Hxnn : NltS x n) by goalNlt2.
      pose proof (IH Hxnn) as Hi. hypNeq2 Hi Ei.
      assert (Hb0 : N.eqb x n = false).
      { destruct (N.eqb x n) eqn:E; [| reflexivity].
        exfalso. apply N.eqb_eq in E. lia. }
      assert (P2 : Nsum 0%N (N.succ n) (fun a => if N.eqb x a then 1%N else 0%N) = 1%N).
      { rewrite Es, Ei. cbn beta. rewrite N.add_0_l, Hb0. reflexivity. }
      goalNeq2_eq P2.
Defined.

Lemma digit_count_sum : forall (digits : N -> N) (b T : N),
  (forall p : N, NltS p T -> NltS (digits p) b) ->
  NeqS (Nsum 0%N b (fun a => digit_count digits T a)) T.
Proof.
  intros digits b T Hd.
  pose proof (Nsum_swap T 0%N b 0%N
    (fun p a => if N.eqb (digits p) a then 1%N else 0%N)) as Hsw. hypNeq2 Hsw Esw.
  pose proof (Nsum_ext b 0%N (fun a => digit_count digits T a)
      (fun a => Nsum 0%N T (fun p => if N.eqb (digits p) a then 1%N else 0%N))
      (fun k _ => eq_refl)) as Hx. hypNeq2 Hx Ex.
  assert (Hpt : forall k : N, NltS k T ->
    (fun p => Nsum 0%N b (fun a => if N.eqb (digits p) a then 1%N else 0%N)) (0 + k)
 = ((fun _ => 1%N) (0 + k))).
  { intros k Hk.
    pose proof (Hd k Hk) as Hdb.
    pose proof (digit_ind_sum (digits (0 + k)) b Hdb) as Hdi. hypNeq2 Hdi Edi.
    rewrite Edi. reflexivity. }
  pose proof (Nsum_ext T 0%N
    (fun p => Nsum 0%N b (fun a => if N.eqb (digits p) a then 1%N else 0%N))
    (fun _ => 1%N) Hpt) as Hpt2. hypNeq2 Hpt2 Ept2.
  pose proof (Nsum_const 0%N T 1%N) as Hc. hypNeq2 Hc Ec.
  assert (Hm1 : (T * 1)%N = T) by (rewrite N.mul_1_r; reflexivity).
  rewrite Hm1 in Ec.
  assert (P : Nsum 0%N b (fun a => digit_count digits T a) = T).
  { rewrite Ex, <- Esw, Ept2, Ec. reflexivity. }
  goalNeq2_eq P.
Defined.

Lemma digit_count_bridge : forall (b m a : N), NleS 2 b ->
  NeqS (digit_count (cn_stream b) (cn_total b m) a) (cn_cnt_le b m a).
Proof.
  intros b m a Hb. hypNle2 Hb Pb.
  unfold digit_count, cn_cnt_le.
  induction m as [| n IH] using N.peano_rect.
  - assert (P0 : Nsum 0%N (cn_total b 0%N)
                   (fun p => if N.eqb (cn_stream b p) a then 1%N else 0%N)
             = Nsum 0%N 0%N (fun k => rep_cnt b (N.succ k) a)) by reflexivity.
    goalNeq2_eq P0.
  - pose proof (cn_total_succ b n) as Hs. hypNeq2 Hs Es.
    rewrite Es.
    pose proof (Nsum_split 0%N (cn_total b n) (cn_len b (N.succ n))
      (fun p => if N.eqb (cn_stream b p) a then 1%N else 0%N)) as Hsp.
    hypNeq2 Hsp Esp. rewrite Esp.
    rewrite N.add_0_l.
    hypNeq2 IH Ei.
    assert (Htail : Nsum (cn_total b n) (cn_len b (N.succ n))
      (fun p => if N.eqb (cn_stream b p) a then 1%N else 0%N)
    = rep_cnt b (N.succ n) a).
    { pose proof (Nsum_add_lo (cn_total b n) (cn_len b (N.succ n))
      (fun p => if N.eqb (cn_stream b p) a then 1%N else 0%N)) as Ha.
      hypNeq2 Ha Ea.
      assert (Hpt : forall k : N, NltS k (cn_len b (N.succ n)) ->
        ((fun p => if N.eqb (cn_stream b p) a then 1%N else 0%N) (cn_total b n + k))
     = ((fun t => if N.eqb (cn_digit_left b (N.succ n) t) a then 1%N else 0%N) k)).
      { intros k Hk.
        pose proof (cn_stream_owner_offset b n k Hb Hk) as Hso. hypNeq2 Hso Eso.
        rewrite Eso. reflexivity. }
      pose proof (Nsum_ext (cn_len b (N.succ n)) 0%N
        (fun k => (fun p => if N.eqb (cn_stream b p) a then 1%N else 0%N) (cn_total b n + k))
        (fun k => (fun t => if N.eqb (cn_digit_left b (N.succ n) t) a then 1%N else 0%N) k)
        Hpt) as Hx. hypNeq2 Hx Ex.
      exact (eq_trans Ea Ex). }
    rewrite Htail.
    pose proof (Nsum_succ 0%N n (fun k => rep_cnt b (N.succ k) a)) as Hr. hypNeq2 Hr Er.
    rewrite Er.
    assert (Hidx : (fun k => rep_cnt b (N.succ k) a) (0 + n) = rep_cnt b (N.succ n) a)
      by reflexivity.
    rewrite Hidx.
    assert (P : (Nsum 0%N (cn_total b n)
                   (fun p => if N.eqb (cn_stream b p) a then 1%N else 0%N)
              + rep_cnt b (N.succ n) a)%N
             = (Nsum 0%N n (fun k => rep_cnt b (N.succ k) a)
              + rep_cnt b (N.succ n) a)%N).
    { rewrite Ei. reflexivity. }
    goalNeq2_eq P.
Defined.

Lemma digit_count_mono : forall (digits : N -> N) (T T' a : N),
  NleS T T' -> NleS (digit_count digits T a) (digit_count digits T' a).
Proof.
  intros digits T T' a H. hypNle2 H Hle.
  assert (Hsplit : T' = (T + (T' - T))%N) by lia.
  rewrite Hsplit.
  unfold digit_count.
  pose proof (Nsum_split 0%N T (T' - T)
    (fun p => if N.eqb (digits p) a then 1%N else 0%N)) as Hs. hypNeq2 Hs Es.
  rewrite Es. goalNle2.
Defined.

(* ------------------------------------------------------------------------- *)
(* 7. Tier Counting: Full Grid Sandwich by Segment                           *)
(* ------------------------------------------------------------------------- *)

Lemma cn_cnt_le_split : forall (b x y a : N),
  NeqS (cn_cnt_le b (x + y)%N a)
       ((cn_cnt_le b x a + Nsum x y (fun k => rep_cnt b (N.succ k) a))%N).
Proof.
  intros b x y a. unfold cn_cnt_le.
  pose proof (Nsum_split 0%N x y (fun k => rep_cnt b (N.succ k) a)) as Hs.
  hypNeq2 Hs Es.
  assert (Hidx : (Nsum (0 + x) y (fun k => rep_cnt b (N.succ k) a))%N
              = Nsum x y (fun k => rep_cnt b (N.succ k) a)) by reflexivity.
  rewrite Hidx in Es. goalNeq2_eq Es.
Defined.

Definition cn_cnt_tier (b e a : N) : N :=
  Nsum (N.pow b (N.pred e)) (tier_len b e) (fun n => rep_cnt b n a).

Lemma tier_pos_leading : forall (b e a : N), NleS 2 b -> NleS 1 e -> NltS a b ->
  NleS (Nsum (N.pow b (N.pred e)) (tier_len b e)
          (fun n => if N.eqb (N.modulo (n / N.pow b ((e - 1 - 0)%N)) b) a then 1%N else 0%N))
       (N.pow b (N.pred e)).
Proof.
  intros b e a Hb He1 Hab. hypNle2 Hb Pb. hypNle2 He1 Pe1. hypNlt2 Hab Pab.
  assert (Hb0 : b <> 0%N) by lia.
  pose proof (N.pow_nonzero b (N.pred e) Hb0) as Hnz.
  assert (HX1 : NleS 1%N (N.pow b (N.pred e))) by goalNle2.
  assert (Hps : (N.succ (N.pred e))%N = e) by (apply N.succ_pred_pos; lia).
  assert (HX : (N.pow b e)%N = (b * N.pow b (N.pred e))%N).
  { rewrite <- Hps at 1.
    rewrite (N.pow_succ_r b (N.pred e) (N.le_0_l (N.pred e))). reflexivity. }
  assert (Htl : tier_len b e = ((b - 1)%N * N.pow b (N.pred e))%N) by reflexivity.
  assert (HbA : (b * N.pow b (N.pred e))%N
             = ((b - 1)%N * N.pow b (N.pred e) + N.pow b (N.pred e))%N) by nia.
  assert (Htot : (N.pow b (N.pred e) + tier_len b e)%N = (N.pow b e)%N).
  { unfold tier_len. rewrite HX. nia. }
  assert (Hsub1 : NleS 0%N (N.pow b (N.pred e))) by goalNle2.
  assert (Hsub2p : (N.pow b (N.pred e) + tier_len b e <= 0 + b * N.pow b (N.pred e))%N)
    by (unfold tier_len; nia).
  assert (Hsub2 : NleS (N.pow b (N.pred e) + tier_len b e) (0 + b * N.pow b (N.pred e)))
    by goalNle2.
  pose proof (Ncnt_subint_mono 0%N (b * N.pow b (N.pred e)) (N.pow b (N.pred e))
    (tier_len b e)
    (fun n => N.eqb (N.modulo (n / N.pow b ((e - 1 - 0)%N)) b) a)
    Hsub1 Hsub2) as Hx.
  assert (Hep : (N.pow b ((e - 1 - 0)%N))%N = (N.pow b (N.pred e))%N)
    by (f_equal; rewrite N.sub_0_r; apply N.sub_1_r).
  rewrite Hep in Hx.
  pose proof (band_full b (N.pow b (N.pred e)) 0%N a Hb HX1 Hab) as Hf.
  hypNeq2 Hf Hf2.
  assert (Hbfm : (0 * (b * N.pow b (N.pred e)))%N = 0%N) by (rewrite N.mul_0_l; reflexivity).
  rewrite Hbfm in Hf2.
  rewrite Hf2 in Hx.
  rewrite Hep.
  exact Hx.
Defined.

Lemma tier_pos_nonleading : forall (b e t a : N), NleS 2 b -> NleS 1 t -> NltS t e ->
  NltS a b ->
  NeqS (Nsum (N.pow b (N.pred e)) (tier_len b e)
          (fun n => if N.eqb (N.modulo (n / N.pow b ((e - 1 - t)%N)) b) a then 1%N else 0%N))
       ((b - 1)%N * N.pow b (N.pred (N.pred e))).
Proof.
  intros b e t a Hb Ht1 Hte Hab.
  hypNle2 Hb Pb. hypNle2 Ht1 Pt1. hypNlt2 Hte Pte. hypNlt2 Hab Pab.
  assert (Hb0 : b <> 0%N) by lia.
  pose proof (N.pow_nonzero b (N.pred e) Hb0) as Hnz1.
  assert (Hc1 : NleS 1%N (N.pow b (e - 1 - t)))
    by (pose proof (N.pow_nonzero b (e - 1 - t) Hb0); goalNle2).
  assert (Hlo : (N.pow b (N.pred e))%N
             = (N.pow b (N.pred t) * N.pow b (e - t))%N).
  { rewrite <- N.pow_add_r. f_equal. lia. }
  assert (Hlen : (tier_len b e)%N
              = (((b - 1)%N * N.pow b (N.pred t)) * N.pow b (e - t))%N).
  { unfold tier_len. rewrite Hlo. rewrite N.mul_assoc. reflexivity. }
  rewrite Hlo, Hlen.
  pose proof (Ncnt_blocks (N.pow b (e - t)) (N.pow b (N.pred t))
    ((b - 1)%N * N.pow b (N.pred t))
    (fun n => N.eqb (N.modulo (n / N.pow b (e - 1 - t)) b) a)) as Hb1.
  hypNeq2 Hb1 Eb1.
  unfold Ncnt in Eb1. rewrite Eb1.
  assert (Hpt : forall i : N, NltS i ((b - 1)%N * N.pow b (N.pred t)) ->
    Ncnt ((N.pow b (N.pred t) + i) * N.pow b (e - t)) (N.pow b (e - t))
      (fun n => N.eqb (N.modulo (n / N.pow b (e - 1 - t)) b) a)
 = (N.pow b (e - 1 - t))).
      { intros i Hi. hypNlt2 Hi Pi.
    assert (Hst : (e - t)%N = N.succ (e - 1 - t)%N) by lia.
    pose proof (N.pow_succ_r b (e - 1 - t) (N.le_0_l (e - 1 - t))) as Hps.
    rewrite <- Hst in Hps. rewrite Hps.
    pose proof (band_full b (N.pow b (e - 1 - t)) (N.pow b (N.pred t) + i) a Hb Hc1 Hab)
          as Hf. hypNeq2 Hf Ef. exact Ef. }
  pose proof (Nsum_ext ((b - 1)%N * N.pow b (N.pred t)) 0%N
    (fun i => Ncnt ((N.pow b (N.pred t) + i) * N.pow b (e - t)) (N.pow b (e - t))
                (fun n => N.eqb (N.modulo (n / N.pow b (e - 1 - t)) b) a))
    (fun _ => N.pow b (e - 1 - t)) Hpt) as Hx1. hypNeq2 Hx1 Ex1.
  unfold Ncnt in Ex1. rewrite Ex1.
  pose proof (Nsum_const 0%N ((b - 1)%N * N.pow b (N.pred t)) (N.pow b (e - 1 - t)))
    as Hx2. hypNeq2 Hx2 Ex2. rewrite Ex2.
  assert (Hfin : ((b - 1)%N * N.pow b (N.pred t) * N.pow b (e - 1 - t))%N
              = ((b - 1)%N * N.pow b (N.pred (N.pred e)))%N).
  { replace (N.pow b (N.pred (N.pred e)))
      with (N.pow b (N.pred t) * N.pow b (e - 1 - t))
      by (rewrite <- N.pow_add_r; f_equal; lia).
    rewrite N.mul_assoc. reflexivity. }
  rewrite Hfin.
  assert (P : ((b - 1)%N * N.pow b (N.pred (N.pred e)))%N
           = ((b - 1)%N * N.pow b (N.pred (N.pred e)))%N) by reflexivity.
  goalNeq2_eq P.
Defined.

Lemma cn_cnt_tier_upper : forall (b e a : N), NleS 2 b -> NleS 1 e -> NltS a b ->
  NleS (b * cn_cnt_tier b e a) ((tier_digits b e + N.pow b (N.pred e))%N).
Proof.
  intros b e a Hb He1 Hab. hypNle2 Hb Pb. hypNlt2 Hab Pab.
  revert He1.
  induction e as [| m IHe] using N.peano_rect.
  - intro He1. exfalso. hypNle2 He1 Pe1. lia.
  - intro He1. hypNle2 He1 Pe1.
    assert (Hpd : (N.pred (N.succ m))%N = m) by (apply N.pred_succ).
    assert (Hs1 : (N.succ m - 1)%N = m) by lia.
    assert (Htl : tier_len b (N.succ m) = ((b - 1)%N * N.pow b m)%N)
      by (unfold tier_len; rewrite Hpd; reflexivity).
    assert (HTD : tier_digits b (N.succ m) = ((N.succ m) * ((b - 1)%N * N.pow b m))%N)
      by (unfold tier_digits; rewrite Htl; reflexivity).
    assert (Hb0 : b <> 0%N) by lia.
    pose proof (N.pow_nonzero b m Hb0) as Hnz.
    assert (HX1 : (1 <= N.pow b m)%N) by lia.
    assert (HbXm : (b * N.pow b m)%N
                = (((b - 1)%N * N.pow b m) + N.pow b m)%N) by nia.
    assert (Hrep : forall k : N, NltS k (tier_len b (N.succ m)) ->
      rep_cnt b (N.pow b m + k) a
   = Nsum 0%N (N.succ m)
       (fun t => if N.eqb (N.modulo ((N.pow b m + k) / N.pow b ((m - t)%N)) b) a
                 then 1%N else 0%N)).
    { intros k Hk. hypNlt2 Hk Pk. unfold rep_cnt, cn_digit_left.
      assert (HlenN : NeqS (cn_len b (N.pow b m + k)) (N.succ m)).
      { apply (cn_len_spec b (N.pow b m + k) (N.succ m) Hb).
        - goalNle2.
        - rewrite Hpd. goalNle2.
        - rewrite (N.pow_succ_r b m (N.le_0_l m)). goalNlt2. }
      hypNeq2 HlenN Hlen.
      rewrite Hlen.
      assert (Hpt0 : forall t0 : N, NltS t0 (N.succ m) ->
        (if N.eqb (N.modulo ((N.pow b m + k) / N.pow b ((N.succ m - 1 - t0)%N)) b) a
          then 1%N else 0%N)
     = (if N.eqb (N.modulo ((N.pow b m + k) / N.pow b ((m - t0)%N)) b) a
          then 1%N else 0%N)).
      { intros t0 _.
        assert (Hst : (N.succ m - 1 - t0)%N = (m - t0)%N) by lia.
        rewrite (Hst). reflexivity. }
      pose proof (Nsum_ext (N.succ m) 0%N
        (fun t0 => if N.eqb (N.modulo ((N.pow b m + k) / N.pow b ((N.succ m - 1 - t0)%N)) b) a
                 then 1%N else 0%N)
        (fun t0 => if N.eqb (N.modulo ((N.pow b m + k) / N.pow b ((m - t0)%N)) b) a
                 then 1%N else 0%N)
        Hpt0) as Hx. hypNeq2 Hx Ex. rewrite Ex. reflexivity. }
    unfold cn_cnt_tier. rewrite Hpd.
    pose proof (Nsum_ext (tier_len b (N.succ m)) (N.pow b m)
      (fun n => rep_cnt b n a)
      (fun n => Nsum 0%N (N.succ m)
                  (fun t => if N.eqb (N.modulo (n / N.pow b ((m - t)%N)) b) a
                          then 1%N else 0%N))
      (fun k Hk => Hrep k Hk)) as Hx0. hypNeq2 Hx0 Ex0. rewrite Ex0.
    pose proof (Nsum_swap (tier_len b (N.succ m)) (N.pow b m) (N.succ m) 0%N
      (fun n t => if N.eqb (N.modulo (n / N.pow b ((m - t)%N)) b) a
                then 1%N else 0%N)) as Hsw.
    hypNeq2 Hsw Esw. cbn beta in Esw |- *. rewrite Esw.
    pose proof (Nsum_mul_l b (N.succ m) 0%N
      (fun t => Nsum (N.pow b m) (tier_len b (N.succ m))
                  (fun n => if N.eqb (N.modulo (n / N.pow b ((m - t)%N)) b) a
                          then 1%N else 0%N))) as Hml.
    hypNeq2 Hml Eml. rewrite Eml.
    assert (Hsplitlen : (N.succ m)%N = (1 + m)%N) by lia.
    pose proof (Nsum_split 0%N 1%N m
      (fun t => b * Nsum (N.pow b m) (tier_len b (N.succ m))
                  (fun n => if N.eqb (N.modulo (n / N.pow b ((m - t)%N)) b) a
                          then 1%N else 0%N))) as Hspl.
    hypNeq2 Hspl Espl.
    assert (Hcv : Nsum 0%N (N.succ m)
      (fun t => b * Nsum (N.pow b m) (tier_len b (N.succ m))
                  (fun n => if N.eqb (N.modulo (n / N.pow b ((m - t)%N)) b) a
                          then 1%N else 0%N))
   = ((b * Nsum (N.pow b m) (tier_len b (N.succ m))
        (fun n => if N.eqb (N.modulo (n / N.pow b ((m - 0)%N)) b) a
                then 1%N else 0%N))
    + Nsum 0%N m
        (fun k => b * Nsum (N.pow b m) (tier_len b (N.succ m))
                    (fun n => if N.eqb (N.modulo (n / N.pow b ((m - (1 + k))%N)) b) a
                            then 1%N else 0%N)))%N).
    { rewrite Hsplitlen at 1. rewrite Espl, N.add_0_l.
      pose proof (Nsum_add_lo 1%N m (fun t => b * Nsum (N.pow b m) (tier_len b (N.succ m))
                  (fun n => if N.eqb (N.modulo (n / N.pow b ((m - t)%N)) b) a
                          then 1%N else 0%N))) as Hsh.
      hypNeq2 Hsh Esh. rewrite Esh. cbn beta. reflexivity. }
    rewrite Hcv.
    assert (Hldrw : NleS (Nsum (N.pow b m) (tier_len b (N.succ m))
                           (fun n => if N.eqb (N.modulo (n / N.pow b m) b) a
                                 then 1%N else 0%N))
                        (N.pow b m)).
    { assert (P1m : NleS 1%N (N.succ m)) by goalNle2.
      pose proof (tier_pos_leading b (N.succ m) a Hb P1m Hab) as Hld.
      rewrite Hpd, Hs1, N.sub_0_r in Hld. exact Hld. }
    assert (Hld2 : (b * Nsum (N.pow b m) (tier_len b (N.succ m))
                      (fun n => if N.eqb (N.modulo (n / N.pow b m) b) a
                            then 1%N else 0%N))%N
                <= (b * N.pow b m)%N)
      by (apply N.mul_le_mono_nonneg_l; [apply N.le_0_l | apply N.leb_le; destruct Hldrw; reflexivity]).
    assert (Hnl : Nsum 0%N m
      (fun k => b * Nsum (N.pow b m) (tier_len b (N.succ m))
                  (fun n => if N.eqb (N.modulo (n / N.pow b ((m - (1 + k))%N)) b) a
                          then 1%N else 0%N))
   = (m * (b * ((b - 1)%N * N.pow b (N.pred m))))%N).
    { assert (Hpt1 : forall k : N, NltS k m ->
        (b * Nsum (N.pow b m) (tier_len b (N.succ m))
              (fun n => if N.eqb (N.modulo (n / N.pow b ((m - (1 + k))%N)) b) a
                      then 1%N else 0%N))
     = (b * ((b - 1)%N * N.pow b (N.pred m)))%N).
      { intros k Hk. hypNlt2 Hk Pk.
        assert (Hk1 : NleS 1%N (1 + k)%N) by goalNle2.
        assert (Hk2 : NltS (1 + k)%N (N.succ m)) by goalNlt2.
        pose proof (tier_pos_nonleading b (N.succ m) (1 + k) a Hb Hk1 Hk2 Hab) as Hnk.
        rewrite Hpd in Hnk.
        assert (Hs2k : (N.succ m - 1 - (1 + k))%N = (m - (1 + k))%N) by lia.
        rewrite Hs2k in Hnk. hypNeq2 Hnk Enk. rewrite Enk. reflexivity. }
      pose proof (Nsum_ext m 0%N
        (fun t => b * Nsum (N.pow b m) (tier_len b (N.succ m))
                    (fun n => if N.eqb (N.modulo (n / N.pow b ((m - (1 + t))%N)) b) a
                            then 1%N else 0%N))
        (fun _ => b * ((b - 1)%N * N.pow b (N.pred m)))
        (fun k Hk => Hpt1 k Hk)) as Hx.
      hypNeq2 Hx Ex. rewrite Ex.
      pose proof (Nsum_const 0%N m (b * ((b - 1)%N * N.pow b (N.pred m)))) as Hc2.
      hypNeq2 Hc2 Ec2. rewrite Ec2. reflexivity. }
    rewrite Hnl.
    rewrite HTD.
    assert (HL2s : (m * (b * ((b - 1)%N * N.pow b (N.pred m))))%N
                <= (m * ((b - 1)%N * N.pow b m))%N).
    { destruct m as [| p].
      - lia.
      - pose proof (N.pow_succ_r b (N.pred (N.pos p)) (N.le_0_l (N.pred (N.pos p)))) as Hps3.
        assert (Hsp : (N.succ (N.pred (N.pos p)))%N = (N.pos p)%N) by lia.
        rewrite Hsp in Hps3.
        rewrite Hps3.
        assert (Hperm2 : (b * ((b - 1)%N * N.pow b (N.pred (N.pos p))))%N
                     = ((b - 1)%N * (b * N.pow b (N.pred (N.pos p))))%N) by lia.
        rewrite Hperm2.
        apply N.mul_le_mono; [lia | lia]. }
    assert (HbX : (b * N.pow b m)%N = (((b - 1)%N * N.pow b m) + N.pow b m)%N) by lia.
    rewrite N.sub_0_r.
    goalNle2.
Defined.

Lemma cn_owner_pos : forall (b p : N), NleS 1%N (cn_owner b p).
Proof.
  intros b p.
  assert (Haux : forall (fuel q : N), NleS 1%N (cn_owner_aux b q fuel)).
  { intros fuel q.
    induction fuel as [| k IHf] using N.peano_rect.
    - unfold cn_owner_aux. rewrite N.peano_rect_base. exact (booleq_refl true).
    - unfold cn_owner_aux. rewrite N.peano_rect_succ. cbn beta.
      destruct (N.ltb q (cn_total b k)).
      + exact IHf.
      + goalNle2. }
  apply (Haux (N.succ p) p).
Defined.

Lemma Ntwo_k1_le : forall (b k : N), NleS 2 b ->
  NleS ((2 * k + 1)%N) ((16 * N.pow b (N.succ k))%N).
Proof.
  intros b k Hb. hypNle2 Hb Pb.
  assert (Hb0 : b <> 0%N) by lia.
  induction k as [| n IH] using N.peano_rect.
  - rewrite N.pow_1_r. goalNle2.
  - hypNle2 IH Hi.
    rewrite (N.pow_succ_r b (N.succ n) (N.le_0_l (N.succ n))).
    assert (Hm : (2 * N.pow b (N.succ n) <= b * N.pow b (N.succ n))%N)
      by (apply N.mul_le_mono_nonneg_r; [apply N.le_0_l | exact Pb]).
    assert (Hone : (1 <= N.pow b (N.succ n))%N) by lia.
    goalNle2.
Defined.

Lemma Nsq_le_pow : forall (b k : N), NleS 2 b ->
  NleS ((N.succ k * N.succ k)%N) ((16 * N.pow b (N.succ k))%N).
Proof.
  intros b k Hb. hypNle2 Hb Pb.
  assert (Hb0 : b <> 0%N) by lia.
  induction k as [| n IH] using N.peano_rect.
  - rewrite N.pow_1_r. goalNle2.
  - hypNle2 IH Hi.
    rewrite (N.pow_succ_r b (N.succ n) (N.le_0_l (N.succ n))).
    pose proof (Ntwo_k1_le b (N.succ n) Hb) as H2k.
    rewrite (N.pow_succ_r b (N.succ n) (N.le_0_l (N.succ n))) in H2k.
    hypNle2 H2k H2k2.
    unfold NleS.
    destruct (N.leb (N.succ (N.succ n) * N.succ (N.succ n))
                    (16 * (b * N.pow b (N.succ n)))) eqn:Egl.
    + exact (booleq_refl true).
    + exfalso.
      assert (Pq : (N.succ (N.succ n) * N.succ (N.succ n)
                  <= 16 * (b * N.pow b (N.succ n)))%N) by nia.
      apply N.leb_le in Pq. rewrite Pq in Egl. discriminate Egl.
Defined.

Lemma rep_cnt_tier_eq : forall (b e n a : N), NleS 2 b -> NleS 1 e ->
  NleS (N.pow b (N.pred e)) n -> NltS n (N.pow b e) ->
  NeqS (rep_cnt b n a)
       (Nsum 0%N e (fun t => if N.eqb (N.modulo (n / N.pow b ((e - 1 - t)%N)) b) a
                          then 1%N else 0%N)).
Proof.
  intros b e n a Hb He1 Hlo Hhi. hypNle2 Hb Pb. hypNle2 He1 Pe1.
  assert (Hb0 : b <> 0%N) by lia.
  unfold rep_cnt, cn_digit_left.
  assert (HlenN : NeqS (cn_len b n) e) by (exact (cn_len_spec b n e Hb He1 Hlo Hhi)).
  hypNeq2 HlenN Hlen.
  rewrite Hlen.
  goalNeq2lia.
Defined.


Lemma Nsum_shift_band : forall (X s1 Y a b : N),
  Nsum 0%N s1 (fun k => if N.eqb (N.modulo ((X + k) / Y) b) a then 1%N else 0%N)
  = Ncnt X s1 (fun x => N.eqb (N.modulo (x / Y) b) a).
Proof.
  intros X s1 Y a b. unfold Ncnt.
  pose proof (Nsum_add_lo X s1 (fun x => if N.eqb (N.modulo (x / Y) b) a then 1%N else 0%N)) as H.
  hypNeq2 H E. cbn beta in E. rewrite <- E. reflexivity.
Defined.

Lemma cn_tail_tsum_bound : forall (b m s1 d X a : N),
  NleS 2 b -> NleS 1 d -> NleS 1 X -> NleS 1 s1 ->
  d = cn_len b m -> X = N.pow b (N.pred d) -> m = ((X - 1) + s1)%N ->
  NltS m (N.pow b d) -> NltS a b ->
  NleS (b * Nsum (X - 1) s1 (fun k => rep_cnt b (N.succ k) a))
       (((b * s1 + d * s1) + 2 * X)%N).
Proof.
  intros b m s1 d X a Hb Hd1 HX1 Hs11 HdE XE HsumX Hmlt Hab.
  hypNle2 Hb Pb. hypNle2 Hd1 Pd1. hypNle2 HX1 PX1. hypNle2 Hs11 Ps11.
  hypNlt2 Hmlt Pmlt.
  assert (Hb0 : b <> 0%N) by lia.
  pose proof (N.pow_nonzero b (N.pred d) Hb0) as Hnz.
  assert (HXX1 : (1 <= X)%N) by (rewrite XE; lia).
  assert (Hlen : forall k : N, NltS k s1 -> cn_len b (X + k) = d).
  { intros k Hk. hypNlt2 Hk Pk.
    assert (Hsp : NeqS (cn_len b (X + k)) d).
    { apply (cn_len_spec b (X + k) d Hb Hd1).
      - rewrite XE in HsumX, PX1. rewrite XE. goalNle2.
      - rewrite XE. goalNlt2. }
    hypNeq2 Hsp Hsp2. exact Hsp2. }
  assert (Hconv : forall Y : N,
    Nsum 0%N s1 (fun k => if N.eqb (N.modulo ((X + k) / N.pow b Y) b) a then 1%N else 0%N)
 = Ncnt X s1 (fun x => N.eqb (N.modulo (x / N.pow b Y) b) a)).
  { intros Y. unfold Ncnt. cbn beta.
    pose proof (Nsum_add_lo X s1 (fun x => if N.eqb (N.modulo (x / N.pow b Y) b) a then 1%N else 0%N)) as H.
    hypNeq2 H E. rewrite <- E. reflexivity. }
  assert (Ea : Nsum (X - 1) s1 (fun k => rep_cnt b (N.succ k) a)
            = Nsum 0%N s1 (fun k => rep_cnt b (N.succ ((X - 1) + k)) a)).
  { pose proof (Nsum_add_lo (X - 1) s1 (fun k => rep_cnt b (N.succ k) a)) as H.
    hypNeq2 H E. rewrite E. reflexivity. }
  assert (Htail : Nsum (X - 1) s1 (fun k => rep_cnt b (N.succ k) a)
               = Nsum 0%N d (fun t => Nsum 0%N s1 (fun k => if N.eqb (N.modulo ((X + k) / N.pow b ((d - 1 - t)%N)) b) a then 1%N else 0%N))).
  { rewrite Ea.
    assert (Hpt : forall k : N, NltS k s1 ->
      rep_cnt b (N.succ ((X - 1) + k)) a
   = Nsum 0%N d (fun t => if N.eqb (N.modulo ((X + k) / N.pow b ((d - 1 - t)%N)) b) a then 1%N else 0%N)).
    { intros k Hk. hypNlt2 Hk Pk.
      assert (Hidx : (N.succ ((X - 1) + k))%N = (X + k)%N) by lia.
      rewrite Hidx.
      assert (Hr1 : NleS (N.pow b (N.pred d)) (X + k)) by goalNle2.
      assert (Hr2 : NltS (X + k) (N.pow b d)) by goalNlt2.
      pose proof (rep_cnt_tier_eq b d (X + k) a Hb Hd1 Hr1 Hr2) as Hr.
      hypNeq2 Hr Er. exact Er. }
    pose proof (Nsum_ext s1 0%N
      (fun k => rep_cnt b (N.succ ((X - 1) + k)) a)
      (fun k => Nsum 0%N d (fun t => if N.eqb (N.modulo ((X + k) / N.pow b ((d - 1 - t)%N)) b) a then 1%N else 0%N))
      Hpt) as Hx. hypNeq2 Hx Ex. rewrite Ex.
    pose proof (Nsum_swap s1 0%N d 0%N
      (fun k t => if N.eqb (N.modulo ((X + k) / N.pow b ((d - 1 - t)%N)) b) a then 1%N else 0%N)) as Hsw.
    hypNeq2 Hsw Esw. rewrite Esw. reflexivity. }
  rewrite Htail.
  assert (Hcnv : Nsum 0%N d (fun t => Nsum 0%N s1 (fun k => if N.eqb (N.modulo ((X + k) / N.pow b ((d - 1 - t)%N)) b) a then 1%N else 0%N))
              = (Ncnt X s1 (fun x => N.eqb (N.modulo (x / N.pow b ((d - 1 - 0)%N)) b) a)
               + Nsum 1%N (d - 1) (fun k => Nsum 0%N s1 (fun k0 => if N.eqb (N.modulo ((X + k0) / N.pow b ((d - 1 - k)%N)) b) a then 1%N else 0%N)))%N).
  { assert (Hs0 : ((d - 1) - 0)%N = (d - 1)%N) by lia.
    assert (Hsd : d = (1 + (d - 1))%N) by lia.
    rewrite Hsd at 1.
    pose proof (Nsum_split 0%N 1%N (d - 1)
      (fun t => Nsum 0%N s1 (fun k => if N.eqb (N.modulo ((X + k) / N.pow b ((d - 1 - t)%N)) b) a then 1%N else 0%N))) as Hs1x.
    hypNeq2 Hs1x Es1x.
    assert (Hg0x : Nsum 0%N 1%N (fun t => Nsum 0%N s1 (fun k => if N.eqb (N.modulo ((X + k) / N.pow b ((d - 1 - t)%N)) b) a then 1%N else 0%N))
              = Nsum 0%N s1 (fun k => if N.eqb (N.modulo ((X + k) / N.pow b ((d - 1 - 0)%N)) b) a then 1%N else 0%N))
      by reflexivity.
    rewrite Es1x, Hg0x, Hs0, N.add_0_l.
    cbn beta.
    rewrite (Hconv (d - 1)).
    reflexivity. }
  rewrite Hcnv.
  rewrite N.mul_add_distr_l.
  pose proof (Nsum_mul_l b (d - 1) 1%N
    (fun k => Nsum 0%N s1 (fun k0 => if N.eqb (N.modulo ((X + k0) / N.pow b ((d - 1 - k)%N)) b) a then 1%N else 0%N))) as Hml.
  hypNeq2 Hml Eml. cbn beta in Eml. rewrite Eml.
  assert (Hl0c : (b * Ncnt X s1 (fun x => N.eqb (N.modulo (x / N.pow b ((d - 1 - 0)%N)) b) a))%N
              <= (b * s1)%N)
    by (pose proof (Ncnt_len_bound X s1 (fun x => N.eqb (N.modulo (x / N.pow b ((d - 1 - 0)%N)) b) a)) as Hl0;
        apply N.mul_le_mono_nonneg_l; [apply N.le_0_l | apply N.leb_le; destruct Hl0; reflexivity]).
  assert (Hnlb : NleS (Nsum 1%N (d - 1)
                   (fun k => (b * Nsum 0%N s1 (fun k0 => if N.eqb (N.modulo ((X + k0) / N.pow b ((d - 1 - k)%N)) b) a then 1%N else 0%N))%N))
                   (Nsum 1%N (d - 1)
                   (fun k => (s1 + 2 * ((b - 1)%N) * N.pow b ((d - 1 - k)%N)))%N)).
  { apply (Nsum_le (d - 1) 1%N
      (fun k => (b * Nsum 0%N s1 (fun k0 => if N.eqb (N.modulo ((X + k0) / N.pow b ((d - 1 - k)%N)) b) a then 1%N else 0%N))%N)
      (fun k => (s1 + 2 * ((b - 1)%N) * N.pow b ((d - 1 - k)%N)))).
    intros j Hj. cbn beta. hypNlt2 Hj Pj.
    assert (Hbt : NltS (1 + j) d) by goalNlt2.
    assert (Hb0j : b <> 0%N) by lia.
    assert (Hc1j : NleS 1%N (N.pow b ((d - 1 - (1 + j))%N)))
      by (pose proof (N.pow_nonzero b ((d - 1 - (1 + j))%N) Hb0j); goalNle2).
    pose proof (band_clamped b (N.pow b ((d - 1 - (1 + j))%N)) X s1 a Hb Hc1j Hab) as Hbc.
    pose proof (Nsum_shift_band X s1 (N.pow b ((d - 1 - (1 + j))%N)) a b) as Hsb.
    rewrite Hsb. hypNle2 Hbc Hbcb. goalNle2. }
  hypNle2 Hnlb Hnlb2.
  assert (Hadd1 : Nsum 1%N (d - 1)
                    (fun t => (s1 + 2 * ((b - 1)%N) * N.pow b ((d - 1 - t)%N)))%N
             = ((Nsum 1%N (d - 1) (fun _ => s1))
              + (Nsum 1%N (d - 1) (fun t => 2 * ((b - 1)%N) * N.pow b ((d - 1 - t)%N))))%N)
    by (pose proof (Nsum_add_distr 1%N (d - 1) (fun _ => s1)
         (fun t => 2 * ((b - 1)%N) * N.pow b ((d - 1 - t)%N))) as Hd;
         hypNeq2 Hd Ead; exact Ead).
  assert (Hcnst : Nsum 1%N (d - 1) (fun _ => s1) = ((d - 1) * s1)%N)
    by (pose proof (Nsum_const 1%N (d - 1) s1) as H; hypNeq2 H E; exact E).
  assert (Hnb2 : (Nsum 1%N (d - 1)
                    (fun k => (s1 + 2 * ((b - 1)%N) * N.pow b ((d - 1 - k)%N)))%N
              <= ((d - 1) * s1 + 2 * X)%N)).
  { pose proof (sum2_le b d Hb) as Hs2. hypNle2 Hs2 Hs2b.
    assert (Hpd : (N.pred d)%N = (d - 1)%N) by (apply N.pred_sub).
    rewrite Hpd in Hs2b. pose proof XE as XE2. rewrite Hpd in XE2.
    rewrite Hadd1, Hcnst. lia. }
  goalNle2.
Defined.

Lemma cn_cnt_le_grid : forall (b k a : N), NleS 2 b -> NltS a b ->
  NleS (b * cn_cnt_le b (N.pow b k - 1)%N a)
       ((cn_total b (N.pow b k - 1) + N.pow b k)%N).
Proof.
  intros b k a Hb Hab. hypNle2 Hb Pb. hypNlt2 Hab Pab.
  assert (Hb0 : b <> 0%N) by lia.
  induction k as [| n IH] using N.peano_rect.
  - assert (H0 : N.pow b 0%N - 1%N = 0%N) by (rewrite N.pow_0_r; lia).
    rewrite H0.
    assert (Hz : cn_cnt_le b 0%N a = 0%N) by reflexivity.
    rewrite Hz. goalNle2.
  - assert (Hpd : (N.pred (N.succ n))%N = n) by (apply N.pred_succ).
    assert (Htl : tier_len b (N.succ n) = ((b - 1)%N * N.pow b n)%N)
      by (unfold tier_len; rewrite Hpd; reflexivity).
    assert (Hidx : (N.pow b (N.succ n) - 1)%N
                = ((N.pow b n - 1) + tier_len b (N.succ n))%N).
    { rewrite (N.pow_succ_r b n (N.le_0_l n)), Htl. lia. }
    rewrite Hidx.
    pose proof (cn_cnt_le_split b (N.pow b n - 1) (tier_len b (N.succ n)) a) as Hsp.
    hypNeq2 Hsp Esp. rewrite Esp.
    assert (Htail : Nsum (N.pow b n - 1) (tier_len b (N.succ n))
                      (fun k => rep_cnt b (N.succ k) a)
                 = cn_cnt_tier b (N.succ n) a).
    { unfold cn_cnt_tier. rewrite Hpd.
      pose proof (Nsum_add_lo (N.pow b n - 1) (tier_len b (N.succ n))
        (fun k => rep_cnt b (N.succ k) a)) as Ha. hypNeq2 Ha Ea. cbn beta in Ea.
      assert (Hpt : forall k : N, NltS k (tier_len b (N.succ n)) ->
        rep_cnt b (N.succ ((N.pow b n - 1) + k)) a = rep_cnt b (N.pow b n + k) a).
      { intros k Hk. hypNlt2 Hk Pk.
        assert (Hidx2 : (N.succ ((N.pow b n - 1) + k))%N = (N.pow b n + k)%N) by lia.
        rewrite Hidx2. reflexivity. }
      pose proof (Nsum_ext (tier_len b (N.succ n)) 0%N
        (fun k => rep_cnt b (N.succ ((N.pow b n - 1) + k)) a)
        (fun k => rep_cnt b (N.pow b n + k) a) Hpt) as Hx.
      hypNeq2 Hx Ex. rewrite Ea, Ex. reflexivity. }
    rewrite Htail.
    assert (P1sn : NleS 1%N (N.succ n)) by goalNle2.
    pose proof (cn_cnt_tier_upper b (N.succ n) a Hb P1sn Hab) as Htu.
    rewrite Hpd in Htu. hypNle2 Htu Htu2.
    hypNle2 IH IH2.
    assert (Hmul : (b * (cn_cnt_le b (N.pow b n - 1) a + cn_cnt_tier b (N.succ n) a))%N
                = (b * cn_cnt_le b (N.pow b n - 1) a + b * cn_cnt_tier b (N.succ n) a)%N)
      by (rewrite N.mul_add_distr_l; reflexivity).
    rewrite Hmul.
    pose proof (cn_total_tier b (N.succ n) Hb P1sn) as Ht2. hypNeq2 Ht2 Et2.
    rewrite <- Hidx. rewrite Et2, Hpd.
    assert (Hm2 : (2 * N.pow b n <= b * N.pow b n)%N)
      by (apply N.mul_le_mono_nonneg_r; [apply N.le_0_l | exact Pb]).
    assert (Hpsn : (b * N.pow b n)%N = (N.pow b (N.succ n))%N)
      by (rewrite (N.pow_succ_r b n (N.le_0_l n)); reflexivity).
    goalNle2.
Defined.

Lemma nsub_mul_le_aux : forall (x y : N), 1 <= x -> x - 1 <= y -> (x - 1) * y <= (y - 1) * x + 1.
Proof.
  intros x y Hx1 Hxy. nia.
Defined.

Lemma nsub_mul_le_aux2 : forall x y : N, (x - 1) * y <= x * y.
Proof.
  intros x y. rewrite (N.mul_comm (x - 1) y), (N.mul_comm x y).
  apply N.mul_le_mono_nonneg_l.
  - lia.
  - lia.
Defined.
