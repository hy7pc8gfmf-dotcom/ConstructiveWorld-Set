(* ========================================================================= *)
(* Module   : abl_loeb_d3_prf2b                                              *)
(* Mission.  The Formula2 certificate-code layer: dPrf2, the total fuel-     *)
(*            guarded decoder of Prf2 codes (labels 12-15: lift, modus      *)
(*            ponens with the decidable lbe_gnF2 comparison, replacement,   *)
(*            Sigma-atom payload), fuel invariance, replay of every         *)
(*            certificate code to its formula, MPc2 closure at code and     *)
(*            certificate level, the box lbg_Box2 (necessitation, K),       *)
(*            two partition lemmas, closed-term slices dissolving the       *)
(*            metalevel premises into nat bounds, and a roundtrip exhibit.  *)
(* Dependencies. G10_LoebFam, S01_BaseRing, abl_loeb_d3, abl_loeb_d3_ext,   *)
(*            abl_loeb_d3_prf2 (landed .vo of this tree); Stdlib Arith/Lia. *)
(* References.  gnPrf_replay G10_LoebFam.v:3216; bsearch_witness/character  *)
(*            G10_LoebFam.v:3415/3433; decoder fuel invariance              *)
(*            abl_loeb_d3.v:107/153/207; pairing monotonicity :308/327;     *)
(*            abl_loeb_d3_ext.v:191/253; Prf2 abl_loeb_d3_prf2.v:43/93.                        *)
(* Constructivity. Statement faces carry zero Prop: conclusions by          *)
(*            Id/loeb_tid/NatLe/Prf2, bounds by NatLe (strictness via the   *)
(*            successor shift), hypotheses by Id/NatLe/loeb_tid carriers;   *)
(*            zero axioms, zero admits, zero classical logic; Prop appears  *)
(*            strictly inside proof bodies (tidQ/idQ shuttles).  The Qed    *)
(*            closures are certificate proof bridges on identity carriers   *)
(*            only (nothing behind them at extraction); every data          *)
(*            Definition (dPrf2, MPc2, lbg_verPf2, lbg_Box2, lbg_boxup2,    *)
(*            lbg_demo_row_code) stays transparent.                         *)
(* Build.  rocq c -native-compiler no -q -Q <Set Live tree root> ""         *)
(*            abl_loeb_d3_prf2b.v (single shot; the lone vm_compute sits    *)
(*            on the concrete demo pin, proof code 2624 below 3000).        *)
(* ========================================================================= *)

From Stdlib Require Import Arith.
From Stdlib Require Import Lia.

Require Import G10_LoebFam.
Require Import S01_BaseRing.
Require Import abl_loeb_d3.
Require Import abl_loeb_d3_ext.
Require Import abl_loeb_d3_prf2.

(* ===================================================================== *)
(* Section A.  dPrf2: the total fuel-guarded decoder of Prf2 certificate    *)
(*             codes (labels 12-15), its fuel invariance, and the two       *)
(*             partition lemmas rejecting every legacy code.                *)
(* ===================================================================== *)

(* Fuel is a recursion guardrail; the payload decoded is the code.
     label 12: prf2_lift -- a D1 proof code replayed by dP2, promoted to f2b;
     label 13: prf2_mp   -- two certificate codes replayed, the major premise
              resolved to fimp2, and the minor replay compared with the
              decidable lbe_gnF2 equality before the conclusion is emitted;
     label 14: prf2_repl -- the substitution context decoded by lbe_dF2b and
              the two substituted terms by dT2, replaying both instances;
     label 15: prf2_sig  -- the quadruple payload decoded by dT2/dT2/dF2/dP2;
              a payload whose D1 proof code fails to replay is rejected whole. *)
Fixpoint dPrf2 (f c : nat) {struct f} : option Formula2 :=
  match f with
  | O => None
  | Datatypes.S f' =>
      match unp2 c c with
      | Some (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S O))))))))))), q) =>
          (match dP2 f' q with
           | Some g => Some (f2b g)
           | None => None
           end)
      | Some (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S O)))))))))))), q) =>
          (match unp2 q q with
           | Some (w1, w2) =>
               (match dPrf2 f' w1 with
                | Some (fimp2 u v) =>
                    (match dPrf2 f' w2 with
                     | Some z =>
                         if Nat.eqb (lbe_gnF2 z) (lbe_gnF2 u) then Some v else None
                     | None => None
                     end)
                | _ => None
                end)
           | None => None
           end)
      | Some (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S O))))))))))))), q) =>
          (match unp2 q q with
           | Some (p, r) =>
               (match unp2 p p with
                | Some (a, b) =>
                    (match lbe_dF2b f' a with
                     | Some th =>
                         (match dT2 f' b with
                          | Some x =>
                              (match dT2 f' r with
                               | Some y =>
                                   Some (fimp2 (substF2 th x) (substF2 th y))
                               | None => None
                               end)
                          | None => None
                          end)
                     | None => None
                     end)
                | None => None
                end)
           | None => None
           end)
      | Some (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S O)))))))))))))), q) =>
          (match unp2 q q with
           | Some (p, r) =>
               (match unp2 p p with
                | Some (a, b) =>
                    (match unp2 r r with
                     | Some (e, m) =>
                         (match dT2 f' a with
                          | Some x =>
                              (match dT2 f' b with
                               | Some y =>
                                   (match dF2 f' e with
                                    | Some h =>
                                        (match dP2 f' m with
                                         | Some _ => Some (fsig x y)
                                         | None => None
                                         end)
                                    | None => None
                                    end)
                               | None => None
                               end)
                          | None => None
                          end)
                     | None => None
                     end)
                | None => None
                end)
           | None => None
           end)
      | _ => None
      end
  end.

(* Decoder fuel invariance: what is decoded is the code, not the fuel
   (the Prf2-layer generalization of lbd_dP2_fuel_inv; the label-13 branch
   recurses through dPrf2 itself, the other branches through dP2/dT2/dF2
   and lbe_dF2b). *)
Lemma lbg_dPrf2_fuel_inv : forall c k1 k2 : nat,
  NatLe c k1 -> NatLe c k2 -> Id (dPrf2 k1 c) (dPrf2 k2 c).
Proof.
  intros c. induction c as [c IH] using lbd_lt_wf_set. intros k1 k2 H1 H2.
  pose proof (NatLe_drop _ _ H1) as H1P. pose proof (NatLe_drop _ _ H2) as H2P.
  destruct c as [|c'].
  - destruct k1 as [|k1']; destruct k2 as [|k2']; reflexivity.
  - destruct k1 as [|k1']; [lia|]. destruct k2 as [|k2']; [lia|].
    cbn [dPrf2].
    destruct (unp2 (Datatypes.S c') (Datatypes.S c')) as [[l q]|] eqn:Epc.
    + cbv iota.
      destruct l as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|l3]]]]]]]]]]]]]]]]; cbv iota; try reflexivity.
      * (* label 12: lift -- the dP2 route *)
        pose proof (lbd_unp2_self_bounds (Datatypes.S c')
                     (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (O))))))))))))) q
                     (lbd_id_of_eq (unp2 (Datatypes.S c') (Datatypes.S c'))
                                   (Some (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (O)))))))))))), q)) Epc)) as Hb1.
        destruct Hb1 as [_ [Hq Hqslt]].
        apply NatLe_drop in Hq. apply NatLe_drop in Hqslt.
        assert (Ha1 : (q <= k1')%nat) by lia.
        assert (Ha2 : (q <= k2')%nat) by lia.
        pose proof (lbd_dP2_fuel_inv q k1' k2' Ha1 Ha2) as Hdp.
        idQ (dP2 k1' q) Hdp Ed. rewrite Ed. apply id_refl.
      * (* label 13: mp -- the two sub-certificate codes along dPrf2 itself *)
        pose proof (lbd_unp2_self_bounds (Datatypes.S c')
                     (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (O)))))))))))))) q
                     (lbd_id_of_eq (unp2 (Datatypes.S c') (Datatypes.S c'))
                                   (Some (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (O))))))))))))), q)) Epc)) as Hb1.
        destruct Hb1 as [_ [Hq Hqslt]].
        apply NatLe_drop in Hq. apply NatLe_drop in Hqslt.
        destruct (unp2 q q) as [[w1 w2]|] eqn:Epq; cbv iota; try reflexivity.
        pose proof (lbd_unp2_self_bounds q w1 w2
                      (lbd_id_of_eq (unp2 q q) (Some (w1, w2)) Epq)) as Hb2.
        destruct Hb2 as [Hw1 [Hw2 _]].
        apply NatLe_drop in Hw1. apply NatLe_drop in Hw2.
        assert (Hl1 : (w1 < Datatypes.S c')%nat) by lia.
        assert (Hl2 : (w2 < Datatypes.S c')%nat) by lia.
        assert (Hu1 : (w1 <= k1')%nat) by lia.
        assert (Hu2 : (w1 <= k2')%nat) by lia.
        assert (Hv1 : (w2 <= k1')%nat) by lia.
        assert (Hv2 : (w2 <= k2')%nat) by lia.
        pose proof (IH w1 Hl1 k1' k2' (NatLe_lift _ _ Hu1) (NatLe_lift _ _ Hu2)) as Ea.
        pose proof (IH w2 Hl2 k1' k2' (NatLe_lift _ _ Hv1) (NatLe_lift _ _ Hv2)) as Eb.
        idQ (dPrf2 k1' w1) Ea E1. rewrite E1.
        idQ (dPrf2 k1' w2) Eb E2. rewrite E2.
        apply id_refl.
      * (* label 14: repl -- the lbe_dF2b route plus the two dT2 routes *)
        pose proof (lbd_unp2_self_bounds (Datatypes.S c')
                     (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (O))))))))))))))) q
                     (lbd_id_of_eq (unp2 (Datatypes.S c') (Datatypes.S c'))
                                   (Some (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (O)))))))))))))), q)) Epc)) as Hb1.
        destruct Hb1 as [_ [Hq Hqslt]].
        apply NatLe_drop in Hq. apply NatLe_drop in Hqslt.
        destruct (unp2 q q) as [[p r]|] eqn:Epq; cbv iota; try reflexivity.
        pose proof (lbd_unp2_self_bounds q p r
                      (lbd_id_of_eq (unp2 q q) (Some (p, r)) Epq)) as Hb2.
        destruct Hb2 as [Hp [Hr _]].
        apply NatLe_drop in Hp. apply NatLe_drop in Hr.
        destruct (unp2 p p) as [[a b]|] eqn:Epp; cbv iota; try reflexivity.
        pose proof (lbd_unp2_self_bounds p a b
                      (lbd_id_of_eq (unp2 p p) (Some (a, b)) Epp)) as Hb3.
        destruct Hb3 as [Hpa [Hpb _]].
        apply NatLe_drop in Hpa. apply NatLe_drop in Hpb.
        assert (Hfa1 : (a <= k1')%nat) by lia.
        assert (Hfa2 : (a <= k2')%nat) by lia.
        assert (Hfb1 : (b <= k1')%nat) by lia.
        assert (Hfb2 : (b <= k2')%nat) by lia.
        assert (Hfr1 : (r <= k1')%nat) by lia.
        assert (Hfr2 : (r <= k2')%nat) by lia.
        pose proof (lbe_dF2b_fuel_inv a k1' k2' (NatLe_lift _ _ Hfa1) (NatLe_lift _ _ Hfa2)) as Hf2.
        pose proof (lbd_dT2_fuel_inv b k1' k2' Hfb1 Hfb2) as Htb.
        pose proof (lbd_dT2_fuel_inv r k1' k2' Hfr1 Hfr2) as Htr.
        idQ (lbe_dF2b k1' a) Hf2 Ef2. rewrite Ef2.
        idQ (dT2 k1' b) Htb Etb. rewrite Etb.
        idQ (dT2 k1' r) Htr Etr. rewrite Etr.
        apply id_refl.
      * (* label 15: sig -- the quadruple payload: two dT2, one dF2, one dP2 *)
        pose proof (lbd_unp2_self_bounds (Datatypes.S c')
                     (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (O)))))))))))))))) q
                     (lbd_id_of_eq (unp2 (Datatypes.S c') (Datatypes.S c'))
                                   (Some (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (O))))))))))))))), q)) Epc)) as Hb1.
        destruct Hb1 as [_ [Hq Hqslt]].
        apply NatLe_drop in Hq. apply NatLe_drop in Hqslt.
        destruct (unp2 q q) as [[p r]|] eqn:Epq; cbv iota; try reflexivity.
        pose proof (lbd_unp2_self_bounds q p r
                      (lbd_id_of_eq (unp2 q q) (Some (p, r)) Epq)) as Hb2.
        destruct Hb2 as [Hp [Hr _]].
        apply NatLe_drop in Hp. apply NatLe_drop in Hr.
        destruct (unp2 p p) as [[a b]|] eqn:Epp; cbv iota; try reflexivity.
        pose proof (lbd_unp2_self_bounds p a b
                      (lbd_id_of_eq (unp2 p p) (Some (a, b)) Epp)) as Hb3.
        destruct Hb3 as [Hpa [Hpb _]].
        apply NatLe_drop in Hpa. apply NatLe_drop in Hpb.
        destruct (unp2 r r) as [[e m]|] eqn:Erm; cbv iota; try reflexivity.
        pose proof (lbd_unp2_self_bounds r e m
                      (lbd_id_of_eq (unp2 r r) (Some (e, m)) Erm)) as Hb4.
        destruct Hb4 as [He [Hm _]].
        apply NatLe_drop in He. apply NatLe_drop in Hm.
        assert (Hta1 : (a <= k1')%nat) by lia.
        assert (Hta2 : (a <= k2')%nat) by lia.
        assert (Htb1 : (b <= k1')%nat) by lia.
        assert (Htb2 : (b <= k2')%nat) by lia.
        assert (Hte1 : (e <= k1')%nat) by lia.
        assert (Hte2 : (e <= k2')%nat) by lia.
        assert (Htm1 : (m <= k1')%nat) by lia.
        assert (Htm2 : (m <= k2')%nat) by lia.
        pose proof (lbd_dT2_fuel_inv a k1' k2' Hta1 Hta2) as Hta.
        pose proof (lbd_dT2_fuel_inv b k1' k2' Htb1 Htb2) as Htb.
        pose proof (lbd_dF2_fuel_inv e k1' k2' Hte1 Hte2) as Hfe.
        pose proof (lbd_dP2_fuel_inv m k1' k2' Htm1 Htm2) as Hfm.
        idQ (dT2 k1' a) Hta Eta. rewrite Eta.
        idQ (dT2 k1' b) Htb Etb2. rewrite Etb2.
        idQ (dF2 k1' e) Hfe Efe. rewrite Efe.
        idQ (dP2 k1' m) Hfm Efm. rewrite Efm.
        apply id_refl.
    + reflexivity.
Qed.

(* Self-fuel normalization (the lbd_dP2_norm shape). *)
Corollary lbg_dPrf2_norm : forall c k : nat,
  NatLe c k -> Id (dPrf2 k c) (dPrf2 c c).
Proof.
  intros c k H.
  exact (lbg_dPrf2_fuel_inv c k c H (NatLe_lift c c (Nat.le_refl c))).
Qed.

(* Code-space partition, new decoder side: dPrf2 accepts only labels 12-15,
   so it rejects every D1 proof code (labels 6-8) and every Formula2 formula
   code (labels 9-11); combined with the two legacy-decoder rejections of
   abl_loeb_d3_prf2 this yields a five-layer code space (0-3 / 4-5 / 6-8 /
   9-11 / 12-15) pairwise disjoint on the four decoder ranges. *)
Lemma lbg_dPrf2_gnPrf_none : forall (f : Formula) (pf : Prf f) (k : nat),
  Id (dPrf2 k (gnPrf f pf)) None.
Proof.
  intros f pf k. destruct k as [|k'].
  - reflexivity.
  - destruct pf as [u1 u2 Hv | a b pf1 pf2 | th t1 t2 Hv];
      cbn [gnPrf dPrf2]; rewrite unp2_pair; cbv iota; reflexivity.
Qed.

Lemma lbg_dPrf2_lbe_gnF2_none : forall (f2 : Formula2) (k : nat),
  Id (dPrf2 k (lbe_gnF2 f2)) None.
Proof.
  intros f2 k. destruct k as [|k'].
  - reflexivity.
  - destruct f2 as [g | B c | a b];
      cbn [lbe_gnF2 dPrf2]; rewrite unp2_pair; cbv iota; reflexivity.
Qed.

(* ===================================================================== *)
(* Section B.  Code-level replay: every certificate code, replayed under    *)
(*             any sufficient fuel, yields exactly the formula it proves.   *)
(* ===================================================================== *)

(* Certificate codes are always positive (feeds the fuel-exhausted cases). *)
Lemma lbg_gnPrf2_pos : forall (f2 : Formula2) (pf : Prf2 f2),
  NatLe 1 (gnPrf2 f2 pf).
Proof.
  intros f2 pf.
  destruct pf as [g pf0 | a b pf1 pf2 | th t1 t2 Hv | B c g pf0 Hb Hc];
    cbn [gnPrf2]; apply NatLe_lift, pairp_pos.
Qed.

(* Tagged pairing is strictly above its second component (promotes
   "sub-code <= code <= S k'" to "sub-code <= k'" in the replay main cases). *)
Lemma lbg_pairp_tag_lt : forall t z : nat,
  NatLe (Datatypes.S z) (pairp (Datatypes.S t) z).
Proof.
  intros t z. apply NatLe_lift. cbn [pairp].
  pose proof (pairp_ge t z) as H1. pose proof (pairp_pos t z) as H2. lia.
Qed.

(* Main replay theorem: the four certificate rules replay through their
   payload codes -- lift through gnPrf_replay, mp through two sub-replays
   plus the reflexive lbe_gnF2 comparison, repl through lbe_gnF2_fuel and
   gnT_fuel twice, sig through gnT_fuel twice, gnF_fuel and gnPrf_replay. *)
Theorem lbg_gnPrf2_replay : forall (f2 : Formula2) (pf : Prf2 f2) (k : nat),
  NatLe (gnPrf2 f2 pf) k ->
  loeb_tid (option Formula2) (dPrf2 k (gnPrf2 f2 pf)) (Some f2).
Proof.
  intros f2 pf.
  induction pf as
    [g pf0 | a b pf1 IH1 pf2 IH2 | th t1 t2 Hv | B c g pf0 Hb Hc]; intros k Hk;
    destruct k as [|k'].
  - (* lift, fuel exhausted: certificate codes are positive *)
    pose proof (lbg_gnPrf2_pos _ (prf2_lift g pf0)) as Hp.
    pose proof (NatLe_drop _ _ Hp) as Hpd. pose proof (NatLe_drop _ _ Hk) as Hkd. lia.
  - (* lift main: the D1 proof code replays and is promoted to f2b *)
    cbn [gnPrf2] in Hk.
    pose proof (lbg_pairp_tag_lt 11 (gnPrf g pf0)) as Hq1.
    pose proof (NatLe_drop _ _ Hq1) as Hq1d. pose proof (NatLe_drop _ _ Hk) as Hkd.
    assert (Hb1 : (gnPrf g pf0 <= k')%nat) by lia.
    cbn [gnPrf2 dPrf2].
    rewrite unp2_pair. cbv iota.
    tidQ (gnPrf_replay g pf0 k' Hb1) E. rewrite E. cbv iota.
    apply loeb_tid_refl.
  - (* mp, fuel exhausted *)
    pose proof (lbg_gnPrf2_pos _ (prf2_mp a b pf1 pf2)) as Hp.
    pose proof (NatLe_drop _ _ Hp) as Hpd. pose proof (NatLe_drop _ _ Hk) as Hkd. lia.
  - (* mp main: two sub-replays plus the reflexive code comparison *)
    cbn [gnPrf2] in Hk.
    pose proof (lbg_pairp_tag_lt 12
                  (pairp (gnPrf2 (fimp2 a b) pf1) (gnPrf2 a pf2))) as Hq1.
    pose proof (pairp_ge1 (gnPrf2 (fimp2 a b) pf1) (gnPrf2 a pf2)) as Hq2.
    pose proof (pairp_ge (gnPrf2 (fimp2 a b) pf1) (gnPrf2 a pf2)) as Hq3.
    pose proof (NatLe_drop _ _ Hq1) as Hq1d. pose proof (NatLe_drop _ _ Hk) as Hkd.
    assert (Hb1 : (gnPrf2 (fimp2 a b) pf1 <= k')%nat) by lia.
    assert (Hb2 : (gnPrf2 a pf2 <= k')%nat) by lia.
    cbn [gnPrf2 dPrf2].
    rewrite unp2_pair. cbv iota.
    rewrite unp2_pair. cbv iota.
    tidQ (IH1 k' (NatLe_lift _ _ Hb1)) E1. rewrite E1. cbv iota.
    tidQ (IH2 k' (NatLe_lift _ _ Hb2)) E2. rewrite E2. cbv iota.
    rewrite Nat.eqb_refl.
    apply loeb_tid_refl.
  - (* repl, fuel exhausted *)
    pose proof (lbg_gnPrf2_pos _ (prf2_repl th t1 t2 Hv)) as Hp.
    pose proof (NatLe_drop _ _ Hp) as Hpd. pose proof (NatLe_drop _ _ Hk) as Hkd. lia.
  - (* repl main: the context via lbe_gnF2_fuel, both terms via gnT_fuel *)
    cbn [gnPrf2] in Hk.
    pose proof (lbg_pairp_tag_lt 13
                  (pairp (pairp (lbe_gnF2 th) (gnT t1)) (gnT t2))) as Hq1.
    pose proof (pairp_ge1 (pairp (lbe_gnF2 th) (gnT t1)) (gnT t2)) as Hq2.
    pose proof (pairp_ge (pairp (lbe_gnF2 th) (gnT t1)) (gnT t2)) as Hq3.
    pose proof (pairp_ge1 (lbe_gnF2 th) (gnT t1)) as Hq4.
    pose proof (pairp_ge (lbe_gnF2 th) (gnT t1)) as Hq5.
    pose proof (NatLe_drop _ _ Hq1) as Hq1d. pose proof (NatLe_drop _ _ Hk) as Hkd.
    assert (Hb1 : (lbe_gnF2 th <= k')%nat) by lia.
    assert (Hb2 : (gnT t1 <= k')%nat) by lia.
    assert (Hb3 : (gnT t2 <= k')%nat) by lia.
    cbn [gnPrf2 dPrf2].
    rewrite unp2_pair. cbv iota.
    rewrite unp2_pair. cbv iota.
    rewrite unp2_pair. cbv iota.
    pose proof (lbe_gnF2_fuel th k' (NatLe_lift _ _ Hb1)) as Eth.
    idQ (lbe_dF2b k' (lbe_gnF2 th)) Eth EthE. rewrite EthE. cbv iota.
    rewrite (gnT_fuel t1 k' Hb2). cbv iota.
    rewrite (gnT_fuel t2 k' Hb3). cbv iota.
    apply loeb_tid_refl.
  - (* sig, fuel exhausted *)
    pose proof (lbg_gnPrf2_pos _ (prf2_sig B c g pf0 Hb Hc)) as Hp.
    pose proof (NatLe_drop _ _ Hp) as Hpd. pose proof (NatLe_drop _ _ Hk) as Hkd. lia.
  - (* sig main: the quadruple payload fully decoded *)
    cbn [gnPrf2] in Hk.
    pose proof (lbg_pairp_tag_lt 14
                  (pairp (pairp (gnT B) (gnT c)) (pairp (gnF g) (gnPrf g pf0)))) as Hq1.
    pose proof (pairp_ge1 (pairp (gnT B) (gnT c)) (pairp (gnF g) (gnPrf g pf0))) as Hq2.
    pose proof (pairp_ge (pairp (gnT B) (gnT c)) (pairp (gnF g) (gnPrf g pf0))) as Hq3.
    pose proof (pairp_ge1 (gnT B) (gnT c)) as Hq4.
    pose proof (pairp_ge (gnT B) (gnT c)) as Hq5.
    pose proof (pairp_ge1 (gnF g) (gnPrf g pf0)) as Hq6.
    pose proof (pairp_ge (gnF g) (gnPrf g pf0)) as Hq7.
    pose proof (NatLe_drop _ _ Hq1) as Hq1d. pose proof (NatLe_drop _ _ Hk) as Hkd.
    assert (Hb1 : (gnT B <= k')%nat) by lia.
    assert (Hb2 : (gnT c <= k')%nat) by lia.
    assert (Hb3 : (gnF g <= k')%nat) by lia.
    assert (Hb4 : (gnPrf g pf0 <= k')%nat) by lia.
    cbn [gnPrf2 dPrf2].
    rewrite unp2_pair. cbv iota.
    rewrite unp2_pair. cbv iota.
    rewrite unp2_pair. cbv iota.
    rewrite unp2_pair. cbv iota.
    rewrite (gnT_fuel B k' Hb1). cbv iota.
    rewrite (gnT_fuel c k' Hb2). cbv iota.
    rewrite (gnF_fuel g k' Hb3). cbv iota.
    tidQ (gnPrf_replay g pf0 k' Hb4) E4. rewrite E4. cbv iota.
    apply loeb_tid_refl.
Qed.

(* Self-fuel replay as a defining equation. *)
Corollary lbg_gnPrf2_replay_eq : forall (f2 : Formula2) (pf : Prf2 f2),
  Id (dPrf2 (gnPrf2 f2 pf) (gnPrf2 f2 pf)) (Some f2).
Proof.
  intros f2 pf.
  tidQ (lbg_gnPrf2_replay f2 pf (gnPrf2 f2 pf)
          (NatLe_lift _ _ (Nat.le_refl (gnPrf2 f2 pf)))) E.
  rewrite E. apply id_refl.
Qed.

(* ===================================================================== *)
(* Section C.  MPc2 code-level closure and the lbg_Box2 bounded-            *)
(*             provability predicate (necessitation and the K rule).        *)
(* ===================================================================== *)

(* The modus-ponens code combinator of the certificate layer. *)
Definition MPc2 (c1 c2 : nat) : nat := pairp 13 (pairp c1 c2).

(* Code-level closure: two codes (with uniform replay certificates at every
   sufficient fuel) compose into a code whose replay under any sufficient
   fuel is the modus-ponens conclusion -- the label-13 comparison is met by
   the reflexive Nat.eqb. *)
Theorem lbg_MPc2_code_closed : forall (c1 c2 : nat) (a b : Formula2),
  (forall k : nat, NatLe c1 k ->
     loeb_tid (option Formula2) (dPrf2 k c1) (Some (fimp2 a b))) ->
  (forall k : nat, NatLe c2 k ->
     loeb_tid (option Formula2) (dPrf2 k c2) (Some a)) ->
  forall k : nat, NatLe (MPc2 c1 c2) k ->
  loeb_tid (option Formula2) (dPrf2 k (MPc2 c1 c2)) (Some b).
Proof.
  intros c1 c2 a b H1 H2 k Hk. unfold MPc2 in Hk |- *.
  destruct k as [|k'].
  - pose proof (pairp_pos 13 (pairp c1 c2)) as Hp.
    pose proof (NatLe_drop _ _ Hk) as Hkd. lia.
  - cbn [dPrf2].
    pose proof (lbg_pairp_tag_lt 12 (pairp c1 c2)) as Hq1.
    pose proof (pairp_ge1 c1 c2) as Hq2.
    pose proof (pairp_ge c1 c2) as Hq3.
    pose proof (NatLe_drop _ _ Hq1) as Hq1d. pose proof (NatLe_drop _ _ Hk) as Hkd.
    assert (Hb1 : (c1 <= k')%nat) by lia.
    assert (Hb2 : (c2 <= k')%nat) by lia.
    rewrite unp2_pair. cbv iota.
    rewrite unp2_pair. cbv iota.
    tidQ (H1 k' (NatLe_lift _ _ Hb1)) E1. rewrite E1. cbv iota.
    tidQ (H2 k' (NatLe_lift _ _ Hb2)) E2. rewrite E2. cbv iota.
    rewrite Nat.eqb_refl.
    apply loeb_tid_refl.
Qed.

(* Certificate-level supply form: two certificates compose, and the composed
   code replays under any fuel above the composed certificate's own code. *)
Theorem lbg_MPc2_prf_closed : forall (a b : Formula2)
  (pf1 : Prf2 (fimp2 a b)) (pf2 : Prf2 a) (k : nat),
  NatLe (gnPrf2 b (prf2_mp a b pf1 pf2)) k ->
  loeb_tid (option Formula2)
    (dPrf2 k (MPc2 (gnPrf2 (fimp2 a b) pf1) (gnPrf2 a pf2))) (Some b).
Proof.
  intros a b pf1 pf2 k Hk.
  apply (lbg_MPc2_code_closed (gnPrf2 (fimp2 a b) pf1) (gnPrf2 a pf2) a b
    (lbg_gnPrf2_replay (fimp2 a b) pf1) (lbg_gnPrf2_replay a pf2) k).
  cbn [gnPrf2] in Hk. unfold MPc2. exact Hk.
Qed.

(* The certificate-layer verifier and the bounded-provability box; the
   verifier is dPrf2-driven, a range disjoint from the D1-layer verifier
   (the two partition directions together). *)
Definition lbg_verPf2 (w c : nat) : bool :=
  match dPrf2 w w with
  | Some g => Nat.eqb (lbe_gnF2 g) c
  | None => false
  end.

Definition lbg_Box2 (B c : nat) : bool := bsearch B (fun w : nat => lbg_verPf2 w c).

(* The bound-closure map for modus-ponens composition. *)
Definition lbg_boxup2 (B : nat) : nat := MPc2 B B.

(* Sigma-reflection half: a code aligned with a certificate passes the
   verifier (the ledger form of replay). *)
Theorem lbg_verPf2_ledger_sound : forall (w : nat) (f2 : Formula2) (pf : Prf2 f2),
  loeb_tid nat w (gnPrf2 f2 pf) ->
  loeb_tid bool (lbg_verPf2 w (lbe_gnF2 f2)) true.
Proof.
  intros w f2 pf Hw. apply loeb_tid_eq. unfold lbg_verPf2.
  tidQ Hw E. rewrite E.
  idQ (dPrf2 (gnPrf2 f2 pf) (gnPrf2 f2 pf)) (lbg_gnPrf2_replay_eq f2 pf) Er.
  rewrite Er. cbv iota. apply Nat.eqb_refl.
Qed.

(* Uniform-fuel upgrade of a verifier certificate (uses lbg_dPrf2_norm and
   lbe_gnF2_inj): once w verifies target code c, every sufficient fuel
   replays w to exactly the formula encoded by c. *)
Theorem lbg_replay2_uniform : forall (w c : nat) (f2 : Formula2) (k : nat),
  loeb_tid bool (lbg_verPf2 w c) true ->
  loeb_tid nat (lbe_gnF2 f2) c -> NatLe w k ->
  loeb_tid (option Formula2) (dPrf2 k w) (Some f2).
Proof.
  intros w c f2 k Hv Hc Hk.
  unfold lbg_verPf2 in Hv.
  destruct (dPrf2 w w) as [gg|] eqn:Ed.
  - cbv iota in Hv.
    tidQ Hv Eb.
    pose proof (proj1 (Nat.eqb_eq (lbe_gnF2 gg) c) Eb) as Egc.
    tidQ Hc Ech.
    assert (Hgg : Id gg f2).
    { apply (lbe_gnF2_inj gg f2). apply lbd_id_of_eq. rewrite Egc. symmetry. exact Ech. }
    idQ gg Hgg Eg.
    apply loeb_tid_eq.
    idQ (dPrf2 k w) (lbg_dPrf2_norm w k Hk) En. rewrite En. rewrite <- Eg.
    exact Ed.
  - cbv iota in Hv. tidQ Hv Eb. discriminate Eb.
Qed.

(* Box necessitation: a certified formula sits inside the box at any bound
   covering its certificate code. *)
Theorem lbg_Box2_HBL1 : forall (f2 : Formula2) (pf : Prf2 f2) (B : nat),
  NatLe (Datatypes.S (gnPrf2 f2 pf)) B ->
  loeb_tid bool (lbg_Box2 B (lbe_gnF2 f2)) true.
Proof.
  intros f2 pf B HB. unfold lbg_Box2.
  pose proof (NatLe_drop _ _ HB) as HBd.
  assert (Hlt : (gnPrf2 f2 pf < B)%nat) by lia.
  apply (bsearch_witness B (fun w : nat => lbg_verPf2 w (lbe_gnF2 f2)) (gnPrf2 f2 pf)).
  - apply loeb_tid_eq. apply (proj2 (Nat.ltb_lt (gnPrf2 f2 pf) B)). exact Hlt.
  - exact (lbg_verPf2_ledger_sound (gnPrf2 f2 pf) f2 pf
             (loeb_tid_refl nat (gnPrf2 f2 pf))).
Qed.

(* The K rule at the certificate layer: two certificates below bound B
   compose through MPc2 into a certificate below the closure bound
   lbg_boxup2 B (bound migration via the pairing monotonicity). *)
Theorem lbg_Box2_HBL3 : forall (a b : Formula2) (B : nat),
  loeb_tid bool (lbg_Box2 B (lbe_gnF2 (fimp2 a b))) true ->
  loeb_tid bool (lbg_Box2 B (lbe_gnF2 a)) true ->
  loeb_tid bool (lbg_Box2 (lbg_boxup2 B) (lbe_gnF2 b)) true.
Proof.
  intros a b B Heq1 Heq2. unfold lbg_Box2 in *.
  destruct (bsearch_character B (fun w : nat => lbg_verPf2 w (lbe_gnF2 (fimp2 a b)))
              Heq1) as [w1 [Hlt1 Hv1]].
  destruct (bsearch_character B (fun w : nat => lbg_verPf2 w (lbe_gnF2 a))
              Heq2) as [w2 [Hlt2 Hv2]].
  cbv beta in Hv1. cbv beta in Hv2.
  tidQ Hlt1 E1. pose proof (proj1 (Nat.ltb_lt w1 B) E1) as L1.
  tidQ Hlt2 E2. pose proof (proj1 (Nat.ltb_lt w2 B) E2) as L2.
  assert (Hmp1 : forall k : nat, NatLe w1 k ->
                  loeb_tid (option Formula2) (dPrf2 k w1) (Some (fimp2 a b))).
  { intros k Hk.
    exact (lbg_replay2_uniform w1 (lbe_gnF2 (fimp2 a b)) (fimp2 a b) k
             Hv1 (loeb_tid_refl nat (lbe_gnF2 (fimp2 a b))) Hk). }
  assert (Hmp2 : forall k : nat, NatLe w2 k ->
                  loeb_tid (option Formula2) (dPrf2 k w2) (Some a)).
  { intros k Hk.
    exact (lbg_replay2_uniform w2 (lbe_gnF2 a) a k
             Hv2 (loeb_tid_refl nat (lbe_gnF2 a)) Hk). }
  pose proof (lbg_MPc2_code_closed w1 w2 a b Hmp1 Hmp2 (MPc2 w1 w2)
                (NatLe_lift _ _ (Nat.le_refl (MPc2 w1 w2)))) as Hmp.
  assert (Hbnd : (MPc2 w1 w2 < lbg_boxup2 B)%nat).
  { unfold MPc2, lbg_boxup2.
    assert (HSw2 : NatLe (Datatypes.S w2) B) by (apply NatLe_lift; lia).
    pose proof (lbd_pairp_mono_snd_lt w2 B w1 HSw2) as Hm1n.
    pose proof (NatLe_drop _ _ Hm1n) as Hm1.
    assert (Hna : NatLe w1 B) by (apply NatLe_lift; lia).
    assert (Hnb : NatLe B B) by (apply NatLe_lift; apply Nat.le_refl).
    pose proof (lbd_pairp_mono w1 B B B Hna Hnb) as Hm2n.
    pose proof (NatLe_drop _ _ Hm2n) as Hm2.
    assert (HSinner : NatLe (Datatypes.S (pairp w1 w2)) (pairp B B))
      by (apply NatLe_lift;
          exact (Nat.lt_le_trans (pairp w1 w2) (pairp w1 B) (pairp B B) Hm1 Hm2)).
    pose proof (lbd_pairp_mono_snd_lt (pairp w1 w2) (pairp B B) 13 HSinner) as Hfin.
    apply NatLe_drop in Hfin. exact Hfin. }
  assert (Hver : loeb_tid bool (lbg_verPf2 (MPc2 w1 w2) (lbe_gnF2 b)) true).
  { apply loeb_tid_eq. unfold lbg_verPf2.
    tidQ Hmp Emp.
    rewrite Emp. cbv iota. apply Nat.eqb_refl. }
  apply (bsearch_witness (lbg_boxup2 B) (fun w : nat => lbg_verPf2 w (lbe_gnF2 b))
           (MPc2 w1 w2)).
  - apply loeb_tid_eq. apply (proj2 (Nat.ltb_lt (MPc2 w1 w2) (lbg_boxup2 B))). exact Hbnd.
  - exact Hver.
Qed.

(* ===================================================================== *)
(* Section D.  Closed-term slices: the metalevel premises of prf2_repl and  *)
(*             prf2_sig dissolved into pure nat-side equations and bounds,  *)
(*             plus the encode-then-replay roundtrip exhibit.               *)
(* ===================================================================== *)

(* Injectivity of the term encoding (from gnT_fuel). *)
Lemma lbg_gnT_inj : forall t1 t2 : Term, Id (gnT t1) (gnT t2) -> Id t1 t2.
Proof.
  intros t1 t2 H.
  idQ (gnT t1) H E.
  pose proof (gnT_fuel t1 (gnT t1) (Nat.le_refl (gnT t1))) as E1.
  pose proof (gnT_fuel t2 (gnT t2) (Nat.le_refl (gnT t2))) as E2.
  rewrite E in E1. rewrite E1 in E2. injection E2 as Ei.
  apply lbd_id_of_eq. exact Ei.
Qed.

(* The replacement rule with a code-level premise: value-equality of the two
   substituted terms dissolves into the equation of their codes. *)
Theorem lbg_prf2_repl_code : forall (th : Formula2) (t1 t2 : Term),
  Id (gnT t1) (gnT t2) -> Prf2 (fimp2 (substF2 th t1) (substF2 th t2)).
Proof.
  intros th t1 t2 Hc. apply (prf2_repl th t1 t2).
  intros s. apply loeb_tid_eq.
  pose proof (lbg_gnT_inj t1 t2 Hc) as Ht.
  idQ t1 Ht Et. rewrite Et. reflexivity.
Qed.

(* The Sigma-atom rule with a code-level premise, closed-term slice: the two
   metalevel forall-over-valuations premises dissolve into one nat bound,
   the certificate code staying below the slot value. *)
Theorem lbg_prf2_sig_code : forall (m : nat) (g : Formula) (pf : Prf g),
  NatLe (Datatypes.S (gnPrf g pf)) m -> Prf2 (fsig (numT m) (numT (gnF g))).
Proof.
  intros m g pf Hlt. apply (prf2_sig (numT m) (numT (gnF g)) g pf).
  - intros s. apply loeb_tid_eq. rewrite valt_numT.
    pose proof (NatLe_drop _ _ Hlt) as Hltd.
    apply (proj2 (Nat.ltb_lt (gnPrf g pf) m)). lia.
  - intros s. apply loeb_tid_eq. rewrite valt_numT. reflexivity.
Qed.

(* The concrete demo pin: the ledger row's D1 proof code sits below 3000. *)
Lemma lbg_demo_row_lt :
  NatLe (Datatypes.S (gnPrf (teq tzero tzero) lbf_demo_pf0)) 3000.
Proof. apply NatLe_lift. vm_compute. lia. Qed.

(* The first code-certified Sigma-atom certificate, as a closed Definition. *)
Definition lbg_demo_row_code : Prf2 lbf_demo_atom :=
  lbg_prf2_sig_code 3000 (teq tzero tzero) lbf_demo_pf0 lbg_demo_row_lt.

(* Exhibit one: metalevel soundness of the code-certified certificate. *)
Theorem lbg_demo_row_code_sound :
  loeb_tid bool (evalF2 lbf_demo_atom (fun _ : nat => 0)) true.
Proof. exact (lbf_Prf2_sound lbf_demo_atom lbg_demo_row_code (fun _ : nat => 0)). Qed.

(* Exhibit two (end-to-end roundtrip): the certificate's code, replayed by
   dPrf2 under its own fuel, is exactly the Sigma atom it certifies. *)
Theorem lbg_demo_row_code_replay :
  loeb_tid (option Formula2)
    (dPrf2 (gnPrf2 lbf_demo_atom lbg_demo_row_code)
           (gnPrf2 lbf_demo_atom lbg_demo_row_code))
    (Some lbf_demo_atom).
Proof.
  exact (lbg_gnPrf2_replay lbf_demo_atom lbg_demo_row_code
    (gnPrf2 lbf_demo_atom lbg_demo_row_code)
    (NatLe_lift _ _ (Nat.le_refl (gnPrf2 lbf_demo_atom lbg_demo_row_code)))).
Qed.

(* ===================================================================== *)
(* Assumption audit: every audit point must report Closed under the         *)
(* global context.                                                          *)
(* ===================================================================== *)
Print Assumptions lbg_dPrf2_fuel_inv.
Print Assumptions lbg_dPrf2_norm.
Print Assumptions lbg_dPrf2_gnPrf_none.
Print Assumptions lbg_dPrf2_lbe_gnF2_none.
Print Assumptions lbg_gnPrf2_pos.
Print Assumptions lbg_pairp_tag_lt.
Print Assumptions lbg_gnPrf2_replay.
Print Assumptions lbg_gnPrf2_replay_eq.
Print Assumptions lbg_MPc2_code_closed.
Print Assumptions lbg_MPc2_prf_closed.
Print Assumptions lbg_verPf2_ledger_sound.
Print Assumptions lbg_replay2_uniform.
Print Assumptions lbg_Box2_HBL1.
Print Assumptions lbg_Box2_HBL3.
Print Assumptions lbg_gnT_inj.
Print Assumptions lbg_prf2_repl_code.
Print Assumptions lbg_prf2_sig_code.
Print Assumptions lbg_demo_row_lt.
Print Assumptions lbg_demo_row_code_sound.
Print Assumptions lbg_demo_row_code_replay.
