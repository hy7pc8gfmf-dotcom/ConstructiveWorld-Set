(* ========================================================================= *)
(* Module   : abl_loeb_d3_nofix                                              *)
(* Mission. Prove non-existence of affirmed fixed points for the bounded     *)
(*   provability box lbd_Box in the 2-adic pairing code space: tag readout   *)
(*   via 2-adic valuation lbh_nu2, abstract separator blindness criterion    *)
(*   (lbh_ver_blind, lbh_box_blind), reflection (lbh_box_reflect), two-box   *)
(*   horizon disjointness (lbh_horizon_old_new, lbh_horizon_new_old), and    *)
(*   the vacuous fixed-form theorem lbh_nofixpoint with decidable exhibits.  *)
(* Dependencies. G10_LoebFam, S01_BaseRing, abl_loeb_d3, abl_loeb_d3_ext,    *)
(*   abl_loeb_d3_prf2, abl_loeb_d3_prf2b; Stdlib Arith, Lia, Wf_nat.         *)
(* References. G10_LoebFam (pairp, bsearch_character, evalF2); abl_loeb_d3   *)
(*   (lbd_Box); abl_loeb_d3_ext (lbe_gnF2, lbe_diagF2); abl_loeb_d3_prf2     *)
(*   (Prf2, gnPrf2); abl_loeb_d3_prf2b (dPrf2, lbg_verPf2, lbg_Box2).        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.      *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""                *)
(*   abl_loeb_d3_nofix.v                                                     *)
(* ========================================================================= *)

From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import Wf_nat.

Require Import G10_LoebFam.
Require Import S01_BaseRing.
Require Import abl_loeb_d3.
Require Import abl_loeb_d3_ext.
Require Import abl_loeb_d3_prf2.
Require Import abl_loeb_d3_prf2b.

(* Proof-internal bridge: close an Id lhs rhs goal via a proof-internal
   equality match so extraction erases the equality proof cleanly to id_refl
   without eagerly re-evaluating lhs at runtime. *)
Ltac close_id :=
  match goal with
  | |- Id ?lhs ?rhs =>
      let H := fresh "Eid" in
      assert (H : rhs = lhs);
      [ symmetry
      | exact (match H in (_ = z) return Id z rhs with eq_refl => id_refl end) ]
  end.

(* ===================================================================== *)
(* Section A. Computable 2-adic valuation lbh_nu2                        *)
(*   Fuel-guarded recursion and fuel invariance: lbh_nu2 c is the exact  *)
(*   exponent of 2 dividing c (with convention lbh_nu2 0 = 0).           *)
(* ===================================================================== *)

(* Fuel-guarded recursion: fuel is only a recursion bound. *)
Fixpoint lbh_nu2f (f c : nat) {struct f} : nat :=
  match f with
  | O => O
  | Datatypes.S f' =>
      match c with
      | O => O
      | Datatypes.S c' =>
          match Nat.even (Datatypes.S c') with
          | true => Datatypes.S (lbh_nu2f f' (Nat.div2 (Datatypes.S c')))
          | false => O
          end
      end
  end.

(* Fuel invariance: the value depends only on the code c, not the fuel. *)
Lemma lbh_nu2f_fuel_inv : forall c k1 k2 : nat,
  NatLe c k1 -> NatLe c k2 -> Id (lbh_nu2f k1 c) (lbh_nu2f k2 c).
Proof.
  intros c k1 k2 H1 H2. close_id.
  pose proof (NatLe_drop _ _ H1) as H1p.
  pose proof (NatLe_drop _ _ H2) as H2p.
  clear H1 H2. revert k1 k2 H1p H2p.
  induction c as [c IH] using lt_wf_ind. intros k1 k2 H1 H2.
  destruct c as [|c'].
  - destruct k1 as [|k1']; destruct k2 as [|k2']; reflexivity.
  - destruct k1 as [|k1']; [lia|]. destruct k2 as [|k2']; [lia|].
    cbn [lbh_nu2f].
    destruct (Nat.even (Datatypes.S c')) eqn:Ev; cbv iota.
    + (* Even branch: halving strictly decreases the code for strong induction. *)
      pose proof (Nat.le_div2 c') as Hd.
      assert (Hlt : (Nat.div2 (Datatypes.S c') < Datatypes.S c')%nat) by lia.
      assert (Ha1 : (Nat.div2 (Datatypes.S c') <= k1')%nat) by lia.
      assert (Ha2 : (Nat.div2 (Datatypes.S c') <= k2')%nat) by lia.
      rewrite (IH (Nat.div2 (Datatypes.S c')) Hlt k1' k2' Ha1 Ha2). reflexivity.
    + (* Odd branch: valuation is 0 without recursion. *)
      reflexivity.
Defined.

Definition lbh_nu2 (c : nat) : nat := lbh_nu2f c c.

Corollary lbh_nu2_fuel : forall c k : nat,
  NatLe c k -> Id (lbh_nu2f k c) (lbh_nu2 c).
Proof.
  intros c k H.
  exact (lbh_nu2f_fuel_inv c k c H (NatLe_lift c c (Nat.le_refl c))).
Defined.

(* One-step unfolding equation for lbh_nu2. *)
Lemma lbh_nu2_step : forall c : nat,
  Id (lbh_nu2 c)
     (match c with
      | O => O
      | Datatypes.S c' =>
          match Nat.even (Datatypes.S c') with
          | true => Datatypes.S (lbh_nu2 (Nat.div2 (Datatypes.S c')))
          | false => O
          end
      end).
Proof.
  intros c. close_id. destruct c as [|c'].
  - reflexivity.
  - unfold lbh_nu2 at 1. cbn [lbh_nu2f].
    rewrite (id_eq_inv (lbh_nu2_fuel (Nat.div2 (Datatypes.S c')) c'
               (NatLe_lift _ _ (Nat.le_div2 c')))).
    reflexivity.
Defined.

(* Odd integers have 2-adic valuation 0. *)
Lemma lbh_nu2_odd : forall b : nat, Id (lbh_nu2 (Datatypes.S (b + b))) O.
Proof.
  intros b. close_id.
  rewrite (id_eq_inv (lbh_nu2_step (Datatypes.S (b + b)))). cbv iota.
  rewrite even_succ_double. reflexivity.
Defined.

(* Doubling a positive integer increments its 2-adic valuation by 1. *)
Lemma lbh_nu2_double : forall c : nat, NatLe 1 c ->
  Id (lbh_nu2 (c + c)) (Datatypes.S (lbh_nu2 c)).
Proof.
  intros c Hc. close_id.
  pose proof (NatLe_drop _ _ Hc) as Hcp.
  rewrite (id_eq_inv (lbh_nu2_step (c + c))).
  destruct (c + c) as [|p'] eqn:Ep.
  - exfalso. lia.
  - rewrite <- Ep. rewrite even_double. cbv iota. rewrite div2_add.
    reflexivity.
Defined.

(* Tag-valuation identity (T1): the 2-adic valuation of pairp a b is a.
   All five syntactic tag bands (0-3, 4-5, 6-8, 9-11, 12-15) are read out
   directly by lbh_nu2. *)
Lemma lbh_nu2_pairp : forall a b : nat, Id (lbh_nu2 (pairp a b)) a.
Proof.
  intros a b. close_id. revert b.
  induction a as [|a IHa]; intros b.
  - cbn [pairp]. exact (id_eq_inv (lbh_nu2_odd b)).
  - cbn [pairp]. pose proof (pairp_pos a b) as Hp.
    rewrite (id_eq_inv (lbh_nu2_double (pairp a b) (NatLe_lift _ _ Hp))).
    rewrite IHa. reflexivity.
Defined.

(* ===================================================================== *)
(* Section B. Threshold separator and abstract blindness criterion (T2)  *)
(* ===================================================================== *)

(* Threshold separator sigma_8: lbh_nu2 c <= 8 characterizes legacy codes
   (terms 0-3, formulas 4-5, D1 proofs 6-8); lbh_nu2 c >= 9 characterizes
   nonzero multiples of 2^9. *)
Definition lbh_sep (c : nat) : bool := Nat.leb (lbh_nu2 c) 8.

(* Abstract verification regime: all Section variables are discharged on close. *)
Section Regime.

Variable X : Set.                    (* Syntactic category. *)
Variable dec : nat -> option X.      (* Self-fueled decoder. *)
Variable enc : X -> nat.             (* Encoder. *)

(* Verifier: decode certificate w and compare its encoded payload with c. *)
Definition lbh_ver (w c : nat) : bool :=
  match dec w with
  | Some x => Nat.eqb (enc x) c
  | None => false
  end.

(* Bounded box: bounded search for a verifying certificate below B. *)
Definition lbh_box (B c : nat) : bool := bsearch B (fun w : nat => lbh_ver w c).

Variable sg : nat -> bool.           (* Computable separator. *)
Variable tv : bool.                  (* Constant value on the encoder image. *)

(* Abstract blindness, verifier limb (T2): if sg is constant on enc's image
   and takes the opposite boolean value at c, then lbh_ver w c is false
   for every w without unfolding dec. *)
Lemma lbh_ver_blind : forall c : nat,
  (forall x : X, Id (sg (enc x)) tv) -> Id (sg c) (negb tv) ->
  forall w : nat, Id (lbh_ver w c) false.
Proof.
  intros c Hhom Hsep w. close_id. unfold lbh_ver.
  destruct (dec w) as [x|]; cbv iota; [|reflexivity].
  destruct (Nat.eqb (enc x) c) eqn:E; [|reflexivity].
  apply Nat.eqb_eq in E.
  tidI (Hhom x) Hh. tidI Hsep Hs.
  rewrite E in Hh. rewrite Hs in Hh.
  destruct tv; discriminate Hh.
Defined.

(* Abstract blindness, bounded box limb (T2): structural induction over bsearch. *)
Theorem lbh_box_blind : forall c : nat,
  (forall x : X, Id (sg (enc x)) tv) -> Id (sg c) (negb tv) ->
  forall B : nat, Id (lbh_box B c) false.
Proof.
  intros c Hhom Hsep B. close_id. unfold lbh_box.
  induction B as [|B IH]; cbn [bsearch].
  - reflexivity.
  - rewrite (id_eq_inv (lbh_ver_blind c Hhom Hsep B)). cbn [orb]. exact IH.
Defined.

(* Abstract reflection: verifier acceptance yields an explicit preimage witness. *)
Lemma lbh_ver_reflect : forall w c : nat, Id (lbh_ver w c) true ->
  sigT (fun x : X => loeb_tid nat (enc x) c).
Proof.
  intros w c H. tidI H Eh. unfold lbh_ver in Eh.
  destruct (dec w) as [x|]; cbv iota in Eh; [|exfalso; discriminate Eh].
  destruct (Nat.eqb (enc x) c) eqn:E; [|exfalso; discriminate Eh].
  apply Nat.eqb_eq in E. exists x. apply loeb_tid_eq. exact E.
Defined.

End Regime.

(* ===================================================================== *)
(* Section C. Valuation readout across the five-band code space          *)
(*   D1 formulas (gnF): tags 4-5 (lbh_sep = true).                       *)
(*   Formula2 formulas (lbe_gnF2): tags 9-11 (lbh_sep = false).          *)
(*   Prf2 certificates (gnPrf2): tags 12-15 (lbh_sep = false).           *)
(* ===================================================================== *)

(* D1 verification regime: decoder = self-fueled dP2, encoder = gnF. *)
Definition lbh_old_dec (w : nat) : option Formula := dP2 w w.
(* Prf2 verification regime: decoder = self-fueled dPrf2, encoder = lbe_gnF2. *)
Definition lbh_new_dec (w : nat) : option Formula2 := dPrf2 w w.
(* High-band separator: lbh_nu2 c >= 9. *)
Definition lbh_sep_ge9 (c : nat) : bool := Nat.leb 9 (lbh_nu2 c).

Lemma lbh_gnF_sep : forall g : Formula, Id (lbh_sep (gnF g)) true.
Proof.
  intros g. close_id.
  destruct g as [u1 u2|a b]; unfold lbh_sep; cbn [gnF];
    rewrite (id_eq_inv (lbh_nu2_pairp _ _)); reflexivity.
Defined.

Lemma lbh_gnF_lt9 : forall g : Formula, Id (Nat.leb 9 (lbh_nu2 (gnF g))) false.
Proof.
  intros g. close_id.
  destruct g as [u1 u2|a b]; cbn [gnF];
    rewrite (id_eq_inv (lbh_nu2_pairp _ _)); reflexivity.
Defined.

Lemma lbh_gnF2_sep : forall f2 : Formula2, Id (lbh_sep (lbe_gnF2 f2)) false.
Proof.
  intros f2. close_id.
  destruct f2 as [g|B c|a b]; unfold lbh_sep; cbn [lbe_gnF2];
    rewrite (id_eq_inv (lbh_nu2_pairp _ _)); reflexivity.
Defined.

Lemma lbh_gnF2_ge9 : forall f2 : Formula2,
  Id (Nat.leb 9 (lbh_nu2 (lbe_gnF2 f2))) true.
Proof.
  intros f2. close_id. apply Nat.leb_le.
  pose proof (proj1 (Nat.leb_gt (lbh_nu2 (lbe_gnF2 f2)) 8)
                (id_eq_inv (lbh_gnF2_sep f2))) as H. lia.
Defined.

(* Prf2 certificate codes (tags 12-15) also lie on the false side of lbh_sep. *)
Lemma lbh_gnPrf2_sep : forall (f2 : Formula2) (pf : Prf2 f2),
  Id (lbh_sep (gnPrf2 f2 pf)) false.
Proof.
  intros f2 pf. close_id.
  destruct pf as
    [g pf0 | a b pf1 pf2 | th t1 t2 Hv | B c g pf0 Hb Hc];
    unfold lbh_sep; cbn [gnPrf2];
    rewrite (id_eq_inv (lbh_nu2_pairp _ _)); reflexivity.
Defined.

(* ===================================================================== *)
(* Section D. Legacy box blindness on high-valuation codes and T3        *)
(* ===================================================================== *)

(* Instantiating T2: verPf and lbd_Box reject every Formula2 code. *)
Corollary lbh_verPf_f2_false : forall (w : nat) (f2 : Formula2),
  Id (verPf w (lbe_gnF2 f2)) false.
Proof.
  intros w f2. close_id.
  exact (id_eq_inv
          (lbh_ver_blind Formula lbh_old_dec gnF lbh_sep true (lbe_gnF2 f2)
            lbh_gnF_sep (lbh_gnF2_sep f2) w)).
Defined.

Corollary lbh_box_f2_false : forall (B : nat) (f2 : Formula2),
  Id (lbd_Box B (lbe_gnF2 f2)) false.
Proof.
  intros B f2. close_id.
  exact (id_eq_inv
          (lbh_box_blind Formula lbh_old_dec gnF lbh_sep true (lbe_gnF2 f2)
            lbh_gnF_sep (lbh_gnF2_sep f2) B)).
Defined.

(* Instantiating T2: verPf and lbd_Box reject every Prf2 certificate code. *)
Corollary lbh_verPf_gnPrf2_false : forall (w : nat) (f2 : Formula2) (pf : Prf2 f2),
  Id (verPf w (gnPrf2 f2 pf)) false.
Proof.
  intros w f2 pf. close_id.
  exact (id_eq_inv
          (lbh_ver_blind Formula lbh_old_dec gnF lbh_sep true (gnPrf2 f2 pf)
            lbh_gnF_sep (lbh_gnPrf2_sep f2 pf) w)).
Defined.

Corollary lbh_box_gnPrf2_false : forall (B : nat) (f2 : Formula2) (pf : Prf2 f2),
  Id (lbd_Box B (gnPrf2 f2 pf)) false.
Proof.
  intros B f2 pf. close_id.
  exact (id_eq_inv
          (lbh_box_blind Formula lbh_old_dec gnF lbh_sep true (gnPrf2 f2 pf)
            lbh_gnF_sep (lbh_gnPrf2_sep f2 pf) B)).
Defined.

(* Reflection (T3): affirmation by lbd_Box yields an explicit Formula witness. *)
Theorem lbh_box_reflect : forall (B c : nat), Id (lbd_Box B c) true ->
  sigT (fun g : Formula => loeb_tid nat (gnF g) c).
Proof.
  intros B c H. tidI H Eh. unfold lbd_Box in Eh.
  destruct (bsearch_character B (fun w : nat => verPf w c)
              (loeb_tid_eq _ _ _ Eh)) as [w [Hlt Hv]].
  tidQ Hv Ev. cbv beta in Ev.
  exact (lbh_ver_reflect Formula lbh_old_dec gnF w c
           (match eq_sym Ev in (_ = z) return Id z true with eq_refl => id_refl end)).
Defined.

(* Necessary condition for box affirmation: lbd_Box B c = true -> lbh_sep c = true. *)
Theorem lbh_box_tag_low : forall (B c : nat), Id (lbd_Box B c) true ->
  Id (lbh_sep c) true.
Proof.
  intros B c H. close_id.
  destruct (lbh_box_reflect B c H) as [g Hgc].
  tidQ Hgc Eg. rewrite <- Eg. exact (id_eq_inv (lbh_gnF_sep g)).
Defined.

Theorem lbh_sep_sound : forall (B c : nat), Id (lbd_Box B c) true ->
  Id (lbh_sep c) true.
Proof. exact lbh_box_tag_low. Defined.

(* General high-valuation blindness: every code c with lbh_nu2 c >= 9
   (including codes outside the image of lbe_gnF2 and gnPrf2) is rejected
   at every bound B. *)
Theorem lbh_box_high_blind : forall (B c : nat),
  Id (Nat.leb 9 (lbh_nu2 c)) true -> Id (lbd_Box B c) false.
Proof.
  intros B c H9. close_id.
  tidI H9 E9.
  destruct (lbd_Box B c) eqn:E.
  - exfalso.
    pose proof (proj1 (Nat.leb_le 9 (lbh_nu2 c)) E9) as Hge.
    pose proof (proj1 (Nat.leb_le (lbh_nu2 c) 8)
                  (id_eq_inv (lbh_box_tag_low B c
                    (match eq_sym E in (_ = z) return Id z true with eq_refl => id_refl end))))
      as Hle. lia.
  - reflexivity.
Defined.

(* Effectivization (T5): the false side of lbh_sep is unconditionally blind. *)
Theorem lbh_sep_blind : forall (c : nat) (B : nat),
  Id (lbh_sep c) false -> Id (lbd_Box B c) false.
Proof.
  intros c B Hs. close_id.
  assert (H9 : Id (Nat.leb 9 (lbh_nu2 c)) true).
  { close_id. apply Nat.leb_le.
    pose proof (proj1 (Nat.leb_gt (lbh_nu2 c) 8) (id_eq_inv Hs)) as H. lia. }
  exact (id_eq_inv (lbh_box_high_blind B c H9)).
Defined.

(* ===================================================================== *)
(* Section E. Symmetric blindness of lbg_Box2 and horizon disjointness   *)
(*   (T6): lbg_verPf2/dPrf2 targets the lbe_gnF2 image (valuation 9-11), *)
(*   so lbg_Box2 rejects every D1 Formula code (valuation 4-5).          *)
(* ===================================================================== *)

Corollary lbh_verPf2_gnF_false : forall (w : nat) (g : Formula),
  Id (lbg_verPf2 w (gnF g)) false.
Proof.
  intros w g. close_id.
  exact (id_eq_inv
          (lbh_ver_blind Formula2 lbh_new_dec lbe_gnF2 lbh_sep_ge9 true (gnF g)
            lbh_gnF2_ge9 (lbh_gnF_lt9 g) w)).
Defined.

Corollary lbh_box2_gnF_false : forall (B : nat) (g : Formula),
  Id (lbg_Box2 B (gnF g)) false.
Proof.
  intros B g. close_id.
  exact (id_eq_inv
          (lbh_box_blind Formula2 lbh_new_dec lbe_gnF2 lbh_sep_ge9 true (gnF g)
            lbh_gnF2_ge9 (lbh_gnF_lt9 g) B)).
Defined.

(* Reflection for lbg_Box2: affirmation yields an explicit Formula2 witness. *)
Lemma lbh_box2_reflect : forall (B c : nat), Id (lbg_Box2 B c) true ->
  sigT (fun x : Formula2 => loeb_tid nat (lbe_gnF2 x) c).
Proof.
  intros B c H. tidI H Eh. unfold lbg_Box2 in Eh.
  destruct (bsearch_character B (fun w : nat => lbg_verPf2 w c)
              (loeb_tid_eq _ _ _ Eh)) as [w [Hlt Hv]].
  tidQ Hv Ev. cbv beta in Ev.
  exact (lbh_ver_reflect Formula2 lbh_new_dec lbe_gnF2 w c
           (match eq_sym Ev in (_ = z) return Id z true with eq_refl => id_refl end)).
Defined.

(* Two-box horizon disjointness (T6): no code is affirmed by both boxes. *)
Theorem lbh_horizon_new_old : forall (B1 B2 c : nat),
  Id (lbg_Box2 B2 c) true -> Id (lbd_Box B1 c) false.
Proof.
  intros B1 B2 c H2. close_id.
  destruct (lbh_box2_reflect B2 c H2) as [x Hxc].
  tidQ Hxc Ex. rewrite <- Ex.
  exact (id_eq_inv (lbh_box_high_blind B1 (lbe_gnF2 x) (lbh_gnF2_ge9 x))).
Defined.

Theorem lbh_horizon_old_new : forall (B1 B2 c : nat),
  Id (lbd_Box B1 c) true -> Id (lbg_Box2 B2 c) false.
Proof.
  intros B1 B2 c H1. close_id.
  destruct (lbg_Box2 B2 c) eqn:E2.
  - exfalso.
    destruct (lbh_box2_reflect B2 c
                (match eq_sym E2 in (_ = z) return Id z true with eq_refl => id_refl end))
      as [x Hxc].
    tidQ Hxc Ex. tidI H1 E1. rewrite <- Ex in E1.
    rewrite (id_eq_inv (lbh_box_f2_false B1 x)) in E1. discriminate E1.
  - reflexivity.
Defined.

(* ===================================================================== *)
(* Section F. Non-existence of affirmed fixed points (T4)                *)
(* ===================================================================== *)

(* Main theorem (T4, vacuation of the Loeb fixed relation):
   First component: lbd_Box never affirms any Formula2 code at any bound B.
   Second component: the implication fsig (numT B) (numT (lbe_gnF2 g)) -> q
   evaluates to true under every assignment s solely because its antecedent
   is identically false. *)
Theorem lbh_nofixpoint : forall (B : nat) (g q : Formula2) (s : nat -> nat),
  (Id (lbd_Box B (lbe_gnF2 g)) false *
   Id (evalF2 (fimp2 (fsig (numT B) (numT (lbe_gnF2 g))) q) s) true)%type.
Proof.
  intros B g q s. split.
  - apply lbh_box_f2_false.
  - close_id. cbn [evalF2]. rewrite valt_numT. rewrite valt_numT.
    tidI (lbh_box_f2_false B g) Hb.
    unfold lbd_Box in Hb. rewrite Hb. cbn [negb orb]. reflexivity.
Defined.

(* Diagonal-sentence exhibits: for every Loeb operator th, the code of
   lbe_diagF2 th is never affirmed by lbd_Box and lies on the blind side
   of lbh_sep. *)
Corollary lbh_diag_never_affirmed : forall (th : Formula2) (B : nat),
  Id (lbd_Box B (lbe_gnF2 (lbe_diagF2 th))) false.
Proof. intros th B. close_id. exact (id_eq_inv (lbh_box_f2_false B (lbe_diagF2 th))). Defined.

Corollary lbh_sep_diag : forall th : Formula2,
  Id (lbh_sep (lbe_gnF2 (lbe_diagF2 th))) false.
Proof. intros th. close_id. exact (id_eq_inv (lbh_gnF2_sep (lbe_diagF2 th))). Defined.

(* ===================================================================== *)
(* Section G. Computable numerical exhibits (vm_compute verification)    *)
(* ===================================================================== *)

(* Valuation readouts: code of (0 = 0) is 656 (valuation 4), D1 proof code
   is 2624 (valuation 6), Formula2 atom code 672256 = pairp 9 656 (valuation 9),
   and threshold boundary 512 = 2^9 (valuation 9). *)
Theorem lbh_demo_nu2_656 : Id (lbh_nu2 656) 4.
Proof. vm_compute. apply id_refl. Defined.

Theorem lbh_demo_nu2_2624 : Id (lbh_nu2 2624) 6.
Proof. vm_compute. apply id_refl. Defined.

Theorem lbh_demo_nu2_672256 : Id (lbh_nu2 672256) 9.
Proof. vm_compute. apply id_refl. Defined.

Theorem lbh_demo_nu2_512 : Id (lbh_nu2 512) 9.
Proof. vm_compute. apply id_refl. Defined.

(* Separator pair exhibit: true on legacy code 656, false on Formula2 code 672256. *)
Theorem lbh_demo_sep_pair :
  (Id (lbh_sep 656) true * Id (lbh_sep 672256) false)%type.
Proof. split; vm_compute; apply id_refl. Defined.

(* Non-code high-valuation blindness: 512 = 2^9 is outside every syntax image,
   verified directly by vm_compute. *)
Theorem lbh_demo_blind_512 : Id (lbd_Box 3000 512) false.
Proof. vm_compute. apply id_refl. Defined.

(* Concrete diagonal operator lbe_demo_th: all-bound blindness and separator witness. *)
Theorem lbh_demo_diag_blind : forall B : nat,
  Id (lbd_Box B (lbe_gnF2 (lbe_diagF2 lbe_demo_th))) false.
Proof. intros B. apply lbh_diag_never_affirmed. Defined.

Theorem lbh_demo_diag_sep : Id (lbh_sep (lbe_gnF2 (lbe_diagF2 lbe_demo_th))) false.
Proof. apply lbh_sep_diag. Defined.

(* ===================================================================== *)
(* Scope boundary:                                                       *)
(*   1. Non-existence of affirmed fixed points applies to the D1 box     *)
(*      lbd_Box (semantics of fsig). The certificate box lbg_Box2 fires  *)
(*      on Formula2 codes (lbg_Box2_HBL1); Section E establishes         *)
(*      disjointness of the two affirmed code sets (T6).                 *)
(*   2. Unbounded search is outside scope; every box here is bounded.    *)
(*   3. Criterion (T2) applies to encodings whose image is constant      *)
(*      under a computable boolean separator (all five pairp bands).     *)
(*   4. The second component of lbh_nofixpoint is vacuously true because *)
(*      its first component fixes the antecedent to false.               *)
(* ===================================================================== *)

(* Assumption check: every main statement is closed under the global context. *)
Print Assumptions lbh_nu2_pairp.
Print Assumptions lbh_ver_blind.
Print Assumptions lbh_box_blind.
Print Assumptions lbh_ver_reflect.
Print Assumptions lbh_gnF_sep.
Print Assumptions lbh_gnF2_sep.
Print Assumptions lbh_gnPrf2_sep.
Print Assumptions lbh_box_reflect.
Print Assumptions lbh_box_tag_low.
Print Assumptions lbh_box_high_blind.
Print Assumptions lbh_sep_blind.
Print Assumptions lbh_nofixpoint.
Print Assumptions lbh_diag_never_affirmed.
Print Assumptions lbh_horizon_old_new.
Print Assumptions lbh_horizon_new_old.
Print Assumptions lbh_demo_nu2_672256.
Print Assumptions lbh_demo_blind_512.
