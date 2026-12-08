(* ========================================================================= *)
(* abl_loeb_d3_spec.v -- Loeb D3 usage face: the nu2 band classifier and the  *)
(*   Box2 certificate layer over the landed Loeb family.                      *)
(* Mission. Per-band decidable usage theorems over the 2-adic valuation: the  *)
(*   four-band classifier lbc_band; constructor-wise band readout for the     *)
(*   five code layers (terms 0-3, formulas 4-5, D1 proofs 6-8, formula2      *)
(*   9-11, Prf2 12-15); band soundness of both boxes; the full spectral       *)
(*   blindness classification (Set-sorted branch inductive); the sigT         *)
(*   independence-band witness; the sigma8 separator on the diagonal family;  *)
(*   the single-certificate two-box split flagship; numeric band exhibits at  *)
(*   656, 2624, 512, gnT tzero and the diagonal demo exhibits.                *)
(* Dependencies. G10_LoebFam, S01_BaseRing, abl_loeb_d3, abl_loeb_d3_ext,     *)
(*   abl_loeb_d3_prf2, abl_loeb_d3_prf2b, abl_loeb_d3_nofix (all landed);    *)
(*   Stdlib Arith. Consumed faces: Id/id_refl/id_eq_inv, loeb_tid family,     *)
(*   lbh_nu2_pairp, lbd_Box/lbd_HBL1/lbh_box_reflect, lbg_Box2,               *)
(*   lbg_Box2_HBL1/lbh_box2_reflect, lbh_sep/lbh_sep_blind/lbh_gnF2_sep,      *)
(*   lbh_box_f2_false, lbh_nofixpoint, MPc2, lbg_boxup2, lbe_gnF2,            *)
(*   lbe_diagF2, lbe_demo_th, lbf_demo_pf0, lbf_demo_atom, lbg_demo_row_code. *)
(* References. This development, the Loeb D3 line: G10_LoebFam D1/D2 faces,   *)
(*   abl_loeb_d3 HBL conditions, abl_loeb_d3_nofix separator and horizon.     *)
(* Constructivity. All statement faces Set-carried: equations via Id, box     *)
(*   affirmations via loeb_tid bool, witnesses via sigT, conjunction via      *)
(*   prod, the band classification via a Set-sorted branch inductive; zero    *)
(*   axioms, zero admits, zero classical logic, zero Prop on the statement    *)
(*   surface (proof-internal Prop equations mirror the tidQ discipline);      *)
(*   vm_compute confined to the four concrete numeric band pins.              *)
(* Build. coqc -native-compiler no -q -Q <Set Live root> ""                   *)
(*   abl_loeb_d3_spec.v; the tail Print Assumptions audit covers every        *)
(*   statement face and reads Closed under the global context.                *)
(* ========================================================================= *)

From Stdlib Require Import Arith.

Require Import G10_LoebFam.
Require Import S01_BaseRing.
Require Import abl_loeb_d3.
Require Import abl_loeb_d3_ext.
Require Import abl_loeb_d3_prf2.
Require Import abl_loeb_d3_prf2b.
Require Import abl_loeb_d3_nofix.

(* loeb_tid to Id coercion (definitional, Set-valued): the pool states the
   box affirmation faces on loeb_tid bool; this file states its affirmation
   faces on the Id carrier, so the two landed identity faces meet here. *)
Definition lbc_ltid_id {A : Set} {x y : A} (H : loeb_tid A x y) : Id x y :=
  match H in loeb_tid _ a b return Id a b with
  | loeb_tid_refl _ a0 => id_refl
  end.

(* ===================================================================== *)
(* Section A. Band type and classifier: the four-band partition of the nu2  *)
(* range (the code is the valuation, the valuation is the band).           *)
(* ===================================================================== *)

(* Four bands: low 0-3 (term codes), old 4-5 (Formula codes, the band the old
   box can affirm), mid 6-8 (D1 certificate codes), high 9 and up (Formula2
   and Prf2 codes). *)
Inductive lbc_band : Set :=
| lbc_band_low : lbc_band
| lbc_band_old : lbc_band
| lbc_band_mid : lbc_band
| lbc_band_high : lbc_band.

(* The band classifier: read the band off lbh_nu2 (fuel recursion inherited
   from the pool, decidable); 9 is the old/new world watershed (the sigma8
   threshold). *)
Definition lbc_band_class (c : nat) : lbc_band :=
  match lbh_nu2 c with
  | O => lbc_band_low
  | Datatypes.S O => lbc_band_low
  | Datatypes.S (Datatypes.S O) => lbc_band_low
  | Datatypes.S (Datatypes.S (Datatypes.S O)) => lbc_band_low
  | Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S O))) => lbc_band_old
  | Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S O)))) => lbc_band_old
  | Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S O))))) =>
      lbc_band_mid
  | Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S
          (Datatypes.S O)))))) => lbc_band_mid
  | Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S
          (Datatypes.S (Datatypes.S O))))))) => lbc_band_mid
  | _ => lbc_band_high
  end.

(* Band readout for the five code layers: each item is one application of
   lbh_nu2_pairp (the tag identity lbh_nu2 (pairp a b) = a) and a literal
   match reduction. *)
Lemma lbc_gnT_band_low : forall t : Term, Id (lbc_band_class (gnT t)) lbc_band_low.
Proof.
  intros t. destruct t as [k| |t'|a b]; unfold lbc_band_class; cbn [gnT];
    rewrite (id_eq_inv (lbh_nu2_pairp _ _)); apply id_refl.
Defined.

Lemma lbc_gnF_band_old : forall g : Formula, Id (lbc_band_class (gnF g)) lbc_band_old.
Proof.
  intros g. destruct g as [u1 u2|a b]; unfold lbc_band_class; cbn [gnF];
    rewrite (id_eq_inv (lbh_nu2_pairp _ _)); apply id_refl.
Defined.

Lemma lbc_gnPrf_band_mid : forall (f : Formula) (pf : Prf f),
  Id (lbc_band_class (gnPrf f pf)) lbc_band_mid.
Proof.
  intros f pf. destruct pf as [u1 u2 Hv | a b pf1 pf2 | th t1 t2 Hv];
    unfold lbc_band_class; cbn [gnPrf];
    rewrite (id_eq_inv (lbh_nu2_pairp _ _)); apply id_refl.
Defined.

Lemma lbc_gnF2_band_high : forall f2 : Formula2,
  Id (lbc_band_class (lbe_gnF2 f2)) lbc_band_high.
Proof.
  intros f2. destruct f2 as [g|B c|a b]; unfold lbc_band_class; cbn [lbe_gnF2];
    rewrite (id_eq_inv (lbh_nu2_pairp _ _)); apply id_refl.
Defined.

Lemma lbc_gnPrf2_band_high : forall (f2 : Formula2) (pf : Prf2 f2),
  Id (lbc_band_class (gnPrf2 f2 pf)) lbc_band_high.
Proof.
  intros f2 pf. destruct pf as
    [g pf0 | a b pf1 pf2 | th t1 t2 Hv | B c g pf0 Hb Hc];
    unfold lbc_band_class; cbn [gnPrf2];
    rewrite (id_eq_inv (lbh_nu2_pairp _ _)); apply id_refl.
Defined.

(* The synthesizers stay in the high band regardless of their operands:
   the MP2 composition code (tag 13) and the bound closure boxup2
   (= MPc2 B B) -- the composition closure of the hereditary layering. *)
Lemma lbc_MPc2_band_high : forall c1 c2 : nat,
  Id (lbc_band_class (MPc2 c1 c2)) lbc_band_high.
Proof.
  intros c1 c2. unfold lbc_band_class, MPc2.
  rewrite (id_eq_inv (lbh_nu2_pairp _ _)). apply id_refl.
Defined.

Lemma lbc_boxup2_band_high : forall B : nat,
  Id (lbc_band_class (lbg_boxup2 B)) lbc_band_high.
Proof.
  intros B. unfold lbc_band_class, lbg_boxup2, MPc2.
  rewrite (id_eq_inv (lbh_nu2_pairp _ _)). apply id_refl.
Defined.

(* The diagonal candidate family (the code of the diagonal sentence of a
   Loeb operator th) stays in the high band. *)
Lemma lbc_diag_band_high : forall th : Formula2,
  Id (lbc_band_class (lbe_gnF2 (lbe_diagF2 th))) lbc_band_high.
Proof. intros th. exact (lbc_gnF2_band_high (lbe_diagF2 th)). Defined.

(* ===================================================================== *)
(* Section B. The independence band predicates, band soundness of the two   *)
(* boxes, and the full spectral blindness classification.                  *)
(* ===================================================================== *)

(* A band k is independent for the old box iff k is not the old band (the old
   box is blind there); independent for the new box iff k is not the high
   band. *)
Definition lbc_old_indep (k : lbc_band) : bool :=
  match k with
  | lbc_band_old => false
  | _ => true
  end.

Definition lbc_new_indep (k : lbc_band) : bool :=
  match k with
  | lbc_band_high => false
  | _ => true
  end.

(* Band soundness (affirmation implies band): the reflection halves of the
   boxes (lbh_box_reflect / lbh_box2_reflect, explicit preimage witnesses)
   composed with the layer readouts lock each affirmation domain to one
   band. *)
Theorem lbc_old_box_band_sound : forall (B c : nat),
  Id (lbd_Box B c) true -> Id (lbc_band_class c) lbc_band_old.
Proof.
  intros B c H. destruct (lbh_box_reflect B c H) as [g Hgc]. tidQ Hgc Eg.
  rewrite <- Eg. exact (lbc_gnF_band_old g).
Defined.

Theorem lbc_new_box_band_sound : forall (B c : nat),
  Id (lbg_Box2 B c) true -> Id (lbc_band_class c) lbc_band_high.
Proof.
  intros B c H. destruct (lbh_box2_reflect B c H) as [x Hxc]. tidQ Hxc Ex.
  rewrite <- Ex. exact (lbc_gnF2_band_high x).
Defined.

(* Independence correctness (band implies blindness): the positive form of
   the contrapositive of band soundness. *)
Theorem lbc_old_indep_correct : forall (k : lbc_band) (B c : nat),
  Id (lbc_band_class c) k -> Id (lbc_old_indep k) true -> Id (lbd_Box B c) false.
Proof.
  intros k B c Hclass Hind. close_id.
  destruct (lbd_Box B c) eqn:Eb.
  - exfalso.
    pose proof (lbc_old_box_band_sound B c
      (match eq_sym Eb in (_ = z) return Id z true with eq_refl => id_refl end)) as Hs.
    tidI Hind Hin. tidI Hclass Ecl. tidI Hs Es.
    rewrite Es in Ecl. rewrite <- Ecl in Hin.
    cbn [lbc_old_indep] in Hin. discriminate Hin.
  - reflexivity.
Defined.

Theorem lbc_new_indep_correct : forall (k : lbc_band) (B c : nat),
  Id (lbc_band_class c) k -> Id (lbc_new_indep k) true -> Id (lbg_Box2 B c) false.
Proof.
  intros k B c Hclass Hind. close_id.
  destruct (lbg_Box2 B c) eqn:Eb.
  - exfalso.
    pose proof (lbc_new_box_band_sound B c
      (match eq_sym Eb in (_ = z) return Id z true with eq_refl => id_refl end)) as Hs.
    tidI Hind Hin. tidI Hclass Ecl. tidI Hs Es.
    rewrite Es in Ecl. rewrite <- Ecl in Hin.
    cbn [lbc_new_indep] in Hin. discriminate Hin.
  - reflexivity.
Defined.

(* Full spectral blindness classification: for every bound and code the
   blindness of both boxes is decided band-wise by the classifier.  The
   carrier is a Set-sorted branch inductive indexed by the band, so the
   classification extracts without any heterogeneous dispatch: low and mid
   bands blind for both boxes, old band reachable only by the old box, high
   band reachable only by the new box.  No band is left open. *)
Inductive lbc_blind_verdict : lbc_band -> nat -> nat -> Set :=
| lbc_verdict_low : forall B c : nat,
    Id (lbd_Box B c) false -> Id (lbg_Box2 B c) false ->
    lbc_blind_verdict lbc_band_low B c
| lbc_verdict_old : forall B c : nat,
    Id (lbg_Box2 B c) false -> lbc_blind_verdict lbc_band_old B c
| lbc_verdict_mid : forall B c : nat,
    Id (lbd_Box B c) false -> Id (lbg_Box2 B c) false ->
    lbc_blind_verdict lbc_band_mid B c
| lbc_verdict_high : forall B c : nat,
    Id (lbd_Box B c) false -> lbc_blind_verdict lbc_band_high B c.

Theorem lbc_spectral_blind : forall (k : lbc_band) (B c : nat),
  Id (lbc_band_class c) k -> lbc_blind_verdict k B c.
Proof.
  intros k B c Hclass. destruct k as [| | |].
  - apply lbc_verdict_low.
    + exact (lbc_old_indep_correct lbc_band_low B c Hclass id_refl).
    + exact (lbc_new_indep_correct lbc_band_low B c Hclass id_refl).
  - apply lbc_verdict_old.
    exact (lbc_new_indep_correct lbc_band_old B c Hclass id_refl).
  - apply lbc_verdict_mid.
    + exact (lbc_old_indep_correct lbc_band_mid B c Hclass id_refl).
    + exact (lbc_new_indep_correct lbc_band_mid B c Hclass id_refl).
  - apply lbc_verdict_high.
    exact (lbc_old_indep_correct lbc_band_high B c Hclass id_refl).
Defined.

(* The affirmable side (explicit sigT affirmation exhibits, loeb_tid carrier,
   zero Prop): the old band does carry an old-box affirmable code (exhibit:
   the code of teq tzero tzero at the closed bound S of its proof code), and
   the high band does carry a new-box affirmable code (exhibit: the first
   code-level certified Sigma atom at the bound S of its certificate code). *)
Theorem lbc_band_old_affirmable :
  sigT (fun c : nat => sigT (fun B : nat =>
    (loeb_tid lbc_band (lbc_band_class c) lbc_band_old *
     loeb_tid bool (lbd_Box B c) true)%type)%type)%type.
Proof.
  exists (gnF (teq tzero tzero)).
  exists (Datatypes.S (gnPrf (teq tzero tzero) lbf_demo_pf0)).
  split.
  - exact (loeb_tid_eq _ _ _ (id_eq_inv (lbc_gnF_band_old (teq tzero tzero)))).
  - exact (lbd_HBL1 (teq tzero tzero) lbf_demo_pf0
             (Datatypes.S (gnPrf (teq tzero tzero) lbf_demo_pf0))
             (Nat.le_refl (Datatypes.S (gnPrf (teq tzero tzero) lbf_demo_pf0)))).
Defined.

Theorem lbc_band_high_affirmable :
  sigT (fun c : nat => sigT (fun B : nat =>
    (loeb_tid lbc_band (lbc_band_class c) lbc_band_high *
     loeb_tid bool (lbg_Box2 B c) true)%type)%type)%type.
Proof.
  exists (lbe_gnF2 lbf_demo_atom).
  exists (Datatypes.S (gnPrf2 lbf_demo_atom lbg_demo_row_code)).
  split.
  - exact (loeb_tid_eq _ _ _ (id_eq_inv (lbc_gnF2_band_high lbf_demo_atom))).
  - exact (lbg_Box2_HBL1 lbf_demo_atom lbg_demo_row_code
             (Datatypes.S (gnPrf2 lbf_demo_atom lbg_demo_row_code))
             (NatLe_lift _ _
               (Nat.le_refl (Datatypes.S (gnPrf2 lbf_demo_atom lbg_demo_row_code))))).
Defined.

(* The independence band carries a sigT exhibit: some band k makes the old-box
   independence predicate true and every diagonal candidate lands in k; the
   whole diagonal family inhabits the old box's independence band, where no
   affirmation event exists (the high-band limb of the classification). *)
Theorem lbc_indep_band_witness :
  sigT (fun k : lbc_band =>
    ((loeb_tid bool (lbc_old_indep k) true) *
     (forall th : Formula2,
        loeb_tid lbc_band (lbc_band_class (lbe_gnF2 (lbe_diagF2 th))) k))%type)%type.
Proof.
  exists lbc_band_high. split.
  - apply loeb_tid_eq. reflexivity.
  - intros th. exact (loeb_tid_eq _ _ _ (id_eq_inv (lbc_diag_band_high th))).
Defined.

(* ===================================================================== *)
(* Section C. Effective form of the sigma8 separator: a computable          *)
(* blindness certificate on parametrized code families.                    *)
(* ===================================================================== *)

(* The diagonal candidate family: th maps to the code of its diagonal
   sentence; the family certificate generator is sigma8 composed with F.
   Its computation cost matches lbh_sep (O(nu2 c) decidable steps); the
   false side is the blindness certificate. *)
Definition lbc_diag_code (th : Formula2) : nat := lbe_gnF2 (lbe_diagF2 th).

Definition lbc_family_cert (F : Formula2 -> nat) (th : Formula2) : bool :=
  lbh_sep (F th).

(* Certificate correctness (family independent): the false side of sigma8 on
   a code implies unconditional old-box blindness of that code at every
   bound (via the pool face lbh_sep_blind). *)
Theorem lbc_family_cert_blind : forall (F : Formula2 -> nat) (th : Formula2) (B : nat),
  Id (lbc_family_cert F th) false -> Id (lbd_Box B (F th)) false.
Proof. intros F th B H. exact (lbh_sep_blind (F th) B H). Defined.

(* On the diagonal family the certificate constantly computes false: the
   no-diagonal-fixed-point affirmation has a total computable certificate
   per family and per code; its blindness corollary is delivered alongside. *)
Theorem lbc_family_diag_separated : forall th : Formula2,
  Id (lbc_family_cert lbc_diag_code th) false.
Proof. intros th. unfold lbc_family_cert, lbc_diag_code. apply lbh_gnF2_sep. Defined.

(* Family-level application wrapper: the certificate value and its blindness
   corollary delivered as one pair. *)
Theorem lbc_family_diag_applied : forall (th : Formula2) (B : nat),
  ((Id (lbc_family_cert lbc_diag_code th) false) *
   (Id (lbd_Box B (lbc_diag_code th)) false))%type.
Proof.
  intros th B. split.
  - apply lbc_family_diag_separated.
  - exact (lbc_family_cert_blind lbc_diag_code th B (lbc_family_diag_separated th)).
Defined.

(* ===================================================================== *)
(* Section D. The Goodstein spectral usage theorems: the explicit           *)
(* composition of the machine layer and the separation layer.              *)
(* ===================================================================== *)

(* Flagship one (single-certificate two-box split): every Prf2 certificate pf
   simultaneously gives (i) the band of its own code (high: the machine-layer
   codes carry tags 12-15), (ii) the band of the target code (high: formula2
   codes carry tags 9-11), (iii) new-box affirmation of the target code at
   the closed bound S of the certificate code (machine-layer HBL1: the
   certificate fires the box), (iv) old-box blindness of the target code at
   every bound (separation layer), (v) the false sigma8 value. One
   certificate is the dossier of both boxes: a separation exhibit for the
   old box, an affirmation exhibit for the new box. *)
Theorem lbc_goodstein_split : forall (f2 : Formula2) (pf : Prf2 f2) (B : nat),
  ((Id (lbc_band_class (gnPrf2 f2 pf)) lbc_band_high) *
   ((Id (lbc_band_class (lbe_gnF2 f2)) lbc_band_high) *
    ((Id (lbg_Box2 (Datatypes.S (gnPrf2 f2 pf)) (lbe_gnF2 f2)) true) *
     ((Id (lbd_Box B (lbe_gnF2 f2)) false) *
      (Id (lbh_sep (lbe_gnF2 f2)) false)))))%type.
Proof.
  intros f2 pf B. split.
  - apply lbc_gnPrf2_band_high.
  - split.
    + apply lbc_gnF2_band_high.
    + split.
      * exact (lbc_ltid_id (lbg_Box2_HBL1 f2 pf (Datatypes.S (gnPrf2 f2 pf))
                 (NatLe_lift _ _
                   (Nat.le_refl (Datatypes.S (gnPrf2 f2 pf)))))).
      * split.
        -- apply lbh_box_f2_false.
        -- apply lbh_gnF2_sep.
Defined.

(* Flagship two (spectral no-fixed-point): the band k that the classifier
   computes for any formula2 sentence g is pinned to the high band, with the
   false sigma8 value, old-box blindness at every bound, and the vacuously
   true Loebian fixed form (the Sigma slot carrying the code of g itself)
   delivered at every assignment -- the band-upgraded form of the pool face
   lbh_nofixpoint across its four computable components. *)
Theorem lbc_spectral_nofix : forall (B : nat) (g q : Formula2) (s : nat -> nat)
  (k : lbc_band),
  Id (lbc_band_class (lbe_gnF2 g)) k ->
  ((Id k lbc_band_high) *
   ((Id (lbh_sep (lbe_gnF2 g)) false) *
    ((Id (lbd_Box B (lbe_gnF2 g)) false) *
     (Id (evalF2 (fimp2 (fsig (numT B) (numT (lbe_gnF2 g))) q) s) true))))%type.
Proof.
  intros B g q s k Hk.
  pose proof (id_eq_inv Hk) as Hke.
  pose proof (id_eq_inv (lbc_gnF2_band_high g)) as Hgh.
  rewrite Hgh in Hke.
  split.
  - rewrite <- Hke. apply id_refl.
  - split.
    + apply lbh_gnF2_sep.
    + split.
      * apply lbh_box_f2_false.
      * exact (snd (lbh_nofixpoint B g q s)).
Defined.

(* Exhibit: the first code-level certified Sigma atom (the demo row of the
   certificate layer) passes the flagship at bound 3000, its five-fold
   dossier delivered in closed form. *)
Theorem lbc_demo_goodstein_row :
  ((Id (lbc_band_class (gnPrf2 lbf_demo_atom lbg_demo_row_code)) lbc_band_high) *
   ((Id (lbc_band_class (lbe_gnF2 lbf_demo_atom)) lbc_band_high) *
    ((Id (lbg_Box2 (Datatypes.S (gnPrf2 lbf_demo_atom lbg_demo_row_code))
            (lbe_gnF2 lbf_demo_atom)) true) *
     ((Id (lbd_Box 3000 (lbe_gnF2 lbf_demo_atom)) false) *
      (Id (lbh_sep (lbe_gnF2 lbf_demo_atom)) false)))))%type.
Proof. exact (lbc_goodstein_split lbf_demo_atom lbg_demo_row_code 3000). Defined.

(* ===================================================================== *)
(* Section G. Numeric verification exhibits (vm_compute decidability of the *)
(* classifier and the certificate: one per band, plus the diagonal family). *)
(* ===================================================================== *)

(* Band exhibits: 656 = the code of 0 = 0 (nu2 = 4, old band), 2624 = the D1
   proof code (nu2 = 6, mid band), 512 = 2^9 (nu2 = 9, high band, a high
   water mark outside every sentence code family), and the code of 0
   (nu2 = 1, low band). *)
Theorem lbc_demo_band_656 : Id (lbc_band_class 656) lbc_band_old.
Proof. vm_compute. apply id_refl. Defined.

Theorem lbc_demo_band_2624 : Id (lbc_band_class 2624) lbc_band_mid.
Proof. vm_compute. apply id_refl. Defined.

Theorem lbc_demo_band_512 : Id (lbc_band_class 512) lbc_band_high.
Proof. vm_compute. apply id_refl. Defined.

Theorem lbc_demo_band_tzero : Id (lbc_band_class (gnT tzero)) lbc_band_low.
Proof. vm_compute. apply id_refl. Defined.

(* Diagonal family exhibits (the demo sentence of the ext layer): the band of
   its candidate code and its sigma8 certificate are delivered through the
   theorem channels. *)
Theorem lbc_demo_diag_band : Id (lbc_band_class (lbc_diag_code lbe_demo_th)) lbc_band_high.
Proof. apply lbc_diag_band_high. Defined.

Theorem lbc_demo_diag_cert : Id (lbc_family_cert lbc_diag_code lbe_demo_th) false.
Proof. apply lbc_family_diag_separated. Defined.

(* Assumption audit (each line must read Closed under the global context). *)
Print Assumptions lbc_gnT_band_low.
Print Assumptions lbc_gnF_band_old.
Print Assumptions lbc_gnPrf_band_mid.
Print Assumptions lbc_gnF2_band_high.
Print Assumptions lbc_gnPrf2_band_high.
Print Assumptions lbc_MPc2_band_high.
Print Assumptions lbc_boxup2_band_high.
Print Assumptions lbc_diag_band_high.
Print Assumptions lbc_old_box_band_sound.
Print Assumptions lbc_new_box_band_sound.
Print Assumptions lbc_old_indep_correct.
Print Assumptions lbc_new_indep_correct.
Print Assumptions lbc_spectral_blind.
Print Assumptions lbc_band_old_affirmable.
Print Assumptions lbc_band_high_affirmable.
Print Assumptions lbc_indep_band_witness.
Print Assumptions lbc_family_cert_blind.
Print Assumptions lbc_family_diag_separated.
Print Assumptions lbc_family_diag_applied.
Print Assumptions lbc_goodstein_split.
Print Assumptions lbc_spectral_nofix.
Print Assumptions lbc_demo_goodstein_row.
Print Assumptions lbc_demo_band_656.
Print Assumptions lbc_demo_band_2624.
Print Assumptions lbc_demo_band_512.
Print Assumptions lbc_demo_band_tzero.
Print Assumptions lbc_demo_diag_band.
Print Assumptions lbc_demo_diag_cert.
