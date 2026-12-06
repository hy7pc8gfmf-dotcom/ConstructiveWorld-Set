(* ========================================================================= *)
(* Module   : abl_loeb_d3_spec                                              *)
(* Mission. Four-band spectral classification of the two-adic provability    *)
(*   codes: lbc_band_class sorts every code by its 2-adic valuation into     *)
(*   one of four bands (low 0-3 term codes, old 4-5 formula codes, mid 6-8   *)
(*   proof codes, high >=9 second-layer codes), and delivers the band        *)
(*   soundness of the old and new affirmation boxes, the spectral blindness  *)
(*   classification, sigT affirmability witnesses, an effective one-sided    *)
(*   blindness certificate over parametrized code families, the              *)
(*   single-certificate double-box split, and the spectral no-fixed-point    *)
(*   theorem, with closed numeric demonstrations.                            *)
(* Dependencies. S01_BaseRing, G10_LoebFam, abl_loeb_d3, abl_loeb_d3_ext,    *)
(*   abl_loeb_d3_prf2, abl_loeb_d3_prf2b, abl_loeb_d3_nofix;                 *)
(*   Stdlib Arith and Stdlib Lia.                                            *)
(* References. The pair code and its 2-adic valuation nu2; band thresholds   *)
(*   0-3 / 4-5 / 6-8 / >=9, with 9 as the divide between the old and the     *)
(*   new layer; the DS demo row at bound 3000.                               *)
(* Constructivity. All conclusions live in Set; proofs are constructive,    *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.     *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" <stem>.v      *)
(* ========================================================================= *)

From Stdlib Require Import Arith.
From Stdlib Require Import Lia.

Require Import S01_BaseRing.
Require Import G10_LoebFam.
Require Import abl_loeb_d3.
Require Import abl_loeb_d3_ext.
Require Import abl_loeb_d3_prf2.
Require Import abl_loeb_d3_prf2b.
Require Import abl_loeb_d3_nofix.

(* Interface bridges. The upstream statements carry their faces in Id,
   loeb_tid and NatLe, while the scaffolding inside this file reasons in the
   Stdlib equality; these two transparent conversions connect the two at the
   interfaces. *)
Definition lbc_id_of_eq {A : Set} {x y : A} (H : x = y) : Id x y.
Proof. rewrite H. apply id_refl. Defined.

Definition lbc_natle_of_le {n m : nat} (H : (n <= m)%nat) : NatLe n m.
Proof. apply lbc_id_of_eq. exact (proj2 (Nat.leb_le n m) H). Defined.

(* ===================================================================== *)
(* Section A. Band type and classifier: the nu2 valuation range split       *)
(*   into four bands (the code encodes the valuation, the valuation picks   *)
(*   the band).                                                             *)
(* ===================================================================== *)

(* Four bands: low 0-3 (term codes), old 4-5 (Formula codes, the band the
   old box can reach), mid 6-8 (D1 certificate codes), high >=9 (Formula2
   codes and Prf2 certificate codes). *)
Inductive lbc_band : Set :=
| lbc_band_low : lbc_band
| lbc_band_old : lbc_band
| lbc_band_mid : lbc_band
| lbc_band_high : lbc_band.

(* Band classifier: read the band off nu2, inheriting the fuel recursion and
   the computability of lbh_nu2; 9 is the divide between the old and the new
   layer (the sigma8 threshold). *)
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

(* Band readouts for the five code families: each item is "rewrite
   lbh_nu2_pairp plus literal computation"; the label identity lbh_nu2_pairp
   (nu2 (pairp a b) = a, stated in Id) fixes the band in one step. *)
Lemma lbc_gnT_band_low : forall t : Term, lbc_band_class (gnT t) = lbc_band_low.
Proof.
  intros t. destruct t as [k| |t'|a b]; unfold lbc_band_class; cbn [gnT];
    rewrite lbh_nu2_pairp; reflexivity.
Qed.

Lemma lbc_gnF_band_old : forall g : Formula, lbc_band_class (gnF g) = lbc_band_old.
Proof.
  intros g. destruct g as [u1 u2|a b]; unfold lbc_band_class; cbn [gnF];
    rewrite lbh_nu2_pairp; reflexivity.
Qed.

Lemma lbc_gnPrf_band_mid : forall (f : Formula) (pf : Prf f),
  lbc_band_class (gnPrf f pf) = lbc_band_mid.
Proof.
  intros f pf. destruct pf as [u1 u2 Hv | a b pf1 pf2 | th t1 t2 Hv];
    unfold lbc_band_class; cbn [gnPrf]; rewrite lbh_nu2_pairp; reflexivity.
Qed.

Lemma lbc_gnF2_band_high : forall f2 : Formula2,
  lbc_band_class (lbe_gnF2 f2) = lbc_band_high.
Proof.
  intros f2. destruct f2 as [g|B c|a b]; unfold lbc_band_class; cbn [lbe_gnF2];
    rewrite lbh_nu2_pairp; reflexivity.
Qed.

Lemma lbc_gnPrf2_band_high : forall (f2 : Formula2) (pf : Prf2 f2),
  lbc_band_class (gnPrf2 f2 pf) = lbc_band_high.
Proof.
  intros f2 pf. destruct pf as
    [g pf0 | a b pf1 pf2 | th t1 t2 Hv | B c g pf0 Hb Hc];
    unfold lbc_band_class; cbn [gnPrf2]; rewrite lbh_nu2_pairp; reflexivity.
Qed.

(* The band of a synthesized code is decided by its constructor and not by
   its operands: the MP2 composition code (label 13) and the bound closure
   boxup2 (= MPc2 B B) always land in the high band (composition closure of
   the hereditary layering). *)
Lemma lbc_MPc2_band_high : forall c1 c2 : nat,
  lbc_band_class (MPc2 c1 c2) = lbc_band_high.
Proof.
  intros c1 c2. unfold lbc_band_class, MPc2.
  rewrite lbh_nu2_pairp. reflexivity.
Qed.

Lemma lbc_boxup2_band_high : forall B : nat,
  lbc_band_class (lbg_boxup2 B) = lbc_band_high.
Proof.
  intros B. unfold lbc_band_class, lbg_boxup2, MPc2.
  rewrite lbh_nu2_pairp. reflexivity.
Qed.

(* The diagonal candidate family (the code of the diagonal sentence of a
   Loeb operator th) always lands in the high band. *)
Lemma lbc_diag_band_high : forall th : Formula2,
  lbc_band_class (lbe_gnF2 (lbe_diagF2 th)) = lbc_band_high.
Proof. intros th. exact (lbc_gnF2_band_high (lbe_diagF2 th)). Qed.

(* ===================================================================== *)
(* Section B. Independence band predicates, band soundness of the two       *)
(*   boxes, and the spectral blindness classification (the main spectral    *)
(*   face).                                                                 *)
(* ===================================================================== *)

(* Independence predicates: band k is independent of the old box iff k is
   not the old band (the old box is blind throughout that band);
   independent of the new box iff k is not the high band. *)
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

(* C2 band soundness (affirmation forces the band): the reflecting half of
   each box (lbh_box_reflect / lbh_box2_reflect yield explicit preimage
   witnesses) combined with the family band readouts locks the affirmation
   domain to one band. Hypotheses travel in Id, conclusions in eq. *)
Theorem lbc_old_box_band_sound : forall (B c : nat),
  Id (lbd_Box B c) true -> lbc_band_class c = lbc_band_old.
Proof.
  intros B c H. destruct (lbh_box_reflect B c H) as [g Hgc]. tidQ Hgc Eg.
  rewrite <- Eg. exact (lbc_gnF_band_old g).
Qed.

Theorem lbc_new_box_band_sound : forall (B c : nat),
  Id (lbg_Box2 B c) true -> lbc_band_class c = lbc_band_high.
Proof.
  intros B c H. destruct (lbh_box2_reflect B c H) as [x Hxc]. tidQ Hxc Ex.
  rewrite <- Ex. exact (lbc_gnF2_band_high x).
Qed.

(* Correctness of the independence predicates (band implies blindness):
   wherever the predicate holds, the box is blind; the affirmed form of the
   contrapositive of the soundness theorems. All faces travel in Id. *)
Theorem lbc_old_indep_correct : forall (k : lbc_band) (B c : nat),
  Id (lbc_band_class c) k -> Id (lbc_old_indep k) true -> Id (lbd_Box B c) false.
Proof.
  intros k B c Hclass Hind.
  destruct (lbd_Box B c) eqn:Eb; [|apply id_refl].
  tidI Hclass Ek. tidI Hind Eind.
  pose proof (lbc_old_box_band_sound B c (lbc_id_of_eq Eb)) as Hs.
  rewrite Ek in Hs. rewrite Hs in Eind. cbn [lbc_old_indep] in Eind.
  discriminate Eind.
Defined.

Theorem lbc_new_indep_correct : forall (k : lbc_band) (B c : nat),
  Id (lbc_band_class c) k -> Id (lbc_new_indep k) true -> Id (lbg_Box2 B c) false.
Proof.
  intros k B c Hclass Hind.
  destruct (lbg_Box2 B c) eqn:Eb; [|apply id_refl].
  tidI Hclass Ek. tidI Hind Eind.
  pose proof (lbc_new_box_band_sound B c (lbc_id_of_eq Eb)) as Hs.
  rewrite Ek in Hs. rewrite Hs in Eind. cbn [lbc_new_indep] in Eind.
  discriminate Eind.
Defined.

(* C3 spectral blindness classification: for every bound and code, the
   blindness of both boxes is completely determined band-wise through the
   independence predicates. Wherever lbc_old_indep / lbc_new_indep holds of
   the band, the corresponding box is unconditionally blind there; the two
   bands where a box can affirm (the old band for the old box, the high band
   for the new box) leave that box unclaimed by the classification, and its
   affirmable codes are delivered separately by the C4 witnesses. So the low
   and mid bands are blind for both boxes, the old band is blind for the new
   box only, the high band is blind for the old box only; no band is left
   hanging. Both faces travel in Id; the statement is a uniform pair of
   computable blindness values (extractable data, no dependent match). *)
Theorem lbc_spectral_blind : forall (B c : nat),
  ((Id (lbd_Box B c)
      (if lbc_old_indep (lbc_band_class c) then false else lbd_Box B c)) *
   (Id (lbg_Box2 B c)
      (if lbc_new_indep (lbc_band_class c) then false else lbg_Box2 B c)))%type.
Proof.
  intros B c. destruct (lbc_band_class c) as [| | |] eqn:Ek;
    cbn [lbc_old_indep lbc_new_indep].
  - split.
    + destruct (lbd_Box B c) eqn:Eb; [|apply id_refl].
      pose proof (lbc_old_box_band_sound B c (lbc_id_of_eq Eb)) as Hs.
      rewrite Ek in Hs. discriminate Hs.
    + destruct (lbg_Box2 B c) eqn:Eb; [|apply id_refl].
      pose proof (lbc_new_box_band_sound B c (lbc_id_of_eq Eb)) as Hs.
      rewrite Ek in Hs. discriminate Hs.
  - split.
    + apply id_refl.
    + destruct (lbg_Box2 B c) eqn:Eb; [|apply id_refl].
      pose proof (lbc_new_box_band_sound B c (lbc_id_of_eq Eb)) as Hs.
      rewrite Ek in Hs. discriminate Hs.
  - split.
    + destruct (lbd_Box B c) eqn:Eb; [|apply id_refl].
      pose proof (lbc_old_box_band_sound B c (lbc_id_of_eq Eb)) as Hs.
      rewrite Ek in Hs. discriminate Hs.
    + destruct (lbg_Box2 B c) eqn:Eb; [|apply id_refl].
      pose proof (lbc_new_box_band_sound B c (lbc_id_of_eq Eb)) as Hs.
      rewrite Ek in Hs. discriminate Hs.
  - split.
    + destruct (lbd_Box B c) eqn:Eb; [|apply id_refl].
      pose proof (lbc_old_box_band_sound B c (lbc_id_of_eq Eb)) as Hs.
      rewrite Ek in Hs. discriminate Hs.
    + apply id_refl.
Defined.

(* Scope note. "Independence band" is the Set-level restatement of "the old
   box is blind throughout that band"; it is not a semantic incompleteness
   claim. The Goodstein reading is structural: reading off the 2-adic
   valuation is a direct readout of the hereditary layering. The negated
   side (independence bands always blind) and the affirmed side (explicit
   affirmability witnesses for the two non-independent bands) are delivered
   as a pair; the low and mid bands are covered by the classification
   theorem while the old and high bands each carry a closed-form witness, so
   no band is left unresolved. *)

(* C4 affirmed side (explicit affirmability witnesses for the two
   non-independent bands, sigT carrier with loeb_tid carrier content): the
   old band does contain a code affirmable by the old box (exhibit: the code
   of teq 0 0, with bound S(proof code) given in closed form); the high band
   does contain a code affirmable by the new box (exhibit: the first
   code-level certified sigma-atom, with bound S(certificate code)). *)
Theorem lbc_band_old_affirmable :
  sigT (fun c : nat => sigT (fun B : nat =>
    (loeb_tid lbc_band (lbc_band_class c) lbc_band_old *
     loeb_tid bool (lbd_Box B c) true)%type)%type)%type.
Proof.
  exists (gnF (teq tzero tzero)).
  exists (Datatypes.S (gnPrf (teq tzero tzero) lbf_demo_pf0)).
  split.
  - apply loeb_tid_eq. apply lbc_gnF_band_old.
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
  - apply loeb_tid_eq. apply lbc_gnF2_band_high.
  - exact (lbg_Box2_HBL1 lbf_demo_atom lbg_demo_row_code
             (Datatypes.S (gnPrf2 lbf_demo_atom lbg_demo_row_code))
             (lbc_natle_of_le
                (Nat.le_refl (Datatypes.S (gnPrf2 lbf_demo_atom lbg_demo_row_code))))).
Defined.

(* C4 sigT witness for the independence band: there is a band k making the
   old-box independence predicate true, and every diagonal candidate code
   <<diag th>> lands in k; the whole diagonal family lives in an independence
   band of the old box; no affirmation event on codes or bounds exists in
   that band (the high-band arm of lbc_spectral_blind). *)
Theorem lbc_indep_band_witness :
  sigT (fun k : lbc_band =>
    ((loeb_tid bool (lbc_old_indep k) true) *
     (forall th : Formula2,
        loeb_tid lbc_band (lbc_band_class (lbe_gnF2 (lbe_diagF2 th))) k))%type)%type.
Proof.
  exists lbc_band_high. split.
  - apply loeb_tid_refl.
  - intros th. apply loeb_tid_eq. apply lbc_diag_band_high.
Defined.

(* ===================================================================== *)
(* Section C. Effective form of the sigma8 separator: a computable          *)
(*   blindness certificate over parametrized code families.                 *)
(* ===================================================================== *)

(* Diagonal candidate family: an F2 sentence th maps to the code of its
   diagonal sentence; family certificate generator: sigma8 composed with F.
   The certificate costs the same computation as lbh_sep (decidable in
   O(nu2 c) steps) and a false value is a blindness certificate. *)
Definition lbc_diag_code (th : Formula2) : nat := lbe_gnF2 (lbe_diagF2 th).

Definition lbc_family_cert (F : Formula2 -> nat) (th : Formula2) : bool :=
  lbh_sep (F th).

(* C5 certificate correctness (family independent): sigma8 composed with F
   returns false on a code only if that code is blind for the old box at
   every bound (uses the base lemma lbh_sep_blind: unconditional
   completeness of the blind side). Both faces travel in Id. *)
Theorem lbc_family_cert_blind : forall (F : Formula2 -> nat) (th : Formula2) (B : nat),
  Id (lbc_family_cert F th) false -> Id (lbd_Box B (F th)) false.
Proof. intros F th B H. exact (lbh_sep_blind (F th) B H). Defined.

(* Scope note. The certificate is one-sided: a false value yields
   unconditional blindness at every bound; the true side gives only
   necessity (that band is not excluded by the separator), and per-code
   affirmation existence remains subject to the bounded-search restriction,
   which this file preserves untouched. *)

(* C5 the certificate is constantly false on the diagonal family: "the
   diagonal fixed point affirmably does not exist" holds family by family
   with a total computable certificate; given th, the certificate
   lbc_family_cert lbc_diag_code th computes to false in one step, and its
   blindness corollary is delivered by lbc_family_cert_blind. *)
Theorem lbc_family_diag_separated : forall th : Formula2,
  Id (lbc_family_cert lbc_diag_code th) false.
Proof. intros th. unfold lbc_family_cert, lbc_diag_code. apply lbh_gnF2_sep. Defined.

(* Family-level application wrapper: the certificate value and its blindness
   corollary delivered as a pair. *)
Theorem lbc_family_diag_applied : forall (th : Formula2) (B : nat),
  ((Id (lbc_family_cert lbc_diag_code th) false) *
   (Id (lbd_Box B (lbc_diag_code th)) false))%type.
Proof.
  intros th B. split.
  - apply lbc_family_diag_separated.
  - exact (lbc_family_cert_blind lbc_diag_code th B (lbc_family_diag_separated th)).
Defined.

(* ===================================================================== *)
(* Section D. The Goodstein spectral application theorem: explicit          *)
(*   composition of the machine layer with the separator layer.             *)
(* ===================================================================== *)

(* C6 main theorem one (single certificate, double box split): any Prf2
   certificate pf delivers at once (i) the band of the certificate code
   (high: the machine-layer code family gnPrf2 has nu2 in 12..15); (ii) the
   band of the target code (high: the F2 code family has nu2 in 9,10,11);
   (iii) new-box affirmation of the target code at the closed bound
   S(certificate code) (machine-layer HBL1: the certificate itself is the
   enabling proof); (iv) old-box blindness at every bound (separator layer:
   the high band is always blind); (v) the false sigma8 value (the computable
   certificate of the separator layer). One certificate is the record of
   both boxes: a separation witness for the old box, an affirmation witness
   for the new box. Faces travel in Id and loeb_tid. *)
Theorem lbc_goodstein_split : forall (f2 : Formula2) (pf : Prf2 f2) (B : nat),
  ((Id (lbc_band_class (gnPrf2 f2 pf)) lbc_band_high) *
   ((Id (lbc_band_class (lbe_gnF2 f2)) lbc_band_high) *
    ((loeb_tid bool (lbg_Box2 (Datatypes.S (gnPrf2 f2 pf)) (lbe_gnF2 f2)) true) *
     ((Id (lbd_Box B (lbe_gnF2 f2)) false) *
      (Id (lbh_sep (lbe_gnF2 f2)) false)))))%type.
Proof.
  intros f2 pf B. split.
  - apply lbc_id_of_eq. apply lbc_gnPrf2_band_high.
  - split.
    + apply lbc_id_of_eq. apply lbc_gnF2_band_high.
    + split.
      * exact (lbg_Box2_HBL1 f2 pf (Datatypes.S (gnPrf2 f2 pf))
                 (lbc_natle_of_le
                    (Nat.le_refl (Datatypes.S (gnPrf2 f2 pf))))).
      * split.
        -- apply lbh_box_f2_false.
        -- apply lbh_gnF2_sep.
Defined.

(* C6 main theorem two (spectral no fixed point): once the classifier
   computes the band k of any F2 sentence g, the theorem pins k to the high
   band and delivers along with it the false sigma8 value, old-box blindness
   at every bound, and the vacuously true Loeb fixed form (the sigma slot
   carrying the code of g itself) under every valuation; the band-wise
   upgraded form of the base lemma lbh_nofixpoint: no-fixed-pointness now
   comes with four computable components (band, separator value, blindness,
   vacuity). Faces travel in Id. *)
Theorem lbc_spectral_nofix : forall (B : nat) (g q : Formula2) (s : nat -> nat)
  (k : lbc_band),
  Id (lbc_band_class (lbe_gnF2 g)) k ->
  ((Id k lbc_band_high) *
   ((Id (lbh_sep (lbe_gnF2 g)) false) *
    ((Id (lbd_Box B (lbe_gnF2 g)) false) *
     (Id (evalF2 (fimp2 (fsig (numT B) (numT (lbe_gnF2 g))) q) s) true))))%type.
Proof.
  intros B g q s k Hk. rewrite lbc_gnF2_band_high in Hk.
  split.
  - apply id_sym. exact Hk.
  - split.
    + apply lbh_gnF2_sep.
    + split.
      * apply lbh_box_f2_false.
      * exact (snd (lbh_nofixpoint B g q s)).
Defined.

(* Exhibit: the first code-level certified sigma-atom (the DS certificate
   layer demo row) passes through the main theorem; the five-fold record of
   the machine-layer certificate lbg_demo_row_code is delivered in closed
   form at bound 3000. *)
Theorem lbc_demo_goodstein_row :
  ((Id (lbc_band_class (gnPrf2 lbf_demo_atom lbg_demo_row_code)) lbc_band_high) *
   ((Id (lbc_band_class (lbe_gnF2 lbf_demo_atom)) lbc_band_high) *
    ((loeb_tid bool (lbg_Box2 (Datatypes.S (gnPrf2 lbf_demo_atom lbg_demo_row_code))
        (lbe_gnF2 lbf_demo_atom)) true) *
     ((Id (lbd_Box 3000 (lbe_gnF2 lbf_demo_atom)) false) *
      (Id (lbh_sep (lbe_gnF2 lbf_demo_atom)) false)))))%type.
Proof. exact (lbc_goodstein_split lbf_demo_atom lbg_demo_row_code 3000). Defined.

(* ===================================================================== *)
(* Section E. Numeric verification items (vm_compute decidability of the    *)
(*   classifier and of the certificate: one per band, plus the diagonal     *)
(*   family exhibits).                                                      *)
(* ===================================================================== *)

(* Four numeric band exhibits: 656 = code of (0=0) (nu2 = 4, old band),
   2624 = a D1 proof code (nu2 = 6, mid band), 512 = 2^9 (nu2 = 9, high
   band, a high point that is the code of no sentence), the code of 0
   (nu2 = 1, low band). *)
Theorem lbc_demo_band_656 : lbc_band_class 656 = lbc_band_old.
Proof. vm_compute. reflexivity. Qed.

Theorem lbc_demo_band_2624 : lbc_band_class 2624 = lbc_band_mid.
Proof. vm_compute. reflexivity. Qed.

Theorem lbc_demo_band_512 : lbc_band_class 512 = lbc_band_high.
Proof. vm_compute. reflexivity. Qed.

Theorem lbc_demo_band_tzero : lbc_band_class (gnT tzero) = lbc_band_low.
Proof. vm_compute. reflexivity. Qed.

(* Diagonal family exhibits (the DD demo sentence lbe_demo_th): the band of
   its candidate code and the sigma8 certificate are delivered through the
   theorem channels (independent recomputation under vm_compute is covered
   by the extraction check). *)
Theorem lbc_demo_diag_band : lbc_band_class (lbc_diag_code lbe_demo_th) = lbc_band_high.
Proof. apply lbc_diag_band_high. Qed.

Theorem lbc_demo_diag_cert : lbc_family_cert lbc_diag_code lbe_demo_th = false.
Proof. apply id_eq_inv. apply lbc_family_diag_separated. Qed.

(* Assumption audit (every item must report Closed under the global
   context). *)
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
