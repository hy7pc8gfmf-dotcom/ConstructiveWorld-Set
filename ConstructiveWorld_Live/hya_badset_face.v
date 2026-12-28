(* Mission. hya_badset_face module (Zeng-side pi-normality batch SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library; local modules: C0_DigitStream C0_EquidistNormal
     C0_SetOrderQ PArith pn3_bailey_crandall.
   References. pi-normality packs of record, batch SETCI-RSI-MINT2-PI-ZENG;
     provenance: the Zeng-side pack directory of that batch.
   Constructivity. scan-clean: admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Mission.        The bad-set face for the Bailey-Crandall orbit chain.     *)
(*                 Three pieces: (1) E_delta as a delta-grid subfamily with  *)
(*                 decidable interval membership (in_band via Qle_bool, the  *)
(*                 Qdec face) and the Set-carried membership witness face    *)
(*                 EdeltaHit; (2) a Section carrying the clear-family        *)
(*                 Hypothesis and the induced orbit-avoidance statement      *)
(*                 face; (3) the interface table pairing the bad-set face    *)
(*                 with the bridge-chain track_face signature of record.     *)
(* Honest anchor.  Pi normality is NOT proven here or anywhere in this       *)
(*                 layer: the clear-family Hypothesis is a premise carrier   *)
(*                 (the registered Section-Hypothesis exception of           *)
(*                 the zero discipline), the orbit-avoidance conclusion is   *)
(*                 conditional on it, and the concrete hit family is a       *)
(*                 open-problem-layer object ([open-problem] label carried at    *)
(*                 its definition site). No theorem below asserts normality  *)
(*                 of any concrete constant; the only normality conclusion   *)
(*                 is the bridge of record applied verbatim.                 *)
(* Decidability scope. Interval membership is decidable per index (Qdec:     *)
(*                 bool computation over Qle_bool, no excluded middle). The  *)
(*                 family-wide witness face EdeltaHit quantifies over an    *)
(*                 unbounded index range; it is carried as a Set statement,  *)
(*                 not auto-decided, and this scope limit is recorded here.  *)
(* Dependencies.   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith, List), *)
(*                 C0_SetOrderQ, C0_DigitStream, C0_EquidistNormal,          *)
(*                 pn3_bailey_crandall.                                      *)
(* References.     Bailey-Crandall, Experimental Math. 10, 191-206 (bad set  *)
(*                 language around Hypothesis A). Bridge of record:          *)
(*                 pn3_bailey_crandall.v:598-607                             *)
(*                 (hypothesisA_bbp_pi__normal16), 213-218 (track_face),     *)
(*                 156-167 (HypothesisA record). Orbit face:                 *)
(*                 pn3_bailey_crandall.v:52-54 (bc_orbit).                   *)
(* Constructivity. Zero assumption imports, zero Prop statements or fields,  *)
(*                 Set-carried faces (BoolEq/QleS/QltS/QeqS/NleS), the       *)
(*                 Section premise carrier Hypothesis as the sole registered *)
(*                 exception, all proofs Defined.                            *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes -q        *)
(*                 -Q <ConstructiveWorld_Live root> "" -Q . ""               *)
(*                 hya_badset_face.v                                         *)
(* Role.           consumer of the bridge of record (pn3_bailey_crandall);   *)
(*                 this face adds no bridge content of its own.              *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith List.
Require Import C0_SetOrderQ C0_DigitStream C0_EquidistNormal pn3_bailey_crandall.

Open Scope Q_scope.

(* -- *)
(* 1. The E_delta grid face: decidable interval membership (Qdec face) and   *)
(*    the Set-carried membership witness face                                *)
(* -- *)

(* Interval membership in the half-open band [lo, hi): decidable by          *)
(* Qle_bool computation: x in [lo, hi) iff lo <= x and not (hi <= x).        *)
Definition in_band (lo hi x : Q) : bool :=
  andb (Qle_bool lo x) (negb (Qle_bool hi x)).

(* The decision face for band membership (Qdec: every question is decided,  *)
(* only bool computation, no excluded middle over infinite structure).      *)
Definition in_band_dec (lo hi x : Q) :
  sum (BoolEq (in_band lo hi x) true) (BoolEq (in_band lo hi x) false) :=
  BoolEq_dec (in_band lo hi x).

(* The delta-grid cell indexed by k: [k * delta, k * delta + delta).        *)
Definition grid_lo (delta : Q) (k : N) : Q := inject_Z (Z.of_N k) * delta.
Definition grid_hi (delta : Q) (k : N) : Q := inject_Z (Z.of_N k) * delta + delta.

(* A delta-grid subfamily: a positivity premise on delta plus a decidable   *)
(* index selector hit : N -> bool. The selected cells form the bad set.     *)
Record GridFam (delta : Q) : Set := mkGridFam {
  gf_pos : QltS 0 delta;
  gf_hit : N -> bool
}.

(* Membership of a point in the selected cell k: the in_band face at the    *)
(* grid endpoints, decidable per index.                                     *)
Definition in_Edelta_at (delta : Q) (k : N) (x : Q) : bool :=
  in_band (grid_lo delta k) (grid_hi delta k) x.

(* The family-wide membership witness face: x carries an E_delta witness    *)
(* when some selected grid cell contains it. Set-carried (sigma over N);    *)
(* the unbounded index range keeps this a statement, not a decision.        *)
Record EdeltaHit (delta : Q) (F : GridFam delta) (x : Q) : Set := mkEdeltaHit {
  edh_k   : N;
  edh_hit : BoolEq (gf_hit delta F edh_k) true;
  edh_in  : BoolEq (in_Edelta_at delta edh_k x) true
}.

(* The Qdec face over the family cells: for every index and every point,    *)
(* membership in that cell is decided. This is the decidable predicate      *)
(* face of E_delta; the witness face above stays a statement.               *)
Definition EdeltaQdec (delta : Q) (F : GridFam delta) : Set :=
  forall (k : N) (x : Q),
    sum (BoolEq (in_Edelta_at delta k x) true) (BoolEq (in_Edelta_at delta k x) false).

Lemma EdeltaQdec_of : forall (delta : Q) (F : GridFam delta), EdeltaQdec delta F.
Proof.
  intros delta F k x. exact (BoolEq_dec (in_Edelta_at delta k x)).
Defined.

(* -- *)
(* 2. Section: the clear-family Hypothesis and the orbit-avoidance face      *)
(*    The Hypothesis below is the registered premise-carrier exception:      *)
(*    after End it generalizes into an explicit argument, so every lemma     *)
(*    downstream stays closed under the global context. [open-problem-layer]   *)
(*    The premise (orbit never falls into the bad family) is the Diophantine *)
(*    core of the formalization program (SHARED-BRIEF section 4); it is      *)
(*    carried, not discharged, by this module.                               *)
(* -- *)

Section BadsetAvoid.

Variable b : N.
Variable x0 : Q.
Variable r : N -> Q.
Variable delta : Q.
Variable F : GridFam delta.

(* Hypothesis (premise carrier, the clear family): every selected cell of   *)
(* the delta grid is disjoint from every point of the orbit.                *)
Hypothesis Hclear :
  forall (k : N) (n : N),
    BoolEq (gf_hit delta F k) true ->
    BoolEq (in_Edelta_at delta k (bc_orbit b x0 r n)) false.

(* The orbit-avoidance statement face: no orbit point carries an E_delta    *)
(* witness. Consuming a witness yields the empty set.                       *)
Definition OrbitAvoidsEdelta : Set :=
  forall (n : N), EdeltaHit delta F (bc_orbit b x0 r n) -> Empty_set.

Lemma clear_family__orbit_avoids : OrbitAvoidsEdelta.
Proof.
  intros n H.
  destruct H as [k Hhit Hin].
  exact (BoolEq_true_false_empty
           (BoolEq_trans _ _ _ (BoolEq_sym _ _ Hin) (Hclear k n Hhit))).
Defined.

End BadsetAvoid.

(* -- *)
(* 3. A concrete family instance (sample scale 1/4, hit cell k = 0).         *)
(*    [open-problem-layer] This fixes no orbit: it only shows the E_delta      *)
(*    face is inhabited at the sample scale; the instance is an existence   *)
(*    witness for the face alone.                                           *)
(* -- *)

Definition sample_delta : Q := (1 # 4).

Lemma sample_pos : QltS 0%Q sample_delta.
Proof.
  unfold sample_delta. vm_compute. exact (booleq_refl true).
Defined.

(* [open-problem] The single-cell hit family below is a shape witness for the *)
(* bad-set face. No claim is made that any constant of interest selects it. *)
Definition sample_fam : GridFam sample_delta :=
  mkGridFam sample_delta sample_pos (fun k => N.eqb k 0%N).

(* -- *)
(* 4. The interface table against the bridge chain of record                 *)
(*    pn3_bailey_crandall.v:598-607 (hypothesisA_bbp_pi__normal16) consumes  *)
(*    HypothesisA b x0 r plus track_face b x W (bc_orbit b x0 r) and yields  *)
(*    IsNormal_base16. The bad-set face accompanies that bridge: the table   *)
(*    below states the joint face so the avoidance leg and the track leg     *)
(*    can be carried and consumed together. Nothing here discharges either   *)
(*    leg for a concrete constant.                                           *)
(* -- *)

Record BadsetTrackTable (b : N) (x0 : Q) (r : N -> Q) (delta : Q) (F : GridFam delta)
                        (x : QReal) (W : NonBadicWitness b x) : Set := mkBadsetTrackTable {
  btt_avoids : OrbitAvoidsEdelta b x0 r delta F;
  btt_track  : track_face b x W (bc_orbit b x0 r)
}.

Theorem badset_track_table_of :
  forall (b : N) (x0 : Q) (r : N -> Q) (delta : Q) (F : GridFam delta)
         (x : QReal) (W : NonBadicWitness b x),
    (forall (k : N) (n : N),
       BoolEq (gf_hit delta F k) true ->
       BoolEq (in_Edelta_at delta k (bc_orbit b x0 r n)) false) ->
    track_face b x W (bc_orbit b x0 r) ->
    BadsetTrackTable b x0 r delta F x W.
Proof.
  intros b x0 r delta F x W Hclear Htr.
  exact (mkBadsetTrackTable b x0 r delta F x W
           (clear_family__orbit_avoids b x0 r delta F Hclear) Htr).
Defined.

(* Conditional normality through the bridge of record: HypothesisA plus     *)
(* the track leg of the table yield IsNormal_base16. The avoidance leg is   *)
(* not consumed by the bridge; it is carried in the table as the            *)
(* Diophantine core premise of the formalization program.                   *)
Theorem badset_coupled_normal16 :
  forall (pi : QReal) (Wpi : NonBadicWitness 16%N pi) (x0 : Q) (r : N -> Q)
         (delta : Q) (F : GridFam delta)
         (HA : HypothesisA 16%N x0 r)
         (T : BadsetTrackTable 16%N x0 r delta F pi Wpi),
    IsNormal_base16 pi Wpi.
Proof.
  intros pi Wpi x0 r delta F HA T.
  exact (hypothesisA_bbp_pi__normal16 pi Wpi x0 r HA
           (btt_track 16%N x0 r delta F pi Wpi T)).
Defined.

Print Assumptions EdeltaQdec_of.
Print Assumptions clear_family__orbit_avoids.
Print Assumptions badset_track_table_of.
Print Assumptions badset_coupled_normal16.
