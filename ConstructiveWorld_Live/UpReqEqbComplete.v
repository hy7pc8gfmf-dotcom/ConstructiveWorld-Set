(* ========================================================================= *)
(* Module   : UpReqEqbComplete                                              *)
(* Mission.  Generic base of the approximate-decider completeness           *)
(*           separation: over any Set carrier A with a bool decider eqb     *)
(*           and a nat size measure, the completeness direction (true       *)
(*           verdict implies Id-equality) is refuted by any pointwise gap   *)
(*           pair (true verdict plus a NotT identity certificate); the      *)
(*           strongest form is the separation package, built once           *)
(*           generically and instantiated on the two library carriers,      *)
(*           each consuming its landed instance theorem verbatim.           *)
(* Dependencies. DTPT (Id/NatLe faces and bridges), DTPT_Truth (Evidence,   *)
(*           ev_eqb, ev_size, ev_size_pos, ev_eqb_leibniz_gap),             *)
(*           DTPT_DigTheory (dig_inj_dQ, dig_inj_dPair), DTPT_Bridge_Dig    *)
(*           (dig_dec, dig_dec_size, dig_dec_not_eq_witness); Stdlib        *)
(*           QArith.QArith, Bool, Arith.                                    *)
(* References. Upstream ConstructiveWorld-Main UpReqEqbComplete.v (names    *)
(*           kept); DTPT.v section 0 Id/NatLe twin block.                   *)
(* Constructivity. All statement faces are Set-carried: equalities on the   *)
(*           Set-valued Id family, boundedness on NatLe, refutation on      *)
(*           NotT := Id-face -> Empty_set, conjunctions on AndT := prod;    *)
(*           witness units are sigT over Set-valued predicates only, zero   *)
(*           Prop in any Set carrier. Upstream Prop faces (eq, not-equal,   *)
(*           conjunction, False) are recast to Id/NotT/AndT/Empty_set faces *)
(*           mirroring the two landed instance theorems; recast declared.   *)
(*           Prop reasoning stays inside proof bodies only; zero axioms,    *)
(*           zero admits, no classical logic; all close in Defined (no      *)
(*           pure-Prop statement face remains, hence zero Qed).             *)
(* Build.    rocq c -native-compiler no -q -Q <Set Live world root> ""      *)
(*           UpReqEqbComplete.v; extraction unit eqc_gap_ext.ml emitted.    *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import Bool Arith.
Require DTPT.
Require DTPT_DigTheory.
Require DTPT_Truth.
Require Import DTPT_Bridge_Dig.
Import DTPT.DTPT.
Import DTPT_DigTheory.DTPT_DigTheory.
Import DTPT_Truth.DTPT_Truth.
Open Scope Q_scope.

(* Local Set-face symmetry and transitivity bridges for the Id family,      *)
(* composed from the landed DTPT bridges; the Prop equality faces appear    *)
(* inside the proof bodies only.                                            *)
Lemma eqc_id_sym : forall (A : Set) (x y : A), Id x y -> Id y x.
Proof.
  intros A x y H. apply eq_imp_id.
  exact (eq_sym (id_eq_SI A x y H)).
Defined.

Lemma eqc_id_trans : forall (A : Set) (x y z : A), Id x y -> Id y z -> Id x z.
Proof.
  intros A x y z H1 H2. apply eq_imp_id.
  exact (eq_trans (id_eq_SI A x y H1) (id_eq_SI A y z H2)).
Defined.

(* Section EqbComplete: the carrier A, the decider eqb and the size         *)
(* measure size are explicit section parameters; every premise travels      *)
(* through theorem binders, zero Hypothesis positions.                      *)
Section EqbComplete.

Variable A : Set.
Variable eqb : A -> A -> bool.
Variable size : A -> nat.

(* Base 1 (completeness closes the gap gate): if the decider is complete    *)
(* (true verdict implies Id-equality), then any pointwise gap pair is       *)
(* absurd.                                                                  *)
Theorem eqc_complete_closes_gap :
  (forall a b : A, Id (eqb a b) true -> Id a b) ->
  forall p q : A, Id (eqb p q) true -> NotT (Id p q) -> Empty_set.
Proof.
  intros Hcom p q Hp Hne. exact (Hne (Hcom p q Hp)).
Defined.

(* Base 2 (a gap pair breaks completeness): the constructive counterexample *)
(* half, dual to Base 1.                                                    *)
Theorem eqc_gap_breaks_complete :
  forall p q : A, Id (eqb p q) true -> NotT (Id p q) ->
  NotT (forall a b : A, Id (eqb a b) true -> Id a b).
Proof.
  intros p q Hp Hne Hcom. exact (Hne (Hcom p q Hp)).
Defined.

(* Base 3 (separation package): gap certificates imply the conjunctive      *)
(* separation form, ready for instance forwarding.                          *)
Theorem eqc_separation_conj :
  forall p q : A, Id (eqb p q) true -> NotT (Id p q) ->
  AndT (AndT (Id (eqb p q) true) (NotT (Id p q)))
       (NotT (forall a b : A, Id (eqb a b) true -> Id a b)).
Proof.
  intros p q Hp Hne. split.
  - split; [ exact Hp | exact Hne ].
  - exact (eqc_gap_breaks_complete p q Hp Hne).
Defined.

(* Base 4 (bridge size conservation): with the measure preserved across a   *)
(* bridge, equal sizes recombine into equal bridged sizes.                  *)
Theorem eqc_gap_bridge_size :
  forall (B : Set) (f : A -> B) (g : B -> nat),
    (forall a : A, Id (size a) (g (f a))) ->
    forall p q : A, Id (eqb p q) true -> Id (size p) (size q) ->
    Id (g (f p)) (g (f q)).
Proof.
  intros B f g Hpres p q Hp Hsz.
  exact (eqc_id_trans nat (g (f p)) (size p) (g (f q))
           (eqc_id_sym nat (size p) (g (f p)) (Hpres p))
           (eqc_id_trans nat (size p) (size q) (g (f q)) Hsz (Hpres q))).
Defined.

(* Base 5 (gated bridge form): when every size is at least one, the gap     *)
(* pair crosses the conserving bridge with the gate open on both sides.     *)
Theorem eqc_gap_bridge_gate :
  forall (B : Set) (f : A -> B) (g : B -> nat),
    (forall a : A, Id (size a) (g (f a))) ->
    (forall a : A, NatLe (Datatypes.S Datatypes.O) (size a)) ->
    forall p q : A, Id (eqb p q) true -> Id (size p) (size q) ->
    AndT (NatLe (Datatypes.S Datatypes.O) (g (f p)))
         (Id (g (f p)) (g (f q))).
Proof.
  intros B f g Hpres Hgate p q Hp Hsz. split.
  - apply NatLe_lift.
    rewrite <- (id_eq_SI nat (size p) (g (f p)) (Hpres p)).
    exact (NatLe_drop (Datatypes.S Datatypes.O) (size p) (Hgate p)).
  - exact (eqc_id_trans nat (g (f p)) (size p) (g (f q))
             (eqc_id_sym nat (size p) (g (f p)) (Hpres p))
             (eqc_id_trans nat (size p) (size q) (g (f q)) Hsz (Hpres q))).
Defined.

(* Base 6 (Set-layer gap witness unit): the gap pair with its bool verdict  *)
(* as an explicit sigT data package; the identity refutation rides along    *)
(* as the Set-valued NotT face.                                             *)
Definition eqc_gap_set (p q : A) (Hp : Id (eqb p q) true) (Hne : NotT (Id p q)) :
  {r : prod (prod A A) bool &
     AndT (Id (snd r) true) (NotT (Id (fst (fst r)) (snd (fst r))))} :=
  existT _ (pair (pair p q) (eqb p q)) (pair Hp Hne).

(* Base 7 (Set-layer size witness unit): the shared size value as an        *)
(* explicit sigT data package.                                              *)
Definition eqc_gap_size_set (p q : A) (Hsz : Id (size p) (size q)) :
  {n : nat & AndT (Id (size p) n) (Id (size q) n)} :=
  existT _ (size p) (pair id_refl (eqc_id_sym nat (size p) (size q) Hsz)).

End EqbComplete.

(* Instance A: the Evidence carrier with ev_eqb, consuming                  *)
(* ev_eqb_leibniz_gap of DTPT_Truth verbatim.                               *)

Theorem eqc_fwd_ev_gap :
  AndT (Id (ev_eqb (evNum (1#2)%Q) (evNum (2#4)%Q)) true)
       (NotT (Id (evNum (1#2)%Q) (evNum (2#4)%Q))).
Proof. exact ev_eqb_leibniz_gap. Defined.

Theorem eqc_fwd_ev_separation :
  NotT (forall a b : Evidence, Id (ev_eqb a b) true -> Id a b).
Proof.
  exact (eqc_gap_breaks_complete Evidence ev_eqb
           (evNum (1#2)%Q) (evNum (2#4)%Q)
           (fst ev_eqb_leibniz_gap) (snd ev_eqb_leibniz_gap)).
Defined.

Theorem eqc_fwd_ev_size_conserved :
  forall a b : Evidence, Id (ev_eqb a b) true -> Id (ev_size a) (ev_size b).
Proof.
  intros a. induction a as [q1 | l1 | a1 IH1 a2 IH2];
    intros [q2 | l2 | b1 b2] H; apply id_imp_eq in H; simpl in H;
    try discriminate H.
  - apply eq_imp_id. reflexivity.
  - apply eq_imp_id. reflexivity.
  - apply andb_true_iff in H. destruct H as [H1 H2].
    apply eq_imp_id. simpl.
    rewrite (id_eq_SI nat (ev_size a1) (ev_size b1) (IH1 b1 (eq_imp_id H1))),
            (id_eq_SI nat (ev_size a2) (ev_size b2) (IH2 b2 (eq_imp_id H2))).
    reflexivity.
Defined.

Lemma eqc_fwd_ev_nz :
  forall a : Evidence, NatLe (Datatypes.S Datatypes.O) (ev_size a).
Proof.
  intros a. apply NatLe_lift. exact (ev_size_pos a).
Defined.

Theorem eqc_fwd_ev_bridge :
  AndT (NatLe (Datatypes.S Datatypes.O) (ev_size (evNum (1#2)%Q)))
       (Id (ev_size (evNum (1#2)%Q)) (ev_size (evNum (2#4)%Q))).
Proof.
  exact (eqc_gap_bridge_gate Evidence ev_eqb ev_size
           Evidence (fun d : Evidence => d) ev_size
           (fun a : Evidence => id_refl) eqc_fwd_ev_nz
           (evNum (1#2)%Q) (evNum (2#4)%Q)
           (fst ev_eqb_leibniz_gap)
           (eqc_fwd_ev_size_conserved (evNum (1#2)%Q) (evNum (2#4)%Q)
                                      (fst ev_eqb_leibniz_gap))).
Defined.

Definition eqc_fwd_ev_gap_set :
  {r : prod (prod Evidence Evidence) bool &
     AndT (Id (snd r) true) (NotT (Id (fst (fst r)) (snd (fst r))))} :=
  eqc_gap_set Evidence ev_eqb (evNum (1#2)%Q) (evNum (2#4)%Q)
    (fst ev_eqb_leibniz_gap) (snd ev_eqb_leibniz_gap).

Definition eqc_fwd_ev_size_set :
  {n : nat & AndT (Id (ev_size (evNum (1#2)%Q)) n)
                  (Id (ev_size (evNum (2#4)%Q)) n)} :=
  eqc_gap_size_set Evidence ev_size (evNum (1#2)%Q) (evNum (2#4)%Q)
    (eqc_fwd_ev_size_conserved (evNum (1#2)%Q) (evNum (2#4)%Q)
                               (fst ev_eqb_leibniz_gap)).

(* Instance B: the Dig carrier with dig_dec, consuming                      *)
(* dig_dec_not_eq_witness of DTPT_Bridge_Dig verbatim.                      *)

Theorem eqc_fwd_dig_gap :
  prod (Id (dig_dec (dPair (dQ 0) (dQ 0)) (dPair (dQ 1) (dQ 0))) true)
       (prod (Id (dig_eqb (first_dig (dPair (dQ 0) (dQ 0)))
                          (first_dig (dPair (dQ 1) (dQ 0)))) false)
             (prod (Id (dig_tag (dPair (dQ 0) (dQ 0)))
                       (dig_tag (dPair (dQ 1) (dQ 0))))
                   (Id (dig_size (dPair (dQ 0) (dQ 0)))
                       (dig_size (dPair (dQ 1) (dQ 0)))))).
Proof. exact dig_dec_not_eq_witness. Defined.

(* The identity refutation of the Dig gap pair, read off the pair           *)
(* injectivity of DTPT_DigTheory.                                           *)
Lemma eqc_dig_ne_pair01 :
  NotT (Id (dPair (dQ 0) (dQ 0)) (dPair (dQ 1) (dQ 0))).
Proof.
  intros Hid.
  pose proof (id_eq_SI Dig (dPair (dQ 0) (dQ 0)) (dPair (dQ 1) (dQ 0)) Hid)
    as Ep.
  destruct (dig_inj_dPair (dQ 0) (dQ 0) (dQ 1) (dQ 0) Ep) as [Ex _].
  pose proof (dig_inj_dQ (0#1)%Q (1#1)%Q Ex) as Eq.
  injection Eq as Eqn.
  discriminate Eqn.
Defined.

Theorem eqc_fwd_dig_separation :
  NotT (forall a b : Dig, Id (dig_dec a b) true -> Id a b).
Proof.
  exact (eqc_gap_breaks_complete Dig dig_dec
           (dPair (dQ 0) (dQ 0)) (dPair (dQ 1) (dQ 0))
           (fst dig_dec_not_eq_witness) eqc_dig_ne_pair01).
Defined.

Theorem eqc_fwd_dig_bridge :
  Id (dig_size (dPair (dQ 0) (dQ 0))) (dig_size (dPair (dQ 1) (dQ 0))).
Proof.
  exact (eqc_gap_bridge_size Dig dig_dec dig_size
           Dig (fun d : Dig => d) dig_size
           (fun a : Dig => id_refl)
           (dPair (dQ 0) (dQ 0)) (dPair (dQ 1) (dQ 0))
           (fst dig_dec_not_eq_witness)
           (dig_dec_size (dPair (dQ 0) (dQ 0)) (dPair (dQ 1) (dQ 0))
                         (fst dig_dec_not_eq_witness))).
Defined.

Definition eqc_fwd_dig_gap_set :
  {r : prod (prod Dig Dig) bool &
     AndT (Id (snd r) true) (NotT (Id (fst (fst r)) (snd (fst r))))} :=
  eqc_gap_set Dig dig_dec (dPair (dQ 0) (dQ 0)) (dPair (dQ 1) (dQ 0))
    (fst dig_dec_not_eq_witness) eqc_dig_ne_pair01.

Definition eqc_fwd_dig_size_set :
  {n : nat & AndT (Id (dig_size (dPair (dQ 0) (dQ 0))) n)
                  (Id (dig_size (dPair (dQ 1) (dQ 0))) n)} :=
  eqc_gap_size_set Dig dig_size (dPair (dQ 0) (dQ 0)) (dPair (dQ 1) (dQ 0))
    (dig_dec_size (dPair (dQ 0) (dQ 0)) (dPair (dQ 1) (dQ 0))
                  (fst dig_dec_not_eq_witness)).

(* Extraction exit: the four Set-carried witness units.                    *)

Set Extraction Output Directory ".".
Extraction "eqc_gap_ext.ml" eqc_fwd_ev_gap_set eqc_fwd_ev_size_set
  eqc_fwd_dig_gap_set eqc_fwd_dig_size_set.

(* Assumption audit: one Print Assumptions per piece.                      *)

Print Assumptions eqc_id_sym.
Print Assumptions eqc_id_trans.
Print Assumptions eqc_complete_closes_gap.
Print Assumptions eqc_gap_breaks_complete.
Print Assumptions eqc_separation_conj.
Print Assumptions eqc_gap_bridge_size.
Print Assumptions eqc_gap_bridge_gate.
Print Assumptions eqc_gap_set.
Print Assumptions eqc_gap_size_set.
Print Assumptions eqc_fwd_ev_gap.
Print Assumptions eqc_fwd_ev_separation.
Print Assumptions eqc_fwd_ev_size_conserved.
Print Assumptions eqc_fwd_ev_nz.
Print Assumptions eqc_fwd_ev_bridge.
Print Assumptions eqc_fwd_ev_gap_set.
Print Assumptions eqc_fwd_ev_size_set.
Print Assumptions eqc_fwd_dig_gap.
Print Assumptions eqc_dig_ne_pair01.
Print Assumptions eqc_fwd_dig_separation.
Print Assumptions eqc_fwd_dig_bridge.
Print Assumptions eqc_fwd_dig_gap_set.
Print Assumptions eqc_fwd_dig_size_set.
