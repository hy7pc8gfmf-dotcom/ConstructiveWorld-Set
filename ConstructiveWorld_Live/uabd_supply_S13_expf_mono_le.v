(* ========================================================================= *)
(* Module   : uabd_supply_S13_expf_mono_le                                  *)
(* Mission. The non-strict monotonicity face of the BoundedSoftmax-style   *)
(*            exponential slot expf: for any enhanced real interface RI,    *)
(*            the named witness c1_expf RI := fun x => exp_neg (opp x)      *)
(*            (the increasing exponential) satisfies a <= b -> expf a <=    *)
(*            expf b on the weak-order face.                                *)
(* Dependencies. S01_BaseRing (RealInterfaceEnhanced, opp_le_compat,       *)
(*            exp_neg_le_decr, RI_base); abl_c1_lohi (c1_expf witness).     *)
(* References. S13_NLiveAudit BoundedSoftmax slot expf_mono_le (forall a b, *)
(*            le a b -> le (expf a) (expf b) at expf := c1_expf applied);   *)
(*            abl_c1_lohi c1_expf_mono_lt (the strict dual, assembled from  *)
(*            opp_lt_compat + exp_neg_decr); this theorem completes the     *)
(*            weak-order dual with the le-flavored class fields.            *)
(* Constructivity. Conclusion face Set-carried end to end (le : R -> R ->   *)
(*            Set from RealInterface; zero Prop statements, zero axioms,    *)
(*            zero classical logic). The proof composes two contravariant   *)
(*            class fields, opp_le_compat then exp_neg_le_decr, both plain  *)
(*            interface data; no Qed is used anywhere, the single theorem   *)
(*            is closed transparent with Defined so the Set conclusion      *)
(*            stays extractable.                                            *)
(* Build. coqc -native-compiler no -q -Q <tree root> ""                     *)
(*            uabd_supply_S13_expf_mono_le.v (single shot, this directory   *)
(*            as workdir).                                                  *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import abl_c1_lohi.

Existing Instance RI_base.

Theorem uabd_supply_S13_expf_mono_le :
  forall (RI : RealInterfaceEnhanced) (a b : R),
    le a b -> le (c1_expf RI a) (c1_expf RI b).
Proof.
  intros RI a b H.
  (* a <= b flips once under negation into -b <= -a (opp_le_compat),
     then the decreasing exponential flips it back into
     exp_neg(-a) <= exp_neg(-b) (exp_neg_le_decr); two contravariances
     compose to the covariant map c1_expf. *)
  exact (exp_neg_le_decr (opp b) (opp a) (opp_le_compat a b H)).
Defined.

(* Assumption audit. *)
Print Assumptions uabd_supply_S13_expf_mono_le.
