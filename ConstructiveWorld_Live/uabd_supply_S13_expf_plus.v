(* ========================================================================= *)
(* Mission. Additivity slot for the expf exponential interface of           *)
(*          BoundedSoftmax-type softmax blocks: for any enhanced real       *)
(*          interface RI, the named witness c1_expf RI := fun x =>          *)
(*          exp_neg (opp x) (the increasing exponential) is a homomorphism  *)
(*          from addition to multiplication on the Set-valued identity      *)
(*          face: expf (a + b) = (expf a) * (expf b), delivered as an Id    *)
(*          inductive over the interface carrier.                          *)
(* Dependencies. S01_BaseRing (Set-valued equality Id, the combinators      *)
(*          id_trans/id_cong, the ring lemma opp_plus, the interface field  *)
(*          exp_neg_plus), abl_c1_lohi (the witness definition c1_expf);    *)
(*          both landed modules of the Set world; no other Requires.       *)
(* References. S13_NLiveAudit.v, BoundedSoftmax block, the expf_plus slot   *)
(*          statement; abl_c1_lohi.v companion certificates c1_expf_zero,   *)
(*          c1_expf_pos, c1_expf_mono_lt.                                  *)
(* Constructivity. Statement face carries zero Prop: the conclusion is a    *)
(*          Set-sorted Id inductive over the carrier, pinned through the    *)
(*          carrier-annotated intermediate definition expf_plus_face; every *)
(*          command in this file closes with Defined (no Qed, so the        *)
(*          supplied identity is a transparent, extractable term). The      *)
(*          proof composes two interface facts (negation distributing over  *)
(*          addition, then the exponential homomorphism); zero axioms, zero *)
(*          classical logic, zero admits, zero embedded Prop components.    *)
(* Build. coqc -native-compiler no -q -Q <Set world root> ""                *)
(*          uabd_supply_S13_expf_plus.v (single shot, this directory as     *)
(*          workdir).                                                      *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import abl_c1_lohi.

Existing Instance RI_base.

(* Carrier-pinned statement face: both polymorphic field consumption
   sites (addition on the shifted arguments, multiplication on the
   witness pair) carry explicit type annotations, so the face is a
   Set-sorted Id over the interface carrier with no inference holes. *)
Definition expf_plus_face (RI : RealInterfaceEnhanced)
    (a b : @R (@RI_base RI)) : Set :=
  @Id (@R (@RI_base RI))
      (c1_expf RI (@plus (@RI_base RI) a b))
      (@mult (@RI_base RI) (c1_expf RI a) (c1_expf RI b)).

Theorem uabd_supply_S13_expf_plus :
  forall (RI : RealInterfaceEnhanced) (a b : @R (@RI_base RI)),
    expf_plus_face RI a b.
Proof.
  intros RI a b. unfold expf_plus_face.
  (* Negation distributes over addition first; the exponential
     homomorphism exp_neg_plus closes the chain. *)
  exact (id_trans (id_cong exp_neg (opp_plus a b))
                  (exp_neg_plus (opp a) (opp b))).
Defined.

(* ============================================================ *)
(* Assumption audit                                             *)
(* ============================================================ *)

Print Assumptions uabd_supply_S13_expf_plus.
