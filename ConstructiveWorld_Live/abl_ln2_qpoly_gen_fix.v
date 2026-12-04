(* ===================================================================== *)
(* Module   : abl_ln2_qpoly_gen_fix                                        *)
(* Mission. Pure-bool decider lng_den_ok_bool for the general-n divisor   *)
(*   health certificate of the ln2 auxiliary-polynomial division          *)
(*   pipeline: degree >= 1 on Nat.ltb and a nonzero leading coefficient   *)
(*   on Qeq_bool, mirroring the two faces of the Set certificate          *)
(*   qpg_divisor_ok.  Two directional bridges connect the decider with    *)
(*   the certificate (a Set carrier cannot sit inside a                   *)
(*   single Prop-level iff under the universe rules, so the equivalence   *)
(*   is delivered as the pair); the division engine is re-entered from    *)
(*   the bool decider with projT1-definitional agreement pins.            *)
(* Dependencies. abl_qpoly_divmod (qpd_deg/qpd_lead/qpd_divmod_gen_pred), *)
(*   abl_qpoly_divmod_gen (qpg_divisor_ok/qpg_divmod_gen),                *)
(*   abl_ln2_numer_int, abl_ln2_qpoly_consume, abl_ln2_qpoly_gen          *)
(*   (lnc_bk_den/lng_den_deg/lng_den_core/lng_zneg2/lng_div_gen/lng_w4),  *)
(*   S01_BaseRing (Id/And), S02_CauchyComplete, S03_QExp, PolyIntegral,   *)
(*   BeukersLists; Stdlib QArith/List/Arith/ZArith/Bool/Lia/Extraction.   *)
(* References. Stdlib QArith Qeq_bool/Qeq_bool_iff (decidable Q equality  *)
(*   with its Prop reflection); upstream divisor accounts lng_den_deg     *)
(*   and lng_den_core in abl_ln2_qpoly_gen.                               *)
(* Constructivity. The decider and the engine entry lng_div_gen_bool end  *)
(*   Defined (transparent); the sigT carrier of lng_div_gen_bool holds    *)
(*   the Set-form predicate qpd_divmod_gen_pred (QeqT/Id-bool payload,    *)
(*   no Prop component, mirroring the upstream engine container).  Qed is *)
(*   confined to the five Prop proof bridges below; zero axioms, zero     *)
(*   admits, zero classical logic; the Separate Extraction unit carries   *)
(*   only pure data (the Z witness lng_zneg2 and the bool decider).       *)
(* Build. coqc -native-compiler no -q -Q <dependency world root> ""       *)
(*   abl_ln2_qpoly_gen_fix.v (single shot against the seeded Set world).  *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith QArith.Qring QArith.Qfield.
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Stdlib Require Import Extraction.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp PolyIntegral.
Require Import BeukersLists.
Require Import abl_qpoly_divmod abl_qpoly_divmod_gen.
Require Import abl_ln2_numer_int.
Require Import abl_ln2_qpoly_consume.
Require Import abl_ln2_qpoly_gen.

Open Scope Q_scope.

(* ============================================================ *)
(* Section 1: the pure-bool decider.  Degree >= 1 on the Nat.ltb  *)
(*   face and nonzero leading coefficient on the Qeq_bool face,   *)
(*   conjoined into one bool; the two limbs correspond one-to-one *)
(*   with the two faces of qpg_divisor_ok (qpg_degge1 and         *)
(*   qpg_leadne0, both Id-bool in abl_qpoly_divmod_gen).          *)
(* ============================================================ *)

Definition lng_den_ok_bool (n : nat) : bool :=
  andb (Nat.ltb 0 (qpd_deg (lnc_bk_den n)))
       (negb (Qeq_bool (qpd_lead (lnc_bk_den n)) 0)).

(* ============================================================ *)
(* Section 2: the two directional bridges between the decider and *)
(*   the Set certificate.                                         *)
(* ============================================================ *)

(* Total truth: the decider answers true for every n (degree      *)
(* account lng_den_deg, lead account lng_den_core).               *)
Theorem lng_den_ok_bool_total : forall n : nat, lng_den_ok_bool n = true.
Proof.
  intro n. unfold lng_den_ok_bool. apply andb_true_intro. split.
  - rewrite lng_den_deg. reflexivity.
  - rewrite (proj2 (lng_den_core n)). reflexivity.
Qed.

(* Soundness: decider true gives the Set certificate; the lead    *)
(* limb is discharged by genuine nonzeroness of the leading       *)
(* coefficient (lng_lead_den_ne0) through the Qeq_bool reflection. *)
Theorem lng_den_ok_bool_true_ok : forall n : nat,
  lng_den_ok_bool n = true -> qpg_divisor_ok (lnc_bk_den n).
Proof.
  intros n Hb. unfold lng_den_ok_bool in Hb. apply andb_prop in Hb.
  destruct Hb as [Hd Hl]. unfold qpg_divisor_ok. split.
  - unfold qpg_degge1. rewrite Hd. exact id_refl.
  - unfold qpg_leadne0. destruct (Qeq_bool (qpd_lead (lnc_bk_den n)) 0) eqn:Eb.
    + exfalso. apply (lng_lead_den_ne0 n).
      apply (proj1 (Qeq_bool_iff (qpd_lead (lnc_bk_den n)) 0)). exact Eb.
    + exact id_refl.
Qed.

(* Completeness: the Set certificate gives decider true (the      *)
(* certificate limbs are consumed structurally; the bool faces    *)
(* read off the same upstream accounts as lng_den_ok itself).     *)
Theorem lng_den_ok_ok_bool : forall n : nat,
  qpg_divisor_ok (lnc_bk_den n) -> lng_den_ok_bool n = true.
Proof.
  intros n Hok. unfold qpg_divisor_ok in Hok. destruct Hok as [Hd Hl].
  unfold lng_den_ok_bool. apply andb_true_intro. split.
  - rewrite lng_den_deg. reflexivity.
  - rewrite (proj2 (lng_den_core n)). reflexivity.
Qed.

(* ============================================================ *)
(* Section 3: engine entry driven by the bool decider, plus the   *)
(*   definitional agreement pins.                                 *)
(* ============================================================ *)

(* Explicitly typed sigT entry: same container as lng_div_gen,    *)
(* precondition discharged by the soundness bridge at total truth. *)
Definition lng_div_gen_bool (n : nat)
  : sigT (qpd_divmod_gen_pred (lnc_bk_num n) (lnc_bk_den n)) :=
  qpg_divmod_gen (lnc_bk_num n) (lnc_bk_den n)
    (lng_den_ok_bool_true_ok n (lng_den_ok_bool_total n)).

(* The quotient/remainder pair read off projT1 does not depend on *)
(* the certificate component: the bool-driven entry computes the  *)
(* same pair as the certificate-driven engine.                    *)
Lemma lng_div_gen_bool_agree : forall n : nat,
  projT1 (lng_div_gen_bool n) = projT1 (lng_div_gen n).
Proof. intro n. reflexivity. Qed.

(* n = 4 pointwise pin: same pair as lng_w4.                      *)
Lemma lng_pin_bool_w4 : projT1 (lng_div_gen_bool 4) = lng_w4.
Proof. exact (lng_div_gen_bool_agree 4). Qed.

(* ============================================================ *)
(* Section 4: extraction face and assumption audit.               *)
(* ============================================================ *)

(* The extraction unit is pure data: the Z witness lng_zneg2 and  *)
(* the bool decider; no Prop statement and no certificate term    *)
(* enters it.                                                     *)
Separate Extraction lng_zneg2 lng_den_ok_bool.

Print Assumptions lng_den_ok_bool.
Print Assumptions lng_den_ok_bool_total.
Print Assumptions lng_den_ok_bool_true_ok.
Print Assumptions lng_den_ok_ok_bool.
Print Assumptions lng_div_gen_bool.
Print Assumptions lng_div_gen_bool_agree.
Print Assumptions lng_pin_bool_w4.
