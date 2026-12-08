(* ================================================================== *)
(* ucreal_pi_sep_uncond.v - unconditional pi irrational separation    *)
(*   in stdlib CReal form.                                            *)
(* Mission. For every rational a and every nonzero rational b there   *)
(*   is a positive rational c strictly below the geometric value of   *)
(*   pi at distance |pi - a/b| (when a/b < pi this reads c <          *)
(*   pi - a/b); the library theorem leibsep_pi_rational_unconditional *)
(*   (on Real := sigT of Qseq with a cauchy witness) is restated on   *)
(*   the stdlib type ConstructiveCauchyReals.CReal: the point c       *)
(*   travels through ucreal_of_real, the strict order through         *)
(*   ucreal_lt_compat.                                                *)
(* Dependencies. Stdlib QArith, QArith.Qabs, QArith.Qminmax,          *)
(*   ConstructiveCauchyReals; in-tree S01_BaseRing,                   *)
(*   S02_CauchyComplete, S03_QExp, S10_KVQuantTrig,                   *)
(*   Local.LW0LeibSeparation, ucreal_bridge.                          *)
(* References. Stdlib.Reals.Cauchy.ConstructiveCauchyReals.           *)
(* Constructivity. Zero axioms, zero admissions, zero classical       *)
(*   logic; witness c and its positivity come from the library        *)
(*   theorem, the strict order is transported by ucreal_lt_compat.    *)
(*   The Theorem statement is byte-conserved with the Main source;    *)
(*   its CRealLt carrier is the stdlib's own definition face,         *)
(*   mirroring the in-tree ucreal_bridge precedent.                   *)
(* Build. coqc -native-compiler no -q -Q . "" ucreal_pi_sep_uncond.v  *)
(* ================================================================== *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import QArith.Qminmax.
From Stdlib Require Import ConstructiveCauchyReals.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S10_KVQuantTrig.
Require Import Local.LW0LeibSeparation.
Require Import ucreal_bridge.

(* ================================================================== *)
(* Unconditional pi irrational separation in CReal form.             *)
(* ================================================================== *)

Theorem ucreal_pi_sep_unconditional :
  forall a b : Q,
    QltT 0 (Qabs b) ->
    sigT (fun c : Q => And (QltT 0 c)
            (CRealLt (ucreal_of_real (real_const c))
                     (ucreal_of_real (real_metric real_pi_geom
                        (real_const (a / b)))))).
Proof.
  intros a b Hb.
  destruct (leibsep_pi_rational_unconditional a b Hb)
    as [c [Hpos Hlt]].
  exists c. split.
  - exact Hpos.
  - apply (ucreal_lt_compat _ _ Hlt).
Qed.

(* ================================================================== *)
(* Verification probes.                                              *)
(* ================================================================== *)

From Stdlib Require Import Extraction.
Extraction "ucreal_pi_sep_uncond_extract.ml" ucreal_pi_sep_unconditional.

Print Assumptions ucreal_pi_sep_unconditional.
