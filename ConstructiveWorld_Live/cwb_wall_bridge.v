(* Mission. Wall bridge/pin face of the closure.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.

Require Import cwb_wall_cp89.
Require Import cwb_psi_lnlcm.
Require Import cwb_cp89_lnkit.

Local Open Scope Q_scope.

(* ==================== the fold migration ==================== *)

(* The wall lcm fold and the identity lcm fold carry the same value at
   every point: the library lcm unfolds to the product of the point
   with the quotient of the other argument by the gcd, which is the
   identity lcm step. *)
Lemma wallbr_lcm_id_lcmrange :
  forall N : nat, cwb_psi_lnlcm.Id (hl_lcm_upto N) (LcmRange N).
Proof.
  induction N as [| m IH].
  - apply cwb_psi_lnlcm.id_refl.
  - cbn [hl_lcm_upto LcmRange].
    change (Nat.lcm (hl_lcm_upto m) (S m))
      with (Nat.mul (hl_lcm_upto m)
              (Nat.div (S m) (Nat.gcd (hl_lcm_upto m) (S m)))).
    destruct IH. apply cwb_psi_lnlcm.id_refl.
Qed.

(* The same value in Leibniz equality, the rewrite form for consumers. *)
Lemma wallbr_lcm_eq_lcmrange : forall N : nat, hl_lcm_upto N = LcmRange N.
Proof.
  intro N. destruct (wallbr_lcm_id_lcmrange N). reflexivity.
Qed.

(* ==================== the canonical constant chain ==================== *)

(* The strict constant c0 = 103883/100000 of the certified psi prefix
   carrier enters the wall comparison only through its quadruple, the
   scaled point constant of the rs12 route; the quadruple is pinned to
   its literal by one kernel decision. *)
Lemma wallbr_c0_quad_eq :
  QeqT (4 * (103883 # 100000)) (415532 # 100000).
Proof. vm_compute. apply id_refl. Qed.

(* ==================== the rs12 confluence enclosures ==================== *)

(* First confluence enclosure of the rs12 wall: the scaled point
   constant 415532/100000 stays below six certified under-brackets of
   ln 2.  Real-layer reading (annotation): 4 * c0 < 6 * ln 2, the
   split-form margin of the wall at the ln 2 leg alone. *)
Lemma wallbr_rs12_lb_split :
  QltT (415532 # 100000) (6 * ln2_lo).
Proof. vm_compute. apply id_refl. Qed.

(* Second confluence enclosure of the rs12 wall: the same literal below
   the full split anchor, the ln 2 leg plus twice the all-positive
   artanh partial sum at the wall bracket position wallcp89_Rq, whose
   semantic pin to the wall base over sixty four is carried by the
   wall module.  Real-layer reading (annotation): 4 * c0 < ln D at
   D = 649999998767/10^10. *)
Lemma wallbr_rs12_lb_anchor :
  QltT (415532 # 100000)
       (6 * ln2_lo + atanhQ_sum 6 wallcp89_Rq + atanhQ_sum 6 wallcp89_Rq).
Proof. vm_compute. apply id_refl. Qed.

(* ==================== the assumption audit ==================== *)

Print Assumptions wallbr_lcm_id_lcmrange.
Print Assumptions wallbr_lcm_eq_lcmrange.
Print Assumptions wallbr_c0_quad_eq.
Print Assumptions wallbr_rs12_lb_split.
Print Assumptions wallbr_rs12_lb_anchor.
