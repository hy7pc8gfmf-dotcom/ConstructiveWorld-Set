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
From Stdlib Require Import Arith.
From Stdlib Require Import Lia.

Require Import cwb_wall_cp89.
Require Import cwb_wall_bridge.
Require Import cwb_cp89_lnkit.

Local Open Scope nat_scope.

(* ===================================================================== *)
(* Section 1. The statement carrier of the wall.  The nat carrier and    *)
(* the wall constants are the green ones of the Track 1 wall module;     *)
(* the two wall statements share them verbatim.  The canonical face      *)
(* name wall_S_rs12 stays unused until its closing route is closed at    *)
(* birth; the form below is the machine target that route instantiates.  *)
(* ===================================================================== *)

Definition wall_S_rs12_form : Set :=
  forall n : nat, 3001 <= n ->
    hl_le_t (hl_lcm_upto (4 * n) * Nat.pow wallcp89_B n)
            (Nat.pow wallcp89_M n).

Local Open Scope Q_scope.

(* ===================================================================== *)
(* Section 2. The certified confluence enclosures of the rs12 route,     *)
(* required from the shared leaf and restated here as named checks so    *)
(* the assumption audit of this stem reads the exact set it consumes.    *)
(* ===================================================================== *)

Definition wallrs12_c0_quad : Q := (415532 # 100000)%Q.

Lemma wallrs12_route_quad_pin :
  QeqT wallrs12_c0_quad (4 * (103883 # 100000))%Q.
Proof. exact wallbr_c0_quad_eq. Qed.

Lemma wallrs12_route_lb_split :
  QltT wallrs12_c0_quad (6 * ln2_lo)%Q.
Proof. exact wallbr_rs12_lb_split. Qed.

Lemma wallrs12_route_lb_anchor :
  QltT wallrs12_c0_quad
       (6 * ln2_lo + atanhQ_sum 6 wallcp89_Rq + atanhQ_sum 6 wallcp89_Rq)%Q.
Proof. exact wallbr_rs12_lb_anchor. Qed.

Local Close Scope Q_scope.

(* ===================================================================== *)
(* Section 3. Assumption audit: the faces this stem states or consumes.  *)
(* ===================================================================== *)

Print Assumptions wall_S_rs12_form.
Print Assumptions wallbr_lcm_id_lcmrange.
Print Assumptions wallbr_lcm_eq_lcmrange.
Print Assumptions wallbr_c0_quad_eq.
Print Assumptions wallbr_rs12_lb_split.
Print Assumptions wallbr_rs12_lb_anchor.
Print Assumptions wallrs12_route_quad_pin.
Print Assumptions wallrs12_route_lb_split.
Print Assumptions wallrs12_route_lb_anchor.
