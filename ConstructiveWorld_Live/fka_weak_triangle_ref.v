(* ========================================================================== *)
(* fka_weak_triangle_ref - real-layer instance of the binary Gram core.     *)
(*                                                                          *)
(* Mission. For an enhanced constructive real interface with a decidable    *)
(*   order extension and all a b c d, (a*c + b*d)^2 <= (a^2 + b^2)*(c^2 +   *)
(*   d^2), the binary Cauchy-Schwarz Gram inequality. The recorded scope is *)
(*   the Gram-core instance, not the KL weak triangle proper; the statement *)
(*   face below is carried verbatim and discharged by the wtc chain of      *)
(*   WeakTriangleClose (wtc_sq_nonneg, wtc_gram_id, wtc_cs2_real).          *)
(* Dependencies. S01_BaseRing (RealInterfaceEnhanced, DecidableOrder, the   *)
(*   Set-carrier names R/plus/mult/le, the Id identity layer);              *)
(*   WeakTriangleClose (wtc_weak_triangle_load; pulls fa53_compat_abs       *)
(*   transitively). No Stdlib import beyond the carrier's own QArith.       *)
(* References. Cauchy-Schwarz inequality, binary real instance;             *)
(*   WeakTriangleClose wtc_cs2_real and wtc_weak_triangle_load.             *)
(* Constructivity. The statement face is Set-carried: the order predicate   *)
(*   le is Set-valued and every class field is Set-layer (Set Or/Not/Id),   *)
(*   so the conclusion extracts from the Set carrier with no erasure. The   *)
(*   proof body replays the wtc_cs2_real chain of WeakTriangleClose: the    *)
(*   square-nonnegativity branch wtc_sq_nonneg on (ad - bc)^2, the Gram     *)
(*   two-square identity wtc_gram_id, and the order fields le_id_r,         *)
(*   le_id_l, le_plus_compat, le_refl, plus_zero; the face is informative,  *)
(*   hence closed transparent (Defined); this file has no Qed, which is     *)
(*   reserved for pure-Prop proof bridges. The bare R/plus/mult/le names    *)
(*   resolve through the RI_base instance line. The audit block reports     *)
(*   Closed under the global context; zero classical logic.                 *)
(* Build. rocq c -native-compiler no -q -Q <Set live root> ""               *)
(*   fka_weak_triangle_ref.v (Rocq 9.3, single shot against the same-world  *)
(*   dependency .vo of S01_BaseRing and WeakTriangleClose).                 *)
(* ========================================================================== *)

Require Import S01_BaseRing.
Require Import WeakTriangleClose.

(* Bare-name resolution prerequisite: R/plus/mult/le are carrier
   projections; this line lets them elaborate against the interface
   argument bound by the theorem below. *)
Local Existing Instance RI_base.

Theorem fka_weak_triangle_ref :
  forall (RI : RealInterfaceEnhanced) (DO : DecidableOrder RI)
         (a b c d : R),
    le (mult (plus (mult a c) (mult b d)) (plus (mult a c) (mult b d)))
       (mult (plus (mult a a) (mult b b)) (plus (mult c c) (mult d d))).
Proof.
  intros RI DO a b c d.
  assert (Hsq := wtc_sq_nonneg (plus (mult a d) (opp (mult b c)))).
  apply (le_id_r (mult (plus (mult a c) (mult b d)) (plus (mult a c) (mult b d)))
                 (plus (mult (plus (mult a c) (mult b d)) (plus (mult a c) (mult b d)))
                       (mult (plus (mult a d) (opp (mult b c))) (plus (mult a d) (opp (mult b c)))))
                 (mult (plus (mult a a) (mult b b)) (plus (mult c c) (mult d d)))
                 (id_sym (wtc_gram_id a b c d))).
  apply (le_id_l (mult (plus (mult a c) (mult b d)) (plus (mult a c) (mult b d)))
                 (plus (mult (plus (mult a c) (mult b d)) (plus (mult a c) (mult b d))) zero)
                 (plus (mult (plus (mult a c) (mult b d)) (plus (mult a c) (mult b d)))
                       (mult (plus (mult a d) (opp (mult b c))) (plus (mult a d) (opp (mult b c)))))
                 (id_sym (plus_zero (mult (plus (mult a c) (mult b d)) (plus (mult a c) (mult b d)))))).
  exact (le_plus_compat (mult (plus (mult a c) (mult b d)) (plus (mult a c) (mult b d)))
                        (mult (plus (mult a c) (mult b d)) (plus (mult a c) (mult b d)))
                        zero
                        (mult (plus (mult a d) (opp (mult b c))) (plus (mult a d) (opp (mult b c))))
                        (le_refl (mult (plus (mult a c) (mult b d)) (plus (mult a c) (mult b d))))
                        Hsq).
Defined.

(* ================= Assumption audit ================= *)

Print Assumptions fka_weak_triangle_ref.
