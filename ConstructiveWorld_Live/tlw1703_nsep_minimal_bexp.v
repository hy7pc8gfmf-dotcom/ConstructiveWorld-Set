(* ================================================================================================ *)
(* Module : tlw1703_nsep_minimal_bexp                                                               *)
(* Mission. Minimal-order restatement of the pi separation search at the explicit budget base       *)
(*   tlw1448_Bexp q kc: the re-based search stops unconditionally at the least separating order     *)
(*   (hit, budget ceiling, minimality below the stop point, stop point, four faces in one witness), *)
(*   plus the same-shaped characterization with the budget side as a premise, and the unconditional *)
(*   supply of the hit premise.                                                                     *)
(* Dependencies. Stdlib QArith.QArith, Arith.Arith, Bool.Bool, Lia; S01_BaseRing (NatLe,            *)
(*   NatLe_lift, NatLe_drop, And); LW0LeibWindow (leiblw_Id, leiblw_id_intro); LW5SepComplexity     *)
(*   (lw5n_sep_dec); tlw1448_rebase (_hit/_least/_bound, tlw1448_bexp); tlw1448_transfer            *)
(*   (kernel_shape, Bexp); tlw1459_fold (ckf, closure leiblw).                                      *)
(* References. tlw1448_rebase.v (bound/hit/least machinery), tlw1448_transfer.v (kernel carrier,    *)
(*   Bexp base), tlw1459_fold.v (closure theorem, ckf extension), LW5SepComplexity.v                *)
(*   (lw5n_sep_dec, lw5n_find search face).                                                         *)
(* Constructivity. Statement faces are Set-carried throughout: existence by sigT, conjunction by    *)
(*   And, identity by leiblw_Id on bool, order by NatLe, strictness by NatLe (S m) n0; no Prop in   *)
(*   statement faces or Set-carrier components. All items close with Defined (witnesses             *)
(*   extractable); no Qed in this file; the landed Prop bridges NatLe_lift/NatLe_drop serve proof   *)
(*   positions only. Bodies use constructive case analysis and lia on nat premises; zero            *)
(*   axioms/admits/classical logic.                                                                 *)
(* Build. coqc -native-compiler no -q -Q <this directory> "" tlw1703_nsep_minimal_bexp.v            *)
(* ================================================================================================ *)

From Stdlib Require Import QArith.QArith Arith.Arith Bool.Bool.
From Stdlib Require Import Lia.
Require Import S01_BaseRing.
Require Import LW0LeibWindow.
Require Import LW5SepComplexity.
Require Import tlw1448_rebase.
Require Import tlw1448_transfer.
Require Import tlw1459_fold.

(* ============================================================ *)
(* Section 1: the search stops at the least separating order    *)
(* within the explicit budget base (four faces, zero premise).  *)
(* The witness is the re-based search stop point itself; the    *)
(* in-budget hit is supplied by the closure theorem.            *)
(* ============================================================ *)

Theorem tlw1703_nsep_minimal_bexp :
  forall (q : Q) (kc : tlw1448_kernel_shape q),
  sigT (fun n0 : nat =>
    And (leiblw_Id (lw5n_sep_dec q n0) true)
        (And (NatLe n0 (tlw1448_Bexp q kc))
             (And (forall m : nat, NatLe (Datatypes.S m) n0 ->
                     leiblw_Id (lw5n_sep_dec q m) false)
                  (leiblw_Id (tlw1448_nsep_rebase (tlw1459_ckf q kc) q) n0)))).
Proof.
  intros q kc.
  destruct (tlw1459_fold_closed_leiblw q kc) as [n0 [Hhit Hle]].
  exists (tlw1448_nsep_rebase (tlw1459_ckf q kc) q).
  split.
  - (* hit face: the closure order separates within the budget base,   *)
    (* so the search stops at a separating order (bexp of the constant *)
    (* extension converts to the Bexp base).                           *)
    exact (tlw1448_nsep_rebase_hit (tlw1459_ckf q kc) q n0 Hle Hhit).
  - split.
    + (* budget ceiling: the search never steps past the budget base *)
      exact (tlw1448_nsep_rebase_bound (tlw1459_ckf q kc) q).
    + split.
      * (* minimality: strictly below the stop point no order separates.
           If m with S m <= stop separated, the search would not step
           past m, against S m <= stop. *)
        intros m Hm. destruct (lw5n_sep_dec q m) eqn:E.
        -- exfalso.
           pose proof (tlw1448_nsep_rebase_bound (tlw1459_ckf q kc) q) as Hb.
           apply NatLe_drop in Hb.
           apply NatLe_drop in Hle.
           assert (Hmb : NatLe m (tlw1448_bexp (tlw1459_ckf q kc) q)).
           { apply NatLe_lift. apply NatLe_drop in Hm. lia. }
           assert (Hhitm : leiblw_Id (lw5n_sep_dec q m) true).
           { rewrite E. apply leiblw_id_intro. }
           pose proof (tlw1448_nsep_rebase_least (tlw1459_ckf q kc) q m
                         Hmb Hhitm) as Hr.
           apply NatLe_drop in Hm.
           apply NatLe_drop in Hr.
           lia.
        -- apply leiblw_id_intro.
      * (* stop point: the witness is the search result itself *)
        apply leiblw_id_intro.
Defined.

(* ============================================================ *)
(* Section 2: characterization.  With the budget side and a hit *)
(* at n0 as premises and no separating order strictly below,    *)
(* the search stop point equals n0.                             *)
(* ============================================================ *)

Theorem tlw1703_nsep_minimal_char :
  forall (q : Q) (kc : tlw1448_kernel_shape q) (n0 : nat),
  NatLe n0 (tlw1448_Bexp q kc) ->
  leiblw_Id (lw5n_sep_dec q n0) true ->
  (forall m : nat, NatLe (Datatypes.S m) n0 ->
     leiblw_Id (lw5n_sep_dec q m) false) ->
  leiblw_Id (tlw1448_nsep_rebase (tlw1459_ckf q kc) q) n0.
Proof.
  intros q kc n0 Hb Hn Hmin.
  pose proof (tlw1448_nsep_rebase_hit (tlw1459_ckf q kc) q n0 Hb Hn) as Hhit.
  pose proof (tlw1448_nsep_rebase_least (tlw1459_ckf q kc) q n0 Hb Hn) as Hle.
  destruct (Nat.eq_dec (tlw1448_nsep_rebase (tlw1459_ckf q kc) q) n0)
    as [E|E].
  - rewrite E. apply leiblw_id_intro.
  - exfalso.
    assert (Hlt : (Datatypes.S (tlw1448_nsep_rebase (tlw1459_ckf q kc) q)
                    <= n0)%nat).
    { apply NatLe_drop in Hle. lia. }
    specialize (Hmin (tlw1448_nsep_rebase (tlw1459_ckf q kc) q)
                  (NatLe_lift _ _ Hlt)).
    assert (Ht : lw5n_sep_dec q (tlw1448_nsep_rebase (tlw1459_ckf q kc) q)
                   = true)
      by (destruct Hhit; reflexivity).
    rewrite Ht in Hmin. inversion Hmin.
Defined.

(* ============================================================ *)
(* Section 3: unconditional supply of the hit premise.  The     *)
(* separating boolean reads true at the search stop point,      *)
(* directly from the closure theorem over the budget base.      *)
(* ============================================================ *)

Theorem tlw1703_rebase_hit_unconditional :
  forall (q : Q) (kc : tlw1448_kernel_shape q),
  leiblw_Id (lw5n_sep_dec q (tlw1448_nsep_rebase (tlw1459_ckf q kc) q)) true.
Proof.
  intros q kc.
  destruct (tlw1459_fold_closed_leiblw q kc) as [n0 [Hhit Hle]].
  exact (tlw1448_nsep_rebase_hit (tlw1459_ckf q kc) q n0 Hle Hhit).
Defined.

(* ============================================================ *)
(* Section 4: assumption audit (every theorem of this piece)    *)
(* ============================================================ *)

Print Assumptions tlw1703_nsep_minimal_bexp.
Print Assumptions tlw1703_nsep_minimal_char.
Print Assumptions tlw1703_rebase_hit_unconditional.
