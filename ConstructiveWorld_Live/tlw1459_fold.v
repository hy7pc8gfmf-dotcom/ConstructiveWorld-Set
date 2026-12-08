(* ================================================================== *)
(* Module tlw1459_fold.  Mission. Explicit-budget closure of the pi           *)
(* separation search and the two-sided grid band. For a rational q with       *)
(* kernel certificate kc (a positive margin c and a tail index N bounding the *)
(* projection column away from q), the separator lw5n_sep_dec q n0 reads true *)
(* at the order n0 := tlw1448_Bexp q kc, the order stays within that budget,  *)
(* and every grid cell m containing q gives S m <= 8 * n0 + 9 with the        *)
(* re-based search <= n0; kc enters each statement as an explicit Set         *)
(* argument.                                                                  *)
(* Dependencies. Stdlib QArith; S01_BaseRing (Id, And, NatLe),                *)
(* S02_CauchyComplete (QleT'), LW0LeibWindow (leiblw_Id, leiblw_id_eq),       *)
(* LW5SepComplexity (lw5n_sep_dec, lw5n_cell_lo/hi, lw5n_cell_obstacle),      *)
(* tlw1448_rebase, tlw1448_transfer, tlw1448_l2escape.                        *)
(* References. LW5SepComplexity.v :859 lw5n_cell_obstacle, :912               *)
(* lw5n_shape_lower; S01_BaseRing.v :41 Id, :46 And, :88 NatLe, :149          *)
(* id_eq_SI; S02_CauchyComplete.v :201 QleT'; tlw1448_transfer.v (kernel-face *)
(* carrier form).                                                             *)
(* Constructivity. Statement faces are Set-carried throughout: existence by   *)
(* sigT, conjunction by And (:= prod), and orders only in decidable Set form  *)
(* (Id/leiblw_Id on bool, NatLe, QleT'); no Prop statement and no Prop        *)
(* component inside any Set carrier. All items close with Defined so          *)
(* witnesses stay extractable; the grid-order case analysis sits inside proof *)
(* bodies; no assumption beyond the landed modules (tail audit).              *)
(* Build. rocq c -native-compiler no -q -Q <this dir> "" tlw1459_fold.v       *)
(* ================================================================== *)

From Stdlib Require Import QArith.QArith QArith.Qabs Arith.Arith Bool.Bool.
From Stdlib Require Import Lia.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import LW0LeibWindow.
Require Import LW5SepComplexity.
Require Import tlw1448_rebase.
Require Import tlw1448_transfer.
Require Import tlw1448_l2escape.

(* ============================================================ *)
(* Section 1: the certified margin as an explicit rational      *)
(* function.  The budget base and the re-based search consume   *)
(* the margin function only at the search point q, so the       *)
(* certificate at q extends constantly over the rationals.      *)
(* ============================================================ *)

Definition tlw1459_ckf (q : Q) (kc : tlw1448_kernel_shape q) : Q -> Q :=
  fun _ : Q => tlw1448_ck q kc.

(* ============================================================ *)
(* Section 2: closure at the explicit budget.  The witness is   *)
(* the budget base itself: the kernel margin is positive and    *)
(* carries the tail certificate, so the tier-2 escape law puts  *)
(* the boolean separator outside the criterion window at the    *)
(* order Bexp; reflexivity gives the budget side.               *)
(* ============================================================ *)

Theorem tlw1459_fold_closed : forall (q : Q) (kc : tlw1448_kernel_shape q),
  sigT (fun n0 : nat =>
    And (Id (lw5n_sep_dec q n0) true)
        (NatLe n0 (tlw1448_Bexp q kc))).
Proof.
  intros q kc.
  destruct (tlw1448_kernel_dist_ck q kc) as [Hc Hd].
  exists (tlw1448_Bexp q kc).
  split.
  - exact (tlw1448_l2_escape q (tlw1448_ck q kc)
             (tlw1448_qltT_to_qltT' _ _ Hc) Hd).
  - exact (NatLe_refl (tlw1448_Bexp q kc)).
Defined.

(* ============================================================ *)
(* Section 3: the same closure on the leiblw equality-carrier   *)
(* face: the boolean identity fact transports across the two    *)
(* identity carriers of the base ring.                          *)
(* ============================================================ *)

Theorem tlw1459_fold_closed_leiblw : forall (q : Q) (kc : tlw1448_kernel_shape q),
  sigT (fun n0 : nat =>
    And (leiblw_Id (lw5n_sep_dec q n0) true)
        (NatLe n0 (tlw1448_Bexp q kc))).
Proof.
  intros q kc.
  destruct (tlw1459_fold_closed q kc) as [n0 [Hsep Hle]].
  exists n0. split.
  - exact (leiblw_id_eq (lw5n_sep_dec q n0)
             (id_eq_SI bool (lw5n_sep_dec q n0) true Hsep)).
  - exact Hle.
Defined.

(* ============================================================ *)
(* Section 4: two-sided band.  When grid cell m contains q, the *)
(* obstacle law presses the cell order below 8*n0+9 (lower      *)
(* face), the re-based bounded search does not step past the    *)
(* separating order n0 (search face), and n0 sits within its    *)
(* budget (budget face).                                        *)
(* ============================================================ *)

Theorem tlw1459_band : forall (q : Q) (kc : tlw1448_kernel_shape q) (m : nat),
  QleT' (lw5n_cell_lo m) q -> QleT' q (lw5n_cell_hi m) ->
  sigT (fun n0 : nat =>
    And (leiblw_Id (lw5n_sep_dec q n0) true)
        (And (NatLe (Datatypes.S m) (8 * n0 + 9)%nat)
             (And (NatLe (tlw1448_nsep_rebase (tlw1459_ckf q kc) q) n0)
                  (NatLe n0 (tlw1448_Bexp q kc))))).
Proof.
  intros q kc m Hlo Hhi.
  destruct (tlw1459_fold_closed q kc) as [n0 [Hsep Hle]].
  exists n0. split.
  - exact (leiblw_id_eq (lw5n_sep_dec q n0)
             (id_eq_SI bool (lw5n_sep_dec q n0) true Hsep)).
  - split.
    + (* grid-order lower face: if 8*n0+9 <= m held, cell m would sit
         inside window n0, against separation at n0; hence S m <= 8*n0+9 *)
      apply NatLe_lift.
      destruct (Nat.le_gt_cases (8 * n0 + 9) m) as [Hge | Hlt].
      * exfalso.
        pose proof (lw5n_cell_obstacle q m n0 (NatLe_lift _ _ Hge) Hlo Hhi)
          as Hf.
        assert (Heq : lw5n_sep_dec q n0 = true)
          by exact (id_eq_SI bool (lw5n_sep_dec q n0) true Hsep).
        rewrite Heq in Hf. inversion Hf.
      * exact Hlt.
    + split.
      * (* search face: the re-based search does not overshoot n0 *)
        exact (tlw1448_nsep_rebase_least (tlw1459_ckf q kc) q n0 Hle
                 (leiblw_id_eq (lw5n_sep_dec q n0)
                    (id_eq_SI bool (lw5n_sep_dec q n0) true Hsep))).
      * (* budget face: the closing order is the budget base itself *)
        exact Hle.
Defined.

(* ============================================================ *)
(* Section 5: assumption audit (every item of this file)        *)
(* ============================================================ *)

Print Assumptions tlw1459_ckf.
Print Assumptions tlw1459_fold_closed.
Print Assumptions tlw1459_fold_closed_leiblw.
Print Assumptions tlw1459_band.
