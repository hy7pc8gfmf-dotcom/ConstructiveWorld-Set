(* ========================================================================= *)
(* Mission.        Consumption wiring leaf for the certified 2^96 fixed-     *)
(*                 point trigonometric value carrier C0_TrigFx96: the three  *)
(*                 square-grade keys M2SQ / MuInfSq / ProdM2 are cast in     *)
(*                 their canonical square-grade Q shapes and instantiated    *)
(*                 against the certified squared-modulus rows, and the       *)
(*                 FoldPhase placeholder-0 computation face is wired to the  *)
(*                 fixed-point scale and pinned at the certified clock rows. *)
(* Dependencies.   Rocq Stdlib (ZArith, QArith, Extraction) and the          *)
(*                 certified carrier leaf C0_TrigFx96, consumed from a       *)
(*                 fresh recompile of its source per the consumption law.    *)
(* References.     CC71_TrigCarriers.v section 6 square-grade carrier        *)
(*                 shapes (M2SQ squared-modulus face, ProdM2 product face,   *)
(*                 MuInfSq explicit square-grade alias); the dual-track      *)
(*                 separation whitepaper laws 3 and 6.                       *)
(* Constructivity. Premise-free; Set-carried statements only; zero Prop      *)
(*                 statements or fields; every definition and proof is       *)
(*                 Defined (transparent).                                    *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q . "" C0_TrigFx96.v, then the same command on this      *)
(*                 leaf (single process, thermal-wrapped).                   *)
(* ========================================================================= *)

From Stdlib Require Import ZArith QArith Extraction.

Require Import C0_TrigFx96.

Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* Section 1. Square-grade key carriers in the canonical shapes (square      *)
(* grade is the exact carrier face on Q): the squared-modulus face, the      *)
(* product face over a list of squared moduli, and the explicit square-      *)
(* grade alias riding the same computation face.                             *)
(* ------------------------------------------------------------------------- *)

Definition M2SQ (mre mim : Q) : Q := mre * mre + mim * mim.

Fixpoint ProdM2 (l : list Q) : Q :=
  match l with
  | nil => 1
  | cons m2 r => m2 * ProdM2 r
  end.

Definition MuInfSq (l : list Q) : Q := ProdM2 l.

(* ------------------------------------------------------------------------- *)
(* Section 2. Certified-row wiring. The certified rows M2_1, M2_2, M2_3      *)
(* (C0_TrigFx96 section 5) are the exact value faces behind the squared-     *)
(* modulus keys: each key application closes against its row by kernel       *)
(* computation on the closed row values.                                     *)
(* ------------------------------------------------------------------------- *)

Definition RowM2List : list Q :=
  cons M2_1 (cons M2_2 (cons M2_3 nil)).

Theorem M2SQ_row_1 : QeqS (M2SQ MeanRe_1 MeanIm_1) M2_1.
Proof. exact (booleq_refl true). Defined.

Theorem M2SQ_row_2 : QeqS (M2SQ MeanRe_2 MeanIm_2) M2_2.
Proof. exact (booleq_refl true). Defined.

Theorem M2SQ_row_3 : QeqS (M2SQ MeanRe_3 MeanIm_3) M2_3.
Proof. exact (booleq_refl true). Defined.

(* ------------------------------------------------------------------------- *)
(* Section 3. Product-face wiring: the nil unary face, the cons              *)
(* decomposition face (symbol layer, conversion-only proof body per the      *)
(* dual-track law 3 A-class form), and the certified-row product and band    *)
(* faces.                                                                    *)
(* ------------------------------------------------------------------------- *)

Theorem ProdM2_nil_one : QeqS (ProdM2 nil) 1.
Proof. exact (booleq_refl true). Defined.

Theorem ProdM2_cons_face : forall (x : Q) (l : list Q),
  QeqS (ProdM2 (cons x l)) (x * ProdM2 l).
Proof.
  intros x l.
  assert (Hp : ProdM2 (cons x l) = x * ProdM2 l) by reflexivity.
  rewrite Hp.
  unfold QeqS. rewrite Qeq_bool_refl. exact (booleq_refl true).
Defined.

Theorem ProdM2_row_product : QeqS (ProdM2 RowM2List) (M2_1 * M2_2 * M2_3).
Proof. exact (booleq_refl true). Defined.

Theorem ProdM2_row_band :
  prod (QltS 0 (ProdM2 RowM2List)) (QltS (ProdM2 RowM2List) 1).
Proof.
  split.
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

(* ------------------------------------------------------------------------- *)
(* Section 4. Cluster alias wiring: MuInfSq is the explicit square-grade     *)
(* alias of ProdM2 (the E2 product-tower identity in square grade); the      *)
(* pair and triple tower rows of the certified rows ride the same face.      *)
(* ------------------------------------------------------------------------- *)

Theorem MuInfSq_alias : forall l : list Q, QeqS (MuInfSq l) (ProdM2 l).
Proof.
  intros l. unfold MuInfSq, QeqS. rewrite Qeq_bool_refl.
  exact (booleq_refl true).
Defined.

Theorem MuInfSq_pair_tower :
  QeqS (MuInfSq (cons M2_1 (cons M2_2 nil))) (M2_1 * M2_2).
Proof. exact (booleq_refl true). Defined.

Theorem MuInfSq_triple_tower : QeqS (MuInfSq RowM2List) (M2_1 * M2_2 * M2_3).
Proof. exact (booleq_refl true). Defined.

(* ------------------------------------------------------------------------- *)
(* Section 5. FoldPhase placeholder-0 computation face wiring. FoldPhase     *)
(* (C0_TrigFx96 section 3) is the open placeholder carrier with body 0,      *)
(* honest by its own comment; the wiring pins the placeholder computation    *)
(* face for all arguments, at the fixed-point scale face, and at the         *)
(* certified clock rows k = 1, 2, 3 (the first three entries of the          *)
(* certified clock-order rows ClockTRows).                                   *)
(* ------------------------------------------------------------------------- *)

Theorem FoldPhase_zero_face : forall h k : Z, ZeqS (FoldPhase h k) 0.
Proof.
  intros h k. unfold ZeqS, FoldPhase. exact (booleq_refl true).
Defined.

Theorem FoldPhase_fxval_zero : forall h k : Z, QeqS (FxVal (FoldPhase h k)) 0.
Proof.
  intros h k. unfold QeqS, FoldPhase. exact (booleq_refl true).
Defined.

Theorem FoldPhase_clock_wire :
  prod (ZeqS (FoldPhase 1 1) 0)
       (prod (ZeqS (FoldPhase 1 2) 0) (ZeqS (FoldPhase 1 3) 0)).
Proof.
  split.
  - exact (booleq_refl true).
  - split.
    + exact (booleq_refl true).
    + exact (booleq_refl true).
Defined.

(* ------------------------------------------------------------------------- *)
(* Section 6. Joint key-and-phase wiring face. PhaseKeyWire consumes the     *)
(* placeholder through the fixed-point scale into the square-grade key; at   *)
(* the placeholder-0 face the composition is the zero point of the carrier,  *)
(* and the product face over the three wired clock rows stays at zero.       *)
(* ------------------------------------------------------------------------- *)

Definition PhaseKeyWire (h k : Z) : Q :=
  M2SQ (FxVal (FoldPhase h k)) (FxVal (FoldPhase h k)).

Definition PhaseKeyRowList (h : Z) : list Q :=
  cons (PhaseKeyWire h 1) (cons (PhaseKeyWire h 2) (cons (PhaseKeyWire h 3) nil)).

Theorem PhaseKeyWire_placeholder_zero : forall h k : Z, QeqS (PhaseKeyWire h k) 0.
Proof.
  intros h k. unfold QeqS, PhaseKeyWire, FoldPhase. exact (booleq_refl true).
Defined.

Theorem ProdM2_phase_wire_zero : forall h : Z, QeqS (ProdM2 (PhaseKeyRowList h)) 0.
Proof.
  intros h. unfold QeqS, PhaseKeyRowList, PhaseKeyWire, FoldPhase.
  exact (booleq_refl true).
Defined.

(* ------------------------------------------------------------------------- *)
(* Section 7. Extraction face: the .ml/.mli pair carries the key functions   *)
(* and the certified row witnesses with zero Obj.magic.                      *)
(* ------------------------------------------------------------------------- *)

Extraction "C0_TrigFx96_Wire.ml"
  M2SQ ProdM2 MuInfSq RowM2List PhaseKeyWire PhaseKeyRowList FoldPhase FxVal
  M2_1 M2_2 M2_3 MeanRe_1 MeanIm_1 MeanRe_2 MeanIm_2 MeanRe_3 MeanIm_3.

(* ------------------------------------------------------------------------- *)
(* Section 8. Assumption audit face: every theorem reports Closed under      *)
(* the global context (counted by the certificate runner).                   *)
(* ------------------------------------------------------------------------- *)

Print Assumptions M2SQ_row_1.
Print Assumptions M2SQ_row_2.
Print Assumptions M2SQ_row_3.
Print Assumptions ProdM2_nil_one.
Print Assumptions ProdM2_cons_face.
Print Assumptions ProdM2_row_product.
Print Assumptions ProdM2_row_band.
Print Assumptions MuInfSq_alias.
Print Assumptions MuInfSq_pair_tower.
Print Assumptions MuInfSq_triple_tower.
Print Assumptions FoldPhase_zero_face.
Print Assumptions FoldPhase_fxval_zero.
Print Assumptions FoldPhase_clock_wire.
Print Assumptions PhaseKeyWire_placeholder_zero.
Print Assumptions ProdM2_phase_wire_zero.
