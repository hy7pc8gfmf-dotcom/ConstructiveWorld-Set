(* ========================================================================= *)
(* Ticket:         J-wave POST-20261208, seat ps2-cast-trig, cast item cc7-1. *)
(* Mission:        Single-leaf carrier cast for the three keyed carriers      *)
(*                 M2SQ / MuInfSq / ProdM2 of the PCLS-v2 check face, riding  *)
(*                 a 2^96 fixed-point sin/cos scale and the pure-loop phase   *)
(*                 canon n_k = (P/g) * 16^(-k) mod M (R-1 reduced form), with *)
(*                 the byte-anchor driver face at turns e(0), e(1/4), e(1/2). *)
(* Statement faces: BoolEq reflection; fixed-point scale SCz; quart sin/cos   *)
(*                 carriers; pure-loop phase step/chain/inverse-step faces;   *)
(*                 square-grade carriers M2SQ / MuInfSq / ProdM2; the three   *)
(*                 byte-anchor driver theorems; extraction and assumption     *)
(*                 audit faces.                                               *)
(* Source routing: carrier form template C0_SetOrderQ.v (pinormal-20261204);  *)
(*                 frozen kernel tt_core.py (md5 0b40b0648facd1ab6bcdb0a0aa00 *)
(*                 e47e, measured values in ps2_cast_trig_anchor_out.json);   *)
(*                 SHARED-POST-20261208.md section 0 (phase canon, R-1) and   *)
(*                 section 2 seat row cc7-1; cc7-pclsv2.md GAP-[SCHED]-1.     *)
(* Dependencies:   Rocq Stdlib only (Bool, PeanoNat, PArith, NArith, ZArith,  *)
(*                 QArith, Qpower, Qabs, Qround, Qminmax, Lia, Lqa).          *)
(* Constructivity: Zero assumption imports, zero Prop statements, zero Reals, zero        *)
(*                 vm casts, all definitions and proofs Defined.              *)
(* Build:          coqc CC71_TrigCarriers.v (thermal-wrapped, one process).   *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat PArith NArith ZArith QArith Qpower Qabs Qround Qminmax Lia Lqa.
From Stdlib Require Import Extraction.

Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* Section 1. Monomorphic boolean reflection carrier (C0 form, lines 21-49). *)
(* ------------------------------------------------------------------------- *)

Inductive BoolEq (x : bool) : bool -> Set :=
| booleq_refl : BoolEq x x.

Definition BoolEq_dec (b : bool) : sum (BoolEq b true) (BoolEq b false) :=
  match b with
  | true  => inl (booleq_refl true)
  | false => inr (booleq_refl false)
  end.

(* ------------------------------------------------------------------------- *)
(* Section 2. The 2^96 fixed-point scale. The decimal literal is the value   *)
(* measured from the frozen kernel (ps2_cast_trig_anchor_out.json); the      *)
(* equality with 2^96 is closed inside the kernel by computation.            *)
(* ------------------------------------------------------------------------- *)

Definition SCz : Z := 79228162514264337593543950336.
Definition SCzPow : Z := (2 ^ 96)%Z.

Definition ZleS (x y : Z) : Set := BoolEq (Z.leb x y) true.
Definition ZeqS (x y : Z) : Set := BoolEq (Z.eqb x y) true.

Theorem SCz_scale_ok : ZeqS SCz SCzPow.
Proof. exact (booleq_refl true). Defined.

Theorem SCz_pos : ZleS 0 SCz.
Proof. exact (booleq_refl true). Defined.

(* ------------------------------------------------------------------------- *)
(* Section 3. Quart-turn sin/cos carriers on the fixed-point scale. The      *)
(* domain of the driver face is the non-negative quart grid num = 0,1,2      *)
(* (turns e(0), e(1/4), e(1/2)); larger domains are a downstream ticket.     *)
(* The values at grid points are exact integers (sin and cos at quarter-turn *)
(* multiples are 0 or plus/minus one), carried on the SCz scale.             *)
(* ------------------------------------------------------------------------- *)

Definition QuartSin (num : Z) : Z :=
  if Z.eqb (Z.modulo num 2) 0
  then 0
  else if Z.eqb (Z.modulo num 4) 1 then SCz else (- SCz)%Z.

Definition QuartCos (num : Z) : Z :=
  if Z.eqb (Z.modulo num 2) 0
  then (if Z.eqb (Z.modulo num 4) 0 then SCz else (- SCz)%Z)
  else 0.

(* ------------------------------------------------------------------------- *)
(* Section 4. Byte-anchor driver face: the three known points measured on    *)
(* the frozen kernel sin_cos_turns are (0, SCz), (SCz, 0), (0, -SCz); the    *)
(* carrier values at the same points are closed equal by computation.        *)
(* ------------------------------------------------------------------------- *)

Theorem Anchor_e0 :
  prod (BoolEq (Z.eqb (QuartSin 0) 0) true)
       (BoolEq (Z.eqb (QuartCos 0) SCz) true).
Proof.
  split.
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

Theorem Anchor_e14 :
  prod (BoolEq (Z.eqb (QuartSin 1) SCz) true)
       (BoolEq (Z.eqb (QuartCos 1) 0) true).
Proof.
  split.
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

Theorem Anchor_e12 :
  prod (BoolEq (Z.eqb (QuartSin 2) 0) true)
       (BoolEq (Z.eqb (QuartCos 2) (- SCz)%Z) true).
Proof.
  split.
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

(* ------------------------------------------------------------------------- *)
(* Section 5. Pure-loop phase canon faces (R-1 reduced form n_k = (P/g) *    *)
(* 16^(-k) mod M, g = gcd(P, D) reduced before folding). The forward 16-step *)
(* chain PhChain16 and the inverse-step face PhNeg16 are definitional        *)
(* carriers; the window identity (16^T = 1 mod M turning the window shift    *)
(* into the inverse step) is an idea-grade note registered as a gap, and     *)
(* only the clock-0 instance values are closed here (M = 15, T_0 = 1).       *)
(* ------------------------------------------------------------------------- *)

Definition PhRed (x M : Z) : Z := Z.modulo x M.

Definition PhStep16 (n M : Z) : Z := Z.modulo (n * 16) M.

Fixpoint PhChain16 (n M : Z) (k : nat) : Z :=
  match k with
  | O => PhRed n M
  | S k' => PhStep16 (PhChain16 n M k') M
  end.

Definition PhNeg16 (pg T M : Z) (k : Z) : Z :=
  Z.modulo (pg * (16 ^ (T - k))%Z) M.

Theorem Phase_clock0_canon : ZeqS (PhRed 47 15) 2.
Proof. exact (booleq_refl true). Defined.

Theorem Phase_loop_chain :
  prod (ZeqS (PhChain16 2 15 0) 2)
       (ZeqS (PhChain16 2 15 2) 2).
Proof.
  split.
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

Theorem Phase_negstep_loop :
  prod (ZeqS (PhNeg16 47 1 15 0) 2)
       (ZeqS (PhNeg16 47 1 15 1) 2).
Proof.
  split.
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

(* ------------------------------------------------------------------------- *)
(* Section 6. Square-grade carriers of the PCLS-v2 check face (cc7-pclsv2    *)
(* verdict one: the square-grade face is the exact carrier face on Q).       *)
(* M2SQ is the squared-modulus face |mean|^2 = re^2 + im^2; ProdM2 is the    *)
(* product face of per-clock squared moduli; MuInfSq is the cluster          *)
(* squared-modulus face, carried as the explicit square-grade alias of       *)
(* ProdM2 (the E2 product-tower identity in square grade). The fixed-point   *)
(* scale enters through NormQ, the normalization face v / SCz.               *)
(* ------------------------------------------------------------------------- *)

Open Scope Q_scope.

Definition NormQ (v : Z) : Q := Qmult (inject_Z v) (Qinv (inject_Z SCz)).

Definition M2SQ (mre mim : Q) : Q := mre * mre + mim * mim.

Fixpoint ProdM2 (l : list Q) : Q :=
  match l with
  | nil => 1
  | cons m2 r => m2 * ProdM2 r
  end.

Definition MuInfSq (l : list Q) : Q := ProdM2 l.

Definition QeqS (x y : Q) : Set := BoolEq (Qeq_bool x y) true.
Definition QleS (x y : Q) : Set := BoolEq (Qle_bool x y) true.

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

(* The three anchor points normalize to unit modulus on the fixed-point     *)
(* scale, so the square-grade carrier evaluates to 1 on the anchor triple:  *)
(* the sin/cos carrier and the three keys meet in one computation face.     *)

Definition AnchorM2List : list Q :=
  cons (M2SQ (NormQ (QuartSin 0)) (NormQ (QuartCos 0)))
    (cons (M2SQ (NormQ (QuartSin 1)) (NormQ (QuartCos 1)))
      (cons (M2SQ (NormQ (QuartSin 2)) (NormQ (QuartCos 2))) nil)).

Theorem M2SQ_e14_unit : QeqS (M2SQ (NormQ (QuartSin 1)) (NormQ (QuartCos 1))) 1.
Proof. exact (booleq_refl true). Defined.

Theorem M2SQ_e12_nonneg : QleS 0 (M2SQ (NormQ (QuartSin 2)) (NormQ (QuartCos 2))).
Proof. exact (booleq_refl true). Defined.

Theorem ProdM2_anchor_unit : QeqS (ProdM2 AnchorM2List) 1.
Proof. exact (booleq_refl true). Defined.

Theorem MuInfSq_alias_anchor : QeqS (MuInfSq AnchorM2List) (ProdM2 AnchorM2List).
Proof. exact (booleq_refl true). Defined.

(* ------------------------------------------------------------------------- *)
(* Section 7. Extraction face (the .ml/.mli pair must carry zero Obj.magic). *)
(* ------------------------------------------------------------------------- *)

Extraction "CC71_TrigCarriers.ml"
  QuartSin QuartCos PhRed PhStep16 PhChain16 PhNeg16 NormQ M2SQ ProdM2 MuInfSq.

(* ------------------------------------------------------------------------- *)
(* Section 8. Assumption audit face: every theorem above must report Closed  *)
(* under the global context (counted by the gate runner).                    *)
(* ------------------------------------------------------------------------- *)

Print Assumptions SCz_scale_ok.
Print Assumptions SCz_pos.
Print Assumptions Anchor_e0.
Print Assumptions Anchor_e14.
Print Assumptions Anchor_e12.
Print Assumptions Phase_clock0_canon.
Print Assumptions Phase_loop_chain.
Print Assumptions Phase_negstep_loop.
Print Assumptions ProdM2_nil_one.
Print Assumptions ProdM2_cons_face.
Print Assumptions M2SQ_e14_unit.
Print Assumptions M2SQ_e12_nonneg.
Print Assumptions ProdM2_anchor_unit.
Print Assumptions MuInfSq_alias_anchor.
