(* ========================================================================= *)
(* Mission.        General-form fold-phase value face for the certified      *)
(*                 2^96 fixed-point trigonometric value carrier: the R-1     *)
(*                 canon residue h*P(k)*16^(-k) mod D(k) as an extractable   *)
(*                 pure-Set computation face over the certified PhaseP and   *)
(*                 PhaseD polynomials, with the band face, the fold-back     *)
(*                 general form (the residue times 16^k returns the direct   *)
(*                 numerator face), the placeholder-0 alignment at h = 0,    *)
(*                 and the certified clock-row instances k = 1, 2, 3.        *)
(* Dependencies.   Rocq Stdlib (Bool, PeanoNat, ZArith, QArith, Qpower,      *)
(*                 Qabs, Lia, Extraction) and the certified carrier leaf     *)
(*                 C0_TrigFx96 (PhaseP, PhaseD, FoldPhase, FxVal, Set        *)
(*                 comparators) with the wiring leaf C0_TrigFx96_Wire.       *)
(* References.     Kernel tt_core.py lines 7-8 (P and D polynomials, md5     *)
(*                 0b40b0648facd1ab6bcdb0a0aa00e47e); C0_TrigFx96 section 3  *)
(*                 folded-phase canon comment; C0_TrigFx96_Wire section 5    *)
(*                 placeholder-0 wiring faces.                               *)
(* Constructivity. Zero axioms, zero Prop statements, pure Set carriers      *)
(*                 (ZeqS, ZleS, ZltS, QleS, prod), every definition and      *)
(*                 proof Defined (transparent).                              *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes           *)
(*                 -Q . "" C0_TrigFx96.v, then the same command on           *)
(*                 C0_TrigFx96_Wire.v and on this leaf (single process,      *)
(*                 thermal-wrapped).                                         *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat ZArith QArith Qpower Qabs Lia.
From Stdlib Require Import Extraction.

Require Import C0_TrigFx96.
Require Import C0_TrigFx96_Wire.

Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* Section 1. Computation faces (all extractable, structurally recursive).   *)
(* ------------------------------------------------------------------------- *)

(* Half-carrier modular inverse of 2 for an odd modulus: 2 * Inv2Mod d       *)
(* equals d + 1 exactly, so Inv2Mod d is the canonical representative of     *)
(* the inverse of 2 modulo d.                                               *)
Definition Inv2Mod (d : Z) : Z := (d + 1) / 2.

(* Iterated modular multiplication face: MulModIter a x d n computes         *)
(* x * a^n mod d with one multiplication and one reduction per step          *)
(* (structural recursion on the step count, no recomputation inside maps).   *)
Fixpoint MulModIter (a x d : Z) (n : nat) : Z :=
  match n with
  | O => x mod d
  | S m => (a * MulModIter a x d m) mod d
  end.

(* Fold-phase general-form computation face: FoldPhaseGen h k computes the   *)
(* R-1 canon residue h * P(k) * 16^(-k) mod D(k); the negative modular       *)
(* power rides the half-carrier inverse, since Inv2Mod d ^ (4 * k) is the    *)
(* inverse of 16^k modulo the odd modulus D(k).                              *)
Definition FoldPhaseGen (h k : Z) : Z :=
  MulModIter (Inv2Mod (PhaseD k)) (h * PhaseP k) (PhaseD k) (4 * Z.to_nat k).

(* ------------------------------------------------------------------------- *)
(* Section 2. Face laws: the iterated face equals the power face, and the    *)
(* half-carrier inverse pairs with 2 modulo the certified odd modulus.       *)
(* ------------------------------------------------------------------------- *)

Theorem MulModIter_face : forall (n : nat) (a x d : Z),
  ZltS 0 d -> ZeqS (MulModIter a x d n) ((x * a ^ Z.of_nat n) mod d).
Proof.
  intros n a x d Hd0.
  pose proof (BoolEq_true_inv (Z.ltb 0 d) Hd0) as Hb.
  pose proof (proj1 (Z.ltb_lt 0 d) Hb) as Hd.
  assert (Hne : d <> 0) by lia.
  induction n as [| m IH].
  - change (MulModIter a x d 0) with (x mod d).
    change (Z.of_nat 0) with 0.
    change (a ^ 0) with 1.
    rewrite Z.mul_1_r.
    unfold ZeqS. rewrite Z.eqb_refl. exact (booleq_refl true).
  - assert (Heq : (a * MulModIter a x d m) mod d
                = (x * a ^ Z.of_nat (S m)) mod d).
    { pose proof (BoolEq_true_inv
        (Z.eqb (MulModIter a x d m) ((x * a ^ Z.of_nat m) mod d)) IH) as HbI.
      apply (proj1 (Z.eqb_eq (MulModIter a x d m)
        ((x * a ^ Z.of_nat m) mod d))) in HbI.
      rewrite HbI.
      rewrite (Z.mul_mod_idemp_r a (x * a ^ Z.of_nat m) d) by lia.
      rewrite Nat2Z.inj_succ.
      rewrite Z.pow_succ_r by lia.
      f_equal. ring. }
    change (MulModIter a x d (S m)) with ((a * MulModIter a x d m) mod d).
    unfold ZeqS. rewrite Heq. rewrite Z.eqb_refl. exact (booleq_refl true).
Defined.

Theorem Inv2Mod_pair : forall k : Z, ZleS 1 k ->
  ZeqS ((2 * Inv2Mod (PhaseD k)) mod (PhaseD k)) 1.
Proof.
  intros k Hk.
  pose proof (BoolEq_true_inv (Z.leb 1 k) Hk) as Hb.
  pose proof (proj1 (Z.leb_le 1 k) Hb) as Hk1.
  assert (Ha1 : 9 <= 8 * k + 1) by lia.
  assert (Ha2 : 3 <= 2 * k + 1) by lia.
  assert (Ha3 : 13 <= 8 * k + 5) by lia.
  assert (Ha4 : 7 <= 4 * k + 3) by lia.
  assert (Hb1 : 27 <= (8 * k + 1) * (2 * k + 1)).
  { replace 27 with (9 * 3) by lia. apply Z.mul_le_mono_nonneg; lia. }
  assert (Hb2 : 351 <= (8 * k + 1) * (2 * k + 1) * (8 * k + 5)).
  { replace 351 with (27 * 13) by lia. apply Z.mul_le_mono_nonneg; lia. }
  assert (Hb3 : 2457 <= (8 * k + 1) * (2 * k + 1) * (8 * k + 5) * (4 * k + 3)).
  { replace 2457 with (351 * 7) by lia. apply Z.mul_le_mono_nonneg; lia. }
  assert (Hd1lt : 1 < PhaseD k).
  { unfold PhaseD. lia. }
  assert (HL1 : 2 * Inv2Mod (PhaseD k) = PhaseD k + 1).
  { unfold Inv2Mod.
    assert (H2 : (2 : Z) <> 0) by lia.
    pose proof (Z.div_mod (PhaseD k + 1) 2 H2) as Hdm.
    assert (Hm2 : (PhaseD k + 1) mod 2 = 0).
    { rewrite Z.add_mod by lia.
      pose proof (BoolEq_true_inv (Z.eqb (PhaseD k mod 2) 1)
        (PhaseD_odd k)) as Hbo.
      pose proof (proj1 (Z.eqb_eq (PhaseD k mod 2) 1) Hbo) as Hodd.
      rewrite Hodd. change (1 mod 2) with 1. reflexivity. }
    lia. }
  unfold ZeqS. rewrite HL1.
  assert (Hm : (PhaseD k + 1) mod (PhaseD k) = 1).
  { replace (PhaseD k + 1) with (1 + 1 * PhaseD k) by ring.
    rewrite Z.mod_add by lia.
    rewrite Z.mod_small by lia.
    reflexivity. }
  rewrite Hm. exact (booleq_refl true).
Defined.

(* ------------------------------------------------------------------------- *)
(* Section 3. Fold-back general form: one step of the half-carrier inverse   *)
(* is undone by one factor 16 (the pair 16 * Inv2Mod^4 is 1 modulo the odd   *)
(* modulus), so folding forward by Inv2Mod for 4*n steps and back by 16 for  *)
(* n steps returns the direct numerator face.                                *)
(* ------------------------------------------------------------------------- *)

Theorem FoldBack_face : forall (n : nat) (X d : Z),
  ZltS 0 d -> ZeqS (d mod 2) 1 ->
  ZeqS ((X * Inv2Mod d ^ (4 * Z.of_nat n) * 16 ^ Z.of_nat n) mod d) (X mod d).
Proof.
  intros n X d Hd0 Hodd.
  pose proof (BoolEq_true_inv (Z.ltb 0 d) Hd0) as Hb.
  pose proof (proj1 (Z.ltb_lt 0 d) Hb) as Hd.
  pose proof (BoolEq_true_inv (Z.eqb (d mod 2) 1) Hodd) as Hbo.
  pose proof (proj1 (Z.eqb_eq (d mod 2) 1) Hbo) as Hodd'.
  assert (Hne : d <> 0) by lia.
  assert (HL1 : 2 * Inv2Mod d = d + 1).
  { unfold Inv2Mod.
    assert (H2 : (2 : Z) <> 0) by lia.
    pose proof (Z.div_mod (d + 1) 2 H2) as Hdm.
    assert (Hm2 : (d + 1) mod 2 = 0).
    { rewrite Z.add_mod by lia. rewrite Hodd'.
      change (1 mod 2) with 1. reflexivity. }
    lia. }
  assert (Hd1 : (d + 1) mod d = 1 mod d).
  { replace (d + 1) with (1 + 1 * d) by ring.
    rewrite Z.mod_add by lia. reflexivity. }
  assert (HS1 : ((d + 1) * (d + 1)) mod d = 1 mod d).
  { rewrite <- (Z.mul_mod_idemp_l (d + 1) (d + 1) d) by lia.
    rewrite <- (Z.mul_mod_idemp_r ((d + 1) mod d) (d + 1) d) by lia.
    rewrite !Hd1.
    rewrite (Z.mul_mod_idemp_l 1 (1 mod d) d) by lia.
    rewrite (Z.mul_mod_idemp_r 1 1 d) by lia.
    reflexivity. }
  assert (Hp4 : forall a : Z, a ^ 4 = a * a * a * a).
  { intros a.
    change (a ^ 4) with (a ^ (2 + 2)).
    rewrite Z.pow_add_r by lia.
    change (a ^ 2) with (a ^ (1 + 1)).
    rewrite Z.pow_add_r by lia.
    rewrite !Z.pow_1_r. ring. }
  assert (HLs : (16 * Inv2Mod d * Inv2Mod d * Inv2Mod d * Inv2Mod d) mod d
              = 1 mod d).
  { assert (Hq : 16 * Inv2Mod d * Inv2Mod d * Inv2Mod d * Inv2Mod d
               = (2 * Inv2Mod d) * (2 * Inv2Mod d)
                 * (2 * Inv2Mod d) * (2 * Inv2Mod d)) by ring.
    rewrite Hq. rewrite !HL1.
    replace ((d + 1) * (d + 1) * (d + 1) * (d + 1))
      with (((d + 1) * (d + 1)) * ((d + 1) * (d + 1))) by ring.
    rewrite <- (Z.mul_mod_idemp_l ((d + 1) * (d + 1)) ((d + 1) * (d + 1)) d)
      by lia.
    rewrite <- (Z.mul_mod_idemp_r ((d + 1) * (d + 1) mod d)
      ((d + 1) * (d + 1)) d) by lia.
    rewrite !HS1.
    rewrite (Z.mul_mod_idemp_l 1 (1 mod d) d) by lia.
    rewrite (Z.mul_mod_idemp_r 1 1 d) by lia.
    reflexivity. }
  induction n as [| m IH].
  - change (4 * Z.of_nat 0) with 0.
    change (Z.of_nat 0) with 0.
    change (Inv2Mod d ^ 0) with 1.
    change (16 ^ 0) with 1.
    rewrite !Z.mul_1_r.
    unfold ZeqS. rewrite Z.eqb_refl. exact (booleq_refl true).
  - assert (Heq : ((X * Inv2Mod d ^ (4 * Z.of_nat (S m))
                     * 16 ^ Z.of_nat (S m)) mod d) = X mod d).
    { replace (4 * Z.of_nat (S m)) with (4 * Z.of_nat m + 4) by lia.
      rewrite Z.pow_add_r by lia.
      rewrite Nat2Z.inj_succ.
      rewrite Z.pow_succ_r by lia.
      assert (Hstep : X * (Inv2Mod d ^ (4 * Z.of_nat m) * Inv2Mod d ^ 4)
                        * (16 * 16 ^ Z.of_nat m)
                      = (X * Inv2Mod d ^ (4 * Z.of_nat m) * 16 ^ Z.of_nat m)
                        * (16 * Inv2Mod d ^ 4)) by ring.
      rewrite Hstep.
      assert (Hcong : ((X * Inv2Mod d ^ (4 * Z.of_nat m) * 16 ^ Z.of_nat m)
                        * (16 * Inv2Mod d ^ 4)) mod d
                      = (X * (16 * Inv2Mod d ^ 4)) mod d).
      { rewrite <- (Z.mul_mod_idemp_l
          (X * Inv2Mod d ^ (4 * Z.of_nat m) * 16 ^ Z.of_nat m)
          (16 * Inv2Mod d ^ 4) d) by lia.
        pose proof (BoolEq_true_inv
          (Z.eqb ((X * Inv2Mod d ^ (4 * Z.of_nat m) * 16 ^ Z.of_nat m) mod d)
                 (X mod d)) IH) as HbI.
        apply (proj1 (Z.eqb_eq
          ((X * Inv2Mod d ^ (4 * Z.of_nat m) * 16 ^ Z.of_nat m) mod d)
          (X mod d))) in HbI.
        rewrite HbI.
        rewrite (Z.mul_mod_idemp_l X (16 * Inv2Mod d ^ 4) d) by lia.
        reflexivity. }
      rewrite Hcong.
      rewrite <- (Z.mul_mod_idemp_r X (16 * Inv2Mod d ^ 4) d) by lia.
      replace (16 * Inv2Mod d ^ 4)
        with (16 * Inv2Mod d * Inv2Mod d * Inv2Mod d * Inv2Mod d) by ring.
      rewrite HLs.
      rewrite (Z.mul_mod_idemp_r X 1 d) by lia.
      rewrite Z.mul_1_r.
      reflexivity. }
    unfold ZeqS. rewrite Heq. rewrite Z.eqb_refl. exact (booleq_refl true).
Defined.

(* ------------------------------------------------------------------------- *)
(* Section 4. Certified value faces of the fold-phase general form.          *)
(* ------------------------------------------------------------------------- *)

Theorem FoldPhaseGen_band : forall h k : Z, ZleS 1 k ->
  prod (ZleS 0 (FoldPhaseGen h k)) (ZltS (FoldPhaseGen h k) (PhaseD k)).
Proof.
  intros h k Hk.
  pose proof (BoolEq_true_inv (Z.leb 1 k) Hk) as Hb.
  pose proof (proj1 (Z.leb_le 1 k) Hb) as Hk1.
  pose proof (BoolEq_true_inv (Z.ltb 0 (PhaseD k))
    (PhaseD_pos k Hk)) as Hb2.
  pose proof (proj1 (Z.ltb_lt 0 (PhaseD k)) Hb2) as Hd.
  assert (Hne : PhaseD k <> 0) by lia.
  pose proof (BoolEq_true_inv
    (Z.eqb (MulModIter (Inv2Mod (PhaseD k)) (h * PhaseP k) (PhaseD k)
             (4 * Z.to_nat k))
           (((h * PhaseP k) * Inv2Mod (PhaseD k)
              ^ Z.of_nat (4 * Z.to_nat k)) mod PhaseD k))
    (MulModIter_face (4 * Z.to_nat k) (Inv2Mod (PhaseD k)) (h * PhaseP k)
      (PhaseD k) (PhaseD_pos k Hk))) as Hb3.
  apply (proj1 (Z.eqb_eq
    (MulModIter (Inv2Mod (PhaseD k)) (h * PhaseP k) (PhaseD k) (4 * Z.to_nat k))
    (((h * PhaseP k) * Inv2Mod (PhaseD k)
       ^ Z.of_nat (4 * Z.to_nat k)) mod PhaseD k))) in Hb3.
  unfold FoldPhaseGen. split.
  - unfold ZleS. rewrite Hb3.
    pose proof (proj1 (Z.mod_pos_bound
      ((h * PhaseP k) * Inv2Mod (PhaseD k) ^ Z.of_nat (4 * Z.to_nat k))
      (PhaseD k) Hd)) as Hle.
    rewrite (proj2 (Z.leb_le 0
      (((h * PhaseP k) * Inv2Mod (PhaseD k) ^ Z.of_nat (4 * Z.to_nat k)) mod PhaseD k)) Hle).
    exact (booleq_refl true).
  - unfold ZltS. rewrite Hb3.
    pose proof (proj2 (Z.mod_pos_bound
      ((h * PhaseP k) * Inv2Mod (PhaseD k) ^ Z.of_nat (4 * Z.to_nat k))
      (PhaseD k) Hd)) as Hlt.
    rewrite (proj2 (Z.ltb_lt
      (((h * PhaseP k) * Inv2Mod (PhaseD k) ^ Z.of_nat (4 * Z.to_nat k)) mod PhaseD k) (PhaseD k)) Hlt).
    exact (booleq_refl true).
Defined.

Theorem FoldPhaseGen_roundtrip : forall h k : Z, ZleS 1 k ->
  ZeqS ((16 ^ k * FoldPhaseGen h k) mod (PhaseD k))
       ((h * PhaseP k) mod (PhaseD k)).
Proof.
  intros h k Hk.
  pose proof (BoolEq_true_inv (Z.leb 1 k) Hk) as Hb.
  pose proof (proj1 (Z.leb_le 1 k) Hb) as Hk1.
  pose proof (BoolEq_true_inv (Z.ltb 0 (PhaseD k))
    (PhaseD_pos k Hk)) as Hb2.
  pose proof (proj1 (Z.ltb_lt 0 (PhaseD k)) Hb2) as Hd.
  assert (Hne : PhaseD k <> 0) by lia.
  assert (Hk0 : 0 <= k) by lia.
  pose proof (BoolEq_true_inv
    (Z.eqb (MulModIter (Inv2Mod (PhaseD k)) (h * PhaseP k) (PhaseD k)
             (4 * Z.to_nat k))
           (((h * PhaseP k) * Inv2Mod (PhaseD k)
              ^ Z.of_nat (4 * Z.to_nat k)) mod PhaseD k))
    (MulModIter_face (4 * Z.to_nat k) (Inv2Mod (PhaseD k)) (h * PhaseP k)
      (PhaseD k) (PhaseD_pos k Hk))) as Hb3.
  apply (proj1 (Z.eqb_eq
    (MulModIter (Inv2Mod (PhaseD k)) (h * PhaseP k) (PhaseD k) (4 * Z.to_nat k))
    (((h * PhaseP k) * Inv2Mod (PhaseD k)
       ^ Z.of_nat (4 * Z.to_nat k)) mod PhaseD k))) in Hb3.
  assert (HE : Z.of_nat (4 * Z.to_nat k) = 4 * k).
  { rewrite Nat2Z.inj_mul. rewrite Z2Nat.id by lia. reflexivity. }
  rewrite HE in Hb3.
  pose proof (BoolEq_true_inv
    (Z.eqb (((h * PhaseP k) * Inv2Mod (PhaseD k)
              ^ (4 * Z.of_nat (Z.to_nat k)) * 16 ^ Z.of_nat (Z.to_nat k)) mod PhaseD k)
           ((h * PhaseP k) mod PhaseD k))
    (FoldBack_face (Z.to_nat k) (h * PhaseP k) (PhaseD k)
      (PhaseD_pos k Hk) (PhaseD_odd k))) as Hb4.
  apply (proj1 (Z.eqb_eq
    (((h * PhaseP k) * Inv2Mod (PhaseD k)
       ^ (4 * Z.of_nat (Z.to_nat k)) * 16 ^ Z.of_nat (Z.to_nat k)) mod PhaseD k)
    ((h * PhaseP k) mod PhaseD k))) in Hb4.
  rewrite Z2Nat.id in Hb4 by lia.
  unfold FoldPhaseGen. rewrite Hb3.
  rewrite (Z.mul_mod_idemp_r (16 ^ k)
    ((h * PhaseP k) * Inv2Mod (PhaseD k) ^ (4 * k)) (PhaseD k)) by lia.
  replace (16 ^ k * ((h * PhaseP k) * Inv2Mod (PhaseD k) ^ (4 * k)))
    with ((h * PhaseP k) * Inv2Mod (PhaseD k) ^ (4 * k) * 16 ^ k) by ring.
  rewrite Hb4.
  unfold ZeqS. rewrite Z.eqb_refl. exact (booleq_refl true).
Defined.

(* ------------------------------------------------------------------------- *)
(* Section 5. Placeholder-0 alignment: at h = 0 the general-form face        *)
(* returns the placeholder value of the carrier slot, and the wiring leaf    *)
(* pins the same placeholder face for all arguments.                         *)
(* ------------------------------------------------------------------------- *)

Theorem FoldPhaseGen_zero_h : forall k : Z, ZleS 1 k ->
  ZeqS (FoldPhaseGen 0 k) 0.
Proof.
  intros k Hk.
  pose proof (BoolEq_true_inv (Z.ltb 0 (PhaseD k))
    (PhaseD_pos k Hk)) as Hb2.
  pose proof (proj1 (Z.ltb_lt 0 (PhaseD k)) Hb2) as Hd.
  assert (Hne : PhaseD k <> 0) by lia.
  pose proof (BoolEq_true_inv
    (Z.eqb (MulModIter (Inv2Mod (PhaseD k)) (0 * PhaseP k) (PhaseD k)
             (4 * Z.to_nat k))
           (((0 * PhaseP k) * Inv2Mod (PhaseD k)
              ^ Z.of_nat (4 * Z.to_nat k)) mod PhaseD k))
    (MulModIter_face (4 * Z.to_nat k) (Inv2Mod (PhaseD k)) (0 * PhaseP k)
      (PhaseD k) (PhaseD_pos k Hk))) as Hb3.
  apply (proj1 (Z.eqb_eq
    (MulModIter (Inv2Mod (PhaseD k)) (0 * PhaseP k) (PhaseD k) (4 * Z.to_nat k))
    (((0 * PhaseP k) * Inv2Mod (PhaseD k)
       ^ Z.of_nat (4 * Z.to_nat k)) mod PhaseD k))) in Hb3.
  unfold FoldPhaseGen. rewrite Hb3.
  repeat rewrite Z.mul_0_l.
  rewrite Z.mod_0_l by lia.
  unfold ZeqS. exact (booleq_refl true).
Defined.

Theorem FoldPhaseGen_zero_align : forall k : Z, ZleS 1 k ->
  prod (ZeqS (FoldPhaseGen 0 k) 0) (ZeqS (FoldPhase 0 k) 0).
Proof.
  intros k Hk. split.
  - apply FoldPhaseGen_zero_h. exact Hk.
  - exact (FoldPhase_zero_face 0 k).
Defined.

(* ------------------------------------------------------------------------- *)
(* Section 6. Certified clock-row instances k = 1, 2, 3 (the first three     *)
(* entries of the certified clock-order rows), the fixed-point scale face,   *)
(* and the closed witness values of the computation face.                    *)
(* ------------------------------------------------------------------------- *)

Theorem FoldPhaseGen_clock_rows :
  prod (ZeqS ((16 ^ 1 * FoldPhaseGen 1 1) mod (PhaseD 1))
              ((PhaseP 1) mod (PhaseD 1)))
       (prod (ZeqS ((16 ^ 2 * FoldPhaseGen 1 2) mod (PhaseD 2))
                   ((PhaseP 2) mod (PhaseD 2)))
             (ZeqS ((16 ^ 3 * FoldPhaseGen 1 3) mod (PhaseD 3))
                   ((PhaseP 3) mod (PhaseD 3)))).
Proof.
  split.
  - exact (FoldPhaseGen_roundtrip 1 1 (booleq_refl true)).
  - split.
    + exact (FoldPhaseGen_roundtrip 1 2 (booleq_refl true)).
    + exact (FoldPhaseGen_roundtrip 1 3 (booleq_refl true)).
Defined.

Theorem FoldPhaseGen_scale_rows :
  prod (QleS (Qabs (FxVal (FoldPhaseGen 1 1))) 1)
       (prod (QleS (Qabs (FxVal (FoldPhaseGen 1 2))) 1)
             (QleS (Qabs (FxVal (FoldPhaseGen 1 3))) 1)).
Proof.
  assert (Hp1 : QleS (Qabs (inject_Z (FoldPhaseGen 1 1))) (inject_Z FxScale)).
  { unfold QleS. vm_compute. exact (booleq_refl true). }
  assert (Hp2 : QleS (Qabs (inject_Z (FoldPhaseGen 1 2))) (inject_Z FxScale)).
  { unfold QleS. vm_compute. exact (booleq_refl true). }
  assert (Hp3 : QleS (Qabs (inject_Z (FoldPhaseGen 1 3))) (inject_Z FxScale)).
  { unfold QleS. vm_compute. exact (booleq_refl true). }
  split.
  - exact (FxVal_band (FoldPhaseGen 1 1) Hp1).
  - split.
    + exact (FxVal_band (FoldPhaseGen 1 2) Hp2).
    + exact (FxVal_band (FoldPhaseGen 1 3) Hp3).
Defined.

Theorem FoldPhaseGen_witness_rows :
  prod (ZeqS (FoldPhaseGen 1 1) 327)
       (prod (ZeqS (FoldPhaseGen 1 2) 13579)
             (ZeqS (FoldPhaseGen 1 3) 75605)).
Proof.
  vm_compute.
  exact (pair (booleq_refl true) (pair (booleq_refl true) (booleq_refl true))).
Defined.

(* ------------------------------------------------------------------------- *)
(* Section 7. Extraction face: the computation faces carry the .ml side      *)
(* with zero Obj.magic (pure Z and nat data).                                *)
(* ------------------------------------------------------------------------- *)

Extraction "C0_FoldPhase_Gen.ml" Inv2Mod MulModIter FoldPhaseGen.

(* ------------------------------------------------------------------------- *)
(* Section 8. Assumption audit face: every theorem reports Closed under      *)
(* the global context (counted by the certificate runner).                   *)
(* ------------------------------------------------------------------------- *)

Print Assumptions MulModIter_face.
Print Assumptions Inv2Mod_pair.
Print Assumptions FoldBack_face.
Print Assumptions FoldPhaseGen_band.
Print Assumptions FoldPhaseGen_roundtrip.
Print Assumptions FoldPhaseGen_zero_h.
Print Assumptions FoldPhaseGen_zero_align.
Print Assumptions FoldPhaseGen_clock_rows.
Print Assumptions FoldPhaseGen_scale_rows.
Print Assumptions FoldPhaseGen_witness_rows.
