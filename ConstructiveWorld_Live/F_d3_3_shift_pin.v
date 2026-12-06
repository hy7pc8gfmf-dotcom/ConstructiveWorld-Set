(* ========================================================================= *)
(* F_d3_3_shift_pin.v                                                        *)
(* Mission.        d3 mirror shape-A3 face: the shift pin {0,1} derived      *)
(*                 one-way from the sharp-extinction band (C-RV2         *)
(*                 conclusion side).  With the post-addend window fraction   *)
(*                 En/Hd bounded by the pre-addend fraction Hn/Hd plus the   *)
(*                 tail Tn/Td (displacement slot), the sharp extinction      *)
(*                 band floor(16^W * T_(j+1)) = 0 pins the window shift      *)
(*                 readE - readR into {0,1}: Nat.leb (shiftW W j) 1 = true.  *)
(* Statement faces: BoolEq/NatLeS over nat, Z slot premises; no Coq.Reals,  *)
(*                 no bare Prop on statement faces, W kept parametric.      *)
(* Dependencies.   C0_SetOrderQ, pn0_carrier_toolbox,                     *)
(*                 F_d3_2_extinction_sharp; Stdlib Bool PeanoNat NArith   *)
(*                 ZArith QArith Lia; Extraction.                         *)
(* Constructivity. Set-carried BoolEq/NatLeS faces only; no Coq.Reals;    *)
(*                 proofs end Defined; kernel-closed (Print Assumptions   *)
(*                 reads clean).                                          *)
(* Source routing: d3-mirror-contraction.md A3 (one-way derivation of       *)
(*                 C-RV2); sharp form per the wave shared protocol; consumes *)
(*                 F_d3_2_extinction_sharp (same wave, DAG edge).           *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes          *)
(*                 -Q <sandbox root> ""          *)
(*                 F_d3_3_shift_pin.v                                       *)
(* Registration:   wave nmath-exec ticket f2 leaf 3; consumes      *)
(*                 C0_SetOrderQ + pn0_carrier_toolbox + F_d3_2_extinction_  *)
(*                 sharp (green, this wave).                                *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Lia.
Require Import C0_SetOrderQ pn0_carrier_toolbox F_d3_2_extinction_sharp.
From Stdlib Require Import Extraction.

Open Scope Z_scope.

(* The window reads over a common denominator Hd (positive): readR is the  *)
(* pre-addend read floor(16^W * Hn/Hd), readE the post-addend read         *)
(* floor(16^W * En/Hd), and shiftW their nat difference.                   *)

Definition readR (Hn : nat -> Z) (Hd : nat -> positive) (W j : nat) : nat :=
  Z.to_nat (Z.div (pow16z W * Hn j) (Z.pos (Hd j))).

Definition readE (En : nat -> Z) (Hd : nat -> positive) (W j : nat) : nat :=
  Z.to_nat (Z.div (pow16z W * En j) (Z.pos (Hd j))).

Definition shiftW (En Hn : nat -> Z) (Hd : nat -> positive) (W j : nat) : nat :=
  readE En Hd W j - readR Hn Hd W j.

(* Floor-arithmetic: a nonnegative numerator sits above its floor times    *)
(* the denominator and strictly below (floor + 1) times it.                *)
Lemma zdiv_floor_above : forall a d : Z, (0 < d)%Z ->
  (a < (Z.div a d + 1) * d)%Z.
Proof.
  intros a d Hd0.
  assert (Hdne : d <> 0%Z) by lia.
  pose proof (Z.div_mod a d Hdne) as Hdm.
  pose proof (Z.mod_pos_bound a d Hd0) as Hmod.
  lia.
Defined.

Lemma zdiv_floor_bounds : forall a d : Z, (0 <= a)%Z -> (0 < d)%Z ->
  (Z.div a d * d <= a)%Z /\ (a < (Z.div a d + 1) * d)%Z.
Proof.
  intros a d Ha Hd0.
  assert (Hdne : d <> 0%Z) by lia.
  pose proof (Z.div_mod a d Hdne) as Hdm.
  pose proof (Z.mod_pos_bound a d Hd0) as Hmod.
  split; lia.
Defined.

(* Floor additivity: for nonnegative a, b, c and positive d, e with        *)
(* a*e <= b*e + c*d, the a-floor is at most the b-floor plus the c-floor   *)
(* plus one.                                                               *)
Lemma zdiv_add_le : forall a b c d e : Z,
  (0 <= a)%Z -> (0 <= b)%Z -> (0 <= c)%Z -> (0 < d)%Z -> (0 < e)%Z ->
  (a * e <= b * e + c * d)%Z ->
  (Z.div a d <= Z.div b d + Z.div c e + 1)%Z.
Proof.
  intros a b c d e Ha Hb Hc Hd0 He0 Hsum.
  assert (Hdne : d <> 0%Z) by lia.
  assert (Hene : e <> 0%Z) by lia.
  pose proof (Z.div_mod b d Hdne) as Hbm.
  pose proof (Z.mod_pos_bound b d Hd0) as Hbm2.
  pose proof (Z.div_mod c e Hene) as Hce.
  pose proof (Z.mod_pos_bound c e He0) as Hce2.
  assert (Hb1 : (b < d * (Z.div b d + 1))%Z) by lia.
  assert (Hc1 : (c < e * (Z.div c e + 1))%Z) by lia.
  assert (Hm1 : (b * e < (d * (Z.div b d + 1)) * e)%Z)
    by exact (proj1 (Z.mul_lt_mono_pos_r e b (d * (Z.div b d + 1)) He0) Hb1).
  assert (Hm2 : (c * d < (e * (Z.div c e + 1)) * d)%Z)
    by exact (proj1 (Z.mul_lt_mono_pos_r d c (e * (Z.div c e + 1)) Hd0) Hc1).
  assert (Htot : (a * e < (d * (Z.div b d + 1)) * e
                       + (e * (Z.div c e + 1)) * d)%Z)
    by lia.
  assert (Hbr : ((d * (Z.div b d + 1)) * e
                 + (e * (Z.div c e + 1)) * d
                 = (d * (Z.div b d + Z.div c e + 2)) * e)%Z) by ring.
  rewrite Hbr in Htot.
  assert (Ha2 : (a < d * (Z.div b d + Z.div c e + 2))%Z)
    by exact (proj2 (Z.mul_lt_mono_pos_r e a (d * (b / d + c / e + 2)) He0) Htot).
  assert (Hltq : (Z.div a d < Z.div b d + Z.div c e + 2)%Z)
    by (apply Z.div_lt_upper_bound; [exact Hd0 | exact Ha2]).
  lia.
Defined.

(* The slot scaling lemma: the displacement inequality scales by any      *)
(* nonnegative k.                                                         *)
Lemma slot_scaled : forall k a b c d e : Z,
  (0 <= k)%Z -> (0 < e)%Z -> (0 < d)%Z ->
  (a * e <= b * e + c * d)%Z ->
  ((a * e) * k <= (b * e) * k + (c * d) * k)%Z.
Proof.
  intros k a b c d e Hk He0 Hd0 Hs.
  rewrite <- (Z.mul_add_distr_r (b * e) (c * d) k).
  rewrite (Z.mul_comm (a * e) k).
  rewrite (Z.mul_comm ((b * e) + (c * d)) k).
  apply Z.mul_le_mono_nonneg_l; [exact Hk | exact Hs].
Defined.

(* Section 2.  The shift pin theorem: the one-way derivation of C-RV2.    *)

Theorem F_d3_3_shift_pin :
  forall (En Hn : nat -> Z) (Hd : nat -> positive)
         (Tn : nat -> Z) (Td : nat -> positive),
    (forall n : nat, (0 <= En n)%Z) ->
    (forall n : nat, (1 <= n)%nat -> (Tn n * slotDen n < Z.pos (Td n))%Z) ->
    (forall n : nat, (0 <= Tn n)%Z) ->
    (forall n : nat, (En n * Z.pos (Td (S n))
                      <= Hn n * Z.pos (Td (S n)) + Tn (S n) * Z.pos (Hd n))%Z) ->
    forall W j : nat,
      NatLeS 2 W -> NatLeS (2 ^ (2 * W - 3)) (S (S j)) ->
      BoolEq (Nat.leb (shiftW En Hn Hd W j) 1%nat) true.
Proof.
  intros En Hn Hd Tn Td HEn0 Hbound Hnn Hdisp W j HW Hj.
  unfold shiftW, readE, readR.
  assert (HWb : Nat.leb 2 W = true) by (destruct HW; reflexivity).
  assert (HW2 : (2 <= W)%nat) by exact (proj1 (Nat.leb_le 2 W) HWb).
  assert (Hjb : Nat.leb (2 ^ (2 * W - 3)) (S (S j)) = true)
    by (destruct Hj; reflexivity).
  assert (Hg : (2 ^ (2 * W - 3) <= S (S j))%nat)
    by exact (proj1 (Nat.leb_le (2 ^ (2 * W - 3)) (S (S j))) Hjb).
  assert (Hslot1 : (1 <= S j)%nat) by lia.
  assert (H0X : (0 <= Z.div (pow16z W * Tn (S j)) (Z.pos (Td (S j))))%Z)
    by exact (Z.div_pos (pow16z W * Tn (S j)) (Z.pos (Td (S j)))
      (Z.mul_nonneg_nonneg (pow16z W) (Tn (S j))
        (Z.lt_le_incl 0 (pow16z W) (pow16z_pos W)) (Hnn (S j)))
      (Pos2Z.is_pos (Td (S j)))).
  set (Xs := Z.div (pow16z W * Tn (S j)) (Z.pos (Td (S j)))) in *.
  assert (Ezero : NeqS (Ewin Tn Td W j) 0%N)
    by exact (F_d3_2_extinction_sharp Tn Td Hbound Hnn W j HW Hj).
  assert (H0z : (0 <= 0%Z)%Z) by lia.
  assert (Hdpos : (0 < Z.pos (Hd j))%Z) by apply Pos2Z.is_pos.
  assert (Hge : (pow16z W <= slotDen (S j))%Z).
  { unfold slotDen.
    assert (Hzm0 : (0 <= Z.of_nat (2 ^ (2 * W - 3)))%Z) by apply Nat2Z.is_nonneg.
    assert (Hzj0 : (0 <= Z.of_nat (S (S j)))%Z) by apply Nat2Z.is_nonneg.
    assert (Hzlezj : (Z.of_nat (2 ^ (2 * W - 3)) <= Z.of_nat (S (S j)))%Z)
      by (apply Nat2Z.inj_le; exact Hg).
    assert (E1 : (Z.of_nat (2 ^ (2 * W - 3)) * Z.of_nat (2 ^ (2 * W - 3))
                  <= Z.of_nat (S (S j)) * Z.of_nat (2 ^ (2 * W - 3)))%Z)
      by (apply Z.mul_le_mono_nonneg_r; lia).
    assert (E2 : (Z.of_nat (S (S j)) * Z.of_nat (2 ^ (2 * W - 3))
                  <= Z.of_nat (S (S j)) * Z.of_nat (S (S j)))%Z)
      by (apply Z.mul_le_mono_nonneg_l; lia).
    assert (E3 : (Z.of_nat (2 ^ (2 * W - 3)) * Z.of_nat (2 ^ (2 * W - 3))
                  <= Z.of_nat (S (S j)) * Z.of_nat (S (S j)))%Z)
      by (apply Z.le_trans with (Z.of_nat (S (S j)) * Z.of_nat (2 ^ (2 * W - 3)));
          [exact E1 | exact E2]).
    rewrite (pow16z_sharp W HW2).
    apply Z.mul_le_mono_nonneg_l; [lia | exact E3]. }
  pose proof (Hbound (S j) Hslot1) as Hb.
  assert (HltD : (pow16z W * Tn (S j) < Z.pos (Td (S j)))%Z).
  { assert (HnnSj : (0 <= Tn (S j))%Z) by (apply Hnn; lia).
    assert (Hpm0 : (Tn (S j) * pow16z W <= Tn (S j) * slotDen (S j))%Z)
      by (apply Z.mul_le_mono_nonneg_l; [exact HnnSj | exact Hge]).
    rewrite (Z.mul_comm (Tn (S j)) (pow16z W)) in Hpm0.
    rewrite (Z.mul_comm (Tn (S j)) (slotDen (S j))) in Hpm0.
    rewrite (Z.mul_comm (Tn (S j)) (slotDen (S j))) in Hb.
    exact (Z.le_lt_trans (pow16z W * Tn (S j)) (slotDen (S j) * Tn (S j))
      (Z.pos (Td (S j))) Hpm0 Hb). }
  pose proof (Hdisp j) as Hdj.
  assert (HX : Xs = 0%Z).
  { pose proof (ctb_neq_elim _ _ Ezero) as HzN.
    unfold Ewin in HzN.
    fold Xs in HzN.
    exact (Z2N.inj Xs 0%Z H0X H0z HzN). }
  assert (He0 : (0 < Z.pos (Td (S j)))%Z) by apply Pos2Z.is_pos.
  assert (Hd0 : (0 < Z.pos (Hd j))%Z) by apply Pos2Z.is_pos.
  (* The scaled displacement chain, all monotone steps. *)
  assert (HTdpos : (0 < Z.pos (Td (S j)))%Z) by apply Pos2Z.is_pos.
  set (Xe := Z.div (pow16z W * En j) (Z.pos (Hd j))) in *.
  set (Xr := Z.div (pow16z W * Hn j) (Z.pos (Hd j))) in *.
  pose proof (zdiv_floor_bounds (pow16z W * En j) (Z.pos (Hd j))
    (Z.mul_nonneg_nonneg (pow16z W) (En j)
      (Z.lt_le_incl 0 (pow16z W) (pow16z_pos W)) (HEn0 j)) Hd0)
    as [Hfe1 Hfe2].
  pose proof (zdiv_floor_above (pow16z W * Hn j) (Z.pos (Hd j)) Hd0)
    as Hfr2.
  assert (Hf1 : ((Xe * Z.pos (Hd j)) * Z.pos (Td (S j))
                 <= (pow16z W * En j) * Z.pos (Td (S j)))%Z).
  { pose proof (Z.mul_le_mono_nonneg_l (Xe * (Z.pos (Hd j)))
      (pow16z W * En j) (Z.pos (Td (S j)))
      (Z.lt_le_incl 0 (Z.pos (Td (S j))) (Pos2Z.is_pos (Td (S j)))) Hfe1) as Hm.
    rewrite (Z.mul_comm (Z.pos (Td (S j))) (Xe * (Z.pos (Hd j)))) in Hm.
    rewrite (Z.mul_comm (Z.pos (Td (S j))) (pow16z W * En j)) in Hm.
    exact Hm. }
  assert (Hf2 : ((pow16z W * En j) * Z.pos (Td (S j))
                 <= ((pow16z W * Hn j) * Z.pos (Td (S j)))
                  + ((pow16z W * Tn (S j)) * Z.pos (Hd j)))%Z).
  { pose proof (slot_scaled (pow16z W) (En j) (Hn j) (Tn (S j))
      (Z.pos (Hd j)) (Z.pos (Td (S j)))
      (Z.lt_le_incl 0 (pow16z W) (pow16z_pos W)) HTdpos Hd0 Hdj) as Hscl.
    lia. }
  assert (Hf3 : ((pow16z W * Hn j) * Z.pos (Td (S j))
                 < ((Xr * (Z.pos (Hd j)) + Z.pos (Hd j)) * Z.pos (Td (S j))))%Z).
  { assert (Hgt : (pow16z W * Hn j < (Xr * (Z.pos (Hd j)) + Z.pos (Hd j)))%Z)
      by lia.
    apply Z.mul_lt_mono_pos_r with (n := (pow16z W * Hn j))
      (m := ((Xr * (Z.pos (Hd j)) + Z.pos (Hd j)))) (p := (Z.pos (Td (S j)))).
    - exact (Pos2Z.is_pos (Td (S j))).
    - exact Hgt. }
  assert (Hf4 : ((pow16z W * Tn (S j)) * Z.pos (Hd j)
                 < (Z.pos (Td (S j)) * Z.pos (Hd j)))%Z).
  { rewrite (Z.mul_comm (pow16z W * Tn (S j)) (Z.pos (Hd j))).
    rewrite (Z.mul_comm (Z.pos (Td (S j))) (Z.pos (Hd j))).
    exact (proj1 (Z.mul_lt_mono_pos_l (Z.pos (Hd j)) (pow16z W * Tn (S j))
      (Z.pos (Td (S j))) Hd0) HltD). }
  assert (HfinA : (Xe * Z.pos (Hd j) * Z.pos (Td (S j))
                 < (Xr + 2) * Z.pos (Hd j) * Z.pos (Td (S j)))%Z) by lia.
  assert (Hmid : (Xe * Z.pos (Hd j) < (Xr + 2) * Z.pos (Hd j))%Z)
    by exact (proj2 (Z.mul_lt_mono_pos_r (Z.pos (Td (S j)))
      (Xe * Z.pos (Hd j)) ((Xr + 2) * Z.pos (Hd j)) HTdpos) HfinA).
  assert (Hdiv2 : (Xe < Xr + 2)%Z)
    by exact (proj2 (Z.mul_lt_mono_pos_r (Z.pos (Hd j)) Xe (Xr + 2) Hd0) Hmid).
  assert (HleZ : (Xe <= Xr + 1)%Z) by lia.
  apply ctb_eq_to_booleq.
  apply (proj2 (Nat.leb_le (Z.to_nat Xe - Z.to_nat Xr) 1%nat)).
  lia.
Defined.

(* Section 3.  Concrete instance and machine-pinned witnesses.            *)

Definition HdC : nat -> positive := fun _ => 8192%positive.
Definition HnC : nat -> Z := fun _ => 8175%Z.
Definition EnC : nat -> Z := fun n => 8175%Z + (if Nat.leb n 6 then 1%Z else 0%Z).
Definition TnC3 : nat -> Z := fun _ => 1%Z.
Definition TdC3 : nat -> positive := fun n => Pos.of_succ_nat (64 * S n * S n).

Lemma EnC_pos : forall n : nat, (0 <= EnC n)%Z.
Proof. intro n. unfold EnC. destruct (Nat.leb n 6); lia. Defined.

Lemma TnC3_nonneg : forall n : nat, (0 <= TnC3 n)%Z.
Proof. intro n. unfold TnC3. lia. Defined.

Lemma TdC3_bound : forall n : nat, (1 <= n)%nat ->
  (TnC3 n * slotDen n < Z.pos (TdC3 n))%Z.
Proof.
  intros n Hn. unfold TnC3, slotDen, TdC3.
  change (Z.pos (Pos.of_succ_nat (64 * S n * S n)))
    with (Z.of_nat (S (64 * S n * S n)))%Z.
  lia.
Defined.

Lemma HdispC : forall n : nat,
  (EnC n * Z.pos (TdC3 (S n))
   <= HnC n * Z.pos (TdC3 (S n)) + TnC3 (S n) * Z.pos (HdC n))%Z.
Proof.
  intro n. unfold EnC, HnC, TnC3, HdC, TdC3.
  change (Z.pos (Pos.of_succ_nat (64 * S (S n) * S (S n))))
    with (Z.of_nat (S (64 * S (S n) * S (S n))))%Z.
  change (Z.pos 8192%positive) with 8192%Z.
  destruct (Nat.leb n 6) eqn:Hb.
  - apply Nat.leb_le in Hb.
    (* n <= 6 gives TdC3 (S n) = 64*(n+2)^2+1 <= 4097 <= 8192: addend 1 fits. *)
    destruct n as [|[|[|[|[|[|[|[|n7]]]]]]]]; lia.
  - lia.
Defined.

(* The C-RV2 pin instance on the concrete witness: shiftW = 1 at W = 3,   *)
(* j = 6 (the sharp extinction boundary j = 2^(2W-3) - 2).                       *)
Lemma shift_pin_W3 : BoolEq (Nat.leb (shiftW EnC HnC HdC 3 6) 1%nat) true.
Proof. vm_compute. reflexivity. Defined.

Lemma shiftW_W3_value : shiftW EnC HnC HdC 3 6 = 1%nat.
Proof. vm_compute. reflexivity. Defined.

(* A zero-shift witness (no window-line crossing). *)
Lemma shift_zero_W3 : BoolEq (Nat.leb (shiftW EnC HnC HdC 3 7) 1%nat) true.
Proof. vm_compute. reflexivity. Defined.

Lemma shiftW_W3_7_value : shiftW EnC HnC HdC 3 7 = 0%nat.
Proof. vm_compute. reflexivity. Defined.

(* Section 4.  Extraction verdict and assumption audit. *)

Separate Extraction shiftW readE readR EnC HnC HdC TnC3 TdC3.

Print Assumptions zdiv_add_le.
Print Assumptions F_d3_3_shift_pin.
Print Assumptions EnC_pos.
Print Assumptions TnC3_nonneg.
Print Assumptions TdC3_bound.
Print Assumptions HdispC.
Print Assumptions shift_pin_W3.
Print Assumptions shiftW_W3_value.
Print Assumptions shift_zero_W3.
Print Assumptions shiftW_W3_7_value.
