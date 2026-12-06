(* ========================================================================= *)
(* F_d3_2_extinction_sharp.v                                                 *)
(* Mission.        d3 mirror shape-A2 face: the SHARP window-extinction      *)
(*                 index per the sharp-extinction ruling.  For a tail sequence T_n        *)
(*                 satisfying the C-RL1' consumption slot                    *)
(*                 T_n * 64*(n+1)^2 < Td_n, the window read                  *)
(*                 Ewin W j = floor(16^W * T_(j+1)) vanishes whenever        *)
(*                 j >= 2^(2W-3) - 2 (guard 2^(2W-3) <= j+2), with the       *)
(*                 zero-slack boundary carried by the pure power-of-two      *)
(*                 identity 16^W = 64 * 2^(4W-6) = 64 * (2^(2W-3))^2.       *)
(*                 The old "first zero 511" datum is forbidden; the first    *)
(*                 zero is 510 at W = 6 (machine-pinned).                    *)
(* Statement faces: NeqS/BoolEq over N, NatLeS guards, Z slot premises; no  *)
(*                 Coq.Reals, no bare Prop on statement faces, W kept       *)
(*                 parametric (no giant numeric literals in statements).    *)
(* Dependencies.   C0_SetOrderQ, pn0_carrier_toolbox; Stdlib Bool,         *)
(*                 PeanoNat, NArith, ZArith, QArith, Lia.                  *)
(* Constructivity. Set-carried NeqS/BoolEq faces only; no Coq.Reals;      *)
(*                 proofs end Defined; kernel-closed (Print Assumptions   *)
(*                 reads clean).                                          *)
(* Source routing: sharp form per the wave shared protocol; slot form =      *)
(*                 d3-mirror-contraction.md:47-51 (A2 sharpness witness     *)
(*                 machine checks); Z-window pattern = pn3_hex_extractor.   *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes          *)
(*                 -Q <sandbox root> ""          *)
(*                 F_d3_2_extinction_sharp.v                                *)
(* Registration:   wave nmath-exec ticket f2 leaf 2; consumes      *)
(*                 C0_SetOrderQ + pn0_carrier_toolbox (green, FRESH).       *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Lia.
Require Import C0_SetOrderQ pn0_carrier_toolbox.
From Stdlib Require Import Extraction.

Open Scope Z_scope.

(* Section 0.  The window scale 16^W over Z and its power-of-two faces.    *)

Fixpoint pow16z (k : nat) : Z :=
  match k return Z with
  | O => 1%Z
  | S k' => (16 * pow16z k')%Z
  end.

Lemma pow16z_pos : forall k : nat, (0 < pow16z k)%Z.
Proof.
  induction k as [|k IH]; cbn [pow16z].
  - lia.
  - lia.
Defined.

(* 16^W = 2^(4W) in nat arithmetic. *)
Lemma natpow16_is_2pow4 : forall k : nat, Nat.pow 16 k = Nat.pow 2 (4 * k)%nat.
Proof.
  induction k as [|k IH]; cbn [Nat.pow].
  - reflexivity.
  - rewrite IH.
    replace (4 * S k)%nat with (4 * k + 4)%nat by lia.
    rewrite Nat.pow_add_r.
    cbn [Nat.pow]. lia.
Defined.

(* The pure power-of-two identity: 16^W = 64 * 2^(4W-6) for W >= 2.        *)
Lemma natpow16_over64 : forall W : nat, (2 <= W)%nat ->
  Nat.pow 16 W = (64 * Nat.pow 2 (4 * W - 6))%nat.
Proof.
  intros W HW.
  rewrite natpow16_is_2pow4.
  replace (4 * W)%nat with ((4 * W - 6) + 6)%nat by lia.
  rewrite Nat.pow_add_r.
  replace ((4 * W - 6) + 6 - 6)%nat with (4 * W - 6)%nat by lia.
  cbn [Nat.pow].
  lia.
Defined.

Lemma pow16z_of_natpow : forall k : nat, pow16z k = Z.of_nat (Nat.pow 16 k).
Proof.
  induction k as [|k IH]; cbn [pow16z Nat.pow].
  - reflexivity.
  - rewrite IH, Nat2Z.inj_mul. reflexivity.
Defined.

(* Section 1.  The slot denominator and the sharp boundary identity.      *)

(* C-RL1' consumption denominator 64*(n+1)^2 over Z. *)
Definition slotDen (n : nat) : Z := (64 * (Z.of_nat (S n) * Z.of_nat (S n)))%Z.

(* The sharp boundary: the slot denominator at T-index 2^(2W-3)-1 equals   *)
(* the full window scale 16^W (zero slack), via 16^W = 64*(2^(2W-3))^2.   *)
(* The composed sharp identity: 16^W = 64 * (2^(2W-3))^2. *)
Lemma natsharp16 : forall W : nat, (2 <= W)%nat ->
  Nat.pow 16 W = (64 * (Nat.pow 2 (2 * W - 3) * Nat.pow 2 (2 * W - 3)))%nat.
Proof.
  intros W HW.
  rewrite natpow16_over64 by exact HW.
  replace (4 * W - 6)%nat with ((2 * W - 3) + (2 * W - 3))%nat by lia.
  rewrite Nat.pow_add_r.
  reflexivity.
Defined.

Lemma pow16z_sharp : forall W : nat, (2 <= W)%nat ->
  pow16z W =
  (64 * (Z.of_nat (2 ^ (2 * W - 3)) * Z.of_nat (2 ^ (2 * W - 3))))%Z.
Proof.
  intros W HW.
  rewrite pow16z_of_natpow, (natsharp16 W HW).
  rewrite (Nat2Z.inj_mul 64%nat
    (Nat.mul (Nat.pow 2 (2 * W - 3)%nat) (Nat.pow 2 (2 * W - 3)%nat))).
  change (Z.of_nat 64%nat) with 64%Z.
  rewrite (Nat2Z.inj_mul (Nat.pow 2 (2 * W - 3)%nat)
    (Nat.pow 2 (2 * W - 3)%nat)).
  reflexivity.
Defined.

(* Section 2.  The abstract window read and the sharp extinction theorem. *)

(* Ewin W j = floor(16^W * T_(j+1)) for the abstract tail Tn/Td. *)
Definition Ewin (Tn : nat -> Z) (Td : nat -> positive) (W j : nat) : N :=
  Z.to_N (Z.div (pow16z W * Tn (S j)) (Z.pos (Td (S j)))).

Theorem F_d3_2_extinction_sharp :
  forall (Tn : nat -> Z) (Td : nat -> positive),
    (forall n : nat, (1 <= n)%nat -> (Tn n * slotDen n < Z.pos (Td n))%Z) ->
    (forall n : nat, (0 <= Tn n)%Z) ->
    forall W j : nat,
      NatLeS 2 W -> NatLeS (2 ^ (2 * W - 3)) (S (S j)) ->
      NeqS (Ewin Tn Td W j) 0%N.
Proof.
  intros Tn Td Hbound Hnn W j HW Hj.
  unfold Ewin.
  assert (HWb : Nat.leb 2 W = true) by (destruct HW; reflexivity).
  assert (HW2 : (2 <= W)%nat) by exact (proj1 (Nat.leb_le 2 W) HWb).
  assert (Hjb : Nat.leb (2 ^ (2 * W - 3)) (S (S j)) = true)
    by (destruct Hj; reflexivity).
  assert (Hg : (2 ^ (2 * W - 3) <= S (S j))%nat)
    by exact (proj1 (Nat.leb_le (2 ^ (2 * W - 3)) (S (S j))) Hjb).
  assert (Hm1 : (1 <= 2 ^ (2 * W - 3))%nat)
    by (apply (Nat.pow_le_mono_r 2%nat 0%nat (2 * W - 3)); lia).
  assert (Hslot1 : (1 <= S j)%nat) by lia.
  pose proof (Hbound (S j) Hslot1) as Hb.
  (* slotDen (S j) >= pow16z W from the sharp guard. *)
  assert (Hge : (pow16z W <= slotDen (S j))%Z).
  { rewrite (pow16z_sharp W HW2).
    unfold slotDen.
    assert (Hle : (2 ^ (2 * W - 3) <= S (S j))%nat) by exact Hg.
    assert (Hprod : (2 ^ (2 * W - 3) * 2 ^ (2 * W - 3)
                     <= S (S j) * S (S j))%nat)
      by (apply Nat.mul_le_mono; lia).
    assert (Hzm0 : (0 <= Z.of_nat (2 ^ (2 * W - 3)))%Z) by apply Nat2Z.is_nonneg.
    assert (Hzj0 : (0 <= Z.of_nat (S (S j)))%Z) by apply Nat2Z.is_nonneg.
    assert (E1 : (Z.of_nat (2 ^ (2 * W - 3)) * Z.of_nat (2 ^ (2 * W - 3))
                  <= Z.of_nat (S (S j)) * Z.of_nat (2 ^ (2 * W - 3)))%Z)
      by (apply Z.mul_le_mono_nonneg_r; lia).
    assert (E2 : (Z.of_nat (S (S j)) * Z.of_nat (2 ^ (2 * W - 3))
                  <= Z.of_nat (S (S j)) * Z.of_nat (S (S j)))%Z)
      by (apply Z.mul_le_mono_nonneg_l; lia).
    apply Z.mul_le_mono_nonneg_l; [lia |].
    apply Z.le_trans with (Z.of_nat (S (S j)) * Z.of_nat (2 ^ (2 * W - 3)));
      [exact E1 | exact E2]. }
  (* X = 16^W * T_(j+1) is below the slot denominator Td_(j+1). *)
  assert (HXd : (pow16z W * Tn (S j) <= Tn (S j) * slotDen (S j))%Z).
  { rewrite (Z.mul_comm (pow16z W) (Tn (S j))).
    apply Z.mul_le_mono_nonneg_l; [apply Hnn | exact Hge]. }
  assert (Hlt : (pow16z W * Tn (S j) < Z.pos (Td (S j)))%Z)
    by exact (Z.le_lt_trans (pow16z W * Tn (S j))
      (Tn (S j) * slotDen (S j)) (Z.pos (Td (S j))) HXd Hb).
  assert (H0X : (0 <= pow16z W * Tn (S j))%Z)
    by exact (Z.mul_nonneg_nonneg (pow16z W) (Tn (S j))
      (Z.lt_le_incl 0 (pow16z W) (pow16z_pos W)) (Hnn (S j))).
  (* The floor of a nonnegative quantity below one is zero. *)
  assert (Hdiv : (Z.div (pow16z W * Tn (S j)) (Z.pos (Td (S j)))) = 0%Z).
  { assert (Hge0 : (0 <= Z.div (pow16z W * Tn (S j)) (Z.pos (Td (S j))))%Z)
      by (apply Z.div_pos; [lia | apply Pos2Z.is_pos]).
    assert (Hlt1 : (Z.div (pow16z W * Tn (S j)) (Z.pos (Td (S j)))) < 1%Z)
      by (apply Z.div_lt_upper_bound;
           [apply Pos2Z.is_pos | lia]).
    lia. }
  rewrite Hdiv.
  apply NeqS_refl.
Defined.

(* The sharp endpoint: extinction exactly at j = 2^(2W-3) - 2. *)
Theorem F_d3_2_sharp_endpoint :
  forall (Tn : nat -> Z) (Td : nat -> positive),
    (forall n : nat, (1 <= n)%nat -> (Tn n * slotDen n < Z.pos (Td n))%Z) ->
    (forall n : nat, (0 <= Tn n)%Z) ->
    forall W : nat, NatLeS 2 W ->
      NeqS (Ewin Tn Td W (2 ^ (2 * W - 3) - 2)%nat) 0%N.
Proof.
  intros Tn Td Hbound Hnn W HW.
  assert (HWb : Nat.leb 2 W = true) by (destruct HW; reflexivity).
  assert (HW2 : (2 <= W)%nat) by exact (proj1 (Nat.leb_le 2 W) HWb).
  assert (Hnz : (2 <> 0)%nat) by lia.
  assert (Hb1 : (1 <= 2 * W - 3)%nat) by lia.
  assert (Hm2 : (2 <= 2 ^ (2 * W - 3))%nat)
    by exact (Nat.pow_le_mono_r 2%nat 1%nat (2 * W - 3)%nat Hnz Hb1).
  apply (F_d3_2_extinction_sharp Tn Td Hbound Hnn W (2 ^ (2 * W - 3) - 2)%nat).
  - exact HW.
  - replace (S (S (2 ^ (2 * W - 3) - 2)))%nat with (2 ^ (2 * W - 3))%nat by lia.
    apply NatLeS_refl.
Defined.

(* Section 3.  Concrete instance and machine-pinned witnesses.            *)

(* The canonical slot-consistent concrete tail: Tn n = 1, Td n = 64*(n+1)^2 + 1. *)
Definition TdC (n : nat) : positive :=
  Pos.of_succ_nat (64 * S n * S n).

Definition TnC (n : nat) : Z := 1%Z.
Definition EwinC (W j : nat) : N := Ewin TnC TdC W j.

Lemma TdC_bound : forall n : nat, (TnC n * slotDen n < Z.pos (TdC n))%Z.
Proof.
  intros n. unfold TnC, slotDen, TdC.
  change (Z.pos (Pos.of_succ_nat (64 * S n * S n)))
    with (Z.of_nat (S (64 * S n * S n)))%Z.
  lia.
Defined.

Lemma TnC_nonneg : forall n : nat, (0 <= TnC n)%Z.
Proof. intro n. unfold TnC. lia. Defined.

(* sharp-index first-zero witness: extinction exactly at j = 2^(2W-3) - 2 = 510    *)
(* for W = 6 (machine-computed on the concrete slot-consistent tail).     *)
Lemma first_zero_W6 : NeqS (EwinC 6 510) 0%N.
Proof. vm_compute. reflexivity. Defined.

(* Negative control just below the sharp threshold: the certificate       *)
(* genuinely fails there while the slot still holds (floor reads 1).      *)
Lemma negative_control_W6 : NeqS (EwinC 6 509) 1%N.
Proof. vm_compute. reflexivity. Defined.

Lemma first_zero_W3 : NeqS (EwinC 3 6) 0%N.
Proof. vm_compute. reflexivity. Defined.

Lemma negative_control_W3 : NeqS (EwinC 3 5) 1%N.
Proof. vm_compute. reflexivity. Defined.

(* The zero-slack identity at the sharp boundary, machine-pinned at W=6:  *)
(* 64 * (2^(2*6-3))^2 = 16^6 exactly.                                    *)
Lemma pow16z_W6 : pow16z 6 = 16777216%Z.
Proof. reflexivity. Defined.

Lemma sharp_zero_slack_W6 :
  slotDen (2 ^ (2 * 6 - 3) - 1)%nat = pow16z 6.
Proof. vm_compute. reflexivity. Defined.

(* Section 4.  Extraction verdict and assumption audit. *)

Separate Extraction Ewin pow16z slotDen TdC TnC EwinC.

Print Assumptions pow16z_sharp.
Print Assumptions F_d3_2_extinction_sharp.
Print Assumptions F_d3_2_sharp_endpoint.
Print Assumptions TdC_bound.
Print Assumptions TnC_nonneg.
Print Assumptions first_zero_W6.
Print Assumptions negative_control_W6.
Print Assumptions first_zero_W3.
Print Assumptions negative_control_W3.
Print Assumptions sharp_zero_slack_W6.
