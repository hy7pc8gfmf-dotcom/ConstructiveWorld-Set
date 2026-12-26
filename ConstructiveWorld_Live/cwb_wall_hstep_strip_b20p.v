(* ===================================================================== *)
(* File        : cwb_wall_hstep_strip_b20p.v                             *)
(* Mission. Cleared-denominator exact integer B20p verifier: numerator   *)
(*   and denominator polynomials, the boolean strip check, the           *)
(*   rational algebra identity behind hwin_B20p, denominator             *)
(*   positivity, and the soundness lemma tying the boolean check         *)
(*   to the rational bound.                                              *)
(* Dependencies. Stdlib List, Bool, QArith.QArith, ZArith, PeanoNat,     *)
(*   Lia, Lqa; cwb_wall_hstep_strip_basez (hstep_B,                      *)
(*   hstep_c_strip); cwb_rs_induct_close (rsi_QofZ, rsi_qpow_nat,        *)
(*   rsi_recipQ, rsi_QofN, rsi_QofZ_add_eq);                             *)
(*   cwb_wall_hwin_leaf (hwin_B20p, hwin_strip_t,                        *)
(*   hwin_QofZ_mul, hwin_QofZ_le).                                       *)
(* Constructivity. pure constructive logic over nat, Z, positive, Q; no  *)
(*   Reals or classical imports; kernel-closed (Print                    *)
(*   Assumptions clean) with complete kernel-checked proofs;             *)
(*   transparent Defined throughout.                                     *)
(* Build. coqc 9.3.0 with -q -native-compiler no -bytecode-compiler      *)
(*   yes and -Q mapping ConstructiveWorld_Live to the empty root;        *)
(*   gate rc=0, header magic 436f7121 000160bc, Print Assumptions        *)
(*   Closed in the build log.                                            *)
(* ===================================================================== *)


From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
From Stdlib Require Import Lqa.
Require Import cwb_wall_hstep_strip_basez.
Require Import cwb_rs_induct_close.
Require Import cwb_wall_hwin_leaf.


(* ---- cleared-denominator exact integer B20p verifier ---- *)

Definition hstep_b20p_num (N D : Z) : Z :=
  let a := (N - D)%Z in
  let b := (N + D)%Z in
  let a2 := (a * a)%Z in
  let b2 := (b * b)%Z in
  let diff := (b2 - a2)%Z in
  let a3 := (a2 * a)%Z in
  let a5 := (a3 * a2)%Z in
  let a7 := (a5 * a2)%Z in
  let a9 := (a7 * a2)%Z in
  let b4 := (b2 * b2)%Z in
  let b6 := (b4 * b2)%Z in
  (diff * (315 * a * b6 + 105 * a3 * b4 + 63 * a5 * b2 + 45 * a7) + 35 * a9)%Z.

Definition hstep_b20p_den (N D : Z) : Z :=
  let a := (N - D)%Z in
  let b := (N + D)%Z in
  let a2 := (a * a)%Z in
  let b2 := (b * b)%Z in
  let diff := (b2 - a2)%Z in
  let b4 := (b2 * b2)%Z in
  let b6 := (b4 * b2)%Z in
  let b7 := (b6 * b)%Z in
  (315 * b7 * diff)%Z.

Definition hstep_b20p_check (r N D : Z) : bool :=
  let a := (N - D)%Z in
  let b := (N + D)%Z in
  let a2 := (a * a)%Z in
  let b2 := (b * b)%Z in
  let diff := (b2 - a2)%Z in
  let a3 := (a2 * a)%Z in
  let a5 := (a3 * a2)%Z in
  let a7 := (a5 * a2)%Z in
  let a9 := (a7 * a2)%Z in
  let b4 := (b2 * b2)%Z in
  let b6 := (b4 * b2)%Z in
  let b7 := (b6 * b)%Z in
  let num := (diff * (315 * a * b6 + 105 * a3 * b4 + 63 * a5 * b2 + 45 * a7) + 35 * a9)%Z in
  let den := (315 * b7 * diff)%Z in
  Z.leb (5120000 * num)%Z ((r + 1) * 3466 * den)%Z.

Lemma hstep_b20p_check_eq : forall r N D : Z,
  hstep_b20p_check r N D =
  Z.leb (5120000 * hstep_b20p_num N D)%Z ((r + 1) * 3466 * hstep_b20p_den N D)%Z.
Proof. intros r N D. reflexivity. Defined.

Lemma hstep_QofZ_sub : forall a b : Z,
  (rsi_QofZ (a - b)%Z == rsi_QofZ a - rsi_QofZ b)%Q.
Proof.
  intros a b. unfold rsi_QofZ, Qminus, Qplus, Qopp, Qeq.
  cbn [Qnum Qden Pos.mul]. lia.
Defined.

Lemma hstep_b20p_alg : forall A B : Q,
  (~ B == 0)%Q -> (~ (B * B - A * A == 0))%Q ->
  (hwin_B20p (A / B)
   == ((B * B - A * A)
       * (315 * A * (B * B * (B * B) * (B * B))
          + 105 * (A * A * A) * (B * B * (B * B))
          + 63 * (A * A * A * (A * A)) * (B * B)
          + 45 * (A * A * A * (A * A) * (A * A)))
       + 35 * (A * A * A * (A * A) * (A * A) * (A * A)))
      / (315 * (B * B * (B * B) * (B * B) * B) * (B * B - A * A)))%Q.
Proof.
  intros A B HBnz HDiffnz.
  assert (H1t2 : (1 - rsi_qpow_nat (A / B) 2 == (B * B - A * A) / (B * B))%Q).
  { cbn [rsi_qpow_nat]. field. exact HBnz. }
  unfold hwin_B20p.
  rewrite H1t2.
  cbn [rsi_qpow_nat].
  unfold rsi_recipQ, rsi_QofN.
  change (Z.of_nat 3) with 3%Z.
  change (Z.of_nat 5) with 5%Z.
  change (Z.of_nat 7) with 7%Z.
  change (Z.of_nat 9) with 9%Z.
  field.
  repeat split; try exact HBnz; try exact HDiffnz;
    try (intro Hc; unfold Qeq in Hc; cbn in Hc; lia).
Defined.

Lemma hstep_b20p_den_pos : forall N D : Z,
  (0 < D)%Z -> (D <= N)%Z -> (0 < hstep_b20p_den N D)%Z.
Proof.
  intros N D HD HDN.
  unfold hstep_b20p_den. cbv zeta.
  assert (Hb : (0 < N + D)%Z) by lia.
  assert (Hdiff : ((N + D) * (N + D) - (N - D) * (N - D) = 4 * N * D)%Z) by ring.
  assert (Hdiffp : (0 < (N + D) * (N + D) - (N - D) * (N - D))%Z) by (rewrite Hdiff; nia).
  assert (Hb2 : (0 < (N + D) * (N + D))%Z) by (apply Z.mul_pos_pos; exact Hb).
  assert (Hb4 : (0 < ((N + D) * (N + D)) * ((N + D) * (N + D)))%Z) by (apply Z.mul_pos_pos; exact Hb2).
  assert (Hb6 : (0 < (((N + D) * (N + D)) * ((N + D) * (N + D))) * ((N + D) * (N + D)))%Z)
    by (apply Z.mul_pos_pos; assumption).
  assert (Hb7 : (0 < ((((N + D) * (N + D)) * ((N + D) * (N + D))) * ((N + D) * (N + D))) * (N + D))%Z)
    by (apply Z.mul_pos_pos; assumption).
  apply Z.mul_pos_pos; [apply Z.mul_pos_pos; [lia | exact Hb7] | exact Hdiffp].
Defined.

Lemma hstep_b20p_eq_Q : forall N D : Z,
  (0 < D)%Z -> (D <= N)%Z ->
  (hwin_B20p (hwin_strip_t N D)
   == rsi_QofZ (hstep_b20p_num N D) / rsi_QofZ (hstep_b20p_den N D))%Q.
Proof.
  intros N D HD HDN.
  set (a := (N - D)%Z).
  set (b := (N + D)%Z).
  assert (Hbpos : (0 < b)%Z) by (unfold b; lia).
  assert (Hdiffpos : (0 < b * b - a * a)%Z).
  { unfold a, b.
    assert (Heq : ((N + D) * (N + D) - (N - D) * (N - D) = 4 * N * D)%Z) by ring.
    rewrite Heq. nia. }
  assert (HBnz : (~ rsi_QofZ b == 0)%Q).
  { intro Hz. unfold rsi_QofZ, Qeq in Hz. cbn [Qnum Qden] in Hz. lia. }
  assert (HDiffnz : (~ (rsi_QofZ b * rsi_QofZ b - rsi_QofZ a * rsi_QofZ a == 0))%Q).
  { intro Hz.
    rewrite <- !hwin_QofZ_mul, <- hstep_QofZ_sub in Hz.
    unfold rsi_QofZ, Qeq in Hz. cbn [Qnum Qden] in Hz. lia. }
  unfold hwin_strip_t. fold a b.
  rewrite (hstep_b20p_alg (rsi_QofZ a) (rsi_QofZ b) HBnz HDiffnz).
  unfold hstep_b20p_num, hstep_b20p_den. cbv zeta.
  fold a b.
  repeat (rewrite rsi_QofZ_add_eq || rewrite hstep_QofZ_sub || rewrite hwin_QofZ_mul).
  change (rsi_QofZ 315%Z) with (315 # 1)%Q.
  change (rsi_QofZ 105%Z) with (105 # 1)%Q.
  change (rsi_QofZ 63%Z) with (63 # 1)%Q.
  change (rsi_QofZ 45%Z) with (45 # 1)%Q.
  change (rsi_QofZ 35%Z) with (35 # 1)%Q.
  reflexivity.
Defined.

Lemma hstep_b20p_check_sound : forall r N D : Z,
  (0 < D)%Z -> (D <= N)%Z ->
  hstep_b20p_check r N D = true ->
  (2 * hwin_B20p (hwin_strip_t N D)
   <= rsi_QofZ (r + 1)%Z * (hstep_c_strip / rsi_QofZ hstep_B))%Q.
Proof.
  intros r N D HD HDN Hchk.
  rewrite hstep_b20p_check_eq in Hchk.
  apply Z.leb_le in Hchk.
  rewrite (hstep_b20p_eq_Q N D HD HDN).
  pose proof (hstep_b20p_den_pos N D HD HDN) as Hdenp.
  assert (HdenQ : (0 < rsi_QofZ (hstep_b20p_den N D))%Q)
    by (unfold rsi_QofZ, Qlt; cbn [Qnum Qden]; lia).
  assert (Hdennz : (~ rsi_QofZ (hstep_b20p_den N D) == 0)%Q)
    by (intro Hz; apply (Qlt_not_eq 0 _ HdenQ); symmetry; exact Hz).
  assert (Hsc_pos : (0 < rsi_QofZ (2560000 * hstep_b20p_den N D)%Z)%Q)
    by (unfold rsi_QofZ, Qlt; cbn [Qnum Qden]; lia).
  apply (proj1 (Qmult_le_r _ _ (rsi_QofZ (2560000 * hstep_b20p_den N D)%Z) Hsc_pos)).
  assert (EL : (2 * (rsi_QofZ (hstep_b20p_num N D) / rsi_QofZ (hstep_b20p_den N D))
                * rsi_QofZ (2560000 * hstep_b20p_den N D)%Z
                == rsi_QofZ (5120000 * hstep_b20p_num N D)%Z)%Q).
  { rewrite !hwin_QofZ_mul.
    change (rsi_QofZ 2560000%Z) with (2560000 # 1)%Q.
    change (rsi_QofZ 5120000%Z) with (5120000 # 1)%Q.
    field. exact Hdennz. }
  assert (ER : (rsi_QofZ (r + 1)%Z * (hstep_c_strip / rsi_QofZ hstep_B)
                * rsi_QofZ (2560000 * hstep_b20p_den N D)%Z
                == rsi_QofZ ((r + 1) * 3466 * hstep_b20p_den N D)%Z)%Q).
  { unfold hstep_c_strip, hstep_B.
    rewrite !hwin_QofZ_mul.
    change (rsi_QofZ 512%Z) with (512 # 1)%Q.
    change (rsi_QofZ 2560000%Z) with (2560000 # 1)%Q.
    change (rsi_QofZ 3466%Z) with (3466 # 1)%Q.
    field. }
  rewrite EL, ER.
  apply hwin_QofZ_le. exact Hchk.
Defined.

(* Leaf audit: kernel-closed check for the statements carried by this leaf. *)

Print Assumptions hstep_b20p_num.
Print Assumptions hstep_b20p_den.
Print Assumptions hstep_b20p_check.
Print Assumptions hstep_b20p_check_eq.
Print Assumptions hstep_QofZ_sub.
Print Assumptions hstep_b20p_alg.
Print Assumptions hstep_b20p_den_pos.
Print Assumptions hstep_b20p_eq_Q.
Print Assumptions hstep_b20p_check_sound.
