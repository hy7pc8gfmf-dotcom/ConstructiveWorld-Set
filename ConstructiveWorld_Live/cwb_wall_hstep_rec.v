(* ===================================================================== *)
(* File        : cwb_wall_hstep_rec.v                                    *)
(* Mission. self-contained signed-weight recurrence leaf for the         *)
(*   Chebyshev psi upper-bound recurrence over period 360360. Extracts   *)
(*   the 134-entry signed integer weight table hstep_csZ from            *)
(*   factorialWeights, proves exact folding of the weighted floor sum E  *)
(*   and factorial products over symbolic support bounds without         *)
(*   expanding unary sequences, certifies periodicity and nonnegativity  *)
(*   on [0, 360360) plus the lower bound 10^6 on [1, 60) via a pure      *)
(*   binary Z/positive interval-splitting tree checked by chunked        *)
(*   vm_compute, and instantiates psi_diff_le_weighted to export the     *)
(*   signed multiplicative recurrence hstep_signed_mult_rec.             *)
(* Statements. hstep_Z_of_uint_acc, hstep_Z_of_nat_of_uint_acc,          *)
(*   hstep_Z_of_nat_of_uint, hstep_Z_of_nat_360360,                      *)
(*   hstep_Z_of_nat_500000, hstep_Z_of_nat_1000000, hstep_csZ,           *)
(*   hstep_tableZZ, hstep_csZ_to_ZZ, hstep_fw_den1, hstep_csZ_divides,   *)
(*   hstep_csZ_in_range, hstep_nup, hstep_nun, hstep_floorZ,             *)
(*   hstep_E_diff_eq, hstep_factP_nat, hstep_factN_nat,                  *)
(*   hstep_prod_nup_eq, hstep_prod_nun_eq, hstep_floorZ_ZZ,              *)
(*   hstep_floorZ_period, hstep_period_E_bounds, hstep_signed_mult_rec.  *)
(* Dependencies. Stdlib List, Bool, QArith.QArith, ZArith, PeanoNat,     *)
(*   Lia; cwb_rs_weighted (factorialWeights, E, T, Lambda, rsTL_prod,    *)
(*   wtuPos, wtuNeg, rsTnatLeT, psi_diff_le_weighted).                   *)
(* Constructivity. pure constructive logic over nat, Z, positive, Q;     *)
(*   zero Reals or classical imports; kernel-closed (Print Assumptions   *)
(*   clean) with complete kernel-checked proofs and no unchecked-cast    *)
(*   escapes; transparent Defined throughout.                            *)
(* Build. coqc 9.3.0 rc=0; header magic 436f7121 000160bc; mtime newer   *)
(*   than source.                                                        *)
(* ===================================================================== *)

From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.

Require Import cwb_rs_weighted.

(* ==================== Section 1: of_uint transport & signed weight table ==================== *)

Fixpoint hstep_Z_of_uint_acc (d : Decimal.uint) (acc : Z) : Z :=
  match d with
  | Decimal.Nil => acc
  | Decimal.D0 d' => hstep_Z_of_uint_acc d' (10 * acc)%Z
  | Decimal.D1 d' => hstep_Z_of_uint_acc d' (10 * acc + 1)%Z
  | Decimal.D2 d' => hstep_Z_of_uint_acc d' (10 * acc + 2)%Z
  | Decimal.D3 d' => hstep_Z_of_uint_acc d' (10 * acc + 3)%Z
  | Decimal.D4 d' => hstep_Z_of_uint_acc d' (10 * acc + 4)%Z
  | Decimal.D5 d' => hstep_Z_of_uint_acc d' (10 * acc + 5)%Z
  | Decimal.D6 d' => hstep_Z_of_uint_acc d' (10 * acc + 6)%Z
  | Decimal.D7 d' => hstep_Z_of_uint_acc d' (10 * acc + 7)%Z
  | Decimal.D8 d' => hstep_Z_of_uint_acc d' (10 * acc + 8)%Z
  | Decimal.D9 d' => hstep_Z_of_uint_acc d' (10 * acc + 9)%Z
  end.

Lemma hstep_Z_of_nat_of_uint_acc : forall (d : Decimal.uint) (acc : nat),
  Z.of_nat (Nat.of_uint_acc d acc) = hstep_Z_of_uint_acc d (Z.of_nat acc).
Proof.
  induction d; intro acc;
  cbn [Nat.of_uint_acc hstep_Z_of_uint_acc];
  try reflexivity;
  rewrite IHd; f_equal;
  rewrite ?Nat2Z.inj_succ, Nat.tail_mul_spec, Nat2Z.inj_mul; lia.
Defined.

Lemma hstep_Z_of_nat_of_uint : forall d : Decimal.uint,
  Z.of_nat (Nat.of_uint d) = hstep_Z_of_uint_acc d 0%Z.
Proof.
  intro d.
  unfold Nat.of_uint.
  rewrite hstep_Z_of_nat_of_uint_acc.
  reflexivity.
Defined.

Lemma hstep_Z_of_nat_360360 : Z.of_nat 360360 = 360360%Z.
Proof.
  cbn [Nat.of_num_uint]. rewrite hstep_Z_of_nat_of_uint. reflexivity.
Defined.

Lemma hstep_Z_of_nat_500000 : Z.of_nat 500000 = 500000%Z.
Proof.
  cbn [Nat.of_num_uint]. rewrite hstep_Z_of_nat_of_uint. reflexivity.
Defined.

Lemma hstep_Z_of_nat_1000000 : Z.of_nat 1000000 = 1000000%Z.
Proof.
  cbn [Nat.of_num_uint]. rewrite hstep_Z_of_nat_of_uint. reflexivity.
Defined.

Definition hstep_csZ : list (nat * Z) :=
  map (fun dw => (fst dw, Qnum (snd dw))) factorialWeights.

Definition hstep_tableZZ : list (Z * Z) :=
  (1%Z, (1000000)%Z) :: (2%Z, (-1000000)%Z) :: (3%Z, (-1000000)%Z) :: (5%Z, (-1000000)%Z) ::
  (6%Z, (1000000)%Z) :: (7%Z, (-1000000)%Z) :: (10%Z, (1000000)%Z) :: (11%Z, (-1000000)%Z) ::
  (13%Z, (-1000000)%Z) :: (14%Z, (1000000)%Z) :: (15%Z, (1000000)%Z) :: (18%Z, (-1000000)%Z) ::
  (20%Z, (-1000000)%Z) :: (21%Z, (1000000)%Z) :: (22%Z, (1000000)%Z) :: (24%Z, (-1000000)%Z) ::
  (26%Z, (1000000)%Z) :: (30%Z, (-2000000)%Z) :: (35%Z, (1000000)%Z) :: (36%Z, (1000000)%Z) ::
  (39%Z, (205578)%Z) :: (40%Z, (794422)%Z) :: (42%Z, (-2000000)%Z) :: (44%Z, (-1000000)%Z) ::
  (55%Z, (1000000)%Z) :: (63%Z, (-1000000)%Z) :: (65%Z, (1000000)%Z) :: (70%Z, (-2000000)%Z) ::
  (78%Z, (-205578)%Z) :: (84%Z, (-277734)%Z) :: (88%Z, (483312)%Z) :: (90%Z, (1000000)%Z) ::
  (91%Z, (2000000)%Z) :: (99%Z, (1000000)%Z) :: (104%Z, (-794422)%Z) :: (105%Z, (-2205578)%Z) ::
  (110%Z, (-2402378)%Z) :: (117%Z, (311110)%Z) :: (120%Z, (1091269)%Z) :: (126%Z, (3000000)%Z) ::
  (130%Z, (-2000000)%Z) :: (140%Z, (386522)%Z) :: (143%Z, (1613478)%Z) :: (154%Z, (-219841)%Z) ::
  (156%Z, (-574581)%Z) :: (165%Z, (-1000000)%Z) :: (168%Z, (1277734)%Z) :: (180%Z, (-483312)%Z) ::
  (182%Z, (-2000000)%Z) :: (195%Z, (-394321)%Z) :: (198%Z, (-1811257)%Z) :: (210%Z, (5205578)%Z) ::
  (220%Z, (3402378)%Z) :: (231%Z, (-2000000)%Z) :: (234%Z, (-196800)%Z) :: (252%Z, (-2722266)%Z) ::
  (260%Z, (1000000)%Z) :: (264%Z, (516688)%Z) :: (273%Z, (-2205578)%Z) :: (280%Z, (193009)%Z) ::
  (286%Z, (-987431)%Z) :: (308%Z, (219841)%Z) :: (312%Z, (1369003)%Z) :: (315%Z, (1205578)%Z) ::
  (330%Z, (2607957)%Z) :: (360%Z, (-1402378)%Z) :: (385%Z, (-718645)%Z) :: (390%Z, (732601)%Z) ::
  (396%Z, (191622)%Z) :: (420%Z, (-108788)%Z) :: (429%Z, (-819056)%Z) :: (440%Z, (-3277734)%Z) ::
  (455%Z, (-2000000)%Z) :: (462%Z, (2588360)%Z) :: (468%Z, (1000000)%Z) :: (495%Z, (-75412)%Z) ::
  (504%Z, (487053)%Z) :: (520%Z, (1000000)%Z) :: (546%Z, (4234004)%Z) :: (572%Z, (373953)%Z) ::
  (585%Z, (155368)%Z) :: (616%Z, (-1466477)%Z) :: (630%Z, (-4296847)%Z) :: (660%Z, (-2519652)%Z) ::
  (693%Z, (1000000)%Z) :: (728%Z, (1794422)%Z) :: (770%Z, (1066094)%Z) :: (780%Z, (1236301)%Z) ::
  (792%Z, (619635)%Z) :: (819%Z, (894468)%Z) :: (840%Z, (-2562012)%Z) :: (910%Z, (1101056)%Z) ::
  (924%Z, (264640)%Z) :: (1001%Z, (-3172687)%Z) :: (1092%Z, (-1939152)%Z) :: (1155%Z, (633527)%Z) ::
  (1260%Z, (1502425)%Z) :: (1287%Z, (1063371)%Z) :: (1320%Z, (929259)%Z) :: (1365%Z, (1805477)%Z) ::
  (1386%Z, (45745)%Z) :: (1430%Z, (848487)%Z) :: (1540%Z, (-2707420)%Z) :: (1560%Z, (-1955096)%Z) ::
  (1638%Z, (-523470)%Z) :: (1980%Z, (73427)%Z) :: (2002%Z, (3207271)%Z) :: (2145%Z, (-701158)%Z) ::
  (2310%Z, (-597013)%Z) :: (2520%Z, (218627)%Z) :: (2574%Z, (91909)%Z) :: (2730%Z, (-3063059)%Z) ::
  (2772%Z, (-43821)%Z) :: (3080%Z, (1167780)%Z) :: (3465%Z, (427269)%Z) :: (3640%Z, (-2616536)%Z) ::
  (3960%Z, (-1589734)%Z) :: (4095%Z, (-298593)%Z) :: (4290%Z, (-1006349)%Z) :: (6006%Z, (-1836980)%Z) ::
  (6435%Z, (-234346)%Z) :: (6552%Z, (-434282)%Z) :: (8008%Z, (177542)%Z) :: (10920%Z, (2466174)%Z) ::
  (12870%Z, (-428428)%Z) :: (18018%Z, (-870478)%Z) :: (20020%Z, (-587950)%Z) :: (27720%Z, (-1220010)%Z) ::
  (40040%Z, (-1327486)%Z) :: (45045%Z, (-1373945)%Z) :: (72072%Z, (-1595971)%Z) :: (120120%Z, (-1522774)%Z) ::
  (180180%Z, (-1088091)%Z) :: (360360%Z, (-3387801)%Z) ::
  nil.

Lemma hstep_csZ_to_ZZ :
  map (fun c => (Z.of_nat (fst c), snd c)) hstep_csZ = hstep_tableZZ.
Proof.
  unfold hstep_csZ, factorialWeights, hstep_tableZZ.
  cbn [map fst snd Qnum Nat.of_num_uint].
  repeat rewrite hstep_Z_of_nat_of_uint.
  vm_compute. reflexivity.
Defined.

Lemma hstep_fw_den1 :
  Forall (fun dw => Qden (snd dw) = 1%positive) factorialWeights.
Proof.
  unfold factorialWeights.
  repeat constructor.
Defined.

Definition hstep_tableZZ_div_b (l : list (Z * Z)) : bool :=
  forallb (fun dw =>
    andb (Z.leb 1%Z (fst dw))
         (andb (Z.leb (fst dw) 360360%Z)
               (Z.eqb (Z.modulo 360360%Z (fst dw)) 0%Z))) l.

Lemma hstep_tableZZ_div_true : hstep_tableZZ_div_b hstep_tableZZ = true.
Proof.
  vm_compute. reflexivity.
Defined.

Lemma hstep_tableZZ_div_Forall :
  Forall (fun dw => (1 <= fst dw <= 360360)%Z /\ (360360 mod fst dw = 0)%Z)
         hstep_tableZZ.
Proof.
  apply Forall_forall.
  intros [d w] Hin.
  pose proof hstep_tableZZ_div_true as Ht.
  unfold hstep_tableZZ_div_b in Ht.
  pose proof (proj1 (forallb_forall _ hstep_tableZZ) Ht (d, w) Hin) as Hb.
  cbn [fst] in *.
  rewrite !Bool.andb_true_iff in Hb.
  destruct Hb as [H1 [H2 H3]].
  apply Z.leb_le in H1.
  apply Z.leb_le in H2.
  apply Z.eqb_eq in H3.
  split; [split; assumption | exact H3].
Defined.

Lemma hstep_tableZZ_pos :
  Forall (fun dw => (0 < fst dw)%Z) hstep_tableZZ.
Proof.
  eapply Forall_impl; [| exact hstep_tableZZ_div_Forall].
  intros dw [[H1 _] _]. lia.
Defined.

Lemma hstep_csZ_divides :
  Forall (fun c => (1 <= fst c <= 360360)%nat /\ Nat.divide (fst c) 360360) hstep_csZ.
Proof.
  apply Forall_forall.
  intros [d w] Hin. cbn [fst].
  assert (HinZ : In (Z.of_nat d, w) hstep_tableZZ).
  { rewrite <- hstep_csZ_to_ZZ.
    exact (in_map (fun c => (Z.of_nat (fst c), snd c)) hstep_csZ (d, w) Hin). }
  pose proof (proj1 (Forall_forall _ hstep_tableZZ) hstep_tableZZ_div_Forall
                    (Z.of_nat d, w) HinZ) as [[Hlo Hhi] Hmod].
  cbn [fst] in Hlo, Hhi, Hmod.
  split.
  - split.
    + apply (proj2 (Nat2Z.inj_le 1 d)). change (Z.of_nat 1) with 1%Z. lia.
    + apply (proj2 (Nat2Z.inj_le d 360360)). rewrite hstep_Z_of_nat_360360. lia.
  - exists (Z.to_nat (360360 / Z.of_nat d)%Z).
    apply Nat2Z.inj.
    rewrite hstep_Z_of_nat_360360, Nat2Z.inj_mul.
    rewrite Z2Nat.id by (apply Z.div_pos; lia).
    pose proof (Z.div_mod 360360%Z (Z.of_nat d) ltac:(lia)) as Hdm.
    rewrite Z.mul_comm. lia.
Defined.

Lemma hstep_csZ_in_range :
  Forall (fun c => (1 <= fst c <= 360360)%nat) hstep_csZ.
Proof.
  eapply Forall_impl; [| exact hstep_csZ_divides].
  intros c [Hr _]. exact Hr.
Defined.

(* ==================== Section 2: signed floor-sum folding ==================== *)

Definition hstep_nup (cs : list (nat * Z)) (m : nat) : nat :=
  fold_right (fun c acc =>
    if Nat.eqb (fst c) m then (wtuPos (snd c) + acc)%nat else acc) 0%nat cs.

Definition hstep_nun (cs : list (nat * Z)) (m : nat) : nat :=
  fold_right (fun c acc =>
    if Nat.eqb (fst c) m then (wtuNeg (snd c) + acc)%nat else acc) 0%nat cs.

Definition hstep_floorZ (cs : list (nat * Z)) (y : Z) : Z :=
  fold_right (fun c acc => (snd c * (y / Z.of_nat (fst c)) + acc)%Z) 0%Z cs.

Lemma hstep_E_add : forall (nu1 nu2 : nat -> nat) (b y : nat),
  E (fun m => (nu1 m + nu2 m)%nat) b y = (E nu1 b y + E nu2 b y)%nat.
Proof.
  intros nu1 nu2 b y.
  induction b as [| k IH].
  - reflexivity.
  - rewrite !E_step, IH, Nat.mul_add_distr_r. lia.
Defined.

Lemma hstep_E_single : forall (d w b y : nat),
  (1 <= d <= b)%nat ->
  E (fun m => if Nat.eqb d m then w else 0%nat) b y = (w * (y / d))%nat.
Proof.
  intros d w b y [Hd1 Hdb].
  induction b as [| k IH].
  - lia.
  - rewrite E_step.
    destruct (Nat.eqb d (S k)) eqn:Ed.
    + apply Nat.eqb_eq in Ed. subst d.
      assert (Hz : E (fun m => if Nat.eqb (S k) m then w else 0%nat) k y = 0%nat).
      { transitivity (E (fun _ => 0%nat) k y).
        - apply E_ext. intros m [Hm1 Hmk].
          destruct (Nat.eqb (S k) m) eqn:Em; [apply Nat.eqb_eq in Em; lia | reflexivity].
        - apply E_zero. }
      rewrite Hz. lia.
    + apply Nat.eqb_neq in Ed.
      rewrite Nat.mul_0_l, Nat.add_0_r.
      apply IH. lia.
Defined.

Lemma hstep_E_nup_eq : forall (cs : list (nat * Z)) (b y : nat),
  Forall (fun c => (1 <= fst c <= b)%nat) cs ->
  E (hstep_nup cs) b y =
  fold_right (fun c acc => (wtuPos (snd c) * (y / fst c) + acc)%nat) 0%nat cs.
Proof.
  intros cs b y Hfa.
  induction Hfa as [| [d w] rest Hd Hrest IH].
  - cbn [fold_right].
    transitivity (E (fun _ => 0%nat) b y).
    + apply E_ext. intros m _. reflexivity.
    + apply E_zero.
  - cbn [fold_right fst snd] in *.
    transitivity (E (fun m =>
      ((if Nat.eqb d m then wtuPos w else 0%nat) + hstep_nup rest m)%nat) b y).
    + apply E_ext. intros m _.
      unfold hstep_nup. cbn [fold_right fst snd].
      destruct (Nat.eqb d m); reflexivity.
    + rewrite hstep_E_add, hstep_E_single by exact Hd.
      rewrite IH. reflexivity.
Defined.

Lemma hstep_E_nun_eq : forall (cs : list (nat * Z)) (b y : nat),
  Forall (fun c => (1 <= fst c <= b)%nat) cs ->
  E (hstep_nun cs) b y =
  fold_right (fun c acc => (wtuNeg (snd c) * (y / fst c) + acc)%nat) 0%nat cs.
Proof.
  intros cs b y Hfa.
  induction Hfa as [| [d w] rest Hd Hrest IH].
  - cbn [fold_right].
    transitivity (E (fun _ => 0%nat) b y).
    + apply E_ext. intros m _. reflexivity.
    + apply E_zero.
  - cbn [fold_right fst snd] in *.
    transitivity (E (fun m =>
      ((if Nat.eqb d m then wtuNeg w else 0%nat) + hstep_nun rest m)%nat) b y).
    + apply E_ext. intros m _.
      unfold hstep_nun. cbn [fold_right fst snd].
      destruct (Nat.eqb d m); reflexivity.
    + rewrite hstep_E_add, hstep_E_single by exact Hd.
      rewrite IH. reflexivity.
Defined.

Lemma hstep_wtuPos_sub_wtuNeg : forall w : Z,
  (Z.of_nat (wtuPos w) - Z.of_nat (wtuNeg w) = w)%Z.
Proof.
  intro w. unfold wtuPos, wtuNeg.
  rewrite !Z2Nat.id by lia.
  lia.
Defined.

Lemma hstep_E_diff_eq : forall (cs : list (nat * Z)) (b y : nat),
  Forall (fun c => (1 <= fst c <= b)%nat) cs ->
  (Z.of_nat (E (hstep_nup cs) b y) - Z.of_nat (E (hstep_nun cs) b y) =
   hstep_floorZ cs (Z.of_nat y))%Z.
Proof.
  intros cs b y Hfa.
  rewrite (hstep_E_nup_eq cs b y Hfa), (hstep_E_nun_eq cs b y Hfa).
  induction Hfa as [| [d w] rest [Hd1 Hdb] Hrest IH].
  - reflexivity.
  - unfold hstep_floorZ in *. cbn [fold_right fst snd] in *.
    rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul.
    rewrite Nat2Z.inj_div by lia.
    pose proof (hstep_wtuPos_sub_wtuNeg w) as Hw.
    assert (Hmul :
      ((Z.of_nat (wtuPos w) - Z.of_nat (wtuNeg w)) * (Z.of_nat y / Z.of_nat d)
       = w * (Z.of_nat y / Z.of_nat d))%Z)
      by (rewrite Hw; reflexivity).
    rewrite Z.mul_sub_distr_r in Hmul.
    lia.
Defined.

(* ==================== Section 2b: eq-face bridges for the Set-carried rsTL_prod family ==================== *)

(* The dependency states the rsTL_prod family through the Set-carried
   rsTnatEqT face (Id of the boolean Nat.eqb test).  The folding proofs
   below rewrite over plain nat equalities, so each consumed face is
   read back through the boolean out-door rsTopen_true and Nat.eqb_eq;
   the mathematical content is the dependency lemma, unchanged. *)

Lemma hstep_rsTL_prod_app_eq : forall l1 l2 : list nat,
  rsTL_prod (l1 ++ l2) = rsTL_prod l1 * rsTL_prod l2.
Proof.
  intros l1 l2.
  apply Nat.eqb_eq. exact (rsTopen_true (rsTL_prod_app l1 l2)).
Defined.

Lemma hstep_rsTL_prod_map_mul_eq : forall (u v : nat -> nat) (l : list nat),
  rsTL_prod (map (fun x => u x * v x) l) =
  rsTL_prod (map u l) * rsTL_prod (map v l).
Proof.
  intros u v l.
  apply Nat.eqb_eq. exact (rsTopen_true (rsTL_prod_map_mul u v l)).
Defined.

Lemma hstep_rsTL_prod_map_ones_eq : forall (f : nat -> nat) (l : list nat),
  (forall x, In x l -> f x = 1%nat) ->
  rsTL_prod (map f l) = 1%nat.
Proof.
  intros f l H.
  apply Nat.eqb_eq. exact (rsTopen_true (rsTL_prod_map_ones f l H)).
Defined.

Lemma hstep_rsTL_prod_map_ext_eq : forall (u v : nat -> nat) (l : list nat),
  (forall x, In x l -> u x = v x) ->
  rsTL_prod (map u l) = rsTL_prod (map v l).
Proof.
  intros u v l H.
  apply Nat.eqb_eq. exact (rsTopen_true (rsTL_prod_map_ext u v l H)).
Defined.

(* ==================== Section 3: symbolic factorial product folding ==================== *)

Definition hstep_factP_nat (cs : list (nat * Z)) (x : nat) : nat :=
  fold_right (fun c acc => (Nat.pow (T (x / fst c)) (wtuPos (snd c)) * acc)%nat) 1%nat cs.

Definition hstep_factN_nat (cs : list (nat * Z)) (x : nat) : nat :=
  fold_right (fun c acc => (Nat.pow (T (x / fst c)) (wtuNeg (snd c)) * acc)%nat) 1%nat cs.

Lemma hstep_prod_pow_single : forall (f : nat -> nat) (d w b : nat),
  (1 <= d <= b)%nat ->
  rsTL_prod (map (fun m => Nat.pow (f m) (if Nat.eqb d m then w else 0%nat)) (seq 1 b)) =
  Nat.pow (f d) w.
Proof.
  intros f d w b [Hd1 Hdb].
  induction b as [| k IH].
  - lia.
  - rewrite seq_S, map_app, hstep_rsTL_prod_app_eq.
    cbn [map rsTL_prod].
    replace (1 + k)%nat with (S k) by lia.
    rewrite Nat.mul_1_r.
    destruct (Nat.eqb d (S k)) eqn:Ed.
    + apply Nat.eqb_eq in Ed. subst d.
      assert (Hone : rsTL_prod
               (map (fun m => Nat.pow (f m) (if Nat.eqb (S k) m then w else 0%nat))
                    (seq 1 k)) = 1%nat).
      { apply hstep_rsTL_prod_map_ones_eq.
        intros m Hm. apply in_seq in Hm.
        destruct (Nat.eqb (S k) m) eqn:Em;
          [apply Nat.eqb_eq in Em; lia | apply Nat.pow_0_r]. }
      rewrite Hone. apply Nat.mul_1_l.
    + apply Nat.eqb_neq in Ed.
      rewrite Nat.pow_0_r, Nat.mul_1_r.
      apply IH. lia.
Defined.

Lemma hstep_prod_nup_eq : forall (cs : list (nat * Z)) (b x : nat),
  Forall (fun c => (1 <= fst c <= b)%nat) cs ->
  rsTL_prod (map (fun m => Nat.pow (T (x / m)) (hstep_nup cs m)) (seq 1 b)) =
  hstep_factP_nat cs x.
Proof.
  intros cs b x Hfa.
  induction Hfa as [| [d w] rest Hd Hrest IH].
  - cbn [hstep_factP_nat fold_right].
    apply hstep_rsTL_prod_map_ones_eq.
    intros m _. unfold hstep_nup. cbn [fold_right]. apply Nat.pow_0_r.
  - unfold hstep_factP_nat in *. cbn [fold_right fst snd] in *.
    assert (Hext : forall m : nat,
             Nat.pow (T (x / m)) (hstep_nup ((d, w) :: rest) m) =
             (Nat.pow (T (x / m)) (if Nat.eqb d m then wtuPos w else 0%nat)
              * Nat.pow (T (x / m)) (hstep_nup rest m))%nat).
    { intros m. rewrite <- Nat.pow_add_r.
      unfold hstep_nup. cbn [fold_right fst snd].
      destruct (Nat.eqb d m); reflexivity. }
    rewrite (hstep_rsTL_prod_map_ext_eq
               (fun m => Nat.pow (T (x / m)) (hstep_nup ((d, w) :: rest) m))
               (fun m => (Nat.pow (T (x / m)) (if Nat.eqb d m then wtuPos w else 0%nat)
                          * Nat.pow (T (x / m)) (hstep_nup rest m))%nat)
               (seq 1 b) (fun m _ => Hext m)).
    rewrite hstep_rsTL_prod_map_mul_eq.
    rewrite (hstep_prod_pow_single (fun m => T (x / m)) d (wtuPos w) b Hd).
    rewrite IH. reflexivity.
Defined.

Lemma hstep_prod_nun_eq : forall (cs : list (nat * Z)) (b x : nat),
  Forall (fun c => (1 <= fst c <= b)%nat) cs ->
  rsTL_prod (map (fun m => Nat.pow (T (x / m)) (hstep_nun cs m)) (seq 1 b)) =
  hstep_factN_nat cs x.
Proof.
  intros cs b x Hfa.
  induction Hfa as [| [d w] rest Hd Hrest IH].
  - cbn [hstep_factN_nat fold_right].
    apply hstep_rsTL_prod_map_ones_eq.
    intros m _. unfold hstep_nun. cbn [fold_right]. apply Nat.pow_0_r.
  - unfold hstep_factN_nat in *. cbn [fold_right fst snd] in *.
    assert (Hext : forall m : nat,
             Nat.pow (T (x / m)) (hstep_nun ((d, w) :: rest) m) =
             (Nat.pow (T (x / m)) (if Nat.eqb d m then wtuNeg w else 0%nat)
              * Nat.pow (T (x / m)) (hstep_nun rest m))%nat).
    { intros m. rewrite <- Nat.pow_add_r.
      unfold hstep_nun. cbn [fold_right fst snd].
      destruct (Nat.eqb d m); reflexivity. }
    rewrite (hstep_rsTL_prod_map_ext_eq
               (fun m => Nat.pow (T (x / m)) (hstep_nun ((d, w) :: rest) m))
               (fun m => (Nat.pow (T (x / m)) (if Nat.eqb d m then wtuNeg w else 0%nat)
                          * Nat.pow (T (x / m)) (hstep_nun rest m))%nat)
               (seq 1 b) (fun m _ => Hext m)).
    rewrite hstep_rsTL_prod_map_mul_eq.
    rewrite (hstep_prod_pow_single (fun m => T (x / m)) d (wtuNeg w) b Hd).
    rewrite IH. reflexivity.
Defined.

(* ==================== Section 4: periodicity & pure binary Z/positive period certification ==================== *)

Definition hstep_floorZ_ZZ (tbl : list (Z * Z)) (y : Z) : Z :=
  fold_right (fun dw acc => (snd dw * (y / fst dw) + acc)%Z) 0%Z tbl.

Lemma hstep_floorZ_eq_ZZ : forall (cs : list (nat * Z)) (y : Z),
  hstep_floorZ cs y = hstep_floorZ_ZZ (map (fun c => (Z.of_nat (fst c), snd c)) cs) y.
Proof.
  intros cs y.
  induction cs as [| [d w] rest IH].
  - reflexivity.
  - unfold hstep_floorZ, hstep_floorZ_ZZ in *.
    cbn [map fold_right fst snd].
    rewrite IH. reflexivity.
Defined.

Lemma hstep_floorZ_csZ_eq : forall y : Z,
  hstep_floorZ hstep_csZ y = hstep_floorZ_ZZ hstep_tableZZ y.
Proof.
  intro y.
  rewrite hstep_floorZ_eq_ZZ, hstep_csZ_to_ZZ.
  reflexivity.
Defined.

Lemma hstep_floorZ_ZZ_period_zero :
  hstep_floorZ_ZZ hstep_tableZZ 360360%Z = 0%Z.
Proof.
  vm_compute. reflexivity.
Defined.

Lemma hstep_floorZ_ZZ_shift : forall (tbl : list (Z * Z)) (P q r : Z),
  (0 < P)%Z ->
  Forall (fun dw => (1 <= fst dw <= P)%Z /\ (P mod fst dw = 0)%Z) tbl ->
  hstep_floorZ_ZZ tbl (q * P + r)%Z =
  (q * hstep_floorZ_ZZ tbl P + hstep_floorZ_ZZ tbl r)%Z.
Proof.
  intros tbl P q r HP Hfa.
  induction Hfa as [| [d w] rest [[Hd1 Hdp] Hmod] Hrest IH].
  - cbn [hstep_floorZ_ZZ fold_right]. lia.
  - unfold hstep_floorZ_ZZ in *. cbn [fold_right fst snd] in *.
    pose proof (Z.div_mod P d ltac:(lia)) as Hdm.
    assert (HPd : P = ((P / d) * d)%Z) by (rewrite Z.mul_comm; lia).
    assert (Hdiv : ((q * P + r) / d = q * (P / d) + r / d)%Z).
    { assert (Heq1 : (q * P + r = q * ((P / d) * d) + r)%Z)
        by (f_equal; f_equal; exact HPd).
      assert (Heq2 : (q * ((P / d) * d) + r = (q * (P / d)) * d + r)%Z) by ring.
      rewrite Heq1, Heq2.
      rewrite Z.div_add_l by lia.
      lia. }
    rewrite Hdiv, IH. ring.
Defined.

Lemma hstep_floorZ_period : forall y : Z,
  (0 <= y)%Z ->
  hstep_floorZ hstep_csZ y = hstep_floorZ hstep_csZ (y mod 360360)%Z.
Proof.
  intros y Hy.
  rewrite !hstep_floorZ_csZ_eq.
  pose proof (Z.div_mod y 360360%Z ltac:(lia)) as Hdm.
  transitivity (hstep_floorZ_ZZ hstep_tableZZ ((y / 360360) * 360360 + y mod 360360)%Z).
  - f_equal. lia.
  - rewrite (hstep_floorZ_ZZ_shift hstep_tableZZ 360360%Z (y / 360360)%Z (y mod 360360)%Z
               ltac:(lia) hstep_tableZZ_div_Forall).
    rewrite hstep_floorZ_ZZ_period_zero.
    lia.
Defined.

(* ---- binary-tree active-term interval checker ---- *)

Lemma hstep_Z_div_bounds : forall x d : Z,
  (0 < d)%Z -> ((x / d) * d <= x < (x / d + 1) * d)%Z.
Proof.
  intros x d Hd.
  pose proof (Z.div_mod x d ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound x d Hd) as [Hm0 Hm1].
  split.
  - rewrite Z.mul_comm. lia.
  - rewrite Z.mul_add_distr_r, Z.mul_1_l, Z.mul_comm. lia.
Defined.

Lemma hstep_Z_div_between : forall x d q : Z,
  (0 < d)%Z -> (q * d <= x < (q + 1) * d)%Z -> (x / d = q)%Z.
Proof.
  intros x d q Hd [Hlo Hhi].
  assert (H1 : (d * q <= x)%Z) by (rewrite Z.mul_comm; exact Hlo).
  assert (H2 : (x < d * q + d)%Z)
    by (rewrite Z.mul_add_distr_r, Z.mul_1_l, Z.mul_comm in Hhi; exact Hhi).
  symmetry. apply (Z.div_unique_pos x d q (x - d * q)%Z); lia.
Defined.

Lemma hstep_div_const_on : forall d a b q y : Z,
  (0 < d)%Z -> (a / d = q)%Z -> (b / d = q)%Z -> (a <= y <= b)%Z ->
  (y / d = q)%Z.
Proof.
  intros d a b q y Hd Ha Hb [Hy1 Hy2].
  assert (H1 : (a / d <= y / d)%Z) by (apply Z.div_le_mono; lia).
  assert (H2 : (y / d <= b / d)%Z) by (apply Z.div_le_mono; lia).
  lia.
Defined.

Record hstep_branch : Set := mk_hstep_branch {
  hb_base : Z;
  hb_lb : Z;
  hb_act : list (Z * Z * Z * Z)
}.

Definition hstep_term_lb (w qlo qhi : Z) : Z :=
  if Z.leb 0%Z w then (w * qlo)%Z else (w * qhi)%Z.

Definition hstep_act_sum (act : list (Z * Z * Z * Z)) (y : Z) : Z :=
  fold_right (fun e acc =>
    match e with
    | (d, w, _, _) => (w * (y / d) + acc)%Z
    end) 0%Z act.

Definition hstep_act_lb (act : list (Z * Z * Z * Z)) : Z :=
  fold_right (fun e acc =>
    match e with
    | (_, w, qlo, qhi) => (hstep_term_lb w qlo qhi + acc)%Z
    end) 0%Z act.

Definition hstep_act_ok (lo hi : Z) (act : list (Z * Z * Z * Z)) :=
  Forall (fun e =>
    match e with
    | (d, _, qlo, qhi) => (0 < d)%Z /\ (lo / d = qlo)%Z /\ (hi / d = qhi)%Z
    end) act.

Lemma hstep_term_lb_le : forall d w qlo qhi lo hi y : Z,
  (0 < d)%Z -> (lo <= y <= hi)%Z ->
  (lo / d = qlo)%Z -> (hi / d = qhi)%Z ->
  (hstep_term_lb w qlo qhi <= w * (y / d))%Z.
Proof.
  intros d w qlo qhi lo hi y Hd [Hlo Hhi] Hql Hqh.
  assert (Hq1 : (qlo <= y / d)%Z) by (rewrite <- Hql; apply Z.div_le_mono; lia).
  assert (Hq2 : (y / d <= qhi)%Z) by (rewrite <- Hqh; apply Z.div_le_mono; lia).
  unfold hstep_term_lb.
  destruct (Z.leb 0%Z w) eqn:Hw.
  - apply Z.leb_le in Hw. nia.
  - apply Z.leb_gt in Hw. nia.
Defined.

Lemma hstep_act_lb_le : forall (lo hi : Z) (act : list (Z * Z * Z * Z)) (y : Z),
  hstep_act_ok lo hi act -> (lo <= y <= hi)%Z ->
  (hstep_act_lb act <= hstep_act_sum act y)%Z.
Proof.
  intros lo hi act y Hok Hy.
  induction Hok as [| [[[d w] qlo] qhi] rest [Hd [Hql Hqh]] Hrest IH].
  - cbn [hstep_act_lb hstep_act_sum fold_right]. lia.
  - unfold hstep_act_lb, hstep_act_sum in *. cbn [fold_right].
    pose proof (hstep_term_lb_le d w qlo qhi lo hi y Hd Hy Hql Hqh) as Ht.
    lia.
Defined.

Fixpoint hstep_init_branch (lo hi : Z) (tbl : list (Z * Z)) : hstep_branch :=
  match tbl with
  | nil => mk_hstep_branch 0%Z 0%Z nil
  | (d, w) :: rest =>
      let b := hstep_init_branch lo hi rest in
      let qlo := (lo / d)%Z in
      let qhi := (hi / d)%Z in
      if Z.eqb qlo qhi then
        mk_hstep_branch (w * qlo + hb_base b)%Z (hb_lb b) (hb_act b)
      else
        mk_hstep_branch (hb_base b)
                        (hstep_term_lb w qlo qhi + hb_lb b)%Z
                        ((d, w, qlo, qhi) :: hb_act b)
  end.

Lemma hstep_init_branch_spec : forall (lo hi : Z) (tbl : list (Z * Z)),
  Forall (fun dw => (0 < fst dw)%Z) tbl ->
  let b := hstep_init_branch lo hi tbl in
  hstep_act_ok lo hi (hb_act b) /\
  hb_lb b = hstep_act_lb (hb_act b) /\
  (forall y : Z, (lo <= y <= hi)%Z ->
    (hb_base b + hstep_act_sum (hb_act b) y = hstep_floorZ_ZZ tbl y)%Z).
Proof.
  intros lo hi tbl Hfa.
  induction Hfa as [| [d w] rest Hd Hrest IH].
  - cbn [hstep_init_branch hb_base hb_lb hb_act hstep_act_lb hstep_act_sum hstep_floorZ_ZZ fold_right].
    split; [constructor | split; [reflexivity | intros y _; lia]].
  - cbn [fst] in Hd.
    destruct IH as [Hok [Hlb Hsum]].
    cbn [hstep_init_branch].
    cbv zeta.
    set (b := hstep_init_branch lo hi rest) in *.
    destruct (Z.eqb (lo / d) (hi / d)) eqn:Eq.
    + apply Z.eqb_eq in Eq.
      cbn [hb_base hb_lb hb_act].
      split; [exact Hok | split; [exact Hlb |]].
      intros y Hy.
      pose proof (hstep_div_const_on d lo hi (lo / d)%Z y Hd eq_refl (eq_sym Eq) Hy) as Hyq.
      unfold hstep_floorZ_ZZ in *. cbn [fold_right fst snd].
      rewrite Hyq, <- (Hsum y Hy). lia.
    + cbn [hb_base hb_lb hb_act].
      split; [| split].
      * constructor; [split; [exact Hd | split; reflexivity] | exact Hok].
      * unfold hstep_act_lb. cbn [fold_right]. rewrite Hlb. reflexivity.
      * intros y Hy.
        unfold hstep_act_sum, hstep_floorZ_ZZ in *. cbn [fold_right fst snd].
        rewrite <- (Hsum y Hy). lia.
Defined.

Fixpoint hstep_split_act (mid : Z) (act : list (Z * Z * Z * Z))
  : hstep_branch * hstep_branch :=
  match act with
  | nil => (mk_hstep_branch 0%Z 0%Z nil, mk_hstep_branch 0%Z 0%Z nil)
  | (d, w, qlo, qhi) :: rest =>
      match hstep_split_act mid rest with
      | (bL, bR) =>
          if Z.eqb (qlo + 1)%Z qhi then
            let jump := (qhi * d)%Z in
            if Z.ltb mid jump then
              let bL' := mk_hstep_branch (w * qlo + hb_base bL)%Z (hb_lb bL) (hb_act bL) in
              let bR' :=
                if Z.eqb (mid + 1)%Z jump then
                  mk_hstep_branch (w * qhi + hb_base bR)%Z (hb_lb bR) (hb_act bR)
                else
                  mk_hstep_branch (hb_base bR)
                                  (hstep_term_lb w qlo qhi + hb_lb bR)%Z
                                  ((d, w, qlo, qhi) :: hb_act bR) in
              (bL', bR')
            else
              let bL' := mk_hstep_branch (hb_base bL)
                                         (hstep_term_lb w qlo qhi + hb_lb bL)%Z
                                         ((d, w, qlo, qhi) :: hb_act bL) in
              let bR' := mk_hstep_branch (w * qhi + hb_base bR)%Z (hb_lb bR) (hb_act bR) in
              (bL', bR')
          else
            let qmid := (mid / d)%Z in
            let bL' :=
              if Z.eqb qlo qmid then
                mk_hstep_branch (w * qlo + hb_base bL)%Z (hb_lb bL) (hb_act bL)
              else
                mk_hstep_branch (hb_base bL)
                                (hstep_term_lb w qlo qmid + hb_lb bL)%Z
                                ((d, w, qlo, qmid) :: hb_act bL) in
            let qmid1 :=
              if Z.eqb ((qmid + 1) * d)%Z (mid + 1)%Z then (qmid + 1)%Z else qmid in
            let bR' :=
              if Z.eqb qmid1 qhi then
                mk_hstep_branch (w * qhi + hb_base bR)%Z (hb_lb bR) (hb_act bR)
              else
                mk_hstep_branch (hb_base bR)
                                (hstep_term_lb w qmid1 qhi + hb_lb bR)%Z
                                ((d, w, qmid1, qhi) :: hb_act bR) in
            (bL', bR')
      end
  end.

Lemma hstep_split_act_spec : forall (lo hi mid : Z) (act : list (Z * Z * Z * Z)),
  (lo <= mid /\ mid < hi)%Z ->
  hstep_act_ok lo hi act ->
  match hstep_split_act mid act with
  | (bL, bR) =>
      hstep_act_ok lo mid (hb_act bL) /\
      hb_lb bL = hstep_act_lb (hb_act bL) /\
      (forall y : Z, (lo <= y <= mid)%Z ->
        (hb_base bL + hstep_act_sum (hb_act bL) y = hstep_act_sum act y)%Z) /\
      hstep_act_ok (mid + 1)%Z hi (hb_act bR) /\
      hb_lb bR = hstep_act_lb (hb_act bR) /\
      (forall y : Z, (mid + 1 <= y <= hi)%Z ->
        (hb_base bR + hstep_act_sum (hb_act bR) y = hstep_act_sum act y)%Z)
  end.
Proof.
  intros lo hi mid act [Hlm Hmh] Hok.
  induction Hok as [| [[[d w] qlo] qhi] rest [Hd [Hql Hqh]] Hrest IH].
  - cbn [hstep_split_act hb_base hb_lb hb_act hstep_act_lb hstep_act_sum fold_right].
    split; [constructor | split; [reflexivity | split; [intros; lia |
      split; [constructor | split; [reflexivity | intros; lia]]]]].
  - cbn [hstep_split_act].
    destruct (hstep_split_act mid rest) as [bL bR].
    destruct IH as [HokL [HlbL [HsumL [HokR [HlbR HsumR]]]]].
    pose proof (hstep_Z_div_bounds lo d Hd) as Hblo. rewrite Hql in Hblo.
    pose proof (hstep_Z_div_bounds hi d Hd) as Hbhi. rewrite Hqh in Hbhi.
    destruct (Z.eqb (qlo + 1)%Z qhi) eqn:E1.
    + apply Z.eqb_eq in E1.
      cbv zeta.
      destruct (Z.ltb mid (qhi * d)%Z) eqn:Elt.
      * apply Z.ltb_lt in Elt.
        assert (Hmidq : (mid / d = qlo)%Z).
        { apply hstep_Z_div_between; [exact Hd | rewrite <- E1 in Elt; lia]. }
        split; [exact HokL |].
        split; [exact HlbL |].
        split.
        { intros y Hy.
          pose proof (hstep_div_const_on d lo mid qlo y Hd Hql Hmidq Hy) as Hyq.
          cbn [hb_base hb_act]. unfold hstep_act_sum in *. cbn [fold_right].
          rewrite Hyq, <- (HsumL y Hy). lia. }
        destruct (Z.eqb (mid + 1)%Z (qhi * d)%Z) eqn:Ejump.
        -- apply Z.eqb_eq in Ejump.
           assert (Hmid1q : ((mid + 1) / d = qhi)%Z).
           { apply hstep_Z_div_between; [exact Hd | lia]. }
           split; [exact HokR |].
           split; [exact HlbR |].
           intros y Hy.
           pose proof (hstep_div_const_on d (mid + 1)%Z hi qhi y Hd Hmid1q Hqh Hy) as Hyq.
           cbn [hb_base hb_act]. unfold hstep_act_sum in *. cbn [fold_right].
           rewrite Hyq, <- (HsumR y Hy). lia.
        -- apply Z.eqb_neq in Ejump.
           assert (Hmid1q : ((mid + 1) / d = qlo)%Z).
           { apply hstep_Z_div_between; [exact Hd | rewrite <- E1 in Elt, Ejump; lia]. }
           cbn [hb_base hb_lb hb_act].
           split; [constructor; [split; [exact Hd | split; [exact Hmid1q | exact Hqh]] | exact HokR] |].
           split; [unfold hstep_act_lb; cbn [fold_right]; rewrite HlbR; reflexivity |].
           intros y Hy.
           unfold hstep_act_sum in *. cbn [fold_right].
           rewrite <- (HsumR y Hy). lia.
      * apply Z.ltb_ge in Elt.
        assert (Hmidq : (mid / d = qhi)%Z).
        { apply hstep_Z_div_between; [exact Hd | lia]. }
        assert (Hmid1q : ((mid + 1) / d = qhi)%Z).
        { apply hstep_Z_div_between; [exact Hd | lia]. }
        cbn [hb_base hb_lb hb_act].
        split; [constructor; [split; [exact Hd | split; [exact Hql | exact Hmidq]] | exact HokL] |].
        split; [unfold hstep_act_lb; cbn [fold_right]; rewrite HlbL; reflexivity |].
        split.
        { intros y Hy. unfold hstep_act_sum in *. cbn [fold_right].
          rewrite <- (HsumL y Hy). lia. }
        split; [exact HokR |].
        split; [exact HlbR |].
        intros y Hy.
        pose proof (hstep_div_const_on d (mid + 1)%Z hi qhi y Hd Hmid1q Hqh Hy) as Hyq.
        unfold hstep_act_sum in *. cbn [fold_right].
        rewrite Hyq, <- (HsumR y Hy). lia.
    + cbv zeta.
      set (qmid := (mid / d)%Z).
      set (qmid1 := if Z.eqb ((qmid + 1) * d)%Z (mid + 1)%Z then (qmid + 1)%Z else qmid).
      assert (Hmid1q : ((mid + 1) / d = qmid1)%Z).
      { pose proof (hstep_Z_div_bounds mid d Hd) as Hbm.
        change (mid / d)%Z with qmid in Hbm.
        unfold qmid1.
        destruct (Z.eqb ((qmid + 1) * d)%Z (mid + 1)%Z) eqn:Eqm.
        - apply Z.eqb_eq in Eqm.
          apply hstep_Z_div_between; [exact Hd |].
          rewrite (Z.mul_add_distr_r (qmid + 1)%Z 1%Z d), Z.mul_1_l. lia.
        - apply Z.eqb_neq in Eqm.
          apply hstep_Z_div_between; [exact Hd | lia]. }
      split; [| split; [| split]].
      * destruct (Z.eqb qlo qmid) eqn:EL.
        -- exact HokL.
        -- cbn [hb_act].
           constructor; [split; [exact Hd | split; [exact Hql | reflexivity]] | exact HokL].
      * destruct (Z.eqb qlo qmid) eqn:EL.
        -- exact HlbL.
        -- cbn [hb_lb hb_act]. unfold hstep_act_lb. cbn [fold_right].
           rewrite HlbL. reflexivity.
      * destruct (Z.eqb qlo qmid) eqn:EL.
        -- apply Z.eqb_eq in EL.
           intros y Hy.
           pose proof (hstep_div_const_on d lo mid qlo y Hd Hql (eq_sym EL) Hy) as Hyq.
           cbn [hb_base hb_act]. unfold hstep_act_sum in *. cbn [fold_right].
           rewrite Hyq, <- (HsumL y Hy). lia.
        -- intros y Hy.
           cbn [hb_base hb_act]. unfold hstep_act_sum in *. cbn [fold_right].
           rewrite <- (HsumL y Hy). lia.
      * split; [| split].
        -- destruct (Z.eqb qmid1 qhi) eqn:ER.
           ++ exact HokR.
           ++ cbn [hb_act].
              constructor; [split; [exact Hd | split; [exact Hmid1q | exact Hqh]] | exact HokR].
        -- destruct (Z.eqb qmid1 qhi) eqn:ER.
           ++ exact HlbR.
           ++ cbn [hb_lb hb_act]. unfold hstep_act_lb. cbn [fold_right].
              rewrite HlbR. reflexivity.
        -- destruct (Z.eqb qmid1 qhi) eqn:ER.
           ++ apply Z.eqb_eq in ER.
              intros y Hy.
              rewrite ER in Hmid1q.
              pose proof (hstep_div_const_on d (mid + 1)%Z hi qhi y Hd Hmid1q Hqh Hy) as Hyq.
              cbn [hb_base hb_act]. unfold hstep_act_sum in *. cbn [fold_right].
              rewrite Hyq, <- (HsumR y Hy). lia.
           ++ intros y Hy.
              cbn [hb_base hb_act]. unfold hstep_act_sum in *. cbn [fold_right].
              rewrite <- (HsumR y Hy). lia.
Defined.

Fixpoint hstep_check_tree (fuel : positive) (target lo hi base lb : Z)
                          (act : list (Z * Z * Z * Z)) : bool :=
  if Z.leb target (base + lb)%Z then true
  else if Z.eqb lo hi then false
  else
    match fuel with
    | xH => false
    | xO fuel' | xI fuel' =>
        let mid := Z.div2 (lo + hi)%Z in
        match hstep_split_act mid act with
        | (bL, bR) =>
            andb (hstep_check_tree fuel' target lo mid
                    (base + hb_base bL)%Z (hb_lb bL) (hb_act bL))
                 (hstep_check_tree fuel' target (mid + 1)%Z hi
                    (base + hb_base bR)%Z (hb_lb bR) (hb_act bR))
        end
    end.

Lemma hstep_check_tree_step :
  forall (fuel' : positive) (target lo hi base lb : Z) (act : list (Z * Z * Z * Z)),
    (forall target0 lo0 hi0 base0 lb0 act0,
      (lo0 <= hi0)%Z ->
      hstep_act_ok lo0 hi0 act0 ->
      lb0 = hstep_act_lb act0 ->
      hstep_check_tree fuel' target0 lo0 hi0 base0 lb0 act0 = true ->
      forall y : Z, (lo0 <= y <= hi0)%Z ->
        (target0 <= base0 + hstep_act_sum act0 y)%Z) ->
    (lo < hi)%Z ->
    hstep_act_ok lo hi act ->
    match hstep_split_act (Z.div2 (lo + hi)%Z) act with
    | (bL, bR) =>
        andb (hstep_check_tree fuel' target lo (Z.div2 (lo + hi)%Z)
                (base + hb_base bL)%Z (hb_lb bL) (hb_act bL))
             (hstep_check_tree fuel' target (Z.div2 (lo + hi)%Z + 1)%Z hi
                (base + hb_base bR)%Z (hb_lb bR) (hb_act bR))
    end = true ->
    forall y : Z, (lo <= y <= hi)%Z ->
      (target <= base + hstep_act_sum act y)%Z.
Proof.
  intros fuel' target lo hi base lb act IH Hlt Hok Hchk y Hy.
  set (mid := Z.div2 (lo + hi)%Z) in *.
  assert (Hmid : (lo <= mid /\ mid < hi)%Z).
  { unfold mid. rewrite Z.div2_div.
    pose proof (hstep_Z_div_bounds (lo + hi)%Z 2%Z ltac:(lia)) as Hb2.
    lia. }
  pose proof (hstep_split_act_spec lo hi mid act Hmid Hok) as Hsp.
  destruct (hstep_split_act mid act) as [bL bR].
  destruct Hsp as [HokL [HlbL [HsumL [HokR [HlbR HsumR]]]]].
  apply Bool.andb_true_iff in Hchk.
  destruct Hchk as [HchkL HchkR].
  destruct (Z.leb y mid) eqn:Hym.
  - apply Z.leb_le in Hym.
    pose proof (IH target lo mid (base + hb_base bL)%Z (hb_lb bL) (hb_act bL)
                   (proj1 Hmid) HokL HlbL HchkL y ltac:(lia)) as HL.
    pose proof (HsumL y ltac:(lia)) as HS.
    lia.
  - apply Z.leb_gt in Hym.
    pose proof (IH target (mid + 1)%Z hi (base + hb_base bR)%Z (hb_lb bR) (hb_act bR)
                   ltac:(lia) HokR HlbR HchkR y ltac:(lia)) as HR.
    pose proof (HsumR y ltac:(lia)) as HS.
    lia.
Defined.

Lemma hstep_check_tree_sound :
  forall (fuel : positive) (target lo hi base lb : Z) (act : list (Z * Z * Z * Z)),
    (lo <= hi)%Z ->
    hstep_act_ok lo hi act ->
    lb = hstep_act_lb act ->
    hstep_check_tree fuel target lo hi base lb act = true ->
    forall y : Z, (lo <= y <= hi)%Z ->
      (target <= base + hstep_act_sum act y)%Z.
Proof.
  induction fuel as [fuel' IH | fuel' IH | ];
  intros target lo hi base lb act Hlohi Hok Hlb Hchk y Hy;
  cbn [hstep_check_tree] in Hchk;
  destruct (Z.leb target (base + lb)%Z) eqn:Hcut.
  - apply Z.leb_le in Hcut.
    pose proof (hstep_act_lb_le lo hi act y Hok Hy) as Hle.
    lia.
  - destruct (Z.eqb lo hi) eqn:Heq; [discriminate |].
    apply Z.eqb_neq in Heq.
    exact (hstep_check_tree_step fuel' target lo hi base lb act IH ltac:(lia) Hok Hchk y Hy).
  - apply Z.leb_le in Hcut.
    pose proof (hstep_act_lb_le lo hi act y Hok Hy) as Hle.
    lia.
  - destruct (Z.eqb lo hi) eqn:Heq; [discriminate |].
    apply Z.eqb_neq in Heq.
    exact (hstep_check_tree_step fuel' target lo hi base lb act IH ltac:(lia) Hok Hchk y Hy).
  - apply Z.leb_le in Hcut.
    pose proof (hstep_act_lb_le lo hi act y Hok Hy) as Hle.
    lia.
  - destruct (Z.eqb lo hi) eqn:Heq; discriminate.
Defined.

Definition hstep_check_interval (fuel : positive) (target lo hi : Z) : bool :=
  let b := hstep_init_branch lo hi hstep_tableZZ in
  hstep_check_tree fuel target lo hi (hb_base b) (hb_lb b) (hb_act b).

Lemma hstep_check_interval_sound :
  forall (fuel : positive) (target lo hi : Z),
    (lo <= hi)%Z ->
    hstep_check_interval fuel target lo hi = true ->
    forall y : Z, (lo <= y <= hi)%Z ->
      (target <= hstep_floorZ_ZZ hstep_tableZZ y)%Z.
Proof.
  intros fuel target lo hi Hlohi Hchk y Hy.
  unfold hstep_check_interval in Hchk.
  pose proof (hstep_init_branch_spec lo hi hstep_tableZZ hstep_tableZZ_pos) as Hinit.
  destruct Hinit as [Hok [Hlb Hsum]].
  rewrite <- (Hsum y Hy).
  exact (hstep_check_tree_sound fuel target lo hi _ _ _ Hlohi Hok Hlb Hchk y Hy).
Defined.

(* ---- chunked vm_compute period certificates (12 x 30030 = 360360) ---- *)

Lemma hstep_chunk_first :
  hstep_check_interval 128%positive 1000000%Z 1%Z 59%Z = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_chunk_00 :
  hstep_check_interval 131072%positive 0%Z 0%Z 30029%Z = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_chunk_01 :
  hstep_check_interval 131072%positive 0%Z 30030%Z 60059%Z = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_chunk_02 :
  hstep_check_interval 131072%positive 0%Z 60060%Z 90089%Z = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_chunk_03 :
  hstep_check_interval 131072%positive 0%Z 90090%Z 120119%Z = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_chunk_04 :
  hstep_check_interval 131072%positive 0%Z 120120%Z 150149%Z = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_chunk_05 :
  hstep_check_interval 131072%positive 0%Z 150150%Z 180179%Z = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_chunk_06 :
  hstep_check_interval 131072%positive 0%Z 180180%Z 210209%Z = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_chunk_07 :
  hstep_check_interval 131072%positive 0%Z 210210%Z 240239%Z = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_chunk_08 :
  hstep_check_interval 131072%positive 0%Z 240240%Z 270269%Z = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_chunk_09 :
  hstep_check_interval 131072%positive 0%Z 270270%Z 300299%Z = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_chunk_10 :
  hstep_check_interval 131072%positive 0%Z 300300%Z 330329%Z = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_chunk_11 :
  hstep_check_interval 131072%positive 0%Z 330330%Z 360359%Z = true.
Proof. vm_compute. reflexivity. Defined.

Lemma hstep_period_nonneg_mod : forall r : Z,
  (0 <= r < 360360)%Z ->
  (0 <= hstep_floorZ_ZZ hstep_tableZZ r)%Z.
Proof.
  intros r [Hr0 Hr1].
  destruct (Z.leb r 30029%Z) eqn:H0;
    [apply Z.leb_le in H0;
     exact (hstep_check_interval_sound 131072%positive 0%Z 0%Z 30029%Z ltac:(lia) hstep_chunk_00 r ltac:(lia)) |
     apply Z.leb_gt in H0].
  destruct (Z.leb r 60059%Z) eqn:H1;
    [apply Z.leb_le in H1;
     exact (hstep_check_interval_sound 131072%positive 0%Z 30030%Z 60059%Z ltac:(lia) hstep_chunk_01 r ltac:(lia)) |
     apply Z.leb_gt in H1].
  destruct (Z.leb r 90089%Z) eqn:H2;
    [apply Z.leb_le in H2;
     exact (hstep_check_interval_sound 131072%positive 0%Z 60060%Z 90089%Z ltac:(lia) hstep_chunk_02 r ltac:(lia)) |
     apply Z.leb_gt in H2].
  destruct (Z.leb r 120119%Z) eqn:H3;
    [apply Z.leb_le in H3;
     exact (hstep_check_interval_sound 131072%positive 0%Z 90090%Z 120119%Z ltac:(lia) hstep_chunk_03 r ltac:(lia)) |
     apply Z.leb_gt in H3].
  destruct (Z.leb r 150149%Z) eqn:H4;
    [apply Z.leb_le in H4;
     exact (hstep_check_interval_sound 131072%positive 0%Z 120120%Z 150149%Z ltac:(lia) hstep_chunk_04 r ltac:(lia)) |
     apply Z.leb_gt in H4].
  destruct (Z.leb r 180179%Z) eqn:H5;
    [apply Z.leb_le in H5;
     exact (hstep_check_interval_sound 131072%positive 0%Z 150150%Z 180179%Z ltac:(lia) hstep_chunk_05 r ltac:(lia)) |
     apply Z.leb_gt in H5].
  destruct (Z.leb r 210209%Z) eqn:H6;
    [apply Z.leb_le in H6;
     exact (hstep_check_interval_sound 131072%positive 0%Z 180180%Z 210209%Z ltac:(lia) hstep_chunk_06 r ltac:(lia)) |
     apply Z.leb_gt in H6].
  destruct (Z.leb r 240239%Z) eqn:H7;
    [apply Z.leb_le in H7;
     exact (hstep_check_interval_sound 131072%positive 0%Z 210210%Z 240239%Z ltac:(lia) hstep_chunk_07 r ltac:(lia)) |
     apply Z.leb_gt in H7].
  destruct (Z.leb r 270269%Z) eqn:H8;
    [apply Z.leb_le in H8;
     exact (hstep_check_interval_sound 131072%positive 0%Z 240240%Z 270269%Z ltac:(lia) hstep_chunk_08 r ltac:(lia)) |
     apply Z.leb_gt in H8].
  destruct (Z.leb r 300299%Z) eqn:H9;
    [apply Z.leb_le in H9;
     exact (hstep_check_interval_sound 131072%positive 0%Z 270270%Z 300299%Z ltac:(lia) hstep_chunk_09 r ltac:(lia)) |
     apply Z.leb_gt in H9].
  destruct (Z.leb r 330329%Z) eqn:H10;
    [apply Z.leb_le in H10;
     exact (hstep_check_interval_sound 131072%positive 0%Z 300300%Z 330329%Z ltac:(lia) hstep_chunk_10 r ltac:(lia)) |
     apply Z.leb_gt in H10].
  exact (hstep_check_interval_sound 131072%positive 0%Z 330330%Z 360359%Z ltac:(lia) hstep_chunk_11 r ltac:(lia)).
Defined.

Lemma hstep_period_E_bounds :
  (forall y : nat, (0 <= hstep_floorZ hstep_csZ (Z.of_nat y))%Z) /\
  (forall y : nat, (1 <= y < 60)%nat -> (1000000 <= hstep_floorZ hstep_csZ (Z.of_nat y))%Z).
Proof.
  split.
  - intro y.
    rewrite hstep_floorZ_period by lia.
    rewrite hstep_floorZ_csZ_eq.
    apply hstep_period_nonneg_mod.
    apply Z.mod_pos_bound. lia.
  - intros y [Hy1 Hy60].
    rewrite hstep_floorZ_csZ_eq.
    apply (hstep_check_interval_sound 128%positive 1000000%Z 1%Z 59%Z
             ltac:(lia) hstep_chunk_first).
    lia.
Defined.

(* ==================== Section 5: signed multiplicative recurrence ==================== *)

Theorem hstep_signed_mult_rec : forall x : nat,
  (500000 <= x)%nat ->
  (Nat.pow (rsTL_prod (map Lambda (seq (S (x / 60)) (x - x / 60)))) 1000000
   * hstep_factN_nat hstep_csZ x
   <= hstep_factP_nat hstep_csZ x)%nat.
Proof.
  intros x Hx5.
  assert (Hsc : rsTnatLeT 1 1000000).
  { apply rsTnatLeT_of_le.
    apply (proj2 (Nat2Z.inj_le 1 1000000)).
    change (Z.of_nat 1) with 1%Z.
    rewrite hstep_Z_of_nat_1000000. lia. }
  assert (Ha : rsTnatLeT 1 60).
  { apply rsTnatLeT_of_le. lia. }
  assert (Hx1 : rsTnatLeT 1 x).
  { apply rsTnatLeT_of_le.
    apply (proj2 (Nat2Z.inj_le 1 x)).
    pose proof (proj1 (Nat2Z.inj_le 500000 x) Hx5) as HxZ.
    rewrite hstep_Z_of_nat_500000 in HxZ.
    change (Z.of_nat 1) with 1%Z. lia. }
  assert (Hpos : forall y : nat,
    rsTnatLeT (E (hstep_nun hstep_csZ) 360360 y) (E (hstep_nup hstep_csZ) 360360 y)).
  { intro y.
    apply rsTnatLeT_of_le.
    apply (proj2 (Nat2Z.inj_le _ _)).
    pose proof (hstep_E_diff_eq hstep_csZ 360360 y hstep_csZ_in_range) as Hdiff.
    pose proof (proj1 hstep_period_E_bounds y) as Hge0.
    lia. }
  assert (Hfirst : forall y : nat,
    rsTnatLeT 1 y -> rsTnatLeT (S y) 60 ->
    rsTnatLeT (1000000 + E (hstep_nun hstep_csZ) 360360 y)
              (E (hstep_nup hstep_csZ) 360360 y)).
  { intros y Hy1 Hy60.
    apply rsTnatLeT_imp_le in Hy1.
    apply rsTnatLeT_imp_le in Hy60.
    apply rsTnatLeT_of_le.
    apply (proj2 (Nat2Z.inj_le _ _)).
    rewrite Nat2Z.inj_add, hstep_Z_of_nat_1000000.
    pose proof (hstep_E_diff_eq hstep_csZ 360360 y hstep_csZ_in_range) as Hdiff.
    pose proof (proj2 hstep_period_E_bounds y ltac:(lia)) as Hge1m.
    lia. }
  pose proof (psi_diff_le_weighted
                (hstep_nup hstep_csZ) (hstep_nun hstep_csZ)
                1000000 60 360360 x Hsc Ha Hx1 Hpos Hfirst) as Hmain.
  apply rsTnatLeT_imp_le in Hmain.
  rewrite (hstep_prod_nun_eq hstep_csZ 360360 x hstep_csZ_in_range) in Hmain.
  rewrite (hstep_prod_nup_eq hstep_csZ 360360 x hstep_csZ_in_range) in Hmain.
  exact Hmain.
Defined.

(* ==================== Section 6: assumption audit ==================== *)

Print Assumptions hstep_fw_den1.
Print Assumptions hstep_csZ_divides.
Print Assumptions hstep_E_diff_eq.
Print Assumptions hstep_prod_nup_eq.
Print Assumptions hstep_prod_nun_eq.
Print Assumptions hstep_floorZ_period.
Print Assumptions hstep_period_E_bounds.
Print Assumptions hstep_signed_mult_rec.
