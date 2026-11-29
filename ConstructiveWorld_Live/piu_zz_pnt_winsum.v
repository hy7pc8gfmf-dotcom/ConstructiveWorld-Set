(* ========================================================================= *)
(* Module   : piu_zz_pnt_winsum                                            *)
(* Mission.  Window-sum certificates for the rational lower bound of the   *)
(*   effective prime number theorem: the per-window density term           *)
(*   1/((2k+1)(3k+2)) (equal to the window-width difference                *)
(*   2/(2k+1) - 3/(3k+2)), its positivity, its monotone decrease in k,     *)
(*   its majoration by the telescoping family 1/(4k(k+1)), and the         *)
(*   explicit K = 150 rational certificates: over the kept windows        *)
(*   k = 0..149 the width sum is at least 322/500 = 0.644, and the        *)
(*   discarded tail over k = 150..299 is at most 1/600.                    *)
(* Dependencies. piu_zz_padic_clearing (BidT, BidT_intro); Stdlib          *)
(*   QArith, ZArith, Arith, PArith, Bool, Lia, Extraction.                 *)
(* References. Zeilberger-Zudilin 2020 v2, eq. (10): the full window sum   *)
(*   equals pi/(2 sqrt 3) - ln(3 sqrt 3/4) = 0.6452756...; the partial     *)
(*   sum over k < 150 equals 0.6441651... in exact rational arithmetic     *)
(*   (independent cross-check), so the pin 322/500 holds with margin       *)
(*   1.65e-4.                                                              *)
(* Constructivity. Statement faces are Set-carried throughout: every       *)
(*   predicate position is a decidable boolean Q-order comparison          *)
(*   [Qle_bool] witnessed by the pure-Set identity carrier [BidT]; no      *)
(*   Set carrier embeds a Prop component and no sigT face occurs.  Prop    *)
(*   reasoning (Z-inequality steps closed by lia/nia) stays inside proof   *)
(*   bodies only.  Every close is a transparent [Defined]; no [Qed] is     *)
(*   used, since no pure-Prop proof bridge is exported.  [vm_compute] is   *)
(*   confined to the two concrete numeric pins.                            *)
(* Build. coqc -native-compiler no -q -Q <Set Live tree> ""                *)
(*   piu_zz_pnt_winsum.v (single compile lane).                            *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith ZArith.ZArith.
From Stdlib Require Import Arith.Arith PArith.PArith Bool.Bool Lia.
From Stdlib Require Import Extraction.

Require Import piu_zz_padic_clearing.

Local Open Scope Q_scope.

(* ============================================================ *)
(* Section 1. The per-window density term                       *)
(* ============================================================ *)

(* Cross-multiplied ordering bridge for explicit rational
   constructors: [Qle_bool (Qmake a p) (Qmake c q)] reduces to the
   Z-comparison [a * Z.pos q <= c * Z.pos p], so the Z-inequality
   discharges the boolean face through [BidT]. *)
Lemma zz_pnt_qle_make : forall (a c : Z) (p q : positive),
  (a * Z.pos q <= c * Z.pos p)%Z ->
  BidT (Qle_bool (Qmake a p) (Qmake c q)).
Proof.
  intros a c p q H. apply BidT_intro.
  unfold Qle_bool. change (Z.leb (a * Z.pos q) (c * Z.pos p) = true).
  apply (proj2 (Z.leb_le _ _)). exact H.
Defined.

(* The denominator of the per-window density term, carried as a
   positive: (2k+1)(3k+2). *)
Definition zz_pnt_win_den (k : nat) : positive :=
  Pos.of_succ_nat ((2 * k + 1) * (3 * k + 2) - 1)%nat.

Definition zz_pnt_win_term (k : nat) : Q := Qmake 1 (zz_pnt_win_den k).

(* The denominator of the telescoping majoration family 1/(4k(k+1)). *)
Definition zz_pnt_win_den_maj (k : nat) : positive :=
  Pos.of_succ_nat (4 * k * (k + 1) - 1)%nat.

(* Positivity of the density term. *)
Theorem zz_pnt_win_term_pos : forall k : nat,
  BidT (Qle_bool (Qmake 0 1) (zz_pnt_win_term k)).
Proof.
  intro k. apply (zz_pnt_qle_make 0 1 1 (zz_pnt_win_den k)).
  rewrite Z.mul_0_l, Z.mul_1_r. apply Z.lt_le_incl. apply Pos2Z.is_pos.
Defined.

(* Monotone decrease in k: the denominator (2k+1)(3k+2) grows, since
   6k^2 + 19k + 15 >= 6k^2 + 7k + 2. *)
Theorem zz_pnt_win_term_dec : forall k : nat,
  BidT (Qle_bool (zz_pnt_win_term (S k)) (zz_pnt_win_term k)).
Proof.
  intro k.
  assert (Hz : forall p q : positive,
    (Pos.to_nat p <= Pos.to_nat q)%nat -> (Z.pos p <= Z.pos q)%Z).
  { intros p q Hn. destruct (Z.compare_spec (Z.pos p) (Z.pos q))
      as [Heq | Hlt | Hgt].
    - rewrite Heq. apply Z.le_refl.
    - apply Z.lt_le_incl. exact Hlt.
    - exfalso. apply Nat2Z.inj_le in Hn. rewrite !positive_nat_Z in Hn.
      lia. }
  assert (Hda : Pos.to_nat (zz_pnt_win_den k) = ((2*k+1) * (3*k+2))%nat).
  { unfold zz_pnt_win_den. rewrite SuccNat2Pos.id_succ.
    assert (Hge : (2 <= (2*k+1) * (3*k+2))%nat) by nia. lia. }
  assert (Hdb : Pos.to_nat (zz_pnt_win_den (S k))
                 = ((2*(S k)+1) * (3*(S k)+2))%nat).
  { unfold zz_pnt_win_den. rewrite SuccNat2Pos.id_succ.
    assert (Hge : (2 <= (2*(S k)+1) * (3*(S k)+2))%nat) by nia. lia. }
  apply (zz_pnt_qle_make 1 1 (zz_pnt_win_den (S k)) (zz_pnt_win_den k)).
  rewrite !Z.mul_1_l. apply Hz. rewrite Hda, Hdb. nia.
Defined.

(* Majoration by the telescoping family 1/(4k(k+1)): since
   sum_{k>=K} 1/(4k(k+1)) = 1/(4K), this documents the truncation
   cost of keeping finitely many windows. *)
Theorem zz_pnt_win_term_maj : forall k : nat, (1 <= k)%nat ->
  BidT (Qle_bool (zz_pnt_win_term k) (Qmake 1 (zz_pnt_win_den_maj k))).
Proof.
  intros k HK.
  assert (Hz : forall p q : positive,
    (Pos.to_nat p <= Pos.to_nat q)%nat -> (Z.pos p <= Z.pos q)%Z).
  { intros p q Hn. destruct (Z.compare_spec (Z.pos p) (Z.pos q))
      as [Heq | Hlt | Hgt].
    - rewrite Heq. apply Z.le_refl.
    - apply Z.lt_le_incl. exact Hlt.
    - exfalso. apply Nat2Z.inj_le in Hn. rewrite !positive_nat_Z in Hn.
      lia. }
  assert (Hda : Pos.to_nat (zz_pnt_win_den k) = ((2*k+1) * (3*k+2))%nat).
  { unfold zz_pnt_win_den. rewrite SuccNat2Pos.id_succ.
    assert (Hge : (2 <= (2*k+1) * (3*k+2))%nat) by nia. lia. }
  assert (Hdm : Pos.to_nat (zz_pnt_win_den_maj k) = (4*k*(k+1))%nat).
  { unfold zz_pnt_win_den_maj. rewrite SuccNat2Pos.id_succ.
    assert (Hge : (2 <= 4*k*(k+1))%nat) by nia. lia. }
  apply (zz_pnt_qle_make 1 1 (zz_pnt_win_den k) (zz_pnt_win_den_maj k)).
  rewrite !Z.mul_1_l. apply Hz. rewrite Hdm, Hda. nia.
Defined.

(* ============================================================ *)
(* Section 2. Partial sums and the K = 150 numeric certificates *)
(* ============================================================ *)

(* Partial window sum: zz_pnt_winsum_part s J = sum_{i=0}^{J-1} term(s+i). *)
Fixpoint zz_pnt_winsum_part (s J : nat) : Q :=
  match J with
  | O => Qmake 0 1
  | S J' => zz_pnt_win_term s + zz_pnt_winsum_part (S s) J'
  end.

(* Over the kept windows k = 0..149 the width sum is at least
   322/500 = 0.644; the exact partial sum is 0.6441651... *)
Theorem zz_pnt_winsum_150_lb :
  BidT (Qle_bool (Qmake 322 500) (zz_pnt_winsum_part 0 150%nat)).
Proof. apply BidT_intro. vm_compute. reflexivity. Defined.

(* The discarded tail over the next 150 windows (k = 150..299) is at
   most 1/600; the exact value is 0.000555..., the truncation cost
   recorded by the telescoping majoration above. *)
Theorem zz_pnt_winsum_tail_150 :
  BidT (Qle_bool (zz_pnt_winsum_part 150 150%nat) (Qmake 1 600)).
Proof. apply BidT_intro. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 3. Assumption audit and extraction                   *)
(* ============================================================ *)

Print Assumptions zz_pnt_qle_make.
Print Assumptions zz_pnt_win_term_pos.
Print Assumptions zz_pnt_win_term_dec.
Print Assumptions zz_pnt_win_term_maj.
Print Assumptions zz_pnt_winsum_150_lb.
Print Assumptions zz_pnt_winsum_tail_150.

Separate Extraction zz_pnt_qle_make zz_pnt_win_term zz_pnt_winsum_part
  zz_pnt_win_term_pos zz_pnt_win_term_dec zz_pnt_win_term_maj
  zz_pnt_winsum_150_lb zz_pnt_winsum_tail_150.
