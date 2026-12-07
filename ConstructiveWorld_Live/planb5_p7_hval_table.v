(* ========================================================================= *)
(* Module   : planb5_p7_hval_table                                          *)
(* Mission.  Certificate table for the Machin-based error face: for each    *)
(*   index n in 1..40, with canonical depth k0(n), calibration integers     *)
(*   A_n = planb3_g1_A n, B_n = planb3_g1_B n, the Machin partial sum       *)
(*   mdot(k) = 16*S_k(1/5) - 4*S_k(1/239) and tail width w(k), the row      *)
(*   face |A_n + B_n*mdot(k0(n))| + 2*|B_n|*w(k0(n)) <= 4^-n is carried    *)
(*   as p7_hval_row n := QleT' (p7_hval_bound n * 4^n) 1, a decidable      *)
(*   boolean identity over Q (Set-valued, extractable).  The theorem        *)
(*   p7_hval_rows_first20 certifies rows n = 1..20 by exact rational        *)
(*   evaluation (the kernel evaluates every rational, no hand arithmetic);  *)
(*   rows 21..40 ship as Definitions only - at depths k0(21..40) =          *)
(*   85..159 each row evaluation exceeds the per-row budget of this piece   *)
(*   and is not machine-certified here.                                     *)
(* Reduced evaluation face.  The statement face above is unchanged.  The    *)
(*   proof body evaluates a locally defined reduced twin of the partial     *)
(*   sum, p7_atan_red, which folds the arctan series one term at a time     *)
(*   with a stepwise Qred normalization, so the accumulated rational stays  *)
(*   in reduced normal form and its denominator stays linear in the depth   *)
(*   instead of compounding as the raw cross product.  Three symbolic       *)
(*   transport lemmas (p7_atan_red_eq, p7_mach_mdot_red_eq,                 *)
(*   p7_bound_red_eq) prove the reduced twin equal (Qeq) to the canonical   *)
(*   face by structural induction, at a cost independent of any concrete    *)
(*   depth; p7_hval_row_from_red transfers the row fact back onto the       *)
(*   canonical row statement through the Set-level order bridges of         *)
(*   S02_CauchyComplete (qeq_imp_qeqT, qeq_imp_qle, qleT'_trans).  Each     *)
(*   certified row is then one exact vm_compute comparison of the reduced   *)
(*   bound; the canonical mach_mdot / mach_own_modulus faces are consumed   *)
(*   untouched.                                                             *)
(* Dependencies.  S01_BaseRing (Set-level product And); S02_CauchyComplete  *)
(*   (QleT' = Id (Qle_bool _) true; QeqT; qeq_imp_qeqT; qeq_imp_qle;        *)
(*   qleT'_trans); S03_QExp (q_pow); S11_TP3B5 (arctan_partial,             *)
(*   atan_mag); cast_modulus (mach_mdot, mach_own_modulus);                 *)
(*   planb3_g1_calib (planb3_g1_A/B, verbatim); Stdlib QArith.QArith        *)
(*   QArith.Qabs Lists.List Setoid Morphisms (Qeq setoid rewriting for the  *)
(*   transports).                                                           *)
(* References.  Row face = chong1_exit_core.py:187-191; mdot = :65;         *)
(*   w = :73; depth table = per_n_table.txt + chong1_run1.log L24           *)
(*   (k0(1), k0(5), k0(40) = 3, 20, 159); A/B = planb3_g1_calib.v:36/:83;  *)
(*   external exact-arithmetic sweep of all 79 anchor faces: 79/79 exact.   *)
(* Constructivity.  Zero axioms, zero premises, zero holes; every           *)
(*   statement is Set-valued (And over QleT' boolean identities, no Prop    *)
(*   component inside any carrier); the transports are symbolic Qeq         *)
(*   inductions closing Defined; the only concrete evaluations are the      *)
(*   vm_compute closures on the reduced rows 1..20; no opaque proof         *)
(*   terminator is used anywhere and every declaration stays Defined        *)
(*   (transparent).                                                         *)
(* Build.  coqc -native-compiler no -q -Q <Set world root> "" planb5_p7_hval_table.v *)
(* ========================================================================= *)

Require Import S01_BaseRing S02_CauchyComplete S03_QExp S11_TP3B5
               cast_modulus planb3_g1_calib.
From Stdlib Require Import QArith.QArith QArith.Qabs Lists.List Setoid Morphisms.

(* Canonical 1d depth table k0(n), n = 1..40 (per_n_table.txt; the
   anchors k0(1), k0(5), k0(40) = 3, 20, 159 are logged in
   chong1_run1.log L24).  List + nth form; the Q_scope numeral grab is
   fenced off with a local Close/Open pair around the literal table. *)
Close Scope Q_scope.
Definition p7_hval_k0_list : list nat :=
  3 :: 7 :: 11 :: 15 :: 20 :: 23 :: 26 :: 32 :: 35 :: 38 :: 43 :: 47 ::
  52 :: 56 :: 59 :: 64 :: 67 :: 71 :: 75 :: 80 :: 85 :: 87 :: 92 :: 93
  :: 99 :: 104 :: 107 :: 112 :: 117 :: 120 :: 122 :: 130 :: 133 :: 135
  :: 141 :: 144 :: 145 :: 151 :: 155 :: 159 :: nil%list.
Open Scope Q_scope.

Definition p7_hval_k0 (n : nat) : nat :=
  nth (n - 1) p7_hval_k0_list (0:nat).

(* Canonical 1d bound face (chong1_exit_core.py:187):
   |A_n + B_n * mdot(k0(n))| + 2*|B_n| * w(k0(n)). *)
Definition p7_hval_bound (n : nat) : Q :=
  Qabs ((planb3_g1_A n # 1)%Q + (planb3_g1_B n # 1)%Q
        * mach_mdot (p7_hval_k0 n))
  + 2 * Qabs (planb3_g1_B n # 1)%Q * mach_own_modulus (p7_hval_k0 n).

(* Canonical row face (chong1_exit_core.py:189-190): the bound times 4^n
   stays below 1, carried by the decidable boolean identity QleT'
   (S02_CauchyComplete:201). *)
Definition p7_hval_row (n : nat) : Set :=
  QleT' (p7_hval_bound n * q_pow 4 n) 1.

(* ============================================================ *)
(* Reduced evaluation face.  Same arctan series, one Qred per    *)
(* folding step: the running sum stays in reduced normal form,   *)
(* so the vm evaluation of depth k costs a cubic-in-k rational   *)
(* pipeline instead of the raw cross-product growth of the       *)
(* unreduced accumulation.  Consumed only inside this piece.     *)
(* ============================================================ *)

Fixpoint p7_atan_red (n : nat) (x : Q) : Q :=
  match n with
  | 0%nat => Qred (arctan_term 0 x)
  | Datatypes.S m => Qred (p7_atan_red m x + arctan_term (Datatypes.S m) x)
  end.

Definition p7_mach_mdot_red (k : nat) : Q :=
  Qred (16 * p7_atan_red k (1 # 5) - 4 * p7_atan_red k (1 # 239)).

Definition p7_hval_bound_red (n : nat) : Q :=
  Qred (Qabs (Qred ((planb3_g1_A n # 1)%Q + (planb3_g1_B n # 1)%Q
                    * p7_mach_mdot_red (p7_hval_k0 n)))
        + 2 * Qabs (planb3_g1_B n # 1)%Q
        * Qred (mach_own_modulus (p7_hval_k0 n))).

(* Symbolic transport, term level: the reduced partial sum equals the
   canonical arctan_partial for every depth and every base point, proven
   once by structural induction (cost independent of any concrete depth). *)
Lemma p7_atan_red_eq : forall n x, p7_atan_red n x == arctan_partial n x.
Proof.
  intros n x. induction n as [| m IHm].
  - change (arctan_partial 0%nat x) with (arctan_term 0%nat x).
    apply Qred_correct.
  - change (p7_atan_red (Datatypes.S m) x)
      with (Qred (p7_atan_red m x + arctan_term (Datatypes.S m) x)).
    change (arctan_partial (Datatypes.S m) x)
      with (arctan_partial m x + arctan_term (Datatypes.S m) x).
    rewrite Qred_correct, IHm.
    reflexivity.
Defined.

(* Symbolic transport, Machin level. *)
Lemma p7_mach_mdot_red_eq : forall k, p7_mach_mdot_red k == mach_mdot k.
Proof.
  intro k. unfold p7_mach_mdot_red, mach_mdot.
  rewrite Qred_correct, !p7_atan_red_eq.
  reflexivity.
Defined.

(* Symbolic transport, row-bound level. *)
Lemma p7_bound_red_eq : forall n, p7_hval_bound_red n == p7_hval_bound n.
Proof.
  intro n. unfold p7_hval_bound_red, p7_hval_bound.
  rewrite !Qred_correct, p7_mach_mdot_red_eq.
  reflexivity.
Defined.

(* Row transfer: a reduced row fact carries onto the canonical row
   statement through the Set-level order bridges, all symbolic. *)
Lemma p7_hval_row_from_red : forall n : nat,
  QleT' (p7_hval_bound_red n * q_pow 4 n) 1 -> p7_hval_row n.
Proof.
  intros n Hred.
  assert (HbT : QleT' (p7_hval_bound n * q_pow 4 n)
                      (p7_hval_bound_red n * q_pow 4 n)).
  { apply qeq_imp_qle. apply qeq_imp_qeqT.
    rewrite <- p7_bound_red_eq. reflexivity. }
  exact (qleT'_trans _ _ _ HbT Hred).
Defined.

(* The certified rows n = 1..20 at the canonical depths: each conjunct
   applies the reduced row transfer and then evaluates one exact vm_compute
   comparison of the reduced bound, so a row whose bound exceeded 4^-n
   would surface as a false index and fail reflexivity.  Rows n = 21..40
   are the same Definition p7_hval_row at those indices with the same k0
   table carrying their depths; their rational evaluations exceed the
   per-row budget of this piece and are not machine-certified here (see
   header). *)
Theorem p7_hval_rows_first20 :
    And (p7_hval_row 1) (And (p7_hval_row 2) (And (p7_hval_row 3) (And
  (p7_hval_row 4) (And (p7_hval_row 5) (And (p7_hval_row 6) (And
  (p7_hval_row 7) (And (p7_hval_row 8) (And (p7_hval_row 9) (And
  (p7_hval_row 10) (And (p7_hval_row 11) (And (p7_hval_row 12) (And
  (p7_hval_row 13) (And (p7_hval_row 14) (And (p7_hval_row 15) (And
  (p7_hval_row 16) (And (p7_hval_row 17) (And (p7_hval_row 18) (And
  (p7_hval_row 19) (p7_hval_row 20))))))))))))))))))).
Proof.
  split. { apply (p7_hval_row_from_red 1). vm_compute. reflexivity. }
  split. { apply (p7_hval_row_from_red 2). vm_compute. reflexivity. }
  split. { apply (p7_hval_row_from_red 3). vm_compute. reflexivity. }
  split. { apply (p7_hval_row_from_red 4). vm_compute. reflexivity. }
  split. { apply (p7_hval_row_from_red 5). vm_compute. reflexivity. }
  split. { apply (p7_hval_row_from_red 6). vm_compute. reflexivity. }
  split. { apply (p7_hval_row_from_red 7). vm_compute. reflexivity. }
  split. { apply (p7_hval_row_from_red 8). vm_compute. reflexivity. }
  split. { apply (p7_hval_row_from_red 9). vm_compute. reflexivity. }
  split. { apply (p7_hval_row_from_red 10). vm_compute. reflexivity. }
  split. { apply (p7_hval_row_from_red 11). vm_compute. reflexivity. }
  split. { apply (p7_hval_row_from_red 12). vm_compute. reflexivity. }
  split. { apply (p7_hval_row_from_red 13). vm_compute. reflexivity. }
  split. { apply (p7_hval_row_from_red 14). vm_compute. reflexivity. }
  split. { apply (p7_hval_row_from_red 15). vm_compute. reflexivity. }
  split. { apply (p7_hval_row_from_red 16). vm_compute. reflexivity. }
  split. { apply (p7_hval_row_from_red 17). vm_compute. reflexivity. }
  split. { apply (p7_hval_row_from_red 18). vm_compute. reflexivity. }
  split. { apply (p7_hval_row_from_red 19). vm_compute. reflexivity. }
  apply (p7_hval_row_from_red 20). vm_compute. reflexivity.
Defined.

(* Assumption audit: one line per theorem of this piece. *)
Print Assumptions p7_hval_rows_first20.
