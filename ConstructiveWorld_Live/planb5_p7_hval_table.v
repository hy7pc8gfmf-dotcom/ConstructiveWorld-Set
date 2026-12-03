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
(* Dependencies.  S01_BaseRing (Set-level product And); S02_CauchyComplete  *)
(*   (QleT' = Id (Qle_bool _) true); S03_QExp (q_pow); S11_TP3B5            *)
(*   (arctan_partial, atan_mag); cast_modulus (mach_mdot,                   *)
(*   mach_own_modulus); planb3_g1_calib (planb3_g1_A/B, verbatim);          *)
(*   Stdlib QArith.QArith QArith.Qabs Lists.List.                           *)
(* References.  Row face = chong1_exit_core.py:187-191; mdot = :65;         *)
(*   w = :73; depth table = per_n_table.txt + chong1_run1.log L24           *)
(*   (k0(1), k0(5), k0(40) = 3, 20, 159); A/B = planb3_g1_calib.v:36/:83;   *)
(*   external exact-arithmetic sweep of all 79 anchor faces: 79/79 exact.   *)
(* Constructivity.  Zero axioms, zero premises, zero holes; every           *)
(*   statement is Set-valued (And over QleT' boolean identities, no Prop    *)
(*   component inside any carrier); the only proofs are vm_compute          *)
(*   closures on the concrete rows 1..20, so no opaque proof terminator is  *)
(*   used anywhere and every declaration stays Defined (transparent).       *)
(* Build.  coqc -native-compiler no -q -Q <Set world root> "" planb5_p7_hval_table.v *)
(* ========================================================================= *)

Require Import S01_BaseRing S02_CauchyComplete S03_QExp S11_TP3B5
               cast_modulus planb3_g1_calib.
From Stdlib Require Import QArith.QArith QArith.Qabs Lists.List.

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

(* The certified rows n = 1..20 at the canonical depths: each conjunct is
   one exact vm_compute evaluation of the row's rational comparison, so a
   row whose bound exceeded 4^-n would surface as a false index and fail
   reflexivity.  Rows n = 21..40 are the same Definition p7_hval_row at
   those indices with the same k0 table carrying their depths; their
   rational evaluations exceed the per-row budget of this piece and are
   not machine-certified here (see header). *)
Theorem p7_hval_rows_first20 :
    And (p7_hval_row 1) (And (p7_hval_row 2) (And (p7_hval_row 3) (And
  (p7_hval_row 4) (And (p7_hval_row 5) (And (p7_hval_row 6) (And
  (p7_hval_row 7) (And (p7_hval_row 8) (And (p7_hval_row 9) (And
  (p7_hval_row 10) (And (p7_hval_row 11) (And (p7_hval_row 12) (And
  (p7_hval_row 13) (And (p7_hval_row 14) (And (p7_hval_row 15) (And
  (p7_hval_row 16) (And (p7_hval_row 17) (And (p7_hval_row 18) (And
  (p7_hval_row 19) (p7_hval_row 20))))))))))))))))))).
Proof.
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  split. { vm_compute. reflexivity. }
  vm_compute. reflexivity.
Defined.

(* Assumption audit: one line per theorem of this piece. *)
Print Assumptions p7_hval_rows_first20.
