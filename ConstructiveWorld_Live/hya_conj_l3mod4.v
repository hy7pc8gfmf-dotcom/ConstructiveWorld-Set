(* Mission. Finite verification face of the l3mod4 open question [open   *)
(* layer, never a universal theorem]: for a prime l = 3 (mod 4) the         *)
(* four-factor root set {n : 8n+c = 0 mod l, c in {1,4,5,6}} has coverage   *)
(* density < 1, hence a gap class exists; p(n) is the per-n BBP bracket of  *)
(* pn3_bbp_formula.v:2-4 and, mod an odd prime l, p(n) = 0 mod l iff        *)
(* q(n) = 120n^2 + 151n + 47 = 0 mod l (l3m_num_eq8q). Assigned primes      *)
(* l = 3, 7, 11, 19 (3 mod 4); controls l = 5, 13, 17 (1 mod 4). Honest     *)
(* verdict rows: l = 3 REFUTED-LOCAL (full coverage, density face false,    *)
(* gaps empty, defined-and-nonzero count 0); l = 7, 11, 19 VERIFIED-LOCAL   *)
(* (density 4/l < 1, gaps nonempty, strong clean); controls show the same   *)
(* leg2/leg3 shape (3/5 at l = 5 by the root collision c=1 = c=6, 4/l at    *)
(* 13 and 17): disc(q) = 241 with (241/l) rides l mod 241, not l mod 4 --   *)
(* reported as measured. A driver-row probe at l = 251 refutes even the     *)
(* qualified strong form (q roots {32,178} vs denominator roots             *)
(* {62,94,125,219}, disjoint); it stays outside this seven-prime module.    *)
(* E-a anchor: no normality claim here.                                     *)
(* Dependencies. Stdlib ZArith, Bool, List; nothing else; zero live         *)
(* requires.                                                                *)
(* References. prereg-l3mod4.json md5 ce0f2df77c745ad16cfc7552421a1b5a (v1, *)
(* pinned before the first run) and prereg-l3mod4-v2.json md5               *)
(* 922833aaff5d48ffdab63f57b789583d (single delta: P4-weak-count 247 ->     *)
(* 245); three runs byte-identical md5 af73409d7269de33eb7c8a47324eb962 x3, *)
(* rc0 x3, 38 rows 0 failures, designed-red 6/6, unexpected 0;              *)
(* SHARED-BRIEF-PI-NORM (canon document, md5 1108b0d6e4675a74efda13dc1c-    *)
(* 24270d); piu_zz_e_carrier.v:655-664 (Hesc carrier); planb4_g1_ab_def.v   *)
(* :60-74 (A/B streams); pn3_bbp_formula.v:2-4.                             *)
(* Constructivity. Every theorem unconditional: no Section, no premise,  *)
(* no axiom; vm_compute closures over finite decidable Z arithmetic,        *)
(* l3m_num_eq8q by ring. Build. coqc (Rocq 9.3) -q -Q <sandbox root> ""     *)
(* hya_conj_l3mod4.v; rocqchk -bytecode-compiler yes; failure is loud.      *)
From Stdlib Require Import ZArith Bool List.
Import ListNotations.
Open Scope Z_scope.

(* ==== Section 0. the four-factor window, the bracket numerator, and the === *)
(* ==== reduced quadratic face                                            === *)

(* the per-n BBP bracket numerator over the common denominator              *)
(* (8n+1)(8n+4)(8n+5)(8n+6), weights 4, -2, -1, -1 (pn3_bbp_formula.v:2-4). *)
Definition l3m_num (n : Z) : Z :=
  4 * (8*n+4) * (8*n+5) * (8*n+6)
  - 2 * (8*n+1) * (8*n+5) * (8*n+6)
  - (8*n+1) * (8*n+4) * (8*n+6)
  - (8*n+1) * (8*n+4) * (8*n+5).

(* the reduced face: l3m_num n = 8 * q(n); mod an odd prime l the factor 8  *)
(* is invertible, so p(n) = 0 mod l iff q(n) = 0 mod l.                     *)
Definition l3m_q (n : Z) : Z := 120 * n^2 + 151 * n + 47.

(* [unconditional] the structural bridge identity *)
Theorem l3m_num_eq8q : forall n : Z, l3m_num n = 8 * l3m_q n.
Proof. intros n. unfold l3m_num, l3m_q. ring. Qed.

(* a class n mod l is a root class iff one of the four factors vanishes     *)
Definition Zrootb (l : Z) (n : nat) : bool :=
  (Z.eqb (Z.rem (8 * Z.of_nat n + 1) l) 0)
  || (Z.eqb (Z.rem (8 * Z.of_nat n + 4) l) 0)
  || (Z.eqb (Z.rem (8 * Z.of_nat n + 5) l) 0)
  || (Z.eqb (Z.rem (8 * Z.of_nat n + 6) l) 0).

(* ==== Section 1. per-prime class lists (check tables, cross-pinned)  ==== *)
(* the class list section reads in nat scope so the list literals parse as  *)
(* nat under the file-level Z scope; the section closes back to Z.          *)

Section ClassLists.
Open Scope nat_scope.

Definition classes_3  : list nat := [0;1;2].
Definition classes_5  : list nat := [0;1;2;3;4].
Definition classes_7  : list nat := [0;1;2;3;4;5;6].
Definition classes_11 : list nat := [0;1;2;3;4;5;6;7;8;9;10].
Definition classes_13 : list nat := [0;1;2;3;4;5;6;7;8;9;10;11;12].
Definition classes_17 : list nat := [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16].
Definition classes_19 : list nat :=
  [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16;17;18].

Definition roots_3  : list nat := [0;1;2].
Definition roots_5  : list nat := [0;2;3].
Definition roots_7  : list nat := [1;2;3;6].
Definition roots_11 : list nat := [2;4;5;9].
Definition roots_13 : list nat := [1;6;8;9].
Definition roots_17 : list nat := [2;8;10;12].
Definition roots_19 : list nat := [4;7;9;16].

(* the gap lists: classes where all four factors survive mod l; at l = 3    *)
(* the list is empty (full coverage) - the open-question refutation face.      *)
Definition gaps_3  : list nat := [].
Definition gaps_5  : list nat := [1;4].
Definition gaps_7  : list nat := [0;4;5].
Definition gaps_11 : list nat := [0;1;3;6;7;8;10].
Definition gaps_13 : list nat := [0;2;3;4;5;7;10;11;12].
Definition gaps_17 : list nat := [0;1;3;4;5;6;7;9;11;13;14;15;16].
Definition gaps_19 : list nat := [0;1;2;3;5;6;8;10;11;12;13;14;15;17;18].

Close Scope nat_scope.
End ClassLists.

(* ==== Section 2. classification faces: the lists are pinned against the === *)
(* ==== decidable root predicate on every class                          === *)

(* [unconditional] l = 3: a class is a root class iff listed in roots_3 *)
Theorem l3m_roots_class_3 :
  forallb (fun n => Bool.eqb (Zrootb 3 n) (existsb (Nat.eqb n) roots_3)) classes_3 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_roots_class_5 :
  forallb (fun n => Bool.eqb (Zrootb 5 n) (existsb (Nat.eqb n) roots_5)) classes_5 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_roots_class_7 :
  forallb (fun n => Bool.eqb (Zrootb 7 n) (existsb (Nat.eqb n) roots_7)) classes_7 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_roots_class_11 :
  forallb (fun n => Bool.eqb (Zrootb 11 n) (existsb (Nat.eqb n) roots_11)) classes_11 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_roots_class_13 :
  forallb (fun n => Bool.eqb (Zrootb 13 n) (existsb (Nat.eqb n) roots_13)) classes_13 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_roots_class_17 :
  forallb (fun n => Bool.eqb (Zrootb 17 n) (existsb (Nat.eqb n) roots_17)) classes_17 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_roots_class_19 :
  forallb (fun n => Bool.eqb (Zrootb 19 n) (existsb (Nat.eqb n) roots_19)) classes_19 = true.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional] a class fails every factor iff listed in gaps_l *)
Theorem l3m_gaps_class_3 :
  forallb (fun n => Bool.eqb (negb (Zrootb 3 n)) (existsb (Nat.eqb n) gaps_3)) classes_3 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_gaps_class_5 :
  forallb (fun n => Bool.eqb (negb (Zrootb 5 n)) (existsb (Nat.eqb n) gaps_5)) classes_5 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_gaps_class_7 :
  forallb (fun n => Bool.eqb (negb (Zrootb 7 n)) (existsb (Nat.eqb n) gaps_7)) classes_7 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_gaps_class_11 :
  forallb (fun n => Bool.eqb (negb (Zrootb 11 n)) (existsb (Nat.eqb n) gaps_11)) classes_11 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_gaps_class_13 :
  forallb (fun n => Bool.eqb (negb (Zrootb 13 n)) (existsb (Nat.eqb n) gaps_13)) classes_13 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_gaps_class_17 :
  forallb (fun n => Bool.eqb (negb (Zrootb 17 n)) (existsb (Nat.eqb n) gaps_17)) classes_17 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_gaps_class_19 :
  forallb (fun n => Bool.eqb (negb (Zrootb 19 n)) (existsb (Nat.eqb n) gaps_19)) classes_19 = true.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional] root counts: 3,3,4,4,4,4,4 for l = 3,5,7,11,13,17,19 *)
Theorem l3m_count_3  : length (filter (Zrootb 3) classes_3) = 3%nat.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_count_5  : length (filter (Zrootb 5) classes_5) = 3%nat.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_count_7  : length (filter (Zrootb 7) classes_7) = 4%nat.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_count_11 : length (filter (Zrootb 11) classes_11) = 4%nat.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_count_13 : length (filter (Zrootb 13) classes_13) = 4%nat.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_count_17 : length (filter (Zrootb 17) classes_17) = 4%nat.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_count_19 : length (filter (Zrootb 19) classes_19) = 4%nat.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional] gap counts: 0,2,3,7,9,13,15 for l = 3,5,7,11,13,17,19 *)
Theorem l3m_gapcount_3  : length gaps_3 = 0%nat.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_gapcount_5  : length gaps_5 = 2%nat.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_gapcount_7  : length gaps_7 = 3%nat.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_gapcount_11 : length gaps_11 = 7%nat.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_gapcount_13 : length gaps_13 = 9%nat.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_gapcount_17 : length gaps_17 = 13%nat.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_gapcount_19 : length gaps_19 = 15%nat.
Proof. vm_compute. reflexivity. Qed.

(* ==== Section 3. the density faces and the l = 3 refutation face       ==== *)

(* [unconditional] THE REFUTATION FACE at l = 3: every class mod 3 is a    *)
(* root class (full coverage, density 3/3 = 1, no gap exists)              *)
Theorem l3m_fullcov_3 : forallb (Zrootb 3) classes_3 = true.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional] density < 1 face: true at the six primes l >= 5 *)
Theorem l3m_density_5  : (length (filter (Zrootb 5) classes_5) <? 5)%nat = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_density_7  : (length (filter (Zrootb 7) classes_7) <? 7)%nat = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_density_11 : (length (filter (Zrootb 11) classes_11) <? 11)%nat = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_density_13 : (length (filter (Zrootb 13) classes_13) <? 13)%nat = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_density_17 : (length (filter (Zrootb 17) classes_17) <? 17)%nat = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_density_19 : (length (filter (Zrootb 19) classes_19) <? 19)%nat = true.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional] and false at l = 3: the open-question leg1 verdict row *)
Theorem l3m_density_3_refuted :
  (length (filter (Zrootb 3) classes_3) <? 3)%nat = false.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional] gap nonemptiness at the six primes l >= 5 *)
Theorem l3m_gapnonempty_5  : (0 <? length gaps_5)%nat = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_gapnonempty_7  : (0 <? length gaps_7)%nat = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_gapnonempty_11 : (0 <? length gaps_11)%nat = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_gapnonempty_13 : (0 <? length gaps_13)%nat = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_gapnonempty_17 : (0 <? length gaps_17)%nat = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_gapnonempty_19 : (0 <? length gaps_19)%nat = true.
Proof. vm_compute. reflexivity. Qed.

(* ==== Section 4. the strong-clean faces on the gap lists               ==== *)

(* on every gap class the bracket is defined (no factor vanishes) and      *)
(* [strong clean] says it is nonzero: q(n) =/= 0 mod l on every gap class. *)
(* [unconditional] q-side strong clean; at l = 3 the fold is vacuous       *)
(* (empty gap list) - the honest reading rides l3m_gapcount_3 = 0 and the  *)
(* defnonzero vector head = 0 below, never this vacuous true alone.        *)
Theorem l3m_qclean_3_vacuous :
  forallb (fun n => negb (Z.eqb (Z.rem (l3m_q (Z.of_nat n)) 3) 0)) gaps_3 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_qclean_5 :
  forallb (fun n => negb (Z.eqb (Z.rem (l3m_q (Z.of_nat n)) 5) 0)) gaps_5 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_qclean_7 :
  forallb (fun n => negb (Z.eqb (Z.rem (l3m_q (Z.of_nat n)) 7) 0)) gaps_7 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_qclean_11 :
  forallb (fun n => negb (Z.eqb (Z.rem (l3m_q (Z.of_nat n)) 11) 0)) gaps_11 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_qclean_13 :
  forallb (fun n => negb (Z.eqb (Z.rem (l3m_q (Z.of_nat n)) 13) 0)) gaps_13 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_qclean_17 :
  forallb (fun n => negb (Z.eqb (Z.rem (l3m_q (Z.of_nat n)) 17) 0)) gaps_17 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_qclean_19 :
  forallb (fun n => negb (Z.eqb (Z.rem (l3m_q (Z.of_nat n)) 19) 0)) gaps_19 = true.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional] numerator-side strong clean (same shape on l3m_num) *)
Theorem l3m_numclean_5 :
  forallb (fun n => negb (Z.eqb (Z.rem (l3m_num (Z.of_nat n)) 5) 0)) gaps_5 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_numclean_7 :
  forallb (fun n => negb (Z.eqb (Z.rem (l3m_num (Z.of_nat n)) 7) 0)) gaps_7 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_numclean_11 :
  forallb (fun n => negb (Z.eqb (Z.rem (l3m_num (Z.of_nat n)) 11) 0)) gaps_11 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_numclean_13 :
  forallb (fun n => negb (Z.eqb (Z.rem (l3m_num (Z.of_nat n)) 13) 0)) gaps_13 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_numclean_17 :
  forallb (fun n => negb (Z.eqb (Z.rem (l3m_num (Z.of_nat n)) 17) 0)) gaps_17 = true.
Proof. vm_compute. reflexivity. Qed.
Theorem l3m_numclean_19 :
  forallb (fun n => negb (Z.eqb (Z.rem (l3m_num (Z.of_nat n)) 19) 0)) gaps_19 = true.
Proof. vm_compute. reflexivity. Qed.

(* ==== Section 5. composite verdict vectors                             ==== *)

(* density < 1 truth vector, l order [3,5,7,11,13,17,19]: the head false   *)
(* is the l = 3 refutation row of the open-question leg1.                     *)
Definition l3m_density_vec : list bool :=
  (length (filter (Zrootb 3) classes_3)   <? 3)%nat
  :: (length (filter (Zrootb 5) classes_5)   <? 5)%nat
  :: (length (filter (Zrootb 7) classes_7)   <? 7)%nat
  :: (length (filter (Zrootb 11) classes_11) <? 11)%nat
  :: (length (filter (Zrootb 13) classes_13) <? 13)%nat
  :: (length (filter (Zrootb 17) classes_17) <? 17)%nat
  :: (length (filter (Zrootb 19) classes_19) <? 19)%nat
  :: nil.

(* defined-and-nonzero class count per prime: classes that are gap classes *)
(* AND carry q(n) =/= 0 mod l.  The head 0 is the honest l = 3 row: no      *)
(* class mod 3 leaves the bracket defined, so the weak leg is FALSE there. *)
Definition l3m_defnonzero (l : Z) (ns : list nat) : nat :=
  length (filter (fun n => negb (Zrootb l n)
                          && negb (Z.eqb (Z.rem (l3m_q (Z.of_nat n)) l) 0)) ns).
Definition l3m_defnonzero_vec : list nat :=
  l3m_defnonzero 3 classes_3 :: l3m_defnonzero 5 classes_5
  :: l3m_defnonzero 7 classes_7 :: l3m_defnonzero 11 classes_11
  :: l3m_defnonzero 13 classes_13 :: l3m_defnonzero 17 classes_17
  :: l3m_defnonzero 19 classes_19 :: nil.

(* [unconditional] the density verdict vector *)
Theorem l3m_density_vec_face :
  l3m_density_vec = false :: true :: true :: true :: true :: true :: true :: nil.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional] the defined-and-nonzero verdict vector *)
Theorem l3m_defnonzero_vec_face :
  l3m_defnonzero_vec = (0 :: 2 :: 3 :: 7 :: 9 :: 13 :: 15 :: nil)%nat.
Proof. vm_compute. reflexivity. Qed.

(* ==== Section 6. assumption census                                     ==== *)

Print Assumptions l3m_num_eq8q.
Print Assumptions l3m_roots_class_3.
Print Assumptions l3m_roots_class_5.
Print Assumptions l3m_roots_class_7.
Print Assumptions l3m_roots_class_11.
Print Assumptions l3m_roots_class_13.
Print Assumptions l3m_roots_class_17.
Print Assumptions l3m_roots_class_19.
Print Assumptions l3m_gaps_class_3.
Print Assumptions l3m_gaps_class_5.
Print Assumptions l3m_gaps_class_7.
Print Assumptions l3m_gaps_class_11.
Print Assumptions l3m_gaps_class_13.
Print Assumptions l3m_gaps_class_17.
Print Assumptions l3m_gaps_class_19.
Print Assumptions l3m_count_3.
Print Assumptions l3m_count_5.
Print Assumptions l3m_count_7.
Print Assumptions l3m_count_11.
Print Assumptions l3m_count_13.
Print Assumptions l3m_count_17.
Print Assumptions l3m_count_19.
Print Assumptions l3m_gapcount_3.
Print Assumptions l3m_gapcount_5.
Print Assumptions l3m_gapcount_7.
Print Assumptions l3m_gapcount_11.
Print Assumptions l3m_gapcount_13.
Print Assumptions l3m_gapcount_17.
Print Assumptions l3m_gapcount_19.
Print Assumptions l3m_fullcov_3.
Print Assumptions l3m_density_5.
Print Assumptions l3m_density_7.
Print Assumptions l3m_density_11.
Print Assumptions l3m_density_13.
Print Assumptions l3m_density_17.
Print Assumptions l3m_density_19.
Print Assumptions l3m_density_3_refuted.
Print Assumptions l3m_gapnonempty_5.
Print Assumptions l3m_gapnonempty_7.
Print Assumptions l3m_gapnonempty_11.
Print Assumptions l3m_gapnonempty_13.
Print Assumptions l3m_gapnonempty_17.
Print Assumptions l3m_gapnonempty_19.
Print Assumptions l3m_qclean_3_vacuous.
Print Assumptions l3m_qclean_5.
Print Assumptions l3m_qclean_7.
Print Assumptions l3m_qclean_11.
Print Assumptions l3m_qclean_13.
Print Assumptions l3m_qclean_17.
Print Assumptions l3m_qclean_19.
Print Assumptions l3m_numclean_5.
Print Assumptions l3m_numclean_7.
Print Assumptions l3m_numclean_11.
Print Assumptions l3m_numclean_13.
Print Assumptions l3m_numclean_17.
Print Assumptions l3m_numclean_19.
Print Assumptions l3m_density_vec_face.
Print Assumptions l3m_defnonzero_vec_face.
