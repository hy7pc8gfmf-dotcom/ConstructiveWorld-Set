(* ===================================================================== References. The module's own batch receipts; no external anchor claimed here.
 Constructivity. Zero axiom face; every statement is carried on the Set layer with explicit witnesses.
*)
(* piu_mu46_witness.v                                                    *)
(*                                                                       *)
(* Mission.  Machine-checkable witness face for the 46-digit mu repair   *)
(*   value of the ZZ2020 (2,2,3) route: dp32-46 = 084985247899917, that  *)
(*   is, mu truncated at 46 digits =                                     *)
(*   7.1032053341370017275057734228103084985247899917, carried as the    *)
(*   exact Q literal [piu_mu46] with denominator 10^46.  The face pins:  *)
(*   (1) the three recorded source literals of the LIBRE3-V票四六 amendment *)
(*   (paper full-precision sigma/tau path nstr66, SPECTRA closed-form    *)
(*   path 62-digit string, OEIS A382497 90-digit data field, plus the    *)
(*   XHATA 65-digit master stream S1-S3 as a fourth cross pin), each     *)
(*   floor-pinned at dp46 to one and the same integer;                   *)
(*   (2) the dp1-31 common depth MU31 shared by the witness, the N/tau   *)
(*   artifact ratio, and the tree truncation face 1 + sigma/tau of       *)
(*   [piu_zz_constants] (the compatibility segment at dp1-31);           *)
(*   (3) the death verdict of both legacy dp32-46 candidate families     *)
(*   (277434585821130 and 277576615570510) as mu data: their floor pins  *)
(*   at dp46 differ from the witness pin while both agree with the       *)
(*   witness at dp1-31;                                                  *)
(*   (4) the 32-digit sigma/tau tree literals as true truncations of the *)
(*   recorded full-precision values (V票四六 200-digit verification face);  *)
(*   (5) the dp32-46 segment split                                       *)
(*   mu46_num = MU31 * 10^15 + 84985247899917 (field 084985247899917),   *)
(*   and the truncation boundary fact that this witness face carries no  *)
(*   dp47 information (floor47 of the witness = mu46_num * 10).          *)
(*                                                                       *)
(* Interface.  Set-side boolean judgment faces named [mu46_*], each a    *)
(*   [bool] built from [Z.eqb] / [Qeq_bool] over exact Q arithmetic with *)
(*   the tree floor idiom Z.div (Qnum x * 10^k) (Z.pos (Qden x)).  One   *)
(*   theorem per face states [face = true] and is proved by              *)
(*   [vm_compute; reflexivity].  Every theorem carries a GRADE line      *)
(*   immediately before [Qed]; all proofs here are C (computational      *)
(*   witness).  No 假设面, no axiom, no classical logic, no Reals.   *)
(*                                                                       *)
(* Dependencies.  Stdlib [ZArith], [QArith.QArith], [QArith.Qabs]; the   *)
(*   tree baseline module [piu_zz_constants] (its [piu_zzc_sigma]/       *)
(*   [piu_zzc_tau] 32-digit truncation literals, its MU31 anchor         *)
(*   [piu_zzc_mu_223_lit], and its [piu_zzc_mu_223] face 1 + sigma/tau,  *)
(*   consumed here as truncation-window artifact B).                     *)
(*                                                                       *)
(* Evidence.  Honest anchor E-a: every digit string below is the LIBRE3  *)
(*   final verdict value (LIBRE3-V票四六 amendment articles 1 to 3;         *)
(*   LIBRE3-XHATA section 4 four-source table; LIBRE3-VSINGLE face F-E;  *)
(*   volume LIBRE3-VERDICTS-落岸批.md).  Per the V票四六 citation rule    *)
(*   article 6, dp32-46 is quotable only as the amendment value at read  *)
(*   level with a T5-pending tag.  This file pins digits and their exact *)
(*   arithmetic; it claims neither a proof of T5 nor that the digits     *)
(*   equal the true mu beyond that read-level three-source agreement.    *)
(*   Receipt shape: coqc exit 0, .vo magic 436f7121 000160bc, coqchk     *)
(*   exit 0 with 公理面 none, Print Assumptions closed per theorem.      *)
(*                                                                       *)
(* Build.  coqc -native-compiler no -q                                   *)
(*   -Q D:/ComplexAnalysis/ConstructiveWorld-Set/ConstructiveWorld_Live  *)
(*   "" -o <wave>/piu_mu46_witness.vo <wave>/s1/piu_mu46_witness.v       *)
(*   (compile wrapped by cpu_guard v3; see the wave receipt).            *)
(* ===================================================================== *)

From Stdlib Require Import ZArith QArith.QArith QArith.Qabs.
Require Import piu_zz_constants.

Open Scope Q_scope.

(* ============================================================ *)
(*  Section 1.  Witness core: the 46-digit repair value as exact Q. *)
(* ============================================================ *)

(* The 46-digit witness 7.1032053341370017275057734228103084985247899917.
   Numerator = floor(mu * 10^46) = 47 digits = "7" + dp1..dp46 (the tree
   t46 convention of LIBRE3-V票四六 amendment article 3, value t46_new);
   denominator 10^46, per the work-order shape "46-digit value = Q
   literal with denominator 10^46". *)
Definition piu_mu46 : Q :=
  (71032053341370017275057734228103084985247899917 #
   10000000000000000000000000000000000000000000000)%Q.

Definition mu46_num : Z := 71032053341370017275057734228103084985247899917%Z.

(* dp1-31 common depth MU31 = floor(mu * 10^31), the anchor depth of the
   tree constants module (piu_zzc_mu_223_lit) and of zt95. *)
Definition mu46_MU31 : Z := 71032053341370017275057734228103%Z.

(* Floor-pin helpers, tree idiom of piu_zz_constants.v (lemma
   piu_zzc_mu223_floor26 shape): Z.div floors for a positive denominator. *)
Definition mu46_pin26 (x : Q) : Z :=
  Z.div (Qnum x * 100000000000000000000000000)%Z (Z.pos (Qden x)).
Definition mu46_pin31 (x : Q) : Z :=
  Z.div (Qnum x * 10000000000000000000000000000000)%Z (Z.pos (Qden x)).
Definition mu46_pin32 (x : Q) : Z :=
  Z.div (Qnum x * 100000000000000000000000000000000)%Z (Z.pos (Qden x)).
Definition mu46_pin33 (x : Q) : Z :=
  Z.div (Qnum x * 1000000000000000000000000000000000)%Z (Z.pos (Qden x)).
Definition mu46_pin46 (x : Q) : Z :=
  Z.div (Qnum x * 10000000000000000000000000000000000000000000000)%Z
        (Z.pos (Qden x)).
Definition mu46_pin47 (x : Q) : Z :=
  Z.div (Qnum x * 100000000000000000000000000000000000000000000000)%Z
        (Z.pos (Qden x)).

(* ============================================================ *)
(*  Section 2.  The three source literals (LIBRE3-V票四六 amendment article 2 *)
(*  reconciliation list), each in its own recorded face. *)
(* ============================================================ *)

(* Source 1, paper full-precision sigma/tau path (V票四六 route 2, mpmath
   200 digits, output string muOE nstr66, 66 significant digits). *)
Definition mu46_src_paper_nstr66 : Q :=
  (710320533413700172750577342281030849852478999178718083378139971797 #
   100000000000000000000000000000000000000000000000000000000000000000)%Q.

(* Source 2, SPECTRA closed-form path (recorded 65dp string, 62
   significant digits). *)
Definition mu46_src_spectra : Q :=
  (71032053341370017275057734228103084985247899917871808337813997 #
   10000000000000000000000000000000000000000000000000000000000000)%Q.

(* Source 3, OEIS A382497 data field, 90-digit decimal. *)
Definition mu46_src_oeis90 : Q :=
  (710320533413700172750577342281030849852478999178718083378139971797313589521464610599642211 #
   100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)%Q.

(* Fourth cross pin, XHATA master stream 65 digits (S1 cap S3 dual
   source), 65 significant digits. *)
Definition mu46_src_master65 : Q :=
  (71032053341370017275057734228103084985247899917871808337813997179 #
   10000000000000000000000000000000000000000000000000000000000000000)%Q.

(* Fifth cross pin, V票四六 own 99dp computed value, 100 significant
   digits (amendment article 2 extended record). *)
Definition mu46_src_vt99 : Q :=
  (7103205334137001727505773422810308498524789991787180833781399717973135895214646105996422110003552638 #
   1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)%Q.

(* ============================================================ *)
(*  Section 3.  Artifact faces (legacy candidate families, dead at dp32-46). *)
(* ============================================================ *)

(* Artifact A, the integer ratio N/tau = 202657443708768877 /
   28530421714662509 whose long division self-continuation produced the
   legacy 46-digit literal (zt96 inline literal, dp32-46 = 277434585821130;
   Legendre non-convergent, delta * tau^2 = 15.665). *)
Definition mu46_artifact_ratio : Q :=
  (202657443708768877 # 28530421714662509)%Q.

(* Artifact B, the tree truncation face 1 + sigma/tau of the 32-digit
   sigma/tau literals, exactly [piu_zzc_mu_223] of piu_zz_constants.v
   (its own dp32-46 continuation is 277576615570510; the beyond-window
   reading is already annotated in that module).  Consumed as is, no
   local redefinition, so the linkage to the tree face is definitional. *)

(* ============================================================ *)
(*  Section 4.  Full-precision recorded sigma/tau (V票四六 route 2 output) *)
(*  for the true-truncation compatibility face of the tree literals. *)
(* ============================================================ *)

(* sigma' = ln N3 + C, recorded 11.6138900453310482052898462986673535873775 *)
Definition mu46_sig_full : Q :=
  (116138900453310482052898462986673535873775 #
   10000000000000000000000000000000000000000)%Q.

(* tau' = -ln|N1| - C, recorded 1.90291648559998216823282018815429659258605 *)
Definition mu46_tau_full : Q :=
  (190291648559998216823282018815429659258605 #
   100000000000000000000000000000000000000000)%Q.

(* ============================================================ *)
(*  Section 5.  Boolean judgment faces (Set side). *)
(* ============================================================ *)

(* J1. Witness self-pin at dp46 and the dp47 truncation boundary. *)
Definition mu46_witness_self_pin : bool :=
  andb (Z.eqb (mu46_pin46 piu_mu46) mu46_num)
       (Z.eqb (mu46_pin47 piu_mu46) (mu46_num * 10)%Z).

(* J2. Three-source agreement: every recorded source literal floor-pins
   at dp46 to mu46_num (the amendment agreement theorem). *)
Definition mu46_three_source_pin : bool :=
  andb (Z.eqb (mu46_pin46 mu46_src_paper_nstr66) mu46_num)
  (andb (Z.eqb (mu46_pin46 mu46_src_spectra) mu46_num)
  (andb (Z.eqb (mu46_pin46 mu46_src_oeis90) mu46_num)
  (andb (Z.eqb (mu46_pin46 mu46_src_master65) mu46_num)
        (Z.eqb (mu46_pin46 mu46_src_vt99) mu46_num)))).

(* J3. dp1-31 compatibility segment: witness, artifact ratio, and the
   tree truncation face all floor-pin at dp31 to MU31. *)
Definition mu46_dp31_compat : bool :=
  andb (Z.eqb (mu46_pin31 piu_mu46) mu46_MU31)
       (andb (Z.eqb (mu46_pin31 mu46_artifact_ratio) mu46_MU31)
             (Z.eqb (mu46_pin31 piu_zzc_mu_223) mu46_MU31)).

(* J4. Tree anchor faces: the MU31 literal equals the anchor depth as a
   rational, and the tree truncation face reproduces its own floor26
   lemma value 710320533413700172750577342 and the dp26-33 continuation
   tail 2281 0327 of the module annotation. *)
Definition mu46_tree_mu31_anchor : bool :=
  Qeq_bool piu_zzc_mu_223_lit (mu46_MU31 # 10000000000000000000000000000000)%Q.

Definition mu46_tree_anchor26_33 : bool :=
  andb (Z.eqb (mu46_pin26 piu_zzc_mu_223) 710320533413700172750577342%Z)
       (Z.eqb (mu46_pin33 piu_zzc_mu_223) 7103205334137001727505773422810327%Z).

(* J5. sigma/tau 32-digit tree literals are true truncations of the
   recorded full-precision values at dp32. *)
Definition mu46_sigtau_trunc32_compat : bool :=
  andb
    (Qeq_bool piu_zzc_sigma
       ((mu46_pin32 mu46_sig_full) # 100000000000000000000000000000000)%Q)
    (Qeq_bool piu_zzc_tau
       ((mu46_pin32 mu46_tau_full) # 100000000000000000000000000000000)%Q).

(* J6. Artifact kill at dp46: neither legacy candidate family pins to
   the witness integer. *)
Definition mu46_artifact_kill : bool :=
  andb (negb (Z.eqb (mu46_pin46 mu46_artifact_ratio) mu46_num))
       (negb (Z.eqb (mu46_pin46 piu_zzc_mu_223) mu46_num)).

(* J7. Artifact tail pins: both legacy dp32-46 fields are exactly the
   recorded segments 277434585821130 and 277576615570510 (so the kill
   in J6 is the recorded disagreement, not an off-by-one elsewhere). *)
Definition mu46_artifact_tail_pins : bool :=
  andb
    (Z.eqb (mu46_pin46 mu46_artifact_ratio)
           (mu46_MU31 * 1000000000000000 + 277434585821130)%Z)
    (Z.eqb (mu46_pin46 piu_zzc_mu_223)
           (mu46_MU31 * 1000000000000000 + 277576615570510)%Z).

(* J8. dp32-46 segment split of the witness: dp32-46 field
   084985247899917 = mu46_num - MU31 * 10^15. *)
Definition mu46_dp32_segment : bool :=
  Z.eqb mu46_num (mu46_MU31 * 1000000000000000 + 84985247899917)%Z.

(* ============================================================ *)
(*  Section 6.  Theorems: one per judgment face, all unconditional, *)
(*  all GRADE: C (computational witness). *)
(* ============================================================ *)

Theorem mu46_witness_self_pin_true : mu46_witness_self_pin = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions mu46_witness_self_pin_true.

Theorem mu46_three_source_pin_true : mu46_three_source_pin = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions mu46_three_source_pin_true.

Theorem mu46_dp31_compat_true : mu46_dp31_compat = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions mu46_dp31_compat_true.

Theorem mu46_tree_mu31_anchor_true : mu46_tree_mu31_anchor = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions mu46_tree_mu31_anchor_true.

Theorem mu46_tree_anchor26_33_true : mu46_tree_anchor26_33 = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions mu46_tree_anchor26_33_true.

Theorem mu46_sigtau_trunc32_compat_true : mu46_sigtau_trunc32_compat = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions mu46_sigtau_trunc32_compat_true.

Theorem mu46_artifact_kill_true : mu46_artifact_kill = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions mu46_artifact_kill_true.

Theorem mu46_artifact_tail_pins_true : mu46_artifact_tail_pins = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions mu46_artifact_tail_pins_true.

Theorem mu46_dp32_segment_true : mu46_dp32_segment = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions mu46_dp32_segment_true.

(* =========================== receipt note =========================== *)
(*  All nine theorems above are unconditional computational witnesses   *)
(*  over closed Q literals; no axiom, no 承认式, no classical step, no   *)
(*  Reals anywhere in this file.  The face answers the seat ticket:     *)
(*  46-digit repair witness with Q carrier denominator 10^46, three-    *)
(*  source floor-pin agreement theorem, dp1-31 compatibility segment    *)
(*  against piu_zz_constants sigma/tau truncation faces, and the vm_    *)
(*  compute death verdict of the two legacy dp32-46 candidate families. *)
(* ==================================================================== *)
