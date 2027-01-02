(* zt99_stmt_census_witness.v - stmt-family census seat, wave-mu-071, batch SETCI-RSI-MU-071. *)
(* Mission. Machine-checked core of the statement-shape census (survey volume stmt-survey.md):
   the artifact-ratio web pins (overlay Zt99Defs.v byte-verbatim), the VT46 article-3 repair
   values (LIBRE3-VERDICTS-20270101.md L1276-1281, cross-pinned against piu_mu46_witness.v
   mu46_num), and the census verdict faces C1-C12n classifying the zt99 stmt_011-019 vacgen
   family and the zt96 cast face into value-swap / reshape / artifact-coupled classes.
   Values were piped file -> python (-I, Fraction/BigInt zero float, triple-path same) -> this
   text; no literal below was hand-typed.
   Dependencies. Stdlib ZArith only; no sibling imports; Set-carried boolean verdicts.
   Constructivity. Zero axiom, zero admit, zero classical step, zero Reals; every proof closes
   by vm_compute + reflexivity on closed Z literals.
   Build. coqc -Q <ConstructiveWorld_Live> "" -o <wave-mu-071>/zt99_stmt_census_witness.vo <this-file>
   (rocqwash-mcp-calling scenario E: cpu_guard absent from the live roster at compile time,
   law-2 non-applicable registration rides the survey volume; single small file, wall-clocked).
   References. overlay ConstructiveWorld_Live/Zt99Defs.v:15-53; LIBRE3-VERDICTS-20270101.md:1276-1281;
   piu_mu46_witness.v:74-81,213-230; wave-mu-071/work/stmt-survey.md. *)

From Stdlib Require Import ZArith.
Open Scope Z_scope.

(* ---- artifact-web pins, byte-verbatim from overlay Zt99Defs.v (source A) ---- *)
Definition mu31_anchor : Z := 71032053341370017275057734228103.
Definition n_chk7 : Z := 202657443708768877.
Definition tau_z : Z := 28530421714662509.
Definition t45_old : Z := 7103205334137001727505773422810327743458582113.
Definition t46_old : Z := 71032053341370017275057734228103277434585821130.
Definition t47_old : Z := 710320533413700172750577342281032774345858211302.
Definition disc14_old : Z := 77434585821130.

(* ---- VT46 article-3 repair values (source B, cross-pinned to mu46_num, source C) ---- *)
Definition t45_new : Z := 7103205334137001727505773422810308498524789991.
Definition t46_new : Z := 71032053341370017275057734228103084985247899917.
Definition t47_new : Z := 710320533413700172750577342281030849852478999178.
Definition disc14_new : Z := 84985247899917.

(* artifact dp32-46 field of the ratio floor (census value C4; witness J7 leg-1 tail) *)
Definition art_field : Z := 277434585821130.

(* ---- census verdict faces ---- *)
Theorem cens_C1_ratio_dp45_is_t45_old :
  (Z.eqb ((n_chk7 * (10^45)) / tau_z)%Z t45_old) = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions cens_C1_ratio_dp45_is_t45_old.

Theorem cens_C2_ratio_dp46_is_t46_old :
  (Z.eqb ((n_chk7 * (10^46)) / tau_z)%Z t46_old) = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions cens_C2_ratio_dp46_is_t46_old.

Theorem cens_C3_ratio_dp47_is_t47_old :
  (Z.eqb ((n_chk7 * (10^47)) / tau_z)%Z t47_old) = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions cens_C3_ratio_dp47_is_t47_old.

Theorem cens_C4_ratio_dp32_46_field :
  (Z.eqb (((n_chk7 * (10^46)) / tau_z) mod 1000000000000000)%Z art_field) = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions cens_C4_ratio_dp32_46_field.

Theorem cens_C5_new_disc14_shape_kept :
  (Z.eqb (t46_new mod 100000000000000)%Z disc14_new) = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions cens_C5_new_disc14_shape_kept.

Theorem cens_C6a_old_chain_shape_dead :
  (Z.eqb (t45_new * 10)%Z t46_new) = false.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions cens_C6a_old_chain_shape_dead.

Theorem cens_C6b_new_dp46_is_seven :
  t46_new = (t45_new * 10 + 7)%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions cens_C6b_new_dp46_is_seven.

Theorem cens_C7_new_dp47_is_eight :
  t47_new = (t46_new * 10 + 8)%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions cens_C7_new_dp47_is_eight.

Theorem cens_C9_new_segment_split :
  t46_new = (mu31_anchor * 1000000000000000 + disc14_new)%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions cens_C9_new_segment_split.

Theorem cens_C10_old_segment_split :
  t46_old = (mu31_anchor * 1000000000000000 + art_field)%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions cens_C10_old_segment_split.

Theorem cens_C12_old_disc14_consistent :
  (Z.eqb (t46_old mod 100000000000000)%Z disc14_old) = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions cens_C12_old_disc14_consistent.

Theorem cens_C12n_negctl_new_vs_old :
  (Z.eqb (t46_new mod 100000000000000)%Z disc14_old) = false.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions cens_C12n_negctl_new_vs_old.

Theorem cens_C8_ratio_floors_differ_new :
  ((Z.eqb ((n_chk7 * (10^45)) / tau_z)%Z t45_new)
     && (Z.eqb ((n_chk7 * (10^46)) / tau_z)%Z t46_new)
     && (Z.eqb ((n_chk7 * (10^47)) / tau_z)%Z t47_new))%bool = false.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions cens_C8_ratio_floors_differ_new.

Theorem cens_C11_dp31_compat_both_webs :
  ((Z.eqb (t46_old / 1000000000000000)%Z mu31_anchor)
     && (Z.eqb (t46_new / 1000000000000000)%Z mu31_anchor))%bool = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions cens_C11_dp31_compat_both_webs.

(* census receipt note: fourteen verdict faces, all unconditional, all closed on exact Z
   literals; the false-face theorems (C6a, C8, C12n) are the fail-loud negative controls
   required by the zero-float discipline (negative-control red >= 2: C8 carries three legs). *)
