(* ===================================================================== Dependencies. Stdlib ZArith QArith.QArith; certified upstream closure.
 References. The module's own batch receipts; no external anchor claimed here.
*)
(* piu_mu071_parallel_probe.v                                            *)
(*                                                                       *)
(* Mission.  Parallel verification face for the wave-mu-071 consumer     *)
(*   mapping seat (Zt99Defs dependency-graph survey).  Zero upstream     *)
(*   edits: this file lives in the wave write-domain s1/ and re-checks,  *)
(*   by exact closed arithmetic only, the per-file repair-class verdicts *)
(*   of work/replace-map.md:                                            *)
(*   P0-P2  the V票四六 amendment article-3 candidate chain is mutually    *)
(*          consistent at dp45/46/47 and t46_new mod 10^14 equals       *)
(*          disc14_new (stmt_016 auto-closes under the value swap:      *)
(*          repair class A);                                            *)
(*   P3-P4  the CHK7 long-division ground truth over n_chk7/tau_z is    *)
(*          the legacy artifact t46_old, hence t_dp45_floor /           *)
(*          t_dp46_floor / t_dp47_floor (stmt_011/012/014) turn red     *)
(*          under the swap and need statement-shape recasting (class C). *)
(*   P5     the legacy 46dp band face closes on t46_old and the artifact *)
(*          ratio does NOT sit in the new-value band (zt96 band faces   *)
(*          turn red under the swap: class C);                          *)
(*   P6     the legacy disc14 storage pin (death-verdict evidence,      *)
(*          witness J7 lineage).                                        *)
(*                                                                       *)
(* Honest anchor E-a.  Every digit string below is quoted verbatim:      *)
(*   - the repair candidates t45_new/t46_new/t47_new/disc14_new are the  *)
(*     LIBRE3-V票四六 amendment article-3 candidate values (as recorded in  *)
(*     zt99p-locate.md section 5 item 5, L1277-1280 face); per the V票四六  *)
(*     citation rule article 6 they are pinned here at read level only,  *)
(*     T5-pending: this file claims neither a proof of T5 nor that the  *)
(*     digits equal the true mu beyond that read-level three-source     *)
(*     agreement face.                                                  *)
(*   - the legacy literals t45_old/t46_old/t47_old/disc14_old and the   *)
(*     ratio endpoints n_chk7/tau_z are the death-verdict storage values *)
(*     pinned by piu_mu46_witness.v (J7 artifact tail pins) and the     *)
(*     upstream Zt99Defs.v byte face; quoting them as artifact evidence  *)
(*     is the V票四六 amendment article-6 compliant storage-reference form. *)
(*   No second guessed value anywhere: each literal is one of those two  *)
(*   recorded families.                                                  *)
(*                                                                       *)
(* Constructivity.  Set-carried boolean faces over closed Z/Q literals;  *)
(*   vm_compute-closed; zero axiom, zero 承认式, zero classical step,     *)
(*   zero Reals.                                                         *)
(* Build.  coqc -native-compiler no -q                                   *)
(*   -Q D:/ComplexAnalysis/ConstructiveWorld-Set/ConstructiveWorld_Live  *)
(*   "" -o <wave>/piu_mu071_parallel_probe.vo <wave>/s1/<this-file>.v    *)
(*   (compile wrapped by cpu_guard; receipt: coqc rc0 + .vo magic        *)
(*   436f7121 000160bc + coqchk rc0 公理面 none + Print Assumptions      *)
(*   Closed per theorem).                                                *)
(* ===================================================================== *)

From Stdlib Require Import ZArith QArith.QArith.

Open Scope Z_scope.

(* ---- recorded value families (verbatim quotes, see E-a header) ---- *)

(* dp1-31 common depth (legal anchor, both families agree here). *)
Definition MU31 : Z := 71032053341370017275057734228103.

(* legacy artifact candidate family (death-verdict storage values). *)
Definition t45_old : Z := 7103205334137001727505773422810327743458582113.
Definition t46_old : Z := 71032053341370017275057734228103277434585821130.
Definition t47_old : Z := 710320533413700172750577342281032774345858211302.
Definition disc14_old : Z := 77434585821130.

(* V票四六 amendment article-3 repair candidates (read level, T5-pending). *)
Definition t45_new : Z := 7103205334137001727505773422810308498524789991.
Definition t46_new : Z := 71032053341370017275057734228103084985247899917.
Definition t47_new : Z := 710320533413700172750577342281030849852478999178.
Definition disc14_new : Z := 84985247899917.

(* artifact ratio endpoints (Zt99Defs.v n_chk7/tau_z; witness artifact A). *)
Definition n_chk7 : Z := 202657443708768877.
Definition tau_z : Z := 28530421714662509.

(* ---- P0: dp32-46 segment split of the repair candidate (witness J8 form) ---- *)
Definition p0_segment_split : bool :=
  Z.eqb t46_new (MU31 * 1000000000000000 + 84985247899917)%Z.

(* ---- P1: candidate chain shape (what stmt_015 must be recast to) ---- *)
Definition p1_new_chain : bool :=
  andb (Z.eqb t46_new (t45_new * 10 + 7)%Z)
       (Z.eqb t47_new (t46_new * 10 + 8)%Z).

(* ---- P2: disc14_new is the trailing 14dp of t46_new (stmt_016 class A) ---- *)
Definition p2_disc14_auto : bool :=
  Z.eqb (t46_new mod 100000000000000)%Z disc14_new.

(* ---- P3: long-division ground truth is the legacy value (red cause) ---- *)
Definition p3_longdiv_old : bool :=
  andb (Z.eqb ((n_chk7 * (10^45)) / tau_z)%Z t45_old)
       (andb (Z.eqb ((n_chk7 * (10^46)) / tau_z)%Z t46_old)
             (Z.eqb ((n_chk7 * (10^47)) / tau_z)%Z t47_old)).

(* ---- P4: the same long division disagrees with the swap value ---- *)
Definition p4_longdiv_rejects_new : bool :=
  andb (negb (Z.eqb ((n_chk7 * (10^45)) / tau_z)%Z t45_new))
       (andb (negb (Z.eqb ((n_chk7 * (10^46)) / tau_z)%Z t46_new))
             (negb (Z.eqb ((n_chk7 * (10^47)) / tau_z)%Z t47_new))).

(* ---- P5: band face: legacy closes, the ratio sits above the new band ---- *)
(*   Direction note: the ratio dp32-46 = 277... exceeds the repair value    *)
(*   dp32-46 = 084... , so exclusion rides "WIT >= new upper edge", not     *)
(*   "new lower edge > WIT".  First compile attempt had the leg reversed    *)
(*   and vm_compute answered false: fail-loud, fixed here.                  *)
Definition tau_z_pos : positive := 28530421714662509.
Definition WIT : Q := (n_chk7 # tau_z_pos)%Q.
Definition p5_band_faces : bool :=
  andb
    (andb (Qle_bool (t46_old # (10^46)%positive)%Q WIT)
          (negb (Qle_bool ((t46_old + 1)%Z # (10^46)%positive)%Q WIT)))
    (negb (Qle_bool WIT ((t46_new + 1)%Z # (10^46)%positive)%Q)).

(* ---- P6: legacy disc14 storage pin (death-verdict evidence, J7 form) ---- *)
Definition p6_disc14_old_pin : bool :=
  Z.eqb (t46_old mod 100000000000000)%Z disc14_old.

(* ---- theorems: one per face, all unconditional, all GRADE: C ---- *)

Theorem p0_segment_split_true : p0_segment_split = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions p0_segment_split_true.

Theorem p1_new_chain_true : p1_new_chain = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions p1_new_chain_true.

Theorem p2_disc14_auto_true : p2_disc14_auto = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions p2_disc14_auto_true.

Theorem p3_longdiv_old_true : p3_longdiv_old = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions p3_longdiv_old_true.

Theorem p4_longdiv_rejects_new_true : p4_longdiv_rejects_new = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions p4_longdiv_rejects_new_true.

Theorem p5_band_faces_true : p5_band_faces = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions p5_band_faces_true.

Theorem p6_disc14_old_pin_true : p6_disc14_old_pin = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions p6_disc14_old_pin_true.

(* =========================== receipt note =========================== *)
(*  All seven theorems are unconditional computational witnesses over   *)
(*  closed Z/Q literals; no axiom, no 承认式, no classical step, no      *)
(*  Reals anywhere.  This face answers the wave-mu-071 mapping seat's   *)
(*  class-A auto-close verdict (P2), the class-C red-cause verdicts for *)
(*  the long-division floor rows (P3-P4) and the zt96 band faces (P5),  *)
(*  and re-pins the death-verdict storage evidence (P6) in the wave     *)
(*  write domain, touching zero upstream files.                         *)
(* ==================================================================== *)
