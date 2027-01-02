(* ===================================================================== References. The module's own batch receipts; no external anchor claimed here.
 Constructivity. Zero axiom face; every statement is carried on the Set layer with explicit witnesses.
*)
(* piu_zz_defs46_repair.v                                                *)
(*                                                                       *)
(* Mission. Repair-value parallel face for the Zt99Defs.v floor pins    *)
(*   t45/t46/t47/disc14 (upstream tip bytes, artifact candidate family  *)
(*   dp32-46 = 277434585821130). Carries the LIBRE3-V票四六 amendment      *)
(*   article 3 replacement candidates (t45_new/t46_new/t47_new/         *)
(*   disc14_new, dp32-46 = 084985247899917) as an independent          *)
(*   Z-carrier parallel face, the pairwise old-ne-new comparison       *)
(*   theorems (vm_compute closed), and the consumption tie to the      *)
(*   mu46 death-verdict face (J6/J7/J8 of piu_mu46_witness): the old   *)
(*   t46 pin is exactly the death-pinned artifact family A field, the  *)
(*   new t46 pin is exactly mu46_num. Zero replacement here: this      *)
(*   module edits no upstream file; it is the content source for the   *)
(*   replacement execution wave (citation interface at the file end).  *)
(*                                                                       *)
(* Interface. Definitions zz46_old_* (recorded bytes of Zt99Defs.v:15  *)
(*   and :33-35 and :39, byte-identical in Zt99P_t_decomp_45_48.v:29   *)
(*   and :47-53 and Zt99P_t_scale_algebra.v:29 and :47-53), zz46_new_*  *)
(*   (python-direct from pinned sources), boolean judgment faces       *)
(*   zz46_*_face, one theorem per face proved by vm_compute, four      *)
(*   inequality theorems old-ne-new, one per pin pair. GRADE: C        *)
(*   throughout (computational witness).                               *)
(*                                                                       *)
(* Dependencies. Stdlib ZArith; the mu46 witness module                *)
(*   piu_mu46_witness (PR 126 snapshot of the wave-mu-064 s1 bytes)    *)
(*   for the death-verdict consumption section. piu_zz_constants is    *)
(*   reached transitively through the witness; the old floor31 pin     *)
(*   carries its own byte (cross-checked against piu_zz_constants.v:87 *)
(*   and the witness mu46_MU31 at generation time).                     *)
(*                                                                       *)
(* Evidence. Honest anchor E-a: the new-face digits are the LIBRE3-V票四六 *)
(*   amendment article 3 candidate values (LIBRE3-VERDICTS-落岸批.md *)
(*   L1277-1280), read-level three-source pinned (V票四六 route 2,        *)
(*   SPECTRA closed form, OEIS A382497) and machine-verified in        *)
(*   wave-mu-064 (piu_mu46_witness J1-J9). Read level only, T5-pending *)
(*   tag, per the V票四六 citation rule article 6: dp32-46 is quotable    *)
(*   only as the amendment value; this file pins digits and their      *)
(*   exact Z arithmetic and claims neither a T5 proof nor equality     *)
(*   with the true mu beyond the read-level three-source agreement.    *)
(*   The old face is carried as recorded bytes for comparison and is   *)
(*   not a mu-data citation (V票四六 article 6 evidence citation          *)
(*   exemption). Values python-direct, integer arithmetic only, no    *)
(*   float, three generator runs byte-identical, fail-loud.            *)
(*                                                                       *)
(* Build. coqc -native-compiler no -q -Q <LiveTree> "" -Q <wave> ""    *)
(*   s2/piu_zz_defs46_repair.v  (wave-mu-071 write domain).            *)
(* ===================================================================== *)

From Stdlib Require Import ZArith.
Require Import piu_mu46_witness.

Open Scope Z_scope.

(* ---- old face: recorded bytes of Zt99Defs.v (evidence citation) ---- *)

Definition zz46_old_floor31 : Z := 71032053341370017275057734228103.
Definition zz46_old_t45 : Z := 7103205334137001727505773422810327743458582113.
Definition zz46_old_t46 : Z := 71032053341370017275057734228103277434585821130.
Definition zz46_old_t47 : Z := 710320533413700172750577342281032774345858211302.
Definition zz46_old_disc14 : Z := 77434585821130.

(* ---- new face: LIBRE3-V票四六 amendment article 3 replacement values ---- *)

Definition zz46_new_t45 : Z := 7103205334137001727505773422810308498524789991.
Definition zz46_new_t46 : Z := 71032053341370017275057734228103084985247899917.
Definition zz46_new_t47 : Z := 710320533413700172750577342281030849852478999178.
Definition zz46_new_disc14 : Z := 84985247899917.

(* ---- structure faces: byte relations inside each face ---- *)

(* old t46 tail = death-pinned artifact family A field (witness J7). *)
Definition zz46_old_t46_j7a_pin_face : bool :=
  Z.eqb zz46_old_t46 (mu46_MU31 * 1000000000000000 + 277434585821130).

(* new t46 dp32-46 split = witness J8 field 084985247899917. *)
Definition zz46_new_t46_j8_split_face : bool :=
  Z.eqb zz46_new_t46 (mu46_MU31 * 1000000000000000 + 84985247899917).

(* adjacency: t45 = t46 // 10, t47 = t46 * 10 + last digit. *)
Definition zz46_old_adjacency_face : bool :=
  andb (Z.eqb zz46_old_t45 (Z.div zz46_old_t46 10))
       (Z.eqb zz46_old_t47 (zz46_old_t46 * 10 + 2)).
Definition zz46_new_adjacency_face : bool :=
  andb (Z.eqb zz46_new_t45 (Z.div zz46_new_t46 10))
       (Z.eqb zz46_new_t47 (zz46_new_t46 * 10 + 8)).

(* disc14 is not the plain t46 tail: the old tail carries a leading  *)
(* 2 (277434585821130 = 2*10^14 + disc14), the new tail carries a    *)
(* leading 0 (084985247899917 = disc14_new at 15 digits).            *)
Definition zz46_disc14_offset_face : bool :=
  andb (Z.eqb (Z.modulo zz46_old_t46 1000000000000000)
              (200000000000000 + zz46_old_disc14))
       (Z.eqb (Z.modulo zz46_new_t46 1000000000000000) zz46_new_disc14).

(* ---- pairwise comparison: old differs from new, one per pin pair ---- *)

Theorem zz46_old_t45_ne_new_t45 : zz46_old_t45 <> zz46_new_t45.
Proof. vm_compute. discriminate. Qed.  (* GRADE: C *)
Print Assumptions zz46_old_t45_ne_new_t45.

Theorem zz46_old_t46_ne_new_t46 : zz46_old_t46 <> zz46_new_t46.
Proof. vm_compute. discriminate. Qed.  (* GRADE: C *)
Print Assumptions zz46_old_t46_ne_new_t46.

Theorem zz46_old_t47_ne_new_t47 : zz46_old_t47 <> zz46_new_t47.
Proof. vm_compute. discriminate. Qed.  (* GRADE: C *)
Print Assumptions zz46_old_t47_ne_new_t47.

Theorem zz46_old_disc14_ne_new_disc14 : zz46_old_disc14 <> zz46_new_disc14.
Proof. vm_compute. discriminate. Qed.  (* GRADE: C *)
Print Assumptions zz46_old_disc14_ne_new_disc14.

(* ---- aggregate comparison face (all four pairs at once) ---- *)

Definition zz46_old_ne_new_all_face : bool :=
  andb (negb (Z.eqb zz46_old_t45 zz46_new_t45))
  (andb (negb (Z.eqb zz46_old_t46 zz46_new_t46))
  (andb (negb (Z.eqb zz46_old_t47 zz46_new_t47))
        (negb (Z.eqb zz46_old_disc14 zz46_new_disc14)))).

Theorem zz46_old_ne_new_all_true : zz46_old_ne_new_all_face = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions zz46_old_ne_new_all_true.

(* ---- structure face theorems ---- *)

Theorem zz46_old_t46_j7a_pin_true : zz46_old_t46_j7a_pin_face = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions zz46_old_t46_j7a_pin_true.

Theorem zz46_new_t46_j8_split_true : zz46_new_t46_j8_split_face = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions zz46_new_t46_j8_split_true.

Theorem zz46_old_adjacency_true : zz46_old_adjacency_face = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions zz46_old_adjacency_true.

Theorem zz46_new_adjacency_true : zz46_new_adjacency_face = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions zz46_new_adjacency_true.

Theorem zz46_disc14_offset_true : zz46_disc14_offset_face = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions zz46_disc14_offset_true.

(* ---- death-verdict consumption: mu-line J6/J7/J8 ties ---- *)

(* The Zt99Defs old t46 pin is the dead artifact family A field; the  *)
(* new t46 pin is the witness integer mu46_num and differs from both  *)
(* dead dp32-46 fields (artifact A 277434585821130, artifact B        *)
(* 277576615570510). This is the defs46-side restatement of the       *)
(* mu46 death verdict: the replacement swaps a dead-family literal    *)
(* out, not a live one.                                               *)
Definition zz46_defs46_death_tie_face : bool :=
  andb (Z.eqb zz46_old_t46 (mu46_MU31 * 1000000000000000 + 277434585821130))
  (andb (Z.eqb zz46_new_t46 mu46_num)
  (andb (negb (Z.eqb zz46_new_t46 (mu46_MU31 * 1000000000000000 + 277434585821130)))
        (negb (Z.eqb zz46_new_t46 (mu46_MU31 * 1000000000000000 + 277576615570510))))).

Theorem zz46_defs46_death_tie_true : zz46_defs46_death_tie_face = true.
Proof. vm_compute. reflexivity. Qed.  (* GRADE: C *)
Print Assumptions zz46_defs46_death_tie_true.

(* ---- citation interface (content source for the replacement execution) ---- *)
(* The replacement execution wave (compile-gate holder seat) copies,    *)
(* byte for byte, the four values:                                      *)
(*   Zt99Defs.v:33  t45    -> zz46_new_t45 (46 digits)                  *)
(*   Zt99Defs.v:34  t46    -> zz46_new_t46 (47 digits)                  *)
(*   Zt99Defs.v:35  t47    -> zz46_new_t47 (48 digits)                  *)
(*   Zt99Defs.v:39  disc14 -> zz46_new_disc14 (14 digits)               *)
(* and the same four rows in Zt99P_t_decomp_45_48.v:47-53 and           *)
(* Zt99P_t_scale_algebra.v:47-53. floor31 (Zt99Defs.v:15) and every     *)
(* other pin in those files is out of scope for this repair (V票四六       *)
(* amendment article 3 covers t45/t46/t47/disc14 only). The old         *)
(* literals survive as evidence citations only (V票四六 article 6).        *)
(* ===================================================================== *)
