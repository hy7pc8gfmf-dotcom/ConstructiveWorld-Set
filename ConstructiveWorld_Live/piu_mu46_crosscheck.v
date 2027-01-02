(* ========================================================================= Mission. piu_mu46_crosscheck: the qden46 face of this batch.
 References. The module's own batch receipts; no external anchor claimed here.
 Constructivity. Zero axiom face; every statement is carried on the Set layer with explicit witnesses.
 Build. Rocq 9.3.0 (magic 60bc), single Live tree compile.
*)
(* piu_mu46_crosscheck.v                                                     *)
(* Three-source crosscheck table face for the 46-digit ZZ2020 mu witness.    *)
(*                                                                           *)
(* Purpose.  Data-face engineering seat (wave-mu-064, seat s2, repair line,  *)
(*   crosscheck table duty).  Encodes three independently recorded digit     *)
(*   faces of the 46-digit ZZ2020 mu witness and proves, in pure exact      *)
(*   integer arithmetic, that they agree bitwise, and that the two retired   *)
(*   artifact candidate systems are bitwise rejected by the same checker.    *)
(*   Source A = LIBRE3-V票四六 seat-read digit face (amendment item 2 and item  *)
(*   3, t46_new; also the floor(mu*10^46) command receipt).  Source B =      *)
(*   LIBRE3-XHATA derivation-chain closed form, master stream 65 chars       *)
(*   (Hata Lemma 2.2 to (10) to World record to T4+T5 to T6 chain output).   *)
(*   Source C = OEIS A382497 data segment excerpt (internal data field plus  *)
(*   b-file 65-char prefix plus b-file dp32-46 explicit, three in-volume     *)
(*   recordings, mutually bitwise-consistent on the overlap).                *)
(* Interface.  Standalone module, requires no other module of this           *)
(*   development; carriers Z/Q/nat/bool only; every value face is a literal  *)
(*   or a Z.div/Z.mod computation on literals; no floats anywhere.           *)
(* Dependencies.  Stdlib ZArith, QArith.QArith, List, Bool only.             *)
(* Evidence.  Literals machine-derived from the verdict volume by            *)
(*   derive_literals.py (python -I, BigInt only, fail-loud asserts, battery  *)
(*   fired three times byte-identical, sha256 e3da575c14deb80ba49f3d9072b3742*)
(*   d4f1c90bac68e958d9f1286c68058acc8); this file re-derives every check    *)
(*   from the embedded streams, so any transcription slip fails compile.     *)
(* Labels and honesty anchor (binding).  All theorems here are UNCONDITIONAL *)
(*   and prove exactly this: three recorded digit faces agree bitwise, and   *)
(*   the checker rejects the retired artifact faces.  This file does NOT    *)
(*   prove that these 46 digits are the digits of the true irrational mu.    *)
(*   That reading-level identity stays 未证主张-tagged and T5-gated per    *)
(*   V票四六 amendment item 4 (three sources share the closed-form constant     *)
(*   family; the Hata Lemma 2.2 ticket is the judge).  No Coq.Reals, no      *)
(*   classical logic, zero axioms, zero 承认式.                           *)
(* Dated finding, registered, not absorbed.  The volume line recording the   *)
(*   OEIS internal data field carries 89 fractional digits while the V票四六    *)
(*   prose claims 90; the second independent transcription (VSINGLE mu(T6)  *)
(*   recompute) carries the same 89 digits and V票四六's own 99-digit value    *)
(*   extends the same prefix, so the delta sits at dp90, far outside this   *)
(*   dp1-46 crosscheck face.  Registered as a dated finding in the seat     *)
(*   receipt; the excerpt face is pinned by all three OEIS recordings.      *)
(* Exit-codes.  None of its own; the four-proof receipt (coqc rc0, 60bc      *)
(*   header read, coqchk rc0 公理面 none, Print Assumptions closed) is the  *)
(*   acceptance face of the seat.                                           *)
(* ========================================================================= *)

From Stdlib Require Import ZArith QArith.QArith List Bool.
Import ListNotations.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* 0. Denominator face: 10^46 as a positive literal (unnormalized Q). *)
(* ------------------------------------------------------------------ *)

Definition qden46 : positive :=
  10000000000000000000000000000000000000000000000%positive.

(* ------------------------------------------------------------------ *)
(* 1. Source faces.                                                    *)
(*    Provenance: LIBRE3-VERDICTS-落岸批.md                          *)
(*      (D:/ComplexAnalysis/sandbox-落岸批/heibanbao/heibanbao/ (pinyin of the vol dir name)),          *)
(*      vol md5 bc83fadb33d0b98a139d978d36039e25.                      *)
(* ------------------------------------------------------------------ *)

(* Source A. V票四六 seat-read digit face, 47-char integer, 1 int digit    *)
(* + dp1..dp46. Coordinates: :1278 t46_new, :1191 floor(mu*10^46),      *)
(* :1266 amendment 46dp string; the three agree in the volume and the   *)
(* derivation asserts it. Reading-level digit face.                     *)
Definition mu46A_int : Z := 71032053341370017275057734228103084985247899917.
Definition mu46A : Q := (mu46A_int # qden46).

(* Source B. XHATA derivation-chain closed form, master stream, 65      *)
(* chars (:1021, S1+S3 dual-source). In-place truncation to 46 dp:      *)
(* stream carries 64 fractional digits, so drop dp47..dp64 by 10^18.    *)
Definition mu46B_stream : Z :=
  71032053341370017275057734228103084985247899917871808337813997179.
Definition mu46B_int : Z := mu46B_stream / 10 ^ (64 - 46).
Definition mu46B : Q := (mu46B_int # qden46).

(* Source C. OEIS A382497 excerpt, internal data field :1220, 89        *)
(* fractional digits recorded (see dated finding in the header).        *)
(* Truncation to 46 dp drops dp47..dp89 by 10^43. Two further OEIS      *)
(* recordings pin the face: :1079 b-file 65-char prefix and :1222       *)
(* b-file dp32-46 explicit 084985247899917.                             *)
Definition mu46C_stream : Z :=
  710320533413700172750577342281030849852478999178718083378139971797313589521464610599642211.
Definition mu46C_int : Z := mu46C_stream / 10 ^ (89 - 46).
Definition mu46C : Q := (mu46C_int # qden46).

(* ------------------------------------------------------------------ *)
(* 2. Digit extraction (exact integer battery primitives).             *)
(*    In a 47-char face, dp p (33 <= p <= 46) is                       *)
(*    (N / 10^(46-p)) mod 10.  All ops Z.div / Z.modulo on literals.   *)
(* ------------------------------------------------------------------ *)

Definition mu46_digit (N : Z) (p : Z) : Z := (N / 10 ^ (46 - p)) mod 10.

Definition tail15 (N : Z) : Z := N mod 10 ^ 15.   (* dp32..dp46        *)
Definition tail14 (N : Z) : Z := N mod 10 ^ 14.   (* dp33..dp46        *)
Definition head31 (N : Z) : Z := (N / 10 ^ 15) mod 10 ^ 31. (* dp1..dp31 *)

(* dp33..dp46 table positions (14 rows; dp32 handled separately as the *)
(* first-differ digit against the artifact systems).                   *)
Definition dp33to46 : list Z := [33;34;35;36;37;38;39;40;41;42;43;44;45;46].

Fixpoint all_true (l : list bool) : bool :=
  match l with
  | [] => true
  | b :: rest => andb b (all_true rest)
  end.

(* ------------------------------------------------------------------ *)
(* 3. The dp33..dp46 per-digit crosscheck table (14 rows, three        *)
(*    sources per row, pairwise equality per row).  This list of       *)
(*    booleans is the table face; each row must be true.               *)
(* ------------------------------------------------------------------ *)

Definition row_ok (p : Z) : bool :=
  Z.eqb (mu46_digit mu46A_int p) (mu46_digit mu46B_int p)
      && Z.eqb (mu46_digit mu46B_int p) (mu46_digit mu46C_int p).

Definition dp33to46_table : list bool := map row_ok dp33to46.
Definition dp33to46_all : bool := all_true dp33to46_table.

Definition digitsA33to46 : list Z := map (mu46_digit mu46A_int) dp33to46.
Definition digitsB33to46 : list Z := map (mu46_digit mu46B_int) dp33to46.
Definition digitsC33to46 : list Z := map (mu46_digit mu46C_int) dp33to46.

(* The table values themselves, pinned digit by digit. These are the   *)
(* LIBRE3 disc14_new digits (V票四六 :1280) and coincide, as an integer,  *)
(* with the VSINGLE F-E closed-form tail face (mu_tail_closed, :1681). *)
Theorem dp33to46_digits_pinned : (* unconditional *)
  digitsA33to46 = [8;4;9;8;5;2;4;7;8;9;9;9;1;7].
Proof. vm_compute. reflexivity. Qed.

Theorem digitsA_eq_digitsB : (* unconditional *)
  digitsA33to46 = digitsB33to46.
Proof. vm_compute. reflexivity. Qed.

Theorem digitsB_eq_digitsC : (* unconditional *)
  digitsB33to46 = digitsC33to46.
Proof. vm_compute. reflexivity. Qed.

Theorem dp33to46_table_all_true : (* unconditional *)
  dp33to46_all = true.
Proof. vm_compute. reflexivity. Qed.

(* dp32 pin: the first-differ digit versus both artifact systems is 0  *)
(* in all three sources (LIBRE3 0.2 item 1, XHATA first-differ dp32).  *)
Theorem dp32_pin_all_sources_zero : (* unconditional *)
  mu46_digit mu46A_int 32 = 0 /\
  mu46_digit mu46B_int 32 = 0 /\
  mu46_digit mu46C_int 32 = 0.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* dp1..dp31 head pin: the three-source common depth face (MU31 band,  *)
(* kept valid by V票四六 amendment item 1).                               *)
Theorem head31_pinned : (* unconditional *)
  head31 mu46A_int = 1032053341370017275057734228103 /\
  head31 mu46B_int = 1032053341370017275057734228103 /\
  head31 mu46C_int = 1032053341370017275057734228103.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* 4. Whole-value crosscheck theorems (the cmp face).                  *)
(* ------------------------------------------------------------------ *)

Theorem sourceA_eq_sourceB : (* unconditional *)
  mu46A_int = mu46B_int.
Proof. vm_compute. reflexivity. Qed.

Theorem sourceB_eq_sourceC : (* unconditional *)
  mu46B_int = mu46C_int.
Proof. vm_compute. reflexivity. Qed.

Theorem sourceA_eq_sourceC : (* unconditional *)
  mu46A_int = mu46C_int.
Proof. vm_compute. reflexivity. Qed.

Theorem three_sources_agree_qface : (* unconditional *)
  Qeq_bool mu46A mu46B = true /\
  Qeq_bool mu46B mu46C = true /\
  Qeq_bool mu46A mu46C = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem three_sources_one_value : (* unconditional *)
  mu46A_int = mu46B_int /\ mu46B_int = mu46C_int /\ mu46A_int = mu46C_int.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* dp32..dp46 band face, pinned to the LIBRE3 verdict value with its   *)
(* leading dp32 zero (15-digit string 084985247899917, integer face    *)
(* 84985247899917; V票四六 :1191 dp32-46 line, amendment item 2).         *)
Theorem dp32to46_band_pinned : (* unconditional *)
  tail15 mu46A_int = 84985247899917 /\
  tail15 mu46B_int = 84985247899917 /\
  tail15 mu46C_int = 84985247899917.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* 5. Independent integer battery, three firings, identical verdict.   *)
(*    Fire 1 judges on the whole-value Q face.  Fire 2 judges on the   *)
(*    tail and head integer faces against the LIBRE3 pinned integers.  *)
(*    Fire 3 judges on the per-digit table face plus the dp32 row.     *)
(*    All three return true; the verdicts agree.                       *)
(* ------------------------------------------------------------------ *)

Definition battery_fire1 : bool :=
  Qeq_bool mu46A mu46B && Qeq_bool mu46B mu46C && Qeq_bool mu46A mu46C.

Definition battery_fire2 : bool :=
  Z.eqb (tail15 mu46A_int) (tail15 mu46B_int)
      && Z.eqb (tail15 mu46B_int) (tail15 mu46C_int)
      && Z.eqb (tail14 mu46A_int) (tail14 mu46C_int)
      && Z.eqb (tail15 mu46A_int) 84985247899917
      && Z.eqb (tail14 mu46A_int) 84985247899917
      && Z.eqb (head31 mu46A_int) 1032053341370017275057734228103
      && Z.eqb (head31 mu46B_int) 1032053341370017275057734228103
      && Z.eqb (head31 mu46C_int) 1032053341370017275057734228103.

Definition battery_fire3 : bool :=
  dp33to46_all
      && Z.eqb (mu46_digit mu46A_int 32) (mu46_digit mu46B_int 32)
      && Z.eqb (mu46_digit mu46B_int 32) (mu46_digit mu46C_int 32)
      && Z.eqb (mu46_digit mu46A_int 32) 0.

Theorem battery_three_fires_identical : (* unconditional *)
  battery_fire1 = true /\ battery_fire2 = true /\ battery_fire3 = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem battery_fires_agree : (* unconditional *)
  battery_fire1 = battery_fire2 /\ battery_fire2 = battery_fire3.
Proof. vm_compute. split; reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* 6. Negative controls (>= 2, expected RED, checker must detect).     *)
(*    NC1: N/tau long-division artifact system, 47-char literal        *)
(*    71032053341370017275057734228103277434585821130 (zt96 inline     *)
(*    face, V票四六 :1295; dp32-46 tail 277434585821130, VSINGLE :1682).  *)
(*    NC2: truncation-window mu_Q continuation system, dp32-46 tail    *)
(*    277576615570510 (V票四六 :1238 item 7, VSINGLE :1683).              *)
(*    NC3: synthetic scramble, dp46 flipped 7 to 3.                    *)
(*    Each control asserts the checker returns false on it (negb       *)
(*    makes the detect flag true).  A false here would mean the        *)
(*    checker is blind; that is the fail-loud tripwire.                *)
(* ------------------------------------------------------------------ *)

Definition nc1_t46_old : Z := 71032053341370017275057734228103277434585821130.
Definition nc2_tail_truncQ : Z := 277576615570510.
Definition nc3_scramble : Z := mu46A_int - 4.  (* dp46: 7 -> 3 *)

Definition nc1_detect : bool := negb (Qeq_bool mu46A (nc1_t46_old # qden46)).
Definition nc2_detect : bool := negb (Z.eqb (tail15 mu46A_int) nc2_tail_truncQ).
Definition nc3_detect : bool := negb (Z.eqb (tail14 mu46A_int) (tail14 nc3_scramble)).

Theorem negative_controls_red : (* unconditional *)
  nc1_detect = true /\ nc2_detect = true /\ nc3_detect = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* NC extras: the artifact faces share the dp1..dp31 head with the true *)
(* face and differ from it first at dp32 (XHATA :1011, V票四六 amendment   *)
(* item 1); pinned here so the artifact taxonomy stays machine-checked. *)
Theorem nc1_same_head_differ_at_dp32 : (* unconditional *)
  head31 nc1_t46_old = 1032053341370017275057734228103 /\
  tail15 nc1_t46_old = 277434585821130.
Proof. split; vm_compute; reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* 7. Consumption receipt (four proofs).                               *)
(*    1. coqc rc0 (compile log kept beside this file).                 *)
(*    2. .vo header 8 bytes read with od: 43 6f 71 21 00 01 60 bc.     *)
(*    3. coqchk rc0, 公理面: <none>.                                   *)
(*    4. Print Assumptions below: Closed under the global context.     *)
(* ------------------------------------------------------------------ *)

Print Assumptions sourceA_eq_sourceB.
Print Assumptions sourceB_eq_sourceC.
Print Assumptions sourceA_eq_sourceC.
Print Assumptions three_sources_agree_qface.
Print Assumptions three_sources_one_value.
Print Assumptions dp33to46_digits_pinned.
Print Assumptions digitsA_eq_digitsB.
Print Assumptions digitsB_eq_digitsC.
Print Assumptions dp33to46_table_all_true.
Print Assumptions dp32_pin_all_sources_zero.
Print Assumptions head31_pinned.
Print Assumptions dp32to46_band_pinned.
Print Assumptions battery_three_fires_identical.
Print Assumptions battery_fires_agree.
Print Assumptions negative_controls_red.
Print Assumptions nc1_same_head_differ_at_dp32.

(* ========================================================================= *)
(* End of piu_mu46_crosscheck.v                                              *)
(* ========================================================================= *)
