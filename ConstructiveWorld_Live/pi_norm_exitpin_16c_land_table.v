(* Mission. Machine-certified next block of the exitpin landing table
   (seat W4-XT3, wave W4, campaign SETCI-RSI-PRBATCH-20270102-W4): the
   C-family continuation rows C19..C23, i.e. the five convergents of pi
   that follow the landed 15c block C14..C18 of
   pi_norm_exitpin_15c_land_table (landed upstream in wave W3,
   work/w3-WT3), which themselves follow the landed 14c block C9..C13 of
   pi_norm_exitpin_14c_land_table and the landed 13c block C4..C8 of
   pi_norm_exitpin_13c_land_table. One certified reading-level
   budget-order cell row per convergent, every numeric pin closed by
   vm_compute (the 14c per-cell pin form): a Z-form budget triple pin
   (bnd, m, nhi, nlo = 2m+1, 2m+2 with bnd = 4*den+6, m = 8*bnd+9) plus
   an outward two-sided cell-edge bracket at the consumed scale
   C_SCALE16c = 10^160, certifying the convergent inside its
   budget-order cell face. Reading-level table discipline as in 13c,
   14c and 15c: the pinned cells are certified bracket readings of the
   budget-order cell faces at scale 10^160; the default-budget landing
   semantics stays reading-level at this depth; zero normality language
   (E-a anchor). Born-clean: this file was generated mechanically from
   the leg16c receipt (fireB.out) by gen16c_v.py, no hand-copied
   numerics.
   WINDOW REGISTRATION (16c).  The 16c window is exactly: the new cells
   C19..C23 of this module.  16c takes no ramp consumption rows: the W4
   ticket names no counterpart pieces, k=15..16 remain owned by the
   dedicated pin modules pi_norm_333_106_exitpin and
   pi_norm_355_113_exitpin (consumed by the landed 14c table), and the
   C9..C13 / C14..C18 blocks remain owned by the landed 14c / 15c
   tables.  16c is NOT window 13a: the exitpin 13a window is the
   full-wall / full-face window registered upstream at
   ConstructiveWorld_Live/hexit_closed_l6_indep_check.v line 18
   ("GAP-[M1]-[3] exitpin 13a full wall") and line 256 ("the exitpin
   13a full face", GAP-[M1]-[3] open, T grade, GAP-[PI-NORM]-[13a]);
   16c shares no row, no cell and no gap tag with it.  16c is NOT the
   15c window (C14..C18), NOT the 14c window (C9..C13 + ramp rows
   k=15..16) and NOT the 13c window (ramp rows k=1..14 + C4..C8);
   machine check: every C19..C23 numerator and denominator token is
   absent from the landed 13c, 14c and 15c table texts (leg16c W
   checks, 30/30 OK per fire).  Boundary ledger (carried from the
   landed 14c measurements): ramp rows k=1..14 and C4..C8 belong to the
   13c window; k=15..16 to the dedicated counterpart modules; k=17
   (377/120) is budget-order cell-contained (obstacle-routable) but its
   two vm_compute cell pins measured 849s in the W2 sandbox (14c probe
   _p14c_t17 rc=0); k=18..24 fail hi-side containment at their
   budget-order cells (exact-rational mirror machine truth, 14c leg);
   k=25..30 land (nsep = 690/645/609/579/553/531, each within its
   budget) but their run-level vm_compute pins cost 1378s to 2650s per
   row (14c measured cost model 341s per 6900-term pin, probe
   _p14c_t333 rc=0; t25 elapsed 2050s rc=0) and stay outside the 16c
   single-file budget as well.  Beyond the C-family blocks: the leg16c
   L-line reads the next convergent C24 = 8958937768937/2851718461558 as cell-contained
   at its budget-order cell (bnd 11406873846238, m 91254990769913; leg16c ledger note, machine
   truth only, no pin, outside the 16c window).  All five 16c cells
   resolve nonland at reading level (each convergent is certified
   inside its budget-order cell face, the 14c nonland reading form);
   the land-side verdict face is the landed slot form (lw5n_sep_lands_*
   in pi_norm_exit_budget_slot.v) and no 16c row claims it.
   Dependencies.  Stdlib QArith; S01_BaseRing (Set-level Id carriers);
     S02_CauchyComplete (Set carriers QltT/QleT); LW0LeibWindow;
     LW5SepComplexity (lw5n_bnd, lw5n_cell_lo/hi, lw5n_sep_dec,
     lw5n_nsep, NatLe); pi_norm_exitpin_13c_land_table (C_SCALE,
     consumed); pi_norm_exit_budget_slot (transitive, the land-side
     face forms).
   References.  pi_norm_exitpin_13c_land_table.v (13c block, C-row
     bracket form, C_SCALE = 10^160);
     pi_norm_exitpin_14c_land_table.v (landed 14c block, per-cell
     vm_compute pin form, window and boundary ledger source);
     pi_norm_exitpin_15c_land_table.v (landed 15c block, same pin form
     at C14..C18 depth); leg16c receipts (double-fired,
     byte-identical modulo the tag line): work/w4-XT3/leg/fireA.out
     sha256
     b07a107072fb4bf3b69edd7137ba57584fc518e3e1a7ff9a8f8af9aba18e6814
     and work/w4-XT3/leg/fireB.out sha256
     293e4e975f781709c5f4ef4e0b0555d228e66cb71a0daffe9c719f107c1f06fa;
     the leg is exact-rational (Euler-transform tail of the Leibniz
     series, all-positive transformed series with ratio < 1/2, remainder
     rigorously < 2*term_M; pi via Machin with two-sided alternating
     bracket; method identical to the landed w2-T3 leg14c.py and
     w3-WT3 leg15c.py) and validated in the fired runs: V1 the exact
     reading 4*S_628 equals the landed 13c cell_lo_01 reduced fraction
     byte-located from disk; V0 the in-leg continued fraction of the
     exact pi bracket midpoint reproduces all fifteen landed rows
     C4..C8 / C9..C13 / C14..C18 as (num, den) pairs; V2 the leg
     reproduces all five landed 15c rows C14..C18 byte-identically;
     V3 the leg brackets sit outward of all ten landed 13c rows C4..C8
     and 14c rows C9..C13 (the landed per-term outward drift
     direction); V4 each C19..C23 satisfies the convergent property
     |pi - q| < 1/den^2 against the exact pi bracket; V5 all fifteen
     C19..C23 pin inequalities hold exactly (the vm_compute targets);
     W all five new numerators and denominators are absent from the
     landed 13c, 14c and 15c table texts (30/30 checks OK per fire).
     Cell-edge semantics: cell_lo m = pi - 4*P_{2m+2}, cell_hi
     m = pi + 4*P_{2m+1} with P_n the Leibniz tail (LW5SepComplexity
     cell faces, reading-level consumed); ConstructiveWorld_Live/
     hexit_closed_l6_indep_check.v:18/:256 (the upstream 13a window
     registration this module's registration line is measured against);
     LW5SepComplexity.v:112/:114 (eps, M n), :377-380 (inwin /
     sep_dec), :505-525 (find, dlt, bnd, nsep), :654-656 (cell faces),
     :859-907 (cell obstacle); pi_norm_exit_budget_slot.v:106-119
     (budget pin form), Section 5 (land-side face forms).
   Constructivity.  scan-clean: zero assumption commands, zero admits,
     zero abandoned proofs, no unchecked-cast shortcuts, no classical
     real-number imports; every statement carried on a Set face
     (leiblw_Id / Id / bool over nat, Z and Q); zero Qed, all pins
     transparent; every proof closes with Defined; vm_compute only at
     the numeric pins (all cheap: Z arithmetic at scale 10^160 and the
     tiny budget computations).  GRADE policy note: every compiled
     Example below carries (* GRADE: C *) immediately before its
     closing tactic; all five 16c cells are computational witnesses
     (vm_compute pins); no theorem-property (T) content is claimed by
     this table (16xC, 0xM, 0xT).  Unary-nat ledger: no nat-level
     budget-face pins are carried in this block; at C19..C23 depth the
     budget values 18952670614..6838763117938 as unary nat literals
     overflow the vm/kernel stack (measured at 13c/14c depth in the
     landed precedents, rc=1 stack overflow), so the budget column is
     carried in the Z-form triple, the 13c C-row convention.
   Build.  coqc -native-compiler no -q -Q <sbx> ""
     pi_norm_exitpin_16c_land_table.v ; rocqchk -o -bytecode-compiler
     yes (rocqchk at /Users/zuguangzhao/.opam/rocq93/bin/rocqchk), both
     under taskpolicy -c utility nice -n 10. *)

From Stdlib Require Import QArith.QArith.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import LW0LeibWindow.
Require Import LW5SepComplexity.
Require Import pi_norm_exitpin_13c_land_table.

(* ===== Section 1. the verdict face of the 16c table ===== *)

(* the nonland cell face: the default-budget run falls through to the
   budget endpoint without separating (the landed 355_113 verdict form
   consumed through the 14c table face) *)
Definition nonland_cell_face (q : Q) : Set :=
  leiblw_Id (lw5n_sep_dec q (lw5n_nsep q)) false.

(* ===== Section 2. the new cells C19..C23 (leg16c certified brackets,
   every pin vm_compute) =====
   receipt: leg16c double-fired byte-identical (fireA sha256
   b07a107072fb4bf3b69edd7137ba57584fc518e3e1a7ff9a8f8af9aba18e6814 ==
   fireB sha256 293e4e975f781709c5f4ef4e0b0555d228e66cb71a0daffe9c719f107c1f06fa
   modulo the tag line); outward lower/upper edges of the budget-order
   cell faces at scale C_SCALE16c = 10^160 (consumed from
   pi_norm_exitpin_13c_land_table). *)

Definition C_SCALE16c : Z := C_SCALE.
(* receipt: C19 q=14885392687/4738167652 bnd=18952670614 m=151621364921 nhi=303242729843 nlo=303242729844 *)
Definition c19_Lhi : Z := 31415926535864955501701179882811332319352383480087714638588492410069202002697447800549692884389131556130685283261992892157695816070428126719442895272322025537835.
Definition c19_Ulo : Z := 31415926535930909267551796530259472313757637347589904156088525006032030530419060993348849074128842525274990133277964285857717983507231868737791647197459949458664.
Example c19_triple : Id (4 * 4738167652 + 6, 8 * (4 * 4738167652 + 6) + 9, 2 * (8 * (4 * 4738167652 + 6) + 9) + 1, 2 * (8 * (4 * 4738167652 + 6) + 9) + 2)%Z (18952670614, 151621364921, 303242729843, 303242729844)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c19_wit_lo : Id (Z.leb (c19_Lhi * 4738167652)%Z ((14885392687 * C_SCALE16c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c19_wit_hi : Id (Z.leb ((14885392687 * C_SCALE16c)%Z) (c19_Ulo * 4738167652)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
(* receipt: C20 q=21053343141/6701487259 bnd=26805949042 m=214447592345 nhi=428895184691 nlo=428895184692 *)
Definition c20_Lhi : Z := 31415926535874616664709500650776640348123030770862413359007409508066102463222131753012897091753700000058730592691481998532647723811336149342287875865643587132509.
Definition c20_Ulo : Z := 31415926535921248104543421377092941950036745526579199972358241763780821552194862558904521763682731358361590005851907497270739797194490135178484672130602149555494.
Example c20_triple : Id (4 * 6701487259 + 6, 8 * (4 * 6701487259 + 6) + 9, 2 * (8 * (4 * 6701487259 + 6) + 9) + 1, 2 * (8 * (4 * 6701487259 + 6) + 9) + 2)%Z (26805949042, 214447592345, 428895184691, 428895184692)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c20_wit_lo : Id (Z.leb (c20_Lhi * 6701487259)%Z ((21053343141 * C_SCALE16c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c20_wit_hi : Id (Z.leb ((21053343141 * C_SCALE16c)%Z) (c20_Ulo * 6701487259)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
(* receipt: C21 q=1783366216531/567663097408 bnd=2270652389638 m=18165219117113 nhi=36330438234227 nlo=36330438234228 *)
Definition c21_Lhi : Z := 31415926535897657133336165093376502324249130981296882854836288923638514511612704212340678666836017804862294946872352904368265325724168040053298195960541309831055.
Definition c21_Ulo : Z := 31415926535898207635916702579789882639155049877468018522043915776613025341757740298396221409079460131133564027726713134327104226519034905244142339747399957424668.
Example c21_triple : Id (4 * 567663097408 + 6, 8 * (4 * 567663097408 + 6) + 9, 2 * (8 * (4 * 567663097408 + 6) + 9) + 1, 2 * (8 * (4 * 567663097408 + 6) + 9) + 2)%Z (2270652389638, 18165219117113, 36330438234227, 36330438234228)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c21_wit_lo : Id (Z.leb (c21_Lhi * 567663097408)%Z ((1783366216531 * C_SCALE16c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c21_wit_hi : Id (Z.leb ((1783366216531 * C_SCALE16c)%Z) (c21_Ulo * 567663097408)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
(* receipt: C22 q=3587785776203/1142027682075 bnd=4568110728306 m=36544885826457 nhi=73089771652915 nlo=73089771652916 *)
Definition c22_Lhi : Z := 31415926535897795566576878453748123630923620396094432969283013064432341761564780138730223776156742723544533051589573714550341634982878032154129037638401046480519.
Definition c22_Ulo : Z := 31415926535898069202675989213713851921433608864077533154842222858584190419654687924580295916180375081900123834984972037306090950420855773747477905275540413249959.
Example c22_triple : Id (4 * 1142027682075 + 6, 8 * (4 * 1142027682075 + 6) + 9, 2 * (8 * (4 * 1142027682075 + 6) + 9) + 1, 2 * (8 * (4 * 1142027682075 + 6) + 9) + 2)%Z (4568110728306, 36544885826457, 73089771652915, 73089771652916)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c22_wit_lo : Id (Z.leb (c22_Lhi * 1142027682075)%Z ((3587785776203 * C_SCALE16c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c22_wit_hi : Id (Z.leb ((3587785776203 * C_SCALE16c)%Z) (c22_Ulo * 1142027682075)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
(* receipt: C23 q=5371151992734/1709690779483 bnd=6838763117938 m=54710104943513 nhi=109420209887027 nlo=109420209887028 *)
Definition c23_Lhi : Z := 31415926535897840993831165530888799173769171175806924183028674756788169989832884932149103683883796420260904277786584344004624258065757356127533335605462681591909.
Definition c23_Ulo : Z := 31415926535898023775421702135536486256151491854175542949497856122780243957425705091275830596827430472622206618372361218969739733598079109664427656146858038330512.
Example c23_triple : Id (4 * 1709690779483 + 6, 8 * (4 * 1709690779483 + 6) + 9, 2 * (8 * (4 * 1709690779483 + 6) + 9) + 1, 2 * (8 * (4 * 1709690779483 + 6) + 9) + 2)%Z (6838763117938, 54710104943513, 109420209887027, 109420209887028)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c23_wit_lo : Id (Z.leb (c23_Lhi * 1709690779483)%Z ((5371151992734 * C_SCALE16c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c23_wit_hi : Id (Z.leb ((5371151992734 * C_SCALE16c)%Z) (c23_Ulo * 1709690779483)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.

(* ===== Section 3. assumption audit ===== *)

Print Assumptions nonland_cell_face.
Print Assumptions c19_triple.
Print Assumptions c19_wit_lo.
Print Assumptions c19_wit_hi.
Print Assumptions c20_triple.
Print Assumptions c20_wit_lo.
Print Assumptions c20_wit_hi.
Print Assumptions c21_triple.
Print Assumptions c21_wit_lo.
Print Assumptions c21_wit_hi.
Print Assumptions c22_triple.
Print Assumptions c22_wit_lo.
Print Assumptions c22_wit_hi.
Print Assumptions c23_triple.
Print Assumptions c23_wit_lo.
Print Assumptions c23_wit_hi.
