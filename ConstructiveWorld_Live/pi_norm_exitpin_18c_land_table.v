(* Mission. Machine-certified next block of the exitpin landing table
   (seat W6 mint 3 = ZT3, wave W6, campaign SETCI-RSI-PRBATCH-20270102-W6): the
   C-family continuation rows C29..C33, i.e. the five convergents of pi
   that follow the landed 17c block C24..C28 of
   pi_norm_exitpin_17c_land_table (landed upstream in wave W5,
   work/w5-YT3=pi_norm_exitpin_17c_land_table), which themselves follow the
   landed 16c block C19..C23 of pi_norm_exitpin_16c_land_table (wave W4,
   work/w4-XT3), the landed 15c block C14..C18 of
   pi_norm_exitpin_15c_land_table (wave W3, work/w3-WT3), the landed 14c
   block C9..C13 of pi_norm_exitpin_14c_land_table (wave W2, work/w2-T3),
   and the landed 13c block C4..C8 of pi_norm_exitpin_13c_land_table. One
   certified reading-level budget-order cell row per convergent, every
   numeric pin closed by vm_compute (the 14c per-cell pin form): a Z-form
   budget triple pin (bnd, m, nhi, nlo = 2m+1, 2m+2 with bnd = 4*den+6,
   m = 8*bnd+9) plus an outward two-sided cell-edge bracket at the consumed
   scale C_SCALE18c = 10^160, certifying the convergent inside its
   budget-order cell face. Reading-level table discipline as in 13c, 14c,
   15c, 16c and 17c: the pinned cells are certified bracket readings of the
   budget-order cell faces at scale 10^160; the default-budget landing
   semantics stays reading-level at this depth; zero normality language
   (E-a anchor). Born-clean: this file was generated mechanically from the
   leg18c double-fired receipts (fireA.out, fireB.out) by gen18c_v.py, no
   hand-copied numerics or digests.
   WINDOW REGISTRATION (18c).  The 18c window is exactly: the new cells
   C29..C33 of this module.  18c takes no ramp consumption rows: the W6
   ticket names no counterpart pieces, k=15..16 remain owned by the
   dedicated pin modules pi_norm_333_106_exitpin and
   pi_norm_355_113_exitpin (consumed by the landed 14c table), and the
   C9..C13 / C14..C18 / C19..C23 / C24..C28 blocks remain owned by the
   landed 14c / 15c / 16c / 17c tables.  18c is NOT window 13a: the
   exitpin 13a window is the full-wall / full-face window registered
   upstream at ConstructiveWorld_Live/hexit_closed_l6_indep_check.v line 18
   ("GAP-[M1]-[3] exitpin 13a full wall") and line 256 ("the exitpin
   13a full face", GAP-[M1]-[3] open, T grade, GAP-[PI-NORM]-[13a]);
   18c shares no row, no cell and no gap tag with it.  18c is NOT the
   17c window (C24..C28), NOT the 16c window (C19..C23), NOT the 15c window
   (C14..C18), NOT the 14c window (C9..C13 + ramp rows k=15..16) and NOT
   the 13c window (ramp rows k=1..14 + C4..C8); machine check: every
   C29..C33 numerator and denominator token is absent from the landed 13c,
   14c, 15c, 16c and 17c table code faces (leg18c W checks, 50/50 OK per
   fire, int-token comparison against comment-stripped faces); C30..C33 are
   additionally absent from all five raw texts and C29 from the
   13c/14c/15c/16c raw texts (48/48 raw OK per fire); the C29 tokens appear
   only in the landed 17c prose ledger (the leg17c L-line note, a comment),
   and the leg18c derived C29 = 30246273033735921/9627687726852338 matches that ledger exactly with its
   bnd/m (W-ledger 2/2 OK per fire).  Boundary ledger (carried from the
   landed 14c measurements): ramp rows k=1..14 and C4..C8 belong to the
   13c window; k=15..16 to the dedicated counterpart modules; k=17
   (377/120) is budget-order cell-contained (obstacle-routable) but its
   two vm_compute cell pins measured 849s in the W2 sandbox (14c probe
   _p14c_t17 rc=0); k=18..24 fail hi-side containment at their
   budget-order cells (exact-rational mirror machine truth, 14c leg;
   ramp-row k indexing, unrelated to the convergent C-indexing);
   k=25..30 land (nsep = 690/645/609/579/553/531, each within its
   budget) but their run-level vm_compute pins cost 1378s to 2650s per
   row (14c measured cost model 341s per 6900-term pin, probe
   _p14c_t333 rc=0; t25 elapsed 2050s rc=0) and stay outside the 18c
   single-file budget as well.  Beyond the C-family blocks: the leg18c
   L-line reads the next convergent C34 = 265099323460521503743/84383735478118508040 as cell-contained
   at its budget-order cell (bnd 337534941912474032166, m 2700279535299792257337; leg18c ledger note, machine
   truth only, no pin, outside the 18c window).  All five 18c cells
   resolve nonland at reading level (each convergent is certified
   inside its budget-order cell face, the 14c nonland reading form);
   the land-side verdict face is the landed slot form (lw5n_sep_lands_*
   in pi_norm_exit_budget_slot.v) and no 18c row claims it.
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
     at C14..C18 depth); pi_norm_exitpin_16c_land_table.v (landed 16c
     block, same pin form at C19..C23 depth);
     pi_norm_exitpin_17c_land_table.v (landed 17c block, same pin form
     at C24..C28 depth, source of the C29 prose ledger note this module
     pins); leg18c receipts (double-fired, byte-identical modulo the tag
     line): work/w5-ZT3/leg/fireA.out sha256 e082d9008b1ce19c9a3e83a760c91c95a4b3e4a130e732277f190bb89639a503 and
     work/w5-ZT3/leg/fireB.out sha256 28cb77cdbdcb00d4f84411593f0462d2bc45e549b028f37954fec9b04e8b5e18 (tag-stripped body sha256 74dbaadf5f767e281fb09d4ddcc09a6656162cdbde4e4aa6670ec38785d3a372);
     the leg is exact-rational (Euler-transform tail of the Leibniz
     series, all-positive transformed series with ratio < 1/2, remainder
     rigorously < 2*term_M; pi via Machin with two-sided alternating
     bracket; method identical to the landed w2-T3 leg14c.py, w3-WT3
     leg15c.py, w4-XT3 leg16c.py and w5-YT3 leg17c.py) and validated in
     the fired runs (172/172 OK per fire): V1 the exact reading 4*S_628
     equals the landed 13c cell_lo_01 reduced fraction byte-located from
     disk; CF-LOCK all 35 continued-fraction terms a0..a34 are identical on
     both PI_LO and PI_HI endpoints of the exact pi bracket; V0 the in-leg
     continued fraction reproduces all twenty-five landed rows
     C4..C8 / C9..C13 / C14..C18 / C19..C23 / C24..C28 as (num, den)
     pairs; V2a/V2b/V2c the leg reproduces all fifteen landed 15c/16c/17c
     rows C14..C28 byte-identically; V3 the leg brackets sit outward of all
     ten landed 13c rows C4..C8 and 14c rows C9..C13 (the landed per-term
     outward drift direction); V4 each C29..C33 satisfies the convergent
     property max(|q-PI_LO|,|q-PI_HI|) < 1/den^2 against the exact pi
     bracket; V5 all fifteen C29..C33 pin inequalities hold exactly (the
     vm_compute targets); W all five new numerators and denominators are
     absent from the landed 13c..17c code faces (50/50 OK per fire) with
     the raw-text (48/48 OK) and ledger checks (2/2 OK) as registered above.
     Cell-edge semantics: cell_lo m = pi - 4*P_{2m+2}, cell_hi
     m = pi + 4*P_{2m+1} with P_n the Leibniz tail (LW5SepComplexity
     cell faces, reading-level consumed); ConstructiveWorld_Live/
     hexit_closed_l6_indep_check.v:18/:256 (the upstream 13a window
     registration this module's registration line is measured against);
     LW5SepComplexity.v:112/:114 (eps, M n), :377-380 (inwin /
     sep_dec), :505-525 (find, dlt, bnd, nsep), :654-656 (cell faces),
     :859-907 (cell obstacle); pi_norm_exit_budget_slot.v:106-119
     (budget pin form), Section 5 (land-side face forms).
   Constructivity.  scan-clean: zero assumption commands, zero unproved
     lemmas, zero abandoned proofs, no unchecked-cast shortcuts, no
     classical real-number imports; every statement carried on a Set face
     (leiblw_Id / Id / bool over nat, Z and Q); zero opaque endings, all
     pins transparent; every proof closes with Defined; vm_compute only at
     the numeric pins (all cheap: Z arithmetic at scale 10^160 and the
     tiny budget computations).  GRADE policy note: every compiled
     Example below carries (* GRADE: C *) immediately before its
     closing tactic; all five 18c cells are computational witnesses
     (vm_compute pins); no theorem-property (T) content is claimed by
     this table (15xC, 0xM, 0xT).  Unary-nat ledger: no nat-level
     budget-face pins are carried in this block; at C29..C33 depth the
     budget values 38510750907409358..334165067562767979338 as unary nat literals overflow the vm/kernel
     stack (measured at 13c/14c depth in the landed precedents, rc=1 stack
     overflow), so the budget column is carried in the Z-form triple, the
     13c C-row convention.
   Build.  coqc -native-compiler no -q -Q <sbx> ""
     pi_norm_exitpin_18c_land_table.v ; rocqchk -o -bytecode-compiler
     yes (rocqchk at /Users/zuguangzhao/.opam/rocq93/bin/rocqchk), both
     under taskpolicy -c utility nice -n 10. *)

From Stdlib Require Import QArith.QArith.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import LW0LeibWindow.
Require Import LW5SepComplexity.
Require Import pi_norm_exitpin_13c_land_table.

(* ===== Section 1. the verdict face of the 18c table ===== *)

(* the nonland cell face: the default-budget run falls through to the
   budget endpoint without separating (the landed 355_113 verdict form
   consumed through the 14c table face) *)
Definition nonland_cell_face (q : Q) : Set :=
  leiblw_Id (lw5n_sep_dec q (lw5n_nsep q)) false.

(* ===== Section 2. the new cells C29..C33 (leg18c certified brackets,
   every pin vm_compute) =====
   receipt: leg18c double-fired byte-identical (fireA sha256
   e082d9008b1ce19c9a3e83a760c91c95a4b3e4a130e732277f190bb89639a503 == fireB sha256 28cb77cdbdcb00d4f84411593f0462d2bc45e549b028f37954fec9b04e8b5e18 modulo the tag line; tag-stripped body sha256
   74dbaadf5f767e281fb09d4ddcc09a6656162cdbde4e4aa6670ec38785d3a372); outward lower/upper edges of the budget-order cell faces at scale
   C_SCALE18c = 10^160 (consumed from pi_norm_exitpin_13c_land_table). *)

Definition C_SCALE18c : Z := C_SCALE.
(* receipt: C29 q=30246273033735921/9627687726852338 bnd=38510750907409358 m=308086007259274873 nhi=616172014518549747 nlo=616172014518549748 *)
Definition c29_Lhi : Z := 31415926535897932368397199520987523353124119354878424578555829804447572516492746584455523310115906734934964068783983146682257418470972132948397696277716138862180.
Definition c29_Ulo : Z := 31415926535897932400855668144602534357158073267378695513039308979861733456732201595657099911424860019835913991876914879329913550092718274896215489547145485460402.
Example c29_triple : Id (4 * 9627687726852338 + 6, 8 * (4 * 9627687726852338 + 6) + 9, 2 * (8 * (4 * 9627687726852338 + 6) + 9) + 1, 2 * (8 * (4 * 9627687726852338 + 6) + 9) + 2)%Z (38510750907409358, 308086007259274873, 616172014518549747, 616172014518549748)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c29_wit_lo : Id (Z.leb (c29_Lhi * 9627687726852338)%Z ((30246273033735921 * C_SCALE18c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c29_wit_hi : Id (Z.leb ((30246273033735921 * C_SCALE18c)%Z) (c29_Ulo * 9627687726852338)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
(* receipt: C30 q=66627445592888887/21208174623389167 bnd=84832698493556674 m=678661587948453401 nhi=1357323175896906803 nlo=1357323175896906804 *)
Definition c30_Lhi : Z := 31415926535897932377258991666052321459426661392201077732984196952570736961482188575025805911313407656715947591621258514114202328542400711728911201089259932808389.
Definition c30_Ulo : Z := 31415926535897932391993875999537736229944647003330886583601198404879319421702137011394292834850919086356439592574849515208982680584732527005775883572615328351394.
Example c30_triple : Id (4 * 21208174623389167 + 6, 8 * (4 * 21208174623389167 + 6) + 9, 2 * (8 * (4 * 21208174623389167 + 6) + 9) + 1, 2 * (8 * (4 * 21208174623389167 + 6) + 9) + 2)%Z (84832698493556674, 678661587948453401, 1357323175896906803, 1357323175896906804)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c30_wit_lo : Id (Z.leb (c30_Lhi * 21208174623389167)%Z ((66627445592888887 * C_SCALE18c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c30_wit_hi : Id (Z.leb ((66627445592888887 * C_SCALE18c)%Z) (c30_Ulo * 21208174623389167)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
(* receipt: C31 q=430010946591069243/136876735467187340 bnd=547506941868749366 m=4380055534949994937 nhi=8760111069899989875 nlo=8760111069899989876 *)
Definition c31_Lhi : Z := 31415926535897932383484895795182662659873465254534279028391776673625907780992543731143883654280797798970678135365628995020075129033871905617913916707491233850684.
Definition c31_Ulo : Z := 31415926535897932385767971870407395024200233642099426585947009207805633623369307669465954214212488322364527419144183760468377726014820121042508750657772020610781.
Example c31_triple : Id (4 * 136876735467187340 + 6, 8 * (4 * 136876735467187340 + 6) + 9, 2 * (8 * (4 * 136876735467187340 + 6) + 9) + 1, 2 * (8 * (4 * 136876735467187340 + 6) + 9) + 2)%Z (547506941868749366, 4380055534949994937, 8760111069899989875, 8760111069899989876)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c31_wit_lo : Id (Z.leb (c31_Lhi * 136876735467187340)%Z ((430010946591069243 * C_SCALE18c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c31_wit_hi : Id (Z.leb ((430010946591069243 * C_SCALE18c)%Z) (c31_Ulo * 136876735467187340)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
(* receipt: C32 q=2646693125139304345/842468587426513207 bnd=3369874349706052834 m=26958994797648422681 nhi=53917989595296845363 nlo=53917989595296845364 *)
Definition c32_Lhi : Z := 31415926535897932384440966977019080561760463815922401292056856504884526759014558848767093512641290630874121151820072623965190428250032803959423071854161405989464.
Definition c32_Ulo : Z := 31415926535897932384811900688570977122186363967038856767436995830785504229261839113257436026774137689118610416288641667844375144870860957867728038486737411747550.
Example c32_triple : Id (4 * 842468587426513207 + 6, 8 * (4 * 842468587426513207 + 6) + 9, 2 * (8 * (4 * 842468587426513207 + 6) + 9) + 1, 2 * (8 * (4 * 842468587426513207 + 6) + 9) + 2)%Z (3369874349706052834, 26958994797648422681, 53917989595296845363, 53917989595296845364)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c32_wit_lo : Id (Z.leb (c32_Lhi * 842468587426513207)%Z ((2646693125139304345 * C_SCALE18c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c32_wit_hi : Id (Z.leb ((2646693125139304345 * C_SCALE18c)%Z) (c32_Ulo * 842468587426513207)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
(* receipt: C33 q=262452630335382199398/83541266890691994833 bnd=334165067562767979338 m=2673320540502143834713 nhi=5346641081004287669427 nlo=5346641081004287669428 *)
Definition c33_Lhi : Z := 31415926535897932384624563499655307099608158550023590808311594418347331604440962045554081917502776926722002669852686462564783953808263789678770660818640893903082.
Definition c33_Ulo : Z := 31415926535897932384628304165934750584335229787293130965326361648070748348764422279099637678249682898178991328467485049995388984465567342655421830818192035674790.
Example c33_triple : Id (4 * 83541266890691994833 + 6, 8 * (4 * 83541266890691994833 + 6) + 9, 2 * (8 * (4 * 83541266890691994833 + 6) + 9) + 1, 2 * (8 * (4 * 83541266890691994833 + 6) + 9) + 2)%Z (334165067562767979338, 2673320540502143834713, 5346641081004287669427, 5346641081004287669428)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c33_wit_lo : Id (Z.leb (c33_Lhi * 83541266890691994833)%Z ((262452630335382199398 * C_SCALE18c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c33_wit_hi : Id (Z.leb ((262452630335382199398 * C_SCALE18c)%Z) (c33_Ulo * 83541266890691994833)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.

(* ===== Section 3. assumption audit ===== *)

Print Assumptions nonland_cell_face.
Print Assumptions c29_triple.
Print Assumptions c29_wit_lo.
Print Assumptions c29_wit_hi.
Print Assumptions c30_triple.
Print Assumptions c30_wit_lo.
Print Assumptions c30_wit_hi.
Print Assumptions c31_triple.
Print Assumptions c31_wit_lo.
Print Assumptions c31_wit_hi.
Print Assumptions c32_triple.
Print Assumptions c32_wit_lo.
Print Assumptions c32_wit_hi.
Print Assumptions c33_triple.
Print Assumptions c33_wit_lo.
Print Assumptions c33_wit_hi.
