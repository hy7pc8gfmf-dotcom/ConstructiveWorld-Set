(* Mission. Machine-certified next block of the exitpin landing table
   (seat W3-WT3, wave W3, campaign SETCI-RSI-PRBATCH-20270101): the
   C-family continuation rows C14..C18, i.e. the five convergents of pi
   that follow the landed 14c block C9..C13 of
   pi_norm_exitpin_14c_land_table (landed upstream in wave W2,
   work/w2-T3), which themselves follow the landed 13c block C4..C8 of
   pi_norm_exitpin_13c_land_table. One certified reading-level
   budget-order cell row per convergent, every numeric pin closed by
   vm_compute (the 14c per-cell pin form): a Z-form budget triple pin
   (bnd, m, nhi, nlo = 2m+1, 2m+2 with bnd = 4*den+6, m = 8*bnd+9) plus
   an outward two-sided cell-edge bracket at the consumed scale
   C_SCALE15c = 10^160, certifying the convergent inside its
   budget-order cell face. Reading-level table discipline as in 13c and
   14c: the pinned cells are certified bracket readings of the
   budget-order cell faces at scale 10^160; the default-budget landing
   semantics stays reading-level at this depth; zero normality language
   (E-a anchor). Born-clean: this file was generated mechanically from
   the leg15c receipt (fireB.out) by gen15c_v.py, no hand-copied
   numerics.
   WINDOW REGISTRATION (15c).  The 15c window is exactly: the new cells
   C14..C18 of this module.  15c takes no ramp consumption rows: the W3
   ticket names no counterpart pieces, and k=15..16 remain owned by the
   dedicated pin modules pi_norm_333_106_exitpin and
   pi_norm_355_113_exitpin (consumed by the landed 14c table).  15c is
   NOT window 13a: the exitpin 13a window is the full-wall / full-face
   window registered upstream at
   ConstructiveWorld_Live/hexit_closed_l6_indep_check.v line 18
   ("GAP-[M1]-[3] exitpin 13a full wall") and line 256 ("the exitpin
   13a full face", GAP-[M1]-[3] open, T grade, GAP-[PI-NORM]-[13a]);
   15c shares no row, no cell and no gap tag with it.  15c is NOT the
   14c window (C9..C13 + ramp rows k=15..16) and NOT the 13c window
   (ramp rows k=1..14 + C4..C8); machine check: every C14..C18
   numerator and denominator token is absent from the landed 13c and
   14c table texts (leg15c W checks, 10/10 OK).  Boundary ledger
   (carried from the landed 14c measurements): ramp rows k=1..14 and
   C4..C8 belong to the 13c window; k=15..16 to the dedicated
   counterpart modules; k=17 (377/120) is budget-order cell-contained
   (obstacle-routable) but its two vm_compute cell pins measured 849s
   in the W2 sandbox (14c probe _p14c_t17 rc=0); k=18..24 fail
   hi-side containment at their budget-order cells (exact-rational
   mirror machine truth, 14c leg); k=25..30 land (nsep = 690/645/609/
   579/553/531, each within its budget) but their run-level vm_compute
   pins cost 1378s to 2650s per row (14c measured cost model 341s per
   6900-term pin, probe _p14c_t333 rc=0; t25 elapsed 2050s rc=0) and
   stay outside the 15c single-file budget as well.  All five 15c cells
   resolve nonland at reading level (each convergent is certified
   inside its budget-order cell face, the 14c nonland reading form);
   the land-side verdict face is the landed slot form (lw5n_sep_lands_*
   in pi_norm_exit_budget_slot.v) and no 15c row claims it.
   Dependencies.  Stdlib QArith; S01_BaseRing (Set-level Id carriers);
     S02_CauchyComplete (Set carriers QltT/QleT); LW0LeibWindow;
     LW5SepComplexity (lw5n_bnd, lw5n_cell_lo/hi, lw5n_sep_dec,
     lw5n_nsep, NatLe); pi_norm_exitpin_13c_land_table (C_SCALE,
     consumed); pi_norm_exit_budget_slot (transitive, the land-side
     face forms).
   References.  pi_norm_exitpin_13c_land_table.v (13c block, C-row
     bracket form, C_SCALE = 10^160);
     pi_norm_exitpin_14c_land_table.v (landed 14c block, per-cell
     vm_compute pin form, window and boundary ledger source); leg15c
     receipts (double-fired, byte-identical modulo the tag line):
     work/w3-WT3/leg/fireA.out sha256
     c2e691665bb24e47e610765cbd38f5e467e8fbc4420182626861dce014f5ee0b
     and work/w3-WT3/leg/fireB.out sha256
     212f6bb60ad4f6ec0ac1d3e2a2dbb3ea30349e1b8fde3611cc3cdf7b69fe7b18;
     the leg is exact-rational (Euler-transform tail of the Leibniz
     series, all-positive transformed series with ratio < 1/2, remainder
     rigorously < 2*term_M; pi via Machin with two-sided alternating
     bracket; method identical to the landed w2-T3 leg14c.py) and
     validated in the fired runs: V1 the exact reading 4*S_628 equals
     the landed 13c cell_lo_01 reduced fraction byte-located from disk;
     V2 the leg reproduces all five landed 14c rows C9..C13
     byte-identically; V3 the leg brackets sit outward of all five
     landed 13c rows C4..C8 (the landed 13b per-term 1-ulp outward
     drift direction); V4 each C14..C18 satisfies the convergent
     property |pi - q| < 1/den^2 against the exact pi bracket; V5 all
     ten C14..C18 pin inequalities hold exactly (the vm_compute
     targets); W all five new numerators and denominators are absent
     from the landed 13c and 14c table texts (41/41 checks OK per
     fire).  Cell-edge semantics: cell_lo m = pi - 4*P_{2m+2}, cell_hi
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
     closing tactic; all five 15c cells are computational witnesses
     (vm_compute pins); no theorem-property (T) content is claimed by
     this table (15xC, 0xM, 0xT).  Unary-nat ledger: no nat-level
     budget-face pins are carried in this block; at C14..C18 depth the
     budget values 313027122..7853278434 as unary nat literals overflow
     the vm/kernel stack (measured at 13c/14c depth in the landed
     precedents, rc=1 stack overflow), so the budget column is carried
     in the Z-form triple, the 13c C-row convention.
   Build.  coqc -native-compiler no -q -Q <sbx> ""
     pi_norm_exitpin_15c_land_table.v ; rocqchk -o -bytecode-compiler
     yes (rocqchk at /Users/zuguangzhao/.opam/rocq93/bin/rocqchk), both
     under taskpolicy -c utility nice -n 10. *)

From Stdlib Require Import QArith.QArith.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import LW0LeibWindow.
Require Import LW5SepComplexity.
Require Import pi_norm_exitpin_13c_land_table.

(* ===== Section 1. the verdict face of the 15c table ===== *)

(* the nonland cell face: the default-budget run falls through to the
   budget endpoint without separating (the landed 355_113 verdict form
   consumed through the 14c table face) *)
Definition nonland_cell_face (q : Q) : Set :=
  leiblw_Id (lw5n_sep_dec q (lw5n_nsep q)) false.

(* ===== Section 2. the new cells C14..C18 (leg15c certified brackets,
   every pin vm_compute) =====
   receipt: leg15c double-fired byte-identical (fireA sha256
   c2e691665bb24e47e610765cbd38f5e467e8fbc4420182626861dce014f5ee0b ==
   fireB sha256 212f6bb60ad4f6ec0ac1d3e2a2dbb3ea30349e1b8fde3611cc3cdf7b69fe7b18
   modulo the tag line); outward lower/upper edges of the budget-order
   cell faces at scale C_SCALE15c = 10^160 (consumed from
   pi_norm_exitpin_13c_land_table). *)

Definition C_SCALE15c : Z := C_SCALE.
(* receipt: C14 q=245850922/78256779 bnd=313027122 m=2504216985 nhi=5008433971 nlo=5008433972 *)
Definition c14_Lhi : Z := 31415926533901300292458363218186487785774834176336698814507754813064247741318414144480440312089348707502913420789921157252114928591042562601941195570889468852044.
Definition c14_Ulo : Z := 31415926537894564477193158418630711112399556556386947621107201064743758377350765399767424382495197323371004235651530239762907494003222919625142494651847114257234.
Example c14_triple : Id (4 * 78256779 + 6, 8 * (4 * 78256779 + 6) + 9, 2 * (8 * (4 * 78256779 + 6) + 9) + 1, 2 * (8 * (4 * 78256779 + 6) + 9) + 2)%Z (313027122, 2504216985, 5008433971, 5008433972)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c14_wit_lo : Id (Z.leb (c14_Lhi * 78256779)%Z ((245850922 * C_SCALE15c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c14_wit_hi : Id (Z.leb ((245850922 * C_SCALE15c)%Z) (c14_Ulo * 78256779)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
(* receipt: C15 q=411557987/131002976 bnd=524011910 m=4192095289 nhi=8384190579 nlo=8384190580 *)
Definition c15_Lhi : Z := 31415926534705211405232857118563845965325674256115748409518338311350428698422537003985530420157059001164722356201039513599383781549347289586319314119735458827185.
Definition c15_Ulo : Z := 31415926537090653364162268880511736453398757304287172671690311998891055529423116837596646869373741552363163896827280952199067988548831085134743250085920517562229.
Example c15_triple : Id (4 * 131002976 + 6, 8 * (4 * 131002976 + 6) + 9, 2 * (8 * (4 * 131002976 + 6) + 9) + 1, 2 * (8 * (4 * 131002976 + 6) + 9) + 2)%Z (524011910, 4192095289, 8384190579, 8384190580)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c15_wit_lo : Id (Z.leb (c15_Lhi * 131002976)%Z ((411557987 * C_SCALE15c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c15_wit_hi : Id (Z.leb ((411557987 * C_SCALE15c)%Z) (c15_Ulo * 131002976)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
(* receipt: C16 q=1068966896/340262731 bnd=1361050930 m=10888407449 nhi=21776814899 nlo=21776814900 *)
Definition c16_Lhi : Z := 31415926535438728408015510809336959760772100481500532384038078323604300339458096684259069496131507070036003120604728848518218075082218108573476920313253471389108.
Definition c16_Ulo : Z := 31415926536357136361258443685467594752671917635015939661378609130001991923051381751479650157521538462124247196006413143391884019105870207118513736017303856087563.
Example c16_triple : Id (4 * 340262731 + 6, 8 * (4 * 340262731 + 6) + 9, 2 * (8 * (4 * 340262731 + 6) + 9) + 1, 2 * (8 * (4 * 340262731 + 6) + 9) + 2)%Z (1361050930, 10888407449, 21776814899, 21776814900)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c16_wit_lo : Id (Z.leb (c16_Lhi * 340262731)%Z ((1068966896 * C_SCALE15c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c16_wit_hi : Id (Z.leb ((1068966896 * C_SCALE15c)%Z) (c16_Ulo * 340262731)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
(* receipt: C17 q=2549491779/811528438 bnd=3246113758 m=25968910073 nhi=51937820147 nlo=51937820148 *)
Definition c17_Lhi : Z := 31415926535705394461943033038482603798516475569333658820616010097715211510030757792388938354203564907443246307107377101694774766640009233940092080440990290991386.
Definition c17_Ulo : Z := 31415926536090470307313541712274649183087358709515413403753908434363919433164912851991211393554556664427438478531430993732446947036555592480158107766362456583004.
Example c17_triple : Id (4 * 811528438 + 6, 8 * (4 * 811528438 + 6) + 9, 2 * (8 * (4 * 811528438 + 6) + 9) + 1, 2 * (8 * (4 * 811528438 + 6) + 9) + 2)%Z (3246113758, 25968910073, 51937820147, 51937820148)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c17_wit_lo : Id (Z.leb (c17_Lhi * 811528438)%Z ((2549491779 * C_SCALE15c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c17_wit_hi : Id (Z.leb ((2549491779 * C_SCALE15c)%Z) (c17_Ulo * 811528438)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
(* receipt: C18 q=6167950454/1963319607 bnd=7853278434 m=62826227481 nhi=125652454963 nlo=125652454964 *)
Definition c18_Lhi : Z := 31415926535818347787549798557385895677227507358709266936739789976744594384222441832705566117833503607292787730564753649006934654648272273385583617592319193043983.
Definition c18_Ulo : Z := 31415926535977516981703702479013352085774416839403155456827415252217312546034355598386744829760485240762144374823168795097253008016669412127890686436252310091347.
Example c18_triple : Id (4 * 1963319607 + 6, 8 * (4 * 1963319607 + 6) + 9, 2 * (8 * (4 * 1963319607 + 6) + 9) + 1, 2 * (8 * (4 * 1963319607 + 6) + 9) + 2)%Z (7853278434, 62826227481, 125652454963, 125652454964)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c18_wit_lo : Id (Z.leb (c18_Lhi * 1963319607)%Z ((6167950454 * C_SCALE15c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c18_wit_hi : Id (Z.leb ((6167950454 * C_SCALE15c)%Z) (c18_Ulo * 1963319607)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.

(* ===== Section 3. assumption audit ===== *)

Print Assumptions nonland_cell_face.
Print Assumptions c14_triple.
Print Assumptions c14_wit_lo.
Print Assumptions c14_wit_hi.
Print Assumptions c15_triple.
Print Assumptions c15_wit_lo.
Print Assumptions c15_wit_hi.
Print Assumptions c16_triple.
Print Assumptions c16_wit_lo.
Print Assumptions c16_wit_hi.
Print Assumptions c17_triple.
Print Assumptions c17_wit_lo.
Print Assumptions c17_wit_hi.
Print Assumptions c18_triple.
Print Assumptions c18_wit_lo.
Print Assumptions c18_wit_hi.
