(* ========================================================================= *)
(* Mission. Machine-certified 20c block of the exitpin table: pi convergents *)
(*   C39..C43 following the occupied family blocks C4..C38 (13c..19c).       *)
(*   One reading-level budget-order cell row per convergent (Z-form triple   *)
(*   bnd=4*den+6, m=8*bnd+9, nhi=2m+1, nlo=2m+2 plus two-sided outward      *)
(*   bracket at scale C_SCALE20c = 10^160), each pin via vm_compute (15x).   *)
(*   Label: [Pilot . Reading-level].  E-a anchor: bracket readings only,     *)
(*   zero normality language, zero theorem-grade (T) claims (15xC,0xM,0xT).  *)
(*   Window 20c = C39..C43 only; disjoint from 13c..19c and upstream 13a     *)
(*   (hexit_closed_l6_indep_check.v:18,:256); no ramp rows (k=1..30 outside).*)
(*   Born-clean: generated mechanically from double-fired leg20c receipts.   *)
(* Dependencies. From Stdlib Require Import QArith.QArith; local closure     *)
(*   S01_BaseRing, S02_CauchyComplete, LW0LeibWindow, LW5SepComplexity,      *)
(*   pi_norm_exitpin_13c_land_table (C_SCALE).  Prior tables 14c..19c are    *)
(*   NOT Required (prose ledger and window disjointness sources only).       *)
(* References. pi_norm_exitpin_13c..19c_land_table.v (C4..C38 blocks and     *)
(*   C39 prose ledger); LW5SepComplexity.v:112,:377-380,:505-525,:654-656;   *)
(*   pi_norm_exit_budget_slot.v:106-119; hexit_closed_l6_indep_check.v:18,   *)
(*   :256 (13a window).  Exact-rational Euler-transform Leibniz tail +       *)
(*   Machin bracket receipts in leg/fireA.out and leg/fireB.out (234/234 OK; *)
(*   full window, boundary, C39/C44 ledgers and sha256s in Section 2 below). *)
(* Constructivity. Scan-clean: zero assumption commands, zero unproved       *)
(*   lemmas, zero opaque endings, zero classical/real imports, zero Prop     *)
(*   wrappers; Set-level carriers (leiblw_Id/Id/bool over nat,Z,Q); all 15   *)
(*   pins transparent Defined with GRADE: C tags and unary-nat-free Z form.  *)
(* Build. rocq compile -native-compiler no -q -Q <sbx> ""                    *)
(*   pi_norm_exitpin_20c_land_table.v ; rocqchk -o -bytecode-compiler yes    *)
(*   -Q <sbx> "" pi_norm_exitpin_20c_land_table (taskpolicy utility nice 10).*)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import LW0LeibWindow.
Require Import LW5SepComplexity.
Require Import pi_norm_exitpin_13c_land_table.

(* ===== Section 1. the verdict face of the 20c table ===== *)

(* the nonland cell face: the default-budget run falls through to the
   budget endpoint without separating (the landed 355_113 verdict form
   consumed through the 14c table face) *)
Definition nonland_cell_face (q : Q) : Set :=
  leiblw_Id (lw5n_sep_dec q (lw5n_nsep q)) false.

(* ===== Section 2. the new cells C39..C43 (leg20c certified brackets,
   every pin closed by vm_compute) ===== *)

(* WINDOW REGISTRATION AND LEDGER (20c).
   The 20c window is exactly the five new cells C39..C43 of this module,
   following the occupied family blocks C4..C38 across 13c (C4..C8 + ramp
   k=1..14), 14c (C9..C13 + ramp k=15..16), 15c (C14..C18), 16c (C19..C23),
   17c (C24..C28), 18c (C29..C33), and 19c (C34..C38, local W7 artifact
   work/w5-UT3).  20c takes no ramp consumption rows: k=15..16 remain owned
   by pi_norm_333_106_exitpin and pi_norm_355_113_exitpin; k=17 (377/120)
   measured 849s in W2 (_p14c_t17 rc=0), k=18..24 fail hi-side containment,
   and k=25..30 cost 1378s..2650s/row (ramp-row k indexing, unrelated to
   convergent C indexing).  20c is NOT window 13a (registered upstream at
   ConstructiveWorld_Live/hexit_closed_l6_indep_check.v:18 and :256,
   GAP-[PI-NORM]-[13a]) and shares no row, cell, or gap tag with it.
   Machine disjointness check (leg20c W checks, 234/234 OK per fire):
   - V1 (1/1): exact 4*S_628 equals 13c cell_lo_01 reduced fraction on disk.
   - CF-LOCK (1/1): all 45 continued-fraction terms a0..a44 are identical
     on PI_LO and PI_HI endpoints of the exact Machin pi bracket.
   - V0-pre (2/2) + V0 (35/35): in-leg CF reproduces all 35 prior rows
     C4..C38 as (num, den) pairs (18c/19c parsed directly from disk).
   - V3 (10/10): leg brackets sit outward of 13c (C4..C8) and 14c (C9..C13).
   - V2a..V2e (25/25): C14..C38 brackets reproduce 15c..19c byte-identically.
   - V4 (5/5) + V5 (15/15): C39..C43 convergent bounds and exact pins hold.
   - W codeface (70/70): all five C39..C43 (num, den) integer tokens are
     absent from all seven prior code faces 13c..19c (comment-stripped).
   - W raw (68/68): C40..C43 absent from all seven raw texts and C39 absent
     from 13c..18c raw texts.
   - W-ledger (2/2): the leg20c derived C39 = 199573010111413366978755/63526062133920493691074 matches that ledger
     at pi_norm_exitpin_19c_land_table.v:68-69 (C39 = 199573010111413366978755/63526062133920493691074 as cell-contained
     at its budget-order cell: bnd 254104248535681974764302, m 2032833988285455798114425; leg19c ledger note, comment-only).
   Boundary ledger (next convergent outside 20c window): the leg20c L-line
   reads C44 = 26151465932107044561886949/8324270144388272579650158 as cell-contained at its budget-order cell
   (bnd 33297080577553090318600638, m 266376644620424722548805113; leg20c ledger note, machine truth only, no pin, outside
   the 20c window).
   All five 20c cells resolve nonland at reading level (each convergent is
   certified inside its budget-order cell face); the integration verdict face
   is lw5n_sep_lands_* in pi_norm_exit_budget_slot.v and no 20c row claims it.
   Receipt digests (double-fired, byte-identical modulo line 1 tag):
   leg/fireA.out sha256 3477aaff8f6e87927f2b9d426452ba709f4c3a8107bda929260651d0fd44b8d7
   leg/fireB.out sha256 2bb46515a6e0de728b67a5d88c6eaf1dda19b19f1c46f0318e82f6bed03e14d3
   tag-stripped body sha256 9f64e28e8eaf011dba7ce3039a24708b7e5ef680b802389208d2eef6d687f453
   Unary-nat budget range at C39..C43 depth: 254104248535681974764302..29659182768266591095859386 (carried in Z-form). *)

Definition C_SCALE20c : Z := C_SCALE.
(* receipt: C39 q=199573010111413366978755/63526062133920493691074 bnd=254104248535681974764302 m=2032833988285455798114425 nhi=4065667976570911596228851 nlo=4065667976570911596228852 *)
Definition c39_Lhi : Z := 31415926535897932384626431373174602966896700770405713076527464836821262785790393688383751849923055043935929979924227386943757635835261188461976908387013154803852.
Definition c39_Ulo : Z := 31415926535897932384626436292415454717046687217097008316235365197862989691066506897102331338390117767850143094963188753042070190613869410790375762740941419196892.
Example c39_triple : Id (4 * 63526062133920493691074 + 6, 8 * (4 * 63526062133920493691074 + 6) + 9, 2 * (8 * (4 * 63526062133920493691074 + 6) + 9) + 1, 2 * (8 * (4 * 63526062133920493691074 + 6) + 9) + 2)%Z (254104248535681974764302, 2032833988285455798114425, 4065667976570911596228851, 4065667976570911596228852)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c39_wit_lo : Id (Z.leb (c39_Lhi * 63526062133920493691074)%Z ((199573010111413366978755 * C_SCALE20c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c39_wit_hi : Id (Z.leb ((199573010111413366978755 * C_SCALE20c)%Z) (c39_Ulo * 63526062133920493691074)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
(* receipt: C40 q=237108599624676709032116/75474011359728834791267 bnd=301896045438915339165074 m=2415168363511322713320601 nhi=4830336727022645426641203 nlo=4830336727022645426641204 *)
Definition c40_Lhi : Z := 31415926535897932384626431762545983044316617367792550405060967280796667987495621156597062849609466950579259145946521735274473738299246763877298942585059114341298.
Definition c40_Ulo : Z := 31415926535897932384626435903044074639626770619709994607549087175494348622164013436553366530144507996070321102831793624474054842258909750965134639644562207464045.
Example c40_triple : Id (4 * 75474011359728834791267 + 6, 8 * (4 * 75474011359728834791267 + 6) + 9, 2 * (8 * (4 * 75474011359728834791267 + 6) + 9) + 1, 2 * (8 * (4 * 75474011359728834791267 + 6) + 9) + 2)%Z (301896045438915339165074, 2415168363511322713320601, 4830336727022645426641203, 4830336727022645426641204)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c40_wit_lo : Id (Z.leb (c40_Lhi * 75474011359728834791267)%Z ((237108599624676709032116 * C_SCALE20c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c40_wit_hi : Id (Z.leb ((237108599624676709032116 * C_SCALE20c)%Z) (c40_Ulo * 75474011359728834791267)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
(* receipt: C41 q=436681609736090076010871/139000073493649328482341 bnd=556000293974597313929370 m=4448002351796778511434969 nhi=8896004703593557022869939 nlo=8896004703593557022869940 *)
Definition c41_Lhi : Z := 31415926535897932384626432708694903764420633221650923394296161704523245234855718918085201644131127564542777275477948594083155725796649479914492556657156932712407.
Definition c41_Ulo : Z := 31415926535897932384626434956895153919522754765851319385311850078227005052370979597296728413028811649471803916560342030578549710254118243566137150425417426178536.
Example c41_triple : Id (4 * 139000073493649328482341 + 6, 8 * (4 * 139000073493649328482341 + 6) + 9, 2 * (8 * (4 * 139000073493649328482341 + 6) + 9) + 1, 2 * (8 * (4 * 139000073493649328482341 + 6) + 9) + 2)%Z (556000293974597313929370, 4448002351796778511434969, 8896004703593557022869939, 8896004703593557022869940)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c41_wit_lo : Id (Z.leb (c41_Lhi * 139000073493649328482341)%Z ((436681609736090076010871 * C_SCALE20c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c41_wit_hi : Id (Z.leb ((436681609736090076010871 * C_SCALE20c)%Z) (c41_Ulo * 139000073493649328482341)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
(* receipt: C42 q=2857198258041217165097342/909474452321624805685313 bnd=3637897809286499222741258 m=29103182474291993781930073 nhi=58206364948583987563860147 nlo=58206364948583987563860148 *)
Definition c42_Lhi : Z := 31415926535897932384626433660992511903602490772362494880134369579578961428764994245204769598483969151093829393080486900632789555947237627332947542125078495322959.
Definition c42_Ulo : Z := 31415926535897932384626434004597545780340897215139624490975004902441064820607430601771256115488916038770278338241574153604699325577894543102314090252666026217272.
Example c42_triple : Id (4 * 909474452321624805685313 + 6, 8 * (4 * 909474452321624805685313 + 6) + 9, 2 * (8 * (4 * 909474452321624805685313 + 6) + 9) + 1, 2 * (8 * (4 * 909474452321624805685313 + 6) + 9) + 2)%Z (3637897809286499222741258, 29103182474291993781930073, 58206364948583987563860147, 58206364948583987563860148)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c42_wit_lo : Id (Z.leb (c42_Lhi * 909474452321624805685313)%Z ((2857198258041217165097342 * C_SCALE20c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c42_wit_hi : Id (Z.leb ((2857198258041217165097342 * C_SCALE20c)%Z) (c42_Ulo * 909474452321624805685313)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
(* receipt: C43 q=23294267674065827396789607/7414795692066647773964845 bnd=29659182768266591095859386 m=237273462146132728766875097 nhi=474546924292265457533750195 nlo=474546924292265457533750196 *)
Definition c43_Lhi : Z := 31415926535897932384626433811722297172887756496246100033467350247544914143597667856251231230904279504570285592206725112911280637486474005875667499546073860951263.
Definition c43_Ulo : Z := 31415926535897932384626433853867760511055631491256016430437543598332725010605084889405821669537606590278479067973618041603780368204809755981676769687756077738920.
Example c43_triple : Id (4 * 7414795692066647773964845 + 6, 8 * (4 * 7414795692066647773964845 + 6) + 9, 2 * (8 * (4 * 7414795692066647773964845 + 6) + 9) + 1, 2 * (8 * (4 * 7414795692066647773964845 + 6) + 9) + 2)%Z (29659182768266591095859386, 237273462146132728766875097, 474546924292265457533750195, 474546924292265457533750196)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c43_wit_lo : Id (Z.leb (c43_Lhi * 7414795692066647773964845)%Z ((23294267674065827396789607 * C_SCALE20c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c43_wit_hi : Id (Z.leb ((23294267674065827396789607 * C_SCALE20c)%Z) (c43_Ulo * 7414795692066647773964845)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.

(* ===== Section 3. assumption audit ===== *)

Print Assumptions nonland_cell_face.
Print Assumptions c39_triple.
Print Assumptions c39_wit_lo.
Print Assumptions c39_wit_hi.
Print Assumptions c40_triple.
Print Assumptions c40_wit_lo.
Print Assumptions c40_wit_hi.
Print Assumptions c41_triple.
Print Assumptions c41_wit_lo.
Print Assumptions c41_wit_hi.
Print Assumptions c42_triple.
Print Assumptions c42_wit_lo.
Print Assumptions c42_wit_hi.
Print Assumptions c43_triple.
Print Assumptions c43_wit_lo.
Print Assumptions c43_wit_hi.
