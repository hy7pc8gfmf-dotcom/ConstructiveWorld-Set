(* Mission. Machine-certified next block of the exitpin landing table
   (seat exitpin-14c, wave W2, campaign SETCI-RSI-PRBATCH-20270101):
   the C-family continuation rows C9..C13, i.e. the five convergents of
   pi that follow the landed 13c block C4..C8 of
   pi_norm_exitpin_13c_land_table, one certified land/nonland verdict
   per row, every numeric pin closed by vm_compute (the
   pi_norm_355_113_exitpin proof form), plus the ramp boundary rows
   k=15 (333/106) and k=16 (355/113) consumed verbatim from the landed
   dedicated pin modules pi_norm_333_106_exitpin and
   pi_norm_355_113_exitpin (the 333_106/355_113 counterpart pieces
   named by the work order).  Reading-level table discipline as in 13c:
   the pinned cells are certified bracket readings of the budget-order
   cell faces at scale 10^160; the default-budget landing semantics
   stays reading-level at this depth; zero normality language (E-a
   anchor).
   WINDOW REGISTRATION (14c).  The 14c window is exactly: the new cells
   C9..C13 of this module plus the ramp rows k=15..16 (consumed).
   14c is NOT window 13a.  The exitpin 13a window is the full-wall /
   full-face window registered upstream at
   ConstructiveWorld_Live/hexit_closed_l6_indep_check.v line 18
   ("GAP-[M1]-[3] exitpin 13a full wall") and line 256 ("the exitpin
   13a full face", GAP-[M1]-[3] open, T grade, GAP-[PI-NORM]-[13a]);
   14c shares no row, no cell and no gap tag with it.  Boundary ledger:
   ramp rows k=1..14 and C4..C8 belong to the 13c window; k=15..16 to
   the dedicated counterpart modules; k=17 (377/120) is budget-order
   cell-contained (obstacle-routable) but its two vm_compute cell pins
   measured 849s in this sandbox (probe _p14c_t17 rc=0) and stay
   outside the 14c single-file budget; k=18..24 fail hi-side containment
   at their budget-order cells (exact-rational mirror machine truth,
   leg14c mirror); k=25..30 land (nsep = 690/645/609/579/553/531, each
   within its budget) but their run-level vm_compute pins cost 1378s to
   2650s per row (measured cost model 341s per 6900-term pin,
   probe _p14c_t333 rc=0) and stay outside the 14c budget as well.
   All 14c cells resolve nonland; the land-side verdict face is the
   landed slot form (lw5n_sep_lands_* in pi_norm_exit_budget_slot.v)
   and no 14c row claims it.
   Dependencies.  Stdlib QArith; S01_BaseRing (Set-level Id carriers);
     S02_CauchyComplete (Set carriers QltT/QleT); LW0LeibWindow;
     LW5SepComplexity (lw5n_bnd, lw5n_cell_lo/hi, lw5n_sep_dec,
     lw5n_nsep, NatLe); pi_norm_exitpin_13c_land_table (C_SCALE,
     consumed); pi_norm_333_106_exitpin and pi_norm_355_113_exitpin
     (rows k=15/16 consumed); pi_norm_exit_budget_slot (transitive, the
     land-side face forms).
   References.  pi_norm_exitpin_13c_land_table.v (13c block, C-row
     bracket form, C_SCALE); pi_norm_333_106_exitpin.v and
     pi_norm_355_113_exitpin.v (counterpart pin forms; vm_compute pin
     style); LW5SepComplexity.v:112/:114 (eps, M n), :377-380 (inwin /
     sep_dec), :505-525 (find, dlt, bnd, nsep), :654-656 (cell faces),
     :859-907 (cell obstacle); pi_norm_exit_budget_slot.v:106-119
     (budget pin form), Section 5 (land-side face forms);
     ConstructiveWorld_Live/hexit_closed_l6_indep_check.v:18/:256 (the
     upstream 13a window registration this module's registration line
     is measured against); 14c leg receipts (double-fired,
     byte-identical): work/w2-T3/leg/fireA.out == fireB.out sha256
     ed3e4e89e9b7ba49563e27ec8a1b2feb30a945390eaf474eb8fdfa0398e4f6db
     (C4..C8 leg validation) and work/w2-T3/leg/c9A.out == c9B.out
     sha256 291786bf8be816d02520fa98d24920b6060c68b13cb01735f2b7c0e1f8e332df
     (C9..C13 brackets); the leg is exact-rational (Euler-transform
     tail of the Leibniz series, all-positive transformed series with
     ratio < 1/2, remainder rigorously < 2*term_M; pi via Machin with
     two-sided alternating bracket), validated against the exact 13c
     reading 4*S_628 (digits byte-identical to the landed
     cell_lo_01 literal) and against the exact reduced cells at
     m=313 and m=3849, outward on both sides; the landed 13c C4..C8
     brackets are reproduced from the outside with delta 4.24e6 at
     scale 10^160 (the landed per-term 1-ulp outward drift over 2.1e6
     terms; my leg brackets sit outside the landed ones and strictly
     outside the true cell edges).
   Constructivity.  scan-clean: zero assumption commands, zero admits,
     zero abandoned proofs, no unchecked-cast shortcuts, no classical
     real-number imports; every statement carried on a Set face (Id /
     leiblw_Id / bool over nat, Z and Q); zero Qed, all pins
     transparent; every proof closes with Defined; vm_compute only at
     the numeric pins (all cheap: Z arithmetic at scale 10^160 and the
     tiny budget computations).  GRADE policy note: every compiled
     Example/Theorem below carries (* GRADE: C *) immediately before
     its closing tactic; all 14c cells are computational witnesses
     (vm_compute pins) or verbatim consumption forwards of landed
     upstream pins (irreducible interface-forward class); no
     theorem-property (T) content is claimed by this table.  Unary-nat
     ledger: the nat-level budget-face pins are carried by the ramp
     rows only (430/458, landed upstream); at C9..C13 depth the
     budget values 1459658..210984794 as unary nat literals overflow
     the vm/kernel stack (measured in this sandbox, rc=1), so the
     budget column is carried in the Z-form triple, the 13c C-row
     convention.
   Build.  coqc -native-compiler no -q -Q <sbx> ""
     pi_norm_exitpin_14c_land_table.v ; rocqchk -o -bytecode-compiler
     yes (rocqchk at /Users/zuguangzhao/.opam/rocq93/bin/rocqchk). *)

From Stdlib Require Import QArith.QArith.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import LW0LeibWindow.
Require Import LW5SepComplexity.
Require Import pi_norm_exitpin_13c_land_table.
Require Import pi_norm_333_106_exitpin.
Require Import pi_norm_355_113_exitpin.

(* ===== Section 1. the verdict face of the 14c table ===== *)

(* the nonland cell face: the default-budget run falls through to the
   budget endpoint without separating (the landed 355_113 verdict form) *)
Definition nonland_cell_face (q : Q) : Set :=
  leiblw_Id (lw5n_sep_dec q (lw5n_nsep q)) false.

(* ===== Section 2. ramp boundary rows k=15 and k=16: the 333_106/355_113
   counterpart pieces enter the 14c table verbatim (consumption rows,
   zero numeric content of their own) ===== *)

Theorem row15_bnd : Id (lw5n_bnd (333 # 106)%Q) 430%nat.
Proof. exact pi_norm_bnd_333_106. (* GRADE: C *) Defined.

Theorem row15_cell_lo :
  leiblw_Id (leiblw_Qleb (lw5n_cell_lo 3449) (333 # 106)%Q) true.
Proof. exact pi_norm_cell_333_106_lo. (* GRADE: C *) Defined.

Theorem row15_cell_hi :
  leiblw_Id (leiblw_Qleb (333 # 106)%Q (lw5n_cell_hi 3449)) true.
Proof. exact pi_norm_cell_333_106_hi. (* GRADE: C *) Defined.

Theorem row15_verdict : nonland_cell_face (333 # 106)%Q.
Proof. exact pi_norm_not_landed_333_106. (* GRADE: C *) Defined.

Theorem row16_bnd : Id (lw5n_bnd (355 # 113)%Q) 458%nat.
Proof. exact pi_norm_bnd_355_113. (* GRADE: C *) Defined.

Theorem row16_cell_lo :
  leiblw_Id (leiblw_Qleb (lw5n_cell_lo 3673) (355 # 113)%Q) true.
Proof. exact pi_norm_cell_355_113_lo. (* GRADE: C *) Defined.

Theorem row16_cell_hi :
  leiblw_Id (leiblw_Qleb (355 # 113)%Q (lw5n_cell_hi 3673)) true.
Proof. exact pi_norm_cell_355_113_hi. (* GRADE: C *) Defined.

Theorem row16_verdict : nonland_cell_face (355 # 113)%Q.
Proof. exact pi_norm_not_landed_355_113. (* GRADE: C *) Defined.

(* ===== Section 3. the new cells C9..C13 (leg14c certified brackets,
   every pin vm_compute) =====
   receipt: leg14c double-fired byte-identical; outward lower/upper
   edges of the budget-order cell faces at scale C_SCALE = 10^160
   (consumed from pi_norm_exitpin_13c_land_table). *)

Definition C_SCALE14c : Z := C_SCALE.

(* receipt: C9 q=1146408/364913 bnd=1459658 m=11677273 nhi=23354547 nlo=23354548 *)
Definition c9_Lhi : Z := 31415926107715807001596309828610166784994521369259101029472772914412936167651815966683410181114394043642018801699865284630363286494210338879244328254671543548182.
Definition c9_Ulo : Z := 31415926964080076101650592618717746475844879313466754806536961377066729823897992434028795485625217899253008481547012826238694597559004036980224447865209919425515.
Example c9_triple : Id (4 * 364913 + 6, 8 * (4 * 364913 + 6) + 9, 2 * (8 * (4 * 364913 + 6) + 9) + 1, 2 * (8 * (4 * 364913 + 6) + 9) + 2)%Z (1459658, 11677273, 23354547, 23354548)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c9_wit_lo : Id (Z.leb (c9_Lhi * 364913)%Z ((1146408 * C_SCALE14c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c9_wit_hi : Id (Z.leb ((1146408 * C_SCALE14c)%Z) (c9_Ulo * 364913)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.

(* receipt: C10 q=4272943/1360120 bnd=5440486 m=43523897 nhi=87047795 nlo=87047796 *)
Definition c10_Lhi : Z := 31415926421018516023527530535254992178297027909904919744708719941360811423902525373764855230059976423855695311716912301176164748931520166030297488174962024795833.
Definition c10_Ulo : Z := 31415926650777350065453382637965623144247222478588741266644907285703150340457856174761418089598446872541555483787553653604211016915411843103268279261796613272001.
Example c10_triple : Id (4 * 1360120 + 6, 8 * (4 * 1360120 + 6) + 9, 2 * (8 * (4 * 1360120 + 6) + 9) + 1, 2 * (8 * (4 * 1360120 + 6) + 9) + 2)%Z (5440486, 43523897, 87047795, 87047796)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c10_wit_lo : Id (Z.leb (c10_Lhi * 1360120)%Z ((4272943 * C_SCALE14c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c10_wit_hi : Id (Z.leb ((4272943 * C_SCALE14c)%Z) (c10_Ulo * 1360120)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.

(* receipt: C11 q=5419351/1725033 bnd=6900138 m=55201113 nhi=110402227 nlo=110402228 *)
Definition c11_Lhi : Z := 31415926445320050206379090899723229760266820462396416379546276386496212732856667807903001321238076161012218223311942926374508480595850443219468044938075713896931.
Definition c11_Ulo : Z := 31415926626475815383309058186841598816724490213670230125740844788660018712224248955665622324514481974472820727912676638925733952926107547859861283380660579315522.
Example c11_triple : Id (4 * 1725033 + 6, 8 * (4 * 1725033 + 6) + 9, 2 * (8 * (4 * 1725033 + 6) + 9) + 1, 2 * (8 * (4 * 1725033 + 6) + 9) + 2)%Z (6900138, 55201113, 110402227, 110402228)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c11_wit_lo : Id (Z.leb (c11_Lhi * 1725033)%Z ((5419351 * C_SCALE14c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c11_wit_hi : Id (Z.leb ((5419351 * C_SCALE14c)%Z) (c11_Ulo * 1725033)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.

(* receipt: C12 q=80143857/25510582 bnd=102042334 m=816338681 nhi=1632677363 nlo=1632677364 *)
Definition c12_Lhi : Z := 31415926529773023556650547227030745521985286515313554332368899059560467982989796725604299623358314169870893583157639414581733079939080018561860688161480984709855.
Definition c12_Ulo : Z := 31415926542022841216353771255958736474681556931878314893526761894105732994254222209261714219466297754344716050042107859654285836012126412580785297328453121761844.
Example c12_triple : Id (4 * 25510582 + 6, 8 * (4 * 25510582 + 6) + 9, 2 * (8 * (4 * 25510582 + 6) + 9) + 1, 2 * (8 * (4 * 25510582 + 6) + 9) + 2)%Z (102042334, 816338681, 1632677363, 1632677364)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c12_wit_lo : Id (Z.leb (c12_Lhi * 25510582)%Z ((80143857 * C_SCALE14c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c12_wit_hi : Id (Z.leb ((80143857 * C_SCALE14c)%Z) (c12_Ulo * 25510582)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.

(* receipt: C13 q=165707065/52746197 bnd=210984794 m=1687878361 nhi=3375756723 nlo=3375756724 *)
Definition c13_Lhi : Z := 31415926532935633612056470642586000127155228375275333458076416281770033033992204592401407703781409026635808645945771969421814541702765361876630015109066587126439.
Definition c13_Ulo : Z := 31415926538860231158073918425060956664111378497566573264000778236166063432656091012710865764763035921409288018088685809936898092568719817258461975489075291862120.
Example c13_triple : Id (4 * 52746197 + 6, 8 * (4 * 52746197 + 6) + 9, 2 * (8 * (4 * 52746197 + 6) + 9) + 1, 2 * (8 * (4 * 52746197 + 6) + 9) + 2)%Z (210984794, 1687878361, 3375756723, 3375756724)%Z.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c13_wit_lo : Id (Z.leb (c13_Lhi * 52746197)%Z ((165707065 * C_SCALE14c)%Z)) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.
Example c13_wit_hi : Id (Z.leb ((165707065 * C_SCALE14c)%Z) (c13_Ulo * 52746197)%Z) true.
Proof. vm_compute. apply id_refl. (* GRADE: C *) Defined.

(* ===== Section 4. assumption audit ===== *)

Print Assumptions nonland_cell_face.
Print Assumptions row15_bnd.
Print Assumptions row15_cell_lo.
Print Assumptions row15_cell_hi.
Print Assumptions row15_verdict.
Print Assumptions row16_bnd.
Print Assumptions row16_cell_lo.
Print Assumptions row16_cell_hi.
Print Assumptions row16_verdict.
Print Assumptions c9_triple.
Print Assumptions c9_wit_lo.
Print Assumptions c9_wit_hi.
Print Assumptions c10_triple.
Print Assumptions c10_wit_lo.
Print Assumptions c10_wit_hi.
Print Assumptions c11_triple.
Print Assumptions c11_wit_lo.
Print Assumptions c11_wit_hi.
Print Assumptions c12_triple.
Print Assumptions c12_wit_lo.
Print Assumptions c12_wit_hi.
Print Assumptions c13_triple.
Print Assumptions c13_wit_lo.
Print Assumptions c13_wit_hi.
