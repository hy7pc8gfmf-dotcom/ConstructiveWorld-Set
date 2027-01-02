(* ConstructiveWorld-Set -- exact-window axis-scan criterion faces (wave-mu-068). *)

(** * piu_zzc_vaxis_min: continuation of piu_zzc_valley_axis.v into its declared
      blanks, at the exact-window skeleton face.

    Mission.  The MU-065 module piu_zzc_valley_axis.v proves the integer-exact
      face of the valley-axis law [2b = a0 + 2a1] and declares, at lines 29-38,
      what it does NOT prove: that the measure mu is minimized on the axis (its
      window term W has no closed-form slope in tree), and anything about the
      ray-ownership band.  This module carries the axis-scan seat's machine
      result into tree: with the window term given by the exact scale-free
      integral
        Jhat(x,kappa) = int_1^inf 1[2{u} <= {kappa u} and {(x/2)u} in
                        [1/2, 1/2+{kappa u}-2{u}] mod 1] du/u^2
      (Giraudin arXiv:2609.37459v2, Theorem 7), the discrete skeleton steps gain
      a true W-variation term, and at the recorded lattice rows:
      - the axis point still beats its left neighbour at every pinned row;
      - at the pinned band rows (b=71, 74, a1=50) the ray point (a0=a1) beats
        the axis point, and at rows b=70 and b=76 the axis beats the ray: the
        skeleton-face ray-ownership flip on the lattice is bracketed between
        b=70 and b=71 at a1=50, and pinned one row wide at a1=2500 (last
        axis-owned row b=3542, first ray-owned row b=3543, i.e. the skeleton
        band is (1.4168, 1.5] in y, wider than the recorded mu-face band);
      - at row b=70 the axis does NOT beat its right neighbour (the exact-W
        skeleton valley drifts off the cP kink line there: a negative face the
        constant-Wx skeleton theorem of piu_zzc_valley_axis.v does not cover);
      - at the confluence row b=75 the axis abscissa coincides with the ray
        (50,50,75) and the recorded ray window literal sits inside the scan's
        pipeline band; at row b=100 (y=2.00) the window is dead (Jhat = 0
        exactly, the pass set is the measure-zero set of odd integers) and the
        skeleton Lambda collapses to R.

    Scope honesty (E-a anchor).  Every theorem here is a statement about
      recorded rational bands and tree-carrier expressions: unconditional
      about those recorded faces, and NOTHING about mu itself.  The skeleton
      face (Lambda with exact W, no S/s channels) is not the mu face: the
      skeleton-face band boundary y* ~ 1.4171 differs from the recorded
      mu-face band boundary (1.47-1.48, LIBRE3 VSZB section 5.2), and the
      difference is carried by the saddle/min-max channels that no zero-float
      pipeline can reach.  No mu statement is made, upgraded, or implied.
      The identification of zzc_ln5_rec with log 5 and piu_zzc_ln2 with log 2
      stays a literature-truncation reading exactly as in piu_zz_constants.v.

    Dependencies.  Stdlib [ZArith], [QArith.QArith], [Qabs], [Lia], [Lqa];
      the tree module [piu_zz_constants] (faces [zz_R_lcm], [zz_cP],
      [zz_c2_51], [zz_Lambda], [piu_zzc_ln2], [zzQ_of_Z], [zzId], [zz_bT],
      [zzQltT], [zzQeqT], [zzQband]); the MU-065 compiled module
      [piu_zzc_valley_axis] (face [zzc_on_axis], [zzc_bT], [zzc_ln5_rec],
      [zzc_ln5_rec_gt1]).  Read-only consumption; nothing in either module is
      modified.

    References.  MU-067 verdict.md section 3.1 row 5 (B05-B08) and section
      4.2 interface rule; LIBRE3-VERDICTS-20270101.md VSZB seat (lines 2926-5987,
      tickets at 3373-3374); the pre-registered scan work/vaxis-prereg.md
      (script s3/vaxis_scan.py md5 0acb6246280585210766b3236ded6bba, extension
      s3/vaxis_band_ext.py md5 741b0fd90d4ecbbb2549690c8fd31792) with raw faces
      work/vaxis_scan_raw.json and work/vaxis_band_ext_raw.json.

    Constructivity.  Pure rational arithmetic on the Set carriers [Z] and [Q];
      the boolean identity faces [zzId]/[zz_bT]/[zzQltT]/[zzQeqT]/[zzQband]
      carry every statement; every proof is [vm_compute] deciding a closed
      rational comparison.  No Reals, no classical logic, no axiom, no admit,
      no Hypothesis, no Section variable.

    Build.  coqc -q -Q <ConstructiveWorld_Live> "" -Q <wave-mu-065> ""
      piu_zzc_vaxis_min.v  (exit 0; the artifact starts with the 9.3
      fingerprint 436f7121 000160bc; coqchk reports Axioms: none; every
      Print Assumptions below reads Closed under the global context). *)
From Stdlib Require Import ZArith QArith.QArith QArith.Qabs Lia Lqa.
Require Import piu_zz_constants.
Require Import piu_zzc_valley_axis.
Open Scope Q_scope.

(* ============================================================ *)
(*  Section 0.  Recorded window faces (Jhat enclosures, per-a1 units). *)
(*  Each pair (lo, hi) is an exact rational band proven by the      *)
(*  pre-registered BigInt fixed-point pipeline to contain the true  *)
(*  Jhat at the named lattice point (a0, a1, b).  Tags: row and     *)
(*  point (axis = a0 on the axis, left/right = axis +- 1, ray = a1).*)
(* ============================================================ *)

(* row b=70 (y=1.40), a1=50, axis a0=40 *)
Definition J70_axis_lo : Q := (1724225630190847178877173861487028364381 # 10000000000000000000000000000000000000000).
Definition J70_axis_hi : Q := (241394342142600872228854768651590220858090167 # 1400014000000000000000000000000000000000000000).
Definition J70_left_lo : Q := (1416129434593103300434001883928093935299 # 10000000000000000000000000000000000000000).
Definition J70_left_hi : Q := (78116756246874265720593558359443164176312195521 # 551621070000000000000000000000000000000000000000).
Definition J70_right_lo : Q := (247215726170030886302100724992798747459 # 1250000000000000000000000000000000000000).
Definition J70_right_hi : Q := (43003448900448602492735201285912936114202391383 # 217438733750000000000000000000000000000000000000).
Definition J70_ray_lo : Q := (1719059664325899343979560948809874606721 # 5000000000000000000000000000000000000000).
Definition J70_ray_hi : Q := (441234448349924371238053071940738527090611291 # 1283359000000000000000000000000000000000000000).

(* row b=71 (y=1.42), a1=50, axis a0=42 *)
Definition J71_axis_lo : Q := (1957689421293667869440955924973405118559 # 10000000000000000000000000000000000000000).
Definition J71_axis_hi : Q := (6255244013880004394120045103902052524044804927 # 31952130000000000000000000000000000000000000000).
Definition J71_left_lo : Q := (412487574179473628379296412857434237737 # 2500000000000000000000000000000000000000).
Definition J71_left_hi : Q := (40298455347405622340771357280565237483835640581 # 244240177500000000000000000000000000000000000000).
Definition J71_right_lo : Q := (2186028460933492169532337285108005000909 # 10000000000000000000000000000000000000000).
Definition J71_right_hi : Q := (137105622230933387567597096091156497954977635241 # 627190002000000000000000000000000000000000000000).
Definition J71_ray_lo : Q := (113093153946860484229475819342735858737 # 312500000000000000000000000000000000000).
Definition J71_ray_hi : Q := (7032117044402842899617771305277281594212240799 # 19431191250000000000000000000000000000000000000).

(* row b=74 (y=1.48), a1=50, axis a0=48 *)
Definition J74_axis_lo : Q := (2804497447444030133884579168685565841509 # 10000000000000000000000000000000000000000).
Definition J74_axis_hi : Q := (49413615125495344540965954204738479932855137 # 176194000000000000000000000000000000000000000).
Definition J74_left_lo : Q := (1206201441925089228037709850695064712349 # 5000000000000000000000000000000000000000).
Definition J74_left_hi : Q := (70397074713466932153399856140268954210765849763 # 291812895000000000000000000000000000000000000000).
Definition J74_right_lo : Q := (315505975543299574380695903022516404693 # 1000000000000000000000000000000000000000).
Definition J74_right_hi : Q := (773873007207948579437051881283720906133970617271 # 2452798635000000000000000000000000000000000000000).
Definition J74_ray_lo : Q := (3508461866091960967722913500725739583831 # 10000000000000000000000000000000000000000).
Definition J74_ray_hi : Q := (9195837266887271650723368370682697801903806053 # 26210430000000000000000000000000000000000000000).

(* row b=75 (y=3/2, confluence), a1=50, axis a0=50 = ray *)
Definition J75_axis_lo : Q := (645275054683137449882889797135500356087 # 2000000000000000000000000000000000000000).
Definition J75_axis_hi : Q := (2903749925199938771534752330456709714907641329 # 9000030000000000000000000000000000000000000000).

(* row b=76 (y=1.52), a1=50, axis a0=52 *)
Definition J76_axis_lo : Q := (1489422093985044425336594600776160858459 # 5000000000000000000000000000000000000000).
Definition J76_axis_hi : Q := (322714898525833560682105288744771679376170197 # 1083355000000000000000000000000000000000000000).
Definition J76_right_lo : Q := (2994015296930395386118117255279211096149 # 10000000000000000000000000000000000000000).
Definition J76_right_hi : Q := (1497896918244301740073167614927116914816915613057 # 5002967330000000000000000000000000000000000000000).
Definition J76_ray_lo : Q := (1477382303993318258895826577863791227317 # 5000000000000000000000000000000000000000).
Definition J76_ray_hi : Q := (1910492159849695446355468201603763175776603483 # 6465795000000000000000000000000000000000000000).

(* row b=100 (y=2.00): dead window, Jhat = 0 exactly (pass set is the
   measure-zero set of odd integers; the pipeline returns the exact zero band) *)
Definition J100_axis_lo : Q := (0 # 1).
Definition J100_axis_hi : Q := (0 # 1).

(* anchor row (2,2,3): the pipeline band around the closed form
   Jhat(1,3/2) = sum_{m odd} 1/(m(3m+1)) *)
Definition J223_lo : Q := (645275410235255006179970554883691611549 # 2000000000000000000000000000000000000000).
Definition J223_hi : Q := (806595158069478992979969373575170231463528217 # 2500002000000000000000000000000000000000000000).

(* flip rows at a1=2500: last axis-owned row b=3542 (axis a0=2084) and
   first ray-owned row b=3543 (axis a0=2086); ray point a0=2500 *)
Definition J3542_axis_lo : Q := (241174156101359715129989659917188572381 # 1250000000000000000000000000000000000000).
Definition J3542_axis_hi : Q := (25145840674707125751169597690747538123915378973 # 130330103750000000000000000000000000000000000000).
Definition J3542_ray_hi : Q := (1380576517804358008081345619289418017160030519019 # 3848684070000000000000000000000000000000000000000).
Definition J3543_axis_lo : Q := (966234641300590635128495700720297266291 # 5000000000000000000000000000000000000000).
Definition J3543_axis_hi : Q := (60699854047173437149834674805737884355258410809 # 314104665000000000000000000000000000000000000000).
Definition J3543_ray_lo : Q := (1795984336423966407319422044760217742797 # 5000000000000000000000000000000000000000).

(* ============================================================ *)
(*  Section 1.  Step-difference bounds over the tree faces.        *)
(*  Absolute window W = a1 * Jhat; Lambda = R - W - c2*log2 +      *)
(*  cP*logP (no odd-q branch: content(P+-w) = 2 for (5,1+2i)).     *)
(*  Each bound is one side of the true step difference; the W      *)
(*  band endpoints enter so the bound is rigorous.                 *)
(* ============================================================ *)

(* lower bound of Lambda(a0-1,a1,b) - Lambda(a0,a1,b) *)
Definition dL (a0 a1 b : Z) (Wup_l Wlo_a : Q) : Q :=
  zzQ_of_Z (zz_R_lcm (a0 - 1) a1 b - zz_R_lcm a0 a1 b)
  - (Wup_l - Wlo_a)
  + zzQ_of_Z (zz_cP (a0 - 1) a1 b - zz_cP a0 a1 b) * zzc_ln5_rec
  - (zz_c2_51 a1 b - zz_c2_51 a1 b) * piu_zzc_ln2.

(* lower bound of Lambda(a0+1,a1,b) - Lambda(a0,a1,b) *)
Definition dR_lb (a0 a1 b : Z) (Wup_r Wlo_a : Q) : Q :=
  zzQ_of_Z (zz_R_lcm (a0 + 1) a1 b - zz_R_lcm a0 a1 b)
  - (Wup_r - Wlo_a)
  + zzQ_of_Z (zz_cP (a0 + 1) a1 b - zz_cP a0 a1 b) * zzc_ln5_rec.

(* upper bound of Lambda(a0+1,a1,b) - Lambda(a0,a1,b) *)
Definition dR_ub (a0 a1 b : Z) (Wlo_r Wup_a : Q) : Q :=
  zzQ_of_Z (zz_R_lcm (a0 + 1) a1 b - zz_R_lcm a0 a1 b)
  - (Wlo_r - Wup_a)
  + zzQ_of_Z (zz_cP (a0 + 1) a1 b - zz_cP a0 a1 b) * zzc_ln5_rec.

(* lower bound of Lambda(ray=a1) - Lambda(a0) *)
Definition dY_lb (a0 a1 b : Z) (Wup_y Wlo_a : Q) : Q :=
  zzQ_of_Z (zz_R_lcm a1 a1 b - zz_R_lcm a0 a1 b)
  - (Wup_y - Wlo_a)
  + zzQ_of_Z (zz_cP a1 a1 b - zz_cP a0 a1 b) * zzc_ln5_rec.

(* upper bound of Lambda(ray=a1) - Lambda(a0) *)
Definition dY_ub (a0 a1 b : Z) (Wlo_y Wup_a : Q) : Q :=
  zzQ_of_Z (zz_R_lcm a1 a1 b - zz_R_lcm a0 a1 b)
  - (Wlo_y - Wup_a)
  + zzQ_of_Z (zz_cP a1 a1 b - zz_cP a0 a1 b) * zzc_ln5_rec.

(* ============================================================ *)
(*  Section 2.  Criterion theorems (all vm_compute on the recorded faces). *)
(* ============================================================ *)

(* [unconditional about the recorded faces]  band row b=74: the axis point
   beats its left neighbour with the true window variation. *)
Theorem vaxis_axis_beats_left_b74 :
  zzQltT 0 (dL 48 50 74 (50 * J74_left_hi) (50 * J74_axis_lo)).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about the recorded faces]  band row b=71: same face. *)
Theorem vaxis_axis_beats_left_b71 :
  zzQltT 0 (dL 42 50 71 (50 * J71_left_hi) (50 * J71_axis_lo)).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about the recorded faces]  band row b=74: the ray point
   strictly beats the axis point at the exact-window skeleton face. *)
Theorem vaxis_ray_beats_axis_b74 :
  zzQltT (dY_ub 48 50 74 (50 * J74_ray_lo) (50 * J74_axis_hi)) 0.
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about the recorded faces]  row b=71: the ray point strictly
   beats the axis point; the skeleton-face band starts here at a1=50. *)
Theorem vaxis_ray_beats_axis_b71 :
  zzQltT (dY_ub 42 50 71 (50 * J71_ray_lo) (50 * J71_axis_hi)) 0.
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about the recorded faces]  row b=70: the axis point strictly
   beats the ray point (one row below the skeleton-face band). *)
Theorem vaxis_axis_beats_ray_b70 :
  zzQltT 0 (dY_lb 40 50 70 (50 * J70_ray_hi) (50 * J70_axis_lo)).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about the recorded faces]  row b=76 (right branch): the axis
   point beats the ray point and its right neighbour. *)
Theorem vaxis_axis_beats_right_b76 :
  zzQltT 0 (dR_lb 52 50 76 (50 * J76_right_hi) (50 * J76_axis_lo)).
Proof. vm_compute. exact zz_id_refl. Qed.

Theorem vaxis_axis_beats_ray_b76 :
  zzQltT 0 (dY_lb 52 50 76 (50 * J76_ray_hi) (50 * J76_axis_lo)).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about the recorded faces; NEGATIVE face]  row b=70: the axis
   point does NOT beat its right neighbour: the upper bound of the right step
   difference is strictly negative, so with the true window the skeleton
   valley drifts off the cP kink line.  This is the honest failure face of the
   constant-Wx skeleton theorem at rows b=60..62 and 67..70 of the scan. *)
Theorem vaxis_right_kink_fails_b70 :
  zzQltT (dR_ub 40 50 70 (50 * J70_right_lo) (50 * J70_axis_hi)) 0%Q.
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about the recorded faces]  skeleton-face ownership flip at
   a1=2500: the last axis-owned row b=3542 has the ray strictly above the
   axis, the first ray-owned row b=3543 has the ray strictly below. *)
Theorem vaxis_flip_b3542_axis_owns :
  zzQltT 0 (dY_lb 2084 2500 3542 (2500 * J3542_ray_hi) (2500 * J3542_axis_lo)).
Proof. vm_compute. exact zz_id_refl. Qed.

Theorem vaxis_flip_b3543_ray_owns :
  zzQltT (dY_ub 2086 2500 3543 (2500 * J3543_ray_lo) (2500 * J3543_axis_hi)) 0.
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about the recorded faces]  confluence row: the incumbent
   lattice point (50,50,75) is on the axis, and the recorded ray window
   literal 0.32263780511741750 (VSZB V3 row, 17-digit truncation) sits inside
   the scan's pipeline band at that point (scale-free copy of the anchor). *)
Theorem vaxis_confluence_on_axis : zzc_bT (zzc_on_axis 50 50 75).
Proof. vm_compute. exact zz_id_refl. Qed.

Theorem vaxis_confluence_literal_in_band :
  zzQband (32263780511741750 # 100000000000000000) J75_axis_lo J75_axis_hi.
Proof. unfold zzQband. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about the recorded faces]  anchor row (2,2,3): the pipeline
   band contains the closed-form interval
   [pi/(4*sqrt3) + log2 - (3/4)*log3] computed by exact rational interval
   series (Machin pi, artanh logs, integer sqrt); width below 1e-24. *)
Definition CF_lo : Q :=
  (380888727206596532557849323786900656940172644322487115459121478645606565686891344600025493832208276187503802492738325542454723099437270621767895786121863265043408552311246937926947347014910148726708509946499649261128897235607974947888585954088725516319628480570597699775737453015064146929868544322804506654342195349084580349387140115637127647
   # 1180545866495650700710291044207980008043251526538726641623871401963503999234005012025538569768539857780322854045092889999455514137837279557142881648387399734959704530549554080914636087971814215685047045277489509410923871223362341886413602535515210901204192508110520654833937390396506995870503720120061885712203775256057269871234893798828125000).
Definition CF_hi : Q :=
  (552018346320579645637388865150832664141510527320129740352445608239660238177155480349931872494878170730018627702061486202746757499355268341533815200871473629621345766355601867508455926218578502248981934068321977634446716876639934466848527213478753173355934187097713690306337952701914741967977628849553043992828635424274023213106983406168534441389
   # 1710953699674728860693933966836626795450827468872696624783689078173147160732907288432400261024320976899174908616871739290953602768910047754855818387403405289421512193018588549177293344133401238715599085274989763098301381468757060686812316716293758474562187509901166917993939013641249918563405209462238777406994927332561928778886795043945312500000).

Theorem vaxis_anchor_pipeline_contains_closed_form :
  zzc_bT (andb (Qle_bool J223_lo CF_lo) (Qle_bool CF_hi J223_hi)).
Proof. unfold zzc_bT. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about the recorded faces]  dead window at y=2.00: the
   pipeline band at (100,50,100) is exactly zero, and the skeleton Lambda at
   that row collapses to R = 100 (c2 = 0, cP = 0, W = 0). *)
Theorem vaxis_dead_window_b100 :
  zzc_bT (andb (Qeq_bool J100_axis_lo (0 # 1)) (Qeq_bool J100_axis_hi (0 # 1))).
Proof. unfold zzc_bT. vm_compute. exact zz_id_refl. Qed.

Theorem vaxis_b100_lambda_face :
  zzQeqT (zz_Lambda 100 50 100 (3 # 2) (1 # 1) (0 # 1) piu_zzc_ln2 zzc_ln5_rec)
         100%Q.
Proof. vm_compute. exact zz_id_refl. Qed.

(* ============================================================ *)
(*  Section 3.  Assumption audit. *)
(* ============================================================ *)

Print Assumptions vaxis_axis_beats_left_b74.
Print Assumptions vaxis_axis_beats_left_b71.
Print Assumptions vaxis_ray_beats_axis_b74.
Print Assumptions vaxis_ray_beats_axis_b71.
Print Assumptions vaxis_axis_beats_ray_b70.
Print Assumptions vaxis_axis_beats_right_b76.
Print Assumptions vaxis_axis_beats_ray_b76.
Print Assumptions vaxis_right_kink_fails_b70.
Print Assumptions vaxis_flip_b3542_axis_owns.
Print Assumptions vaxis_flip_b3543_ray_owns.
Print Assumptions vaxis_confluence_on_axis.
Print Assumptions vaxis_confluence_literal_in_band.
Print Assumptions vaxis_anchor_pipeline_contains_closed_form.
Print Assumptions vaxis_dead_window_b100.
Print Assumptions vaxis_b100_lambda_face.
