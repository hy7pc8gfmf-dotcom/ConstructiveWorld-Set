(* zt21_ledger_joint.v - ZT21 joint ledger: certified transcription leaves, exact Q/Z faces. *)
(* Mission. One support face consolidating the ZT21 reconciliation rolls (route-1 *)
(* founding, sigma17 recalibration, SL3 supply verdict, SL1 integer skeleton, *)
(* SL2-L6 swap faces, SL4 pin registry, ticket-4 joint pricing) for the ZB side *)
(* and the joint settlement; carries zt21_jp_mu_below_floor and the 40-row census. *)
(* Source routing. Coq stdlib only (ZArith, QArith, List, Ascii, String). Data: *)
(* work/zt21_sigma17_table.tsv (frozen 40-row g1 census); work/zt21_sl1_numeric_claims.json; *)
(* work/zt21_sl2l6_probe_claims.json; work/zt21_jointpricing_claims.json; *)
(* md5 pin registry cross-checked first-hand (md5 -q over Main Live and Set Live trees). *)
(* Compile. coqc -Q <LiveTree> "" -Q <TierA> "" zt21_ledger_joint.v (literal *)
(* placeholders; every compile rides cpu_guard_v3 -TempLimit 96 -CoreN 2 -AllowG3 *)
(* -LoadLimit 60 -CoolSec 5; never a bare compiler call). *)
(* Linked registrations. Mints no new GAP numbers; roll-inherited GAP registry *)
(* cross-seat collisions (route1 vs SL2-L6 seats at [1][2]; SL4 vs SL3 vs sigma17 *)
(* seats at [3][4][5]); FUSE verdict chain rows 4 and 19 in the TierC canonical *)
(* fused inventory (2026-12-20) carry this face; row 19 gaps cites GAP-[FUSE]-[1]. *)
(* Gate status (transcription build 20261212): rc=0, coqc 9.3.0, .vo magic *)
(* 436f7121 000160bc, assumption audit Closed per theorem. *)
(* Custodian: ZT21 ledger consolidation seat, 20261212. *)

(* Every numeric face below was re-verified by python3 -I exact integer
   arithmetic (generator work/zt21_ledger_gen.py) before transcription;
   each theorem is discharged by vm_compute + reflexivity (kernel-exact
   computational certificates). Registry notes (transcription layer, no
   machine claim): the roll-inherited GAP registry carries cross-seat
   number collisions (route1 vs SL2-L6 seats at [1][2]; SL4 vs SL3 vs
   sigma17 seats at [3][4][5]) recorded for the dispatcher; this file
   mints no new GAP numbers. The four route-1 counterexample .vo pins
   are registry-only: the objects are absent on the receiver machine
   (route-1 founding roll, chains 1-4). *)

Require Import ZArith.
Require Import QArith.
Require Import List.
Require Import Ascii.
Require Import String.
Import ListNotations.

Open Scope Z_scope.
Open Scope Q_scope.

(* Rocq 9.3 stdlib ships Qeq_bool and Qle_bool; the strict comparator is
   carried locally and transparently over Qle_bool (x < y iff not y <= x
   on the dense Q order). *)
Definition zt21_qlt_bool (x y : Q) : bool := negb (Qle_bool y x).

(* ----------------------------------------------------------------- *)
(* Section 1. Pinned calibration rows (sigma17 and SL3 seat verdicts). *)
(* Channel faces below use absolute values of the frozen g1 table      *)
(* (planb3_g1_calib.v, md5 2a9e5cc48939151549570887519d53ff).          *)
(* ----------------------------------------------------------------- *)

Definition zt21_calib_A1 : Z := 22544.
Definition zt21_calib_B1abs : Z := 7176.
Definition zt21_calib_A2 : Z := 3078046528.
Definition zt21_calib_B2abs : Z := 979772640.
Definition zt21_calib_A5 : Z := 44230049385590737731772416.
Definition zt21_calib_B5abs : Z := 14078861985830828248782720.
Definition zt21_sigma12_cap : Z := 2 ^ 12.
Definition zt21_sigma17_cap1 : Z := 2 ^ 17.
Definition zt21_sigma17_cap2 : Z := 2 ^ 34.
Definition zt21_sigma17_cap5 : Z := 2 ^ 85.

Definition zt21_chk_s12_death_A1 : bool := Z.ltb zt21_sigma12_cap zt21_calib_A1.
Definition zt21_chk_s12_death_B1 : bool := Z.ltb zt21_sigma12_cap zt21_calib_B1abs.
Definition zt21_chk_s17_tension_A5 : bool := Z.ltb zt21_sigma17_cap5 zt21_calib_A5.
Definition zt21_chk_s17_fit_B5 : bool := Z.leb zt21_calib_B5abs zt21_sigma17_cap5.
Definition zt21_chk_s17_fit_A1 : bool := Z.leb zt21_calib_A1 zt21_sigma17_cap1.
Definition zt21_chk_s17_fit_B1 : bool := Z.leb zt21_calib_B1abs zt21_sigma17_cap1.
Definition zt21_chk_s17_fit_A2 : bool := Z.leb zt21_calib_A2 zt21_sigma17_cap2.
Definition zt21_chk_s17_fit_B2 : bool := Z.leb zt21_calib_B2abs zt21_sigma17_cap2.

Theorem zt21_sigma12_death_A1 : zt21_chk_s12_death_A1 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_sigma12_death_B1 : zt21_chk_s12_death_B1 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_sigma17_tension_A5 : zt21_chk_s17_tension_A5 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_sigma17_fit_B5 : zt21_chk_s17_fit_B5 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_sigma17_fit_A1 : zt21_chk_s17_fit_A1 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_sigma17_fit_B1 : zt21_chk_s17_fit_B1 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_sigma17_fit_A2 : zt21_chk_s17_fit_A2 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_sigma17_fit_B2 : zt21_chk_s17_fit_B2 = true.
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------- *)
(* Section 2. Frozen 40-row census (sigma17 seat, cross-checked against *)
(* the compiled extraction face by that seat; transcribed here from the *)
(* pinned tsv and re-derived in-kernel). Verdict semantics: sigma12     *)
(* breaks every row of both channels (supply dead at sigma 12); sigma17 *)
(* breaks exactly row 5 of the A channel and no row of the B channel.   *)
(* ----------------------------------------------------------------- *)

Definition zt21_rows : list (nat * (Z * Z)) :=
  (1%nat, (22544%Z, 7176%Z)) ::
  (2%nat, (3078046528%Z, 979772640%Z)) ::
  (3%nat, (454517862426880%Z, 144677529057600%Z)) ::
  (4%nat, (3999790894987706368%Z, 1273172984542499040%Z)) ::
  (5%nat, (44230049385590737731772416%Z, 14078861985830828248782720%Z)) ::
  (6%nat, (230743449614622617907786072064%Z, 73447921184485762996861459680%Z)) ::
  (7%nat, (1347172462953838057496096076267520%Z, 428818313352773146987517929596000%Z)) ::
  (8%nat, (68100481825849942917038479960850196070400%Z, 21677056619047600469847519849617811672000%Z)) ::
  (9%nat, (268291249986503741300139391472573324642484224%Z, 85399757247310936434547446993881556250886400%Z)) ::
  (10%nat, (1354133153103621265219656119343503679599270690816%Z, 431033969842111272679713625800004336371600806400%Z)) ::
  (11%nat, (1776717192655809973715531712942507171769967540923531264%Z, 565546647375054955941962293513669761210560446724169600%Z)) ::
  (12%nat, (1130050022478355843389594407333460371479208703173241822248960%Z, 359706094037075538479341958504245342201097233184198048155200%Z)) ::
  (13%nat, (788942622564733438898330472232680201581170162461319466868486963200%Z, 251128236394121622962055360758345650449968128068472562631791040000%Z)) ::
  (14%nat, (110069922310893678941469937990244572398332323518748057182206767713484800%Z, 35036344443039248439608946386559898932830127241407563578345605396984000%Z)) ::
  (15%nat, (1181965522985218301662536739288976383644751764153222479715687163558656737280%Z, 376231311094589454491257550691579082748840388718768054022960059926113688000%Z)) ::
  (16%nat, (282973214779696622016215950187841678662610060256252213156259139196540390987530240%Z, 90073171789586584040128154439634526292285251198587670851563782113431083126544000%Z)) ::
  (17%nat, (9135196534172422325782160320248118607228037573693091257161666807246722302248151416832%Z, 2907823369058982760508610287834447800205543865791839060542143042454658410305905036800%Z)) ::
  (18%nat, (1721813281759225046326104366864833669963917080777214485840375793910051546437923150170685440%Z, 548070189746518023261582301593527922531312614122856441062952478601604421453937755271296000%Z)) ::
  (19%nat, (198704694658268551223364166453171896837668242425695960964203829860947575310886321039336032698368%Z, 63249668740858340766244433286737341213332934478106565182980960778739215992866516997486380339200%Z)) ::
  (20%nat, (93232664665822790411471596328104499563210171013636577034977993606796446907707569624049009266486411264%Z, 29676878878389574560264477825441844590152912980892376452653443318779146931314816868512983024539865600%Z)) ::
  (21%nat, (93582581313212057871980534509144957846781696509716280986806704436404513582388637691942668278298840531992576%Z, 29788260806593865898848505114628722652100360501798926115735278223866946730013574153195184117587843080550400%Z)) ::
  (22%nat, (75505894808549900156006593338967784433898887230128370740484357673971125516626757787233315731589076686521499648%Z, 24034272782714789655893261933494835214358597794218025592815564697690098454432246113337778161565355168942883200%Z)) ::
  (23%nat, (35905368589542602951864756898128302039723069154326279828968719819022665707433922857726401589204140418352100021370880%Z, 11429033789124358542634434098537703815712482078171711397853455522913304179280455352637924979065875962202185750032000%Z)) ::
  (24%nat, (2042817629196149685416497407107087467784953419827786579682891948498387455320049076599762319355136978000110193358143488%Z, 650249047043667501903011677518646171422239149813744956287754460987646925555026933501835616623752037527585629924771200%Z)) ::
  (25%nat, (39244360751755365252131355521311977184648007394141308558501789532992598079067810408961329619526971300701048279398496876888064%Z, 12491868004246872029929818860714750986127110628163495520221535804246755634386345200948156501144509526560801239820272621734400%Z)) ::
  (26%nat, (64324707124777839274476435336909798957053298472693099313971846140456420534864491679720946998395468155934960711728301969253857230848%Z, 20475190203693702913718055307054413324102300543884982421319526870468701576466553772077669446312003407693677798154543082832316620800%Z)) ::
  (27%nat, (696188970746914374073157376089449620919749124109435365931147855249474100420024185478369982505835881001696110751651270480446557958176768%Z, 221603832040860687713750664979277727543376039495371885653433633572282797331099773233654053680607800915457372516499271835954826664204800%Z)) ::
  (28%nat, (758670983817743125181417198741709850696083208870412846864433915625165512364444318136363972739102757955209163857304688766382876080735969607680%Z, 241492474509970308545862407113528100101990379935507386078386828274826317755035988376492893011410538415975343188356908609095475217396939008000%Z)) ::
  (29%nat, (17705604764571744021695858469470633671073716873226743689784831575156004729086948777361723173629388328276102603384805579999601528769502485532435808256%Z, 5635869037426013668030127381245795628882413816842336107027071686243279409050105429490673676350031846539780724695106608992972870874545244535951321600%Z)) ::
  (30%nat, (8865315651628414635736400457566733376549607523619886560237494114390483026530369412273232886086533389716474825867791840293923836375127576676880913268736%Z, 2821917616053218694069052596056833576065890412623759820321882546736176931445587257534093761622365794903793946302842021523459585648001994189924920201600%Z)) ::
  (31%nat, (8591532171427925282196533428706762892766511756009713197014634575674036449236674414998242071403033700905885363906182178376756218246431489859664058962149376%Z, 2734769627631598821117568807818745574357185564657008041060980283272165889750824589636108966220830374086762703455590488456095424042729815183628529994825600%Z)) ::
  (32%nat, (26195995308106949482816677843770427333451688283634290258971193956093934229934646421506192895037006766368490866692578615609531482744822228721058536562539468454625280%Z, 8338444284994637534960319276024321652475312114213849289616907972201088157850354057363598152867944851317269892371232137139089683981030696201913103888011613510880000%Z)) ::
  (33%nat, (1420082619729031959407497245743265351607414289126267755503010260384438349409012869780222176329181523393093004170834352250789618600493314200742354994965807941246831820800%Z, 452026337057527452208468016023084109998383805993371780053562331581631862246719564449135952360744915585527400362952927756574984525236467089108829809572662819871605120000%Z)) ::
  (34%nat, (57037255337609047056804830254977874865808615925691797385929445223401048110294934726129819280430309247318016866611297607712381903833854838501388901250763175102304107888640%Z, 18155522254750142742390463072182798709188830341406333016772160013003887120858285187924515587682443938351863998959128852679804408829693941266911132985362116684235123968000%Z)) ::
  (35%nat, (3305573508740517276452133086396627233378794588225199769436328873037093009195556832086762456136289471758781250817631277441329378109170113233557224887108356420580266891595627888640%Z, 1052196727339347632837383092583243170022326476584760665590736440180268960702706030275171184660768972709981843632135823757889586832081121107780253394929760273830845122819432960000%Z)) ::
  (36%nat, (6645820668835663823884391270585772638187057876326371279811125488013455031904298885484009078906440481325841091860890999469871096359055286786588394071213367119509176968080395505500160%Z, 2115430420694963748159846649712438068162238595320505826094419735768537776492024528757541863730061781061560056193934430426549647921568050498206041505122626209896108465291822472320000%Z)) ::
  (37%nat, (490577132065385454170592702571802067600503664348249579870797910706278286179209489814226883775680679005612453946359634655476425554979186070135933073745363123827668016198334542983987200%Z, 156155551072103289006468847192186864911625400088011112422400195388525515452466353317889832069287198630700217494676425735989959053199834271019225497306052578431120351917596509272576000%Z)) ::
  (38%nat, (29749551099471504844052923064016943761511487113454279488393134980085710771552961255264883676794504290454963160124480483516172614363801802640807376411864115045417583709199152123809600897024000%Z, 9469576224491639341677931855679882324987909261251650095503606847342559832284029001372998724035201155925879783145583608518591067094005350722958145018540737125785899816051815818946490217600000%Z)) ::
  (39%nat, (335432855922123796012218551346637554317219227289409815435909843518827298762527244893556094390078996476044802550284457501029826299490227248386051519176622198427770804020811369729643962168875417600%Z, 106771594190875080232294895218648193254352295788837427611117525713580329809490438372185966080396987138980221885600369770099668192826934726746771647333627907950351396317870025504139547214289280000%Z)) ::
  (40%nat, (106079813722576417341237424978647640493071435024145265123689921159426515217743865781411869954467349560052764956829642854903598595368542817954204678293195547312862406679785600549965294713206185813606400%Z, 33766253432431015230851314498972223753396854406979180209133877784045646073810744880418586111369333637698133997870584327017844643480427770344203353276345672903720878100267140705225319046372246504320000%Z)) ::
  nil.

Definition zt21_row17okA (r : nat * (Z * Z)) : bool :=
  Z.leb (Z.abs (fst (snd r))) (2 ^ Z.of_nat (17 * fst r)).
Definition zt21_row17okB (r : nat * (Z * Z)) : bool :=
  Z.leb (Z.abs (snd (snd r))) (2 ^ Z.of_nat (17 * fst r)).
Definition zt21_row12deadA (r : nat * (Z * Z)) : bool :=
  Z.ltb (2 ^ Z.of_nat (12 * fst r)) (Z.abs (fst (snd r))).
Definition zt21_row12deadB (r : nat * (Z * Z)) : bool :=
  Z.ltb (2 ^ Z.of_nat (12 * fst r)) (Z.abs (snd (snd r))).

Definition zt21_chk_s17A_census : bool :=
  forallb zt21_row17okA (filter (fun r => negb (Nat.eqb (fst r) 5%nat)) zt21_rows).
Definition zt21_chk_s17B_census : bool := forallb zt21_row17okB zt21_rows.
Definition zt21_chk_s12A_census : bool := forallb zt21_row12deadA zt21_rows.
Definition zt21_chk_s12B_census : bool := forallb zt21_row12deadB zt21_rows.
Definition zt21_chk_sl3_pair_A5_false : bool :=
  negb (andb (Z.leb zt21_calib_A5 zt21_sigma17_cap5)
             (Z.leb zt21_calib_B5abs zt21_sigma17_cap5)).

Theorem zt21_sigma17_A_census : zt21_chk_s17A_census = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_sigma17_B_census : zt21_chk_s17B_census = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_sigma12_A_census : zt21_chk_s12A_census = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_sigma12_B_census : zt21_chk_s12B_census = true.
Proof. vm_compute. reflexivity. Qed.

(* SL3 verdict: the pair face at n=5 is false (A conjunct false, B true). *)
Theorem zt21_sl3_pair_A5_false : zt21_chk_sl3_pair_A5_false = true.
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------- *)
(* Section 3. SL1 integer skeleton (Chebyshev-Sylvester scheme,        *)
(* arXiv:2512.02466v2 full text pinned by the SL1 seat). W_200 carries *)
(* the LEG A1 form: over prime powers p^m in (200,400] the BASE prime  *)
(* p is contributed once per member (divisibility W | binom verified). *)
(* ----------------------------------------------------------------- *)

Definition zt21_lnL_121 : Z :=
  10514768575588513054648621420819083891762891880353600.
Definition zt21_lnL_200 : Z :=
  337293588832926264639465766794841407432394382785157234228847021917234018060677390066992000.
Definition zt21_W200 : Z :=
  176902083080740825287283783824739824713056953519957343861154823664116293368777682694.
Definition zt21_binom400_200 : Z :=
  102952500135414432972975880320401986757210925381077648234849059575923332372651958598336595518976492951564048597506774120.

Definition zt21_chk_L121_lt_2pow242 : bool := Z.ltb zt21_lnL_121 (2 ^ 242).
Definition zt21_chk_L121_bitplane : bool :=
  andb (Z.leb (2 ^ 172) zt21_lnL_121) (Z.ltb zt21_lnL_121 (2 ^ 173)).
Definition zt21_chk_L200_le_3pow200 : bool := Z.leb zt21_lnL_200 (3 ^ 200).
Definition zt21_chk_W200_le_binom : bool := Z.leb zt21_W200 zt21_binom400_200.
Definition zt21_chk_W200_div_binom : bool :=
  Z.eqb (Z.modulo zt21_binom400_200 zt21_W200) 0.
Definition zt21_chk_binom_le_4pow200 : bool := Z.leb zt21_binom400_200 (4 ^ 200).

Theorem zt21_L121_lt_2pow242 : zt21_chk_L121_lt_2pow242 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_L121_bitplane : zt21_chk_L121_bitplane = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_L200_le_3pow200 : zt21_chk_L200_le_3pow200 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_W200_le_binom : zt21_chk_W200_le_binom = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_W200_div_binom : zt21_chk_W200_div_binom = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_binom_le_4pow200 : zt21_chk_binom_le_4pow200 = true.
Proof. vm_compute. reflexivity. Qed.

(* Paper constants eq(65): alpha = 4242/5391, beta = 6380/5391. *)
Definition zt21_chk_alpha_lt_1 : bool := zt21_qlt_bool (4242 # 5391) (1 # 1).
Definition zt21_chk_one_lt_beta : bool := zt21_qlt_bool (1 # 1) (6380 # 5391).
Definition zt21_chk_beta_lt_6_5 : bool := zt21_qlt_bool (6380 # 5391) (6 # 5).

Theorem zt21_sl1_alpha_lt_1 : zt21_chk_alpha_lt_1 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_sl1_one_lt_beta : zt21_chk_one_lt_beta = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_sl1_beta_lt_6_5 : zt21_chk_beta_lt_6_5 = true.
Proof. vm_compute. reflexivity. Qed.

(* Printed-decimal band faces (declared written-digit transcription      *)
(* bands from the paper text, eq(34)/eq(43)/eq(101)/eq(102); the ln      *)
(* expressions themselves are transcendental and stay outside the Q      *)
(* face; these rows only certify the printed decimal ordering faces).    *)
Definition zt21_chk_Astar_band : bool := zt21_qlt_bool (92129 # 100000) (1 # 1).
Definition zt21_chk_Bstar_band : bool := zt21_qlt_bool (1 # 1) (11055 # 10000).
Definition zt21_chk_rec_a_band : bool := zt21_qlt_bool (95695 # 100000) (1 # 1).
Definition zt21_chk_rec_b_band : bool := zt21_qlt_bool (1 # 1) (104423 # 100000).
Definition zt21_chk_rec2_impr : bool :=
  zt21_qlt_bool (1043521 # 1000000) (104423 # 100000).

Theorem zt21_sl1_Astar_band_lt_1 : zt21_chk_Astar_band = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_sl1_one_lt_Bstar_band : zt21_chk_Bstar_band = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_sl1_record_a_band_lt_1 : zt21_chk_rec_a_band = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_sl1_one_lt_record_b_band : zt21_chk_rec_b_band = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_sl1_record2_improvement : zt21_chk_rec2_impr = true.
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------- *)
(* Section 4. SL2-L6 swap faces on the frozen window (cage values, the *)
(* row-1 vanishing anchor, the cage failure floor, the carrier identity *)
(* sample, the no-zero-row census and the 40-distinct-anchor census).   *)
(* ----------------------------------------------------------------- *)

Definition zt21_cage1 : Z := zt21_calib_A1 - zt21_calib_B1abs.
Definition zt21_cage2 : Z := zt21_calib_A2 - zt21_calib_B2abs.

Definition zt21_chk_cage1 : bool := Z.eqb zt21_cage1 15368.
Definition zt21_chk_cage2 : bool := Z.eqb zt21_cage2 2098273888.
Definition zt21_chk_xpi1_red : bool := Qeq_bool (22544 # 7176) (2818 # 897).
Definition zt21_chk_cage_floor_pos : bool := zt21_qlt_bool (0 # 1) (1921 # 2818).
Definition zt21_chk_tri_row1 : bool :=
  Z.eqb (zt21_calib_A1 * 2 + (Z.opp zt21_calib_B1abs) * 3)
        (2 * zt21_cage1 + zt21_calib_B1abs * (-1)).

Theorem zt21_sl2l6_cage_n1 : zt21_chk_cage1 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_sl2l6_cage_n2 : zt21_chk_cage2 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_sl2l6_xpi1_reduction : zt21_chk_xpi1_red = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_sl2l6_cage_floor_positive : zt21_chk_cage_floor_pos = true.
Proof. vm_compute. reflexivity. Qed.

(* Carrier identity sample at row 1, (p,q) = (3,2): both sides 23560. *)
Theorem zt21_sl2l6_tri_row1 : zt21_chk_tri_row1 = true.
Proof. vm_compute. reflexivity. Qed.

(* Row-wise vanishing anchors xpi_k = |A k| / |B k| (every |B k| > 0 on
   the frozen window). Two rows share an anchor iff their Z cross
   products coincide, so the 40-distinct-anchor census is carried on Z
   multiplication (positive denominators preserve the equivalence). *)
Fixpoint zt21_pairfree_rows (l : list (nat * (Z * Z))) : bool :=
  match l with
  | nil => true
  | x :: t =>
      andb (forallb (fun y =>
              negb (Z.eqb (fst (snd x) * snd (snd y))
                          (fst (snd y) * snd (snd x)))) t)
           (zt21_pairfree_rows t)
  end.

Definition zt21_chk_xpi_distinct : bool := zt21_pairfree_rows zt21_rows.
Definition zt21_chk_no_zero_row : bool :=
  forallb (fun r => negb (Z.eqb (fst (snd r) - snd (snd r)) 0)) zt21_rows.

Theorem zt21_sl2l6_xpi_distinct : zt21_chk_xpi_distinct = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_sl2l6_no_zero_row : zt21_chk_no_zero_row = true.
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------- *)
(* Section 5. Ticket-4 joint pricing skeleton (exact scaled faces).     *)
(* ----------------------------------------------------------------- *)

Definition zt21_chk_jp_floor : bool := Z.ltb 4389417353357 7103205334137.
Definition zt21_chk_jp_bar : bool := Z.ltb 4389417353357 7103200000000.

Theorem zt21_jp_mu_below_floor : zt21_chk_jp_floor = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_jp_mu_below_jointbar : zt21_chk_jp_bar = true.
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------- *)
(* Section 6. md5 pin registry (transcription pins, hex shape checked   *)
(* in-kernel: exact length and lowercase-hex charset per character).    *)
(* ----------------------------------------------------------------- *)

Definition zt21_hexchars : list Ascii.ascii :=
  "0"%char :: "1"%char :: "2"%char :: "3"%char :: "4"%char :: "5"%char ::
  "6"%char :: "7"%char :: "8"%char :: "9"%char ::
  "a"%char :: "b"%char :: "c"%char :: "d"%char :: "e"%char :: "f"%char :: nil.

Definition zt21_is_hexchar (c : Ascii.ascii) : bool :=
  existsb (fun h => Ascii.eqb c h) zt21_hexchars.

Fixpoint zt21_allhex (s : string) : bool :=
  match s with
  | EmptyString => true
  | String c t => andb (zt21_is_hexchar c) (zt21_allhex t)
  end.

Definition zt21_pin_shape (n : nat) (s : string) : bool :=
  andb (Nat.eqb (String.length s) n) (zt21_allhex s).

(* First-hand re-verified pins (md5 -q this session over the named trees). *)
Definition zt21_pin_fourslots_v : string := "464781d306e0403017e38af485349758".
Definition zt21_pin_calib_v : string := "2a9e5cc48939151549570887519d53ff".
Definition zt21_pin_skeleton_v : string := "3e02c23bf39777dfd85466f0c887b2c9".
Definition zt21_pin_delta_anchor_v : string := "70f6f6808c3ee89774b58d883ad2f1b0".
Definition zt21_pin_design_v : string := "61b35c073850ee8f3229ba3b2aed38a8".
(* Registry-only pins (route-1 bite faces absent on the receiver machine). *)
Definition zt21_pin_hcoef_vo : string := "04b4c6d8cd0ed551".
Definition zt21_pin_hcage_vo : string := "f164abada67e4e6f".
Definition zt21_pin_hesc_vo : string := "46744df484c9bdba".
Definition zt21_pin_hexit_vo : string := "610e45446ecb90d9".

Definition zt21_chk_pins32 : bool :=
  forallb (zt21_pin_shape 32%nat)
    (zt21_pin_fourslots_v :: zt21_pin_calib_v :: zt21_pin_skeleton_v ::
     zt21_pin_delta_anchor_v :: zt21_pin_design_v :: nil).
Definition zt21_chk_pins16 : bool :=
  forallb (zt21_pin_shape 16%nat)
    (zt21_pin_hcoef_vo :: zt21_pin_hcage_vo :: zt21_pin_hesc_vo ::
     zt21_pin_hexit_vo :: nil).

Theorem zt21_pins_shape32 : zt21_chk_pins32 = true.
Proof. vm_compute. reflexivity. Qed.

Theorem zt21_pins_shape16 : zt21_chk_pins16 = true.
Proof. vm_compute. reflexivity. Qed.

(* ----------------------------------------------------------------- *)
(* Section 7. Aggregate green handle for downstream consumers.          *)
(* ----------------------------------------------------------------- *)

Definition zt21_ledger_green : bool :=
  forallb (fun b => b)
    (zt21_chk_s12_death_A1 :: zt21_chk_s12_death_B1 ::
     zt21_chk_s17_tension_A5 :: zt21_chk_s17_fit_B5 ::
     zt21_chk_s17_fit_A1 :: zt21_chk_s17_fit_B1 ::
     zt21_chk_s17_fit_A2 :: zt21_chk_s17_fit_B2 ::
     zt21_chk_s17A_census :: zt21_chk_s17B_census ::
     zt21_chk_s12A_census :: zt21_chk_s12B_census ::
     zt21_chk_sl3_pair_A5_false ::
     zt21_chk_L121_lt_2pow242 :: zt21_chk_L121_bitplane ::
     zt21_chk_L200_le_3pow200 :: zt21_chk_W200_le_binom ::
     zt21_chk_W200_div_binom :: zt21_chk_binom_le_4pow200 ::
     zt21_chk_alpha_lt_1 :: zt21_chk_one_lt_beta ::
     zt21_chk_beta_lt_6_5 :: zt21_chk_Astar_band ::
     zt21_chk_Bstar_band :: zt21_chk_rec_a_band ::
     zt21_chk_rec_b_band :: zt21_chk_rec2_impr ::
     zt21_chk_cage1 :: zt21_chk_cage2 :: zt21_chk_xpi1_red ::
     zt21_chk_cage_floor_pos :: zt21_chk_tri_row1 ::
     zt21_chk_xpi_distinct :: zt21_chk_no_zero_row ::
     zt21_chk_jp_floor :: zt21_chk_jp_bar ::
     zt21_chk_pins32 :: zt21_chk_pins16 :: nil).

Theorem zt21_ledger_green_closed : zt21_ledger_green = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions zt21_ledger_green_closed.
Print Assumptions zt21_sigma17_A_census.
Print Assumptions zt21_sigma17_B_census.
Print Assumptions zt21_sigma12_A_census.
Print Assumptions zt21_sigma12_B_census.
Print Assumptions zt21_sl3_pair_A5_false.
Print Assumptions zt21_L121_lt_2pow242.
Print Assumptions zt21_sl1_beta_lt_6_5.
Print Assumptions zt21_sl2l6_xpi_distinct.
Print Assumptions zt21_sl2l6_no_zero_row.
Print Assumptions zt21_jp_mu_below_floor.
Print Assumptions zt21_pins_shape32.
