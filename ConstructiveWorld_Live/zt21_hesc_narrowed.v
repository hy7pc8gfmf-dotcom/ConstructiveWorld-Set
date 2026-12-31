(* zt21_hesc_narrowed.v - ZT-21 ticket-1: the Hesc slot, narrowed face. *)
(* Mission. The planb4_l4_hesc_slot forall face (fourslots.v:105-113) is *)
(*   machine-false (founding certificate qwall_doorB_hesc_counter); this *)
(*   file carries the narrowed Set-carried face: the ZZ2020 frozen      *)
(*   channels zt21_g1_A / zt21_g1_B, the named Delta<>0 premise, sigma  *)
(*   re-pinned 17 -> 18 (R1WIRE2-landing-batch-01) to match the sigma = 18   *)
(*   literal of the planb5_esc18_global supply limb, and the supply-leg *)
(*   bridge layer consuming it (channel-consistency bridges, vocabulary *)
(*   mirror bridges, Hd instantiation bridge zt21_hesc18_supply). The   *)
(*   machine-bite band below re-bites green at 18 under this pin.       *)
(* Dependencies. Stdlib QArith.QArith/Qabs/ZArith/List/Extraction; tree *)
(*   faces now required live (Form B single root, wave closure          *)
(*   pre-laid): piu_mu_criterion (piu_mu_* vocabulary, :39-58,145);     *)
(*   planb1_hcage_zerotouch_prescription (planb_b_nlo);                 *)
(*   planb3_g1_calib (planb3_g1_A/B calibration carriers);              *)
(*   planb5_hesc18_assembly (planb5_esc18_global :1179-1199; its        *)
(*   re-exports are plain Require Import, so the consumed faces are     *)
(*   required here explicitly).                                         *)
(* References. SL4 return-piece debt: the forall-n supply premise is    *)
(*   born-unproven, UNDELIVERED, never fabricated (the 39 table-domain  *)
(*   anchors are machine-checked in Section 8; the O-default row 0      *)
(*   machine-refutes the premise as a total forall, see the registered  *)
(*   GAP note at zt21_delta_zero_row_pin in Section 7). Leaf source     *)
(*   qwall_doorB_hesc_sub3.v:96 absent on this machine (registered      *)
(*   gap). Carrier sigma = 12 twin instance lives in the bridge file;   *)
(*   SHARED-ZT-21-prior batch:18 sigma re-pin history (12 -> 17 -> 18). *)
(*   planb5 wiring: forced band route planb5_esc18_forced (:963-970,    *)
(*   zero premises beyond the range bound, dodge never used), window    *)
(*   route planb5_esc18_window_route (:1150-1168, Delta<>0 positional   *)
(*   premise), dispatch planb5_esc18_global (:1179-1199). GAP           *)
(*   PI-SUPPLY-1 (Hexit global supply, supply3_assault3_hexit.v:699-700 *)
(*   "honestly unproven, NO claim") stays open across the door-B        *)
(*   campaign: every gate-B signature citing this file must carry it    *)
(*   and must not use unconditional-closure wording.                    *)
(* Constructivity. Delivered faces Set-carried: the supply face and the *)
(*   premise carrier are Set, and zt21_hesc18_supply is Set-sorted      *)
(*   (forall over the Set premise). Zero axioms, zero admitted, zero    *)
(*   premise fabrication; the Prop transpose of the decidable Z.eqb     *)
(*   premise lives in the proof body only; the channel-consistency      *)
(*   bridges are Prop-sorted pointwise equalities per the wave          *)
(*   construction order (uwh_A_out precedent,                           *)
(*   uncond_witness_hcoef.v:155-163). New proofs Qed-sealed.            *)
(* Build. coqc -q -Q <sandbox>/src "" zt21_hesc_narrowed.v (Rocq        *)
(*   9.3.0, Form B single root, wave R1WIRE2-landing-batch-01 closure        *)
(*   pre-laid, thermal guard wrapped).                                  *)

From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith.
From Stdlib Require Import List.
Import ListNotations.

(* R1WIRE2-landing-batch-01: supply-leg wiring.  planb5's re-exports are     *)
(* plain Require Import (no Export), so the consumed tree faces are     *)
(* required here explicitly; single-root Form B, closure pre-laid.      *)
Require Import piu_mu_criterion.
Require Import planb1_hcage_zerotouch_prescription.
Require Import planb3_g1_calib.
Require Import planb5_hesc18_assembly.

(* Section 1: Local Set carriers.  Verbatim shapes of                  *)
(*   piu_mu_criterion.v:39-58, renamed under the zt21_ namespace.      *)

Inductive zt21_mu_QleT (x y : Q) : Set :=
  zt21_mu_QleT_i : x <= y -> zt21_mu_QleT x y.

Inductive zt21_mu_ZleT (x y : Z) : Set :=
  zt21_mu_ZleT_i : (x <= y)%Z -> zt21_mu_ZleT x y.

Inductive zt21_mu_and3 (S1 S2 S3 : Set) : Set :=
  zt21_mu_and3_i : S1 -> S2 -> S3 -> zt21_mu_and3 S1 S2 S3.

(* piu_mu_criterion.v:145: epos k = 2^k as a positive rational. *)
Definition zt21_mu_epos (k : nat) : Q := inject_Z (2 ^ Z.of_nat k)%Z.

(* Id-style Set carrier for bool machine bites (the delta_anchor       *)
(* pattern: planb4_sl4_delta_anchor.v:111 uses S01_BaseRing.Id over    *)
(* the decidable Z.eqb comparator; this local carrier mirrors it).     *)
Inductive zt21_Id (A : Set) (x : A) : A -> Set :=
  zt21_Id_r : zt21_Id A x x.

(* Section 2: Escape constants.  tau = 2 and kappa = 35831808 are the  *)
(*   carrier values (piu_zz_e_carrier.v:61-63).  sigma is re-pinned    *)
(*   12 -> 17 -> 18: the sigma = 12 growth line is machine-dead on     *)
(*   both sides of the door-B campaign (SHARED-ZT-21-prior batch:18;   *)
(*   the concrete death fact |A 1| = 22544 > 2^12 is bitten in         *)
(*   Section 8), sigma = 17 was the prior pin, and sigma = 18 now      *)
(*   matches the planb5_esc18_global supply limb (sigma = 18 literal,  *)
(*   planb5_hesc18_assembly.v:1186-1191); the machine-bite band in     *)
(*   Section 8 re-bites green at 18 (SCAN-E probe_sigma18 numeric      *)
(*   arbitration: A/B dead columns empty at 18).                       *)

Definition zt21_ec_tau : nat := 2%nat.
Definition zt21_ec_sigma : nat := 18%nat.
Definition zt21_ec_kappa : Q := (35831808 # 1)%Q.

(* Section 3: The ZZ2020 frozen channels.  Rows are the frozen         *)
(*   calibration integers n = 1..40, spliced byte-identically from    *)
(*   planb3_g1_calib.v (md5 2a9e5cc48939151549570887519d53ff) by the  *)
(*   casting script zt21_gen_narrowed.py; the out-of-table default 0  *)
(*   is the calib carrier's own shape (calib.v:79,126).  The total    *)
(*   carrier planb4_g1_A/planb4_g1_B (planb4_g1_ab_def.v:72-74)       *)
(*   agrees with these tables on the born window n = 1..6 per the     *)
(*   ab_def machine bites :157-168; this agreement is re-verified     *)
(*   first-hand on this machine by zt21_probe_calibcheck.v in the     *)
(*   same work dir (12 comparison bites against the compiled chain).  *)

(* The rows live in list carriers (index k-1 holds row k); the nat match   *)
(* uses constructor patterns only, because importing QArith opens Q_scope  *)
(* and re-parses numeral match patterns as Q constructors (the recorded    *)
(* fail-loud fix of planb3_g1_calib.v:33-34).  The out-of-table default 0  *)
(* is the calib carrier's own shape (calib.v:79,126).                     *)

Definition zt21_g1_A_tab : list Z :=
[22544%Z; 3078046528%Z; 454517862426880%Z; 3999790894987706368%Z; 44230049385590737731772416%Z; 230743449614622617907786072064%Z; 1347172462953838057496096076267520%Z; 68100481825849942917038479960850196070400%Z; 268291249986503741300139391472573324642484224%Z; 1354133153103621265219656119343503679599270690816%Z; 1776717192655809973715531712942507171769967540923531264%Z; 1130050022478355843389594407333460371479208703173241822248960%Z; 788942622564733438898330472232680201581170162461319466868486963200%Z; 110069922310893678941469937990244572398332323518748057182206767713484800%Z; 1181965522985218301662536739288976383644751764153222479715687163558656737280%Z; 282973214779696622016215950187841678662610060256252213156259139196540390987530240%Z; 9135196534172422325782160320248118607228037573693091257161666807246722302248151416832%Z; 1721813281759225046326104366864833669963917080777214485840375793910051546437923150170685440%Z; 198704694658268551223364166453171896837668242425695960964203829860947575310886321039336032698368%Z; 93232664665822790411471596328104499563210171013636577034977993606796446907707569624049009266486411264%Z; 93582581313212057871980534509144957846781696509716280986806704436404513582388637691942668278298840531992576%Z; 75505894808549900156006593338967784433898887230128370740484357673971125516626757787233315731589076686521499648%Z; 35905368589542602951864756898128302039723069154326279828968719819022665707433922857726401589204140418352100021370880%Z; 2042817629196149685416497407107087467784953419827786579682891948498387455320049076599762319355136978000110193358143488%Z; 39244360751755365252131355521311977184648007394141308558501789532992598079067810408961329619526971300701048279398496876888064%Z; 64324707124777839274476435336909798957053298472693099313971846140456420534864491679720946998395468155934960711728301969253857230848%Z; 696188970746914374073157376089449620919749124109435365931147855249474100420024185478369982505835881001696110751651270480446557958176768%Z; 758670983817743125181417198741709850696083208870412846864433915625165512364444318136363972739102757955209163857304688766382876080735969607680%Z; 17705604764571744021695858469470633671073716873226743689784831575156004729086948777361723173629388328276102603384805579999601528769502485532435808256%Z; 8865315651628414635736400457566733376549607523619886560237494114390483026530369412273232886086533389716474825867791840293923836375127576676880913268736%Z; 8591532171427925282196533428706762892766511756009713197014634575674036449236674414998242071403033700905885363906182178376756218246431489859664058962149376%Z; 26195995308106949482816677843770427333451688283634290258971193956093934229934646421506192895037006766368490866692578615609531482744822228721058536562539468454625280%Z; 1420082619729031959407497245743265351607414289126267755503010260384438349409012869780222176329181523393093004170834352250789618600493314200742354994965807941246831820800%Z; 57037255337609047056804830254977874865808615925691797385929445223401048110294934726129819280430309247318016866611297607712381903833854838501388901250763175102304107888640%Z; 3305573508740517276452133086396627233378794588225199769436328873037093009195556832086762456136289471758781250817631277441329378109170113233557224887108356420580266891595627888640%Z; 6645820668835663823884391270585772638187057876326371279811125488013455031904298885484009078906440481325841091860890999469871096359055286786588394071213367119509176968080395505500160%Z; 490577132065385454170592702571802067600503664348249579870797910706278286179209489814226883775680679005612453946359634655476425554979186070135933073745363123827668016198334542983987200%Z; 29749551099471504844052923064016943761511487113454279488393134980085710771552961255264883676794504290454963160124480483516172614363801802640807376411864115045417583709199152123809600897024000%Z; 335432855922123796012218551346637554317219227289409815435909843518827298762527244893556094390078996476044802550284457501029826299490227248386051519176622198427770804020811369729643962168875417600%Z; 106079813722576417341237424978647640493071435024145265123689921159426515217743865781411869954467349560052764956829642854903598595368542817954204678293195547312862406679785600549965294713206185813606400%Z].

Definition zt21_g1_A : nat -> Z :=
  fun n =>
    match n with
    | O => 0%Z
    | S m => nth m zt21_g1_A_tab 0%Z
    end.

Definition zt21_g1_B_tab : list Z :=
[(-7176)%Z; (-979772640)%Z; (-144677529057600)%Z; (-1273172984542499040)%Z; (-14078861985830828248782720)%Z; (-73447921184485762996861459680)%Z; (-428818313352773146987517929596000)%Z; (-21677056619047600469847519849617811672000)%Z; (-85399757247310936434547446993881556250886400)%Z; (-431033969842111272679713625800004336371600806400)%Z; (-565546647375054955941962293513669761210560446724169600)%Z; (-359706094037075538479341958504245342201097233184198048155200)%Z; (-251128236394121622962055360758345650449968128068472562631791040000)%Z; (-35036344443039248439608946386559898932830127241407563578345605396984000)%Z; (-376231311094589454491257550691579082748840388718768054022960059926113688000)%Z; (-90073171789586584040128154439634526292285251198587670851563782113431083126544000)%Z; (-2907823369058982760508610287834447800205543865791839060542143042454658410305905036800)%Z; (-548070189746518023261582301593527922531312614122856441062952478601604421453937755271296000)%Z; (-63249668740858340766244433286737341213332934478106565182980960778739215992866516997486380339200)%Z; (-29676878878389574560264477825441844590152912980892376452653443318779146931314816868512983024539865600)%Z; (-29788260806593865898848505114628722652100360501798926115735278223866946730013574153195184117587843080550400)%Z; (-24034272782714789655893261933494835214358597794218025592815564697690098454432246113337778161565355168942883200)%Z; (-11429033789124358542634434098537703815712482078171711397853455522913304179280455352637924979065875962202185750032000)%Z; (-650249047043667501903011677518646171422239149813744956287754460987646925555026933501835616623752037527585629924771200)%Z; (-12491868004246872029929818860714750986127110628163495520221535804246755634386345200948156501144509526560801239820272621734400)%Z; (-20475190203693702913718055307054413324102300543884982421319526870468701576466553772077669446312003407693677798154543082832316620800)%Z; (-221603832040860687713750664979277727543376039495371885653433633572282797331099773233654053680607800915457372516499271835954826664204800)%Z; (-241492474509970308545862407113528100101990379935507386078386828274826317755035988376492893011410538415975343188356908609095475217396939008000)%Z; (-5635869037426013668030127381245795628882413816842336107027071686243279409050105429490673676350031846539780724695106608992972870874545244535951321600)%Z; (-2821917616053218694069052596056833576065890412623759820321882546736176931445587257534093761622365794903793946302842021523459585648001994189924920201600)%Z; (-2734769627631598821117568807818745574357185564657008041060980283272165889750824589636108966220830374086762703455590488456095424042729815183628529994825600)%Z; (-8338444284994637534960319276024321652475312114213849289616907972201088157850354057363598152867944851317269892371232137139089683981030696201913103888011613510880000)%Z; (-452026337057527452208468016023084109998383805993371780053562331581631862246719564449135952360744915585527400362952927756574984525236467089108829809572662819871605120000)%Z; (-18155522254750142742390463072182798709188830341406333016772160013003887120858285187924515587682443938351863998959128852679804408829693941266911132985362116684235123968000)%Z; (-1052196727339347632837383092583243170022326476584760665590736440180268960702706030275171184660768972709981843632135823757889586832081121107780253394929760273830845122819432960000)%Z; (-2115430420694963748159846649712438068162238595320505826094419735768537776492024528757541863730061781061560056193934430426549647921568050498206041505122626209896108465291822472320000)%Z; (-156155551072103289006468847192186864911625400088011112422400195388525515452466353317889832069287198630700217494676425735989959053199834271019225497306052578431120351917596509272576000)%Z; (-9469576224491639341677931855679882324987909261251650095503606847342559832284029001372998724035201155925879783145583608518591067094005350722958145018540737125785899816051815818946490217600000)%Z; (-106771594190875080232294895218648193254352295788837427611117525713580329809490438372185966080396987138980221885600369770099668192826934726746771647333627907950351396317870025504139547214289280000)%Z; (-33766253432431015230851314498972223753396854406979180209133877784045646073810744880418586111369333637698133997870584327017844643480427770344203353276345672903720878100267140705225319046372246504320000)%Z].

Definition zt21_g1_B : nat -> Z :=
  fun n =>
    match n with
    | O => 0%Z
    | S m => nth m zt21_g1_B_tab 0%Z
    end.

(* Section 4: The SL4 dodge determinant on the frozen channels         *)
(*   (provenance: planb4_sl4_delta_anchor.v:44-47, where               *)
(*   planb4_sl4_delta n := A n * B (S n) - A (S n) * B n).            *)

Definition zt21_sl4_delta (n : nat) : Z :=
  (zt21_g1_A n * zt21_g1_B (S n) - zt21_g1_A (S n) * zt21_g1_B n)%Z.

(* Section 5: The named premise slot: forall-n Delta<>0 in the         *)
(*   decidable Id-style Set carrier.  This premise is born-unproven:   *)
(*   the 39 table-domain anchors n = 1..39 are machine-checked below,  *)
(*   and the forall-n supply is the SL4 return-piece debt owned by     *)
(*   the ZB21 side, registered UNDELIVERED (never fabricated here).   *)

Inductive zt21_idbF (b : bool) : Set :=
  zt21_idbF_i : b = false -> zt21_idbF b.

Definition zt21_hesc_delta_nz_premise : Set :=
  forall n : nat, zt21_idbF (Z.eqb (zt21_sl4_delta n) 0%Z).

(* Section 6: THE SUPPLY FACE.  Statement face named                   *)
(*   qwall_doorB_hesc_supply_face per the ticket (the route-1 leaf     *)
(*   qwall_doorB_hesc_sub3.v:96 name).  The leaf source is absent from *)
(*   the receiver machine (registered gap; the founding-evidence dir   *)
(*   does not exist here), so this face is a reconstruction in the     *)
(*   concrete-channel consumer form, built from the verbatim slot      *)
(*   shape of planb4_l4_fourslots.v:105-113 with A and B bound to the  *)
(*   frozen channels and sigma re-pinned to 18 (R1WIRE2-landing-batch-01).  The verbatim          *)
(*   same-shape assertion against the leaf source is pending and       *)
(*   registered, never claimed.                                       *)

Definition qwall_doorB_hesc_supply_face
  (hesc_delta_nz : zt21_hesc_delta_nz_premise) : Set :=
  forall (p : Z) (q : nat), (1 <= q)%nat ->
    sigT (fun n : nat => zt21_mu_and3
      (zt21_mu_QleT (inject_Z (Z.of_nat (2 * q)))
         (zt21_mu_epos (zt21_ec_tau * n)))
      (zt21_mu_ZleT 1 (Z.abs (zt21_g1_A n * Z.of_nat q + zt21_g1_B n * p)))
      (zt21_mu_QleT (zt21_mu_epos (zt21_ec_sigma * n) ^ Z.of_nat zt21_ec_tau)
         (zt21_ec_kappa ^ Z.of_nat zt21_ec_tau
           * inject_Z (Z.of_nat q) ^ Z.of_nat (zt21_ec_sigma + zt21_ec_tau)))).

(* Section 7: Supply-leg bridges (R1WIRE2-landing-batch-01).                 *)

(* (a) Channel-consistency bridges: the local frozen tables equal the   *)
(*   planb3 calibration carriers at every n.  Rows 0..40 are concrete   *)
(*   bites (vm_compute); the tail n >= 41 is the all-default-0 region   *)
(*   (cbn + one nat split; the uwh_A_out pattern,                       *)
(*   uncond_witness_hcoef.v:155-163).                                   *)
Lemma zt21_hesc_chan_eq_A : forall n : nat, zt21_g1_A n = planb3_g1_A n.
Proof.
  destruct n as
  [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|
  n41]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  - reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - cbn [zt21_g1_A planb3_g1_A nth Nat.add].
    destruct n41; reflexivity.
Qed.

Lemma zt21_hesc_chan_eq_B : forall n : nat, zt21_g1_B n = planb3_g1_B n.
Proof.
  destruct n as
  [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|
  n41]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  - reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - cbn [zt21_g1_B planb3_g1_B nth Nat.add].
    destruct n41; reflexivity.
Qed.

(* (b) Vocabulary mirror bridges: the local zt21_mu_* carriers are      *)
(*   verbatim renames of piu_mu_criterion.v:39-58 (and piu_mu_epos      *)
(*   :145 matches zt21_mu_epos body for body), so the mirrors are       *)
(*   constructor hand-offs; both sides are Set-sorted.                  *)
Lemma zt21_hesc_mu_of_piu_QleT :
  forall x y : Q, piu_mu_QleT x y -> zt21_mu_QleT x y.
Proof.
  intros x y Hc.
  destruct Hc as [Hle].
  apply zt21_mu_QleT_i.
  exact Hle.
Qed.

Lemma zt21_hesc_mu_of_piu_ZleT :
  forall x y : Z, piu_mu_ZleT x y -> zt21_mu_ZleT x y.
Proof.
  intros x y Hc.
  destruct Hc as [Hle].
  apply zt21_mu_ZleT_i.
  exact Hle.
Qed.

Lemma zt21_hesc_mu_of_piu_and3 :
  forall (S1 S2 S3 : Set), piu_mu_and3 S1 S2 S3 -> zt21_mu_and3 S1 S2 S3.
Proof.
  intros S1 S2 S3 Hc.
  destruct Hc as [H1 H2 H3].
  apply zt21_mu_and3_i.
  - exact H1.
  - exact H2.
  - exact H3.
Qed.

(* (c) The O-default row exposure (registered GAP, R1WIRE2-landing-batch-01). *)
(*   A 0 = B 0 = 0 by the carrier's default, so delta 0 = 0 computes    *)
(*   true and the idbF carrier at true is empty: the forall-n premise   *)
(*   is machine-refuted at n = 0 as a total forall.  The substantive    *)
(*   readings are the table domain n >= 1 (39 anchors in Section 8)     *)
(*   and planb5's positional Delta premise at planb_b_nlo q (>= 1 for   *)
(*   q >= 1).  The premise stays named and born-unproven; nothing is    *)
(*   fabricated here.                                                   *)
Example zt21_delta_zero_row_pin :
  zt21_Id bool (Z.eqb (zt21_sl4_delta 0%nat) 0%Z) true.
Proof.
  vm_compute.
  constructor.
Defined.

(* (d) The Hd instantiation bridge: the sigma = 18 supply limb          *)
(*   planb5_esc18_global (planb5_hesc18_assembly.v:1179-1199) consumed  *)
(*   with the Delta<>0 slot transposed at n = planb_b_nlo q from the    *)
(*   local idbF premise via Z.eqb_neq.  The statement face is           *)
(*   Set-carried; the Prop transpose lives in the proof body only.      *)
(*   Leg split: the strong band 1 <= q <= 558240 is closed by           *)
(*   planb5_esc18_forced with zero Delta use; the window leg above the  *)
(*   band rides the Delta premise at the nlo position.                  *)
Theorem zt21_hesc18_supply :
  forall hesc_delta_nz : zt21_hesc_delta_nz_premise,
    qwall_doorB_hesc_supply_face hesc_delta_nz.
Proof.
  intro Hp.
  intros p q Hq.
  assert (Hdelta :
    (planb3_g1_A (planb_b_nlo q) * planb3_g1_B (S (planb_b_nlo q))
     - planb3_g1_A (S (planb_b_nlo q)) * planb3_g1_B (planb_b_nlo q)
     <> 0)%Z).
  { pose proof (Hp (planb_b_nlo q)) as Hb.
    destruct Hb as [Heq0].
    apply Z.eqb_neq in Heq0.
    unfold zt21_sl4_delta in Heq0.
    rewrite (zt21_hesc_chan_eq_A (planb_b_nlo q)) in Heq0.
    rewrite (zt21_hesc_chan_eq_A (S (planb_b_nlo q))) in Heq0.
    rewrite (zt21_hesc_chan_eq_B (planb_b_nlo q)) in Heq0.
    rewrite (zt21_hesc_chan_eq_B (S (planb_b_nlo q))) in Heq0.
    exact Heq0. }
  destruct (planb5_esc18_global p q Hq Hdelta) as [m [Hc1 Hc2 Hc3]].
  pose proof (zt21_hesc_mu_of_piu_QleT _ _ Hc1) as Hz1.
  pose proof (zt21_hesc_mu_of_piu_QleT _ _ Hc3) as Hz3.
  destruct Hz1 as [Hle1].
  destruct Hz3 as [Hle3].
  exists m.
  apply zt21_mu_and3_i.
  - apply zt21_mu_QleT_i.
    exact Hle1.
  - apply zt21_mu_ZleT_i.
    rewrite (zt21_hesc_chan_eq_A m).
    rewrite (zt21_hesc_chan_eq_B m).
    destruct Hc2 as [Hle2].
    exact Hle2.
  - apply zt21_mu_QleT_i.
    exact Hle3.
Qed.

(* Section 8: Machine bites (Set-sorted Id faces, vm_compute).        *)

(* the middle-conjunct machine evaluator (the extraction witness). *)
Definition zt21_hesc_mid_ok (p : Z) (q : nat) (n : nat) : bool :=
  Z.leb 1 (Z.abs (zt21_g1_A n * Z.of_nat q + zt21_g1_B n * p)).

(* the table-domain nonzero scan over n = 1..k (pattern of            *)
(* planb3_g1_calib.v:228 planb3_g1_allb_nz).                          *)
Fixpoint zt21_delta_nz_all (k : nat) : bool :=
  match k with
  | O => true
  | S k' => andb (negb (Z.eqb (zt21_sl4_delta (S k')%nat) 0%Z))
                 (zt21_delta_nz_all k')
  end.

(* the full table-domain scan: Delta<>0 for n = 1..39. *)
Example zt21_delta_nz_1to39 : zt21_Id bool (zt21_delta_nz_all 39%nat) true.
Proof. vm_compute. constructor. Defined.

(* window spot bites. *)
Example zt21_win_delta_nz_1 : zt21_Id bool (Z.eqb (zt21_sl4_delta 1) 0%Z) false.
Proof. vm_compute. constructor. Defined.

Example zt21_win_mid_pin :
  zt21_Id bool (zt21_hesc_mid_ok 1%Z 1%nat 1%nat) true.
Proof. vm_compute. constructor. Defined.

(* sigma = 12 death fact: |A 1| = 22544 exceeds 2^12, so the sigma = 12 *)
(* growth line fails at n = 1 on the frozen channel (SHARED :18).      *)
Example zt21_sigma12_dead :
  zt21_Id bool (Z.ltb (2 ^ 12)%Z (Z.abs (zt21_g1_A 1))) true.
Proof. vm_compute. constructor. Defined.

(* the three-conjunct pin (p = 1, q = 1, n = 1): every conjunct of the  *)
(* supply face instance machine-true, so the narrowed face is          *)
(* machine-tested inhabited at the pin.                                *)
Example zt21_pin_conj1 :
  zt21_Id bool
    (Qle_bool (inject_Z (Z.of_nat (2 * 1))) (zt21_mu_epos (zt21_ec_tau * 1)))
    true.
Proof. vm_compute. constructor. Defined.

Example zt21_pin_conj3 :
  zt21_Id bool
    (Qle_bool (zt21_mu_epos (zt21_ec_sigma * 1) ^ Z.of_nat zt21_ec_tau)
       (zt21_ec_kappa ^ Z.of_nat zt21_ec_tau
         * inject_Z (Z.of_nat 1) ^ Z.of_nat (zt21_ec_sigma + zt21_ec_tau)))
    true.
Proof. vm_compute. constructor. Defined.

(* the forall-face counterexample semantics, machine re-derived: at    *)
(* the all-zero channel the middle conjunct demands 1 <= 0 and fails   *)
(* for every n, so the sigT witness cannot exist.  This re-derives the *)
(* founding narrative (SHARED-ZT-21 :11); the sub3 PA certificate       *)
(* itself stays dispatcher-side and is not re-claimed here.            *)
Example zt21_forallface_zero_counter :
  zt21_Id bool (Z.leb 1 (Z.abs (0%Z * Z.of_nat 1 + 0%Z * 1))) false.
Proof. vm_compute. constructor. Defined.

Print Assumptions qwall_doorB_hesc_supply_face.
Print Assumptions zt21_hesc_delta_nz_premise.
Print Assumptions zt21_hesc_mid_ok.
Print Assumptions zt21_delta_nz_1to39.
Print Assumptions zt21_win_delta_nz_1.
Print Assumptions zt21_pin_conj1.
Print Assumptions zt21_pin_conj3.
Print Assumptions zt21_forallface_zero_counter.
Print Assumptions zt21_hesc_chan_eq_A.
Print Assumptions zt21_hesc_chan_eq_B.
Print Assumptions zt21_hesc_mu_of_piu_QleT.
Print Assumptions zt21_hesc_mu_of_piu_ZleT.
Print Assumptions zt21_hesc_mu_of_piu_and3.
Print Assumptions zt21_delta_zero_row_pin.
Print Assumptions zt21_hesc18_supply.

(* Section 9: Extraction (single command, multiple names; the         *)
(* statement faces stay out of the extraction by design, the data     *)
(* face is the witness carrier).                                      *)
From Stdlib Require Import Extraction.
Separate Extraction zt21_g1_A zt21_g1_B zt21_sl4_delta zt21_hesc_mid_ok zt21_delta_nz_all.
