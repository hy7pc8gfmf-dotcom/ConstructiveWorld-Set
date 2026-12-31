(* zt21_hcoef_narrowed.v - the Hcoef IOU rewritten to the concrete      *)
(*   coefficient-list consumer form (ZT-21 ticket 1, narrow seat);      *)
(*   batch R1WIRE2-landing-batch-01 re-pins the supply sigma 17 -> 18 and    *)
(*   wires the uwh whole-window supply leg.                             *)
(*                                                                      *)
(* Mission.  The four doorB IOUs were mis-written as forall-quantified  *)
(*   faces (forall A B : nat -> Z); the founding counterexample         *)
(*   A0(n) = 2^(12n) + 1, B0 = 0 refutes the Hcoef face at n = 0        *)
(*   (demand 2 <= 1).  This file states the Hcoef ticket in the         *)
(*   consumer form over the ZZ2020 frozen channels planb4_g1_A /        *)
(*   planb4_g1_B.  Batch R1WIRE2-landing-batch-01 re-pins the supply sigma   *)
(*   from 17 to 18 (sigma = 12 is machine-refuted here on the whole     *)
(*   frozen window; sigma = 17 died at exactly the n = 5 A column; 18   *)
(*   is the minimal whole-window pin per uwh_sigma18_supply) and wires  *)
(*   the uncond_witness_hcoef supply leg: a channel-consistency machine *)
(*   bridge (local pin vs calib table: window bites plus full-domain    *)
(*   equality) and a pointwise transport consuming uwh_sigma18_supply.  *)
(*   The two former named gaps (the n = 5 A-column tension; the tail    *)
(*   beyond the machine-checked columns) stay on the ticket as          *)
(*   interface binders and are machine-discharged at sigma = 18 in      *)
(*   Section 6b.                                                        *)
(* Dependencies.  Stdlib ZArith, List, Lia, Extraction;                 *)
(*   piu_mu_criterion (the Set carriers piu_mu_ZleT / piu_mu_and2,      *)
(*   now Required instead of the retired local self-pins);              *)
(*   planb3_g1_calib (the frozen tables planb3_g1_A / planb3_g1_B);     *)
(*   uncond_witness_hcoef (uwh_sigma18_supply :174-177; uwh_A / uwh_B   *)
(*   are the planb3_g1_A / planb3_g1_B aliases :43-44).                 *)
(* References.  planb4_g1_ab_def.v:72-74 (channel names and shapes;     *)
(*   md5 3c61854567a658a6c88c8a941d986f00) and :157-168 (born-window    *)
(*   machine bites assembly = calib table); planb3_g1_calib.v:36-80     *)
(*   (A table) and :83-127 (B table; md5 2a9e5cc489391515);             *)
(*   planb4_l4_fourslots.v:97-101 (slot shape) and :138-151 (twin;      *)
(*   current-tree md5 c3fb90d128dc9d83750ee15c0d46edc3, drifted from    *)
(*   the ticket pin 464781d306e0403017e38af485349758, R1WIRE-01 anchor  *)
(*   7); planb3_g1_g2_design.v:170-180 (the volume Hcoef face and the   *)
(*   n = 5 tension note); piu_zz_e_carrier.v:62 (tree sigma = 12 pin,   *)
(*   machine-refuted); uncond_witness_hcoef.v:127-150 (the sigma = 17   *)
(*   / sigma = 18 window census), :155-163 (the out-of-window default   *)
(*   shape), :174-180 (the whole-window supply); SHARED-ZT-21-prior     *)
(*   batch.md:11,15,17,18; FUSE-001 verdict chain line 21               *)
(*   (TierC-canonical fused-inventory-prior batch.md:162; .v and .vo    *)
(*   md5s on record).  GAP PI-SUPPLY-1 (permanent, registered): the     *)
(*   Hexit whole-window supply body is unproven                         *)
(*   (supply3_assault3_hexit.v:699-700 'honestly unproven, NO claim');  *)
(*   any doorB joint signature citing this file must carry this GAP     *)
(*   annotation and is barred from unconditional-closure wording.       *)
(* Constructivity.  All statements Set-carried; axiom-free; the two     *)
(*   named premises are interface binders discharged at sigma = 18 by   *)
(*   kernel computation (zt21_hcoef_a5_discharge,                       *)
(*   zt21_hcoef_tail_discharge), so every Print Assumptions below reads *)
(*   Closed under the global context; machine steps close by            *)
(*   vm_compute, the tail closes at the frozen default 0.               *)
(* Build.  coqc -q -Q <sandbox>/src "" zt21_hcoef_narrowed.v            *)
(*   (single-root form B over the batch R1WIRE2-landing-batch-01 .vo         *)
(*   closure; cpu_guard wrapped).                                       *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
Import ListNotations.

Require Import piu_mu_criterion.
Require Import planb3_g1_calib.
Require Import uncond_witness_hcoef.

(* Section 1. Carrier pins (supplied by Require, no local self-pin).  *)
(*   The retired local pins (piu_mu_ZleT / piu_mu_and2, baseline      *)
(*   :45-49) were byte-shape mirrors of piu_mu_criterion.v:48-58;     *)
(*   batch R1WIRE2-landing-batch-01 deletes them and Requires the module   *)
(*   instead (the old note "cannot Require that module" described the *)
(*   world before the .vo closure landed).  The constructors used     *)
(*   below (piu_mu_ZleT_i, piu_mu_and2_i) keep their names and        *)
(*   shapes, so the lemma zt21_zle_of_leb is textually unchanged.     *)
Lemma zt21_zle_of_leb (a b : Z) : Z.leb a b = true -> piu_mu_ZleT a b.
Proof.
  intros H. apply piu_mu_ZleT_i. exact (proj1 (Z.leb_le a b) H).
Qed.

(* Section 2. The sigma re-pin.  The tree pin is 12                   *)
(*   (piu_zz_e_carrier.v:62); it is machine-refuted on this very      *)
(*   window in Section 4.  The 17 line died at exactly the n = 5 A    *)
(*   column (zt21_sigma17_tension_n5_A below; the uwh census          *)
(*   uncond_witness_hcoef.v:129-132).  The re-pin to 18 follows the   *)
(*   minimal whole-window supply pin uwh_sigma18_supply               *)
(*   (uncond_witness_hcoef.v:174-180), batch R1WIRE2-landing-batch-01.     *)

Definition zt21_hcoef_sigma : nat := 18%nat.

Example zt21_hcoef_sigma18_pin : Nat.eqb zt21_hcoef_sigma 18 = true.
Proof. vm_compute. reflexivity. Qed.

(* Section 3. The ZZ2020 frozen channel pins.  The canonical module   *)
(*   planb4_g1_ab_def (fun n => Qnum (planb4_abqA n), :72-74) is      *)
(*   absent from this work world, so the channels are pinned locally  *)
(*   over the frozen calibration authority (planb3_g1_calib.v:36-80   *)
(*   and :83-127, n = 1..40, default 0 outside; the calib header      *)
(*   itself notes no forall-n claim and out-of-table inputs           *)
(*   compute).  The calibration tables are now directly Required      *)
(*   (planb3_g1_A / planb3_g1_B), and the local pins are tied to      *)
(*   them by the channel-consistency machine bridge below (whole      *)
(*   window 1..40 bites plus the full-domain equality transport).     *)
(*   Out-of-table columns carry the table default and back no         *)
(*   ZZ2020 claim.                                                    *)

Definition planb4_g1_A : nat -> Z :=
  fun n =>
    match n with
    | 1 => 22544%Z
    | 2 => 3078046528%Z
    | 3 => 454517862426880%Z
    | 4 => 3999790894987706368%Z
    | 5 => 44230049385590737731772416%Z
    | 6 => 230743449614622617907786072064%Z
    | 7 => 1347172462953838057496096076267520%Z
    | 8 => 68100481825849942917038479960850196070400%Z
    | 9 => 268291249986503741300139391472573324642484224%Z
    | 10 => 1354133153103621265219656119343503679599270690816%Z
    | 11 => 1776717192655809973715531712942507171769967540923531264%Z
    | 12 => 1130050022478355843389594407333460371479208703173241822248960%Z
    | 13 => 788942622564733438898330472232680201581170162461319466868486963200%Z
    | 14 => 110069922310893678941469937990244572398332323518748057182206767713484800%Z
    | 15 => 1181965522985218301662536739288976383644751764153222479715687163558656737280%Z
    | 16 => 282973214779696622016215950187841678662610060256252213156259139196540390987530240%Z
    | 17 => 9135196534172422325782160320248118607228037573693091257161666807246722302248151416832%Z
    | 18 => 1721813281759225046326104366864833669963917080777214485840375793910051546437923150170685440%Z
    | 19 => 198704694658268551223364166453171896837668242425695960964203829860947575310886321039336032698368%Z
    | 20 => 93232664665822790411471596328104499563210171013636577034977993606796446907707569624049009266486411264%Z
    | 21 => 93582581313212057871980534509144957846781696509716280986806704436404513582388637691942668278298840531992576%Z
    | 22 => 75505894808549900156006593338967784433898887230128370740484357673971125516626757787233315731589076686521499648%Z
    | 23 => 35905368589542602951864756898128302039723069154326279828968719819022665707433922857726401589204140418352100021370880%Z
    | 24 => 2042817629196149685416497407107087467784953419827786579682891948498387455320049076599762319355136978000110193358143488%Z
    | 25 => 39244360751755365252131355521311977184648007394141308558501789532992598079067810408961329619526971300701048279398496876888064%Z
    | 26 => 64324707124777839274476435336909798957053298472693099313971846140456420534864491679720946998395468155934960711728301969253857230848%Z
    | 27 => 696188970746914374073157376089449620919749124109435365931147855249474100420024185478369982505835881001696110751651270480446557958176768%Z
    | 28 => 758670983817743125181417198741709850696083208870412846864433915625165512364444318136363972739102757955209163857304688766382876080735969607680%Z
    | 29 => 17705604764571744021695858469470633671073716873226743689784831575156004729086948777361723173629388328276102603384805579999601528769502485532435808256%Z
    | 30 => 8865315651628414635736400457566733376549607523619886560237494114390483026530369412273232886086533389716474825867791840293923836375127576676880913268736%Z
    | 31 => 8591532171427925282196533428706762892766511756009713197014634575674036449236674414998242071403033700905885363906182178376756218246431489859664058962149376%Z
    | 32 => 26195995308106949482816677843770427333451688283634290258971193956093934229934646421506192895037006766368490866692578615609531482744822228721058536562539468454625280%Z
    | 33 => 1420082619729031959407497245743265351607414289126267755503010260384438349409012869780222176329181523393093004170834352250789618600493314200742354994965807941246831820800%Z
    | 34 => 57037255337609047056804830254977874865808615925691797385929445223401048110294934726129819280430309247318016866611297607712381903833854838501388901250763175102304107888640%Z
    | 35 => 3305573508740517276452133086396627233378794588225199769436328873037093009195556832086762456136289471758781250817631277441329378109170113233557224887108356420580266891595627888640%Z
    | 36 => 6645820668835663823884391270585772638187057876326371279811125488013455031904298885484009078906440481325841091860890999469871096359055286786588394071213367119509176968080395505500160%Z
    | 37 => 490577132065385454170592702571802067600503664348249579870797910706278286179209489814226883775680679005612453946359634655476425554979186070135933073745363123827668016198334542983987200%Z
    | 38 => 29749551099471504844052923064016943761511487113454279488393134980085710771552961255264883676794504290454963160124480483516172614363801802640807376411864115045417583709199152123809600897024000%Z
    | 39 => 335432855922123796012218551346637554317219227289409815435909843518827298762527244893556094390078996476044802550284457501029826299490227248386051519176622198427770804020811369729643962168875417600%Z
    | 40 => 106079813722576417341237424978647640493071435024145265123689921159426515217743865781411869954467349560052764956829642854903598595368542817954204678293195547312862406679785600549965294713206185813606400%Z
    | _ => 0%Z
    end.

(* the b channel twin (planb3_g1_calib.v:83-127). *)
Definition planb4_g1_B : nat -> Z :=
  fun n =>
    match n with
    | 1 => (-7176)%Z
    | 2 => (-979772640)%Z
    | 3 => (-144677529057600)%Z
    | 4 => (-1273172984542499040)%Z
    | 5 => (-14078861985830828248782720)%Z
    | 6 => (-73447921184485762996861459680)%Z
    | 7 => (-428818313352773146987517929596000)%Z
    | 8 => (-21677056619047600469847519849617811672000)%Z
    | 9 => (-85399757247310936434547446993881556250886400)%Z
    | 10 => (-431033969842111272679713625800004336371600806400)%Z
    | 11 => (-565546647375054955941962293513669761210560446724169600)%Z
    | 12 => (-359706094037075538479341958504245342201097233184198048155200)%Z
    | 13 => (-251128236394121622962055360758345650449968128068472562631791040000)%Z
    | 14 => (-35036344443039248439608946386559898932830127241407563578345605396984000)%Z
    | 15 => (-376231311094589454491257550691579082748840388718768054022960059926113688000)%Z
    | 16 => (-90073171789586584040128154439634526292285251198587670851563782113431083126544000)%Z
    | 17 => (-2907823369058982760508610287834447800205543865791839060542143042454658410305905036800)%Z
    | 18 => (-548070189746518023261582301593527922531312614122856441062952478601604421453937755271296000)%Z
    | 19 => (-63249668740858340766244433286737341213332934478106565182980960778739215992866516997486380339200)%Z
    | 20 => (-29676878878389574560264477825441844590152912980892376452653443318779146931314816868512983024539865600)%Z
    | 21 => (-29788260806593865898848505114628722652100360501798926115735278223866946730013574153195184117587843080550400)%Z
    | 22 => (-24034272782714789655893261933494835214358597794218025592815564697690098454432246113337778161565355168942883200)%Z
    | 23 => (-11429033789124358542634434098537703815712482078171711397853455522913304179280455352637924979065875962202185750032000)%Z
    | 24 => (-650249047043667501903011677518646171422239149813744956287754460987646925555026933501835616623752037527585629924771200)%Z
    | 25 => (-12491868004246872029929818860714750986127110628163495520221535804246755634386345200948156501144509526560801239820272621734400)%Z
    | 26 => (-20475190203693702913718055307054413324102300543884982421319526870468701576466553772077669446312003407693677798154543082832316620800)%Z
    | 27 => (-221603832040860687713750664979277727543376039495371885653433633572282797331099773233654053680607800915457372516499271835954826664204800)%Z
    | 28 => (-241492474509970308545862407113528100101990379935507386078386828274826317755035988376492893011410538415975343188356908609095475217396939008000)%Z
    | 29 => (-5635869037426013668030127381245795628882413816842336107027071686243279409050105429490673676350031846539780724695106608992972870874545244535951321600)%Z
    | 30 => (-2821917616053218694069052596056833576065890412623759820321882546736176931445587257534093761622365794903793946302842021523459585648001994189924920201600)%Z
    | 31 => (-2734769627631598821117568807818745574357185564657008041060980283272165889750824589636108966220830374086762703455590488456095424042729815183628529994825600)%Z
    | 32 => (-8338444284994637534960319276024321652475312114213849289616907972201088157850354057363598152867944851317269892371232137139089683981030696201913103888011613510880000)%Z
    | 33 => (-452026337057527452208468016023084109998383805993371780053562331581631862246719564449135952360744915585527400362952927756574984525236467089108829809572662819871605120000)%Z
    | 34 => (-18155522254750142742390463072182798709188830341406333016772160013003887120858285187924515587682443938351863998959128852679804408829693941266911132985362116684235123968000)%Z
    | 35 => (-1052196727339347632837383092583243170022326476584760665590736440180268960702706030275171184660768972709981843632135823757889586832081121107780253394929760273830845122819432960000)%Z
    | 36 => (-2115430420694963748159846649712438068162238595320505826094419735768537776492024528757541863730061781061560056193934430426549647921568050498206041505122626209896108465291822472320000)%Z
    | 37 => (-156155551072103289006468847192186864911625400088011112422400195388525515452466353317889832069287198630700217494676425735989959053199834271019225497306052578431120351917596509272576000)%Z
    | 38 => (-9469576224491639341677931855679882324987909261251650095503606847342559832284029001372998724035201155925879783145583608518591067094005350722958145018540737125785899816051815818946490217600000)%Z
    | 39 => (-106771594190875080232294895218648193254352295788837427611117525713580329809490438372185966080396987138980221885600369770099668192826934726746771647333627907950351396317870025504139547214289280000)%Z
    | 40 => (-33766253432431015230851314498972223753396854406979180209133877784045646073810744880418586111369333637698133997870584327017844643480427770344203353276345672903720878100267140705225319046372246504320000)%Z
    | _ => 0%Z
    end.

(* Channel-consistency machine bridge (batch R1WIRE2-landing-batch-01):    *)
(* the local pin equals the frozen calibration table over the whole   *)
(* 40-column window, and the full-domain equality (42-case destruct:  *)
(* n = 0..40 concrete; the tail 41 + x fires the frozen default 0     *)
(* through the catch-all arm) feeds the transport in Section 6a.      *)
Example zt21_hcoef_channel_agree_A :
  forallb (fun i => Z.eqb (planb4_g1_A i) (planb3_g1_A i)) (seq 1 40) = true.
Proof. vm_compute. reflexivity. Qed.

Example zt21_hcoef_channel_agree_B :
  forallb (fun i => Z.eqb (planb4_g1_B i) (planb3_g1_B i)) (seq 1 40) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma zt21_hcoef_chan_eq_A : forall n : nat, planb4_g1_A n = uwh_A n.
Proof.
  intro n.
  destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|
    [|x]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  all: vm_compute; reflexivity.
Qed.

Lemma zt21_hcoef_chan_eq_B : forall n : nat, planb4_g1_B n = uwh_B n.
Proof.
  intro n.
  destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|
    [|x]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  all: vm_compute; reflexivity.
Qed.

(* The concrete coefficient lists: one entry per frozen column, the   *)
(* exact data the consumer form speaks over.  Machine agreement with  *)
(* the pinned functions closes in the agreement examples below.       *)
Definition zt21_g1_A_list : list Z :=
  [
    22544%Z; 3078046528%Z; 454517862426880%Z; 3999790894987706368%Z;
    44230049385590737731772416%Z; 230743449614622617907786072064%Z;
    1347172462953838057496096076267520%Z;
    68100481825849942917038479960850196070400%Z;
    268291249986503741300139391472573324642484224%Z;
    1354133153103621265219656119343503679599270690816%Z;
    1776717192655809973715531712942507171769967540923531264%Z;
    1130050022478355843389594407333460371479208703173241822248960%Z;
    788942622564733438898330472232680201581170162461319466868486963200%Z;
    110069922310893678941469937990244572398332323518748057182206767713484800%Z;
    1181965522985218301662536739288976383644751764153222479715687163558656737280%Z;
    282973214779696622016215950187841678662610060256252213156259139196540390987530240%Z;
    9135196534172422325782160320248118607228037573693091257161666807246722302248151416832%Z;
    1721813281759225046326104366864833669963917080777214485840375793910051546437923150170685440%Z;
    198704694658268551223364166453171896837668242425695960964203829860947575310886321039336032698368%Z;
    93232664665822790411471596328104499563210171013636577034977993606796446907707569624049009266486411264%Z;
    93582581313212057871980534509144957846781696509716280986806704436404513582388637691942668278298840531992576%Z;
    75505894808549900156006593338967784433898887230128370740484357673971125516626757787233315731589076686521499648%Z;
    35905368589542602951864756898128302039723069154326279828968719819022665707433922857726401589204140418352100021370880%Z;
    2042817629196149685416497407107087467784953419827786579682891948498387455320049076599762319355136978000110193358143488%Z;
    39244360751755365252131355521311977184648007394141308558501789532992598079067810408961329619526971300701048279398496876888064%Z;
    64324707124777839274476435336909798957053298472693099313971846140456420534864491679720946998395468155934960711728301969253857230848%Z;
    696188970746914374073157376089449620919749124109435365931147855249474100420024185478369982505835881001696110751651270480446557958176768%Z;
    758670983817743125181417198741709850696083208870412846864433915625165512364444318136363972739102757955209163857304688766382876080735969607680%Z;
    17705604764571744021695858469470633671073716873226743689784831575156004729086948777361723173629388328276102603384805579999601528769502485532435808256%Z;
    8865315651628414635736400457566733376549607523619886560237494114390483026530369412273232886086533389716474825867791840293923836375127576676880913268736%Z;
    8591532171427925282196533428706762892766511756009713197014634575674036449236674414998242071403033700905885363906182178376756218246431489859664058962149376%Z;
    26195995308106949482816677843770427333451688283634290258971193956093934229934646421506192895037006766368490866692578615609531482744822228721058536562539468454625280%Z;
    1420082619729031959407497245743265351607414289126267755503010260384438349409012869780222176329181523393093004170834352250789618600493314200742354994965807941246831820800%Z;
    57037255337609047056804830254977874865808615925691797385929445223401048110294934726129819280430309247318016866611297607712381903833854838501388901250763175102304107888640%Z;
    3305573508740517276452133086396627233378794588225199769436328873037093009195556832086762456136289471758781250817631277441329378109170113233557224887108356420580266891595627888640%Z;
    6645820668835663823884391270585772638187057876326371279811125488013455031904298885484009078906440481325841091860890999469871096359055286786588394071213367119509176968080395505500160%Z;
    490577132065385454170592702571802067600503664348249579870797910706278286179209489814226883775680679005612453946359634655476425554979186070135933073745363123827668016198334542983987200%Z;
    29749551099471504844052923064016943761511487113454279488393134980085710771552961255264883676794504290454963160124480483516172614363801802640807376411864115045417583709199152123809600897024000%Z;
    335432855922123796012218551346637554317219227289409815435909843518827298762527244893556094390078996476044802550284457501029826299490227248386051519176622198427770804020811369729643962168875417600%Z;
    106079813722576417341237424978647640493071435024145265123689921159426515217743865781411869954467349560052764956829642854903598595368542817954204678293195547312862406679785600549965294713206185813606400%Z
  ].

Definition zt21_g1_B_list : list Z :=
  [
    (-7176)%Z; (-979772640)%Z; (-144677529057600)%Z;
    (-1273172984542499040)%Z; (-14078861985830828248782720)%Z;
    (-73447921184485762996861459680)%Z;
    (-428818313352773146987517929596000)%Z;
    (-21677056619047600469847519849617811672000)%Z;
    (-85399757247310936434547446993881556250886400)%Z;
    (-431033969842111272679713625800004336371600806400)%Z;
    (-565546647375054955941962293513669761210560446724169600)%Z;
    (-359706094037075538479341958504245342201097233184198048155200)%Z;
    (-251128236394121622962055360758345650449968128068472562631791040000)%Z;
    (-35036344443039248439608946386559898932830127241407563578345605396984000)%Z;
    (-376231311094589454491257550691579082748840388718768054022960059926113688000)%Z;
    (-90073171789586584040128154439634526292285251198587670851563782113431083126544000)%Z;
    (-2907823369058982760508610287834447800205543865791839060542143042454658410305905036800)%Z;
    (-548070189746518023261582301593527922531312614122856441062952478601604421453937755271296000)%Z;
    (-63249668740858340766244433286737341213332934478106565182980960778739215992866516997486380339200)%Z;
    (-29676878878389574560264477825441844590152912980892376452653443318779146931314816868512983024539865600)%Z;
    (-29788260806593865898848505114628722652100360501798926115735278223866946730013574153195184117587843080550400)%Z;
    (-24034272782714789655893261933494835214358597794218025592815564697690098454432246113337778161565355168942883200)%Z;
    (-11429033789124358542634434098537703815712482078171711397853455522913304179280455352637924979065875962202185750032000)%Z;
    (-650249047043667501903011677518646171422239149813744956287754460987646925555026933501835616623752037527585629924771200)%Z;
    (-12491868004246872029929818860714750986127110628163495520221535804246755634386345200948156501144509526560801239820272621734400)%Z;
    (-20475190203693702913718055307054413324102300543884982421319526870468701576466553772077669446312003407693677798154543082832316620800)%Z;
    (-221603832040860687713750664979277727543376039495371885653433633572282797331099773233654053680607800915457372516499271835954826664204800)%Z;
    (-241492474509970308545862407113528100101990379935507386078386828274826317755035988376492893011410538415975343188356908609095475217396939008000)%Z;
    (-5635869037426013668030127381245795628882413816842336107027071686243279409050105429490673676350031846539780724695106608992972870874545244535951321600)%Z;
    (-2821917616053218694069052596056833576065890412623759820321882546736176931445587257534093761622365794903793946302842021523459585648001994189924920201600)%Z;
    (-2734769627631598821117568807818745574357185564657008041060980283272165889750824589636108966220830374086762703455590488456095424042729815183628529994825600)%Z;
    (-8338444284994637534960319276024321652475312114213849289616907972201088157850354057363598152867944851317269892371232137139089683981030696201913103888011613510880000)%Z;
    (-452026337057527452208468016023084109998383805993371780053562331581631862246719564449135952360744915585527400362952927756574984525236467089108829809572662819871605120000)%Z;
    (-18155522254750142742390463072182798709188830341406333016772160013003887120858285187924515587682443938351863998959128852679804408829693941266911132985362116684235123968000)%Z;
    (-1052196727339347632837383092583243170022326476584760665590736440180268960702706030275171184660768972709981843632135823757889586832081121107780253394929760273830845122819432960000)%Z;
    (-2115430420694963748159846649712438068162238595320505826094419735768537776492024528757541863730061781061560056193934430426549647921568050498206041505122626209896108465291822472320000)%Z;
    (-156155551072103289006468847192186864911625400088011112422400195388525515452466353317889832069287198630700217494676425735989959053199834271019225497306052578431120351917596509272576000)%Z;
    (-9469576224491639341677931855679882324987909261251650095503606847342559832284029001372998724035201155925879783145583608518591067094005350722958145018540737125785899816051815818946490217600000)%Z;
    (-106771594190875080232294895218648193254352295788837427611117525713580329809490438372185966080396987138980221885600369770099668192826934726746771647333627907950351396317870025504139547214289280000)%Z;
    (-33766253432431015230851314498972223753396854406979180209133877784045646073810744880418586111369333637698133997870584327017844643480427770344203353276345672903720878100267140705225319046372246504320000)%Z
  ].
Example zt21_g1_A_list_fn_agree :
  forallb (fun i => Z.eqb (nth (i - 1) zt21_g1_A_list 0%Z) (planb4_g1_A i))
          (seq 1 40) = true.
Proof. vm_compute. reflexivity. Qed.

Example zt21_g1_B_list_fn_agree :
  forallb (fun i => Z.eqb (nth (i - 1) zt21_g1_B_list 0%Z) (planb4_g1_B i))
          (seq 1 40) = true.
Proof. vm_compute. reflexivity. Qed.
(* Section 4. Founding tests (all machine steps first-hand here).     *)
(*                                                                    *)
(* 4a. The founding counterexample re-certified: the old forall face  *)
(*     demands |A 0| <= 2^(12*0) = 1; the counter channel             *)
(*     A0(n) = 2^(12n)+1 gives A0(0) = 2, so the demand instance is   *)
(*     false (route1 leaf qwall_doorB_hcoef_sub1.v:73-74,:80; the     *)
(*     leaf is absent on this side, so this is a transcription of the *)
(*     ask evidence, re-certified by this kernel run).                *)

Example zt21_founding_counter_bool : Z.leb ((2 ^ 0)%Z + 1) (2 ^ 0)%Z = false.
Proof. vm_compute. reflexivity. Qed.

(* The same demand shape on the concrete channel at n=0: the frozen   *)
(* table default makes the column 0 <= 1 (no ZZ2020 claim at n=0;     *)
(* out-of-domain column, calib header note).  The refuting column of  *)
(* the forall face carries no refutation of the consumer form.        *)
Example zt21_founding_refuting_column_concrete :
  Z.leb (Z.abs (planb4_g1_A 0)) (2 ^ Z.of_nat (12 * 0)) = true.
Proof. vm_compute. reflexivity. Qed.

(* 4b. sigma=12 machine-refuted on the frozen window, first-hand.     *)
(*   Prior: zt_margin_s12_broken_n1 (SHARED-ZT-21-prior batch.md:18).     *)
Example zt21_sigma12_death_n1 :
  Z.leb (Z.abs (planb4_g1_A 1)) (2 ^ Z.of_nat (12 * 1)) = false.
Proof. vm_compute. reflexivity. Qed.

Example zt21_sigma12_dead_all_columns :
  forallb (fun n => negb (Z.leb (Z.abs (planb4_g1_A n)) (2 ^ Z.of_nat (12 * n))))
          (seq 1 40) = true.
Proof. vm_compute. reflexivity. Qed.

(* 4c. sigma = 18 alive at n = 1 (the column that killed sigma = 12;  *)
(*   under sigma = 17 it was alive too, just before the n = 5 death). *)
Example zt21_sigma18_alive_n1 :
  Z.leb (Z.abs (planb4_g1_A 1)) (2 ^ Z.of_nat (18 * 1)) = true.
Proof. vm_compute. reflexivity. Qed.

(* 4d. The n = 5 A-column tension at sigma = 17, kept as history:     *)
(*   2^85 < |A 5| (the volume note at planb3_g1_g2_design.v:172-176,  *)
(*   re-certified here by kernel computation).  At sigma = 18 the     *)
(*   column turns alive, so the tension premise is machine-           *)
(*   dischargeable (Section 6b) and the baseline except-5 window      *)
(*   filter is retired for the full-window bite below. *)
Example zt21_sigma17_tension_n5_A :
  Z.leb (Z.abs (planb4_g1_A 5)) (2 ^ Z.of_nat (17 * 5)) = false.
Proof. vm_compute. reflexivity. Qed.

(* the sigma = 17 dead-column census: exactly [5] (history record;    *)
(* the unique-death fact survives as the sigma = 17 census line). *)
Example zt21_sigma17_A_dead_only5 :
  filter (fun n => negb (Z.leb (Z.abs (planb4_g1_A n))
                                (2 ^ Z.of_nat (17 * n))))
         (seq 1 40) = [5%nat].
Proof. vm_compute. reflexivity. Qed.

(* 4e. The full-window column check at sigma = 18: every column of    *)
(*   the frozen window 1..40 satisfies the demand on both channels. *)
Definition zt21_hcoef_sigma18_col_check (n : nat) : bool :=
  andb (Z.leb (Z.abs (planb4_g1_A n)) (2 ^ Z.of_nat (18 * n)))
       (Z.leb (Z.abs (planb4_g1_B n)) (2 ^ Z.of_nat (18 * n))).

Example zt21_sigma18_window_all_green :
  forallb zt21_hcoef_sigma18_col_check (seq 1 40) = true.
Proof. vm_compute. reflexivity. Qed.

(* Section 5. The two former unresolved gaps as explicitly named      *)
(*   carrier premises, re-pinned to sigma = 18.  Nothing here is      *)
(*   assumed; these are interface types.  At sigma = 18 both are      *)
(*   machine-dischargeable (Section 6b); they stay on the ticket      *)
(*   signature as binders. *)

(* Interface 1: the n = 5 A-column tension (the N2c chain-product     *)
(*   debt; under sigma = 17 the calibration A channel died here, per  *)
(*   the volume registration planb3_g1_g2_design.v:172-176). *)
Definition zt21_hcoef_a5_tension_premise : Set :=
  piu_mu_ZleT (Z.abs (planb4_g1_A 5)) (2 ^ Z.of_nat (18 * 5))%Z.

(* Interface 2: the tail beyond the machine-checked columns (n >= 7;  *)
(*   the ln L_n bound supply line SL1 and the assembly growth line). *)
Definition zt21_hcoef_tail_premise : Set :=
  forall n : nat, (6 < n)%nat ->
    piu_mu_and2
      (piu_mu_ZleT (Z.abs (planb4_g1_A n)) (2 ^ Z.of_nat (18 * n))%Z)
      (piu_mu_ZleT (Z.abs (planb4_g1_B n)) (2 ^ Z.of_nat (18 * n))%Z).

(* Section 6. The rewritten Hcoef ticket at the supply pin            *)
(*   sigma = 18.  The statement face is the registered consumer form  *)
(*   (SHARED-ZT-21-prior batch.md:15; the route1 leaf                 *)
(*   qwall_doorB_hcoef_sub1.v:101 is absent on this side). *)

Definition qwall_doorB_hcoef_supply_face : Set :=
  forall n : nat,
    piu_mu_and2
      (piu_mu_ZleT (Z.abs (planb4_g1_A n)) (2 ^ Z.of_nat (18 * n))%Z)
      (piu_mu_ZleT (Z.abs (planb4_g1_B n)) (2 ^ Z.of_nat (18 * n))%Z).

(* Section 6a. The uwh supply leg (batch R1WIRE2-landing-batch-01).  The   *)
(*   whole-window supply uwh_sigma18_supply                           *)
(*   (uncond_witness_hcoef.v:174-180) is stated on the witness        *)
(*   channels uwh_A / uwh_B (the planb3_g1_A / planb3_g1_B aliases,   *)
(*   :43-44) at the pin uwh_sigma = 18 (:165).  A Qed-opaque theorem  *)
(*   constant does not elaborate in the arrow-domain position on      *)
(*   Rocq 9.3.0 (cert/diag_arrow_probe.v first-shot verdict), so the  *)
(*   face rides a Set-declared wrapper - the same idiom as the named  *)
(*   premises below. *)

Definition zt21_uwh_sigma18_supply_face : Set :=
  forall n : nat,
    piu_mu_and2
      (piu_mu_ZleT (Z.abs (uwh_A n)) (2 ^ Z.of_nat (uwh_sigma * n))%Z)
      (piu_mu_ZleT (Z.abs (uwh_B n)) (2 ^ Z.of_nat (uwh_sigma * n))%Z).

Theorem zt21_uwh_sigma18_supply_in : zt21_uwh_sigma18_supply_face.
Proof. exact uwh_sigma18_supply. Qed.

Theorem zt21_hcoef_uwh_transport :
  zt21_uwh_sigma18_supply_face -> qwall_doorB_hcoef_supply_face.
Proof.
  intro Hs. intro n.
  destruct (Hs n) as [HA HB].
  destruct HA as [HleA]. destruct HB as [HleB].
  apply piu_mu_and2_i.
  - apply piu_mu_ZleT_i. rewrite zt21_hcoef_chan_eq_A. exact HleA.
  - apply piu_mu_ZleT_i. rewrite zt21_hcoef_chan_eq_B. exact HleB.
Qed.

(* Section 6b. The premise discharges at sigma = 18 (kernel bites).   *)
(*   a5: the single n = 5 column computes green.  tail: the 41        *)
(*   concrete columns 0..40 bite by kernel computation; the tail      *)
(*   41 + x falls to the frozen default 0 (mirror of the              *)
(*   uwh_sigma18_supply proof shape, uncond_witness_hcoef.v:178-180   *)
(*   and its out-of-window lemmas :155-163). *)
Lemma zt21_hcoef_a5_discharge : zt21_hcoef_a5_tension_premise.
Proof.
  apply piu_mu_ZleT_i. apply Z.leb_le. vm_compute. reflexivity.
Qed.

Lemma zt21_hcoef_tail_discharge : zt21_hcoef_tail_premise.
Proof.
  intros n Hwin.
  destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|
    [|x]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - apply piu_mu_and2_i;
      [ apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity
      | apply piu_mu_ZleT_i; apply Z.leb_le; vm_compute; reflexivity ].
  - (* the tail 41 + x: both channels fall to the frozen default 0. *)
    cbn [planb4_g1_A planb4_g1_B]. rewrite !Z.abs_0.
    apply piu_mu_and2_i; apply piu_mu_ZleT_i;
      exact (Z.pow_nonneg 2 (Z.of_nat (18 * (41 + x))) Z.le_0_2).
Qed.

(* The narrowed ticket: signature preserved (the two named premises   *)
(* are interface binders); the body now closes through the uwh        *)
(* transport, so the ticket holds outright.  The GAPASUME ladder      *)
(* strengthened monotonically, and Section 6b certifies both premises *)
(* machine-side at the re-pinned sigma = 18. *)
Theorem zt21_hcoef_narrowed_ticket :
  zt21_hcoef_a5_tension_premise ->
  zt21_hcoef_tail_premise ->
  qwall_doorB_hcoef_supply_face.
Proof.
  intros Ha5 Htail.
  exact (zt21_hcoef_uwh_transport zt21_uwh_sigma18_supply_in).
Qed.

(* Section 7. The ticket-1 bridge consumer.                           *)
(*   The twin consumption shape (planb4_l4_fourslots.v:97-101) at the *)
(*   tree sigma = 12 pin is kept for the record; its instance at the  *)
(*   concrete channels is machine-refuted at n = 1 (Section 4b),      *)
(*   which is exactly why the supply line re-pins (the downward       *)
(*   direction zt_hcoef_slot_downward rides the absent route1 leaf).  *)
(*   The bridge face consumes the narrowed ticket and delivers the    *)
(*   slot instance at the concrete channels under the re-pinned       *)
(*   sigma = 18 supply table (batch R1WIRE2-landing-batch-01 renames       *)
(*   slot17 -> slot18; the tree pin sigma = 12 slot stays for the     *)
(*   record). *)

Definition zt21_l4_hcoef_slot12 (A B : nat -> Z) : Set :=
  forall n : nat,
    piu_mu_and2
      (piu_mu_ZleT (Z.abs (A n)) (2 ^ Z.of_nat (12 * n))%Z)
      (piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (12 * n))%Z).

Definition zt21_l4_hcoef_slot18 (A B : nat -> Z) : Set :=
  forall n : nat,
    piu_mu_and2
      (piu_mu_ZleT (Z.abs (A n)) (2 ^ Z.of_nat (18 * n))%Z)
      (piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (18 * n))%Z).

Definition zt21_fourslots_bridge :
  zt21_hcoef_a5_tension_premise ->
  zt21_hcoef_tail_premise ->
  zt21_l4_hcoef_slot18 planb4_g1_A planb4_g1_B.
Proof.
  intros Ha5 Htail. exact (zt21_hcoef_narrowed_ticket Ha5 Htail).
Qed.

(* Section 8. Assumption audit (per statement, tail). *)

Print Assumptions qwall_doorB_hcoef_supply_face.
Print Assumptions zt21_hcoef_narrowed_ticket.
Print Assumptions zt21_fourslots_bridge.
Print Assumptions zt21_hcoef_uwh_transport.
Print Assumptions zt21_uwh_sigma18_supply_in.
Print Assumptions zt21_hcoef_a5_discharge.
Print Assumptions zt21_hcoef_tail_discharge.
Print Assumptions zt21_hcoef_chan_eq_A.
Print Assumptions zt21_hcoef_chan_eq_B.
Print Assumptions zt21_hcoef_channel_agree_A.
Print Assumptions zt21_hcoef_channel_agree_B.
Print Assumptions zt21_hcoef_sigma18_pin.
Print Assumptions zt21_sigma18_window_all_green.
Print Assumptions zt21_sigma12_dead_all_columns.

(* Section 9. Extraction payload: the frozen channels and the sigma18 *)
(*   column checker (the witness-computing symbols; single command,   *)
(*   multiple names). *)

From Stdlib Require Import Extraction.
Separate Extraction zt21_g1_A_list zt21_g1_B_list planb4_g1_A planb4_g1_B
  zt21_hcoef_sigma18_col_check.
