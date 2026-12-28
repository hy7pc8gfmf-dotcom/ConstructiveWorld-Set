(* Mission. hya_limb2_nonzero module (Zeng-side pi-normality formalization batch).
   Dependencies. the standard library.
   References. pi-normality formalization packs (batch SETCI-RSI-MINT2-PI-ZENG);
     provenance: pi-red32-010 pack directory.
   Constructivity. scan-clean: admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* hya_limb2_nonzero.v - linform nonzero on the frozen band (red32-010       *)
(* calibration pack, requested piece 3).                                     *)
(*                                                                           *)
(* Target: the linform <> 0 theorem. Named structure: the k(n) strict        *)
(* monotonicity lemma (QArith comparison chain), the unique-intersection    *)
(* exclusion (two-point battery checks plus monotone arm inequalities), and *)
(* the unconditional goal linform(n) <> 0 for all n on the stated domain.   *)
(*                                                                           *)
(* paths-not-contents source calibration (read-only path references):        *)
(*   ConstructiveWorld_Live/planb3_g1_calib.v:33-129  the frozen A/B rows   *)
(*     (verbatim text extraction by work/gen_limb2nz_piece.py); its :11-12  *)
(*     header note documents the QArith pattern-numeral re-scoping hazard,  *)
(*     reproduced here by work/probe/probe1.v (rc=1); pattern numerals in   *)
(*     this file carry explicit %nat scope tags, row VALUES verbatim %Z.    *)
(*   red32-001 pack hya_hesc_linform.v:77-83  the linform literal shape and  *)
(*     the linform_nzb checker shape (restated here, zero dependencies).    *)
(*   ConstructiveWorld_Live/piu_zz_e_carrier.v:659  the limb-2 consumer     *)
(*     face A n * Z.of_nat q + B n * p (linformF below matches it).         *)
(*   red32-010 pack work/limb2nz_battery.py  the calibration battery; three  *)
(*     runs: rc=0 x3, stdout md5                                             *)
(*     eadbea2518cd84a42be43d6488c27d2f x3, stderr empty x3 (byte-identical *)
(*     three-shot battery receipt).                                         *)
(*   red32-010 pack calib.md  the T1a/T1b translation rows and the T5       *)
(*     verdict: the ZZ2020 limb-2 body stays open-problem-layer; no upgrade.  *)
(*                                                                           *)
(* Honest downgrade (fail-loud, E-a anchor). The requested full-band        *)
(* strictly-decreasing k(n) lemma is machine-refuted: the battery CHECK1    *)
(* profile is dec=9 inc=30 flat=0, i.e. k(n) = |B(n)|/A(n) is STRICTLY      *)
(* DECREASING on n = 1..10 (nine steps), then STRICTLY INCREASING on        *)
(* n = 10..40 (thirty steps), with no flat step anywhere (battery CHECK4:   *)
(* difference determinant nonzero on all 39 steps). Stated instead: the two *)
(* strict arms (stepZ_dec, stepZ_inc), the QArith comparison chains over    *)
(* both arms (chainQ_dec, chainQ_inc), and the two-point battery exclusion: *)
(* endpoint level checks at n = 1 and n = 40 plus the two monotone arm      *)
(* inequalities exclude the level q/p from the whole band, which yields     *)
(* linform(n) <> 0 on the band for both Euler anchors, unconditional.       *)
(*                                                                           *)
(* Domain boundary (machine checks at n = 0 and n = 41): the frozen rows    *)
(* are 0 outside 1..40, so linform is identically 0 there; the full-nat     *)
(* universal is machine-refuted at those points and stays registered as     *)
(* the boundary. Beyond the frozen band the ZZ2020 limb-2 body remains      *)
(* open-problem-layer (calib T5). E-a: nothing here is a normality or         *)
(* distribution claim; the band supply face is a six-slot supply            *)
(* candidate, clarity is not normality.                                     *)
(*                                                                           *)
(* Labels: every Lemma/Theorem below is [unconditional] once the            *)
(* four-proof receipt attaches (coqc rc0, vo header 60bc, coqchk assumptions     *)
(* none, Print Assumptions Closed). Zero axiom, zero Admit, zero Section    *)
(* carrier. Q carrier note: kQ n matches tA n (Zpos arm) so the            *)
(* denominator is a genuine positive; the Pos.of_nat (Z.to_nat _) carrier   *)
(* was REJECTED by direct probes: its vm_compute builds a unary nat of the   *)
(* row magnitude (work/probe/probe6.v hang, row 3078046528).                 *)
(* ========================================================================= *)

From Stdlib Require Import Arith ZArith QArith Lia.

Open Scope Z_scope.

(* ================================ *)
(* Section 0. The skeleton and the  *)
(* carrier faces (verbatim shapes). *)
(* ================================ *)

(* hya_hesc_linform.v:77 verbatim, all-Z point-valued literal shape. *)
Definition linform (A B p q n : Z) : Z := A * n * q + B * n * p.

(* piu_zz_e_carrier.v:659 verbatim shape: the limb-2 consumer face. *)
Definition linformF (A B : nat -> Z) (p : Z) (q n : nat) : Z :=
  A n * Z.of_nat q + B n * p.

(* decidable nonzero checker over the skeleton face (standard shape) *)
Definition linform_nzb (A B p q n : Z) : bool :=
  negb (Z.eqb (linform A B p q n) 0).

Lemma linform_nzb_true : forall A B p q n : Z,
  linform_nzb A B p q n = true <-> linform A B p q n <> 0.
Proof.
  intros A B p q n. unfold linform_nzb. split.
  - intros H. exact (proj1 (Z.eqb_neq _ _) (proj1 (negb_true_iff _) H)).
  - intros H. exact (proj2 (negb_true_iff _) (proj2 (Z.eqb_neq _ _) H)).
Qed.

Lemma linform_nzb_false : forall A B p q n : Z,
  linform_nzb A B p q n = false <-> linform A B p q n = 0.
Proof.
  intros A B p q n. unfold linform_nzb. split.
  - intros H. exact (proj1 (Z.eqb_eq _ _) (proj1 (negb_false_iff _) H)).
  - intros H. exact (proj2 (negb_false_iff _) (proj2 (Z.eqb_eq _ _) H)).
Qed.

Lemma linform_nzb_eqb_face : forall A B p q n : Z,
  (Z.eqb (linform A B p q n) 0 = false) <-> (linform_nzb A B p q n = true).
Proof.
  intros A B p q n. unfold linform_nzb. split.
  - intros H. exact (proj2 (negb_true_iff _) H).
  - intros H. exact (proj1 (negb_true_iff _) H).
Qed.

(* ================================ *)
(* Section 1. The frozen calibration *)
(* channels (verbatim rows, n=1..40, *)
(* default 0 outside).               *)
(* ================================ *)

(* rows verbatim from planb3_g1_calib.v:33-71 (A channel); pattern numerals *)
(* carry explicit %nat scope tags (QArith re-scoping hazard, see header).   *)
Definition tA : nat -> Z :=
  fun n =>
    match n with
    
    | 1%nat => 22544%Z
    | 2%nat => 3078046528%Z
    | 3%nat => 454517862426880%Z
    | 4%nat => 3999790894987706368%Z
    | 5%nat => 44230049385590737731772416%Z
    | 6%nat => 230743449614622617907786072064%Z
    | 7%nat => 1347172462953838057496096076267520%Z
    | 8%nat => 68100481825849942917038479960850196070400%Z
    | 9%nat => 268291249986503741300139391472573324642484224%Z
    | 10%nat => 1354133153103621265219656119343503679599270690816%Z
    | 11%nat => 1776717192655809973715531712942507171769967540923531264%Z
    | 12%nat => 1130050022478355843389594407333460371479208703173241822248960%Z
    | 13%nat => 788942622564733438898330472232680201581170162461319466868486963200%Z
    | 14%nat => 110069922310893678941469937990244572398332323518748057182206767713484800%Z
    | 15%nat => 1181965522985218301662536739288976383644751764153222479715687163558656737280%Z
    | 16%nat => 282973214779696622016215950187841678662610060256252213156259139196540390987530240%Z
    | 17%nat => 9135196534172422325782160320248118607228037573693091257161666807246722302248151416832%Z
    | 18%nat => 1721813281759225046326104366864833669963917080777214485840375793910051546437923150170685440%Z
    | 19%nat => 198704694658268551223364166453171896837668242425695960964203829860947575310886321039336032698368%Z
    | 20%nat => 93232664665822790411471596328104499563210171013636577034977993606796446907707569624049009266486411264%Z
    | 21%nat => 93582581313212057871980534509144957846781696509716280986806704436404513582388637691942668278298840531992576%Z
    | 22%nat => 75505894808549900156006593338967784433898887230128370740484357673971125516626757787233315731589076686521499648%Z
    | 23%nat => 35905368589542602951864756898128302039723069154326279828968719819022665707433922857726401589204140418352100021370880%Z
    | 24%nat => 2042817629196149685416497407107087467784953419827786579682891948498387455320049076599762319355136978000110193358143488%Z
    | 25%nat => 39244360751755365252131355521311977184648007394141308558501789532992598079067810408961329619526971300701048279398496876888064%Z
    | 26%nat => 64324707124777839274476435336909798957053298472693099313971846140456420534864491679720946998395468155934960711728301969253857230848%Z
    | 27%nat => 696188970746914374073157376089449620919749124109435365931147855249474100420024185478369982505835881001696110751651270480446557958176768%Z
    | 28%nat => 758670983817743125181417198741709850696083208870412846864433915625165512364444318136363972739102757955209163857304688766382876080735969607680%Z
    | 29%nat => 17705604764571744021695858469470633671073716873226743689784831575156004729086948777361723173629388328276102603384805579999601528769502485532435808256%Z
    | 30%nat => 8865315651628414635736400457566733376549607523619886560237494114390483026530369412273232886086533389716474825867791840293923836375127576676880913268736%Z
    | 31%nat => 8591532171427925282196533428706762892766511756009713197014634575674036449236674414998242071403033700905885363906182178376756218246431489859664058962149376%Z
    | 32%nat => 26195995308106949482816677843770427333451688283634290258971193956093934229934646421506192895037006766368490866692578615609531482744822228721058536562539468454625280%Z
    | 33%nat => 1420082619729031959407497245743265351607414289126267755503010260384438349409012869780222176329181523393093004170834352250789618600493314200742354994965807941246831820800%Z
    | 34%nat => 57037255337609047056804830254977874865808615925691797385929445223401048110294934726129819280430309247318016866611297607712381903833854838501388901250763175102304107888640%Z
    | 35%nat => 3305573508740517276452133086396627233378794588225199769436328873037093009195556832086762456136289471758781250817631277441329378109170113233557224887108356420580266891595627888640%Z
    | 36%nat => 6645820668835663823884391270585772638187057876326371279811125488013455031904298885484009078906440481325841091860890999469871096359055286786588394071213367119509176968080395505500160%Z
    | 37%nat => 490577132065385454170592702571802067600503664348249579870797910706278286179209489814226883775680679005612453946359634655476425554979186070135933073745363123827668016198334542983987200%Z
    | 38%nat => 29749551099471504844052923064016943761511487113454279488393134980085710771552961255264883676794504290454963160124480483516172614363801802640807376411864115045417583709199152123809600897024000%Z
    | 39%nat => 335432855922123796012218551346637554317219227289409815435909843518827298762527244893556094390078996476044802550284457501029826299490227248386051519176622198427770804020811369729643962168875417600%Z
    | 40%nat => 106079813722576417341237424978647640493071435024145265123689921159426515217743865781411869954467349560052764956829642854903598595368542817954204678293195547312862406679785600549965294713206185813606400%Z
    | _ => 0%Z
    end.

(* rows verbatim from planb3_g1_calib.v:75-113 (B channel). *)
Definition tB : nat -> Z :=
  fun n =>
    match n with
    
    | 1%nat => (-7176)%Z
    | 2%nat => (-979772640)%Z
    | 3%nat => (-144677529057600)%Z
    | 4%nat => (-1273172984542499040)%Z
    | 5%nat => (-14078861985830828248782720)%Z
    | 6%nat => (-73447921184485762996861459680)%Z
    | 7%nat => (-428818313352773146987517929596000)%Z
    | 8%nat => (-21677056619047600469847519849617811672000)%Z
    | 9%nat => (-85399757247310936434547446993881556250886400)%Z
    | 10%nat => (-431033969842111272679713625800004336371600806400)%Z
    | 11%nat => (-565546647375054955941962293513669761210560446724169600)%Z
    | 12%nat => (-359706094037075538479341958504245342201097233184198048155200)%Z
    | 13%nat => (-251128236394121622962055360758345650449968128068472562631791040000)%Z
    | 14%nat => (-35036344443039248439608946386559898932830127241407563578345605396984000)%Z
    | 15%nat => (-376231311094589454491257550691579082748840388718768054022960059926113688000)%Z
    | 16%nat => (-90073171789586584040128154439634526292285251198587670851563782113431083126544000)%Z
    | 17%nat => (-2907823369058982760508610287834447800205543865791839060542143042454658410305905036800)%Z
    | 18%nat => (-548070189746518023261582301593527922531312614122856441062952478601604421453937755271296000)%Z
    | 19%nat => (-63249668740858340766244433286737341213332934478106565182980960778739215992866516997486380339200)%Z
    | 20%nat => (-29676878878389574560264477825441844590152912980892376452653443318779146931314816868512983024539865600)%Z
    | 21%nat => (-29788260806593865898848505114628722652100360501798926115735278223866946730013574153195184117587843080550400)%Z
    | 22%nat => (-24034272782714789655893261933494835214358597794218025592815564697690098454432246113337778161565355168942883200)%Z
    | 23%nat => (-11429033789124358542634434098537703815712482078171711397853455522913304179280455352637924979065875962202185750032000)%Z
    | 24%nat => (-650249047043667501903011677518646171422239149813744956287754460987646925555026933501835616623752037527585629924771200)%Z
    | 25%nat => (-12491868004246872029929818860714750986127110628163495520221535804246755634386345200948156501144509526560801239820272621734400)%Z
    | 26%nat => (-20475190203693702913718055307054413324102300543884982421319526870468701576466553772077669446312003407693677798154543082832316620800)%Z
    | 27%nat => (-221603832040860687713750664979277727543376039495371885653433633572282797331099773233654053680607800915457372516499271835954826664204800)%Z
    | 28%nat => (-241492474509970308545862407113528100101990379935507386078386828274826317755035988376492893011410538415975343188356908609095475217396939008000)%Z
    | 29%nat => (-5635869037426013668030127381245795628882413816842336107027071686243279409050105429490673676350031846539780724695106608992972870874545244535951321600)%Z
    | 30%nat => (-2821917616053218694069052596056833576065890412623759820321882546736176931445587257534093761622365794903793946302842021523459585648001994189924920201600)%Z
    | 31%nat => (-2734769627631598821117568807818745574357185564657008041060980283272165889750824589636108966220830374086762703455590488456095424042729815183628529994825600)%Z
    | 32%nat => (-8338444284994637534960319276024321652475312114213849289616907972201088157850354057363598152867944851317269892371232137139089683981030696201913103888011613510880000)%Z
    | 33%nat => (-452026337057527452208468016023084109998383805993371780053562331581631862246719564449135952360744915585527400362952927756574984525236467089108829809572662819871605120000)%Z
    | 34%nat => (-18155522254750142742390463072182798709188830341406333016772160013003887120858285187924515587682443938351863998959128852679804408829693941266911132985362116684235123968000)%Z
    | 35%nat => (-1052196727339347632837383092583243170022326476584760665590736440180268960702706030275171184660768972709981843632135823757889586832081121107780253394929760273830845122819432960000)%Z
    | 36%nat => (-2115430420694963748159846649712438068162238595320505826094419735768537776492024528757541863730061781061560056193934430426549647921568050498206041505122626209896108465291822472320000)%Z
    | 37%nat => (-156155551072103289006468847192186864911625400088011112422400195388525515452466353317889832069287198630700217494676425735989959053199834271019225497306052578431120351917596509272576000)%Z
    | 38%nat => (-9469576224491639341677931855679882324987909261251650095503606847342559832284029001372998724035201155925879783145583608518591067094005350722958145018540737125785899816051815818946490217600000)%Z
    | 39%nat => (-106771594190875080232294895218648193254352295788837427611117525713580329809490438372185966080396987138980221885600369770099668192826934726746771647333627907950351396317870025504139547214289280000)%Z
    | 40%nat => (-33766253432431015230851314498972223753396854406979180209133877784045646073810744880418586111369333637698133997870584327017844643480427770344203353276345672903720878100267140705225319046372246504320000)%Z
    | _ => 0%Z
    end.

(* ================================ *)
(* Section 2. The Q ratio face kQ   *)
(* and the band faces.              *)
(* ================================ *)

(* k(n) = |B(n)|/A(n) as a Q: the Zpos arm lifts the positive denominator  *)
(* directly out of tA n (no nat round trip, see header note); on the band  *)
(* B(n) < 0 so -B(n) = |B(n)|. Off the band kQ n degenerates to 0 and      *)
(* every lemma below is band-scoped. [unconditional] definition face.      *)
Definition kQ (n : nat) : Q :=
  match tA n with
  | Zpos p => Qmake (- tB n) p
  | _ => Qmake 0 1
  end.

Lemma band_den : forall n : nat, (1 <= n)%nat -> (n <= 40)%nat -> Z.pos (Qden (kQ n)) = tA n.
Proof.
  intros n H1 H2. destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|ntoo]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  - exfalso. lia.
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
  - exfalso. lia.
Qed.

Lemma kQ_num_band : forall n : nat, (1 <= n)%nat -> (n <= 40)%nat -> Qnum (kQ n) = (- tB n)%Z.
Proof.
  intros n H1 H2. destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|ntoo]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  - exfalso. lia.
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
  - exfalso. lia.
Qed.

Lemma A_pos_band : forall n : nat, (1 <= n)%nat -> (n <= 40)%nat -> 0 < tA n.
Proof.
  intros n H1 H2. destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|ntoo]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  - exfalso. lia.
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
  - exfalso. lia.
Qed.

Lemma B_neg_band : forall n : nat, (1 <= n)%nat -> (n <= 40)%nat -> tB n < 0.
Proof.
  intros n H1 H2. destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|ntoo]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  - exfalso. lia.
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
  - exfalso. lia.
Qed.

(* ================================ *)
(* Section 3. The Z step faces: the *)
(* two strict arms, checked steps.  *)
(* ================================ *)

(* [unconditional] LEFT ARM: strictly decreasing on n = 1..10 (nine steps, *)
(* battery CHECK1 dec=9). Cross form: kQ (S n) < kQ n iff the exact        *)
(* integer cross products order this way: |B(S n)|*A n < |B n|*A (S n).    *)
Lemma stepZ_dec : forall n : nat, (1 <= n)%nat -> (n <= 9)%nat -> (- tB (S n)) * tA n < (- tB n) * tA (S n).
Proof.
  intros n H1 H2. destruct n as [|[|[|[|[|[|[|[|[|[|ntoo]]]]]]]]]].
  - exfalso. lia.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - exfalso. lia.
Qed.

(* [unconditional] RIGHT ARM: strictly increasing on n = 10..40 (thirty    *)
(* steps, battery CHECK1 inc=30).                                          *)
Lemma stepZ_inc : forall n : nat, (10 <= n)%nat -> (n <= 39)%nat -> (- tB n) * tA (S n) < (- tB (S n)) * tA n.
Proof.
  intros n H1 H2. destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|ntoo]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  - exfalso. lia.
  - exfalso. lia.
  - exfalso. lia.
  - exfalso. lia.
  - exfalso. lia.
  - exfalso. lia.
  - exfalso. lia.
  - exfalso. lia.
  - exfalso. lia.
  - exfalso. lia.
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
  - exfalso. lia.
Qed.

(* [unconditional] no flat step anywhere (battery CHECK4: det nonzero 39/39). *)
Lemma det_nz_band : forall n : nat, (1 <= n)%nat -> (n <= 39)%nat -> tA n * tB (S n) - tA (S n) * tB n <> 0.
Proof.
  intros n H1 H2. destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|ntoo]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  - exfalso. lia.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - vm_compute. intros Hc. inversion Hc.
  - exfalso. lia.
Qed.

(* ================================ *)
(* Section 4. The QArith comparison *)
(* chain (the requested named lemma). *)
(* ================================ *)

(* [unconditional] forward bridge: Qlt of two band kQ values gives the     *)
(* exact integer cross products.                                           *)
Lemma kQ_lt_fwd : forall n m : nat, (1 <= n)%nat -> (n <= 40)%nat ->
  (1 <= m)%nat -> (m <= 40)%nat ->
  Qlt (kQ n) (kQ m) -> (- tB n) * tA m < (- tB m) * tA n.
Proof.
  intros n m Hn1 Hn2 Hm1 Hm2 Hc. unfold Qlt in Hc.
  rewrite kQ_num_band in Hc by lia.
  rewrite kQ_num_band in Hc by lia.
  rewrite band_den in Hc by lia.
  rewrite band_den in Hc by lia.
  exact Hc.
Qed.

(* [unconditional] backward bridge: the cross products give Qlt. *)
Lemma kQ_lt_bwd : forall n m : nat, (1 <= n)%nat -> (n <= 40)%nat ->
  (1 <= m)%nat -> (m <= 40)%nat ->
  (- tB n) * tA m < (- tB m) * tA n -> Qlt (kQ n) (kQ m).
Proof.
  intros n m Hn1 Hn2 Hm1 Hm2 Hc. unfold Qlt.
  rewrite <- kQ_num_band in Hc by lia.
  rewrite <- kQ_num_band in Hc by lia.
  rewrite <- band_den in Hc by lia.
  rewrite <- band_den in Hc by lia.
  exact Hc.
Qed.

(* [unconditional] LEFT ARM step at Q (nine checked steps under it). *)
Lemma stepQ_dec : forall n : nat, (1 <= n)%nat -> (n <= 9)%nat -> Qlt (kQ (S n)) (kQ n).
Proof.
  intros n H1 H2. destruct n as [|[|[|[|[|[|[|[|[|[|ntoo]]]]]]]]]].
  - exfalso. lia.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - exfalso. lia.
Qed.

(* [unconditional] RIGHT ARM step at Q (thirty checked steps under it). *)
Lemma stepQ_inc : forall n : nat, (10 <= n)%nat -> (n <= 39)%nat -> Qlt (kQ n) (kQ (S n)).
Proof.
  intros n H1 H2. destruct n as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|ntoo]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  - exfalso. lia.
  - exfalso. lia.
  - exfalso. lia.
  - exfalso. lia.
  - exfalso. lia.
  - exfalso. lia.
  - exfalso. lia.
  - exfalso. lia.
  - exfalso. lia.
  - exfalso. lia.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - apply kQ_lt_bwd; try lia; vm_compute; reflexivity.
  - exfalso. lia.
Qed.

(* [unconditional] the LEFT ARM chain: strict decrease propagates by the  *)
(* Qlt_trans comparison chain.                                            *)
Lemma chainQ_dec : forall m n : nat, (1 <= m)%nat -> (m < n)%nat ->
  (n <= 10)%nat -> Qlt (kQ n) (kQ m).
Proof.
  intros m n. revert m. induction n as [|n' IH]; intros m H1 H2 H3.
  - exfalso. lia.
  - destruct (Nat.eq_dec m n') as [Heq|Hne].
    + subst m. apply stepQ_dec; lia.
    + apply (Qlt_trans (kQ (S n')) (kQ n') (kQ m)).
      * apply stepQ_dec; lia.
      * apply IH; lia.
Qed.

(* [unconditional] the RIGHT ARM chain: strict increase propagates. *)
Lemma chainQ_inc : forall m n : nat, (10 <= m)%nat -> (m < n)%nat ->
  (n <= 40)%nat -> Qlt (kQ m) (kQ n).
Proof.
  intros m n. revert m. induction n as [|n' IH]; intros m H1 H2 H3.
  - exfalso. lia.
  - destruct (Nat.eq_dec m n') as [Heq|Hne].
    + subst m. apply stepQ_inc; lia.
    + apply (Qlt_trans (kQ m) (kQ n') (kQ (S n'))).
      * apply IH; lia.
      * apply stepQ_inc; lia.
Qed.

(* [unconditional] general face: any strictly decreasing Q-sequence is    *)
(* strictly order-reflecting on indices (pure QArith comparison chain).    *)
Lemma Qchain_dec_any : forall kF : nat -> Q,
  (forall n : nat, Qlt (kF (S n)) (kF n)) ->
  forall m n : nat, (m < n)%nat -> Qlt (kF n) (kF m).
Proof.
  intros kF Hstep m n. revert m. induction n as [|n' IH]; intros m H2.
  - exfalso. lia.
  - destruct (Nat.eq_dec m n') as [Heq|Hne].
    + subst m. apply Hstep.
    + apply (Qlt_trans (kF (S n')) (kF n') (kF m)).
      * apply Hstep.
      * apply IH. lia.
Qed.

(* [unconditional] general unique-intersection face: a strictly decreasing *)
(* sequence attains each level at most once (per strict arm).              *)
Lemma Qarm_unique : forall kF : nat -> Q,
  (forall n : nat, Qlt (kF (S n)) (kF n)) ->
  forall n1 n2 : nat, (n1 < n2)%nat -> Qeq (kF n1) (kF n2) -> False.
Proof.
  intros kF Hstep n1 n2 H12 Heq.
  assert (Hlt : Qlt (kF n2) (kF n1))
    by (apply (Qchain_dec_any kF Hstep n1 n2 H12)).
  apply (Qlt_not_eq (kF n2) (kF n1)) in Hlt.
  exact (Hlt (Qeq_sym _ _ Heq)).
Qed.

(* ================================ *)
(* Section 5. Zero-uniqueness on    *)
(* each arm (exact integer face).   *)
(* ================================ *)

(* [unconditional] two band zeros force the cross-equality (cancel q>0    *)
(* and p>0 by ring; lia works on the monomial atoms).                      *)
Lemma value_eq_cross : forall (p : Z) (q : nat) (n1 n2 : nat), 0 < p ->
  linformF tA tB p q n1 = 0 -> linformF tA tB p q n2 = 0 ->
  tA n2 * (- tB n1) = tA n1 * (- tB n2).
Proof.
  intros p q n1 n2 Hp H1 H2. unfold linformF in H1, H2.
  assert (E1 : tA n1 * Z.of_nat q = (- tB n1) * p) by lia.
  assert (E2 : tA n2 * Z.of_nat q = (- tB n2) * p) by lia.
  assert (Hcom : tA n2 * (tA n1 * Z.of_nat q)
                 = tA n1 * (tA n2 * Z.of_nat q)) by ring.
  rewrite E1, E2 in Hcom.
  assert (Hr1 : tA n2 * ((- tB n1) * p) = (tA n2 * (- tB n1)) * p) by ring.
  assert (Hr2 : tA n1 * ((- tB n2) * p) = (tA n1 * (- tB n2)) * p) by ring.
  rewrite Hr1, Hr2 in Hcom.
  assert (Hp0 : p <> 0) by lia.
  apply (proj1 (Z.mul_cancel_r _ _ _ Hp0) Hcom).
Qed.

(* [unconditional] LEFT ARM: at most one zero on n = 1..10. *)
Lemma zero_unique_left : forall (p : Z) (q : nat), (1 <= q)%nat -> 0 < p ->
  forall n1 n2 : nat, (1 <= n1)%nat -> (n1 < n2)%nat -> (n2 <= 10)%nat ->
  linformF tA tB p q n1 = 0 -> linformF tA tB p q n2 = 0 -> False.
Proof.
  intros p q Hq Hp n1 n2 H1 H2 H3 Hz1 Hz2.
  assert (Hc : tA n2 * (- tB n1) = tA n1 * (- tB n2))
    by exact (value_eq_cross p q n1 n2 Hp Hz1 Hz2).
  assert (Ha : Qlt (kQ n2) (kQ n1)) by (apply chainQ_dec; lia).
  assert (Hx : (- tB n2) * tA n1 < (- tB n1) * tA n2)
    by (apply (kQ_lt_fwd n2 n1); [ lia | lia | lia | lia | exact Ha ]).
  lia.
Qed.

(* [unconditional] RIGHT ARM: at most one zero on n = 10..40. *)
Lemma zero_unique_right : forall (p : Z) (q : nat), (1 <= q)%nat -> 0 < p ->
  forall n1 n2 : nat, (10 <= n1)%nat -> (n1 < n2)%nat -> (n2 <= 40)%nat ->
  linformF tA tB p q n1 = 0 -> linformF tA tB p q n2 = 0 -> False.
Proof.
  intros p q Hq Hp n1 n2 H1 H2 H3 Hz1 Hz2.
  assert (Hc : tA n2 * (- tB n1) = tA n1 * (- tB n2))
    by exact (value_eq_cross p q n1 n2 Hp Hz1 Hz2).
  assert (Ha : Qlt (kQ n1) (kQ n2)) by (apply chainQ_inc; lia).
  assert (Hx : (- tB n1) * tA n2 < (- tB n2) * tA n1)
    by (apply (kQ_lt_fwd n1 n2); [ lia | lia | lia | lia | exact Ha ]).
  lia.
Qed.

(* ================================ *)
(* Section 6. The two-point battery *)
(* plus monotone exclusion: the     *)
(* unconditional nonzero theorem.   *)
(* ================================ *)

(* [unconditional] level bridge forward: a Qlt of kQ n against a level x  *)
(* gives the exact integer cross face (level carrier faces as hypotheses, *)
(* discharged by vm_compute per anchor instance).                          *)
Lemma kQ_lt_level_fwd : forall (x : Q) (p0 : Z) (q0 n : nat),
  (1 <= n)%nat -> (n <= 40)%nat -> Qnum x = Z.of_nat q0 ->
  Z.pos (Qden x) = p0 ->
  Qlt (kQ n) x -> (- tB n) * p0 < Z.of_nat q0 * tA n.
Proof.
  intros x p0 q0 n Hn1 Hn2 Hnum Hden Hc. unfold Qlt in Hc.
  rewrite kQ_num_band in Hc by lia.
  rewrite Hnum in Hc. rewrite Hden in Hc.
  rewrite band_den in Hc by lia.
  exact Hc.
Qed.

(* [unconditional] exclusion argument: the two-point battery (endpoint    *)
(* level checks at n = 1 and n = 40) plus the two monotone arm chains     *)
(* exclude the level from the whole band, hence the carrier value never   *)
(* vanishes. Unconditional, general over the level.                       *)
Lemma nz_by_level_below : forall (p : Z) (q : nat) (x : Q), (1 <= q)%nat ->
  0 < p -> Qnum x = Z.of_nat q -> Z.pos (Qden x) = p ->
  Qlt (kQ 1%nat) x -> Qlt (kQ 40%nat) x ->
  forall n : nat, (1 <= n)%nat -> (n <= 40)%nat ->
  linformF tA tB p q n <> 0.
Proof.
  intros p q x Hq Hp Hnum Hden Hb1 Hb40 n Hn1 Hn40.
  assert (Hlev : (- tB n) * p < Z.of_nat q * tA n).
  { destruct (Nat.eq_dec n 1%nat) as [He1|Hne1].
    - subst n.
      exact (kQ_lt_level_fwd x p q 1%nat Hn1 Hn40 Hnum Hden Hb1).
    - destruct (Nat.eq_dec n 40%nat) as [He40|Hne40].
      + subst n.
        exact (kQ_lt_level_fwd x p q 40%nat Hn1 Hn40 Hnum Hden Hb40).
      + destruct (Nat.le_gt_cases 10 n) as [Hge|Hlt10].
        * apply (kQ_lt_level_fwd x p q n Hn1 Hn40 Hnum Hden).
          apply (Qlt_trans (kQ n) (kQ 40%nat) x).
          -- apply chainQ_inc; lia.
          -- exact Hb40.
        * apply (kQ_lt_level_fwd x p q n Hn1 Hn40 Hnum Hden).
          apply (Qlt_trans (kQ n) (kQ 1%nat) x).
          -- apply chainQ_dec; lia.
          -- exact Hb1.
  }
  intro Hz. unfold linformF in Hz. lia.
Qed.

(* the Euler anchor level q/p = 24/19; the battery check pair applies at *)
(* both endpoints below. [unconditional] definition + carrier faces.     *)
Definition c24_19 : Q := Qmake 24 19.

Example c24_19_num : Qnum c24_19 = 24%Z.
Proof. reflexivity. Qed.

Example c24_19_den : Z.pos (Qden c24_19) = 19%Z.
Proof. reflexivity. Qed.

Example bite_level_24_19_1 : Qlt (kQ 1%nat) c24_19.
Proof. vm_compute. reflexivity. Qed.

Example bite_level_24_19_40 : Qlt (kQ 40%nat) c24_19.
Proof. vm_compute. reflexivity. Qed.

Example value_bite_24_19_1 : 0 < linformF tA tB 19 24 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example value_bite_24_19_40 : 0 < linformF tA tB 19 24 40%nat.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional] the goal instance for the anchor (19, 24).     *)
Theorem linformF_nz_band_19_24 : forall n : nat, (1 <= n)%nat -> (n <= 40)%nat ->
  linformF tA tB 19 24 n <> 0.
Proof.
  apply nz_by_level_below with (x := c24_19);
    [ lia | lia | exact c24_19_num | exact c24_19_den
    | exact bite_level_24_19_1 | exact bite_level_24_19_40 ].
Qed.

(* the Euler anchor level q/p = 204/160; the battery check pair applies at *)
(* both endpoints below. [unconditional] definition + carrier faces.     *)
Definition c204_160 : Q := Qmake 204 160.

Example c204_160_num : Qnum c204_160 = 204%Z.
Proof. reflexivity. Qed.

Example c204_160_den : Z.pos (Qden c204_160) = 160%Z.
Proof. reflexivity. Qed.

Example bite_level_204_160_1 : Qlt (kQ 1%nat) c204_160.
Proof. vm_compute. reflexivity. Qed.

Example bite_level_204_160_40 : Qlt (kQ 40%nat) c204_160.
Proof. vm_compute. reflexivity. Qed.

Example value_bite_204_160_1 : 0 < linformF tA tB 160 204 1%nat.
Proof. vm_compute. reflexivity. Qed.

Example value_bite_204_160_40 : 0 < linformF tA tB 160 204 40%nat.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional] the goal instance for the anchor (160, 204).     *)
Theorem linformF_nz_band_160_204 : forall n : nat, (1 <= n)%nat -> (n <= 40)%nat ->
  linformF tA tB 160 204 n <> 0.
Proof.
  apply nz_by_level_below with (x := c204_160);
    [ lia | lia | exact c204_160_num | exact c204_160_den
    | exact bite_level_204_160_1 | exact bite_level_204_160_40 ].
Qed.

(* ================================ *)
(* The bundled unconditional goal.  *)
(* ================================ *)

(* [unconditional] linform(n) <> 0 for all n on the frozen band, both     *)
(* Euler anchors (the unconditional goal, band-scoped: off the band       *)
(* the family is identically 0, see the Section 8 boundary checks; beyond *)
(* the band the ZZ2020 limb-2 body stays open-problem-layer, calib T5).     *)
Theorem hya_limb2_linform_nz_band : forall n : nat, (1 <= n)%nat ->
  (n <= 40)%nat ->
  linformF tA tB 19 24 n <> 0 /\ linformF tA tB 160 204 n <> 0.
Proof.
  intros n H1 H2. split.
  - apply linformF_nz_band_19_24; lia.
  - apply linformF_nz_band_160_204; lia.
Qed.

(* ================================ *)
(* Section 7. The skeleton face:    *)
(* the requested linform nonzero.   *)
(* ================================ *)

(* [unconditional] T1b rowbridge (calib.md): the row-aligned skeleton     *)
(* value equals the band index times the carrier value.                   *)
Lemma linform_rowbridge : forall (A B : nat -> Z) (p : Z) (q k : nat),
  linform (A k) (B k) p (Z.of_nat q) (Z.of_nat k)
  = Z.of_nat k * linformF A B p q k.
Proof.
  intros A B p q k. unfold linform, linformF. ring.
Qed.

(* [unconditional] T1a nonzero transfer (calib.md): for k >= 1 the two    *)
(* faces are nonzero-equivalent (Z has no zero divisors).                 *)
Lemma linform_nz_transfer : forall (A B : nat -> Z) (p : Z) (q k : nat),
  (1 <= k)%nat -> linformF A B p q k <> 0 ->
  linform (A k) (B k) p (Z.of_nat q) (Z.of_nat k) <> 0.
Proof.
  intros A B p q k Hk Hnz. rewrite linform_rowbridge.
  intro Hcon. apply Z.mul_eq_0 in Hcon. destruct Hcon as [Hc|Hc].
  - exfalso. lia.
  - contradiction.
Qed.

(* [unconditional] the requested skeleton face at the primary anchor.   *)
Corollary linform_nz_row_19_24 : forall k : nat, (1 <= k)%nat ->
  (k <= 40)%nat -> linform (tA k) (tB k) 19 24 (Z.of_nat k) <> 0.
Proof.
  intros k H1 H2.
  apply (linform_nz_transfer tA tB 19 24 k H1).
  apply linformF_nz_band_19_24; lia.
Qed.

(* ================================ *)
(* Section 8. Machine witnesses:    *)
(* the honest downgrades.           *)
(* ================================ *)

(* machine refutation witness of the requested full-band strictly-        *)
(* decreasing lemma: the step at n = 10 is strictly INCREASING (battery   *)
(* CHECK1 steps[9] = +1). [machine-refuted target registered; this check  *)
(* is the true statement]                                                 *)
Example kQ_inc_step_at_10 : Qlt (kQ 10%nat) (kQ 11%nat).
Proof. vm_compute. reflexivity. Qed.

(* spot-readable arm checks (the forall lemmas cover the full arms). *)
Example kQ_dec_step_bite_1 : Qlt (kQ 2%nat) (kQ 1%nat).
Proof. vm_compute. reflexivity. Qed.

Example kQ_inc_step_bite_39 : Qlt (kQ 39%nat) (kQ 40%nat).
Proof. vm_compute. reflexivity. Qed.

(* determinant spot test (battery CHECK4 face). *)
Example det_nz_bite_1 : tA 1%nat * tB 2%nat - tA 2%nat * tB 1%nat <> 0.
Proof. vm_compute. intros Hc. inversion Hc. Qed.

(* domain boundary checks: the frozen family is identically 0 off the    *)
(* band; the full-nat universal is machine-refuted at these two points.  *)
Example linform_zero_at_0 : linformF tA tB 19 24 0%nat = 0.
Proof. vm_compute. reflexivity. Qed.

Example linform_zero_at_41 : linformF tA tB 19 24 41%nat = 0.
Proof. vm_compute. reflexivity. Qed.

(* negative controls (three; >= 2 required): each wrong claim must be     *)
(* rejected by the kernel while the rest of the file still compiles.       *)
(* NC1: the flipped LEFT-ARM step at n = 1 (claims k(2) > k(1)).          *)
Fail Check (eq_refl : (Z.ltb ((- tB 1%nat) * tA 2%nat)
                            ((- tB 2%nat) * tA 1%nat))%Z = true).
(* NC2: the refuted full-band claim at n = 10 (claims k(11) < k(10),      *)
(* while the true step at n = 10 is strictly increasing).                 *)
Fail Check (eq_refl : (Z.ltb ((- tB 11%nat) * tA 10%nat)
                            ((- tB 10%nat) * tA 11%nat))%Z = true).
(* NC3: a wrong zero claim on the carrier value at (19,24,n=1).           *)
Fail Check (eq_refl : Z.eqb (linformF tA tB 19 24 1%nat) 0 = true).

(* four-proof receipt face: the main theorems must print Closed. *)
Print Assumptions hya_limb2_linform_nz_band.
Print Assumptions linformF_nz_band_19_24.
Print Assumptions linformF_nz_band_160_204.
Print Assumptions linform_nz_row_19_24.
Print Assumptions zero_unique_left.
Print Assumptions zero_unique_right.
Print Assumptions chainQ_dec.
Print Assumptions chainQ_inc.

