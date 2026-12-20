(* zt21_hcage_migration.v - ZT-21 ticket3 chang3: the hcage x=1 carrier     *)
(* swap migration ledger (born face, first-hand machine legs).             *)
(* Mission. The landing-step ledger the carrier-swap annotation demands    *)
(*   (sl2_rint_recast.v:14-30): (1) the consumer census of the fourslots   *)
(*   hcage-slot x=1 carrier (l2_dv = planb3_dv = |a+b|) with the           *)
(*   post-swap disposition of each consumer; (2) the discrete zface        *)
(*   continuation census: the A k + B k = 0 equivalence shape computed     *)
(*   first-hand over the frozen tables at both carriers; (3) the SL2       *)
(*   |I_n| measure-bound survey registration at the anchor carrier xpi.    *)
(* Dependencies. planb4_l4_fourslots.v:115-151 (md5 464781d306e0403017e38af485349758); *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted, zero premise leakage; verified by the born-compile leg and the gate4/gate6/gate7 canon. *)
(*   sl2_rint_recast.v:14-30/:52-249/:336-348 (md5 e841ce9c9921056aef3ef7709d95472f); *)
(*   planb4_sl4_skeleton.v:196-214 (md5 3e02c23bf39777dfd85466f0c887b2c9);  *)
(*   sl2_anchor_carrier.v:61-80/:253-255 (md5 4e8f49dd3a06a62f90cf01c0ba947281);  *)
(*   planb3_g1_calib.v:36-128 (md5 2a9e5cc48939151549570887519d53ff).      *)
(* Dependencies. Stdlib QArith, ZArith, List, String, Lia, Extraction      *)
(*   only; the frozen tables and the xpi bracket are embedded              *)
(*   byte-verbatim by the seat generator (zt21_hcage_migration_gen.py)     *)
(*   from the md5-pinned sources above; the work-dir loadpath carries no   *)
(*   tree .vo.                                                             *)
(* Build. coqc -Q <LiveTree> "" -Q <TierA> "" zt21_hcage_migration.v     *)
(* References. GAP-[ZT-21]-[8] (converse direction carried per    *)
(*   the ticket, not first-hand here); FUSE-001 verdict volume row 18      *)
(*   (TierC-canonical/fused-inventory-prior batch.md:159, chain CERT);        *)
(*   clean wave SETCI-RSI-FUSEMOD-CLEAN-001, seat fusemod-c05, prior batch.   *)
(* Gate status. coqc 9.3.0 opam path rc=0; PA Closed audit at tail; .vo    *)
(*   magic 436f7121 000160bc; .vo mtime fresh. Statement-only faces are    *)
(*   honestly unproven registrations (no claim); census rows are           *)
(*   vm_compute first-hand.                                                *)
(* Custodian. ZT-21 chang3 seat (hcage carrier-swap ledger), prior batch.      *)

From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qreduction.
From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import String.
From Stdlib Require Import Lia.
From Stdlib Require Import Extraction.
Import ListNotations.

(* ==== Section 1. The migration ledger data face.                       ==== *)

(* Dispositions of the x=1-carrier consumers under the hcage carrier swap. *)
(* 1 recast_at_swap: the face is re-cast at the swapped carrier.          *)
(* 2 rebind_via_bridge: the consumer rebinds through a named bridge.      *)
(* 3 keep_asis: unchanged by this swap.                                   *)
(* 4 dead_row_archived: refutation record at the old carrier, kept.       *)
(* 5 out_of_scope_l6: hexit-side consumption, its own route (see the      *)
(*   l6_carrier_migration piece and the narrowed-hexit seat).             *)
(* 6 registry_update: index rows re-registered at the swap landing.       *)
Inductive zt21_mig_disposition : Set :=
| mig_recast_at_swap
| mig_rebind_via_bridge
| mig_keep_asis
| mig_dead_row_archived
| mig_out_of_scope_l6
| mig_registry_update.

Definition zt21_mig_dispo_code (d : zt21_mig_disposition) : nat :=
  match d with
  | mig_recast_at_swap => 1
  | mig_rebind_via_bridge => 2
  | mig_keep_asis => 3
  | mig_dead_row_archived => 4
  | mig_out_of_scope_l6 => 5
  | mig_registry_update => 6
  end.

Definition zt21_mig_ledger
  : list (String.string * (String.string * zt21_mig_disposition)) :=
  [ ("planb4_l4_hcage_slot"%string,
     ("planb4_l4_fourslots.v:115-119"%string, mig_recast_at_swap));
    ("piu1932_uncond_zz_fourslots twin"%string,
     ("planb4_l4_fourslots.v:138-151"%string, mig_recast_at_swap));
    ("l2_dv cast and limbs"%string,
     ("planb4_l2_dv_cast.v:51-78"%string, mig_keep_asis));
    ("planb4_l4_hexit_slot at l2_dv (-a) b"%string,
     ("planb4_l4_fourslots.v:122-129"%string, mig_out_of_scope_l6));
    ("planb4_l3_hexit_slot twin l2_dv b (-a)"%string,
     ("planb4_l3_limbs_discharge.v:53"%string, mig_out_of_scope_l6));
    ("sl12_cage_dead_1_to_40 anchors"%string,
     ("sl2_rint_recast.v:52-249"%string, mig_dead_row_archived));
    ("sl12_dval_pi_one_consistency bridge"%string,
     ("sl2_anchor_carrier.v:176-181"%string, mig_rebind_via_bridge));
    ("sl12_hval_direct rows at anchor carrier"%string,
     ("sl2_anchor_carrier.v:61-64"%string, mig_keep_asis));
    ("D-SL4-6 decay half review condition"%string,
     ("planb4_sl4_skeleton.v:196-214"%string, mig_rebind_via_bridge));
    ("hcage_head_tail_all coverage faces"%string,
     ("piu_zz_ec_escwin_bracket.v:14-21"%string, mig_keep_asis));
    ("planb_b_mubound_zerotouch cage-free face"%string,
     ("planb1_hcage_zerotouch_prescription.v:378-413"%string, mig_keep_asis));
    ("UpReqIndex green face rows"%string,
     ("UpReqIndex.v:5222-5259"%string, mig_registry_update));
    ("sl12_env_decay_face route debt"%string,
     ("sl2_rint_recast.v:336-348"%string, mig_rebind_via_bridge)) ].

Definition zt21_mig_ledger_codes : list nat :=
  map (fun r => zt21_mig_dispo_code (snd (snd r))) zt21_mig_ledger.

Example zt21_mig_ledger_len : List.length zt21_mig_ledger = 13%nat.
Proof. vm_compute. reflexivity. Qed.

Example zt21_mig_ledger_codes_anchor :
  zt21_mig_ledger_codes = [1%nat; 1%nat; 3%nat; 5%nat; 5%nat; 4%nat; 2%nat; 3%nat; 2%nat; 3%nat; 3%nat; 6%nat; 2%nat].
Proof. vm_compute. reflexivity. Qed.

(* the Set-sorted boolean wrapper (the piu_mu_QleT_i carrier idiom,      *)
(* piu_mu_criterion.v:40-43; keeps the born faces Set-sorted).           *)
Inductive zt21_mig_true (b : bool) : Set :=
| zt21_mig_true_i : b = true -> zt21_mig_true b.

(* ==== Section 2. The frozen tables and the anchor bracket (verbatim).  ==== *)

(* The frozen g1 tables, embedded byte-verbatim from planb3_g1_calib.v    *)
(* :36-128 (md5 2a9e5cc48939151549570887519d53ff, mine-map B4 row); the   *)
(* domain is n = 1..40 (planb3_g1_dom, calib.v:224).                      *)
Definition zt21_mig_pairs : list (Z * Z) := [

    (22544%Z, (-7176)%Z); (3078046528%Z, (-979772640)%Z);
    (454517862426880%Z, (-144677529057600)%Z); (3999790894987706368%Z, (-1273172984542499040)%Z);
    (44230049385590737731772416%Z, (-14078861985830828248782720)%Z); (230743449614622617907786072064%Z, (-73447921184485762996861459680)%Z);
    (1347172462953838057496096076267520%Z, (-428818313352773146987517929596000)%Z); (68100481825849942917038479960850196070400%Z, (-21677056619047600469847519849617811672000)%Z);
    (268291249986503741300139391472573324642484224%Z, (-85399757247310936434547446993881556250886400)%Z); (1354133153103621265219656119343503679599270690816%Z, (-431033969842111272679713625800004336371600806400)%Z);
    (1776717192655809973715531712942507171769967540923531264%Z, (-565546647375054955941962293513669761210560446724169600)%Z); (1130050022478355843389594407333460371479208703173241822248960%Z, (-359706094037075538479341958504245342201097233184198048155200)%Z);
    (788942622564733438898330472232680201581170162461319466868486963200%Z, (-251128236394121622962055360758345650449968128068472562631791040000)%Z); (110069922310893678941469937990244572398332323518748057182206767713484800%Z, (-35036344443039248439608946386559898932830127241407563578345605396984000)%Z);
    (1181965522985218301662536739288976383644751764153222479715687163558656737280%Z, (-376231311094589454491257550691579082748840388718768054022960059926113688000)%Z); (282973214779696622016215950187841678662610060256252213156259139196540390987530240%Z, (-90073171789586584040128154439634526292285251198587670851563782113431083126544000)%Z);
    (9135196534172422325782160320248118607228037573693091257161666807246722302248151416832%Z, (-2907823369058982760508610287834447800205543865791839060542143042454658410305905036800)%Z); (1721813281759225046326104366864833669963917080777214485840375793910051546437923150170685440%Z, (-548070189746518023261582301593527922531312614122856441062952478601604421453937755271296000)%Z);
    (198704694658268551223364166453171896837668242425695960964203829860947575310886321039336032698368%Z, (-63249668740858340766244433286737341213332934478106565182980960778739215992866516997486380339200)%Z); (93232664665822790411471596328104499563210171013636577034977993606796446907707569624049009266486411264%Z, (-29676878878389574560264477825441844590152912980892376452653443318779146931314816868512983024539865600)%Z);
    (93582581313212057871980534509144957846781696509716280986806704436404513582388637691942668278298840531992576%Z, (-29788260806593865898848505114628722652100360501798926115735278223866946730013574153195184117587843080550400)%Z); (75505894808549900156006593338967784433898887230128370740484357673971125516626757787233315731589076686521499648%Z, (-24034272782714789655893261933494835214358597794218025592815564697690098454432246113337778161565355168942883200)%Z);
    (35905368589542602951864756898128302039723069154326279828968719819022665707433922857726401589204140418352100021370880%Z, (-11429033789124358542634434098537703815712482078171711397853455522913304179280455352637924979065875962202185750032000)%Z); (2042817629196149685416497407107087467784953419827786579682891948498387455320049076599762319355136978000110193358143488%Z, (-650249047043667501903011677518646171422239149813744956287754460987646925555026933501835616623752037527585629924771200)%Z);
    (39244360751755365252131355521311977184648007394141308558501789532992598079067810408961329619526971300701048279398496876888064%Z, (-12491868004246872029929818860714750986127110628163495520221535804246755634386345200948156501144509526560801239820272621734400)%Z); (64324707124777839274476435336909798957053298472693099313971846140456420534864491679720946998395468155934960711728301969253857230848%Z, (-20475190203693702913718055307054413324102300543884982421319526870468701576466553772077669446312003407693677798154543082832316620800)%Z);
    (696188970746914374073157376089449620919749124109435365931147855249474100420024185478369982505835881001696110751651270480446557958176768%Z, (-221603832040860687713750664979277727543376039495371885653433633572282797331099773233654053680607800915457372516499271835954826664204800)%Z); (758670983817743125181417198741709850696083208870412846864433915625165512364444318136363972739102757955209163857304688766382876080735969607680%Z, (-241492474509970308545862407113528100101990379935507386078386828274826317755035988376492893011410538415975343188356908609095475217396939008000)%Z);
    (17705604764571744021695858469470633671073716873226743689784831575156004729086948777361723173629388328276102603384805579999601528769502485532435808256%Z, (-5635869037426013668030127381245795628882413816842336107027071686243279409050105429490673676350031846539780724695106608992972870874545244535951321600)%Z); (8865315651628414635736400457566733376549607523619886560237494114390483026530369412273232886086533389716474825867791840293923836375127576676880913268736%Z, (-2821917616053218694069052596056833576065890412623759820321882546736176931445587257534093761622365794903793946302842021523459585648001994189924920201600)%Z);
    (8591532171427925282196533428706762892766511756009713197014634575674036449236674414998242071403033700905885363906182178376756218246431489859664058962149376%Z, (-2734769627631598821117568807818745574357185564657008041060980283272165889750824589636108966220830374086762703455590488456095424042729815183628529994825600)%Z); (26195995308106949482816677843770427333451688283634290258971193956093934229934646421506192895037006766368490866692578615609531482744822228721058536562539468454625280%Z, (-8338444284994637534960319276024321652475312114213849289616907972201088157850354057363598152867944851317269892371232137139089683981030696201913103888011613510880000)%Z);
    (1420082619729031959407497245743265351607414289126267755503010260384438349409012869780222176329181523393093004170834352250789618600493314200742354994965807941246831820800%Z, (-452026337057527452208468016023084109998383805993371780053562331581631862246719564449135952360744915585527400362952927756574984525236467089108829809572662819871605120000)%Z); (57037255337609047056804830254977874865808615925691797385929445223401048110294934726129819280430309247318016866611297607712381903833854838501388901250763175102304107888640%Z, (-18155522254750142742390463072182798709188830341406333016772160013003887120858285187924515587682443938351863998959128852679804408829693941266911132985362116684235123968000)%Z);
    (3305573508740517276452133086396627233378794588225199769436328873037093009195556832086762456136289471758781250817631277441329378109170113233557224887108356420580266891595627888640%Z, (-1052196727339347632837383092583243170022326476584760665590736440180268960702706030275171184660768972709981843632135823757889586832081121107780253394929760273830845122819432960000)%Z); (6645820668835663823884391270585772638187057876326371279811125488013455031904298885484009078906440481325841091860890999469871096359055286786588394071213367119509176968080395505500160%Z, (-2115430420694963748159846649712438068162238595320505826094419735768537776492024528757541863730061781061560056193934430426549647921568050498206041505122626209896108465291822472320000)%Z);
    (490577132065385454170592702571802067600503664348249579870797910706278286179209489814226883775680679005612453946359634655476425554979186070135933073745363123827668016198334542983987200%Z, (-156155551072103289006468847192186864911625400088011112422400195388525515452466353317889832069287198630700217494676425735989959053199834271019225497306052578431120351917596509272576000)%Z); (29749551099471504844052923064016943761511487113454279488393134980085710771552961255264883676794504290454963160124480483516172614363801802640807376411864115045417583709199152123809600897024000%Z, (-9469576224491639341677931855679882324987909261251650095503606847342559832284029001372998724035201155925879783145583608518591067094005350722958145018540737125785899816051815818946490217600000)%Z);
    (335432855922123796012218551346637554317219227289409815435909843518827298762527244893556094390078996476044802550284457501029826299490227248386051519176622198427770804020811369729643962168875417600%Z, (-106771594190875080232294895218648193254352295788837427611117525713580329809490438372185966080396987138980221885600369770099668192826934726746771647333627907950351396317870025504139547214289280000)%Z); (106079813722576417341237424978647640493071435024145265123689921159426515217743865781411869954467349560052764956829642854903598595368542817954204678293195547312862406679785600549965294713206185813606400%Z, (-33766253432431015230851314498972223753396854406979180209133877784045646073810744880418586111369333637698133997870584327017844643480427770344203353276345672903720878100267140705225319046372246504320000)%Z) ].

(* The pi-bracket anchor midpoint, byte-verbatim from                    *)
(* sl2_anchor_carrier.v:255 (md5 4e8f49dd3a06a62f90cf01c0ba947281).       *)
(* This is the working anchor of the swapped carrier: a decay-face       *)
(* anchor, not a vanishing anchor. The SL2-L6 reconciliation seat        *)
(* (_receipt/zt21_sl2l6_recon.md CHAIN-5) proved the per-row vanishing    *)
(* anchors -A_k/B_k are 40 pairwise-distinct exact rationals, so no      *)
(* single constant can zero two rows; the swapped face is therefore a    *)
(* decay face and the zero face stays empty at both carriers (Sections    *)
(* 3-4 below compute this first-hand).                                    *)
Definition zt21_mig_xpi : Q := (12299679825730368545311068618468507077289683149388229780398096622801562693784462195606585196604219100338045757076172632279327326670793938519260279508099311829477635435751692307406324501582437476067701034552977964877120641933511995113402244488779210029323188755487224438711118113127587610264069576444800224150559287828031241787840950195270202397989447877744039394751073509939558186141913487702920687650757405427605228672134315549959802565685447966092669445674428380693938684483487798681655088829611240404590209653705002483006228632982252815761472516969545683359742188392236429729329090496738018759404966333120372530870435846561766122772884786 # 3915109685425299893266467986141649390177918476125511934873822488078288776694217173484594109408680889144178684107611276524411006921003274595258120276721412990976409904988543082248045432021360475820813338905633282289719576451214117391270540303254828350396175261277419884717515955801214537567458683916769682608153885788151007703608744506021372593437608110406979304743626845055573165582200418829564370567008068472504677262089023854714365692706807357735174491417190370419371673068663167217728301807156985896278273908036023420030640695099063682799705990865027046963968084729589988152184673889697121373465286964243858847112278454005718231201171875)%Q.

(* ==== Section 3. The pre-swap machine legs (x = 1 carrier).            ==== *)

(* The nat-iterated transparent power (the face-side power form).         *)
Fixpoint zt21_mig_qpow (x : Q) (n : nat) : Q :=
  match n with
  | O => 1%Q
  | S k => zt21_mig_qpow x k * x
  end.

(* The pre-swap zero face: A k + B k = 0 on the frozen domain (k >= 1).  *)
Definition zt21_mig_zface (A B : nat -> Z) : Set :=
  forall k : nat, (1 <= k)%nat -> zt21_mig_true (Z.eqb (A k + B k) 0).

(* The pre-swap cage face at the x = 1 carrier: the planb4_l4_hcage_slot *)
(* shape (planb4_l4_fourslots.v:115-119), domain-matched to the frozen   *)
(* tables. The tree face is forall n : nat; the n = 0 row (|s_0| <= 1)   *)
(* is the landing-step domain note (the tables freeze 1..40).            *)
Definition zt21_mig_cage_face_x1 (A B : nat -> Z) : Set :=
  forall n : nat, (1 <= n)%nat ->
    zt21_mig_true (Qle_bool (Qabs (inject_Z (A n + B n)))%Q
                             (zt21_mig_qpow (13 # 400)%Q n)).

(* discrete zface continuation census, pre-swap: 0/40 zeros expected.    *)
Definition zt21_mig_zface_census : list bool :=
  map (fun p => Z.eqb (fst p + snd p) 0) zt21_mig_pairs.

(* first-hand reproduction of the 40/40 dead row                        *)
(* (sl2_rint_recast.v:52-249, Qpower verbatim tree shape): dead at k     *)
(* iff |A k + B k| > (13/400)^k, i.e. negb of the face comparison.       *)
Definition zt21_mig_cage_dead_census : list bool :=
  map (fun ip => negb (Qle_bool
         (Qabs (inject_Z (fst (snd ip) + snd (snd ip))))%Q
         (Qpower (13 # 400)%Q (Z.of_nat (fst ip)))))
      (combine (seq 1%nat 40%nat) zt21_mig_pairs).

Example zt21_mig_zface_census_all_false :
  zt21_mig_zface_census = repeat false 40%nat.
Proof. vm_compute. reflexivity. Qed.

Example zt21_mig_cage_dead_census_all_true :
  zt21_mig_cage_dead_census = repeat true 40%nat.
Proof. vm_compute. reflexivity. Qed.

(* the two census counts (computed, never transcribed)                   *)
Definition zt21_mig_zface_zero_count : nat :=
  List.length (filter (fun b : bool => b) zt21_mig_zface_census).
Definition zt21_mig_cage_dead_count : nat :=
  List.length (filter (fun b : bool => b) zt21_mig_cage_dead_census).

Example zt21_mig_zface_zero_count_anchor : zt21_mig_zface_zero_count = 0%nat.
Proof. vm_compute. reflexivity. Qed.

Example zt21_mig_cage_dead_count_anchor : zt21_mig_cage_dead_count = 40%nat.
Proof. vm_compute. reflexivity. Qed.

(* ==== Section 4. The post-swap machine legs (xpi anchor carrier).      ==== *)

(* the anchor carrier dv_x a b := |a + b * xpi| (sl2_anchor_carrier.v    *)
(* :73-75 shape, at the embedded bracket midpoint).                      *)
Definition zt21_mig_dv_pi (a b : Z) : Q :=
  Qabs (inject_Z a + inject_Z b * zt21_mig_xpi)%Q.

(* post-swap zero-face census: A k + B k * xpi = 0 across the domain.    *)
Definition zt21_mig_zface_pi_census : list bool :=
  map (fun p => Qeq_bool (inject_Z (fst p) + inject_Z (snd p) * zt21_mig_xpi)%Q 0%Q)
      zt21_mig_pairs.

(* the 3/20 band census at the swapped carrier (the sl12_band320 row of  *)
(* sl2_rint_recast.v:251-326, Qpower verbatim tree shape).               *)
Definition zt21_mig_band_census : list bool :=
  map (fun ip => Qle_bool
         (Qabs (inject_Z (fst (snd ip))
                + inject_Z (snd (snd ip)) * zt21_mig_xpi))%Q
         (Qpower (3 # 20)%Q (Z.of_nat (fst ip))))
      (combine (seq 1%nat 40%nat) zt21_mig_pairs).

Definition zt21_mig_band_fail_count : nat :=
  List.length (filter (fun b : bool => negb b) zt21_mig_band_census).

Definition zt21_mig_band_failing : list nat :=
  map fst (filter (fun ip => negb (Qle_bool
    (Qabs (inject_Z (fst (snd ip))
           + inject_Z (snd (snd ip)) * zt21_mig_xpi))%Q
    (Qpower (3 # 20)%Q (Z.of_nat (fst ip)))))
    (combine (seq 1%nat 40%nat) zt21_mig_pairs)).

(* the Hval-direct replica row: d_n * 2^(2n) <= 1, i.e. the (1/4)^n      *)
(* decay support (sl2_anchor_carrier.v:61-64; epos k = 2^k,              *)
(* piu_mu_criterion.v:145).                                              *)
Definition zt21_mig_hval_census : list bool :=
  map (fun ip => Qle_bool
         (zt21_mig_dv_pi (fst (snd ip)) (snd (snd ip))
          * inject_Z ((2 ^ (Z.of_nat (fst ip) * 2))%Z))
         (1 # 1)%Q)
      (combine (seq 1%nat 40%nat) zt21_mig_pairs).

(* the two power forms agree on the frozen domain (the face-side nat     *)
(* iteration vs the tree Qpower).                                        *)
Definition zt21_mig_qpow_agreement_census : list bool :=
  map (fun n => Qeq_bool (zt21_mig_qpow (13 # 400)%Q n)
                         (Qpower (13 # 400)%Q (Z.of_nat n)))
      (seq 1%nat 40%nat).

Definition zt21_mig_hval_pass_count : nat :=
  List.length (filter (fun b : bool => b) zt21_mig_hval_census).

Definition zt21_mig_I_n_census : list Q :=
  map (fun p => zt21_mig_dv_pi (fst p) (snd p)) zt21_mig_pairs.

Example zt21_mig_zface_pi_census_all_false :
  zt21_mig_zface_pi_census = repeat false 40%nat.
Proof. vm_compute. reflexivity. Qed.

Example zt21_mig_band_fail_count_anchor : zt21_mig_band_fail_count = 14%nat.
Proof. vm_compute. reflexivity. Qed.

Example zt21_mig_band_failing_anchor :
  zt21_mig_band_failing = [5%nat; 8%nat; 13%nat; 14%nat; 16%nat; 20%nat; 21%nat; 23%nat; 26%nat; 28%nat; 29%nat; 32%nat; 33%nat; 35%nat].
Proof. vm_compute. reflexivity. Qed.

Example zt21_mig_hval_census_all_true :
  zt21_mig_hval_census = repeat true 40%nat.
Proof. vm_compute. reflexivity. Qed.

Example zt21_mig_hval_pass_count_anchor : zt21_mig_hval_pass_count = 40%nat.
Proof. vm_compute. reflexivity. Qed.

Example zt21_mig_qpow_agreement_all_true :
  zt21_mig_qpow_agreement_census = repeat true 40%nat.
Proof. vm_compute. reflexivity. Qed.

(* ==== Section 5. The swap faces, the zface implication, the bridge.    ==== *)

(* zface at the pre-swap carrier implies the x=1 cage face on the        *)
(* domain-matched frozen domain. Machine-checkable direction; the        *)
(* converse abstract direction is the upstream PA-certified equivalence  *)
(* zt_hcage_zface_of (carried per the ticket; not first-hand on this     *)
(* machine, GAP-[ZT-21]-[8]).                                             *)

Lemma zt21_mig_Qle_bool_of_le : forall x y : Q, (x <= y)%Q -> Qle_bool x y = true.
Proof.
  intros x y H. apply (proj2 (Qle_bool_iff x y)). exact H.
Qed.

Lemma zt21_mig_qpow_nonneg :
  forall n : nat, Qle_bool 0%Q (zt21_mig_qpow (13 # 400)%Q n) = true.
Proof.
  induction n as [|k IH].
  - reflexivity.
  - apply zt21_mig_Qle_bool_of_le. apply Qmult_le_0_compat.
    + apply (proj1 (Qle_bool_iff _ _)). exact IH.
    + apply (proj1 (Qle_bool_iff _ _)). reflexivity.
Qed.

Lemma zt21_mig_zface_imp_cage : forall A B : nat -> Z,
  zt21_mig_zface A B -> zt21_mig_cage_face_x1 A B.
Proof.
  intros A B Hz n Hn.
  pose proof (Hz n Hn) as Hs. inversion Hs as [Heq].
  apply Z.eqb_eq in Heq.
  assert (H0 : Qabs (inject_Z (A n + B n)) = 0%Q)
    by (rewrite Heq; reflexivity).
  rewrite H0. apply zt21_mig_true_i. apply zt21_mig_qpow_nonneg.
Defined.

(* the swapped-carrier cage face (born, statement-only).                 *)
Definition zt21_mig_cage_face_xpi (A B : nat -> Z) (crho : Q) : Set :=
  forall n : nat, (1 <= n)%nat ->
    zt21_mig_true (Qle_bool (Qabs (inject_Z (A n)
                                  + inject_Z (B n) * zt21_mig_xpi)%Q)
                             (zt21_mig_qpow crho n)).

(* the swap bridge (born, statement-only, honestly unproven): the        *)
(* landing-step supply line that re-points the twin premise from the     *)
(* x=1 face to the swapped face. The twin body itself stays a single     *)
(* application (planb4_l4_fourslots.v:138-151); only the dv trio         *)
(* l2_dv/l2_dv_hp/l2_dv_htri is re-pointed at the landing step.          *)
Definition zt21_mig_swap_bridge (A B : nat -> Z) (crho : Q) : Set :=
  zt21_mig_cage_face_xpi A B crho -> zt21_mig_cage_face_x1 A B.

(* ==== Section 6. The SL2 measure-bound survey registration.            ==== *)

(* the |I_n| values at the swapped carrier over the frozen tables: the   *)
(* exact census list is zt21_mig_I_n_census (Section 4).                 *)
(* Numeric floor reading (exact Fractions, seat census JSON              *)
(* work/zt21_hcage_census.json): the decay face at the anchor carrier    *)
(* can hold only for crho above the per-row sup |I_n|^(1/n); the frozen  *)
(* tables force crho_min in                                              *)
(*   (194386755344164111552742/10^24, 194386755344164111552743/10^24]    *)
(* with the binding row n=5; 3/20 = 0.15 fails 14/40 (the band row       *)
(* above), 1/5 and 1/4 support 40/40. The registered campaign faces:     *)
(* Hval-direct (1/4 shape) passes 40/40; the 13/400 cage is dead 40/40.  *)

(* the envelope-carrier route registration (sl2_rint_recast.v:336-348    *)
(* shape; statement-only, the route debt - NOT claimed; the transfer     *)
(* from the xL convergence face is the registered route item and the     *)
(* e_m window at crho = 1/4 binds at n = 40, e_m <= 2.4497e-224, see     *)
(* the seat census JSON).                                                *)
Section ZT21_MIG_ENV.

Context (xLm em : Q).

Definition zt21_mig_env_U (a b : Z) : Q :=
  Qabs (inject_Z a + inject_Z b * xLm)%Q + Qabs (inject_Z b) * em.

Definition zt21_mig_env_decay_face (A B : nat -> Z) (crho : Q) : Set :=
  forall n : nat,
    zt21_mig_true (Qle_bool (zt21_mig_env_U (A n) (B n))
                              (zt21_mig_qpow crho n)).

End ZT21_MIG_ENV.

(* ==== Section 7. Assumption audit.                                     ==== *)

Print Assumptions zt21_mig_Qle_bool_of_le.
Print Assumptions zt21_mig_qpow_nonneg.
Print Assumptions zt21_mig_zface_imp_cage.
Print Assumptions zt21_mig_ledger_len.
Print Assumptions zt21_mig_ledger_codes_anchor.
Print Assumptions zt21_mig_zface_census_all_false.
Print Assumptions zt21_mig_cage_dead_census_all_true.
Print Assumptions zt21_mig_zface_zero_count_anchor.
Print Assumptions zt21_mig_cage_dead_count_anchor.
Print Assumptions zt21_mig_zface_pi_census_all_false.
Print Assumptions zt21_mig_band_fail_count_anchor.
Print Assumptions zt21_mig_band_failing_anchor.
Print Assumptions zt21_mig_hval_census_all_true.
Print Assumptions zt21_mig_hval_pass_count_anchor.
Print Assumptions zt21_mig_qpow_agreement_all_true.

(* ==== Section 8. Extraction leg (witness computations).                ==== *)

Separate Extraction zt21_mig_ledger zt21_mig_ledger_codes zt21_mig_zface_census
  zt21_mig_zface_pi_census zt21_mig_cage_dead_census zt21_mig_hval_census
  zt21_mig_band_failing zt21_mig_I_n_census zt21_mig_zface_zero_count
  zt21_mig_cage_dead_count zt21_mig_band_fail_count zt21_mig_hval_pass_count.
