(* ===================================================================== *)
(* hya_kwin4a_b2cross.v - module B2 cross-tab of RED32-063: carries the  *)
(* B2 independent integer cross-check of the kwin4_a account (rows       *)
(* 41..43 entries) and the k = 44..50 adjacency account. Every literal   *)
(* below is mechanically extracted from the RED32-058 s1/s2/s3 sources   *)
(* by b2probe_kwin4.py; zero hand-copied digits. Statement faces only;   *)
(* readings live in the driver stdout, not here.                         *)
(* Mission.  Pins 41..50 with their nz / c0 / m0 / cb / sweep faces,     *)
(* the seven-point zero-free faces per anchor (M at -3..3), the s1       *)
(* window-table cross-tab b2_ftA/b2_ftB rows 41..43 with the cap face    *)
(* at 44, and in-file negative controls. Honesty note: M_nz all-Z        *)
(* stays reading-level here; the release theorem shape stays with        *)
(* RED32-058 s1, unreceipted there, and no upgrade is claimed.           *)
(* Dependencies.   Rocq 9.3.0 Stdlib only (ZArith, List plus             *)
(*   ListNotations); self-contained, the LIVE mapping resolves nothing   *)
(*   here.                                                               *)
(* Constructivity. Zero axiom, zero admit, zero Section, zero            *)
(*   Hypothesis, zero Coq.Reals, zero classical logic, zero float;       *)
(*   four in-file Fail Check faces plus the driver NC series; every      *)
(*   Example/Lemma below is [unconditional].                             *)
(* Build.  cpu_guard -Direct -- coqc (9.3.0) -Q <LIVE> "" -o             *)
(*   <RED32-063 root>/hya_kwin4a_b2cross.v, compiled from the s2 copy.   *)
(* References.     s1/hya_kwin4_a.v rows 41..43 faces :484-704;          *)
(*   s2/hya_kwin4_b.v engine :120-435 + rows 44..47; s3/hya_kwin4_c.v    *)
(*   rows 48..50 + kwin4_rows; work/kwin4c_pins_route1.txt (20-pin       *)
(*   file); LIVE planb5_u5c3_extwin_cert.v row-44 double-check;          *)
(*   RED32-010 hya_limb2_nonzero.v row-40 band edge; RED32-058           *)
(*   verdict volume (md5-pinned).                                        *)
(* ===================================================================== *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
Import ListNotations.

Open Scope Z_scope.

(* engine, verbatim shapes from s2 Section A :120-230 (kwin3_a lineage *)
(* :116-434; B2 independent re-transcription, sweep cross-checked) *)
Definition D1 (j : Z) : Z := 8 * j + 1.
Definition D4 (j : Z) : Z := 8 * j + 4.
Definition D5 (j : Z) : Z := 8 * j + 5.
Definition D6 (j : Z) : Z := 8 * j + 6.
Definition D_odd (j : Z) : Z := D1 j * (2 * j + 1) * D5 j * (4 * j + 3).
Definition p_bbp (j : Z) : Z :=
  4 * D4 j * D5 j * D6 j - 2 * D1 j * D5 j * D6 j
  - D1 j * D4 j * D6 j - D1 j * D4 j * D5 j.
Definition M (a b n : Z) : Z := 8 * a * D_odd n + b * p_bbp n.
Definition W (a b r : Z) : Z :=
  4096 * a * (r * r * r) + 8192 * a * (r * r)
  + (5696 * a + 960 * b) * r + (1552 * a + 1208 * b).
Lemma M_split : forall a b r : Z,
  M a b r = r * W a b r + (120 * a + 376 * b).
(* [unconditional] s2 :163-166 verbatim shape *)
Proof. intros a b r. unfold M, W, D_odd, p_bbp, D1, D4, D5, D6. ring. Qed.
Print Assumptions M_split.
Definition cnum (a b : Z) : Z :=
  8192 * Z.abs a + Z.abs (5696 * a + 960 * b)
  + Z.abs (1552 * a + 1208 * b) + Z.abs (120 * a + 376 * b).
Definition cden (a : Z) : Z := 4096 * Z.abs a.
Fixpoint zseq (lo : Z) (cnt : nat) : list Z :=
  match cnt with
  | O => nil
  | S c' => lo :: zseq (lo + 1) c'
  end.
Definition sweepb_gen (a b : Z) (lo : Z) (cnt : nat) : bool :=
  forallb (fun c => negb (Z.eqb (M a b c) 0)) (zseq lo cnt).

(* pins 41..50, mechanically extracted (s1 :484-489, s2 :451-458,      *)
(* s3 :507-591); route-1 byte-EQ carried by the driver *)
Definition UA41 : Z := 62605278280432114667609247720618042995515388495375621026076664918002840704520463738964735038170527868422164726486375756737649177799478413043056875093051720370587894254334316497709139709482102399980065207091200.
Definition UA42 : Z := 339951053289539087671287784299810828738913707494540333068047009541185135391252715440826302111227452997271404519218015215665351751906779572012453860446545935627388936925980652383087578811550409073409664766309302272.
Definition UA43 : Z := 1403559392835405357884286851989208377035302425238463352077296848791304134711780629583251463986604640243395839863593414287108383337768375869719829003649660035166371857980947712305030682484532192346013973517223403192320.
Definition UA44 : Z := 22609249443517065326730524672222971139740359111382579347265754575004671993461901853384416766782692596045207624429359081530101354062646361128499523029089709989146125764883782483690897799478899760050131649331224952015159296.
Definition UA45 : Z := 16457854351752467397553730421246798324493026465561456085096885012994901749375230700666045473450887378361561892139390268339839558790648498987736263216300779634068881530121613732585993180033825583687162184407577341149529333825536.
Definition UA46 : Z := 10524068996686533653001998890878397121862603109192959017074014657746044945020991617478318357086125754363781907161616263628093158780075075951703637455041234470475619508563184683702775175758511804144264693985972542407637877738094723072.
Definition UA47 : Z := 1834766473891372928087516178635399091474371471992027193487036544855685547157382603044138467080409597659998617369223359563271487373763072056678751597443496560993336745070376782430520847476660230321513116728007075313470025103735848435712.
Definition UA48 : Z := 46013920471862198052267832348282780777038684133010503768805415105934818928234892263641544768530002399091844252417146704131563212201721058456352418596407053004069035771226567055755326314334548795828504925647562241086024838382813599083087790080.
Definition UA49 : Z := 1047964960847155469265221800393850229930212287751431580022767275873515673310131099335940088943636419676624581994199835653227246400439734040909909458302233876003672505491473779353779224373656644369815567012052542455494108432572344261279850624173735936.
Definition UA50 : Z := 111090643388698198627758574084458678534128757003224103849703370618510806584081460935606799211587354941948201151511892719962291178167112001161657907308184157993573570270809326580339273781268147107063360893333283123699188224440769992312943387200620264972877824.
Definition UB41 : Z := (-19927879003948888587555057721256777832821713942982621123799023339297035913900831955218978643608091827806247046251822139496529915224959978842448622785413336779168779878909527861717502916005866328945923330560000)%Z.
Definition UB42 : Z := (-108209781080652944363247403439382080363490671147115191848577156638526583613264055925092784967899478342353442916257784722976791168576401761543860602783321067099210054114679874259567957761208591187638911514991616000)%Z.
Definition UB43 : Z := (-446766830585628219584296955655382140723613074708772787819907115223223171456472669966132625460433186076930959989050346572079050096924115327365941998551797647955862386160729788866335597253854620351553603500112247360000)%Z.
Definition UB44 : Z := (-7196747617066849641395044252287707900357657332554179848655982765193550893378537337014724660256508088907095948818919585133102098127620044242316061925741402104447482293400828526919868824079369324017839893248043059298848000)%Z.
Definition UB45 : Z := (-5238697745535731900913400248435656610584807653682823232330039374984847598026489550342898212132923091286115632035040878444686641865659586631180476441073144444984550470653136828599459667486277308042173820801568839778500871168000)%Z.
Definition UB46 : Z := (-3349915204525650613033047177119100664923876880611488285412760417609353954045778549372433195794965442698138444973110580411092209355349806317235550992265768273291454198603706849343822315108583360805868925761159923259266878715330336000)%Z.
Definition UB47 : Z := (-584024307478197855474500713228289802855185798050744339758122913112605663946471362302735465997269158154450693017449585623429258369223815390182620156613981945076859827692472401344375033776929447865558744537813772725270410660509798816000)%Z.
Definition UB48 : Z := (-14646685788268451813335777963805981541958881947941429207476597845924153898426950721411135769629359764994168696369801072594990683781147335778704283115555037684221466745147846574910812273755682652095257216844279458111394012212989154540199840000)%Z.
Definition UB49 : Z := (-333577607411858704748238212295881871941392025636100041503763854595925537331352905048730373337293960834438781195650477662841270828410896535865366085656547767075897955961886826947356554899614964228033848127526125528152927152137484243026621349469568000)%Z.
Definition UB50 : Z := (-35361250053140601243578684434287830829478509638511207272683284764966246554923388748375513120315763135124361868441466267465080433482794248008188865334546944367461378822316775030769690332708523907304317538562006207787322645891525764486852190721830321134848000)%Z.

Example b2_ua41_nz : UA41 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_ua41_nz.
Example b2_ub41_nz : UB41 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_ub41_nz.
Example b2_ua42_nz : UA42 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_ua42_nz.
Example b2_ub42_nz : UB42 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_ub42_nz.
Example b2_ua43_nz : UA43 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_ua43_nz.
Example b2_ub43_nz : UB43 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_ub43_nz.
Example b2_ua44_nz : UA44 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_ua44_nz.
Example b2_ub44_nz : UB44 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_ub44_nz.
Example b2_ua45_nz : UA45 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_ua45_nz.
Example b2_ub45_nz : UB45 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_ub45_nz.
Example b2_ua46_nz : UA46 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_ua46_nz.
Example b2_ub46_nz : UB46 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_ub46_nz.
Example b2_ua47_nz : UA47 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_ua47_nz.
Example b2_ub47_nz : UB47 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_ub47_nz.
Example b2_ua48_nz : UA48 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_ua48_nz.
Example b2_ub48_nz : UB48 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_ub48_nz.
Example b2_ua49_nz : UA49 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_ua49_nz.
Example b2_ub49_nz : UB49 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_ub49_nz.
Example b2_ua50_nz : UA50 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_ua50_nz.
Example b2_ub50_nz : UB50 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_ub50_nz.

Definition c0_41 : Z := 19750888167071651192408023281616694320882176883608980580767014584655380915742833513432234583820816955510877787679966357822653211352457520406142843850791815503086076050135503719315668719646548313940652560384000.
Definition c0_42 : Z := 107248708419183439973510422769637231997152548029527833100630248856220808363040825064269105417090502947674005793234770040568730844086486301002876607056791045983692083998045564372957339171618802256929042320268656640.
Definition c0_43 : Z := 442798840052432382418766912281320332157774938117034028990546531024583697779951642724308505269678864281459827748279403351283164088737741276785288982483288588560365761279324862861497330694525829337521906024603375718400.
Definition c0_44 : Z := 7132829204912374043126321806578366234363936325537898577241029287785503305098183688593539757476070096356838175609325773565773591532426700309103479411998007425281749467342371921037058083625105375307998058482803945452267520.
Definition c0_45 : Z := 5192169888860892963009157137808913359275498082633194855531396565085513067067613150995729052127403079807949411551461905578569713389815305204492444112591244774074806649014200356922346629218802218602105507519397181227192499896320.
Definition c0_46 : Z := 3320162700739407859814128308625804612134665993235486733683841908408306681306259533363321231428084069153773549504373400800508335997481938923869321513019265699487562352588386691055830610194072834305047192120573943432198931607160432640.
Definition c0_47 : Z := 578837255162357712089673262410925103374716571963391469390170052342536015012680139468080834675948253126373509745758953183177338023414060092785012806362375970301114196075590986177488997073755241131486061142870492914728604096617457469440.
Definition c0_48 : Z := 14516600234525884457887367402884633468102483535283070245449022644696405579653600386398322842961016253213880455012401200071088362495128761969479780120152191221012796371597734524173742788009178311603877544258392680438832013853709782855394969600.
Definition c0_49 : Z := 330614914799783326489048224010443741662072890998173997316863776753878760627039621990190298413841087445968109739400677158951736570270987423811486789406104699903069217307406590247442282583570774637141145496481896073792402704987235975572447500290744320.
Definition c0_50 : Z := 35047186662917767745443542842817032211531216306678527435489402593988085438581142883622972151755654227024075647435809828604698390522802888319935511192447877063349995306011778071309288653772663701179912700679640715869272077678711630496782752666231050042490880.

Example b2_m0_41_lit : 120 * UA41 + 376 * UB41 = c0_41.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_m0_41_lit.
Example b2_M_41_0 : M UA41 UB41 0 = c0_41.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_M_41_0.
Example b2_c0_41_nz : c0_41 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_c0_41_nz.
Example b2_cb_41 : cnum UA41 UB41 / cden UA41 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_cb_41.
Example b2_cb_41_rem : cnum UA41 UB41 mod cden UA41
                   = 154147946347527906625677391698984993874627910885921243858378132236533635420227240859815531375554981575538230499398785953166416005427595181301692798938373700286358213988236044700294977711106515111896344404657766400%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_cb_41_rem.
Example b2_sweepb_41_true : sweepb_gen UA41 UB41 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_sweepb_41_true.
Example b2_m0_42_lit : 120 * UA42 + 376 * UB42 = c0_42.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_m0_42_lit.
Example b2_M_42_0 : M UA42 UB42 0 = c0_42.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_M_42_0.
Example b2_c0_42_nz : c0_42 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_c0_42_nz.
Example b2_cb_42 : cnum UA42 UB42 / cden UA42 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_cb_42.
Example b2_cb_42_rem : cnum UA42 UB42 mod cden UA42
                   = 837034163294190804400352235879193019189005383523874921735869528730346134288035126648947615549599953304124876807921541450404074199380616678257167657900329506672426223954063094481121673326878282506843032221225365929984%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_cb_42_rem.
Example b2_sweepb_42_true : sweepb_gen UA42 UB42 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_sweepb_42_true.
Example b2_m0_43_lit : 120 * UA43 + 376 * UB43 = c0_43.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_m0_43_lit.
Example b2_M_43_0 : M UA43 UB43 0 = c0_43.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_M_43_0.
Example b2_c0_43_nz : c0_43 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_c0_43_nz.
Example b2_cb_43 : cnum UA43 UB43 / cden UA43 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_cb_43.
Example b2_cb_43_rem : cnum UA43 UB43 mod cden UA43
                   = 3455871516347608140374935124521397643658637873321134115783071588117267380591679747602557390992828357496678825821533569868049526834603176452904324055625914418664654808920764331786102633675583179181805354044069417961431040%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_cb_43_rem.
Example b2_sweepb_43_true : sweepb_gen UA43 UB43 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_sweepb_43_true.
Example b2_m0_44_lit : 120 * UA44 + 376 * UB44 = c0_44.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_m0_44_lit.
Example b2_M_44_0 : M UA44 UB44 0 = c0_44.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_M_44_0.
Example b2_c0_44_nz : c0_44 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_c0_44_nz.
Example b2_cb_44 : cnum UA44 UB44 / cden UA44 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_cb_44.
Example b2_cb_44_rem : cnum UA44 UB44 mod cden UA44
                   = 55668938241369772261353284149693632670720574758425966089272728814762893289852343878908352125220413596080267253337531490187879892856313501059998377812095404130771728548288028514152471311437044454582646068188746500137331904512%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_cb_44_rem.
Example b2_sweepb_44_true : sweepb_gen UA44 UB44 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_sweepb_44_true.
Example b2_m0_45_lit : 120 * UA45 + 376 * UB45 = c0_45.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_m0_45_lit.
Example b2_M_45_0 : M UA45 UB45 0 = c0_45.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_M_45_0.
Example b2_c0_45_nz : c0_45 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_c0_45_nz.
Example b2_cb_45 : cnum UA45 UB45 / cden UA45 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_cb_45.
Example b2_cb_45_rem : cnum UA45 UB45 mod cden UA45
                   = 40522852374291171368872115706299213700413431924347982007389387592557866234576365436506967737465147157767152343182940963244672219456763900298149921177646071494632683969216340041064344290985587838165104467262401931844753764025761792%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_cb_45_rem.
Example b2_sweepb_45_true : sweepb_gen UA45 UB45 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_sweepb_45_true.
Example b2_m0_46_lit : 120 * UA46 + 376 * UB46 = c0_46.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_m0_46_lit.
Example b2_M_46_0 : M UA46 UB46 0 = c0_46.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_M_46_0.
Example b2_c0_46_nz : c0_46 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_c0_46_nz.
Example b2_cb_46 : cnum UA46 UB46 / cden UA46 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_cb_46.
Example b2_cb_46_rem : cnum UA46 UB46 mod cden UA46
                   = 25912569476845082953066468352363123291168094589003735705776113457746862601016223942785587614283411382054230196221215098025302234928395741242927060028570804700142767550770910060344796405445614553269903531585711313986216196507245559107584%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_cb_46_rem.
Example b2_sweepb_46_true : sweepb_gen UA46 UB46 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_sweepb_46_true.
Example b2_m0_47_lit : 120 * UA47 + 376 * UB47 = c0_47.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_m0_47_lit.
Example b2_M_47_0 : M UA47 UB47 0 = c0_47.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_M_47_0.
Example b2_c0_47_nz : c0_47 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_c0_47_nz.
Example b2_cb_47 : cnum UA47 UB47 / cden UA47 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_cb_47.
Example b2_cb_47_rem : cnum UA47 UB47 mod cden UA47
                   = 4517598064348036876375223122042256568840550786116819376744918883809334301219132731462262038790047465198592912995707086665020273395647385416828289548409150679294666428220623043092574127015123758242009471829840912612585997419086767893745664%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_cb_47_rem.
Example b2_sweepb_47_true : sweepb_gen UA47 UB47 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_sweepb_47_true.
Example b2_m0_48_lit : 120 * UA48 + 376 * UB48 = c0_48.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_m0_48_lit.
Example b2_M_48_0 : M UA48 UB48 0 = c0_48.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_M_48_0.
Example b2_c0_48_nz : c0_48 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_c0_48_nz.
Example b2_cb_48 : cnum UA48 UB48 / cden UA48 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_cb_48.
Example b2_sweepb_48_true : sweepb_gen UA48 UB48 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_sweepb_48_true.
Example b2_m0_49_lit : 120 * UA49 + 376 * UB49 = c0_49.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_m0_49_lit.
Example b2_M_49_0 : M UA49 UB49 0 = c0_49.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_M_49_0.
Example b2_c0_49_nz : c0_49 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_c0_49_nz.
Example b2_cb_49 : cnum UA49 UB49 / cden UA49 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_cb_49.
Example b2_sweepb_49_true : sweepb_gen UA49 UB49 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_sweepb_49_true.
Example b2_m0_50_lit : 120 * UA50 + 376 * UB50 = c0_50.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_m0_50_lit.
Example b2_M_50_0 : M UA50 UB50 0 = c0_50.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_M_50_0.
Example b2_c0_50_nz : c0_50 <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_c0_50_nz.
Example b2_cb_50 : cnum UA50 UB50 / cden UA50 = 3%Z.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_cb_50.
Example b2_sweepb_50_true : sweepb_gen UA50 UB50 (-3) 7 = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_sweepb_50_true.

(* the seven-point zero-free faces, per anchor r=-3..3 (statement      *)
(* carriers of the driver sweep readings; the all-Z forall face stays  *)
(* with s1 :665-704 unreceipted, no upgrade here) *)
Example b2_M_41_at_m3_nz : M UA41 UB41 (-3) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_41_at_m3_nz.
Example b2_M_41_at_m2_nz : M UA41 UB41 (-2) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_41_at_m2_nz.
Example b2_M_41_at_m1_nz : M UA41 UB41 (-1) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_41_at_m1_nz.
Example b2_M_41_at_0_nz : M UA41 UB41 (0) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_41_at_0_nz.
Example b2_M_41_at_1_nz : M UA41 UB41 (1) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_41_at_1_nz.
Example b2_M_41_at_2_nz : M UA41 UB41 (2) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_41_at_2_nz.
Example b2_M_41_at_3_nz : M UA41 UB41 (3) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_41_at_3_nz.
Example b2_M_42_at_m3_nz : M UA42 UB42 (-3) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_42_at_m3_nz.
Example b2_M_42_at_m2_nz : M UA42 UB42 (-2) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_42_at_m2_nz.
Example b2_M_42_at_m1_nz : M UA42 UB42 (-1) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_42_at_m1_nz.
Example b2_M_42_at_0_nz : M UA42 UB42 (0) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_42_at_0_nz.
Example b2_M_42_at_1_nz : M UA42 UB42 (1) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_42_at_1_nz.
Example b2_M_42_at_2_nz : M UA42 UB42 (2) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_42_at_2_nz.
Example b2_M_42_at_3_nz : M UA42 UB42 (3) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_42_at_3_nz.
Example b2_M_43_at_m3_nz : M UA43 UB43 (-3) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_43_at_m3_nz.
Example b2_M_43_at_m2_nz : M UA43 UB43 (-2) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_43_at_m2_nz.
Example b2_M_43_at_m1_nz : M UA43 UB43 (-1) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_43_at_m1_nz.
Example b2_M_43_at_0_nz : M UA43 UB43 (0) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_43_at_0_nz.
Example b2_M_43_at_1_nz : M UA43 UB43 (1) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_43_at_1_nz.
Example b2_M_43_at_2_nz : M UA43 UB43 (2) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_43_at_2_nz.
Example b2_M_43_at_3_nz : M UA43 UB43 (3) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_43_at_3_nz.
Example b2_M_44_at_m3_nz : M UA44 UB44 (-3) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_44_at_m3_nz.
Example b2_M_44_at_m2_nz : M UA44 UB44 (-2) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_44_at_m2_nz.
Example b2_M_44_at_m1_nz : M UA44 UB44 (-1) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_44_at_m1_nz.
Example b2_M_44_at_0_nz : M UA44 UB44 (0) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_44_at_0_nz.
Example b2_M_44_at_1_nz : M UA44 UB44 (1) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_44_at_1_nz.
Example b2_M_44_at_2_nz : M UA44 UB44 (2) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_44_at_2_nz.
Example b2_M_44_at_3_nz : M UA44 UB44 (3) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_44_at_3_nz.
Example b2_M_45_at_m3_nz : M UA45 UB45 (-3) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_45_at_m3_nz.
Example b2_M_45_at_m2_nz : M UA45 UB45 (-2) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_45_at_m2_nz.
Example b2_M_45_at_m1_nz : M UA45 UB45 (-1) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_45_at_m1_nz.
Example b2_M_45_at_0_nz : M UA45 UB45 (0) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_45_at_0_nz.
Example b2_M_45_at_1_nz : M UA45 UB45 (1) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_45_at_1_nz.
Example b2_M_45_at_2_nz : M UA45 UB45 (2) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_45_at_2_nz.
Example b2_M_45_at_3_nz : M UA45 UB45 (3) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_45_at_3_nz.
Example b2_M_46_at_m3_nz : M UA46 UB46 (-3) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_46_at_m3_nz.
Example b2_M_46_at_m2_nz : M UA46 UB46 (-2) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_46_at_m2_nz.
Example b2_M_46_at_m1_nz : M UA46 UB46 (-1) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_46_at_m1_nz.
Example b2_M_46_at_0_nz : M UA46 UB46 (0) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_46_at_0_nz.
Example b2_M_46_at_1_nz : M UA46 UB46 (1) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_46_at_1_nz.
Example b2_M_46_at_2_nz : M UA46 UB46 (2) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_46_at_2_nz.
Example b2_M_46_at_3_nz : M UA46 UB46 (3) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_46_at_3_nz.
Example b2_M_47_at_m3_nz : M UA47 UB47 (-3) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_47_at_m3_nz.
Example b2_M_47_at_m2_nz : M UA47 UB47 (-2) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_47_at_m2_nz.
Example b2_M_47_at_m1_nz : M UA47 UB47 (-1) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_47_at_m1_nz.
Example b2_M_47_at_0_nz : M UA47 UB47 (0) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_47_at_0_nz.
Example b2_M_47_at_1_nz : M UA47 UB47 (1) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_47_at_1_nz.
Example b2_M_47_at_2_nz : M UA47 UB47 (2) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_47_at_2_nz.
Example b2_M_47_at_3_nz : M UA47 UB47 (3) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_47_at_3_nz.
Example b2_M_48_at_m3_nz : M UA48 UB48 (-3) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_48_at_m3_nz.
Example b2_M_48_at_m2_nz : M UA48 UB48 (-2) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_48_at_m2_nz.
Example b2_M_48_at_m1_nz : M UA48 UB48 (-1) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_48_at_m1_nz.
Example b2_M_48_at_0_nz : M UA48 UB48 (0) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_48_at_0_nz.
Example b2_M_48_at_1_nz : M UA48 UB48 (1) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_48_at_1_nz.
Example b2_M_48_at_2_nz : M UA48 UB48 (2) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_48_at_2_nz.
Example b2_M_48_at_3_nz : M UA48 UB48 (3) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_48_at_3_nz.
Example b2_M_49_at_m3_nz : M UA49 UB49 (-3) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_49_at_m3_nz.
Example b2_M_49_at_m2_nz : M UA49 UB49 (-2) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_49_at_m2_nz.
Example b2_M_49_at_m1_nz : M UA49 UB49 (-1) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_49_at_m1_nz.
Example b2_M_49_at_0_nz : M UA49 UB49 (0) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_49_at_0_nz.
Example b2_M_49_at_1_nz : M UA49 UB49 (1) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_49_at_1_nz.
Example b2_M_49_at_2_nz : M UA49 UB49 (2) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_49_at_2_nz.
Example b2_M_49_at_3_nz : M UA49 UB49 (3) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_49_at_3_nz.
Example b2_M_50_at_m3_nz : M UA50 UB50 (-3) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_50_at_m3_nz.
Example b2_M_50_at_m2_nz : M UA50 UB50 (-2) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_50_at_m2_nz.
Example b2_M_50_at_m1_nz : M UA50 UB50 (-1) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_50_at_m1_nz.
Example b2_M_50_at_0_nz : M UA50 UB50 (0) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_50_at_0_nz.
Example b2_M_50_at_1_nz : M UA50 UB50 (1) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_50_at_1_nz.
Example b2_M_50_at_2_nz : M UA50 UB50 (2) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_50_at_2_nz.
Example b2_M_50_at_3_nz : M UA50 UB50 (3) <> 0.
Proof. intro Hz. vm_compute in Hz. discriminate Hz. Qed.
Print Assumptions b2_M_50_at_3_nz.

(* the s1 window-table cross-tab: rows 41..43 arms + the cap face      *)
(* (s1 ftA/ftB :498-527 shape; the cap is the module dispatch boundary) *)
Definition b2_ftA (k : nat) : Z :=
  match k with
  | 41%nat => 62605278280432114667609247720618042995515388495375621026076664918002840704520463738964735038170527868422164726486375756737649177799478413043056875093051720370587894254334316497709139709482102399980065207091200%Z
  | 42%nat => 339951053289539087671287784299810828738913707494540333068047009541185135391252715440826302111227452997271404519218015215665351751906779572012453860446545935627388936925980652383087578811550409073409664766309302272%Z
  | 43%nat => 1403559392835405357884286851989208377035302425238463352077296848791304134711780629583251463986604640243395839863593414287108383337768375869719829003649660035166371857980947712305030682484532192346013973517223403192320%Z
  | _ => 0%Z
  end.
Definition b2_ftB (k : nat) : Z :=
  match k with
  | 41%nat => (-19927879003948888587555057721256777832821713942982621123799023339297035913900831955218978643608091827806247046251822139496529915224959978842448622785413336779168779878909527861717502916005866328945923330560000)%Z
  | 42%nat => (-108209781080652944363247403439382080363490671147115191848577156638526583613264055925092784967899478342353442916257784722976791168576401761543860602783321067099210054114679874259567957761208591187638911514991616000)%Z
  | 43%nat => (-446766830585628219584296955655382140723613074708772787819907115223223171456472669966132625460433186076930959989050346572079050096924115327365941998551797647955862386160729788866335597253854620351553603500112247360000)%Z
  | _ => 0%Z
  end.
Example b2_bite_tA_41 : b2_ftA 41%nat = UA41.
Proof. reflexivity. Qed.
Print Assumptions b2_bite_tA_41.
Example b2_bite_tB_41 : b2_ftB 41%nat = UB41.
Proof. reflexivity. Qed.
Print Assumptions b2_bite_tB_41.
Example b2_bite_tA_42 : b2_ftA 42%nat = UA42.
Proof. reflexivity. Qed.
Print Assumptions b2_bite_tA_42.
Example b2_bite_tB_42 : b2_ftB 42%nat = UB42.
Proof. reflexivity. Qed.
Print Assumptions b2_bite_tB_42.
Example b2_bite_tA_43 : b2_ftA 43%nat = UA43.
Proof. reflexivity. Qed.
Print Assumptions b2_bite_tA_43.
Example b2_bite_tB_43 : b2_ftB 43%nat = UB43.
Proof. reflexivity. Qed.
Print Assumptions b2_bite_tB_43.
Example b2_cap_tA_44 : b2_ftA 44%nat = 0%Z.
Proof. reflexivity. Qed.
Print Assumptions b2_cap_tA_44.
Example b2_cap_tB_44 : b2_ftB 44%nat = 0%Z.
Proof. reflexivity. Qed.
Print Assumptions b2_cap_tB_44.

(* in-file negative controls (sweep NC parity; Fail Check faces are  *)
(* commands, not statements, and never enter the PA count) *)
Fail Check (eq_refl : M UA41 UB41 (-3) = 0%Z).
Fail Check (eq_refl : cnum UA41 UB41 / cden UA41 = 2%Z).
Fail Check (eq_refl : sweepb_gen 106 (-819) (-3) 7 = true).
Fail Check (eq_refl : UA44 = 0%Z).
Example b2_nc_pos_root : M 106 (-819) 1 = 0%Z.
(* [unconditional] the sweep-domain non-empty control root *)
Proof. vm_compute. reflexivity. Qed.
Print Assumptions b2_nc_pos_root.

