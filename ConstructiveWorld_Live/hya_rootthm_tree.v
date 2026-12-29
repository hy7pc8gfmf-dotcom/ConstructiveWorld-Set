(* Mission. Root theorem in-tree family piece (rt-2): the in-tree r/s family
   piecewise bounding face; the machine refutation of the global
   integer-coefficient form is witnessed, so the root-theorem route lives
   inside the tree with the V-shaped band-domain route retained.
   Dependencies. the standard library.
   References. RED32-017 root theorem batch (return batch pi-red32-002), piece rt-2.
   Constructivity. scan-clean: admission-free and postulate-free.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)

(* Provenance block preserved verbatim: *)
(* ========================================================================= *)
(* Module   : hya_rootthm_tree                                              *)
(* Mission. The tree-internal ZZ2020 r/s clearing-count pairs (the frozen   *)
(*   calibration channels tA/tB) probed for an integer-coefficient          *)
(*   polynomial form, along the wave-red32-010 calibrated translation       *)
(*   table T1a/T1b (calib.md section 2.3). Deliverables:                    *)
(*   (i) the root-theorem faces for integer polynomials of degree <= 1      *)
(*       and <= 2 (root-count bound: no a-<>0 linear face has two distinct  *)
(*       integer roots; no a-<>0 quadratic face has three),                 *)
(*   (ii) the toy writable instance: the linear family toyA = peval         *)
(*       [-3;1] IS an integer-coefficient polynomial family, the carrier    *)
(*       linear form linformF toyA toyB 19 24 n = 24*(n-3) has band zero    *)
(*       set exactly {3} certified by the degree<=1 root theorem, and the   *)
(*       root-exceptional point is machine-certified: this is what         *)
(*       "writable implies root-theorem-applicable" looks like in form,     *)
(*   (iii) the piecewise delimitation (the honest downgrade): no integer    *)
(*       (in fact no real) coefficient polynomial of degree <= 1 covers any *)
(*       3-point window of the family, and none of degree <= 2 covers any   *)
(*       4-point window, on the full band; the battery-side exact-fit       *)
(*       census (work/battery_rootthm.py, three byte-identical runs)       *)
(*       shows every 3-point window still admits an exactly-determined      *)
(*       integral quadratic fit, exhibited here concretely for window       *)
(*       [1,3], while no over-determined window exists at any tested        *)
(*       degree d in 1..21: every piecewise polynomial form is              *)
(*       exactly determined, hence carries zero root-bound content on the   *)
(*       tree-internal family. The root-theorem route is therefore          *)
(*       inapplicable beyond vacuous pieces; the tree-internal family       *)
(*       keeps its V-shape band-domain supply path (wave-red32-010          *)
(*       hya_limb2_linform_nz_band, upstream receipt, carried here only as  *)
(*       an explicit-premise transfer face, never re-proved).               *)
(* Honesty labels (statement-state tagging; open-problem layer vs receipt   *)
(*   layer in separate accounts): every Lemma/Theorem below is              *)
(*   [unconditional] as a statement once the four-proof receipt attaches.   *)
(*   Statements with an explicit proposition premise (the band-transfer     *)
(*   faces) are plain universally quantified implications, NOT Section      *)
(*   carriers; admission-free and postulate-free anywhere.            *)
(*   The limb-2 body itself (Hesc, piu_zz_e_carrier.v:655-664, limb 2 at    *)
(*   :659) stays open-problem-layer (calib T5, SHARED-BRIEF :37) and is NOT   *)
(*   stated, NOT claimed, NOT upgraded here. No pi normality, no            *)
(*   distribution, no rate claim anywhere (E-a anchor, SHARED-BRIEF :26);   *)
(*   polynomial-form clarity is not normality; the nonzero band supply is   *)
(*   a six-slot supply candidate only.                                      *)
(* paths-not-contents source calibration (read-only):                       *)
(*   ConstructiveWorld_Live/planb3_g1_calib.v:36-80 (A rows) and :83-127    *)
(*     (B rows), n = 1..40, default 0 outside; the table sections below     *)
(*     were emitted mechanically by work/gen_tables.py from that source     *)
(*     (zero hand transcription).                                           *)
(*   ConstructiveWorld_Live/piu_zz_e_carrier.v:659 the limb-2 consumer      *)
(*     face A n * Z.of_nat q + B n * p (linformF below matches it).         *)
(*   wave-red32-001/hya_hesc_linform.v:77 the linform literal shape and     *)
(*     :82-83 the checker shape (re-cast here, dependency zero).            *)
(*   wave-red32-010/hya_limb2_nonzero.v the V-shape band precedent: tA/tB   *)
(*     recast method (:108+), linform_rowbridge T1b (:866-871),             *)
(*     linform_nz_transfer T1a (:875-883), hya_limb2_linform_nz_band        *)
(*     (:850-857, upstream, NOT re-proved here).                            *)
(*   wave-red32-010/calib.md section 2.3 the T1a/T1b/T2/T5 translation      *)
(*     rows driving this whole probe.                                       *)
(*   wave-red32-017/rt-2/prereg.md the preregistration (md5                 *)
(*     2408d2830ce275f5ce5f453a3a83bc4c); its downgrade clause took effect  *)
(*     at the battery stage (the pre-registered first-window mod-2          *)
(*     delimitation claim is machine-refuted by the data: the mod-2         *)
(*     integrality condition PASSES on every 3-point window), and the       *)
(*     clause-prescribed honest recast is what sections 7 faces carry.      *)
(* Dependencies. Stdlib ZArith/Lia/List/Bool only (no in-tree Requires:     *)
(*   the module stays self-contained so no foreign assumption can enter).   *)
(* Build. D:/ComplexAnalysis/attn/opam93/default/bin/coqc.exe -Q . ""       *)
(*   hya_rootthm_tree.v  (Rocq 9.3.0; scratch build, not LIVE-registered).  *)
(* ========================================================================= *)

From Stdlib Require Import Arith ZArith List Lia Bool.Bool.

Open Scope Z_scope.

(* ================================ *)
(* Section 0. The skeleton and the  *)
(* carrier faces (verbatim shapes,  *)
(* re-cast, dependency zero).       *)
(* ================================ *)

(* hya_hesc_linform.v:77 verbatim, all-Z point-valued literal shape. *)
Definition linform (A B p q n : Z) : Z := A * n * q + B * n * p.

(* piu_zz_e_carrier.v:659 verbatim shape: the limb-2 consumer face. *)
Definition linformF (A B : nat -> Z) (p : Z) (q n : nat) : Z :=
  A n * Z.of_nat q + B n * p.

(* decidable nonzero checker over the skeleton face (in-repo shape) *)
Definition linform_nzb (A B p q n : Z) : bool :=
  negb (Z.eqb (linform A B p q n) 0).

(* [unconditional] spec, true direction (re-cast of wave-red32-010:76-82). *)
Lemma linform_nzb_true : forall A B p q n : Z,
  linform_nzb A B p q n = true <-> linform A B p q n <> 0.
Proof.
  intros A B p q n. unfold linform_nzb. split.
  - intros H. exact (proj1 (Z.eqb_neq _ _) (proj1 (negb_true_iff _) H)).
  - intros H. exact (proj2 (negb_true_iff _) (proj2 (Z.eqb_neq _ _) H)).
Qed.

(* [unconditional] spec, false direction (re-cast of wave-red32-010:84-90). *)
Lemma linform_nzb_false : forall A B p q n : Z,
  linform_nzb A B p q n = false <-> linform A B p q n = 0.
Proof.
  intros A B p q n. unfold linform_nzb. split.
  - intros H. exact (proj1 (Z.eqb_eq _ _) (proj1 (negb_false_iff _) H)).
  - intros H. exact (proj2 (negb_false_iff _) (proj2 (Z.eqb_eq _ _) H)).
Qed.

(* ================================ *)
(* Section 1. The frozen calibration *)
(* channels (mechanical extraction, *)
(* n = 1..40, default 0 outside).   *)
(* ================================ *)

(* rows emitted by work/gen_tables.py from planb3_g1_calib.v:36-80 (A) and  *)
(* :83-127 (B); pattern numerals carry mechanical %nat scope pins (the      *)
(* QArith re-scoping hazard note of planb3_g1_calib.v:33-34, a redundant    *)
(* safeguard even without a QArith import).                                 *)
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
(* Section 2. The integer           *)
(* polynomial faces and the root    *)
(* theorems (degree <= 1 and <= 2). *)
(* ================================ *)

(* integer-coefficient polynomial: coefficient list c0 :: c1 :: ... :: cd,  *)
(* Horner evaluation.                                                       *)
Fixpoint peval (cs : list Z) (x : Z) : Z :=
  match cs with
  | nil => 0
  | c :: cs' => c + x * peval cs' x
  end.

(* monomial expanded face for degree <= 2 (the value form used by the       *)
(* window-cover corollaries and the integrality condition).                 *)
Definition pe2 (c0 c1 c2 x : Z) : Z := c0 + c1 * x + c2 * x * x.

(* [unconditional] evaluation form, degree <= 1. *)
Lemma lin_eval_form : forall a b x : Z,
  peval (b :: a :: nil) x = b + x * a.
Proof.
  intros a b x. unfold peval. ring.
Qed.

(* [unconditional] evaluation form, degree <= 2. *)
Lemma quad_eval_form : forall c0 c1 c2 x : Z,
  peval (c0 :: c1 :: c2 :: nil) x = c0 + c1 * x + c2 * x * x.
Proof.
  intros c0 c1 c2 x. unfold pe2. unfold peval. ring.
Qed.

(* [unconditional] ROOT THEOREM degree <= 1: a nonzero leading coefficient  *)
(* forbids two distinct integer roots (subtract and cancel; Z has no zero   *)
(* divisors). *)
Lemma lin_root_unique : forall a b x1 x2 : Z, a <> 0 ->
  peval (b :: a :: nil) x1 = 0 -> peval (b :: a :: nil) x2 = 0 -> x1 = x2.
Proof.
  intros a b x1 x2 Ha P1 P2.
  assert (Ee : peval (b :: a :: nil) x1 - peval (b :: a :: nil) x2 = a * (x1 - x2))
    by (unfold peval; ring).
  rewrite P1, P2 in Ee. cbn in Ee. symmetry in Ee.
  apply Z.mul_eq_0 in Ee. destruct Ee as [H|H].
  - exfalso. apply Ha. lia.
  - lia.
Qed.

(* [unconditional] ROOT THEOREM degree <= 2 (the piece's main root face): a *)
(* nonzero quadratic coefficient forbids three pairwise distinct integer    *)
(* roots (two pairwise subtractions force a*(x1+x2)+b = 0 and               *)
(* a*(x1+x3)+b = 0; their difference forces a*(x3-x2) = 0; x2 <> x3 forces  *)
(* a = 0, contradiction).                                                   *)
Lemma quad_root_unique3 : forall a b c x1 x2 x3 : Z,
  a <> 0 -> x1 <> x2 -> x1 <> x3 -> x2 <> x3 ->
  a*x1*x1 + b*x1 + c = 0 -> a*x2*x2 + b*x2 + c = 0 -> a*x3*x3 + b*x3 + c = 0 -> False.
Proof.
  intros a b c x1 x2 x3 Ha H12 H13 H23 P1 P2 P3.
  assert (Es12 : (x1 - x2) * (a * (x1 + x2) + b)
                 = (a*x1*x1 + b*x1 + c) - (a*x2*x2 + b*x2 + c)) by ring.
  rewrite P1, P2 in Es12. cbn in Es12.
  assert (Es13 : (x1 - x3) * (a * (x1 + x3) + b)
                 = (a*x1*x1 + b*x1 + c) - (a*x3*x3 + b*x3 + c)) by ring.
  rewrite P1, P3 in Es13. cbn in Es13.
  apply Z.mul_eq_0 in Es12. apply Z.mul_eq_0 in Es13.
  destruct Es12 as [E12|E12]; destruct Es13 as [E13|E13].
  - exfalso. apply H12. lia.
  - exfalso. apply H12. lia.
  - exfalso. apply H13. lia.
  - exfalso.
    assert (Esub : a * (x3 - x2) = (a * (x1 + x3) + b) - (a * (x1 + x2) + b)) by ring.
    rewrite E13, E12 in Esub. cbn in Esub.
    apply Z.mul_eq_0 in Esub. destruct Esub as [Hx|Hx].
    + exfalso. apply H23. lia.
    + exfalso. apply Ha. lia.
Qed.

(* ================================ *)
(* Section 3. The toy writable      *)
(* instance: the demo of the route  *)
(* [writable implies root-theorem-  *)
(* applicable] in positive form.    *)
(* ANTI-MIX: toyA and toyB are a    *)
(* demonstration family, NOT the    *)
(* tree-internal r/s clearing       *)
(* pairs; nothing here is claimed   *)
(* about tA/tB.                     *)
(* ================================ *)

(* toyA = n - 3 and toyB = 0 as peval-borne integer-coefficient families. *)
Definition toyA : nat -> Z := fun n => peval ((-3)%Z :: 1%Z :: nil) (Z.of_nat n).
Definition toyB : nat -> Z := fun n => peval (0%Z :: nil) (Z.of_nat n).

Example toy_root_bite : peval ((-3)%Z :: 1%Z :: nil) (Z.of_nat 3) = 0%Z.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional] constant-zero polynomial evaluates to zero. *)
Lemma zero_poly_eval : forall x : Z, peval (0%Z :: nil) x = 0%Z.
Proof. intros x. unfold peval. ring. Qed.

(* [unconditional] the root theorem applied: the band zero set of the toy   *)
(* carrier linear form linformF toyA toyB 19 24 n = 24*(n-3) is exactly the *)
(* single point n = 3, certified by lin_root_unique (leading coefficient 1  *)
(* <> 0) plus the machine-checked root fact. This is the                    *)
(* "writable => applicable" demo in positive form.                          *)
Theorem toy_zero_set_sub : forall n : nat, (1 <= n)%nat -> (n <= 40)%nat ->
  linformF toyA toyB 19 24 n = 0%Z -> n = 3%nat.
Proof.
  intros n H1 H2 Hz.
  unfold linformF, toyA, toyB in Hz.
  rewrite zero_poly_eval in Hz.
  rewrite Z.mul_0_l in Hz. rewrite Z.add_0_r in Hz.
  apply Z.mul_eq_0 in Hz. destruct Hz as [Hpe|Hm].
  - assert (Hq : Z.of_nat n = Z.of_nat 3).
    { apply (lin_root_unique 1 (-3)%Z (Z.of_nat n) (Z.of_nat 3)).
      - lia.
      - exact Hpe.
      - exact toy_root_bite. }
    apply (Nat2Z.inj n 3). exact Hq.
  - exfalso. lia.
Qed.

(* [unconditional] the toy limb-2 face off the root: nonzero on the whole   *)
(* band except the single root-certified point. *)
Theorem toy_limb2_off_root : forall n : nat, (1 <= n)%nat -> (n <= 40)%nat ->
  (n <> 3)%nat -> linformF toyA toyB 19 24 n <> 0%Z.
Proof.
  intros n H1 H2 Hn3 H0.
  assert (Hn : n = 3%nat) by exact (toy_zero_set_sub n H1 H2 H0).
  apply Hn3. exact Hn.
Qed.

(* ================================ *)
(* Section 4. Forward differences   *)
(* over nat-indexed faces (S-forms  *)
(* only, so nothing is stuck).      *)
(* ================================ *)

Definition d1 (f : nat -> Z) (k : nat) : Z := f (S k) - f k.
Definition d2 (f : nat -> Z) (k : nat) : Z := d1 f (S k) - d1 f k.
Definition d3 (f : nat -> Z) (k : nat) : Z := d2 f (S k) - d2 f k.

(* [unconditional] closed forms. *)
Lemma d2_expan : forall (f : nat -> Z) (k : nat),
  d2 f k = f (S (S k)) - 2 * f (S k) + f k.
Proof. intros f k. unfold d2, d1. ring. Qed.

Lemma d3_expan : forall (f : nat -> Z) (k : nat),
  d3 f k = f (S (S (S k))) - 3 * f (S (S k)) + 3 * f (S k) - f k.
Proof. intros f k. unfold d3, d2, d1. ring. Qed.

(* [unconditional] a degree <= 1 polynomial face has identically zero       *)
(* second difference. *)
Lemma d2_poly1_zero : forall (c0 c1 : Z) (k : nat),
  d2 (fun x : nat => c0 + c1 * Z.of_nat x) k = 0%Z.
Proof.
  intros c0 c1 k. rewrite d2_expan.
  assert (Ho1 : Z.of_nat (S k) = Z.of_nat k + 1) by lia.
  assert (Ho2 : Z.of_nat (S (S k)) = Z.of_nat k + 2) by lia.
  rewrite Ho2, Ho1. ring.
Qed.

(* [unconditional] a degree <= 2 polynomial face has identically zero       *)
(* third difference. *)
Lemma d3_poly2_zero : forall (c0 c1 c2 : Z) (k : nat),
  d3 (fun x : nat => pe2 c0 c1 c2 (Z.of_nat x)) k = 0%Z.
Proof.
  intros c0 c1 c2 k. rewrite d3_expan.
  assert (Ho1 : Z.of_nat (S k) = Z.of_nat k + 1) by lia.
  assert (Ho2 : Z.of_nat (S (S k)) = Z.of_nat k + 2) by lia.
  assert (Ho3 : Z.of_nat (S (S (S k))) = Z.of_nat k + 3) by lia.
  unfold pe2. rewrite Ho3, Ho2, Ho1. ring.
Qed.

(* [unconditional] window-match congruences (three / four point equalities  *)
(* transfer the difference to zero on the polynomial face). *)
Lemma d2_match_pe1 : forall (f : nat -> Z) (c0 c1 : Z) (k : nat),
  f k = c0 + c1 * Z.of_nat k ->
  f (S k) = c0 + c1 * Z.of_nat (S k) ->
  f (S (S k)) = c0 + c1 * Z.of_nat (S (S k)) ->
  d2 f k = 0%Z.
Proof.
  intros f c0 c1 k V0 V1 V2. rewrite d2_expan, V2, V1, V0.
  pose proof (d2_poly1_zero c0 c1 k) as HP.
  rewrite d2_expan in HP.
  rewrite HP. reflexivity.
Qed.

Lemma d3_match_pe2 : forall (f : nat -> Z) (c0 c1 c2 : Z) (k : nat),
  f k = pe2 c0 c1 c2 (Z.of_nat k) ->
  f (S k) = pe2 c0 c1 c2 (Z.of_nat (S k)) ->
  f (S (S k)) = pe2 c0 c1 c2 (Z.of_nat (S (S k))) ->
  f (S (S (S k))) = pe2 c0 c1 c2 (Z.of_nat (S (S (S k)))) ->
  d3 f k = 0%Z.
Proof.
  intros f c0 c1 c2 k V0 V1 V2 V3. rewrite d3_expan, V3, V2, V1, V0.
  pose proof (d3_poly2_zero c0 c1 c2 k) as HP.
  rewrite d3_expan in HP.
  rewrite HP. reflexivity.
Qed.

(* ================================ *)
(* Section 5. The boolean window    *)
(* scanners and their spec lemmas.  *)
(* ================================ *)

Fixpoint allwin2 (f : nat -> Z) (K k : nat) : bool :=
  match K with
  | 0%nat => true
  | S K'%nat => negb (Z.eqb (d2 f k) 0) && allwin2 f K' (S k)
  end.

Fixpoint allwin3 (f : nat -> Z) (K k : nat) : bool :=
  match K with
  | 0%nat => true
  | S K'%nat => negb (Z.eqb (d3 f k) 0) && allwin3 f K' (S k)
  end.

(* [unconditional] spec: a scan returning true over [k, k+K) forces every   *)
(* scanned second difference nonzero. *)
Lemma allwin2_spec : forall (f : nat -> Z) (K k j : nat), allwin2 f K k = true ->
  (k <= j)%nat -> (j < k + K)%nat -> d2 f j <> 0%Z.
Proof.
  intros f K. induction K as [|K' IH]; intros k j Hall H1 H2.
  - lia.
  - simpl in Hall. apply andb_true_iff in Hall. destruct Hall as [Hd Hall'].
    destruct (Nat.eq_dec j k) as [Hjk|Hjk].
    + subst j. intro Hcon. apply Z.eqb_eq in Hcon.
      rewrite Hcon in Hd. simpl in Hd. discriminate.
    + apply (IH (S k) j Hall').
      * lia.
      * lia.
Qed.

(* [unconditional] spec: same for third differences. *)
Lemma allwin3_spec : forall (f : nat -> Z) (K k j : nat), allwin3 f K k = true ->
  (k <= j)%nat -> (j < k + K)%nat -> d3 f j <> 0%Z.
Proof.
  intros f K. induction K as [|K' IH]; intros k j Hall H1 H2.
  - lia.
  - simpl in Hall. apply andb_true_iff in Hall. destruct Hall as [Hd Hall'].
    destruct (Nat.eq_dec j k) as [Hjk|Hjk].
    + subst j. intro Hcon. apply Z.eqb_eq in Hcon.
      rewrite Hcon in Hd. simpl in Hd. discriminate.
    + apply (IH (S k) j Hall').
      * lia.
      * lia.
Qed.

(* ================================ *)
(* Section 6. The delimitation:     *)
(* machine witnesses and the        *)
(* universal non-coverage           *)
(* statements (the piecewise        *)
(* downgrade, negative face).       *)
(* ================================ *)

(* the tree-internal carrier linear forms at the two Euler anchors          *)
(* (b1_linform_machine.v:453-457 p_3=19 q_3=24; :461-464 p_4=160 q_4=204,   *)
(* per wave-red32-010 verdict Inputs row).                                  *)
Definition L24 : nat -> Z := linformF tA tB 19 24.
Definition L204 : nat -> Z := linformF tA tB 160 204.

(* machine witnesses: no third difference vanishes on k = 1..37 (windows    *)
(* [k, k+3] inside the band), no second difference on k = 1..38 (windows    *)
(* [k, k+2]); battery cross-check work/battery_rootthm.py CHECK1 (zero-     *)
(* difference windows NONE for d in 1..21 on all four faces).               *)
Example allwin3_tA : allwin3 tA 37%nat 1%nat = true.
Proof. vm_compute. reflexivity. Qed.

Example allwin3_tB : allwin3 tB 37%nat 1%nat = true.
Proof. vm_compute. reflexivity. Qed.

Example allwin3_L24 : allwin3 L24 37%nat 1%nat = true.
Proof. vm_compute. reflexivity. Qed.

Example allwin3_L204 : allwin3 L204 37%nat 1%nat = true.
Proof. vm_compute. reflexivity. Qed.

Example allwin2_tA : allwin2 tA 38%nat 1%nat = true.
Proof. vm_compute. reflexivity. Qed.

Example allwin2_tB : allwin2 tB 38%nat 1%nat = true.
Proof. vm_compute. reflexivity. Qed.

Example allwin2_L24 : allwin2 L24 38%nat 1%nat = true.
Proof. vm_compute. reflexivity. Qed.

Example allwin2_L204 : allwin2 L204 38%nat 1%nat = true.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional] the piecewise delimitation, negative face: on every      *)
(* 4-window of the band no degree <= 2 polynomial face matches the family   *)
(* (d3 nonzero), and on every 3-window no degree <= 1 face matches (d2      *)
(* nonzero), for all four faces. *)
Theorem rthm_delimit_d3 : forall k : nat, (1 <= k)%nat -> (k <= 37)%nat ->
  d3 tA k <> 0%Z /\ d3 tB k <> 0%Z /\ d3 L24 k <> 0%Z /\ d3 L204 k <> 0%Z.
Proof.
  intros k H1 H2. repeat split.
  - apply (allwin3_spec tA 37 1 k allwin3_tA H1); lia.
  - apply (allwin3_spec tB 37 1 k allwin3_tB H1); lia.
  - apply (allwin3_spec L24 37 1 k allwin3_L24 H1); lia.
  - apply (allwin3_spec L204 37 1 k allwin3_L204 H1); lia.
Qed.

Theorem rthm_delimit_d2 : forall k : nat, (1 <= k)%nat -> (k <= 38)%nat ->
  d2 tA k <> 0%Z /\ d2 tB k <> 0%Z /\ d2 L24 k <> 0%Z /\ d2 L204 k <> 0%Z.
Proof.
  intros k H1 H2. repeat split.
  - apply (allwin2_spec tA 38 1 k allwin2_tA H1); lia.
  - apply (allwin2_spec tB 38 1 k allwin2_tB H1); lia.
  - apply (allwin2_spec L24 38 1 k allwin2_L24 H1); lia.
  - apply (allwin2_spec L204 38 1 k allwin2_L204 H1); lia.
Qed.

(* [unconditional] window-cover impossibility: an integer-coefficient       *)
(* polynomial of degree <= 2 covering a 4-window would force a vanishing    *)
(* third difference, contradicting the delimitation. Same for degree <= 1   *)
(* on 3-windows. No integrality is even needed: real coefficients already   *)
(* fail, so a fortiori the integer-coefficient form is not writable on any  *)
(* over-determined window of the tree-internal family. *)
Corollary no_deg2_win4_tA : forall (c0 c1 c2 : Z) (k : nat),
  (1 <= k)%nat -> (k <= 37)%nat ->
  tA k = pe2 c0 c1 c2 (Z.of_nat k) ->
  tA (S k) = pe2 c0 c1 c2 (Z.of_nat (S k)) ->
  tA (S (S k)) = pe2 c0 c1 c2 (Z.of_nat (S (S k))) ->
  tA (S (S (S k))) = pe2 c0 c1 c2 (Z.of_nat (S (S (S k)))) -> False.
Proof.
  intros c0 c1 c2 k H1 H2 V0 V1 V2 V3.
  apply (proj1 (rthm_delimit_d3 k H1 H2)).
  exact (d3_match_pe2 tA c0 c1 c2 k V0 V1 V2 V3).
Qed.

Corollary no_deg2_win4_tB : forall (c0 c1 c2 : Z) (k : nat),
  (1 <= k)%nat -> (k <= 37)%nat ->
  tB k = pe2 c0 c1 c2 (Z.of_nat k) ->
  tB (S k) = pe2 c0 c1 c2 (Z.of_nat (S k)) ->
  tB (S (S k)) = pe2 c0 c1 c2 (Z.of_nat (S (S k))) ->
  tB (S (S (S k))) = pe2 c0 c1 c2 (Z.of_nat (S (S (S k)))) -> False.
Proof.
  intros c0 c1 c2 k H1 H2 V0 V1 V2 V3.
  apply (proj1 (proj2 (rthm_delimit_d3 k H1 H2))).
  exact (d3_match_pe2 tB c0 c1 c2 k V0 V1 V2 V3).
Qed.

Corollary no_deg2_win4_L24 : forall (c0 c1 c2 : Z) (k : nat),
  (1 <= k)%nat -> (k <= 37)%nat ->
  L24 k = pe2 c0 c1 c2 (Z.of_nat k) ->
  L24 (S k) = pe2 c0 c1 c2 (Z.of_nat (S k)) ->
  L24 (S (S k)) = pe2 c0 c1 c2 (Z.of_nat (S (S k))) ->
  L24 (S (S (S k))) = pe2 c0 c1 c2 (Z.of_nat (S (S (S k)))) -> False.
Proof.
  intros c0 c1 c2 k H1 H2 V0 V1 V2 V3.
  apply (proj1 (proj2 (proj2 (rthm_delimit_d3 k H1 H2)))).
  exact (d3_match_pe2 L24 c0 c1 c2 k V0 V1 V2 V3).
Qed.

Corollary no_deg2_win4_L204 : forall (c0 c1 c2 : Z) (k : nat),
  (1 <= k)%nat -> (k <= 37)%nat ->
  L204 k = pe2 c0 c1 c2 (Z.of_nat k) ->
  L204 (S k) = pe2 c0 c1 c2 (Z.of_nat (S k)) ->
  L204 (S (S k)) = pe2 c0 c1 c2 (Z.of_nat (S (S k))) ->
  L204 (S (S (S k))) = pe2 c0 c1 c2 (Z.of_nat (S (S (S k)))) -> False.
Proof.
  intros c0 c1 c2 k H1 H2 V0 V1 V2 V3.
  apply (proj2 (proj2 (proj2 (rthm_delimit_d3 k H1 H2)))).
  exact (d3_match_pe2 L204 c0 c1 c2 k V0 V1 V2 V3).
Qed.

Corollary no_deg1_win3_tA : forall (c0 c1 : Z) (k : nat),
  (1 <= k)%nat -> (k <= 38)%nat ->
  tA k = c0 + c1 * Z.of_nat k ->
  tA (S k) = c0 + c1 * Z.of_nat (S k) ->
  tA (S (S k)) = c0 + c1 * Z.of_nat (S (S k)) -> False.
Proof.
  intros c0 c1 k H1 H2 V0 V1 V2.
  apply (proj1 (rthm_delimit_d2 k H1 H2)).
  exact (d2_match_pe1 tA c0 c1 k V0 V1 V2).
Qed.

Corollary no_deg1_win3_tB : forall (c0 c1 : Z) (k : nat),
  (1 <= k)%nat -> (k <= 38)%nat ->
  tB k = c0 + c1 * Z.of_nat k ->
  tB (S k) = c0 + c1 * Z.of_nat (S k) ->
  tB (S (S k)) = c0 + c1 * Z.of_nat (S (S k)) -> False.
Proof.
  intros c0 c1 k H1 H2 V0 V1 V2.
  apply (proj1 (proj2 (rthm_delimit_d2 k H1 H2))).
  exact (d2_match_pe1 tB c0 c1 k V0 V1 V2).
Qed.

Corollary no_deg1_win3_L24 : forall (c0 c1 : Z) (k : nat),
  (1 <= k)%nat -> (k <= 38)%nat ->
  L24 k = c0 + c1 * Z.of_nat k ->
  L24 (S k) = c0 + c1 * Z.of_nat (S k) ->
  L24 (S (S k)) = c0 + c1 * Z.of_nat (S (S k)) -> False.
Proof.
  intros c0 c1 k H1 H2 V0 V1 V2.
  apply (proj1 (proj2 (proj2 (rthm_delimit_d2 k H1 H2)))).
  exact (d2_match_pe1 L24 c0 c1 k V0 V1 V2).
Qed.

Corollary no_deg1_win3_L204 : forall (c0 c1 : Z) (k : nat),
  (1 <= k)%nat -> (k <= 38)%nat ->
  L204 k = c0 + c1 * Z.of_nat k ->
  L204 (S k) = c0 + c1 * Z.of_nat (S k) ->
  L204 (S (S k)) = c0 + c1 * Z.of_nat (S (S k)) -> False.
Proof.
  intros c0 c1 k H1 H2 V0 V1 V2.
  apply (proj2 (proj2 (proj2 (rthm_delimit_d2 k H1 H2)))).
  exact (d2_match_pe1 L204 c0 c1 k V0 V1 V2).
Qed.

(* ================================ *)
(* Section 7. The piecewise         *)
(* positive face: the exactly-      *)
(* determined integral fits that DO *)
(* exist (the honest downgrade,     *)
(* affirmative face).               *)
(* ================================ *)

(* [unconditional] halving lemma: twice anything is mod-2 zero. *)
Lemma mod2_double : forall z : Z, (2 * z) mod 2 = 0%Z.
Proof.
  intros z. replace (2 * z) with (0 + z * 2) by lia.
  rewrite Z_mod_plus_full. apply Zmod_0_l.
Qed.

(* [unconditional] the integrality condition for a degree <= 2 exact fit on *)
(* a 3-point window starting at k: the second difference must be even       *)
(* (any integer quadratic face has second difference 2*c2). *)
Lemma poly2_second_diff_mod : forall (c0 c1 c2 : Z) (k : nat),
  (pe2 c0 c1 c2 (Z.of_nat (S (S k))) - 2 * pe2 c0 c1 c2 (Z.of_nat (S k))
   + pe2 c0 c1 c2 (Z.of_nat k)) mod 2 = 0%Z.
Proof.
  intros c0 c1 c2 k.
  assert (Ho1 : Z.of_nat (S k) = Z.of_nat k + 1) by lia.
  assert (Ho2 : Z.of_nat (S (S k)) = Z.of_nat k + 2) by lia.
  assert (Hnum : (pe2 c0 c1 c2 (Z.of_nat (S (S k)))
                  - 2 * pe2 c0 c1 c2 (Z.of_nat (S k))
                  + pe2 c0 c1 c2 (Z.of_nat k)) = 2 * c2).
  { unfold pe2. rewrite Ho2, Ho1. ring. }
  rewrite Hnum. apply mod2_double.
Qed.

(* [unconditional] the family PASSES the condition at the first window      *)
(* (machine check): the mod-2 integrality test does NOT delimit 3-point     *)
(* windows. This is the preregistration D8 clause taking effect (its check  *)
(* shape was pre-registered with the wrong expected value and is recast     *)
(* here per that clause). *)
Example fit_cond_tA_123_pass : (tA 3%nat - 2 * tA 2%nat + tA 1%nat) mod 2 = 0%Z.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional] the concrete exactly-determined integral quadratic fit   *)
(* on window [1,3] of tA (coefficients from the battery census; the checks  *)
(* verify them at compile time, so a transcription slip fails to compile).  *)
Example intfit_window_tA_123 :
  tA 1%nat = pe2 454508628354928 (-681764481510568) 227255853178184 (Z.of_nat 1)
  /\ tA 2%nat = pe2 454508628354928 (-681764481510568) 227255853178184 (Z.of_nat 2)
  /\ tA 3%nat = pe2 454508628354928 (-681764481510568) 227255853178184 (Z.of_nat 3).
Proof. repeat split; vm_compute; reflexivity. Qed.

(* [unconditional] the SAME window refuses the next degree up: no degree    *)
(* <= 2 face covers the 4-window [1,4] (instance of no_deg2_win4_tA at      *)
(* k = 1, restated for the receipt reader). *)
Example nodeg2_win4_tA_at_1 :
  ~ (exists c0 c1 c2 : Z,
      tA 1%nat = pe2 c0 c1 c2 (Z.of_nat 1)
      /\ tA 2%nat = pe2 c0 c1 c2 (Z.of_nat 2)
      /\ tA 3%nat = pe2 c0 c1 c2 (Z.of_nat 3)
      /\ tA 4%nat = pe2 c0 c1 c2 (Z.of_nat 4)).
Proof.
  intros [c0 [c1 [c2 [V0 [V1 [V2 V3]]]]]].
  exact (no_deg2_win4_tA c0 c1 c2 1%nat ltac:(lia) ltac:(lia) V0 V1 V2 V3).
Qed.

(* ================================ *)
(* Section 8. The T1a/T1b faces     *)
(* (re-cast per calib.md 2.3;      *)
(* prior receipt wave-red32-010     *)
(* :866-883; dependency zero).      *)
(* ================================ *)

(* [unconditional] T1b rowbridge: the row-aligned skeleton value equals the *)
(* band index times the carrier value. *)
Lemma linform_rowbridge : forall (A B : nat -> Z) (p : Z) (q k : nat),
  linform (A k) (B k) p (Z.of_nat q) (Z.of_nat k)
  = Z.of_nat k * linformF A B p q k.
Proof.
  intros A B p q k. unfold linform, linformF. ring.
Qed.

(* [unconditional] T1a nonzero transfer: for k >= 1 the two faces are       *)
(* nonzero-equivalent (Z has no zero divisors). *)
Lemma linform_nz_transfer : forall (A B : nat -> Z) (p : Z) (q k : nat),
  (1 <= k)%nat -> linformF A B p q k <> 0 ->
  linform (A k) (B k) p (Z.of_nat q) (Z.of_nat k) <> 0.
Proof.
  intros A B p q k Hk Hnz. rewrite linform_rowbridge.
  intro Hcon. apply Z.mul_eq_0 in Hcon. destruct Hcon as [Hc|Hc].
  - exfalso. lia.
  - contradiction.
Qed.

(* [unconditional] skeleton band transfer at the primary anchor: the        *)
(* premise is the wave-red32-010 prior receipt hya_limb2_linform_nz_band    *)
(* (hya_limb2_nonzero.v:850-857), carried as an explicit statement premise  *)
(* (a plain implication, NOT re-proved here, NOT upgraded: the limb-2 body  *)
(* beyond the band stays open-problem-layer, calib T5). *)
Lemma skeleton_band_transfer_19_24 : forall k : nat, (1 <= k)%nat ->
  linformF tA tB 19 24 k <> 0%Z ->
  linform (tA k) (tB k) 19 (Z.of_nat 24) (Z.of_nat k) <> 0%Z.
Proof.
  intros k Hk. apply (linform_nz_transfer tA tB 19 24 k Hk).
Qed.

(* [unconditional] same at the secondary anchor. *)
Lemma skeleton_band_transfer_160_204 : forall k : nat, (1 <= k)%nat ->
  linformF tA tB 160 204 k <> 0%Z ->
  linform (tA k) (tB k) 160 (Z.of_nat 204) (Z.of_nat k) <> 0%Z.
Proof.
  intros k Hk. apply (linform_nz_transfer tA tB 160 204 k Hk).
Qed.

(* ================================ *)
(* Section 9. Machine witnesses     *)
(* and negative controls (three;    *)
(* at least two are required; each  *)
(* wrong claim must be rejected by  *)
(* the kernel while the file still  *)
(* compiles cleanly around it).     *)
(* ================================ *)

(* NC1: the band-global polynomial claim of degree <= 2 on the r/s pairs is *)
(* machine-refuted at the very first window (d3 tA 1 is nonzero). *)
Fail Check (eq_refl : d3 tA 1%nat = 0%Z).

(* NC2: degree <= 1 is refuted on the s-channel at the first window. *)
Fail Check (eq_refl : d2 tB 1%nat = 0%Z).

(* NC3: the toy zero set is exactly {3}; a second toy root claim at n = 4   *)
(* is machine-refuted (anti-mix guard: the toy is a demo family only). *)
Fail Check (eq_refl : Z.eqb (linformF toyA toyB 19 24 4%nat) 0 = true).

(* ================================ *)
(* Section 10. Four-proof receipt   *)
(* face: the main statements must   *)
(* print Closed.                    *)
(* ================================ *)

Print Assumptions lin_root_unique.
Print Assumptions quad_root_unique3.
Print Assumptions toy_zero_set_sub.
Print Assumptions toy_limb2_off_root.
Print Assumptions d2_poly1_zero.
Print Assumptions d3_poly2_zero.
Print Assumptions d2_match_pe1.
Print Assumptions d3_match_pe2.
Print Assumptions allwin2_spec.
Print Assumptions allwin3_spec.
Print Assumptions rthm_delimit_d2.
Print Assumptions rthm_delimit_d3.
Print Assumptions no_deg1_win3_tA.
Print Assumptions no_deg1_win3_tB.
Print Assumptions no_deg1_win3_L24.
Print Assumptions no_deg1_win3_L204.
Print Assumptions no_deg2_win4_tA.
Print Assumptions no_deg2_win4_tB.
Print Assumptions no_deg2_win4_L24.
Print Assumptions no_deg2_win4_L204.
Print Assumptions poly2_second_diff_mod.
Print Assumptions intfit_window_tA_123.
Print Assumptions linform_rowbridge.
Print Assumptions linform_nz_transfer.
Print Assumptions skeleton_band_transfer_19_24.
Print Assumptions skeleton_band_transfer_160_204.
