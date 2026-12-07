(* ===================================================================== *)
(* Module   : planb4_u4c3_freezewin_s2n18b                                *)
(* Mission.  The three per-point machine bites at the single point n = 18 *)
(*   feeding the k = 40 census assembly: the assembled integer readouts   *)
(*   A(18) and B(18) equal the frozen calibration table arms (Z.eqb       *)
(*   tests), and the antipodal Laurent pole lists agree pointwise         *)
(*   (zz_lqeqb test); each bite is a Set-carried leiblw_Id witness over   *)
(*   its boolean test, so a failing bite names its n.  Singleton-window   *)
(*   theorems (n pinned between 18 and 18 by Nat.leb judgment carriers)   *)
(*   feed the tie dispatch.                                               *)
(* Dependencies. LW0LeibWindow (leiblw_Id/leiblw_id_eq); Stdlib QArith,   *)
(*   Qcanon, ZArith, Arith, Bool, List, Lia.  The whole computational     *)
(*   chain (Gaussian-integer base, Q-polynomial kernels, Laurent series   *)
(*   division, lcm/Phi normalization, r/s assembly, frozen tables) is     *)
(*   inlined transparently, so the piece is self-contained.               *)
(* References. ZZ2020 Prop 1 and Lemmas 1-3, arXiv:1912.06345.            *)
(* Constructivity. Conclusion faces are Set carriers only (leiblw_Id      *)
(*   over boolean tests Z.eqb/zz_lqeqb/Nat.leb): no Prop component sits   *)
(*   inside any carrier, hence no Qlt-in-sigT mirror form is used and     *)
(*   nothing needs declaring.  Every definition is transparent            *)
(*   Defined/Fixpoint and no proof is closed opaquely (nothing is         *)
(*   stated as a pure Prop bridge).  Propositional reasoning              *)
(*   (Nat.eq_dec, Nat.leb_le, lia) stays inside proof bodies and feeds    *)
(*   carriers; each point bite closes with one vm_compute reduction on    *)
(*   the concrete data at n = 18, kernel-checked.                         *)
(* Build. coqc -native-compiler no -q -Q <Set live root> ""               *)
(*   planb4_u4c3_freezewin_s2n18b.v (Rocq 9.3.0).                         *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith QArith.Qcanon ZArith.ZArith.
From Stdlib Require Import Arith.Arith Bool.Bool List Lia.
Import ListNotations.
Require Import LW0LeibWindow.

(* ============================================================ *)
(* Section 1. Gaussian-integer base: Z-pairs with the two       *)
(* operations the linear-form bridge reads out (the principal   *)
(* parts of ZZ2020 Prop 1 run through powers of 4+2i and 6+2i). *)
(* ============================================================ *)

Record gz : Set := mkz { gre : Z ; gim : Z }.

Definition gz_one : gz := mkz 1 0.

Definition gz_mul (z w : gz) : gz :=
  mkz (gre z * gre w - gim z * gim w) (gre z * gim w + gim z * gre w).

Definition gnorm (z : gz) : Z := gre z * gre z + gim z * gim z.

Fixpoint gz_pow (z : gz) (j : nat) : gz :=
  match j with
  | O => gz_one
  | S k => gz_mul (gz_pow z k) z
  end.

(* Im[(a+bi)^(-j)] read divisively: -Im[(a+bi)^j] over (a^2+b^2)^j,
   numerator and denominator separated on Z, no Gaussian division. *)
Definition gz_im_neg_frac (e : gz) (j : nat) : Z * Z :=
  (Z.opp (gim (gz_pow e j)), gnorm (gz_pow e j)).

(* ============================================================ *)
(* Section 2. Q-polynomial kernels (list-Q coefficient tables,  *)
(* highest degree first; all transparent).                      *)
(* ============================================================ *)

Open Scope Q_scope.

(* drop leading zero coefficients, keeping at least one entry. *)
Fixpoint pdrop0 (p : list Q) : list Q :=
  match p with
  | nil => [0%Q]
  | c :: t => if Qeq_bool c 0 then pdrop0 t else p
  end.

Definition ptrim (p : list Q) : list Q := rev (pdrop0 (rev p)).

Fixpoint padd (p t : list Q) : list Q :=
  match p, t with
  | nil, _ => t
  | _, nil => p
  | x :: p', y :: t' => (x + y)%Q :: padd p' t'
  end.

Definition pscal (p : list Q) (c : Q) : list Q := map (fun x => (c * x)%Q) p.

Fixpoint pmul (p t : list Q) : list Q :=
  match p with
  | nil => nil
  | x :: p' => padd (pscal t x) (0%Q :: pmul p' t)
  end.

Fixpoint ppow (p : list Q) (k : nat) : list Q :=
  match k with
  | O => [1%Q]
  | S k' => pmul (ppow p k') p
  end.

(* aligned subtraction: the shorter side is zero-padded. *)
Fixpoint psub_align (p t : list Q) : list Q :=
  match p, t with
  | nil, _ => nil
  | x :: p', nil => x :: p'
  | x :: p', y :: t' => (x - y)%Q :: psub_align p' t'
  end.

(* leading coefficient (head of the reversed table). *)
Definition plast (p : list Q) : Q :=
  match rev p with nil => 0%Q | c :: _ => c end.

Definition pdroplast (p : list Q) : list Q := rev (tl (rev p)).

(* degree-gap long division: one quotient coefficient per step, the
   remainder physically shrinks; precondition plast den <> 0. *)
Fixpoint pdiv_go (den : list Q) (dd : Q) (k : nat) (rem : list Q)
  : list Q * list Q :=
  match k with
  | O => (nil, rem)
  | S k' =>
      if Nat.leb (length den) (length rem) then
        let s := (length rem - length den)%nat in
        let c := (nth (Nat.pred (length rem)) rem 0%Q / dd)%Q in
        let rem' := pdroplast (psub_align rem (app (repeat 0%Q s) (pscal den c))) in
        let (qs, r) := pdiv_go den dd k' rem' in
        (c :: qs, r)
      else (nil, rem)
  end.

(* quotient/remainder entry: the quotient is restored by rev + trim. *)
Definition pdivmod (num den : list Q) : list Q * list Q :=
  let (q, r) := pdiv_go den (plast den) (S (length num - length den)%nat) num in
  (ptrim (rev q), ptrim r).

(* shift scan: Horner accumulation of sum_k p_k wc_k, wc stepped by
   multiplication with lin; start acc = [0], wc = [1]. *)
Fixpoint pshift_go (lin p acc wc : list Q) : list Q :=
  match p with
  | nil => acc
  | coef :: t => pshift_go lin t (padd acc (pscal wc coef)) (pmul wc lin)
  end.

(* general shift: lin = [c;1] reads p(w + c). *)
Definition pshift_gen (p lin : list Q) : list Q := ptrim (pshift_go lin p [0%Q] [1%Q]).

(* the fixed family core: 5(x^4 + 6x^2 + 25) up to the x^{2n} factor
   lives in zz2_pQ, (25 - x^2) in zz2_pD. *)
Definition zz2_pQ : list Q := [0; 25; 0; 6; 0; 1].
Definition zz2_pD : list Q := [25; 0; -1].

(* ============================================================ *)
(* Section 3. The linear-form bridge over Q (ZZ2020 Prop 1).    *)
(* ============================================================ *)

(* finite index sum: sum_{k<n} f k. *)
Fixpoint zz_sumf (f : nat -> Q) (n : nat) : Q :=
  match n with
  | O => 0%Q
  | S k => (zz_sumf f k + f k)%Q
  end.

(* polynomial-part contribution: sum_k Pq_k Im[(-1+2i)^{k+1}] / (k+1). *)
Definition zz_phat (p : list Q) : Q :=
  zz_sumf (fun k => (nth k p 0%Q * ((gim (gz_pow (mkz (Z.opp 1) 2) (S k)) # 1)%Q)
                        / (Z.of_nat (S k) # 1)%Q)%Q) (length p).

(* principal part, j >= 1: sum -cs_j Im[e^{-j}] / j read through the
   divisive power table at the pole e. *)
Definition zz_princ (cs : list Q) (e : gz) (m : nat) : Q :=
  zz_sumf (fun jj => match jj with
                     | O => 0%Q
                     | S j => (nth (S j) cs 0%Q
                              * (((Z.opp (fst (gz_im_neg_frac e (S j)))) # 1)
                                 / ((snd (gz_im_neg_frac e (S j))) # 1))%Q
                              / (Z.of_nat (S j) # 1)%Q)%Q
                     end) (S m).

(* the bridge body: r channel = polynomial part + both principal parts
   at the poles 4+2i and 6+2i; s channel = the residue-position sum
   A_{n,0} + B_{n,0} over 8. *)
Definition zz_linform_r (p As Bs : list Q) (m : nat) : Q :=
  (zz_phat p + zz_princ As (mkz 4 2) m + zz_princ Bs (mkz 6 2) m)%Q.

Definition zz_linform_s (As Bs : list Q) : Q :=
  ((nth 0 As 0%Q + nth 0 Bs 0%Q) / 8)%Q.

(* pointwise boolean equality on Q lists (length-sensitive). *)
Fixpoint zz_lqeqb (l t : list Q) : bool :=
  match l, t with
  | nil, nil => true
  | x :: l', y :: t' => andb (Qeq_bool x y) (zz_lqeqb l' t')
  | _, _ => false
  end.

(* ============================================================ *)
(* Section 4. Laurent power-series division and the family      *)
(* faces of the A/B pole extraction (ZZ2020 Lemma 1).           *)
(* ============================================================ *)

(* tail update rem'(i) := rem(i+1) - a*den(i+1); absent entries read
   as 0 and every produced entry is Qred-normalized so per-step
   fraction sizes stay reduced. *)
Fixpoint planb4_g1_laur_sub_go (a : Q) (fuel : nat) (r d : list Q) : list Q :=
  match fuel with
  | O => nil
  | S f =>
      match r, d with
      | nil, nil => nil
      | nil, y :: d' => (Qred (0%Q - (a * y)%Q))%Q :: planb4_g1_laur_sub_go a f nil d'
      | x :: r', nil => x :: planb4_g1_laur_sub_go a f r' nil
      | x :: r', y :: d' => (Qred (x - (a * y)%Q))%Q :: planb4_g1_laur_sub_go a f r' d'
      end
  end.

Definition planb4_g1_laur_sub (a : Q) (r d : list Q) : list Q :=
  planb4_g1_laur_sub_go a (length r + length d)%nat r d.

(* stepper: one quotient coefficient per step, k steps total. *)
Fixpoint planb4_g1_laur_go (den : list Q) (d0 : Q) (k : nat) (rem : list Q)
  : list Q :=
  match k with
  | O => nil
  | S k' =>
      let a := (Qred (hd 0%Q rem / d0))%Q in
      a :: planb4_g1_laur_go den d0 k' (planb4_g1_laur_sub a (tl rem) (tl den))
  end.

(* main entry: the k leading power-series coefficients of num/den. *)
Definition planb4_g1_laur (num den : list Q) (k : nat) : list Q :=
  planb4_g1_laur_go den (hd 0%Q den) k num.

(* family faces: np = 5 x^{2n}(x^4+6x^2+25)^{2n}, dp = (25-x^2)^{3n+1},
   pq = the polynomial part, shp/shm = N(5-w), N(w-5), denw =
   (10-w)^{3n+1}; poleA/poleB read A_{n,j} = [w^{3n-j}](N(5-w)/
   (10-w)^{3n+1}) for j = 0..3n, highest w-power first. *)
Definition planb4_g1_np (n : nat) : list Q := pscal (ppow zz2_pQ (2 * n)%nat) 5%Q.
Definition planb4_g1_dp (n : nat) : list Q := ppow zz2_pD ((3 * n + 1)%nat).
Definition planb4_g1_pq (n : nat) : list Q :=
  fst (pdivmod (planb4_g1_np n) (planb4_g1_dp n)).
Definition planb4_g1_shp (n : nat) : list Q := pshift_gen (planb4_g1_np n) [5%Q; -1%Q].
Definition planb4_g1_shm (n : nat) : list Q := pshift_gen (planb4_g1_np n) [-5%Q; 1%Q].
Definition planb4_g1_denw (n : nat) : list Q := ppow [10%Q; -1%Q] ((3 * n + 1)%nat).

(* poleA/poleB: the Laurent series is let-bound once per face, so the
   per-j map reads one shared series instead of re-running the division
   for every j (pure let-hoisting; the value is unchanged). *)
Definition planb4_g1_poleA (n : nat) : list Q :=
  let LA := planb4_g1_laur (planb4_g1_shp n) (planb4_g1_denw n)
                   ((3 * n + 1)%nat) in
  map (fun j => nth ((3 * n - j)%nat) LA 0%Q)
      (seq 0 ((3 * n + 1)%nat)).

(* B channel, same structure at the antipode (numerator N(w-5)). *)
Definition planb4_g1_poleB (n : nat) : list Q :=
  let LB := planb4_g1_laur (planb4_g1_shm n) (planb4_g1_denw n)
                   ((3 * n + 1)%nat) in
  map (fun j => nth ((3 * n - j)%nat) LB 0%Q)
      (seq 0 ((3 * n + 1)%nat)).

(* ============================================================ *)
(* Section 5. The normalization face: the window product Phi_n  *)
(* and the split lcm L_n = lcm(1..4n) / Phi_n (ZZ2020           *)
(* Lemmas 2-3).                                                 *)
(* ============================================================ *)

(* trial-division primality: k > 1 and no divisor 2..k-1. *)
Fixpoint zz_nodiv_upto (k : Z) (d : nat) : bool :=
  match d with
  | O => true
  | S d' =>
      if Z.ltb (Z.of_nat (S d')) 2 then true
      else if Z.eqb (k mod Z.of_nat (S d')) 0 then false
      else zz_nodiv_upto k d'
  end.

Definition zz_primeb (k : nat) : bool :=
  andb (Nat.ltb 1 k) (zz_nodiv_upto (Z.of_nat k) (k - 1)%nat).

(* the window test on the fraction {n/p}: p prime, p > sqrt(3n)
   (as p*p > 3n), 1/2 <= {n/p} < 2/3 (as p <= 2(n mod p) and
   3(n mod p) < 2p). *)
Definition planb4_g1_pwin (n p : nat) : bool :=
  (5 <? p)%nat && (3 * n <? p * p)%nat && (p <=? 2 * (n mod p))%nat &&
  (3 * (n mod p) <? 2 * p)%nat.

Definition planb4_g1_primeb (p : nat) : bool := zz_primeb p.

Definition planb4_g1_inwin (n p : nat) : bool :=
  planb4_g1_primeb p && planb4_g1_pwin n p.

(* the window primes of n, enumerated over 7..2n (empty for n <= 3). *)
Definition planb4_g1_pwin_list (n : nat) : list nat :=
  filter (fun p => planb4_g1_inwin n p) (seq 7 ((2 * n - 6)%nat)).

(* Phi_n: the product of the window primes; empty window gives 1. *)
Definition planb4_g1_phi (n : nat) : Z :=
  fold_right (fun p acc => (acc * Z.of_nat p)%Z) 1%Z (planb4_g1_pwin_list n).

(* lcm(1..k) as a Z.lcm fold. *)
Definition planb4_g1_lcmt (k : nat) : Z :=
  fold_left Z.lcm (map Z.of_nat (seq 1 k)) 1%Z.

(* L_n = lcm(1..4n) / Phi_n; the division is exact on this family
   (each window prime divides the lcm and the primes are distinct). *)
Definition planb4_g1_ln (n : nat) : Z :=
  Z.div (planb4_g1_lcmt ((4 * n)%nat)) (planb4_g1_phi n).

(* ============================================================ *)
(* Section 6. The general-n r/s assembly and the Z-typed        *)
(* integer readouts A/B (ZZ2020 Prop 1).                        *)
(* ============================================================ *)

(* (-1)^(n+1): +1 on odd n, -1 on even n. *)
Definition planb4_g1_zsgn (n : nat) : Z :=
  if Nat.odd n then 1%Z else (-1)%Z.

(* r_n = (t_n + S_n)/2: the linear-form bridge fed by the Laurent
   family readouts. *)
Definition planb4_g1_r (n : nat) : Q :=
  zz_linform_r (planb4_g1_pq n) (planb4_g1_poleA n) (planb4_g1_poleB n)
    ((3 * n)%nat).

(* s_n = the residue-position sum = A_{n,0} + B_{n,0} over 8. *)
Definition planb4_g1_s (n : nat) : Q :=
  zz_linform_s (planb4_g1_poleA n) (planb4_g1_poleB n).

(* norm_n = L_n (-1)^(n+1) / 2^(floor(5n/2)-2); n >= 1 gives
   div2(5n) >= 2 so the nat subtraction is exact, n = 0 falls to
   the harmless 2^0. *)
Definition planb4_g1_norm (n : nat) : Q :=
  inject_Z (Z.mul (planb4_g1_ln n) (planb4_g1_zsgn n)) /
  inject_Z (Z.pow 2%Z (Z.of_nat (Nat.sub (Nat.div2 (5 * n)%nat) 2%nat))).

(* the Q-carried assembly channels: aq_n = norm_n r_n, bq_n = norm_n s_n. *)
Definition planb4_g1_aq (n : nat) : Q :=
  planb4_g1_norm n * planb4_g1_r n.

Definition planb4_g1_bq (n : nat) : Q :=
  planb4_g1_norm n * planb4_g1_s n.

(* the Z-typed cast: Qnum after Qred, behind the n = 0 -> 0 guard;
   out of the born window the guard returns 0 and no claim is made. *)
Definition planb4_g1_A : nat -> Z :=
  fun n => if Nat.eqb n 0 then 0%Z else Qnum (Qred (planb4_g1_aq n)).

Definition planb4_g1_B : nat -> Z :=
  fun n => if Nat.eqb n 0 then 0%Z else Qnum (Qred (planb4_g1_bq n)).

Close Scope Q_scope.

(* ============================================================ *)
(* Section 7. The frozen calibration tables A/B : nat -> Z      *)
(* (n = 1..40, the comparison targets of record; out-of-table   *)
(* points read 0).                                              *)
(* ============================================================ *)

Definition planb3_g1_A : nat -> Z :=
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

Definition planb3_g1_B : nat -> Z :=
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

(* ============================================================ *)
(* Section 8. The Set-carrier bite face at n = 18.              *)
(* ============================================================ *)

(* leiblw_Id elimination: read a Set identity judgment out as
   Leibniz equality (Prop elimination, always constructive;
   same shape as the landed lw5n_leib_id_eq). *)
Definition leiblw_id_inv {A : Type} {x y : A} (p : leiblw_Id x y) : x = y :=
  match p with
  | leiblw_id_intro _ => eq_refl
  end.

(* the three point bites, each closed by one vm_compute reduction on
   the concrete data at n = 18 (kernel-checked): the carrier
   typechecks only when the boolean test under leiblw_Id reduces to
   true. *)
Definition planb4_u4c3_A_pt_18 :
  leiblw_Id (Z.eqb (planb4_g1_A 18%nat) (planb3_g1_A 18%nat)) true.
Proof. apply leiblw_id_eq. vm_compute. reflexivity. Defined.

Definition planb4_u4c3_B_pt_18 :
  leiblw_Id (Z.eqb (planb4_g1_B 18%nat) (planb3_g1_B 18%nat)) true.
Proof. apply leiblw_id_eq. vm_compute. reflexivity. Defined.

Definition planb4_u4c3_sym_pt_18 :
  leiblw_Id (zz_lqeqb (planb4_g1_poleA 18%nat) (planb4_g1_poleB 18%nat)) true.
Proof. apply leiblw_id_eq. vm_compute. reflexivity. Defined.

(* the singleton-window theorems: the window face is carried by
   Nat.leb judgments in Set, the tie dispatch is propositional
   inside the proof body, and the n = 18 case reuses the point
   bites. *)
Theorem planb4_u4c3_A_rng_s2n18b :
  forall n : nat,
    leiblw_Id (Nat.leb 18%nat n) true -> leiblw_Id (Nat.leb n 18%nat) true ->
    leiblw_Id (Z.eqb (planb4_g1_A n) (planb3_g1_A n)) true.
Proof.
  intros n Hlo Hhi.
  apply leiblw_id_eq.
  destruct (Nat.eq_dec n 18%nat) as [Hn18 | Hne].
  - subst n. exact (leiblw_id_inv planb4_u4c3_A_pt_18).
  - exfalso.
    assert (Hb1 : (18 <= n)%nat)
      by (apply (proj1 (Nat.leb_le 18%nat n)); apply leiblw_id_inv; exact Hlo).
    assert (Hb2 : (n <= 18)%nat)
      by (apply (proj1 (Nat.leb_le n 18%nat)); apply leiblw_id_inv; exact Hhi).
    lia.
Defined.

Theorem planb4_u4c3_B_rng_s2n18b :
  forall n : nat,
    leiblw_Id (Nat.leb 18%nat n) true -> leiblw_Id (Nat.leb n 18%nat) true ->
    leiblw_Id (Z.eqb (planb4_g1_B n) (planb3_g1_B n)) true.
Proof.
  intros n Hlo Hhi.
  apply leiblw_id_eq.
  destruct (Nat.eq_dec n 18%nat) as [Hn18 | Hne].
  - subst n. exact (leiblw_id_inv planb4_u4c3_B_pt_18).
  - exfalso.
    assert (Hb1 : (18 <= n)%nat)
      by (apply (proj1 (Nat.leb_le 18%nat n)); apply leiblw_id_inv; exact Hlo).
    assert (Hb2 : (n <= 18)%nat)
      by (apply (proj1 (Nat.leb_le n 18%nat)); apply leiblw_id_inv; exact Hhi).
    lia.
Defined.

Theorem planb4_u4c3_sym_rng_s2n18b :
  forall n : nat,
    leiblw_Id (Nat.leb 18%nat n) true -> leiblw_Id (Nat.leb n 18%nat) true ->
    leiblw_Id (zz_lqeqb (planb4_g1_poleA n) (planb4_g1_poleB n)) true.
Proof.
  intros n Hlo Hhi.
  apply leiblw_id_eq.
  destruct (Nat.eq_dec n 18%nat) as [Hn18 | Hne].
  - subst n. exact (leiblw_id_inv planb4_u4c3_sym_pt_18).
  - exfalso.
    assert (Hb1 : (18 <= n)%nat)
      by (apply (proj1 (Nat.leb_le 18%nat n)); apply leiblw_id_inv; exact Hlo).
    assert (Hb2 : (n <= 18)%nat)
      by (apply (proj1 (Nat.leb_le n 18%nat)); apply leiblw_id_inv; exact Hhi).
    lia.
Defined.

(* ============================================================ *)
(* Section 9. Assumption audit.                                 *)
(* ============================================================ *)

Print Assumptions leiblw_id_inv.
Print Assumptions planb4_u4c3_A_pt_18.
Print Assumptions planb4_u4c3_B_pt_18.
Print Assumptions planb4_u4c3_sym_pt_18.
Print Assumptions planb4_u4c3_A_rng_s2n18b.
Print Assumptions planb4_u4c3_B_rng_s2n18b.
Print Assumptions planb4_u4c3_sym_rng_s2n18b.
