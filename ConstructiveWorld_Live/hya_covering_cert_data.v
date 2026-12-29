(* Mission. hya_covering_cert_data module (Zeng-side pi-normality batch
   SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library; local modules: hya_covering_cert planb3_g1_calib.
   References. pi-normality data packs (batch SETCI-RSI-MINT2-PI-ZENG);
     provenance: the Zeng-side pi-red32-003 output directory.
   Constructivity. scan-clean: admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Mission.        Certificate-backfill module of batch                      *)
(*                 SETCI-RSI-RED32-003. Module B of batch wave-red32-001     *)
(*                 (hya_covering_cert.v) left the certificate data OPEN;     *)
(*                 this module backfills it: the CERT verified band classes  *)
(*                 (the eleven forced-route extended bands k = 1..11 of      *)
(*                 CERT-1 plus the residual extension band k = 12 verified   *)
(*                 by stage 2 of batch SETCI-RSI-RED32-003) are              *)
(*                 instantiated as concrete certificate data literals        *)
(*                 against the checker, every checker vm_compute face        *)
(*                 passes, and each band gets a covering-interval bite at    *)
(*                 its first / middle / last samples. The parity certificate *)
(*                 [(2,0);(2,1)] at sweep                                    *)
(*                 period M = 2 tiles all of Z; with the per-class           *)
(*                 assumption discharged on the band's reduced pair          *)
(*                 (g_k even, h_k odd), the wave-red32-001 reliability       *)
(*                 theorem linform_nonzero_covered yields, for each band k   *)
(*                 at p = 1, the global statement g_k * n + h_k <> 0 for     *)
(*                 every n : Z (the unique bad rational of the band sits at  *)
(*                 q* = |h_k| / g_k > bhi_k outside every integer q since    *)
(*                 gcd(g_k, h_k) = 1 and |g_k| > 1).                         *)
(* Honest anchor.  Pi normality is NOT proven in this module or anywhere     *)
(*                 else in this certificate layer. The parity-certificate    *)
(*                 statement proven per band is the two-legged conditional   *)
(*                 theorem of the base module with both legs discharged on   *)
(*                 concrete data; it is a global nonvanishing statement      *)
(*                 about one linear form per band at p = 1, not a normality  *)
(*                 claim and not an all-p family claim. The p = 2..20 legs   *)
(*                 stay at the spot-check level of the batteries (readings, not theorems).  *)
(* Layer ledger.   Everything compiled below is receipt-layer material:      *)
(*                 concrete data literals plus vm_compute boolean faces      *)
(*                 plus twelve discharged theorem instances. Conjecture-     *)
(*                 layer talk (CERT upgrade, all-p face via the gcd/size     *)
(*                 implication chain, planb5 .vo compile debt) stays in      *)
(*                 comments only.                                            *)
(* Data provenance. Band tables transcribed from the following sources:      *)
(*                 planb5_hesc18_assembly.v:459-491 (blo/bhi/q3m k=1..11;    *)
(*                 q3m(12)=558241 at :479-491), :533-575 (dk/gk/hk k=1..11), *)
(*                 planb3_g1_calib.v:36-104 (A/B rows n=1..12, consumed      *)
(*                 read-only from the registered .vo and checked per band),  *)
(*                 clear-2/coq/clear2_resband_cert.v:47-53 (band-12          *)
(*                 d12=320/g12/h12, already three-way checked against the    *)
(*                 planb3 row 12 by the clear-2 module and re-checked here). *)
(*                 The q3m/bhi interval literals carry their own mechanical  *)
(*                 pin below (limb-1 window, limb-3 floor, floor             *)
(*                 minimality below the end, adjacency, tiling) because      *)
(*                 planb5_hesc18_assembly.vo is absent (source-only).        *)
(* Parity gate.    The reduced pairs satisfy g_k even and h_k odd for all    *)
(*                 k = 1..12 (pre-verified exactly off-tree; each cert_ok    *)
(*                 instance below is the mechanical proof). Hence the        *)
(*                 per-class assumption of the base module holds on both     *)
(*                 parity classes for B = h_k * p with p ODD; the theorem    *)
(*                 instances run p = 1. For even p the per-class assumption  *)
(*                 fails at residue 0 (h*p even) and no parity-shape         *)
(*                 certificate applies; even-p nonvanishing stays at the     *)
(*                 spot-check level inside the interval bites, honestly      *)
(*                 registered as readings.                                   *)
(* Negative controls. Six proven-false boolean faces: empty certificate,     *)
(*                 missing class, period mismatch, below-floor boundary,     *)
(*                 A12 tamper off-by-one, and the twin file                  *)
(*                 hya_covering_cert_data_negred.v (asserts the tampered     *)
(*                 bite as true; it must fail to compile, leaving no .vo).   *)
(* Dependencies.   Rocq Stdlib (Bool, List, Lia, ZArith) + two read-only     *)
(*                 Requires registered in the LIVE tree: planb3_g1_calib     *)
(*                 (frozen A/B rows) and hya_covering_cert (the wave-red32-  *)
(*                 001 checker and reliability theorem, .v md5               *)
(*                 7ca7bd3f0c9ab373abd0848405446fbb, order.txt:1417          *)
(*                 row 473). admission-free, no Assumption, no Skip,    *)
(*                 no Classical logic; no Section here (the base module's    *)
(*                 Section Hypotheses are discharged, not re-carried).       *)
(* References.     the OUT/pi-zeng pi-normality shared brief, sections 3-4   *)
(*                 (E-a anchor, Section-Hypothesis exception, four-receipt   *)
(*                 canon); wave-insight/verdict.md section 6 (CERT-1/CERT-2  *)
(*                 candidate ledger, the 441760-value residual gap);         *)
(*                 clear-1/findings/report.md sections 3-7 and               *)
(*                 clear-2/verdict.md sections 2-4 (band-12 verification).   *)
(* Build.          coqc -native-compiler no -q                               *)
(*                   -Q D:/ComplexAnalysis/ConstructiveWorld-Set/            *)
(*                      ConstructiveWorld_Live ""                            *)
(*                   hya_covering_cert_data.v                                *)
(*                 (Rocq 9.3.0, cpu_guard wrapped; the output .vo goes to    *)
(*                 the write directory of batch SETCI-RSI-RED32-003, while   *)
(*                 the LIVE tree is touched read-only via Require).          *)
(* ========================================================================= *)

From Stdlib Require Import Bool List Lia ZArith.
Import ListNotations.
Require Import planb3_g1_calib.
Require Import hya_covering_cert.
Open Scope Z_scope.

(* -- Shared certificate data: the parity certificate at period 2. -- *)

Definition cert2 : cert :=
  [pair (CMod 2) (CRes 0); pair (CMod 2) (CRes 1)].

Definition p20 : list Z := [1; 2; 3; 4; 5; 6; 7; 8; 9; 10;
                            11; 12; 13; 14; 15; 16; 17; 18; 19; 20].
Definition podd : list Z := [1; 3; 5; 7; 9; 11; 13; 15; 17; 19].

(* A middle sample of an interval: floor midpoint, documented as *a* *)
(* middle sample (floor division), not the exact midpoint claim.    *)
Definition bmid (lo hi : Z) : Z := (lo + hi) / 2.

(* -- Band data literals, k = 1..12. -- *)
(* bloK = q3m(K) (band lower endpoint = limb-3 floor), bhiK = band top;   *)
(* for K = 12 the top is the survey domain top 1000000.                   *)

Definition bd1 : Z := 8%Z.
Definition bd2 : Z := 32%Z.
Definition bd3 : Z := 2240%Z.
Definition bd4 : Z := 352%Z.
Definition bd5 : Z := 2688%Z.
Definition bd6 : Z := 32%Z.
Definition bd7 : Z := 160%Z.
Definition bd8 : Z := 17600%Z.
Definition bd9 : Z := 30464%Z.
Definition bd10 : Z := 512%Z.
Definition bd11 : Z := 128%Z.
Definition bd12 : Z := 320%Z.

Definition bg1 : Z := 2818%Z.
Definition bg2 : Z := 96188954%Z.
Definition bg3 : Z := 202909760012%Z.
Definition bg4 : Z := 11363042315305984%Z.
Definition bg5 : Z := 16454631467853697072832%Z.
Definition bg6 : Z := 7210732800456956809618314752%Z.
Definition bg7 : Z := 8419827893461487859350600476672%Z.
Definition bg8 : Z := 3869345558286928574831731815957397504%Z.
Definition bg9 : Z := 8806829371930926381963609226384365961216%Z.
Definition bg10 : Z := 2644791314655510283632140858092780624217325568%Z.
Definition bg11 : Z := 13880603067623515419652591507363337279452871413465088%Z.
Definition bg12 : Z := 3531406320244862010592482522917063660872527197416380694528%Z.

Definition bh1 : Z := (-897)%Z.
Definition bh2 : Z := (-30617895)%Z.
Definition bh3 : Z := (-64588182615)%Z.
Definition bh4 : Z := (-3616968706086645)%Z.
Definition bh5 : Z := (-5237671869728730747315)%Z.
Definition bh6 : Z := (-2295247537015180093651920615)%Z.
Definition bh7 : Z := (-2680114458454832168671987059975)%Z.
Definition bh8 : Z := (-1231650944264068208514063627819193845)%Z.
Definition bh9 : Z := (-2803300855019397860902949284200418731975)%Z.
Definition bh10 : Z := (-841863222347873579452565675390633469475782825)%Z.
Definition bh11 : Z := (-4418333182617616843296580418075545009457503490032575)%Z.
Definition bh12 : Z := (-1124081543865861057747943620325766694378428853700618900485)%Z.

Definition blo1 : Z := 1%Z.
Definition blo2 : Z := 3%Z.
Definition blo3 : Z := 8%Z.
Definition blo4 : Z := 26%Z.
Definition blo5 : Z := 90%Z.
Definition blo6 : Z := 314%Z.
Definition blo7 : Z := 1091%Z.
Definition blo8 : Z := 3797%Z.
Definition blo9 : Z := 13221%Z.
Definition blo10 : Z := 46038%Z.
Definition blo11 : Z := 160313%Z.
Definition blo12 : Z := 558241%Z.

Definition bhi1 : Z := 2%Z.
Definition bhi2 : Z := 7%Z.
Definition bhi3 : Z := 25%Z.
Definition bhi4 : Z := 89%Z.
Definition bhi5 : Z := 313%Z.
Definition bhi6 : Z := 1090%Z.
Definition bhi7 : Z := 3796%Z.
Definition bhi8 : Z := 13220%Z.
Definition bhi9 : Z := 46037%Z.
Definition bhi10 : Z := 160312%Z.
Definition bhi11 : Z := 558240%Z.
Definition bhi12 : Z := 1000000%Z.

(* -- Checker acceptance face (the parity certificate at period 2). -- *)

Example cert2_accept : cert_covers_complete cert2 2 = true.
Proof. vm_compute. reflexivity. Qed.

(* -- Negative controls: wrong certificate data yields false. -- *)
(* NC1: the empty certificate covers nothing.                        *)

Example nc_empty : cert_covers_complete [] 2 = false.
Proof. vm_compute. reflexivity. Qed.

(* NC2: one parity class misses the odd residue.                    *)

Example nc_missing_class :
  cert_covers_complete [pair (CMod 2) (CRes 0)] 2 = false.
Proof. vm_compute. reflexivity. Qed.

(* NC3: the sweep face would pass at M=2, but the period gate must  *)
(* reject when the sweep period does not match the class moduli.    *)

Example nc_period_mismatch : cert_covers_complete cert2 3 = false.
Proof. vm_compute. reflexivity. Qed.

(* NC4: the below-floor boundary data point: one step under the     *)
(* band-12 floor fails the limb-3 window (the honest gap boundary   *)
(* readout, proven false as a <= face).                            *)

Example nc_below_floor :
  Z.ltb (2 ^ 432) (35831808 ^ 2 * 558240 ^ 20) = false.
Proof. vm_compute. reflexivity. Qed.

(* NC5: tamper sentinel: an off-by-one in the band-12 split must    *)
(* fail the A-bite (the twin file asserts this face as true).       *)

Example nc_a12_tamper :
  Z.eqb (planb3_g1_A 12) (bd12 * bg12 + 1) = false.
Proof. vm_compute. reflexivity. Qed.

(* -- Interval structure faces: adjacency, tiling, sample ordering. -- *)

Example adjacency_all :
  (Z.eqb blo2 (bhi1 + 1)) && (Z.eqb blo3 (bhi2 + 1)) &&
  (Z.eqb blo4 (bhi3 + 1)) && (Z.eqb blo5 (bhi4 + 1)) &&
  (Z.eqb blo6 (bhi5 + 1)) && (Z.eqb blo7 (bhi6 + 1)) &&
  (Z.eqb blo8 (bhi7 + 1)) && (Z.eqb blo9 (bhi8 + 1)) &&
  (Z.eqb blo10 (bhi9 + 1)) && (Z.eqb blo11 (bhi10 + 1)) &&
  (Z.eqb blo12 (bhi11 + 1)) = true.
Proof. vm_compute. reflexivity. Qed.

Example tiling_face :
  (Z.eqb ((bhi1 - blo1 + 1) + (bhi2 - blo2 + 1) + (bhi3 - blo3 + 1) +
          (bhi4 - blo4 + 1) + (bhi5 - blo5 + 1) + (bhi6 - blo6 + 1) +
          (bhi7 - blo7 + 1) + (bhi8 - blo8 + 1) + (bhi9 - blo9 + 1) +
          (bhi10 - blo10 + 1) + (bhi11 - blo11 + 1) +
          (bhi12 - blo12 + 1)) 1000000) &&
  (Z.eqb ((bhi1 - blo1 + 1) + (bhi2 - blo2 + 1) + (bhi3 - blo3 + 1) +
          (bhi4 - blo4 + 1) + (bhi5 - blo5 + 1) + (bhi6 - blo6 + 1) +
          (bhi7 - blo7 + 1) + (bhi8 - blo8 + 1) + (bhi9 - blo9 + 1) +
          (bhi10 - blo10 + 1) + (bhi11 - blo11 + 1)) 558240) &&
  (Z.eqb (bhi12 - blo12 + 1) 441760) = true.
Proof. vm_compute. reflexivity. Qed.

Example sample_order_all :
  (Z.leb blo1 (bmid blo1 bhi1) && Z.leb (bmid blo1 bhi1) bhi1) &&
  (Z.leb blo2 (bmid blo2 bhi2) && Z.leb (bmid blo2 bhi2) bhi2) &&
  (Z.leb blo3 (bmid blo3 bhi3) && Z.leb (bmid blo3 bhi3) bhi3) &&
  (Z.leb blo4 (bmid blo4 bhi4) && Z.leb (bmid blo4 bhi4) bhi4) &&
  (Z.leb blo5 (bmid blo5 bhi5) && Z.leb (bmid blo5 bhi5) bhi5) &&
  (Z.leb blo6 (bmid blo6 bhi6) && Z.leb (bmid blo6 bhi6) bhi6) &&
  (Z.leb blo7 (bmid blo7 bhi7) && Z.leb (bmid blo7 bhi7) bhi7) &&
  (Z.leb blo8 (bmid blo8 bhi8) && Z.leb (bmid blo8 bhi8) bhi8) &&
  (Z.leb blo9 (bmid blo9 bhi9) && Z.leb (bmid blo9 bhi9) bhi9) &&
  (Z.leb blo10 (bmid blo10 bhi10) && Z.leb (bmid blo10 bhi10) bhi10) &&
  (Z.leb blo11 (bmid blo11 bhi11) && Z.leb (bmid blo11 bhi11) bhi11) &&
  (Z.leb blo12 (bmid blo12 bhi12) && Z.leb (bmid blo12 bhi12) bhi12) = true.
Proof. vm_compute. reflexivity. Qed.

(* Band-13 adaptive boundary: its floor starts beyond the survey    *)
(* top, so the twelve bands tile exactly [1, 1000000].              *)

Example band13_beyond : Z.ltb 1000000 1943905 = true.
Proof. vm_compute. reflexivity. Qed.

(* ======================== band 1 ======================== *)

Example b1_A_bite : Z.eqb (planb3_g1_A 1) (bd1 * bg1) = true.
Proof. vm_compute. reflexivity. Qed.

Example b1_B_bite : Z.eqb (planb3_g1_B 1) (bd1 * bh1) = true.
Proof. vm_compute. reflexivity. Qed.

Example b1_gcd_bite : Z.eqb (Z.gcd bg1 bh1) 1 = true.
Proof. vm_compute. reflexivity. Qed.

Example b1_limb1 : Z.leb (2 * bhi1) (2 ^ 2) = true.
Proof. vm_compute. reflexivity. Qed.

Example b1_limb3 : Z.leb (2 ^ 36) (35831808 ^ 2 * blo1 ^ 20) = true.
Proof. vm_compute. reflexivity. Qed.

Example b1_floor_minimal :
  Z.ltb (35831808 ^ 2 * (blo1 - 1) ^ 20) (2 ^ 36) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma b1_cert_ok :
  Forall (fun q => 0 < cmod_v (fst q) /\
               (linform bg1 (bh1 * 1) (cres_v (snd q)) mod cmod_v (fst q) <> 0))
         cert2.
Proof.
  apply Forall_cons.
  - split; [ vm_compute; reflexivity | vm_compute; lia ].
  - apply Forall_cons.
    + split; [ vm_compute; reflexivity | vm_compute; lia ].
    + exact (Forall_nil _).
Qed.

Theorem b1_nonzero : forall n : Z, linform bg1 (bh1 * 1) n <> 0.
Proof.
  apply (linform_nonzero_covered bg1 (bh1 * 1) cert2 2 b1_cert_ok cert2_accept).
Qed.

Example b1_interval_bite :
  forallb (fun q =>
    (cert_covers_shift cert2 (q mod 2) &&
     (forallb (fun p => (1 <=? Z.abs (bg1 * q + bh1 * p)) &&
                        (1 <=? Z.abs (planb3_g1_A 1 * q + planb3_g1_B 1 * p))) p20 &&
      forallb (fun p => negb ((bg1 * q + bh1 * p) mod 2 =? 0)) podd)))
    [blo1; bmid blo1 bhi1; bhi1] = true.
Proof. vm_compute. reflexivity. Qed.

(* ======================== band 2 ======================== *)

Example b2_A_bite : Z.eqb (planb3_g1_A 2) (bd2 * bg2) = true.
Proof. vm_compute. reflexivity. Qed.

Example b2_B_bite : Z.eqb (planb3_g1_B 2) (bd2 * bh2) = true.
Proof. vm_compute. reflexivity. Qed.

Example b2_gcd_bite : Z.eqb (Z.gcd bg2 bh2) 1 = true.
Proof. vm_compute. reflexivity. Qed.

Example b2_limb1 : Z.leb (2 * bhi2) (2 ^ 4) = true.
Proof. vm_compute. reflexivity. Qed.

Example b2_limb3 : Z.leb (2 ^ 72) (35831808 ^ 2 * blo2 ^ 20) = true.
Proof. vm_compute. reflexivity. Qed.

Example b2_floor_minimal :
  Z.ltb (35831808 ^ 2 * (blo2 - 1) ^ 20) (2 ^ 72) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma b2_cert_ok :
  Forall (fun q => 0 < cmod_v (fst q) /\
               (linform bg2 (bh2 * 1) (cres_v (snd q)) mod cmod_v (fst q) <> 0))
         cert2.
Proof.
  apply Forall_cons.
  - split; [ vm_compute; reflexivity | vm_compute; lia ].
  - apply Forall_cons.
    + split; [ vm_compute; reflexivity | vm_compute; lia ].
    + exact (Forall_nil _).
Qed.

Theorem b2_nonzero : forall n : Z, linform bg2 (bh2 * 1) n <> 0.
Proof.
  apply (linform_nonzero_covered bg2 (bh2 * 1) cert2 2 b2_cert_ok cert2_accept).
Qed.

Example b2_interval_bite :
  forallb (fun q =>
    (cert_covers_shift cert2 (q mod 2) &&
     (forallb (fun p => (1 <=? Z.abs (bg2 * q + bh2 * p)) &&
                        (1 <=? Z.abs (planb3_g1_A 2 * q + planb3_g1_B 2 * p))) p20 &&
      forallb (fun p => negb ((bg2 * q + bh2 * p) mod 2 =? 0)) podd)))
    [blo2; bmid blo2 bhi2; bhi2] = true.
Proof. vm_compute. reflexivity. Qed.

(* ======================== band 3 ======================== *)

Example b3_A_bite : Z.eqb (planb3_g1_A 3) (bd3 * bg3) = true.
Proof. vm_compute. reflexivity. Qed.

Example b3_B_bite : Z.eqb (planb3_g1_B 3) (bd3 * bh3) = true.
Proof. vm_compute. reflexivity. Qed.

Example b3_gcd_bite : Z.eqb (Z.gcd bg3 bh3) 1 = true.
Proof. vm_compute. reflexivity. Qed.

Example b3_limb1 : Z.leb (2 * bhi3) (2 ^ 6) = true.
Proof. vm_compute. reflexivity. Qed.

Example b3_limb3 : Z.leb (2 ^ 108) (35831808 ^ 2 * blo3 ^ 20) = true.
Proof. vm_compute. reflexivity. Qed.

Example b3_floor_minimal :
  Z.ltb (35831808 ^ 2 * (blo3 - 1) ^ 20) (2 ^ 108) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma b3_cert_ok :
  Forall (fun q => 0 < cmod_v (fst q) /\
               (linform bg3 (bh3 * 1) (cres_v (snd q)) mod cmod_v (fst q) <> 0))
         cert2.
Proof.
  apply Forall_cons.
  - split; [ vm_compute; reflexivity | vm_compute; lia ].
  - apply Forall_cons.
    + split; [ vm_compute; reflexivity | vm_compute; lia ].
    + exact (Forall_nil _).
Qed.

Theorem b3_nonzero : forall n : Z, linform bg3 (bh3 * 1) n <> 0.
Proof.
  apply (linform_nonzero_covered bg3 (bh3 * 1) cert2 2 b3_cert_ok cert2_accept).
Qed.

Example b3_interval_bite :
  forallb (fun q =>
    (cert_covers_shift cert2 (q mod 2) &&
     (forallb (fun p => (1 <=? Z.abs (bg3 * q + bh3 * p)) &&
                        (1 <=? Z.abs (planb3_g1_A 3 * q + planb3_g1_B 3 * p))) p20 &&
      forallb (fun p => negb ((bg3 * q + bh3 * p) mod 2 =? 0)) podd)))
    [blo3; bmid blo3 bhi3; bhi3] = true.
Proof. vm_compute. reflexivity. Qed.

(* ======================== band 4 ======================== *)

Example b4_A_bite : Z.eqb (planb3_g1_A 4) (bd4 * bg4) = true.
Proof. vm_compute. reflexivity. Qed.

Example b4_B_bite : Z.eqb (planb3_g1_B 4) (bd4 * bh4) = true.
Proof. vm_compute. reflexivity. Qed.

Example b4_gcd_bite : Z.eqb (Z.gcd bg4 bh4) 1 = true.
Proof. vm_compute. reflexivity. Qed.

Example b4_limb1 : Z.leb (2 * bhi4) (2 ^ 8) = true.
Proof. vm_compute. reflexivity. Qed.

Example b4_limb3 : Z.leb (2 ^ 144) (35831808 ^ 2 * blo4 ^ 20) = true.
Proof. vm_compute. reflexivity. Qed.

Example b4_floor_minimal :
  Z.ltb (35831808 ^ 2 * (blo4 - 1) ^ 20) (2 ^ 144) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma b4_cert_ok :
  Forall (fun q => 0 < cmod_v (fst q) /\
               (linform bg4 (bh4 * 1) (cres_v (snd q)) mod cmod_v (fst q) <> 0))
         cert2.
Proof.
  apply Forall_cons.
  - split; [ vm_compute; reflexivity | vm_compute; lia ].
  - apply Forall_cons.
    + split; [ vm_compute; reflexivity | vm_compute; lia ].
    + exact (Forall_nil _).
Qed.

Theorem b4_nonzero : forall n : Z, linform bg4 (bh4 * 1) n <> 0.
Proof.
  apply (linform_nonzero_covered bg4 (bh4 * 1) cert2 2 b4_cert_ok cert2_accept).
Qed.

Example b4_interval_bite :
  forallb (fun q =>
    (cert_covers_shift cert2 (q mod 2) &&
     (forallb (fun p => (1 <=? Z.abs (bg4 * q + bh4 * p)) &&
                        (1 <=? Z.abs (planb3_g1_A 4 * q + planb3_g1_B 4 * p))) p20 &&
      forallb (fun p => negb ((bg4 * q + bh4 * p) mod 2 =? 0)) podd)))
    [blo4; bmid blo4 bhi4; bhi4] = true.
Proof. vm_compute. reflexivity. Qed.

(* ======================== band 5 ======================== *)

Example b5_A_bite : Z.eqb (planb3_g1_A 5) (bd5 * bg5) = true.
Proof. vm_compute. reflexivity. Qed.

Example b5_B_bite : Z.eqb (planb3_g1_B 5) (bd5 * bh5) = true.
Proof. vm_compute. reflexivity. Qed.

Example b5_gcd_bite : Z.eqb (Z.gcd bg5 bh5) 1 = true.
Proof. vm_compute. reflexivity. Qed.

Example b5_limb1 : Z.leb (2 * bhi5) (2 ^ 10) = true.
Proof. vm_compute. reflexivity. Qed.

Example b5_limb3 : Z.leb (2 ^ 180) (35831808 ^ 2 * blo5 ^ 20) = true.
Proof. vm_compute. reflexivity. Qed.

Example b5_floor_minimal :
  Z.ltb (35831808 ^ 2 * (blo5 - 1) ^ 20) (2 ^ 180) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma b5_cert_ok :
  Forall (fun q => 0 < cmod_v (fst q) /\
               (linform bg5 (bh5 * 1) (cres_v (snd q)) mod cmod_v (fst q) <> 0))
         cert2.
Proof.
  apply Forall_cons.
  - split; [ vm_compute; reflexivity | vm_compute; lia ].
  - apply Forall_cons.
    + split; [ vm_compute; reflexivity | vm_compute; lia ].
    + exact (Forall_nil _).
Qed.

Theorem b5_nonzero : forall n : Z, linform bg5 (bh5 * 1) n <> 0.
Proof.
  apply (linform_nonzero_covered bg5 (bh5 * 1) cert2 2 b5_cert_ok cert2_accept).
Qed.

Example b5_interval_bite :
  forallb (fun q =>
    (cert_covers_shift cert2 (q mod 2) &&
     (forallb (fun p => (1 <=? Z.abs (bg5 * q + bh5 * p)) &&
                        (1 <=? Z.abs (planb3_g1_A 5 * q + planb3_g1_B 5 * p))) p20 &&
      forallb (fun p => negb ((bg5 * q + bh5 * p) mod 2 =? 0)) podd)))
    [blo5; bmid blo5 bhi5; bhi5] = true.
Proof. vm_compute. reflexivity. Qed.

(* ======================== band 6 ======================== *)

Example b6_A_bite : Z.eqb (planb3_g1_A 6) (bd6 * bg6) = true.
Proof. vm_compute. reflexivity. Qed.

Example b6_B_bite : Z.eqb (planb3_g1_B 6) (bd6 * bh6) = true.
Proof. vm_compute. reflexivity. Qed.

Example b6_gcd_bite : Z.eqb (Z.gcd bg6 bh6) 1 = true.
Proof. vm_compute. reflexivity. Qed.

Example b6_limb1 : Z.leb (2 * bhi6) (2 ^ 12) = true.
Proof. vm_compute. reflexivity. Qed.

Example b6_limb3 : Z.leb (2 ^ 216) (35831808 ^ 2 * blo6 ^ 20) = true.
Proof. vm_compute. reflexivity. Qed.

Example b6_floor_minimal :
  Z.ltb (35831808 ^ 2 * (blo6 - 1) ^ 20) (2 ^ 216) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma b6_cert_ok :
  Forall (fun q => 0 < cmod_v (fst q) /\
               (linform bg6 (bh6 * 1) (cres_v (snd q)) mod cmod_v (fst q) <> 0))
         cert2.
Proof.
  apply Forall_cons.
  - split; [ vm_compute; reflexivity | vm_compute; lia ].
  - apply Forall_cons.
    + split; [ vm_compute; reflexivity | vm_compute; lia ].
    + exact (Forall_nil _).
Qed.

Theorem b6_nonzero : forall n : Z, linform bg6 (bh6 * 1) n <> 0.
Proof.
  apply (linform_nonzero_covered bg6 (bh6 * 1) cert2 2 b6_cert_ok cert2_accept).
Qed.

Example b6_interval_bite :
  forallb (fun q =>
    (cert_covers_shift cert2 (q mod 2) &&
     (forallb (fun p => (1 <=? Z.abs (bg6 * q + bh6 * p)) &&
                        (1 <=? Z.abs (planb3_g1_A 6 * q + planb3_g1_B 6 * p))) p20 &&
      forallb (fun p => negb ((bg6 * q + bh6 * p) mod 2 =? 0)) podd)))
    [blo6; bmid blo6 bhi6; bhi6] = true.
Proof. vm_compute. reflexivity. Qed.

(* ======================== band 7 ======================== *)

Example b7_A_bite : Z.eqb (planb3_g1_A 7) (bd7 * bg7) = true.
Proof. vm_compute. reflexivity. Qed.

Example b7_B_bite : Z.eqb (planb3_g1_B 7) (bd7 * bh7) = true.
Proof. vm_compute. reflexivity. Qed.

Example b7_gcd_bite : Z.eqb (Z.gcd bg7 bh7) 1 = true.
Proof. vm_compute. reflexivity. Qed.

Example b7_limb1 : Z.leb (2 * bhi7) (2 ^ 14) = true.
Proof. vm_compute. reflexivity. Qed.

Example b7_limb3 : Z.leb (2 ^ 252) (35831808 ^ 2 * blo7 ^ 20) = true.
Proof. vm_compute. reflexivity. Qed.

Example b7_floor_minimal :
  Z.ltb (35831808 ^ 2 * (blo7 - 1) ^ 20) (2 ^ 252) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma b7_cert_ok :
  Forall (fun q => 0 < cmod_v (fst q) /\
               (linform bg7 (bh7 * 1) (cres_v (snd q)) mod cmod_v (fst q) <> 0))
         cert2.
Proof.
  apply Forall_cons.
  - split; [ vm_compute; reflexivity | vm_compute; lia ].
  - apply Forall_cons.
    + split; [ vm_compute; reflexivity | vm_compute; lia ].
    + exact (Forall_nil _).
Qed.

Theorem b7_nonzero : forall n : Z, linform bg7 (bh7 * 1) n <> 0.
Proof.
  apply (linform_nonzero_covered bg7 (bh7 * 1) cert2 2 b7_cert_ok cert2_accept).
Qed.

Example b7_interval_bite :
  forallb (fun q =>
    (cert_covers_shift cert2 (q mod 2) &&
     (forallb (fun p => (1 <=? Z.abs (bg7 * q + bh7 * p)) &&
                        (1 <=? Z.abs (planb3_g1_A 7 * q + planb3_g1_B 7 * p))) p20 &&
      forallb (fun p => negb ((bg7 * q + bh7 * p) mod 2 =? 0)) podd)))
    [blo7; bmid blo7 bhi7; bhi7] = true.
Proof. vm_compute. reflexivity. Qed.

(* ======================== band 8 ======================== *)

Example b8_A_bite : Z.eqb (planb3_g1_A 8) (bd8 * bg8) = true.
Proof. vm_compute. reflexivity. Qed.

Example b8_B_bite : Z.eqb (planb3_g1_B 8) (bd8 * bh8) = true.
Proof. vm_compute. reflexivity. Qed.

Example b8_gcd_bite : Z.eqb (Z.gcd bg8 bh8) 1 = true.
Proof. vm_compute. reflexivity. Qed.

Example b8_limb1 : Z.leb (2 * bhi8) (2 ^ 16) = true.
Proof. vm_compute. reflexivity. Qed.

Example b8_limb3 : Z.leb (2 ^ 288) (35831808 ^ 2 * blo8 ^ 20) = true.
Proof. vm_compute. reflexivity. Qed.

Example b8_floor_minimal :
  Z.ltb (35831808 ^ 2 * (blo8 - 1) ^ 20) (2 ^ 288) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma b8_cert_ok :
  Forall (fun q => 0 < cmod_v (fst q) /\
               (linform bg8 (bh8 * 1) (cres_v (snd q)) mod cmod_v (fst q) <> 0))
         cert2.
Proof.
  apply Forall_cons.
  - split; [ vm_compute; reflexivity | vm_compute; lia ].
  - apply Forall_cons.
    + split; [ vm_compute; reflexivity | vm_compute; lia ].
    + exact (Forall_nil _).
Qed.

Theorem b8_nonzero : forall n : Z, linform bg8 (bh8 * 1) n <> 0.
Proof.
  apply (linform_nonzero_covered bg8 (bh8 * 1) cert2 2 b8_cert_ok cert2_accept).
Qed.

Example b8_interval_bite :
  forallb (fun q =>
    (cert_covers_shift cert2 (q mod 2) &&
     (forallb (fun p => (1 <=? Z.abs (bg8 * q + bh8 * p)) &&
                        (1 <=? Z.abs (planb3_g1_A 8 * q + planb3_g1_B 8 * p))) p20 &&
      forallb (fun p => negb ((bg8 * q + bh8 * p) mod 2 =? 0)) podd)))
    [blo8; bmid blo8 bhi8; bhi8] = true.
Proof. vm_compute. reflexivity. Qed.

(* ======================== band 9 ======================== *)

Example b9_A_bite : Z.eqb (planb3_g1_A 9) (bd9 * bg9) = true.
Proof. vm_compute. reflexivity. Qed.

Example b9_B_bite : Z.eqb (planb3_g1_B 9) (bd9 * bh9) = true.
Proof. vm_compute. reflexivity. Qed.

Example b9_gcd_bite : Z.eqb (Z.gcd bg9 bh9) 1 = true.
Proof. vm_compute. reflexivity. Qed.

Example b9_limb1 : Z.leb (2 * bhi9) (2 ^ 18) = true.
Proof. vm_compute. reflexivity. Qed.

Example b9_limb3 : Z.leb (2 ^ 324) (35831808 ^ 2 * blo9 ^ 20) = true.
Proof. vm_compute. reflexivity. Qed.

Example b9_floor_minimal :
  Z.ltb (35831808 ^ 2 * (blo9 - 1) ^ 20) (2 ^ 324) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma b9_cert_ok :
  Forall (fun q => 0 < cmod_v (fst q) /\
               (linform bg9 (bh9 * 1) (cres_v (snd q)) mod cmod_v (fst q) <> 0))
         cert2.
Proof.
  apply Forall_cons.
  - split; [ vm_compute; reflexivity | vm_compute; lia ].
  - apply Forall_cons.
    + split; [ vm_compute; reflexivity | vm_compute; lia ].
    + exact (Forall_nil _).
Qed.

Theorem b9_nonzero : forall n : Z, linform bg9 (bh9 * 1) n <> 0.
Proof.
  apply (linform_nonzero_covered bg9 (bh9 * 1) cert2 2 b9_cert_ok cert2_accept).
Qed.

Example b9_interval_bite :
  forallb (fun q =>
    (cert_covers_shift cert2 (q mod 2) &&
     (forallb (fun p => (1 <=? Z.abs (bg9 * q + bh9 * p)) &&
                        (1 <=? Z.abs (planb3_g1_A 9 * q + planb3_g1_B 9 * p))) p20 &&
      forallb (fun p => negb ((bg9 * q + bh9 * p) mod 2 =? 0)) podd)))
    [blo9; bmid blo9 bhi9; bhi9] = true.
Proof. vm_compute. reflexivity. Qed.

(* ======================== band 10 ======================== *)

Example b10_A_bite : Z.eqb (planb3_g1_A 10) (bd10 * bg10) = true.
Proof. vm_compute. reflexivity. Qed.

Example b10_B_bite : Z.eqb (planb3_g1_B 10) (bd10 * bh10) = true.
Proof. vm_compute. reflexivity. Qed.

Example b10_gcd_bite : Z.eqb (Z.gcd bg10 bh10) 1 = true.
Proof. vm_compute. reflexivity. Qed.

Example b10_limb1 : Z.leb (2 * bhi10) (2 ^ 20) = true.
Proof. vm_compute. reflexivity. Qed.

Example b10_limb3 : Z.leb (2 ^ 360) (35831808 ^ 2 * blo10 ^ 20) = true.
Proof. vm_compute. reflexivity. Qed.

Example b10_floor_minimal :
  Z.ltb (35831808 ^ 2 * (blo10 - 1) ^ 20) (2 ^ 360) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma b10_cert_ok :
  Forall (fun q => 0 < cmod_v (fst q) /\
               (linform bg10 (bh10 * 1) (cres_v (snd q)) mod cmod_v (fst q) <> 0))
         cert2.
Proof.
  apply Forall_cons.
  - split; [ vm_compute; reflexivity | vm_compute; lia ].
  - apply Forall_cons.
    + split; [ vm_compute; reflexivity | vm_compute; lia ].
    + exact (Forall_nil _).
Qed.

Theorem b10_nonzero : forall n : Z, linform bg10 (bh10 * 1) n <> 0.
Proof.
  apply (linform_nonzero_covered bg10 (bh10 * 1) cert2 2 b10_cert_ok cert2_accept).
Qed.

Example b10_interval_bite :
  forallb (fun q =>
    (cert_covers_shift cert2 (q mod 2) &&
     (forallb (fun p => (1 <=? Z.abs (bg10 * q + bh10 * p)) &&
                        (1 <=? Z.abs (planb3_g1_A 10 * q + planb3_g1_B 10 * p))) p20 &&
      forallb (fun p => negb ((bg10 * q + bh10 * p) mod 2 =? 0)) podd)))
    [blo10; bmid blo10 bhi10; bhi10] = true.
Proof. vm_compute. reflexivity. Qed.

(* ======================== band 11 ======================== *)

Example b11_A_bite : Z.eqb (planb3_g1_A 11) (bd11 * bg11) = true.
Proof. vm_compute. reflexivity. Qed.

Example b11_B_bite : Z.eqb (planb3_g1_B 11) (bd11 * bh11) = true.
Proof. vm_compute. reflexivity. Qed.

Example b11_gcd_bite : Z.eqb (Z.gcd bg11 bh11) 1 = true.
Proof. vm_compute. reflexivity. Qed.

Example b11_limb1 : Z.leb (2 * bhi11) (2 ^ 22) = true.
Proof. vm_compute. reflexivity. Qed.

Example b11_limb3 : Z.leb (2 ^ 396) (35831808 ^ 2 * blo11 ^ 20) = true.
Proof. vm_compute. reflexivity. Qed.

Example b11_floor_minimal :
  Z.ltb (35831808 ^ 2 * (blo11 - 1) ^ 20) (2 ^ 396) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma b11_cert_ok :
  Forall (fun q => 0 < cmod_v (fst q) /\
               (linform bg11 (bh11 * 1) (cres_v (snd q)) mod cmod_v (fst q) <> 0))
         cert2.
Proof.
  apply Forall_cons.
  - split; [ vm_compute; reflexivity | vm_compute; lia ].
  - apply Forall_cons.
    + split; [ vm_compute; reflexivity | vm_compute; lia ].
    + exact (Forall_nil _).
Qed.

Theorem b11_nonzero : forall n : Z, linform bg11 (bh11 * 1) n <> 0.
Proof.
  apply (linform_nonzero_covered bg11 (bh11 * 1) cert2 2 b11_cert_ok cert2_accept).
Qed.

Example b11_interval_bite :
  forallb (fun q =>
    (cert_covers_shift cert2 (q mod 2) &&
     (forallb (fun p => (1 <=? Z.abs (bg11 * q + bh11 * p)) &&
                        (1 <=? Z.abs (planb3_g1_A 11 * q + planb3_g1_B 11 * p))) p20 &&
      forallb (fun p => negb ((bg11 * q + bh11 * p) mod 2 =? 0)) podd)))
    [blo11; bmid blo11 bhi11; bhi11] = true.
Proof. vm_compute. reflexivity. Qed.

(* ======================== band 12 (residual extension) ======================== *)

Example b12_A_bite : Z.eqb (planb3_g1_A 12) (bd12 * bg12) = true.
Proof. vm_compute. reflexivity. Qed.

Example b12_B_bite : Z.eqb (planb3_g1_B 12) (bd12 * bh12) = true.
Proof. vm_compute. reflexivity. Qed.

Example b12_gcd_bite : Z.eqb (Z.gcd bg12 bh12) 1 = true.
Proof. vm_compute. reflexivity. Qed.

Example b12_limb1 : Z.leb (2 * bhi12) (2 ^ 24) = true.
Proof. vm_compute. reflexivity. Qed.

Example b12_limb3 : Z.leb (2 ^ 432) (35831808 ^ 2 * blo12 ^ 20) = true.
Proof. vm_compute. reflexivity. Qed.

Example b12_floor_minimal :
  Z.ltb (35831808 ^ 2 * (blo12 - 1) ^ 20) (2 ^ 432) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma b12_cert_ok :
  Forall (fun q => 0 < cmod_v (fst q) /\
               (linform bg12 (bh12 * 1) (cres_v (snd q)) mod cmod_v (fst q) <> 0))
         cert2.
Proof.
  apply Forall_cons.
  - split; [ vm_compute; reflexivity | vm_compute; lia ].
  - apply Forall_cons.
    + split; [ vm_compute; reflexivity | vm_compute; lia ].
    + exact (Forall_nil _).
Qed.

Theorem b12_nonzero : forall n : Z, linform bg12 (bh12 * 1) n <> 0.
Proof.
  apply (linform_nonzero_covered bg12 (bh12 * 1) cert2 2 b12_cert_ok cert2_accept).
Qed.

Example b12_interval_bite :
  forallb (fun q =>
    (cert_covers_shift cert2 (q mod 2) &&
     (forallb (fun p => (1 <=? Z.abs (bg12 * q + bh12 * p)) &&
                        (1 <=? Z.abs (planb3_g1_A 12 * q + planb3_g1_B 12 * p))) p20 &&
      forallb (fun p => negb ((bg12 * q + bh12 * p) mod 2 =? 0)) podd)))
    [blo12; bmid blo12 bhi12; bhi12] = true.
Proof. vm_compute. reflexivity. Qed.

(* -- Four-certificate receipt face: assumption audit of every proof-     *)
(* -- bearing statement (10 shared + 9 x 12 per-band = 118 lines). --     *)

Print Assumptions cert2_accept.
Print Assumptions nc_empty.
Print Assumptions nc_missing_class.
Print Assumptions nc_period_mismatch.
Print Assumptions nc_below_floor.
Print Assumptions nc_a12_tamper.
Print Assumptions adjacency_all.
Print Assumptions tiling_face.
Print Assumptions sample_order_all.
Print Assumptions band13_beyond.
Print Assumptions b1_A_bite.
Print Assumptions b1_B_bite.
Print Assumptions b1_gcd_bite.
Print Assumptions b1_limb1.
Print Assumptions b1_limb3.
Print Assumptions b1_floor_minimal.
Print Assumptions b1_cert_ok.
Print Assumptions b1_nonzero.
Print Assumptions b1_interval_bite.
Print Assumptions b2_A_bite.
Print Assumptions b2_B_bite.
Print Assumptions b2_gcd_bite.
Print Assumptions b2_limb1.
Print Assumptions b2_limb3.
Print Assumptions b2_floor_minimal.
Print Assumptions b2_cert_ok.
Print Assumptions b2_nonzero.
Print Assumptions b2_interval_bite.
Print Assumptions b3_A_bite.
Print Assumptions b3_B_bite.
Print Assumptions b3_gcd_bite.
Print Assumptions b3_limb1.
Print Assumptions b3_limb3.
Print Assumptions b3_floor_minimal.
Print Assumptions b3_cert_ok.
Print Assumptions b3_nonzero.
Print Assumptions b3_interval_bite.
Print Assumptions b4_A_bite.
Print Assumptions b4_B_bite.
Print Assumptions b4_gcd_bite.
Print Assumptions b4_limb1.
Print Assumptions b4_limb3.
Print Assumptions b4_floor_minimal.
Print Assumptions b4_cert_ok.
Print Assumptions b4_nonzero.
Print Assumptions b4_interval_bite.
Print Assumptions b5_A_bite.
Print Assumptions b5_B_bite.
Print Assumptions b5_gcd_bite.
Print Assumptions b5_limb1.
Print Assumptions b5_limb3.
Print Assumptions b5_floor_minimal.
Print Assumptions b5_cert_ok.
Print Assumptions b5_nonzero.
Print Assumptions b5_interval_bite.
Print Assumptions b6_A_bite.
Print Assumptions b6_B_bite.
Print Assumptions b6_gcd_bite.
Print Assumptions b6_limb1.
Print Assumptions b6_limb3.
Print Assumptions b6_floor_minimal.
Print Assumptions b6_cert_ok.
Print Assumptions b6_nonzero.
Print Assumptions b6_interval_bite.
Print Assumptions b7_A_bite.
Print Assumptions b7_B_bite.
Print Assumptions b7_gcd_bite.
Print Assumptions b7_limb1.
Print Assumptions b7_limb3.
Print Assumptions b7_floor_minimal.
Print Assumptions b7_cert_ok.
Print Assumptions b7_nonzero.
Print Assumptions b7_interval_bite.
Print Assumptions b8_A_bite.
Print Assumptions b8_B_bite.
Print Assumptions b8_gcd_bite.
Print Assumptions b8_limb1.
Print Assumptions b8_limb3.
Print Assumptions b8_floor_minimal.
Print Assumptions b8_cert_ok.
Print Assumptions b8_nonzero.
Print Assumptions b8_interval_bite.
Print Assumptions b9_A_bite.
Print Assumptions b9_B_bite.
Print Assumptions b9_gcd_bite.
Print Assumptions b9_limb1.
Print Assumptions b9_limb3.
Print Assumptions b9_floor_minimal.
Print Assumptions b9_cert_ok.
Print Assumptions b9_nonzero.
Print Assumptions b9_interval_bite.
Print Assumptions b10_A_bite.
Print Assumptions b10_B_bite.
Print Assumptions b10_gcd_bite.
Print Assumptions b10_limb1.
Print Assumptions b10_limb3.
Print Assumptions b10_floor_minimal.
Print Assumptions b10_cert_ok.
Print Assumptions b10_nonzero.
Print Assumptions b10_interval_bite.
Print Assumptions b11_A_bite.
Print Assumptions b11_B_bite.
Print Assumptions b11_gcd_bite.
Print Assumptions b11_limb1.
Print Assumptions b11_limb3.
Print Assumptions b11_floor_minimal.
Print Assumptions b11_cert_ok.
Print Assumptions b11_nonzero.
Print Assumptions b11_interval_bite.
Print Assumptions b12_A_bite.
Print Assumptions b12_B_bite.
Print Assumptions b12_gcd_bite.
Print Assumptions b12_limb1.
Print Assumptions b12_limb3.
Print Assumptions b12_floor_minimal.
Print Assumptions b12_cert_ok.
Print Assumptions b12_nonzero.
Print Assumptions b12_interval_bite.
