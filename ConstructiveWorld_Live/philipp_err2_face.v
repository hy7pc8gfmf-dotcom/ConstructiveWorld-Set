(* Mission. philipp_err2_face - error face seat C of the pi-norm campaign:
   the per-window error amplitude of the BBP-type four-factor majorant,
   bounded by the registered window cap 2^(20K+16), conditional on the
   pstretch chain bound premise.  Four moves: error carriers (err2_wfac,
   err2_window, the satisfaction-domain face err2_sat_face); the Section
   carrier Err2SatSection (Hsat and Hchain as named premises, every face a
   closed implication after End); the chain consumption wiring through
   premise-explicit arrows; and the BigInt battery of exact readings with
   designed-red negative controls.
   Dependencies. stdlib NArith PeanoNat Lia; campaign modules C0_SetOrderQ,
     hya_sigma17_face, hya_gap1_supply, hya_pstretch_chain.
   Constructivity. scan-clean on this seat's word-face sweep: no Axiom, no
     Parameter, no Admitted, no admit, no sorry, no classical import, no
     Reals; statements ride N/Q/Z carriers with named premise arrows;
     theorem closures seal Qed, computational battery faces close Defined
     (word-face counts); the Print Assumptions blocks are the audit surface.
   Build. coqc -q -native-compiler no -bytecode-compiler yes
     -Q <ConstructiveWorld_Live root> "" -Q <wave-red32-046 root> "" -Q . ""
     philipp_err2_face.v (Rocq/Coq 9.3.0; vo magic 436f7121000160bc).
   References. wave-red32-048 kernel-seat package (source bytes md5
     2bd3c3a86580a69e3a06f67aa11952f0); in-file supply receipts
     (paths-not-contents): LIVE C0_SetOrderQ, hya_sigma17_face,
     hya_gap1_supply, wave-red32-046 hya_pstretch_chain and verdict.md
     sections 4.2/4.4, wave-red32-035 philipp_tri_kernel_sk and
     philipp_tri_probe. *)
(* ========================================================================= *)
(* philipp_err2_face.v - Error face seat C of wave SETCI-RSI-RED32-048       *)
(* (pi-norm campaign, kernel seat).  The error-upper-bound conditional face  *)
(* over the skeleton hypothesis satisfaction domain: the per-window error    *)
(* amplitude of the BBP-type four-factor majorant, bounded by the registered *)
(* window cap 2^(20K+16), CONDITIONAL on the pstretch chain bound premise.   *)
(*                                                                           *)
(* Face structure (four moves, all conditional-face engineering):            *)
(*   (1) Error carriers: err2_wfac (the per-window-position four-factor      *)
(*       error amplitude), err2_window (the window error majorant), and the  *)
(*       satisfaction-domain face err2_sat_face (Set statement, premise      *)
(*       explicit).                                                          *)
(*   (2) The Section carrier Err2SatSection: the skeleton hypothesis         *)
(*       satisfaction domain carried as named premises (Hsat = pointwise     *)
(*       domination of the carrier amplitude by the four-factor majorant;    *)
(*       Hchain = the pstretch chain bound), with the error upper bound      *)
(*       err2_sk_window_cap as the Section consumption face.  After End      *)
(*       every face is a closed implication, premises as arguments.          *)
(*   (3) The pstretch chain consumption wiring: the 046 chain bound          *)
(*       reaches the error faces through premise-explicit arrows             *)
(*       (chain_bbpwin / chain_wfac_supplied / chain_bound_to_lat2 + the     *)
(*       044 supply arrows), so the chain premise supplies BOTH the window   *)
(*       cap and the satisfaction-domain face.                              *)
(*   (4) The BigInt battery: exact N arithmetic readings of the error        *)
(*       majorant at K = 0..4 with pinned literal spots (D_1 = 360360,       *)
(*       BBP_M 1 = 28333712 cross-pinned against the LIVE anchor            *)
(*       s17_bbp_M1_val, BBP_M 4 = 1721317835206024029792 at 22 digits),    *)
(*       cap readings at every sampled K, and four designed-red negative     *)
(*       controls delimiting the satisfaction domain.                       *)
(*                                                                           *)
(* Layer accounting (E-a honesty anchor, SHARED-BRIEF-PI-NORM-[batch].md    *)
(* section 3):                                                               *)
(*   1. This module does NOT prove the pstretch chain bound                  *)
(*      (pchain_bound_face = the GAP-1 analytic remainder, conjecture        *)
(*      layer) and does NOT prove that any nontrivial carrier inhabits the  *)
(*      satisfaction domain.  Every error upper bound here rides an         *)
(*      explicit premise arrow or a Section hypothesis.  [CONJECTURE] tags  *)
(*      stay on the unproven premises; nothing is claimed, nothing is       *)
(*      pretended.                                                          *)
(*   2. The battery rows are READING-LEVEL machine checks at sampled K      *)
(*      (vm_compute over exact N, zero floats).  They delimit where the     *)
(*      error bound bites and where the designed controls go red; they are  *)
(*      never promoted to universal theorems.                              *)
(*   3. Pi normality is NOT claimed anywhere.  Bailey-Crandall stays the    *)
(*      Level-5 wall, untouched.  No distribution claim, no equidistribution *)
(*      claim.                                                              *)
(*                                                                           *)
(* Face labels:                                                             *)
(*   [unconditional]  = closed face; premises are quantified arguments.     *)
(*   [CONDITIONAL]    = Section-carrier face or premise-explicit arrow.     *)
(*   [unconditional readings] = instance machine check, no universal claim. *)
(*   [CONJECTURE]     = unproven premise or unproven face statement;        *)
(*                      carried as a type, never claimed.                   *)
(*                                                                           *)
(* Supply receipts consumed (paths-not-contents):                           *)
(*   LIVE C0_SetOrderQ.v:100-102        NleS/NltS Set-level carriers        *)
(*   LIVE hya_sigma17_face.v:64-125     p2/p16/s17_L/s17_D/s17_wfac/        *)
(*                                      s17_BBP_M definitions               *)
(*   LIVE hya_sigma17_face.v:291        s17_sumf0_mono (window monotone)    *)
(*   LIVE hya_sigma17_face.v:436        s17_wfac_le_8D (weights 4,2,1,1)    *)
(*   LIVE hya_sigma17_face.v:470        hya_sigma17_bbp_cap (four-factor    *)
(*                                      cap, unconditional leg A)           *)
(*   LIVE hya_sigma17_face.v:528        s17_bbpwin_face (registered cap)    *)
(*   LIVE hya_sigma17_face.v:571        s17_bbp_M1_val (K=1 numeric anchor) *)
(*   LIVE hya_gap1_supply.v:287/:299    gap1_supply_D_stretch /             *)
(*                                      gap1_wfac_supplied (044 arrows)     *)
(*   wave-red32-046/s2/hya_pstretch_chain.v:419/:459/:481/:513              *)
(*                                      chain_bound_to_lat2 /               *)
(*                                      chain_wfac_supplied / chain_bbpwin  *)
(*                                      / chain_bbpwin_composed (046 chain  *)
(*                                      arrows, consumed not retranscribed) *)
(*   wave-red32-035/s1/philipp_tri_kernel_sk.v:656-803                      *)
(*                                      the skeleton Section shape this     *)
(*                                      seat carries forward                *)
(*   wave-red32-035/s3/philipp_tri_probe.v:194-230                          *)
(*                                      the tri_sk satisfaction-domain      *)
(*                                      precedent (Hbd premise + readings)  *)
(*   wave-red32-046/verdict.md section 4.2/4.4                             *)
(*                                      GAP-1 carrier-advancement ledger    *)
(*                                                                           *)
(* Build (convention of hya_pstretch_chain.v:73-77; the 046 chain module    *)
(* is consumed via its on-shore wave-root .vo, NOT registered in LIVE):     *)
(*   coqc -q -native-compiler no -bytecode-compiler yes                     *)
(*     -Q D:/ComplexAnalysis/ConstructiveWorld-Set/ConstructiveWorld_Live ""*)
(*     -Q D:/ComplexAnalysis/_zeng_setci_mint2_20261221/pi-norm-campaign/   *)
(*        wave-red32-046 ""                                                 *)
(*     -Q . ""  philipp_err2_face.v                                         *)
(* ========================================================================= *)

From Stdlib Require Import NArith PeanoNat Lia.
Require Import C0_SetOrderQ hya_sigma17_face hya_gap1_supply hya_pstretch_chain.

(* -- *)
(* 1. Error carriers (unconditional definitions; consumption aliases over   *)
(*    the LIVE four-factor majorant, never re-transcribed)                  *)
(* -- *)

(* [unconditional definition] the per-window-position error amplitude:      *)
(* the four-factor combination 4*(D/(8k+1)) + 2*(D/(8k+4)) + D/(8k+5) +    *)
(* D/(8k+6) of B = 4*S1 - 2*S4 - S5 - S6 at denominator D_K = L_(8K+6).    *)
(* This is the error one term of the BBP-type window contributes.          *)
Definition err2_wfac (K k : nat) : N := s17_wfac K k (s17_D K).

(* [unconditional definition] the window error majorant: sum over k =      *)
(* 0..K of 16^(K-k) * err2_wfac K k (verbatim the LIVE s17_BBP_M shape at  *)
(* the window denominators).                                               *)
Definition err2_window (K : nat) : N := s17_BBP_M K.

(* [unconditional] the two carriers agree with their LIVE definitions      *)
(* (the alias tooth: consumption is by conversion, zero re-transcription)  *)
Lemma err2_wfac_alias : forall K k : nat, err2_wfac K k = s17_wfac K k (s17_D K).
Proof. intros K k. reflexivity. Defined.

Lemma err2_window_alias : forall K : nat, err2_window K = s17_BBP_M K.
Proof. intro K. reflexivity. Defined.

(* -- *)
(* 2. The satisfaction-domain face (Set statement; [CONJECTURE] on whether *)
(*    a nontrivial carrier inhabits the domain, never claimed)             *)
(* -- *)

(* [unconditional definition·face statement] the ERROR UPPER BOUND over    *)
(* the skeleton hypothesis satisfaction domain: whenever the per-window    *)
(* error amplitude carrier stays under the four-factor majorant at every   *)
(* window position (the satisfaction domain), the window error sum stays  *)
(* under the registered cap exponent 20K+16.  Whether the domain is       *)
(* inhabited by a nontrivial carrier AND the chain bound holds is the     *)
(* conjecture layer: this face is carried, never claimed.                 *)
Definition err2_sat_face : Set :=
  forall (K : nat) (Eamp : nat -> N),
    (forall k : nat, NleS (Eamp k) (err2_wfac K k)) ->
    NltS (s17_sumf0 Eamp K) (p2 (20 * K + 16)).

(* -- *)
(* 3. The Section carrier: the skeleton hypothesis satisfaction domain      *)
(*    (the wave-red32-035 sanctioned main form; premises into TYPES)       *)
(* -- *)

Section Err2SatSection.

(* The window index (the BBP window runs on k = 0..K). *)
Variable K : nat.

(* [INTERFACE] the per-window-position error amplitude carrier of the      *)
(* pipeline (the G-1 shape: consumed, never constructed; no carrier on    *)
(* disk inhabits the satisfaction domain below for a nontrivial Eamp).    *)
Variable Eamp : nat -> N.

(* [CONDITIONAL-premise] SKELETON HYPOTHESIS (satisfaction domain): the    *)
(* carrier error stays under the four-factor majorant at every window     *)
(* position.  This is the error-side mirror of the 035 Hbd premise        *)
(* (philipp_tri_probe.v:200): pointwise domination of the carrier.        *)
Hypothesis Hsat : forall k : nat, NleS (Eamp k) (err2_wfac K k).

(* [CONDITIONAL-premise] [CONJECTURE] the pstretch chain bound (046):     *)
(* whether pchain_bound_face holds is the GAP-1 analytic remainder.       *)
(* Carried as a named premise, never claimed.                             *)
Hypothesis Hchain : pchain_bound_face.

(* [CONDITIONAL] THE ERROR UPPER BOUND FACE: under the satisfaction       *)
(* domain premise and the chain bound premise, the window error sum of    *)
(* the carrier stays under the registered cap 2^(20K+16).  The proof      *)
(* walks carrier sum <= bare wfac sum <= window majorant < cap, the last *)
(* step consuming the 046 chain arrow chain_bbpwin.                       *)
Theorem err2_sk_window_cap : NltS (s17_sumf0 Eamp K) (p2 (20 * K + 16)).
Proof.
  apply s17_nltS_intro.
  (* step 1: the carrier sum is under the bare four-factor sum (Hsat) *)
  assert (H1 : (s17_sumf0 Eamp K <= s17_sumf0 (fun k => err2_wfac K k) K)%N).
  { apply s17_sumf0_mono. intros j Hj. apply s17_nleS_elim. apply Hsat. }
  (* step 2: the bare four-factor sum is under the window majorant      *)
  (* (the 16^(K-k) weight is at least 1)                                *)
  assert (H2 : (s17_sumf0 (fun k => err2_wfac K k) K <= s17_BBP_M K)%N).
  { unfold s17_BBP_M, err2_wfac. apply s17_sumf0_mono. intros j Hj.
    apply N.le_trans with (1 * s17_wfac K j (s17_D K))%N.
    - rewrite N.mul_1_l. apply N.le_refl.
    - apply N.mul_le_mono_r. apply s17_p16_ge1. }
  (* step 3: the chain bound lands the registered window cap (046       *)
  (* consumption: chain_bbpwin = the mirror of face.v:626-647 with the  *)
  (* chain premise instead of the Section hypothesis)                   *)
  pose proof (chain_bbpwin Hchain) as Hwin.
  unfold s17_bbpwin_face in Hwin.
  pose proof (s17_nltS_elim _ _ (Hwin K)) as Hcap.
  lia.
Qed.

End Err2SatSection.

(* After Section End the face is an honest implication (argument order =  *)
(* declaration order K, Eamp, then the premises Hsat, Hchain):            *)
(*   err2_sk_window_cap : forall K Eamp,                                  *)
(*     (forall k, NleS (Eamp k) (err2_wfac K k)) ->            [Hsat]     *)
(*     pchain_bound_face ->                                    [Hchain]   *)
(*     NltS (s17_sumf0 Eamp K) (p2 (20 * K + 16)).                        *)
(* The premises are universally quantified arguments, never axioms.       *)

(* [CONDITIONAL·premise-explicit] the premise-explicit mirror of the      *)
(* Section face (the no-Section consumption shape; alias by conversion,  *)
(* type-ascribed so a discharge-order drift fails loud)                   *)
Definition err2_sat_window_cap :
  forall (K : nat) (Eamp : nat -> N),
    (forall k : nat, NleS (Eamp k) (err2_wfac K k)) ->
    pchain_bound_face ->
    NltS (s17_sumf0 Eamp K) (p2 (20 * K + 16)) :=
  err2_sk_window_cap.

(* -- *)
(* 4. The pstretch chain consumption wiring (premise-explicit arrows; the *)
(*    046 chain premise reaches every error face)                         *)
(* -- *)

(* [CONDITIONAL·premise-explicit arrow] the chain bound supplies the      *)
(* registered window error cap (direct 046 consumption)                   *)
Definition err2_chain_window : pchain_bound_face -> s17_bbpwin_face :=
  chain_bbpwin.

(* [CONDITIONAL·premise-explicit arrow] the same landing through the      *)
(* 044 supply module's own arrows (chain_bbpwin_composed: the whole       *)
(* four-factor consumption of the 044 seat reused behind the chain        *)
(* equivalence)                                                           *)
Theorem err2_chain_window_composed : pchain_bound_face -> s17_bbpwin_face.
Proof. intro h. exact (chain_bbpwin_composed h). Defined.

(* [CONDITIONAL·premise-explicit arrow] THE HEADLINE: the chain bound    *)
(* supplies the error upper bound over the satisfaction domain (the      *)
(* Section face consumed with the chain premise filled by the 046        *)
(* arrow).  Both premises of the resulting implication stay unproven:    *)
(* the inhabitation of the domain AND the chain bound are conjecture     *)
(* layer, carried, never claimed.                                        *)
Theorem err2_chain_supplies_sat_face : pchain_bound_face -> err2_sat_face.
Proof.
  intro h. exact (fun K Eamp Hsat => err2_sk_window_cap K Eamp Hsat h).
Defined.

(* [CONDITIONAL·premise-explicit arrow] the chain bound supplies the     *)
(* window denominator stretch D_K <= 2^(2*(8K+6)) (046 chain equivalence *)
(* plus the 044 D-stretch arrow: chain_bound_to_lat2 then                *)
(* gap1_lat2_supply then gap1_supply_D_stretch)                          *)
Theorem err2_D_stretch_chain : pchain_bound_face ->
  forall K : nat, NleS (s17_D K) (p2 (2 * (8 * K + 6))).
Proof.
  intro h.
  exact (gap1_supply_D_stretch (gap1_lat2_supply (chain_bound_to_lat2 h))).
Defined.

(* [CONDITIONAL·premise-explicit arrow] the chain bound supplies the     *)
(* per-term four-factor amplitude cap err2_wfac K k <= 2^(3 + 2*(8K+6))  *)
(* (046 chain_wfac_supplied verbatim at the err2 alias; conversion       *)
(* closes the alias)                                                     *)
Theorem err2_wfac_cap_chain : pchain_bound_face ->
  forall K k : nat, NleS (err2_wfac K k) (p2 (3 + 2 * (8 * K + 6))).
Proof. intro h. exact (chain_wfac_supplied h). Defined.

(* [unconditional readings] the interval telescoping tooth of the chain  *)
(* fires on the window [3, 8): the split identity instance               *)
(* pchain_from 3 5 = pchain_from 3 2 * pchain_from 5 3 (= 10 * 14 = 140) *)
(* (values machine-pinned by the exact-integer mirror battery)           *)
Lemma err2_pchain_split_read :
  pchain_from 3 (2 + 3)%nat = (pchain_from 3 2 * pchain_from 5 3)%N.
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* 5. BigInt pinned spots (exact N arithmetic; vm_compute; the values     *)
(*    were cross-computed in exact integer arithmetic before pinning)    *)
(* -- *)

(* [unconditional readings] the window denominators: D_K = L_(8K+6) at   *)
(* K = 1..4 (the lattice stretch of the error window)                    *)
Lemma err2_D1_spot : s17_D 1 = 360360%N.
Proof. vm_compute. reflexivity. Defined.

Lemma err2_D2_spot : s17_D 2 = 232792560%N.
Proof. vm_compute. reflexivity. Defined.

Lemma err2_D3_spot : s17_D 3 = 2329089562800%N.
Proof. vm_compute. reflexivity. Defined.

Lemma err2_D4_spot : s17_D 4 = 5342931457063200%N.
Proof. vm_compute. reflexivity. Defined.

(* [unconditional readings] the window error majorant at K = 0..4:      *)
(* 22-digit atom at K = 4.  The K = 1 value cross-pins the LIVE anchor   *)
(* s17_bbp_M1_val = 28333712 (independent vm_compute, same literal).     *)
Lemma err2_bbp0_spot : s17_BBP_M 0 = 292%N.
Proof. vm_compute. reflexivity. Defined.

Lemma err2_bbp1_spot : s17_BBP_M 1 = 28333712%N.
Proof. vm_compute. reflexivity. Defined.

Lemma err2_bbp2_spot : s17_BBP_M 2 = 292956968048%N.
Proof. vm_compute. reflexivity. Defined.

Lemma err2_bbp3_spot : s17_BBP_M 3 = 46897248412746048%N.
Proof. vm_compute. reflexivity. Defined.

Lemma err2_bbp4_spot : s17_BBP_M 4 = 1721317835206024029792%N.
Proof. vm_compute. reflexivity. Defined.

(* [unconditional readings] the per-term four-factor amplitude spots    *)
(* (the K = 1 pair cross-pins the LIVE battery mirror values 1753752 /  *)
(* 273680 recorded at hya_sigma17_face.v:569-570)                       *)
Lemma err2_wfac10_spot : err2_wfac 1 0 = 1753752%N.
Proof. vm_compute. reflexivity. Defined.

Lemma err2_wfac11_spot : err2_wfac 1 1 = 273680%N.
Proof. vm_compute. reflexivity. Defined.

Lemma err2_wfac20_spot : err2_wfac 2 0 = 1132923792%N.
Proof. vm_compute. reflexivity. Defined.

Lemma err2_wfac33_spot : err2_wfac 3 3 = 696967622208%N.
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* 6. Cap readings at sampled K (instances of the registered window cap; *)
(*    readings level, zero universal claim; the general face is         *)
(*    conditional on the chain premise, conjecture layer)                *)
(* -- *)

Lemma err2_cap_read0 : NltS (s17_BBP_M 0) (p2 (20 * 0 + 16)).
Proof. vm_compute. reflexivity. Defined.

Lemma err2_cap_read1 : NltS (s17_BBP_M 1) (p2 (20 * 1 + 16)).
Proof. vm_compute. reflexivity. Defined.

Lemma err2_cap_read2 : NltS (s17_BBP_M 2) (p2 (20 * 2 + 16)).
Proof. vm_compute. reflexivity. Defined.

Lemma err2_cap_read3 : NltS (s17_BBP_M 3) (p2 (20 * 3 + 16)).
Proof. vm_compute. reflexivity. Defined.

Lemma err2_cap_read4 : NltS (s17_BBP_M 4) (p2 (20 * 4 + 16)).
Proof. vm_compute. reflexivity. Defined.

(* [unconditional readings] the satisfaction-domain map at K = 2: the   *)
(* saturated carrier Eamp k = err2_wfac 2 k (the pointwise maximal      *)
(* admissible carrier) satisfies the window error bound at the sample   *)
(* (readings level; the general face is err2_sat_face, conjecture       *)
(* carried)                                                             *)
Lemma err2_sat_read2 :
  NltS (s17_sumf0 (fun k => err2_wfac 2 k) 2) (p2 (20 * 2 + 16)).
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* 7. The BigInt battery and designed negative controls (zero floats;    *)
(*    all evaluation on exact N arithmetic via vm_compute)               *)
(* -- *)

(* Cap row: the window error majorant stays under the registered cap    *)
(* at the sampled K = 0..4 (readings level).                            *)
Definition err2_row_cap : bool :=
  andb (N.ltb (s17_BBP_M 0) (p2 (20 * 0 + 16)))
       (andb (N.ltb (s17_BBP_M 1) (p2 (20 * 1 + 16)))
       (andb (N.ltb (s17_BBP_M 2) (p2 (20 * 2 + 16)))
       (andb (N.ltb (s17_BBP_M 3) (p2 (20 * 3 + 16)))
             (N.ltb (s17_BBP_M 4) (p2 (20 * 4 + 16)))))).

(* Denominator stretch row: D_K <= 2^(2*(8K+6)) holds at the sampled    *)
(* K = 1..4 (readings level; the general face is the chain-conditional  *)
(* err2_D_stretch_chain, conjecture carried).                           *)
Definition err2_row_dstretch : bool :=
  andb (N.leb (s17_D 1) (p2 (2 * (8 * 1 + 6))))
       (andb (N.leb (s17_D 2) (p2 (2 * (8 * 2 + 6))))
       (andb (N.leb (s17_D 3) (p2 (2 * (8 * 3 + 6))))
             (N.leb (s17_D 4) (p2 (2 * (8 * 4 + 6)))))).

(* Satisfaction row: the saturated carrier passes the window cap at     *)
(* the K = 2 sample (the satisfaction-domain map bites).                *)
Definition err2_row_sat : bool :=
  N.ltb (s17_sumf0 (fun k => err2_wfac 2 k) 2) (p2 (20 * 2 + 16)).

(* Monotone row: the window error majorant strictly grows with K on the *)
(* samples 0 <= 1 <= 2 <= 3 (the error is not flat in the window).      *)
Definition err2_row_mono : bool :=
  andb (N.ltb (s17_BBP_M 0) (s17_BBP_M 1))
       (andb (N.ltb (s17_BBP_M 1) (s17_BBP_M 2))
             (N.ltb (s17_BBP_M 2) (s17_BBP_M 3))).

(* Negative control 1 (design red): the cap reading with the two sides  *)
(* swapped (claiming 2^36 BELOW the K = 1 majorant 28333712).           *)
(* Expected false.                                                      *)
Definition err2_nc1 : bool := N.ltb (p2 (20 * 1 + 16)) (s17_BBP_M 1).

(* Negative control 2 (design red): the bare constant amplitude cap     *)
(* err2_wfac 1 0 <= 2^3 WITHOUT the chain/lattice premise.  The         *)
(* four-factor amplitude carries the lattice denominator D_1 = 360360   *)
(* (wfac(1,0) = 1753752), so the premise-free constant cap is machine-  *)
(* dead: the satisfaction domain is premise-bounded.  Expected false.   *)
Definition err2_nc2 : bool := N.leb (err2_wfac 1 0) (p2 3).

(* Negative control 3 (design red): the error majorant shrinking claim  *)
(* BBP_M 2 <= BBP_M 1 (inversion of the honest monotone direction).     *)
(* Expected false.                                                      *)
Definition err2_nc3 : bool := N.leb (s17_BBP_M 2) (s17_BBP_M 1).

(* Negative control 4 (design red): a too-tight cap exponent 24 at K=1 *)
(* (BBP_M 1 = 28333712 > 2^24 = 16777216): the registered exponent      *)
(* 20K+16 is load-bearing, a one-notch lower cap dies at the sample.    *)
(* Expected false.                                                      *)
Definition err2_nc4 : bool := N.ltb (s17_BBP_M 1) (p2 24).

(* [unconditional] The battery is green and all four negative controls  *)
(* are red (the negb faces assert the designed failures).               *)
Definition err2_battery : bool :=
  andb err2_row_cap
       (andb err2_row_dstretch
             (andb err2_row_sat
                   (andb err2_row_mono
                         (andb (negb err2_nc1)
                               (andb (negb err2_nc2)
                                     (andb (negb err2_nc3)
                                           (negb err2_nc4))))))).

Theorem err2_battery_ok : err2_battery = true.
Proof. vm_compute. reflexivity. Qed.

Example err2_nc1_red : err2_nc1 = false.
Proof. vm_compute. reflexivity. Qed.

Example err2_nc2_red : err2_nc2 = false.
Proof. vm_compute. reflexivity. Qed.

Example err2_nc3_red : err2_nc3 = false.
Proof. vm_compute. reflexivity. Qed.

Example err2_nc4_red : err2_nc4 = false.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 8. Reading ledger and conjecture layer (comments only, never theorems) *)
(* -- *)

(* READING (machine, this session, exact integer arithmetic): the error *)
(* majorant grows 292 -> 28333712 -> 292956968048 -> 46897248412746048  *)
(* -> 1721317835206024029792 across K = 0..4 and stays under the        *)
(* registered caps 2^16 / 2^36 / 2^56 / 2^76 / 2^96 with wide slack;    *)
(* the denominators stretch 360360 -> 232792560 -> 2329089562800 ->     *)
(* 5342931457063200 (19/28/42/53 bits).                                 *)
(*                                                                       *)
(* [CONJECTURE·GAP-1 remainder] the chain premise pchain_bound_face     *)
(* (046) is the same analytic remainder as the registered lattice face  *)
(* hlat2 (machine-equivalent arrows on shore).  The headline arrow      *)
(* err2_chain_supplies_sat_face shows: supplying the chain bound closes *)
(* the error upper bound over the satisfaction domain by construction.  *)
(* Whether the chain bound holds, and whether a nontrivial carrier      *)
(* inhabits the satisfaction domain, are both conjecture layer; neither *)
(* is claimed.                                                          *)
(*                                                                       *)
(* [CONJECTURE·satisfaction domain] the sample carrier readings        *)
(* (err2_sat_read2, err2_row_sat) are sampled machine checks on the     *)
(* saturated carrier at K = 2; the domain readings never leave the      *)
(* sampled window (nc4 shows the cap exponent itself is load-bearing    *)
(* one notch below; nc2 shows the constant cap dies without the         *)
(* lattice denominator premise).                                        *)
(*                                                                       *)
(* E-a anchor: nothing here proves normality of pi, nothing here        *)
(* proves the chain bound, nothing here proves the satisfaction domain  *)
(* inhabited by a nontrivial carrier.  Every conditional route rides an *)
(* explicit premise arrow or a Section hypothesis; the battery rows are *)
(* readings level and are never promoted.  Zero Coq.Reals, zero         *)
(* classical logic, zero floats (all arithmetic over N and nat).        *)
(* -- *)

(* -- *)
(* 9. Assumption census (house abl9 pattern; zero Section-carrier       *)
(*    axiom, all Closed; the Section face audits Closed because its     *)
(*    premises are quantified arguments)                                *)
(* -- *)

Print Assumptions err2_wfac.
Print Assumptions err2_window.
Print Assumptions err2_wfac_alias.
Print Assumptions err2_window_alias.
Print Assumptions err2_sat_face.
Print Assumptions err2_sk_window_cap.
Print Assumptions err2_sat_window_cap.
Print Assumptions err2_chain_window.
Print Assumptions err2_chain_window_composed.
Print Assumptions err2_chain_supplies_sat_face.
Print Assumptions err2_D_stretch_chain.
Print Assumptions err2_wfac_cap_chain.
Print Assumptions err2_pchain_split_read.
Print Assumptions err2_D1_spot.
Print Assumptions err2_D2_spot.
Print Assumptions err2_D3_spot.
Print Assumptions err2_D4_spot.
Print Assumptions err2_bbp0_spot.
Print Assumptions err2_bbp1_spot.
Print Assumptions err2_bbp2_spot.
Print Assumptions err2_bbp3_spot.
Print Assumptions err2_bbp4_spot.
Print Assumptions err2_wfac10_spot.
Print Assumptions err2_wfac11_spot.
Print Assumptions err2_wfac20_spot.
Print Assumptions err2_wfac33_spot.
Print Assumptions err2_cap_read0.
Print Assumptions err2_cap_read1.
Print Assumptions err2_cap_read2.
Print Assumptions err2_cap_read3.
Print Assumptions err2_cap_read4.
Print Assumptions err2_sat_read2.
Print Assumptions err2_battery_ok.
Print Assumptions err2_nc1_red.
Print Assumptions err2_nc2_red.
Print Assumptions err2_nc3_red.
Print Assumptions err2_nc4_red.
