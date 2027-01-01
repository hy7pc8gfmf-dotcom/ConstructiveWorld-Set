(* ======================================================================== *)
(* hya_nt19_backtest.v - ATG-2 series backtest face, worktrack zhengpeng-3. *)
(* Cleaned under batch SETCI-RSI-W12RESUP-001; statement faces frozen.      *)
(* Mission.        Four deliverables: (1) the exact dyadic bracket for the  *)
(*                 squared form of the m2 ~ 2^-8.5 reading (carrier 2^-17   *)
(*                 = 1/131072, pinned inside the (2^-9, 2^-8) log slot);    *)
(*                 (2) the D4-A shell classification crossed with the ATG   *)
(*                 shell prime sets (p-knob readings recomputed from the    *)
(*                 LIVE source true form); (3) periodogram edges            *)
(*                 1119/1128 = shared prime factor 3 (ATG-3 prerequisite    *)
(*                 data face); (4) a comparison record, the certificates    *)
(*                 living on the compile and coqchk logs.  The NT-19        *)
(*                 frontal push approaches the load-bearing wall; it is     *)
(*                 not Premise A, and no normality wording appears here.    *)
(* Dependencies.   Stdlib ZArith, List, Lia + atg_sawin_lemma (the ATG-1    *)
(*                 certified leaf: vo magic 436f7121000160bc, assumption    *)
(*                 summary empty, Print Assumptions closed).                *)
(* Constructivity. Zero assumption declarations, zero unfinished proofs,    *)
(*                 zero Section variables (the census injection point is    *)
(*                 an explicit function argument), no Coq.Reals, no         *)
(*                 classical logic; bounded quantities carried on Z/N.      *)
(* Build.          coqc -q hya_nt19_backtest.v (ATG-1 leaf on load path).   *)
(* References.     a1_residue_split.v lines 36-39 (a1P/a1D restated         *)
(*                 verbatim; no .vo in that area, so cited not required);   *)
(*                 the pending-return outbox exp-ledger.jsonl entries       *)
(*                 0021 and 0078 (pointer-only consumption); the ATG        *)
(*                 guide 本卷版记; atg001/cast/atg_sawin_lemma.v.               *)
(* ======================================================================== *)

Require Import ZArith List Lia.
Require Import atg_sawin_lemma.
Import ListNotations.

(* ================================================================= *)
(* Sec. A  Task (1): m2 body spectrum 2^-8.5 tabulation -- the exact      *)
(*     dyadic bracket face.                                           *)
(*                                                                    *)
(*     The data-face reading is m2 ~ 2^-8.5 (ATG guide 本卷版记 section   *)
(*     2 table row and section 4.3 place table; guide canon          *)
(*     the ATG guide 本卷版记 pointer (attn cross-line assets area);  *)
(*     2^-8.5 is irrational: no exact Z/Q carrier exists.  *)
(*     Translation loss, explicit: the exact carrier is the SQUARED   *)
(*     form, 2^-17 = 1/131072 (a rational); the bracket statement     *)
(*     below pins every rational carrier of the squared form inside   *)
(*     the (2^-9, 2^-8) dyadic log-slot bracket.  The reading itself  *)
(*     stays pointer-level; nothing here claims the series         *)
(*     spectrum value as a theorem.                                   *)
(* ================================================================= *)

Open Scope Z_scope.

(* squared-form carrier of the 2^-8.5 reading: 2^17 = 131072 *)
Lemma bt_m2sq : (2 ^ 17)%N = 131072%N.
Proof. vm_compute. reflexivity. Qed.

(* standard pieces: strict positivity of a square, and injectivity   *)
(* of squaring on positives (both pure Z). *)
Lemma zsq_pos : forall x : Z, 0 < x -> 0 < x * x.
Proof.
  intros x Hx.
  assert (Hnn : 0 <= x * x) by (apply Z.mul_nonneg_nonneg; lia).
  destruct (Z.eq_dec (x * x) 0%Z) as [Hz | Hnz].
  - apply Z.mul_eq_0 in Hz. lia.
  - lia.
Qed.

Lemma zsq_lt_inv : forall x y : Z, 0 < x -> 0 < y -> x * x < y * y -> x < y.
Proof.
  intros x y Hx Hy Hlt.
  destruct (Z.lt_ge_cases x y) as [Hle | Hge]; [exact Hle |].
  assert (Hyy : y * y <= x * x).
  { apply Z.mul_le_mono_nonneg; lia. }
  lia.
Qed.

(* strict positivity of a product of positives, and right-multiplication *)
(* monotonicity of < on positives: both pure Z, self-contained. *)
Lemma zmul_pos : forall x y : Z, 0 < x -> 0 < y -> 0 < x * y.
Proof.
  intros x y Hx Hy.
  assert (Hnn : 0 <= x * y) by (apply Z.mul_nonneg_nonneg; lia).
  destruct (Z.eq_dec (x * y) 0%Z) as [Hz | Hnz].
  - apply Z.mul_eq_0 in Hz. lia.
  - lia.
Qed.

Lemma zmul_lt_r : forall n m p : Z, 0 < p -> n < m -> n * p < m * p.
Proof.
  intros n m p Hp Hnm.
  assert (Hd : 0 < m - n) by lia.
  assert (H1 : 0 < (m - n) * p) by (apply zmul_pos; lia).
  replace (m * p) with (n * p + (m - n) * p) by ring.
  lia.
Qed.

(* main bracket: any positive rational a/b whose square equals       *)
(* 2^-17 (i.e. whose value is the reading 2^-8.5) satisfies          *)
(* 1/256 < ... wait -- carried multiplicatively: 256*a < b < 512*a,  *)
(* which is exactly 2^-9 < a/b < 2^-8 (multiply through by b > 0).   *)
(* [unconditional]                                                  *)
Lemma bt_m2_bracket : forall a b : Z,
  0 < a -> 0 < b -> a * a * 131072 = b * b ->
  256 * a < b /\ b < 512 * a.
Proof.
  intros a b Ha Hb Heq.
  assert (Ha2 : 0 < a * a) by (apply zsq_pos; exact Ha).
  assert (Hb2 : 0 < b * b) by (apply zsq_pos; exact Hb).
  split.
  - (* 256*a < b : (256a)^2 = 65536*a^2 < 131072*a^2 = b^2 *)
    apply (zsq_lt_inv (256 * a) b).
    + apply zmul_pos; lia.
    + lia.
    + replace (b * b) with (131072 * (a * a)) by lia.
      replace ((256 * a) * (256 * a)) with (65536 * (a * a)) by ring.
      apply zmul_lt_r; lia.
  - (* b < 512*a : b^2 = 131072*a^2 < 262144*a^2 = (512a)^2 *)
    apply (zsq_lt_inv b (512 * a)).
    + lia.
    + apply zmul_pos; lia.
    + replace (b * b) with (131072 * (a * a)) by lia.
      replace ((512 * a) * (512 * a)) with (262144 * (a * a)) by ring.
      apply zmul_lt_r; lia.
Qed.

(* fine position of the reading inside the bracket: 362^2 < 2^17 <   *)
(* 363^2, i.e. the irrational reading sits between 362/256 and       *)
(* 363/256 (approximation face, NOT the reading itself -- the        *)
(* reading's exact carrier is the squared form above).               *)
(* [unconditional]                                                  *)
Lemma bt_m2_fine : 362 * 362 < 131072 /\ 131072 < 363 * 363.
Proof. split; lia. Qed.

(* negative control (1): the near-miss integer 362 does NOT satisfy  *)
(* the squared-form premise -- the bracket face distinguishes the *)
(* reading from its rational approximations.  [unconditional]        *)
Lemma bt_nc_m2_362 : 362 * 362 <> 131072.
Proof. lia. Qed.

(* ================================================================= *)
(* Sec. B  Task (2): shell-kill D4-A shell classification x ATG shell     *)
(*     prime set cross (p-knob readings).                             *)
(*                                                                    *)
(*     True form restated verbatim from a1_residue_split.v:36-39      *)
(*     (paths-not-contents: citation carries the anchor; the module  *)
(*     has no .vo on the LIVE tree so it is restated, not required). *)
(*     ATG shell prime sets being cross-checked come from the cast    *)
(*     volume atg002/cast.md section 4.2 / section 5 p-knob      *)
(*     row: k0=1 shell {3^3,7,13}, k0=2 shell {3,5,7,11,17},          *)
(*     k0=7 shell {3^2,5,19,31,61}.                                   *)
(* ================================================================= *)

Open Scope N_scope.

(* carrier note: the source true form (a1_residue_split.v:36-39) is   *)
(* typed on nat; this restatement carries k on the binary N face --   *)
(* needed because 16^45 is beyond any unary nat numeral.  nat<->N is  *)
(* the standard isomorphism; the values are unchanged.                *)
Definition bt_a1P (k : N) : N := (120 * (k * k) + 151 * k + 47)%N.
Definition bt_f1 (k : N) : N := (8 * k + 1)%N.
Definition bt_f2 (k : N) : N := (2 * k + 1)%N.
Definition bt_f5 (k : N) : N := (8 * k + 5)%N.
Definition bt_f3 (k : N) : N := (4 * k + 3)%N.
Definition bt_a1D (k : N) : N :=
  bt_f1 k * bt_f2 k * bt_f5 k * bt_f3 k.

(* D values -- exact.  [unconditional] *)
Lemma bt_D1 : bt_a1D 1%N = 2457%N.
Proof. vm_compute. reflexivity. Qed.

Lemma bt_D2 : bt_a1D 2%N = 19635%N.
Proof. vm_compute. reflexivity. Qed.

Lemma bt_D7 : bt_a1D 7%N = 1616805%N.
Proof. vm_compute. reflexivity. Qed.

(* exact prime-power factorization equalities -- the ATG shell prime *)
(* set cross: each equality is the p-knob reading of the cast table, *)
(* recomputed from the LIVE true form.  Primality of the small       *)
(* factors stays reading-level (data-face label in the comparison    *)
(* volume); what is cast here is the exact product equality.         *)
(* [unconditional]                                                  *)
Lemma bt_D1_fact : 3 * 3 * 3 * 7 * 13 = 2457%N.
Proof. vm_compute. reflexivity. Qed.

Lemma bt_D2_fact : 3 * 5 * 7 * 11 * 17 = 19635%N.
Proof. vm_compute. reflexivity. Qed.

Lemma bt_D7_fact : 3 * 3 * 5 * 19 * 31 * 61 = 1616805%N.
Proof. vm_compute. reflexivity. Qed.

(* exact 3-power pins: the shell exponents are exactly 3 / 1 / 2     *)
(* (3^4 does not divide D1; 3^2 does not divide D2; 3^3 does not     *)
(* divide D7).  [unconditional]                                     *)
Lemma bt_v3_D1 : 2457 mod 81 = 27%N.
Proof. vm_compute. reflexivity. Qed.

Lemma bt_v3_D2 : 19635 mod 9 = 6%N.
Proof. vm_compute. reflexivity. Qed.

Lemma bt_v3_D7 : 1616805 mod 27 = 18%N.
Proof. vm_compute. reflexivity. Qed.

(* NC1 collision-prime cross (cast audit negative control 1):        *)
(* gcd(f1,f2) = 3 at k0 = 1 and k0 = 7, = 1 at k0 = 2.               *)
(* [unconditional]                                                  *)
Lemma bt_g12_1 : N.gcd (8 * 1 + 1) (2 * 1 + 1) = 3%N.
Proof. vm_compute. reflexivity. Qed.

Lemma bt_g12_2 : N.gcd (8 * 2 + 1) (2 * 2 + 1) = 1%N.
Proof. vm_compute. reflexivity. Qed.

Lemma bt_g12_7 : N.gcd (8 * 7 + 1) (2 * 7 + 1) = 3%N.
Proof. vm_compute. reflexivity. Qed.

(* pairwise gcd faces: at k0 = 2 all six pairs are coprime (the      *)
(* four-factor CRT is legal on the generic face); at k0 = 1 and      *)
(* k0 = 7 every non-collision pair is coprime (conditional-face      *)
(* structure, per cast.md G-ATG2-4).  [unconditional]               *)
Lemma bt_pairs_k2 :
  N.gcd 17 21 = 1%N /\ N.gcd 17 11 = 1%N /\
  N.gcd 5 21 = 1%N /\ N.gcd 5 11 = 1%N /\
  N.gcd 21 11 = 1%N /\ N.gcd 17 5 = 1%N.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma bt_pairs_k1_rest :
  N.gcd 9 13 = 1%N /\ N.gcd 9 7 = 1%N /\
  N.gcd 3 13 = 1%N /\ N.gcd 3 7 = 1%N /\ N.gcd 13 7 = 1%N.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma bt_pairs_k7_rest :
  N.gcd 57 61 = 1%N /\ N.gcd 57 31 = 1%N /\
  N.gcd 15 61 = 1%N /\ N.gcd 15 31 = 1%N /\ N.gcd 61 31 = 1%N.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* orbit seeds rho0 = P(k0) mod D(k0) and the reduced moduli         *)
(* D' = D / gcd(rho0, D) -- cast table section 4.2 values (318, 829, *)
(* 6984; gcd 3, 1, 9; D' 819, 19635, 179645).  [unconditional]      *)
Lemma bt_P1 : bt_a1P 1%N mod bt_a1D 1%N = 318%N.
Proof. vm_compute. reflexivity. Qed.

Lemma bt_P2 : bt_a1P 2%N mod bt_a1D 2%N = 829%N.
Proof. vm_compute. reflexivity. Qed.

Lemma bt_P7 : bt_a1P 7%N mod bt_a1D 7%N = 6984%N.
Proof. vm_compute. reflexivity. Qed.

Lemma bt_gcd_rho1 : N.gcd 318 2457 = 3%N.
Proof. vm_compute. reflexivity. Qed.

Lemma bt_gcd_rho2 : N.gcd 829 19635 = 1%N.
Proof. vm_compute. reflexivity. Qed.

Lemma bt_gcd_rho7 : N.gcd 6984 1616805 = 9%N.
Proof. vm_compute. reflexivity. Qed.

Lemma bt_Dp1 : 819 * 3 = 2457%N.
Proof. vm_compute. reflexivity. Qed.

Lemma bt_Dp2 : 19635 * 1 = 19635%N.
Proof. vm_compute. reflexivity. Qed.

Lemma bt_Dp7 : 179645 * 9 = 1616805%N.
Proof. vm_compute. reflexivity. Qed.

(* orbit period cross-check (cast audit C3 multiplicative-order      *)
(* readings T = 3 / 30 / 45): 16^T = 1 (mod D'), with the T=2        *)
(* refutation pinning T1 = 3 exactly.  [unconditional]              *)
Lemma bt_T1 : 16 ^ 3 mod 819 = 1%N /\ 16 ^ 2 mod 819 = 256%N.
Proof. split; vm_compute; reflexivity. Qed.

Lemma bt_T2 : 16 ^ 30 mod 19635 = 1%N.
Proof. vm_compute. reflexivity. Qed.

Lemma bt_T7 : 16 ^ 45 mod 179645 = 1%N.
Proof. vm_compute. reflexivity. Qed.

(* p-knob legality premise at the sample points: D(k0) is odd, so    *)
(* gcd(16, D) = 1 on the audited shell faces.  General all-odd face  *)
(* stays pointer-level: a2_clock_one_side_l4_div.v:83-90 (a1D_odd),  *)
(* no .vo on the LIVE tree.  [unconditional instances]              *)
Lemma bt_odd1 : N.odd (bt_a1D 1%N) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma bt_odd2 : N.odd (bt_a1D 2%N) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma bt_odd7 : N.odd (bt_a1D 7%N) = true.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================= *)
(* Sec. C  Task (3): periodogram edges 1119/1128 = shared prime factor    *)
(*     (ATG-3 prerequisite data face).                                *)
(*                                                                    *)
(*     Edge values verbatim from the on-disk account anchor          *)
(*     the pending-return outbox exp-ledger.jsonl:380 (ledger entry 0021,   *)
(*     `edges 1119/1128`) and :437 (ledger entry 0078).  The original *)
(*     volumes (t-d4-cluster.md and the z-series) are not on the     *)
(*     reachable disk.  What is cast here is the exact shared-factor *)
(*     arithmetic on those values; the ATG-3 reading (`shared T_k    *)
(*     prime factor = shared bit`, guide section 3 collision point 3) *)
(*     is NOT pre-claimed here -- its theorem shape and its          *)
(*     falsification signature belong to the ATG-3 module.             *)
(* ================================================================= *)

Lemma bt_edge_f1 : 3 * 373 = 1119%N.
Proof. vm_compute. reflexivity. Qed.

Lemma bt_edge_f2 : 8 * 141 = 1128%N.
Proof. vm_compute. reflexivity. Qed.

Lemma bt_edge_f3 : 3 * 47 = 141%N.
Proof. vm_compute. reflexivity. Qed.

(* the shared prime factor of the edge pair.  [unconditional]       *)
Lemma bt_edge_shared : N.gcd 1119 1128 = 3%N.
Proof. vm_compute. reflexivity. Qed.

(* power pin: the shared factor is exactly 3, not 9.                 *)
(* [unconditional -- negative control (3)]                           *)
Lemma bt_edge_pin : 1128 mod 9 = 3%N.
Proof. vm_compute. reflexivity. Qed.

(* cross: the edge-shared prime coincides with the D4-A collision    *)
(* prime reading (both are 3).  This is a value-level cross, the     *)
(* mechanism reading stays document-level.  [unconditional]         *)
Lemma bt_edge_cross : N.gcd 1119 1128 = N.gcd (8 * 1 + 1) (2 * 1 + 1).
Proof. vm_compute. reflexivity. Qed.

(* negative controls (4)-(6): wrong shared factor / wrong edge value *)
(* are rejected.  [unconditional]                                   *)
Lemma bt_nc_edge9 : N.gcd 1119 1128 <> 9%N.
Proof. vm_compute; discriminate. Qed.

Lemma bt_nc_edge_val : 3 * 372 <> 1119%N.
Proof. vm_compute; discriminate. Qed.

Lemma bt_nc_factor : 3 * 5 * 7 * 11 * 18 <> 19635%N.
Proof. vm_compute; discriminate. Qed.

Lemma bt_nc_T2 : 16 ^ 2 mod 819 <> 1%N.
Proof. vm_compute; discriminate. Qed.

(* ================================================================= *)
(* Sec. D  Sawin leaf consumption face: one end-to-end instance with the  *)
(*     series's knob readings -- p = 3 (the D4-A collision prime and   *)
(*     the edge-shared prime), x = 1 (the ATG x-knob optimal         *)
(*     reading, unit-root modulus face), k = 1 (shell depth j = 1).  *)
(*     Consumes atg_sawin_lemma.sawin_rank_lower (MO 519908 head     *)
(*     answer Z-lemma, discrete form; four-cert leaf).               *)
(* ================================================================= *)

Open Scope Z_scope.

(* end-to-end leaf consumption.  [unconditional] *)
Lemma bt_sawin_min : rank_ge [[1]] 1%nat.
Proof.
  apply (sawin_rank_lower [[1]] [[1]] 3 1 1 1).
  - lia.                                    (* 2 <= p = 3 *)
  - lia.                                    (* 1 <= k = 1 *)
  - lia.                                    (* 0 <= k *)
  - lia.                                    (* 0 <= x = 1 *)
  - unfold square_m. constructor; [reflexivity | constructor].
  - unfold square_m. constructor; [reflexivity | constructor].
  - reflexivity.                            (* length A = length B *)
  - unfold zcongr_mat, row_congr, zcongr. split; [reflexivity |].
    intros i. split; [reflexivity |].
    intros j. exists 0%Z. lia.
  - intros [|[|i]] [|[|j]]; cbn [val_at row_at nth]; lia.
  - (* rank_ge [[1]] 1 on the B side *)
    exists [0]%nat, [0]%nat.
    split; [reflexivity |].
    split; [reflexivity |].
    split.
    + unfold in_range_rows. constructor; [cbn; lia | constructor].
    + split.
      * unfold in_range_cols. constructor; [cbn; lia | constructor].
      * intro Hc. vm_compute in Hc. discriminate.
  - vm_compute. reflexivity.                (* fact 1 * 1^1 <? 3^1 *)
Qed.

(* negative control (7): force saturation -- with x = 4 the Sawin    *)
(* power condition fails (cast.md section 4.4: at k = j the bound    *)
(* saturates at epsilon = 1/2; the checker sees it).                 *)
(* [unconditional]                                                  *)
Lemma bt_sawin_nc_sat : (fact 1 * 4 ^ Z.of_nat 1 <? 3 ^ 1) = false.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================= *)
(* Sec. E  exact-zero census consumption interface (injection point).     *)
(*     Everything in this section is carried on nat.                  *)

Open Scope nat_scope.
(*     The series census reading 519/2000 (+1236/5000) lives in     *)
(*     the z-series volumes (not on disk) with account anchor        *)
(*     exp-ledger.jsonl:437; the value is NOT instantiated here       *)
(*     (zero rerun, zero fabrication).  S is the explicit injection  *)
(*     point: S n = true means orbit n vanishes exactly.             *)
(* ================================================================= *)

Definition zero_count (S : nat -> bool) (N : nat) : nat :=
  length (filter S (seq 1 N)).

Lemma filter_len_le : forall (A : Type) (f : A -> bool) (l : list A),
  length (filter f l) <= length l.
Proof.
  intros A f l. induction l as [|x t IH]; cbn [filter].
  - lia.
  - destruct (f x); cbn [length]; lia.
Qed.

(* [unconditional] *)
Lemma zero_count_le : forall (S : nat -> bool) (N : nat), zero_count S N <= N.
Proof.
  intros S N. unfold zero_count.
  pose proof (filter_len_le nat S (seq 1 N)) as H.
  rewrite seq_length in H. exact H.
Qed.

(* flip identity: vanishing + non-vanishing counts partition the     *)
(* window.  [unconditional]                                         *)
Lemma census_flip : forall (S : nat -> bool) (L : list nat),
  length (filter (fun n => negb (S n)) L) + length (filter S L) = length L.
Proof.
  intros S L. induction L as [|x t IH]; cbn [filter length].
  - reflexivity.
  - destruct (S x); cbn; lia.
Qed.

(* sample checks: the counter works (odd toy witness over a 10-window),  *)
(* the all-false census reads zero.  [unconditional]                *)
Lemma bat_census_odd : zero_count Nat.odd 10%nat = 5%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma bat_census_zero : zero_count (fun _ => false) 10%nat = 0%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma bat_census_flip10 :
  length (filter (fun n => negb (Nat.odd n)) (seq 1 10))
  + length (filter Nat.odd (seq 1 10)) = 10%nat.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================= *)
(* Sec. F  Print Assumptions -- expected: Closed on every main face.      *)
(* ================================================================= *)

Print Assumptions bt_m2_bracket.
Print Assumptions bt_m2_fine.
Print Assumptions bt_nc_m2_362.
Print Assumptions bt_D1_fact.
Print Assumptions bt_D2_fact.
Print Assumptions bt_D7_fact.
Print Assumptions bt_v3_D1.
Print Assumptions bt_v3_D2.
Print Assumptions bt_v3_D7.
Print Assumptions bt_g12_1.
Print Assumptions bt_g12_2.
Print Assumptions bt_g12_7.
Print Assumptions bt_pairs_k2.
Print Assumptions bt_pairs_k1_rest.
Print Assumptions bt_pairs_k7_rest.
Print Assumptions bt_P1.
Print Assumptions bt_P2.
Print Assumptions bt_P7.
Print Assumptions bt_gcd_rho1.
Print Assumptions bt_gcd_rho2.
Print Assumptions bt_gcd_rho7.
Print Assumptions bt_T1.
Print Assumptions bt_T2.
Print Assumptions bt_T7.
Print Assumptions bt_odd1.
Print Assumptions bt_odd2.
Print Assumptions bt_odd7.
Print Assumptions bt_edge_shared.
Print Assumptions bt_edge_pin.
Print Assumptions bt_edge_cross.
Print Assumptions bt_nc_edge9.
Print Assumptions bt_nc_edge_val.
Print Assumptions bt_nc_factor.
Print Assumptions bt_nc_T2.
Print Assumptions bt_sawin_min.
Print Assumptions bt_sawin_nc_sat.
Print Assumptions zero_count_le.
Print Assumptions census_flip.
Print Assumptions bat_census_odd.
Print Assumptions bat_census_zero.
Print Assumptions bat_census_flip10.
