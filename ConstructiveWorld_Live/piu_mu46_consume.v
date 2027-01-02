(* ===================================================================== References. The module's own batch receipts; no external anchor claimed here.
 Constructivity. Zero axiom face; every statement is carried on the Set layer with explicit witnesses.
*)
(* ===================================================================== *)
(* piu_mu46_consume.v -- sigma/tau 46-digit extension consumption face    *)
(*                                                                       *)
(* Seat: repair seat C (consumption face), wave-mu-064 s3.               *)
(* Write domain: D:/ComplexAnalysis/_zeng_setci_mint2_2026 1221/          *)
(*   pi-norm-campaign/wave-mu-064/ only. LIVE tree untouched (read-only  *)
(*   consumption of piu_zz_constants via the -Q mapping).                *)
(*                                                                       *)
(* Mission.  Extend the piu_zz_constants sigma/tau 32-decimal truncation  *)
(*   faces (piu_zz_constants.v:72-78) to 46 decimals on the Q carrier,    *)
(*   prove the compatibility with the 32-digit truncations (first 32      *)
(*   decimals equal the truncation values, residual in [0, 10^-32)), and  *)
(*   consume the mu(2,2,3) verification baseline: the tree MU31 anchor    *)
(*   (:87), the floor26 face (:290-294), the 12-decimal band (:129-130),  *)
(*   and the LIBRE3 V票四六 amendment 46-digit mu value with its two         *)
(*   artifact tails reproduced and excluded (negative controls).          *)
(*                                                                       *)
(* Interface.  Q-carried constants piu_zzc_sigma46 / piu_zzc_tau46        *)
(*   (denominator 10^46), the recomputation piu_zzc_mu_223_46 =           *)
(*   1 + sigma46/tau46, the pinned literal piu_zzc_mu_223_46_lit, the     *)
(*   artifact tail records, and the proof faces: two head32               *)
(*   compatibility theorems, four tail-band faces, two refinement         *)
(*   equations, ten consumption faces, five negative-control faces, and   *)
(*   five general decimal-block laws (zz46_scale_cancel,                  *)
(*   zz46_tail_lt_gen, three carrier-intro lemmas).                       *)
(*                                                                       *)
(* Dependencies.  Stdlib ZArith, QArith.QArith, QArith.Qabs, Lia; the     *)
(*   tree baseline module piu_zz_constants (consumed read-only through    *)
(*   the -Q mapping; the LIVE tree is never written).                     *)
(*                                                                       *)
(* Evidence.  LIBRE3 verdict volume sandbox copy                          *)
(*   sandbox-落岸批/blackboard/LIBRE3-VERDICTS-落岸批.md: V票四六 seat   *)
(*   section (anchor line 1116, md5 037f37734fd59a7796d55d8f0feef700),    *)
(*   amendment clauses 1-6 (lines 1259-1287): mu dp32-46 = 084985247899917 *)
(*   t46_new = 71032053341370017275057734228103084985247899917, artifact  *)
(*   tails 277434585821130 (N/tau long division) and 277576615570510      *)
(*   (truncated-Q extension) judged artifacts, citation law clause 6      *)
(*   (dp32-46 citable only as amendment values with the T5-pending tag);  *)
(*   XHATA seat section (anchor 886): four-source 46-digit witness,       *)
(*   master stream 65 digits (line 1021); VSINGLE seat section (anchor    *)
(*   1378): F-E three-candidate mutual exclusion (lines 1680-1686).       *)
(*   Extension-digit provenance: dp1-32 are the tree truncation values    *)
(*   (V票四六 verified true truncations at 200 digits); dp33-40 of sigma and *)
(*   dp33-41 of tau match the V票四六 seat 200-digit route-2 output prefix   *)
(*   (lines 1180-1181); the remaining extension digits come from this     *)
(*   seat's three-shot identical battery (wave-mu-064/battery/shot1.txt,  *)
(*   md5 324680e9c3b7c009f92ad9551078f1c7, 42 checks 0 failures, negative *)
(*   controls with teeth), anchored by the floor44 agreement with the     *)
(*   pinned mu value and by the recomputation-vs-pinned window band       *)
(*   below.  No claim is made that these digits equal the true real       *)
(*   constants beyond the LIBRE3 reading-level verdict; T5 (Hata) remains *)
(*   the judge.  Every theorem below is an unconditional Q-arithmetic     *)
(*   certificate about the stated literals: zero axioms, zero admits,     *)
(*   Set carrier, no Coq.Reals, no classical logic.                       *)
(*                                                                       *)
(* Build.  coqc -native-compiler no -q -Q <ConstructiveWorld_Live> ""     *)
(*   -o <wave-mu-064>/piu_mu46_consume.vo                                 *)
(*   <wave-mu-064>/s3/piu_mu46_consume.v  (thermal-wrapped via cpu_guard; *)
(*   four-piece receipt: coqc rc0, .vo magic 436f7121000160bc, coqchk     *)
(*   rc0 with 公理面 none, Print Assumptions Closed on every name).       *)
(*   GRADE convention: each proof-carrying statement carries one GRADE    *)
(*   tag immediately before its Qed: T = structural rewrite/general law,  *)
(*   M = mechanical arithmetic (lia), C = computational witness           *)
(*   (vm_compute closure on the literals).                                *)

From Stdlib Require Import ZArith QArith.QArith QArith.Qabs Lia.
Require Import piu_zz_constants.
Open Scope Q_scope.

(* ============================================================ *)
(*  Section 0.  Set-carried boolean identity carriers, local twin  *)
(*  of the tree zzId pattern (piu_zz_constants.v:40-62).          *)
(* ============================================================ *)

Inductive mu46Id {A : Set} (x : A) : A -> Set :=
| mu46_id_refl : mu46Id x x.

Arguments mu46_id_refl {A} {x}.

Definition zz46ZeqT (n m : Z) : Set := @mu46Id bool true (Z.eqb n m).
Definition zz46ZneqT (n m : Z) : Set := @mu46Id bool true (negb (Z.eqb n m)).
Definition zz46QeqT (x y : Q) : Set := @mu46Id bool true (Qeq_bool x y).
Definition zz46Qlt_bool (x y : Q) : bool := (Qnum x * QDen y <? Qnum y * QDen x)%Z.
Definition zz46QltT (x y : Q) : Set := @mu46Id bool true (zz46Qlt_bool x y).
Definition zz46Qband (x lo hi : Q) : Set :=
  @mu46Id bool true (andb (Qle_bool lo x) (Qle_bool x hi)).

(* ============================================================ *)
(*  Section 1.  Decimal-block infrastructure.  Power literals are   *)
(*  generated from the battery cross-checks (digit-count trap guard: *)
(*  each carries its character count).                              *)
(* ============================================================ *)

Definition zz46_P12 : positive := 1000000000000%positive.  (* 13 chars *)
Definition zz46_P14 : positive := 100000000000000%positive.  (* 15 chars *)
Definition zz46_P15 : positive := 1000000000000000%positive.  (* 16 chars *)
Definition zz46_P26 : positive := 100000000000000000000000000%positive.  (* 27 chars *)
Definition zz46_P31 : positive := 10000000000000000000000000000000%positive.  (* 32 chars *)
Definition zz46_P32 : positive := 100000000000000000000000000000000%positive.  (* 33 chars *)
Definition zz46_P44 : positive := 100000000000000000000000000000000000000000000%positive.  (* 45 chars *)
Definition zz46_P45 : positive := 1000000000000000000000000000000000000000000000%positive.  (* 46 chars *)
Definition zz46_P46 : positive := 10000000000000000000000000000000000000000000000%positive.  (* 47 chars *)

Definition zz46_D12 : Z := Z.pos zz46_P12.
Definition zz46_D14 : Z := Z.pos zz46_P14.
Definition zz46_D15 : Z := Z.pos zz46_P15.
Definition zz46_D26 : Z := Z.pos zz46_P26.
Definition zz46_D31 : Z := Z.pos zz46_P31.
Definition zz46_D32 : Z := Z.pos zz46_P32.
Definition zz46_D44 : Z := Z.pos zz46_P44.
Definition zz46_D45 : Z := Z.pos zz46_P45.
Definition zz46_D46 : Z := Z.pos zz46_P46.

Lemma zz46Bool_true : forall b : bool, b = true -> @mu46Id bool true b.
Proof. intros b H. rewrite H. constructor. Qed.  (* GRADE: T *)

Lemma zz46ZeqT_intro : forall x y : Z, x = y -> zz46ZeqT x y.
Proof. intros x y H. unfold zz46ZeqT. rewrite H. rewrite Z.eqb_refl. constructor.
Qed.  (* GRADE: T *)

Lemma zz46ZltT_intro : forall x y : Q,
  (Qnum x * QDen y < Qnum y * QDen x)%Z -> zz46QltT x y.
Proof. intros x y H. apply zz46Bool_true. unfold zz46QltT, zz46Qlt_bool.
  apply (proj2 (Z.ltb_lt _ _)). exact H. Qed.  (* GRADE: T *)

(* Scale cancellation: a common positive factor cancels in integer floor   *)
(* division.  Consumed by the two head32 compatibility theorems.           *)
Lemma zz46_scale_cancel : forall A B C : Z,
  B <> 0%Z -> C <> 0%Z -> (Z.div (A * C) (B * C) = Z.div A B)%Z.
Proof. intros A B C HB HC. rewrite Z.div_mul_cancel_r by assumption.
  reflexivity. Qed.  (* GRADE: T *)

(* Tail law: a 14-decimal residual over 10^46 stays strictly below 10^-32.  *)
(* Consumed by the two tail-upper compatibility theorems.                   *)
Lemma zz46_tail_lt_gen : forall R : Z,
  (0 <= R < zz46_D14)%Z -> (R * zz46_D32 < zz46_D46)%Z.
Proof.
  intros R HR. destruct HR as [HR0 HRlt].
  replace zz46_D46 with (zz46_D14 * zz46_D32)%Z by (vm_compute; reflexivity).
  assert (Hp : (0 < zz46_D32)%Z) by (vm_compute; reflexivity).
  apply (proj1 (Z.mul_lt_mono_pos_r zz46_D32 R zz46_D14 Hp)).
  exact HRlt.
Qed.  (* GRADE: T *)

(* ============================================================ *)
(*  Section 2.  The 46-digit extension constants (Q carrier,       *)
(*  denominator 10^46).  Labels: [pilot, reading-level, T5-pending]*)
(*  per V票四六 amendment clause 6.                                   *)
(* ============================================================ *)

(* sigma = 11.6138900453310482052898462986673535873774820603  (dp1-46; integer part 11 + 46 decimals) *)
(* numerator 116138900453310482052898462986673535873774820603 (48 chars = 2 + 46) *)
Definition piu_zzc_sigma46 : Q := (116138900453310482052898462986673535873774820603 # zz46_P46)%Q.

(* tau = 1.9029164855999821682328201881542965925860481001  (dp1-46; integer part 1 + 46 decimals) *)
(* numerator 19029164855999821682328201881542965925860481001 (47 chars = 1 + 46) *)
Definition piu_zzc_tau46 : Q := (19029164855999821682328201881542965925860481001 # zz46_P46)%Q.

(* consumed recomputation: mu46 = 1 + sigma46 / tau46 (tree :126 shape) *)
Definition piu_zzc_mu_223_46 : Q := (1 # 1)%Q + piu_zzc_sigma46 / piu_zzc_tau46.

(* LIBRE3 V票四六 amendment clause 2/3 pinned mu value, dp1-46:            *)
(* 7.1032053341370017275057734228103084985247899917 (t46_new, 47 chars = 7 + 46 decimals) *)
Definition piu_zzc_mu_223_46_lit : Q := (71032053341370017275057734228103084985247899917 # zz46_P46)%Q.

(* dp32-46 tail 084985247899917 (14-digit Z value of the 15-char tail) *)
Definition piu_zzc_mu_223_46_tail : Z := 84985247899917.

(* the two artifact tails, named for exclusion only (V票四六 clause 1a/1b) *)
Definition piu_zzc_mu_223_artifact_ratio_tail : Z := 277434585821130.
Definition piu_zzc_mu_223_artifact_truncq_tail : Z := 277576615570510.
Definition piu_zzc_mu_223_artifact_ratio : Q := (202657443708768877 # 28530421714662509)%Q.

(* floor45 of the recomputed mu46 (battery-shot, one unit above t45_new:  *)
(* the honest beyond-window face; dp45-46 agreement is NOT claimed).      *)
Definition piu_zzc_mu_223_46_recomp_floor45 : Z := 7103205334137001727505773422810308498524789992%Z.

(* ============================================================ *)
(*  Section 3.  Compatibility with the 32-digit truncations.       *)
(*  First 32 decimals of each extension equal the tree truncation  *)
(*  constant; the residual lies in [0, 10^-32).                    *)
(* ============================================================ *)

(* 3.1 sigma head32: floor(sigma46 * 10^32) = Qnum piu_zzc_sigma.        *)
(* Derived over zz46_scale_cancel (10^46 = 10^14 * 10^32), closed by     *)
(* computation on the pinned literal.                                    *)
Lemma piu_zzc_sigma46_head32 :
  zz46ZeqT (Z.div (Qnum piu_zzc_sigma46 * zz46_D32)%Z (Z.pos (Qden piu_zzc_sigma46)))
           (Qnum piu_zzc_sigma).
Proof.
  apply zz46ZeqT_intro.
  replace (Qnum piu_zzc_sigma46) with 116138900453310482052898462986673535873774820603%Z by reflexivity.
  replace (Z.pos (Qden piu_zzc_sigma46)) with (Z.pos zz46_P46) by reflexivity.
  replace (Z.pos zz46_P46) with (zz46_D14 * zz46_D32)%Z by (vm_compute; reflexivity).
  rewrite zz46_scale_cancel by (intro H; vm_compute in H; discriminate H).
  vm_compute. reflexivity.
Qed.  (* GRADE: C *)

(* 3.2 tau head32: floor(tau46 * 10^32) = Qnum piu_zzc_tau. *)
Lemma piu_zzc_tau46_head32 :
  zz46ZeqT (Z.div (Qnum piu_zzc_tau46 * zz46_D32)%Z (Z.pos (Qden piu_zzc_tau46)))
           (Qnum piu_zzc_tau).
Proof.
  apply zz46ZeqT_intro.
  replace (Qnum piu_zzc_tau46) with 19029164855999821682328201881542965925860481001%Z by reflexivity.
  replace (Z.pos (Qden piu_zzc_tau46)) with (Z.pos zz46_P46) by reflexivity.
  replace (Z.pos zz46_P46) with (zz46_D14 * zz46_D32)%Z by (vm_compute; reflexivity).
  rewrite zz46_scale_cancel by (intro H; vm_compute in H; discriminate H).
  vm_compute. reflexivity.
Qed.  (* GRADE: C *)

(* 3.3 sigma residual strictly below 10^-32 (via zz46_tail_lt_gen). *)
Lemma piu_zzc_sigma46_tail_upper :
  zz46QltT ((Qnum piu_zzc_sigma46 mod zz46_D14)%Z # zz46_P46)%Q
           (1 # zz46_P32)%Q.
Proof.
  apply zz46ZltT_intro.
  replace (Qnum ((Qnum piu_zzc_sigma46 mod zz46_D14)%Z # zz46_P46)%Q)
           with ((Qnum piu_zzc_sigma46 mod zz46_D14)%Z) by reflexivity.
  replace (Qnum (1 # zz46_P32)%Q * QDen ((Qnum piu_zzc_sigma46 mod zz46_D14)%Z # zz46_P46)%Q)%Z
           with (zz46_D14 * zz46_D32)%Z by (vm_compute; reflexivity).
  apply zz46_tail_lt_gen.
  assert (Hp14 : (0 < zz46_D14)%Z) by (vm_compute; reflexivity).
  pose proof (Z.mod_pos_bound (Qnum piu_zzc_sigma46) zz46_D14 Hp14) as HB.
  split; lia.
Qed.  (* GRADE: M *)

(* 3.4 tau residual strictly below 10^-32 (via zz46_tail_lt_gen). *)
Lemma piu_zzc_tau46_tail_upper :
  zz46QltT ((Qnum piu_zzc_tau46 mod zz46_D14)%Z # zz46_P46)%Q
           (1 # zz46_P32)%Q.
Proof.
  apply zz46ZltT_intro.
  replace (Qnum ((Qnum piu_zzc_tau46 mod zz46_D14)%Z # zz46_P46)%Q)
           with ((Qnum piu_zzc_tau46 mod zz46_D14)%Z) by reflexivity.
  replace (Qnum (1 # zz46_P32)%Q * QDen ((Qnum piu_zzc_tau46 mod zz46_D14)%Z # zz46_P46)%Q)%Z
           with (zz46_D14 * zz46_D32)%Z by (vm_compute; reflexivity).
  apply zz46_tail_lt_gen.
  assert (Hp14 : (0 < zz46_D14)%Z) by (vm_compute; reflexivity).
  pose proof (Z.mod_pos_bound (Qnum piu_zzc_tau46) zz46_D14 Hp14) as HB.
  split; lia.
Qed.  (* GRADE: M *)

(* 3.5/3.6 residual band faces (computational, both bounds). *)
Lemma piu_zzc_sigma46_tail_band :
  zz46Qband ((Qnum piu_zzc_sigma46 mod zz46_D14)%Z # zz46_P46)%Q
            (0 # 1)%Q (1 # zz46_P32)%Q.
Proof. vm_compute. exact mu46_id_refl. Qed.  (* GRADE: C *)

Lemma piu_zzc_tau46_tail_band :
  zz46Qband ((Qnum piu_zzc_tau46 mod zz46_D14)%Z # zz46_P46)%Q
            (0 # 1)%Q (1 # zz46_P32)%Q.
Proof. vm_compute. exact mu46_id_refl. Qed.  (* GRADE: C *)

(* 3.7/3.8 refinement equations: extension = truncation + residual. *)
Lemma piu_zzc_sigma46_refines :
  zz46QeqT (piu_zzc_sigma + ((Qnum piu_zzc_sigma46 mod zz46_D14)%Z # zz46_P46)%Q)
           piu_zzc_sigma46.
Proof. vm_compute. exact mu46_id_refl. Qed.  (* GRADE: C *)

Lemma piu_zzc_tau46_refines :
  zz46QeqT (piu_zzc_tau + ((Qnum piu_zzc_tau46 mod zz46_D14)%Z # zz46_P46)%Q)
           piu_zzc_tau46.
Proof. vm_compute. exact mu46_id_refl. Qed.  (* GRADE: C *)

(* ============================================================ *)
(*  Section 4.  Consumption interface: mu(2,2,3) verification      *)
(*  baseline.  The recomputed face consumes the tree MU31 anchor,  *)
(*  the floor26 face, the 12-decimal band, and the LIBRE3 pinned   *)
(*  46-digit value; the two artifact tails are reproduced and      *)
(*  excluded (negative controls).                                  *)
(* ============================================================ *)

(* 4.1 31-decimal baseline: floor(mu46 * 10^31) = MU31 = Qnum piu_zzc_mu_223_lit. *)
Lemma piu_zzc_mu46_floor31 :
  zz46ZeqT (Z.div (Qnum piu_zzc_mu_223_46 * zz46_D31)%Z (Z.pos (Qden piu_zzc_mu_223_46)))
           (Qnum piu_zzc_mu_223_lit).
Proof. vm_compute. exact mu46_id_refl. Qed.  (* GRADE: C *)

(* 4.2 26-decimal baseline: floor(mu46 * 10^26) = tree floor26 value. *)
Lemma piu_zzc_mu46_floor26 :
  zz46ZeqT (Z.div (Qnum piu_zzc_mu_223_46 * zz46_D26)%Z (Z.pos (Qden piu_zzc_mu_223_46)))
           710320533413700172750577342%Z.
Proof. vm_compute. exact mu46_id_refl. Qed.  (* GRADE: C *)

(* 4.3 12-decimal band consumption (tree :129-130). *)
Lemma piu_zzc_mu46_band :
  zz46Qband piu_zzc_mu_223_46 piu_zzc_mu_zz_lower piu_zzc_mu_zz_upper.
Proof. vm_compute. exact mu46_id_refl. Qed.  (* GRADE: C *)

(* 4.4 bridge: the 32-bit tree face and the 46-digit face agree at      *)
(* dp1-31 (the three-source common depth, V票四六 clause 1) and dp1-12.    *)
Lemma piu_zzc_mu46_mu223_floor31_agree :
  zz46ZeqT (Z.div (Qnum piu_zzc_mu_223_46 * zz46_D31)%Z (Z.pos (Qden piu_zzc_mu_223_46)))
           (Z.div (Qnum piu_zzc_mu_223 * zz46_D31)%Z (Z.pos (Qden piu_zzc_mu_223))).
Proof. vm_compute. exact mu46_id_refl. Qed.  (* GRADE: C *)

Lemma piu_zzc_mu46_mu223_floor12_agree :
  zz46ZeqT (Z.div (Qnum piu_zzc_mu_223_46 * zz46_D12)%Z (Z.pos (Qden piu_zzc_mu_223_46)))
           (Z.div (Qnum piu_zzc_mu_223 * zz46_D12)%Z (Z.pos (Qden piu_zzc_mu_223))).
Proof. vm_compute. exact mu46_id_refl. Qed.  (* GRADE: C *)

(* 4.5 pinned literal decomposition: t46_new = MU31 * 10^15 + tail. *)
Lemma piu_zzc_mu46_lit_head31 :
  zz46ZeqT (Z.div (Qnum piu_zzc_mu_223_46_lit) zz46_D15) (Qnum piu_zzc_mu_223_lit).
Proof. vm_compute. exact mu46_id_refl. Qed.  (* GRADE: C *)

Lemma piu_zzc_mu46_lit_tail15 :
  zz46ZeqT (Z.modulo (Qnum piu_zzc_mu_223_46_lit) zz46_D15) piu_zzc_mu_223_46_tail.
Proof. vm_compute. exact mu46_id_refl. Qed.  (* GRADE: C *)

(* 4.6 dp44 agreement: floor44 of the recomputed face equals floor44 of  *)
(* the pinned literal.  Deepest provable agreement: the sigma/tau        *)
(* truncation error reaches about 3.3e-46, so dp45-46 are beyond the     *)
(* window (see 4.8).                                                     *)
Lemma piu_zzc_mu46_floor44_agrees_lit :
  zz46ZeqT (Z.div (Qnum piu_zzc_mu_223_46 * zz46_D44)%Z (Z.pos (Qden piu_zzc_mu_223_46)))
           (Z.div (Qnum piu_zzc_mu_223_46_lit * zz46_D44)%Z (Z.pos (Qden piu_zzc_mu_223_46_lit))).
Proof. vm_compute. exact mu46_id_refl. Qed.  (* GRADE: C *)

(* 4.7 recomputation-vs-pinned window: |mu46_lit - mu46| < 5 * 10^-46.   *)
(* Battery-exact value 3.2043e-46; the a-priori ceiling (sigma/tau^2 +   *)
(* 1/tau + 1) * 10^-46 < 4.8e-46 keeps the radius honest.                *)
Lemma piu_zzc_mu46_within_window :
  zz46QltT (Qabs (piu_zzc_mu_223_46_lit - piu_zzc_mu_223_46))
           (5 # zz46_P46)%Q.
Proof. vm_compute. exact mu46_id_refl. Qed.  (* GRADE: C *)

(* 4.8 beyond-window honesty face: floor45 of the recomputed face is     *)
(* t45_new + 1 (battery-exact).  Stated as-is; no dp45 agreement.        *)
Lemma piu_zzc_mu46_floor45 :
  zz46ZeqT (Z.div (Qnum piu_zzc_mu_223_46 * zz46_D45)%Z (Z.pos (Qden piu_zzc_mu_223_46)))
           piu_zzc_mu_223_46_recomp_floor45.
Proof. vm_compute. exact mu46_id_refl. Qed.  (* GRADE: C *)

(* 4.9 negative control 1: the 32-bit tree face reproduces its own        *)
(* dp32-46 tail 277576615570510 in-tree (V票四六 clause 1b, battery nc1).    *)
Lemma piu_zzc_mu223_truncq_tail46 :
  zz46ZeqT (Z.modulo (Z.div (Qnum piu_zzc_mu_223 * zz46_D46)%Z (Z.pos (Qden piu_zzc_mu_223)))
                   zz46_D15)
           piu_zzc_mu_223_artifact_truncq_tail.
Proof. vm_compute. exact mu46_id_refl. Qed.  (* GRADE: C *)

(* 4.10 negative control 2: the N/tau ratio reproduces its dp32-46 tail   *)
(* 277434585821130 (V票四六 clause 1a, battery nc2).                         *)
Lemma piu_zzc_mu_ratio_tail46 :
  zz46ZeqT (Z.modulo (Z.div (Qnum piu_zzc_mu_223_artifact_ratio * zz46_D46)%Z
                         (Z.pos (Qden piu_zzc_mu_223_artifact_ratio)))
                   zz46_D15)
           piu_zzc_mu_223_artifact_ratio_tail.
Proof. vm_compute. exact mu46_id_refl. Qed.  (* GRADE: C *)

(* 4.11 three-way tail exclusion (VSINGLE F-E shape, battery nc3). *)
Lemma piu_zzc_mu_tail_neq_ratio :
  zz46ZneqT piu_zzc_mu_223_46_tail piu_zzc_mu_223_artifact_ratio_tail.
Proof. vm_compute. exact mu46_id_refl. Qed.  (* GRADE: C *)

Lemma piu_zzc_mu_tail_neq_truncq :
  zz46ZneqT piu_zzc_mu_223_46_tail piu_zzc_mu_223_artifact_truncq_tail.
Proof. vm_compute. exact mu46_id_refl. Qed.  (* GRADE: C *)

Lemma piu_zzc_mu_tail_ratio_neq_truncq :
  zz46ZneqT piu_zzc_mu_223_artifact_ratio_tail piu_zzc_mu_223_artifact_truncq_tail.
Proof. vm_compute. exact mu46_id_refl. Qed.  (* GRADE: C *)

(* ============================================================ *)
(*  Section 5.  Closing audit: one Check and one Print Assumptions  *)
(*  per name; every exit must read Closed under the global context, *)
(*  matching the coqchk Axioms: none report.                        *)
(* ============================================================ *)

Check zz46ZeqT.
Check zz46ZneqT.
Check zz46QeqT.
Check zz46Qlt_bool.
Check zz46QltT.
Check zz46Qband.
Check zz46Bool_true.
Check zz46ZeqT_intro.
Check zz46ZltT_intro.
Check zz46_scale_cancel.
Check zz46_tail_lt_gen.
Check piu_zzc_sigma46.
Check piu_zzc_tau46.
Check piu_zzc_mu_223_46.
Check piu_zzc_mu_223_46_lit.
Check piu_zzc_mu_223_46_tail.
Check piu_zzc_mu_223_artifact_ratio_tail.
Check piu_zzc_mu_223_artifact_truncq_tail.
Check piu_zzc_mu_223_artifact_ratio.
Check piu_zzc_mu_223_46_recomp_floor45.
Check piu_zzc_sigma46_head32.
Check piu_zzc_tau46_head32.
Check piu_zzc_sigma46_tail_upper.
Check piu_zzc_tau46_tail_upper.
Check piu_zzc_sigma46_tail_band.
Check piu_zzc_tau46_tail_band.
Check piu_zzc_sigma46_refines.
Check piu_zzc_tau46_refines.
Check piu_zzc_mu46_floor31.
Check piu_zzc_mu46_floor26.
Check piu_zzc_mu46_band.
Check piu_zzc_mu46_mu223_floor31_agree.
Check piu_zzc_mu46_mu223_floor12_agree.
Check piu_zzc_mu46_lit_head31.
Check piu_zzc_mu46_lit_tail15.
Check piu_zzc_mu46_floor44_agrees_lit.
Check piu_zzc_mu46_within_window.
Check piu_zzc_mu46_floor45.
Check piu_zzc_mu223_truncq_tail46.
Check piu_zzc_mu_ratio_tail46.
Check piu_zzc_mu_tail_neq_ratio.
Check piu_zzc_mu_tail_neq_truncq.
Check piu_zzc_mu_tail_ratio_neq_truncq.

Print Assumptions zz46ZeqT.
Print Assumptions zz46ZneqT.
Print Assumptions zz46QeqT.
Print Assumptions zz46Qlt_bool.
Print Assumptions zz46QltT.
Print Assumptions zz46Qband.
Print Assumptions zz46Bool_true.
Print Assumptions zz46ZeqT_intro.
Print Assumptions zz46ZltT_intro.
Print Assumptions zz46_scale_cancel.
Print Assumptions zz46_tail_lt_gen.
Print Assumptions piu_zzc_sigma46.
Print Assumptions piu_zzc_tau46.
Print Assumptions piu_zzc_mu_223_46.
Print Assumptions piu_zzc_mu_223_46_lit.
Print Assumptions piu_zzc_mu_223_46_tail.
Print Assumptions piu_zzc_mu_223_artifact_ratio_tail.
Print Assumptions piu_zzc_mu_223_artifact_truncq_tail.
Print Assumptions piu_zzc_mu_223_artifact_ratio.
Print Assumptions piu_zzc_mu_223_46_recomp_floor45.
Print Assumptions piu_zzc_sigma46_head32.
Print Assumptions piu_zzc_tau46_head32.
Print Assumptions piu_zzc_sigma46_tail_upper.
Print Assumptions piu_zzc_tau46_tail_upper.
Print Assumptions piu_zzc_sigma46_tail_band.
Print Assumptions piu_zzc_tau46_tail_band.
Print Assumptions piu_zzc_sigma46_refines.
Print Assumptions piu_zzc_tau46_refines.
Print Assumptions piu_zzc_mu46_floor31.
Print Assumptions piu_zzc_mu46_floor26.
Print Assumptions piu_zzc_mu46_band.
Print Assumptions piu_zzc_mu46_mu223_floor31_agree.
Print Assumptions piu_zzc_mu46_mu223_floor12_agree.
Print Assumptions piu_zzc_mu46_lit_head31.
Print Assumptions piu_zzc_mu46_lit_tail15.
Print Assumptions piu_zzc_mu46_floor44_agrees_lit.
Print Assumptions piu_zzc_mu46_within_window.
Print Assumptions piu_zzc_mu46_floor45.
Print Assumptions piu_zzc_mu223_truncq_tail46.
Print Assumptions piu_zzc_mu_ratio_tail46.
Print Assumptions piu_zzc_mu_tail_neq_ratio.
Print Assumptions piu_zzc_mu_tail_neq_truncq.
Print Assumptions piu_zzc_mu_tail_ratio_neq_truncq.
