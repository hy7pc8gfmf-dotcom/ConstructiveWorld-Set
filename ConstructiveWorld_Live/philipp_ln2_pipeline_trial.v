(* Five-field header (landing compliance, batch SETCI-RSI-PRBATCH-20270101; content bytes follow). *)
(* Mission. Full-segment soundness trial of the ln2-side Philipp pipeline
   (qi_x16 -> philipp_residual_input -> philipp_kern_inhabit_k1), with an exact-Q
   BBP-ln2-type orbit instance to K=256; a pipeline soundness verification, not a
   normality claim (E-a anchor). *)
(* Dependencies. qi_x16, philipp_qi_face, philipp_residual_input,
   philipp_kern_inhabit_k1 (all in batch); Stdlib QArith surface only. *)
(* References. Wave order 029, ticket philipp-ln2-pipeline-fourstation-trial. *)
(* Constructivity. Zero axioms, zero Admitted; rocqchk reports Axioms: <none>; 32/32
   Print Assumptions faces read Closed under the global context at landing. *)
(* Build. coqc -native-compiler no -q -Q <dir> "" philipp_ln2_pipeline_trial.v; rocqchk
   -o -bytecode-compiler yes -Q <dir> "" philipp_ln2_pipeline_trial. *)
(* ========================================================================= *)
(* philipp_ln2_pipeline_trial.v - Wave PI-NORM-BREAKTHROUGH-20261226, seat   *)
(* ln2-pipeline-trial (order 029, ticket philipp-ln2-pipeline-fourstation-  *)
(* trial).                                                                  *)
(* Mission. Full-segment trial run of the ln2-side Philipp pipeline, the    *)
(*   post-ln2-closure standing route: station wiring qi_x16 ->              *)
(*   philipp_residual_input -> kern-k1 slice -> plug_wiring, each station's *)
(*   consumption positions explicit and machine-checked, with a BBP-ln2-    *)
(*   type orbit instance carried as an exact Q table up to K = 256, a       *)
(*   per-station pass/block state-machine read table, and designed-red      *)
(*   negative controls.  THE TRIAL IS A PIPELINE SOUNDNESS VERIFICATION,    *)
(*   NOT A NORMALITY CLAIM (E-a anchor).                                    *)
(* Dependencies. qi_x16 (13f7f572: qlt_bool/qcount/qi16_count/_Z/_cform,    *)
(*   E1..E6, batt_ints, qi16_battery_ok); philipp_qi_face (950ac34d: pq_wf, *)
(*   ppow16, pq_shadowfreq/pq_slack, pq_QI_pred, pq_qo, pq_vis_count,       *)
(*   pq_energy_finite, D04 pq_philipp_disp_bound); philipp_residual_input   *)
(*   (f06217bb: res_density, residual_thin, sumq, res_slack,                *)
(*   pipeline_window(_decompose), pipeline_total,                           *)
(*   residual_thin_absorb_pipeline); philipp_kern_inhabit_k1 (8d5d844a:     *)
(*   kik_k, kik_k_strict_dec, kik_qi_battery(_ok), kik_qlt2,                *)
(*   kik_minus_pos).  philipp_kernel_plug is NOT required: its upstream     *)
(*   philipp_residual_bound is ABSENT repo-wide (work-order first action    *)
(*   grep: zero hits in the Set main root; plug :100 declares the Require). *)
(*   Station 4 is recorded TR_BLOCK at that blocking root - see Section 4.  *)
(* References. philipp_kernel_plug.v:96-100 (Require chain), :108-116 (T01  *)
(*   sig, T02 socket), :137-155 (T03 socket-to-main-chain), :218-254 (T12/  *)
(*   T13 bridges), :355-410 (battery rows), qi_x16.v:258-261 (qlt_bool),    *)
(*   :285-286/:362-369/:551-560 (count/_Z/_cform), :573-577 (battery),      *)
(*   philipp_qi_face.v:141/:235-254/:386-395/:476-483,                      *)
(*   philipp_residual_input.v:162-167/:255-256/:289-299/:312-313/:334-340,  *)
(*   philipp_kern_inhabit_k1.v:212-217 (strict_dec), :303/:308 (batteries), *)
(*   shared canon SHARED-PI-NORM-20261226 (E-a anchor, four certificates).  *)
(* Constructivity. Zero Axiom/Admitted/sorry/vm_cast_no_check/Reals; zero   *)
(*   statement-level Prop data faces (bool faces qlt_bool/Qeq_bool/Qle_bool; *)
(*   the only Prop statements are premise-carried conditional bridges in    *)
(*   the plug-template shape, premises as explicit arguments).  Main        *)
(*   constructive faces Defined.; vm_compute Examples Qed. (precedent       *)
(*   kern-k1).  Inhabitation of pq_QI_pred for any concrete orbit is NOT    *)
(*   claimed (open gap K1/G-2).  The ln2 partial sums are exact Q reads     *)
(*   only: the series-value identity and base-2 normality of ln2 are NOT    *)
(*   proven here and carry no real-number face (E-a anchor).                *)
(* Build. coqc -native-compiler no -q -Q . "" philipp_ln2_pipeline_trial.v  *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat ZArith QArith Qabs Lia Lqa List.
Require Import qi_x16.
Require Import philipp_qi_face.
Require Import philipp_residual_input.
Require Import philipp_kern_inhabit_k1.

Open Scope Q_scope.

(* ===== Section 0. Trial carriers: station state machine type. ===== *)

(* The trial state machine carrier (Set-borne, two readings).  PASS means   *)
(* the station's consumption position is wired and machine-checked in this  *)
(* file; BLOCK means the station stops at a registered blocking root.       *)
Inductive plt_station_state : Set :=
  | PLT_PASS : plt_station_state
  | PLT_BLOCK : plt_station_state.

(* ===== Section 1. Station 1 (qi_x16) wiring: the receipt battery and its  *)
(* dual/bounds rows, consumed at named faces. ===== *)

(* Consumption positions (station 1 -> qi_x16.v):                           *)
(*   qi16_battery_ok   (qi_x16.v:615-617)  : the whole receipt battery.     *)
(*   dual_ok           (qi_x16.v:587-588)  : enumerated = closed count.     *)
(*   bound_ok          (qi_x16.v:591-594)  : both +-2 directions.           *)
(*   batt_ints, E1..E6 (qi_x16.v:573-577).                                  *)

(* THE station-1 consumption face: the upstream battery theorem consumed    *)
(* verbatim (theorem-level wiring, no recomputation). *)
Example plt_s1_station_ok : qi16_battery = true.
Proof. exact qi16_battery_ok. Qed.

(* Local bool row re-firing the two row faces over the battery intervals.   *)
Definition plt_s1_row : bool :=
  andb (forallb (fun ab => dual_ok 1 ab) batt_ints)
       (forallb (fun k => forallb (fun ab => bound_ok k ab) batt_ints) (seq 1 8)).

Example plt_s1_row_ok : plt_s1_row = true.
Proof. vm_compute. reflexivity. Qed.

(* ===== Section 2. Station 2 (philipp_residual_input) wiring: window       *)
(* constants, decomposition identity, absorption chain. ===== *)

(* Consumption positions (station 2 -> philipp_residual_input.v):           *)
(*   pipeline_window           (:289-291)  : the QI-shaped window face.     *)
(*   pipeline_window_decompose (:297-299)  : the +2/16^k constant identity. *)
(*   res_slack                 (:255-256)  : (N*delta+c)*(16^k*mu+2).       *)
(*   pipeline_total            (:312-313)  : per-layer QI count total.      *)
(*   residual_thin_absorb_pipeline (:334-340): the absorption theorem.     *)

(* [unconditional] Verbatim restatement of the decomposition identity       *)
(* (consumption face; closes by exact consumption of the upstream lemma).   *)
Lemma plt_s2_window_decompose_restate :
  forall (k : nat) (lenN delta c mu : Q) (N : nat),
    pipeline_window k lenN delta c mu (delta * mu) N
    == q16pow k * lenN + res_slack k N delta c mu + (2#1) * qof_nat N.
Proof. exact pipeline_window_decompose. Qed.

(* [CONDITIONAL] Verbatim restatement of the absorption chain with the      *)
(* residual indicator as an explicit parameter (the plug's T17 shape minus  *)
(* the absent resbd binding; premises stay explicit arguments).             *)
Lemma plt_s2_absorb_restate :
  forall (k N : nat) (bad : nat -> bool) (A B : nat -> Q) (delta c mu eps : Q),
    residual_thin bad A B delta c mu ->
    (forall m, (m < N)%nat -> (0 <= A m)%Q /\ (A m <= B m)%Q /\ (B m <= 1)%Q) ->
    (delta * mu <= eps)%Q ->
    (pipeline_total k A B N
       <= pipeline_window k (sumq (fun m => B m - A m) N) delta c mu eps N)%Q.
Proof. exact residual_thin_absorb_pipeline. Qed.

(* Numeric bite at (k=1, lenN=3/8, delta=1, c=0, mu=1/8, eps=delta*mu,      *)
(* N=8): window = 16*3/8 + 32 + 16 = 54 on both sides (Fraction             *)
(* pre-verified, out/py-preverify.log). *)
Definition plt_s2_row_const : bool :=
  Qeq_bool (pipeline_window 1 (3#8) 1 0 (1#8) (1#8) 8)
           (q16pow 1 * (3#8) + res_slack 1 8 1 0 (1#8) + (2#1) * qof_nat 8).

Example plt_s2_row_const_ok : plt_s2_row_const = true.
Proof. vm_compute. reflexivity. Qed.

(* Numeric absorb bite: four unit-halfwindow layers [0,1/2), trivial        *)
(* residual (all-clear indicator), delta=1, c=0, mu=eps=1/8.  Total = 4*8   *)
(* cells = 32 under window 16*(2 + 4/8) + 2*(4+4) = 56.  The thin premise   *)
(* is machine-inhabited below (density lemma + all-false indicator). *)
Definition plt_bad0 : nat -> bool := fun _ => false.
Definition plt_A4 : nat -> Q := fun _ => (0#1).
Definition plt_B4 : nat -> Q := fun _ => (1#2).

Lemma plt_density_le_N : forall (bad : nat -> bool) (N : nat),
  (res_density bad N <= N)%nat.
Proof.
  intros bad N. induction N as [|n IH]; cbn [res_density].
  - lia.
  - destruct (bad n); lia.
Defined.

Lemma plt_thin4 : residual_thin plt_bad0 plt_A4 plt_B4 (1#1) (0#1) (1#8).
Proof.
  repeat split; try
    (unfold Qle; cbn [Qnum Qden Qplus Qmult inject_Z Z.of_nat]; lia).
  - intro N.
    assert (Hz : res_density plt_bad0 N = 0%nat) by
      (induction N as [|n IH];
       [ cbn [plt_bad0 res_density]; lia
       | cbn [plt_bad0 res_density]; lia ]).
    rewrite Hz.
    assert (H0 : qof_nat 0 = (0#1)%Q) by reflexivity.
    rewrite H0. pose proof (pq_qof_nat_nonneg N) as Hn. lra.
  - intros m Hm. discriminate Hm.
Defined.

Definition plt_s2_row_absorb : bool :=
  Qle_bool (pipeline_total 1 plt_A4 plt_B4 4)
           (pipeline_window 1 (sumq (fun m => plt_B4 m - plt_A4 m) 4)
              1 0 (1#8) (1#8) 4).

Example plt_s2_row_absorb_ok : plt_s2_row_absorb = true.
Proof. vm_compute. reflexivity. Qed.

(* ===== Section 3. Station 3 (kern-k1 slice) wiring: strict decrease,      *)
(* value gates, slice battery. ===== *)

(* Consumption positions (station 3 -> philipp_kern_inhabit_k1.v):          *)
(*   kik_k               (:84-86)   : the BBP pi summand k(n).              *)
(*   kik_k_strict_dec    (:212-217) : bool-carried strict-decrease theorem. *)
(*   kik_qi_battery(_ok) (:291-304) : 12-slot QI-instance battery.          *)
(*   kik_k1_value(_ok)   (:307-309) : k(1) = 106/819 value gate.            *)
(*   kik_qlt2, kik_minus_pos (:59-70)  : comparison kernels reused below.   *)

(* Value gates (Fraction pre-verified, out/py-preverify.log). *)
Definition plt_s3_row_values : bool :=
  andb (Qeq_bool (kik_k 1) (106#819))
       (andb (Qeq_bool (kik_k 2) (829#19635))
             (Qeq_bool (kik_k 3) (316#15225))).

Example plt_s3_row_values_ok : plt_s3_row_values = true.
Proof. vm_compute. reflexivity. Qed.

(* THE wired consumption of the station-3 theorem: the decrease claim at    *)
(* n = 1 and n = 4 rides through kik_k_strict_dec (not recomputation). *)
Example plt_s3_dec_2 : qlt_bool (kik_k 2) (kik_k 1) = true.
Proof. apply kik_k_strict_dec. lia. Qed.

Example plt_s3_dec_5 : qlt_bool (kik_k 5) (kik_k 4) = true.
Proof. apply kik_k_strict_dec. lia. Qed.

Example plt_s3_battery_ok : kik_qi_battery = true.
Proof. exact kik_qi_battery_ok. Qed.

Example plt_s3_k1value_ok : kik_k1_value = true.
Proof. exact kik_k1_value_ok. Qed.

(* ===== Section 4. Station 4 (plug_wiring) wiring: available plug faces    *)
(* restated on-shore; the resbd engagement is BLOCKED. ===== *)

(* REGISTERED BLOCKING ROOT (E-a anchor, declared, not pretended).  The     *)
(* plug's engagement rows (philipp_kernel_plug.v T15/T16/T17/T19/T20 and    *)
(* battery Row 4, :289-328/:357-382) bind philipp_residual_bound data       *)
(* faces (resbd_bad, resbd_thin_band, resbd_band_absorb, resbd_lin12,       *)
(* resbd_witness_set).  That upstream module is ABSENT on this host: the    *)
(* work-order first action (grep philipp_residual_bound over the Set main   *)
(* root) returned zero hits, and plug :100 declares `Require Import         *)
(* philipp_residual_bound.` (file not on disk anywhere; the kern-k1 seat    *)
(* registered the same deviation, EXP-20261227-0004).  The trial stops at   *)
(* the blocking root: no resbd face is restated, no stand-in is cast, and   *)
(* station 4 reads TR_BLOCK in the state table (Section 6).                 *)

(* Available plug faces restated here (the plug rows that need only         *)
(* qi_x16 + philipp_qi_face, both on shore):                                *)
(*   T02 socket      (philipp_kernel_plug.v:120-127)                        *)
(*   T03 socket chain (:137-155, consumes D04 pq_philipp_disp_bound)        *)
(*   T10 scale kernel (:196-201), T12/T13 bridges (:218-254)                *)
(*   Row 1 / Row 3 numeric shapes (:357-381)                                *)

(* [unconditional] T10-shape scale kernel on explicit Qmake records. *)
Lemma plt_scale_id : forall (n : Z) (d : positive),
  Qmake n d * inject_Z (Z.pos d) == inject_Z n.
Proof.
  intros n d. unfold Qeq, Qmult, inject_Z. simpl.
  rewrite Pos.mul_1_r. ring.
Defined.

(* [unconditional] T12-shape frequency-count bridge. *)
Lemma plt_freq_bridge : forall (k : nat) (a b : Q),
  pq_shadowfreq k a b * inject_Z (Z.pos (ppow16 k)) == inject_Z (qi16_countZ k a b).
Proof.
  intros k a b. unfold pq_shadowfreq. apply plt_scale_id.
Defined.

(* [unconditional] T13-shape slack bridge: the +2 constant is one object at *)
(* both scales. *)
Lemma plt_slack_bridge : forall k : nat,
  pq_slack k * inject_Z (Z.pos (ppow16 k)) == (2#1)%Q.
Proof.
  intro k. unfold pq_slack. apply plt_scale_id.
Defined.

(* [CONDITIONAL] T02-shape socket (type face). *)
Definition plt_socket (x0 : Q) (E : nat -> Q) (B : Q) (phi : nat -> Q -> Q)
  : Prop :=
  (0 <= x0)%Q /\ (x0 < 1)%Q /\ pq_energy_finite E B
    /\ pq_qinglang (pq_qo x0 E) /\ pq_QI_pred (pq_qo x0 E) phi B.

(* [CONDITIONAL] T03-shape socket-to-main-chain: consumes D04               *)
(* (pq_philipp_disp_bound, Section-discharged on Hqi only; the plug's own   *)
(* call shape philipp_kernel_plug.v:152-154). *)
Lemma plt_socket_main_chain :
  forall (x0 : Q) (E : nat -> Q) (B : Q) (phi : nat -> Q -> Q),
    plt_socket x0 E B phi ->
    forall (N : nat) (a b : Q), pq_wf a b ->
      Qabs (qof_nat (pq_vis_count (pq_qo x0 E) N a b)
            - qof_nat N * (b - a))
      <= (phi N B + qof_nat N * pq_slack 1)%Q.
Proof.
  intros x0 E B phi [Hlo [Hhi [Hsum [Hcl Hqi]]]] N a b Hwf.
  exact (pq_philipp_disp_bound x0 E B phi Hqi N a b Hwf).
Qed.

(* Numeric rows: the plug's Row-1 window pair over k in [1..8] x batt_ints, *)
(* the Row-3 slack pins (2/16 = 1/8, 2/256 = 1/128) and the T12 bridge bite *)
(* at (k = 3, E4), plus a zero-orbit visit bite at the E4 slot. *)
Definition plt_orbit0 : nat -> Q := fun _ => (0#1).

Definition plt_s4_row : bool :=
  andb (Qeq_bool (pq_slack 1) (1#8))
       (andb (Qeq_bool (pq_slack 2) (1#128))
             (andb (Qeq_bool (pq_shadowfreq 3 (fst E4) (snd E4)
                        * inject_Z (Z.pos (ppow16 3)))
                        (inject_Z (qi16_countZ 3 (fst E4) (snd E4))))
                   (forallb (fun k =>
                      forallb (fun ab =>
                        andb (Qle_bool (pq_shadowfreq k (fst ab) (snd ab))
                                       ((snd ab - fst ab) + pq_slack k))
                             (Qle_bool ((snd ab - fst ab) - pq_slack k)
                                       (pq_shadowfreq k (fst ab) (snd ab))))
                        batt_ints)
                      (seq 1 8)))).

Example plt_s4_row_ok : plt_s4_row = true.
Proof. vm_compute. reflexivity. Qed.

Definition plt_s4_orbit_bite : bool :=
  Qeq_bool (qof_nat (pq_vis_count plt_orbit0 8 (fst E4) (snd E4))) (qof_nat 8).

Example plt_s4_orbit_bite_ok : plt_s4_orbit_bite = true.
Proof. vm_compute. reflexivity. Qed.

(* ===== Section 5. The ln2 payload: BBP-ln2-type orbit instance, exact Q   *)
(* table to K = 256. ===== *)

(* PAYLOAD HONESTY (E-a anchor).  The orbit carried here is the BBP-ln2-    *)
(* type series S_K = sum_{k=1..K} 1/(k*2^k): the partial sums below are     *)
(* exact Q machine reads (machine-exact face).  The real-analysis identity  *)
(* "S_infinity = ln 2" is NOT carried in this file (no Reals carrier), and  *)
(* base-2 normality of ln2 is UNPROVEN everywhere (it sits behind the same  *)
(* Bailey-Crandall class wall as pi).  Zero normality language.             *)

(* Binary positive power 2^k (NEVER Nat.pow: unary nat at k = 256 is the    *)
(* 2^256-constructor bomb - the qi_x16.v:588-590 unary-nat pit class        *)
(* (unary nat forbids evaluating 16^k); this seat hit it first-hand,        *)
(* compile run 1 burned 343 s CPU / 13 GB RSS on it and was terminated). *)
Fixpoint plt_p2 (k : nat) : positive :=
  match k with
  | O => 1%positive
  | S m => 2%positive * plt_p2 m
  end.

(* Denominator of term k: k * 2^k, positive by construction (no Qdiv/Qinv). *)
(* Pos.of_nat k = k for every k >= 1 (Pos.of_nat (S n) = Pos.of_succ_nat n  *)
(* = n + 1, cf. the proven kik_pdz face); the k = 0 slot is never forced    *)
(* because plt_l2_term is only ever applied to S m. *)
Definition plt_l2_den (k : nat) : positive :=
  Pos.of_nat k * plt_p2 k.

(* Term k = 1/(k*2^k) as a Qmake. *)
Definition plt_l2_term (k : nat) : Q := Qmake 1 (plt_l2_den k).

(* Partial sum S_K = sum_{k=1..K} plt_l2_term k. *)
Fixpoint plt_l2_prefix (n : nat) : Q :=
  match n with
  | O => Qmake 0 1
  | S m => Qplus (plt_l2_prefix m) (plt_l2_term (S m))
  end.

(* THE TABLE (single-pass chain): plt_l2_chain K = [S_K, S_{K-1}, ..., S_0]. *)
Fixpoint plt_l2_chain (n : nat) : list Q :=
  match n with
  | O => Qmake 0 1 :: nil
  | S m => let rest := plt_l2_chain m in
           Qplus (plt_l2_term (S m)) (hd (Qmake 0 1) rest) :: rest
  end.

(* The ascending exact Q table [S_1, ..., S_256]: rev the chain gives       *)
(* [S_0, S_1, ..., S_256]; tl drops the S_0 head slot. *)
Definition plt_l2_table : list Q := tl (rev (plt_l2_chain 256)).

(* Table length face. *)
Definition plt_len_ok : bool := Nat.eqb (length plt_l2_table) 256.

Example plt_len_ok_true : plt_len_ok = true.
Proof. vm_compute. reflexivity. Qed.

(* Spot battery: exact pins at S_1..S_4, S_16, S_32, S_64, S_128, S_256     *)
(* (all Fraction pre-verified in out/py-preverify.log; S_256 carries        *)
(* 186-digit reduced numerator and denominator). *)
Definition plt_spot_list : list (nat * Q) :=
  (0%nat, (1#2)) :: (1%nat, (5#8)) :: (2%nat, (2#3)) :: (3%nat, (131#192)) ::
  (15%nat, (32739453941#47233105920)) ::
  (31%nat, (429895798848743086730197#620208537104218167705600)) ::
  (63%nat, (3023365856228144500681042094895944098787640077#
            4361794927573358792789214461006653544328069120)) ::
  (127%nat, (3149693872330451438396562858565265884100743432849211192735067262597086744798042998098242246223#
             4544047729929498128023140491877541857322531424803019859136875575917690656588138843400568832000)) ::
  (255%nat, (267662128554789064524432268482415176782473454915267995412264724742879415278513144671060405351058257983015365515409495004890822952797647344932177232950356984275446025555079441032047464919#
             386154825499778389456913871757880745498043065562674522405165596604947185791702028040972532430432550272043983263674956557704071830869768143654402683028799988296887230701021663671300915200)) ::
  nil.

Definition plt_spot_ok (p : nat * Q) : bool :=
  Qeq_bool (nth (fst p) plt_l2_table (Qmake 0 1)) (snd p).

Definition plt_spot_battery : bool := forallb plt_spot_ok plt_spot_list.

Example plt_spot_battery_ok : plt_spot_battery = true.
Proof. vm_compute. reflexivity. Qed.

(* Term positivity kernel (definitional transfer via kik_qlt2). *)
Lemma plt_l2_term_pos : forall k : nat, Qlt (Qmake 0 1) (plt_l2_term k).
Proof.
  intro k. apply kik_qlt2.
  rewrite Z.mul_0_l, Z.mul_1_l. lia.
Defined.

(* Strict monotone step of the orbit: S_n < S_{n+1}. *)
Lemma plt_l2_prefix_lt : forall n : nat, Qlt (plt_l2_prefix n) (plt_l2_prefix (S n)).
Proof.
  intro n.
  assert (Hid : (plt_l2_prefix (S n) - plt_l2_prefix n)%Q == plt_l2_term (S n)).
  { cbn [plt_l2_prefix]. ring. }
  apply kik_minus_pos. rewrite Hid. apply plt_l2_term_pos.
Defined.

(* Bool-carried monotonicity row over the first 64 steps. *)
Definition plt_mono_row : bool :=
  forallb (fun n => qlt_bool (plt_l2_prefix n) (plt_l2_prefix (S n))) (seq 0 64).

Example plt_mono_row_ok : plt_mono_row = true.
Proof. vm_compute. reflexivity. Qed.

(* The wired theorem face: monotonicity at spot steps through the lemma. *)
Example plt_mono_1 : qlt_bool (plt_l2_prefix 1) (plt_l2_prefix 2) = true.
Proof. apply (proj2 (qlt_bool_iff (plt_l2_prefix 1) (plt_l2_prefix 2))).
  apply plt_l2_prefix_lt. Qed.

Example plt_mono_16 : qlt_bool (plt_l2_prefix 16) (plt_l2_prefix 17) = true.
Proof. apply (proj2 (qlt_bool_iff (plt_l2_prefix 16) (plt_l2_prefix 17))).
  apply plt_l2_prefix_lt. Qed.

(* ===== Section 6. Per-station state machine read table and aggregate. ===== *)

(* Consumption positions (station 4 -> this file's Section 4): the socket   *)
(* chain, the two bridges, and the numeric rows are wired green; the resbd  *)
(* engagement rows are absent at the declared blocking root, so station 4   *)
(* reads BLOCK.  Stations 1..3 read PASS on the consumed faces above. *)
Definition plt_station (i : nat) : plt_station_state :=
  match i with
  | O => PLT_PASS        (* S1 qi_x16              *)
  | S O => PLT_PASS      (* S2 philipp_residual_input *)
  | S (S O) => PLT_PASS  (* S3 kern-k1 slice       *)
  | _ => PLT_BLOCK       (* S4 plug_wiring: blocked at philipp_residual_bound *)
  end.

Definition plt_state_b (i : nat) : bool :=
  match plt_station i with PLT_PASS => true | PLT_BLOCK => false end.

(* Read table row: stations 1..3 PASS, station 4 BLOCK. *)
Definition plt_state_row : bool :=
  andb (plt_state_b 0) (andb (plt_state_b 1)
         (andb (plt_state_b 2) (negb (plt_state_b 3)))).

Example plt_state_row_ok : plt_state_row = true.
Proof. vm_compute. reflexivity. Qed.

(* ===== Section 7. Designed-red negative controls (all expected false). ===== *)

(* nc1 (station 1): tightened upper window without the +2 slack must FAIL   *)
(* on E4 = [0,1/32) at k=1 (count 1 > 1/2).  qi_x16.v:595-597 shape. *)
Definition plt_nc1 : bool :=
  Qle_bool (inject_Z (qi16_countZ 1 (fst E4) (snd E4)))
           (q16pow 1 * (snd E4 - fst E4)).

(* nc2 (station 2): window-constant tamper, +3 instead of +2 must FAIL      *)
(* (54 vs 62; out/py-preverify.log). *)
Definition plt_nc2 : bool :=
  Qeq_bool (pipeline_window 1 (3#8) 1 0 (1#8) (1#8) 8)
           (q16pow 1 * (3#8) + res_slack 1 8 1 0 (1#8) + (3#1) * qof_nat 8).

(* nc3 (station 3): value-gate tamper, k(1) claimed 106/820 must FAIL       *)
(* (true value 106/819). *)
Definition plt_nc3 : bool := Qeq_bool (kik_k 1) (106#820).

(* nc4 (ln2 table): spot tamper at index 3, S_4 claimed 132/192 must FAIL   *)
(* (true value 131/192). *)
Definition plt_nc4 : bool :=
  Qeq_bool (nth 3 plt_l2_table (Qmake 0 1)) (132#192).

(* nc5 (state machine): status tamper - claiming station 4 PASS must FAIL   *)
(* (the registered block is load-bearing). *)
Definition plt_nc5 : bool := plt_state_b 3.

Example plt_nc1_red : plt_nc1 = false.
Proof. vm_compute. reflexivity. Qed.

Example plt_nc2_red : plt_nc2 = false.
Proof. vm_compute. reflexivity. Qed.

Example plt_nc3_red : plt_nc3 = false.
Proof. vm_compute. reflexivity. Qed.

Example plt_nc4_red : plt_nc4 = false.
Proof. vm_compute. reflexivity. Qed.

Example plt_nc5_red : plt_nc5 = false.
Proof. vm_compute. reflexivity. Qed.

(* ===== Section 8. The aggregate trial battery. ===== *)

Definition plt_trial_battery : bool :=
  andb plt_s1_row
       (andb plt_s2_row_const
             (andb plt_s2_row_absorb
                   (andb plt_s3_row_values
                         (andb plt_s4_row
                               (andb plt_s4_orbit_bite
                                     (andb plt_len_ok
                                           (andb plt_spot_battery
                                                 (andb plt_mono_row
                                                       plt_state_row)))))))).

Example plt_trial_battery_ok : plt_trial_battery = true.
Proof. vm_compute. reflexivity. Qed.

(* ===== Four-evidence close: axiom audit of every named face.  Each line   *)
(* below must report Closed under the global context. ===== *)

Print Assumptions plt_s1_station_ok.
Print Assumptions plt_s1_row_ok.
Print Assumptions plt_s2_window_decompose_restate.
Print Assumptions plt_s2_absorb_restate.
Print Assumptions plt_thin4.
Print Assumptions plt_s2_row_const_ok.
Print Assumptions plt_s2_row_absorb_ok.
Print Assumptions plt_s3_row_values_ok.
Print Assumptions plt_s3_dec_2.
Print Assumptions plt_s3_dec_5.
Print Assumptions plt_s3_battery_ok.
Print Assumptions plt_s3_k1value_ok.
Print Assumptions plt_scale_id.
Print Assumptions plt_freq_bridge.
Print Assumptions plt_slack_bridge.
Print Assumptions plt_socket_main_chain.
Print Assumptions plt_s4_row_ok.
Print Assumptions plt_s4_orbit_bite_ok.
Print Assumptions plt_len_ok_true.
Print Assumptions plt_spot_battery_ok.
Print Assumptions plt_l2_term_pos.
Print Assumptions plt_l2_prefix_lt.
Print Assumptions plt_mono_row_ok.
Print Assumptions plt_mono_1.
Print Assumptions plt_mono_16.
Print Assumptions plt_state_row_ok.
Print Assumptions plt_nc1_red.
Print Assumptions plt_nc2_red.
Print Assumptions plt_nc3_red.
Print Assumptions plt_nc4_red.
Print Assumptions plt_nc5_red.
Print Assumptions plt_trial_battery_ok.
