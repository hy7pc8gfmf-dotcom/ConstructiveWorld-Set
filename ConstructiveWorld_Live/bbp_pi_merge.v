(* ========================================================================= *)
(* bbp_pi_merge.v - the four t-form sub-segments sum_k t^(8k+s)/(8k+s) with  *)
(* s in {1,4,5,6} and the BBP signature (4,-2,-1,-1) merged into one         *)
(* partial-sum fixpoint (RED32-018 synthesis item).                          *)
(* Mission. One expression mseg t K = sum_{j<=K} t^(8j) * kern t j with the  *)
(*   merged kernel kern t j = 4*t/(8j+1) - 2*t^4/(8j+4) - t^5/(8j+5) -       *)
(*   t^6/(8j+6); the synthesis theorem merge_fourseg is pure Q-layer algebra *)
(*   (induction on K over the four-way power split plus ring); zero limits,  *)
(*   zero convergence statements, zero Real face; the t = 1/2 value faces    *)
(*   are value faces of the merge identity, not pi values.                   *)
(* Dependencies. C0_SetOrderQ, pn3_atan_series, bbp_pi_qdef (live Require,   *)
(*   zero redefinition; the chain stays merge -> qdef -> live tree).         *)
(* References. bbp_pi_qdef.v:17-23 (definitional identity consumption),      *)
(*   :261 seg_inv, :308-312 tseg (the named object), :324-333 first-value    *)
(*   faces, :337-340 tseg_block0 (regression pin 3763/1920), :488-489        *)
(*   bbp_core, :789-798 bbp_sum_fourseg (truncation-level precedent),        *)
(*   :804-808 bbp_sharp_room; pn3_atan_series.v:46-59,201,488-512;           *)
(*   bbp_pi_integral.v:154-162 bbp4, :721-746 uform_bbp4_link (the u-form    *)
(*   analog, cited not Required); the shared pi-norm brief; the merge scope  *)
(*   notes sec.1.2 and sec.2 edge 1.                                         *)
(* Constructivity. Zero axiom, zero Admitted, zero skip, zero Section, zero  *)
(*   Hypothesis; nothing here asserts BBP = pi beyond the definitional       *)
(*   consumption above; identity is not normality, no normality claim        *)
(*   anywhere, no reading-grade upgrade, bbp16_pending_face stays            *)
(*   unpopulated.                                                            *)
(* Build. bash cpu_guard.sh -- coqc -native-compiler no -bytecode-compiler   *)
(*   yes, empty prefix, Rocq 9.3.0; external check battery_merge.py          *)
(*   (Fraction-exact, zero float): zero mismatches over t in {1/2, 1/3},     *)
(*   K = 0..12, NC1/NC2/NC3 all DETECTED, three runs byte-identical.         *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Lia Lqa.
Require Import C0_SetOrderQ pn3_atan_series bbp_pi_qdef.

Open Scope Q_scope.

(* -- 0. The merged kernel and the merged partial sum (the single face) ---- *)

(* kern t j: the merged kernel per index j.  The four BBP coefficients       *)
(* (4,-2,-1,-1) against the four segment denominators (8j+s), s=1,4,5,6,    *)
(* with the t-powers factored out by the segment shift s.  Consumes the bbp_pi_qdef     *)
(* seg_inv (:261) and pn3 qpow_nat (:488-492); t is an arbitrary Q.         *)
Definition kern (t : Q) (j : nat) : Q :=
  (4#1) * qpow_nat t 1 * seg_inv 1 j
  + (-2#1) * qpow_nat t 4 * seg_inv 4 j
  + (-1#1) * qpow_nat t 5 * seg_inv 5 j
  + (-1#1) * qpow_nat t 6 * seg_inv 6 j.

(* mseg t K: the single expression, sum_{j<=K} t^(8j) * kern t j.           *)
(* Summation convention matches the bbp_pi_qdef tseg :308-312 (partial sums over        *)
(* k <= K, term 0 included) so the merge lines up term by term.             *)
Fixpoint mseg (t : Q) (K : nat) : Q :=
  match K return Q with
  | 0%nat => qpow_nat t (8 * 0)%nat * kern t 0
  | S K'%nat => mseg t K' + qpow_nat t (8 * S K')%nat * kern t (S K')
  end.

(* Definitional step faces (interface mirrors of bbp_pi_integral pseru_S :623-626).     *)
Lemma mseg_0 : forall t : Q, QeqS (mseg t 0) (qpow_nat t (8 * 0)%nat * kern t 0).
Proof. intro t. apply QeqS_refl. Defined.

Lemma mseg_S : forall (t : Q) (K : nat),
  QeqS (mseg t (S K)) (mseg t K + qpow_nat t (8 * S K)%nat * kern t (S K)).
Proof. intros t K. apply QeqS_refl. Defined.

(* -- 1. The four-subsegment synthesis theorem ------------------------------ *)

(* THE synthesis (the named object): the four separate t-form partial sums  *)
(* with coefficients (4,-2,-1,-1) equal the single expression mseg t K.     *)
(* Unconditional: all t : Q, all K : nat; the proof is K-induction over the *)
(* four-way split t^(8j+s) == t^(8j) * t^s (pn3 qpow_nat_mul :503-512)      *)
(* closed by ring.  The u-form truncation-level precedent is bbp_pi_qdef            *)
(* bbp_sum_fourseg :789-798; this is its t-form transpose.                  *)
Theorem merge_fourseg : forall (t : Q) (K : nat),
  QeqS ((4#1) * tseg t 1 K + (-2#1) * tseg t 4 K
        + (-1#1) * tseg t 5 K + (-1#1) * tseg t 6 K)
       (mseg t K).
Proof.
  intros t K. induction K as [|K IH].
  - apply qeqS_intro. cbn [tseg mseg]. unfold kern.
    replace (8 * 0)%nat with 0%nat by lia.
    cbn [qpow_nat]. ring.
  - apply qeqS_intro. cbn [tseg mseg]. unfold kern.
    pose proof (qeqS_eq_arg _ _ IH) as E.
    assert (X1 : qpow_nat t (8 * S K + 1)%nat == qpow_nat t (8 * S K)%nat * qpow_nat t 1)
      by exact (qeqS_eq_arg _ _ (qpow_nat_mul t (8 * S K) 1)).
    assert (X4 : qpow_nat t (8 * S K + 4)%nat == qpow_nat t (8 * S K)%nat * qpow_nat t 4)
      by exact (qeqS_eq_arg _ _ (qpow_nat_mul t (8 * S K) 4)).
    assert (X5 : qpow_nat t (8 * S K + 5)%nat == qpow_nat t (8 * S K)%nat * qpow_nat t 5)
      by exact (qeqS_eq_arg _ _ (qpow_nat_mul t (8 * S K) 5)).
    assert (X6 : qpow_nat t (8 * S K + 6)%nat == qpow_nat t (8 * S K)%nat * qpow_nat t 6)
      by exact (qeqS_eq_arg _ _ (qpow_nat_mul t (8 * S K) 6)).
    rewrite (Qeq_sym _ _ E). rewrite X1, X4, X5, X6. ring.
Qed.

(* -- 2. Value faces at t = 1/2 (cross-check-pinned, VALUE, no upgrade) --------- *)
(* The t = 1/2 face is the value face of the merge identity, NOT a pi value *)
(* (t^8 = 1/256 != 1/16, RED-16b anchor bbp_pi_integral.v :851-855).                      *)

(* VALUE. Regression gate (the scope notes, edge 1): the merged single expression   *)
(* at K = 0 bites the bbp_pi_qdef tseg_block0 :337-340 (3763/1920).                     *)
Lemma mseg_half_0 : QeqS (mseg (1#2) 0) (3763#1920).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

(* VALUE. Kernel face at K = 0: kernel layer and sum layer agree because    *)
(* t^(8*0) = 1 (external-check LIT kern_half_0, byte-identical).                   *)
Lemma kern_half_0 : QeqS (kern (1#2) 0) (3763#1920).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

(* unconditional consumption face: the same literal reached through the     *)
(* merge theorem M-01 plus the live bbp_pi_qdef tseg_block0 pin, with zero          *)
(* computation in the chain.                                                *)
Lemma mseg_half_0_via_merge : QeqS (mseg (1#2) 0) (3763#1920).
Proof.
  apply qeqS_intro.
  apply (Qeq_trans _ ((4#1) * tseg (1#2) 1 0 + (-2#1) * tseg (1#2) 4 0
                      + (-1#1) * tseg (1#2) 5 0 + (-1#1) * tseg (1#2) 6 0)).
  - apply (Qeq_sym _ _ (qeqS_eq_arg _ _ (merge_fourseg (1#2) 0))).
  - exact (qeqS_eq_arg _ _ tseg_block0).
Defined.

(* VALUE. Cross-check-pinned literals (battery_merge.py LIT lines, byte-identical; *)
(* new pins of this leaf, K = 1..3; the external check ran K = 0..12 with zero     *)
(* mismatch, so these are instance anchors, not new statements).            *)
Lemma mseg_half_1 : QeqS (mseg (1#2) 1) (263097719#134184960).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma mseg_half_2 : QeqS (mseg (1#2) 2) (12595024707401#6423702405120).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Lemma mseg_half_3 : QeqS (mseg (1#2) 3) (467527318189566197#238447833278054400).
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

(* unconditional consumption face: the four-segment combination (the theorem's  *)
(* left-hand side) lands on the same external-check literal through merge_fourseg  *)
(* at the truncation instance K = 3 (the scope notes, edge 1 instance-gate shape).  *)
Lemma merge_half_3 :
  QeqS ((4#1) * tseg (1#2) 1 3 + (-2#1) * tseg (1#2) 4 3
        + (-1#1) * tseg (1#2) 5 3 + (-1#1) * tseg (1#2) 6 3)
       (467527318189566197#238447833278054400).
Proof.
  apply qeqS_intro.
  apply (Qeq_trans _ (mseg (1#2) 3)).
  - exact (qeqS_eq_arg _ _ (merge_fourseg (1#2) 3)).
  - exact (qeqS_eq_arg _ _ mseg_half_3).
Defined.

(* -- 3. Assumption audit ---------------------------------------------------- *)

Print Assumptions merge_fourseg.
Print Assumptions mseg_half_0.
Print Assumptions kern_half_0.
Print Assumptions mseg_half_0_via_merge.
Print Assumptions mseg_half_1.
Print Assumptions mseg_half_2.
Print Assumptions mseg_half_3.
Print Assumptions merge_half_3.
