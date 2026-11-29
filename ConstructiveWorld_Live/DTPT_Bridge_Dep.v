(* ========================================================================= *)
(* Module   : DTPT_Bridge_Dep                                               *)
(* Mission. Disposal-certificate layer for the identity-rotation cluster of *)
(*           the DTPT Q-list entropy library: [rot n l] equals [l] on every *)
(*           list, every consumer of the deprecated cluster is re-issued as *)
(*           an informative Set-carried certificate (Id witness equations,  *)
(*           QeqT entropy equalities, QleT' order faces), closed by a       *)
(*           nine-component coverage certificate over P0/Pmid/Pinf/Pinf_c,  *)
(*           Hsup/Hsup_cyc, phase_side and lam_opt, plus eight numeric      *)
(*           anchors and a read-only landed-bridge sampling.                *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, DTPT, DTPT_DigTheory,    *)
(*           DTPT_Extract, DTPT_Entropy, DTPT_Rotation, DTPT_Bridge,        *)
(*           DTPT_Bridge_Dig; Stdlib QArith/List/ZArith/Permutation/Extraction. *)
(* References. NsepBudgetVerify.v (header and audit-tail format);           *)
(*           DTPT_Rotation.v disposal map (consumed, not re-proved);        *)
(*           S01_BaseRing.v / LW0LeibWindow.v bridge style.                 *)
(* Constructivity. Every statement face is Set-carried: Id-of-bool/value    *)
(*           identities, QeqT/QleT' faces, sigT bodies carrying Id or QeqT, *)
(*           never a bare Prop equation and no Qlt-in-sigT mirror; the      *)
(*           legacy sumbool-over-Prop dichotomy is re-issued as the Id      *)
(*           equation. Prop stays inside proof bodies; all closures are     *)
(*           Defined (no Qed); zero axioms, zero admits; vm_compute is      *)
(*           confined to the eight pins. The sampling section aliases       *)
(*           landed faces verbatim; B3 Tarski/auditor, the B2/B8 dichotomy  *)
(*           slots and the B6/B7 rotation faces are not re-Ported: their    *)
(*           landed carriers embed Prop components or are deferred slots.   *)
(* Build. rocq c -native-compiler no -q -Q <Set Live world root> ""        *)
(*           DTPT_Bridge_Dep.v (this directory as workdir); one extraction  *)
(*           artifact; tail audits one Print Assumptions line per item.     *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import List.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Permutation.
From Stdlib Require Import Extraction.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import DTPT.
Require Import DTPT_DigTheory.
Require Import DTPT_Extract.
Require Import DTPT_Entropy.
Require Import DTPT_Rotation.
Import DTPT_DigTheory.DTPT_DigTheory.
Import DTPT_Extract.DTPT_Extract.
Import DTPT_Entropy.DTPT_Entropy.
Import DTPT_Rotation.DTPT_Rotation.
Import ListNotations.
Open Scope Q_scope.
Require DTPT_Bridge.
Require DTPT_Bridge_Dig.

(* ==================== Section 1: identity-rotation disposal core ==================== *)

(* The legacy disposal theorem restated on the Set identity carrier: the    *)
(* prefix rotation equals the list on every input, so the informative       *)
(* equation itself carries what the Prop dichotomy carried before.          *)
Theorem rotc_supersedes_rot_id_set : forall (n : nat) (l : list Q),
  Id (rot n l) l.
Proof.
  intros n l. exact (rotc_supersedes_rot_id n l).
Defined.

(* Witness form: the reconstructed list enters the certificate as the       *)
(* witness value, the equation is carried by Id.                            *)
Theorem rotc_supersedes_rot_wit_set : forall (n : nat) (l : list Q),
  {w : list Q & Id (rot n l) w}.
Proof.
  intros n l. apply (existT _ l). exact (rotc_supersedes_rot_id n l).
Defined.

(* The legacy predicate-transfer statement over an arbitrary Prop-valued    *)
(* predicate has no Set carrier; its entropy face is issued here: rotation  *)
(* leaves the adjacent-difference entropy unchanged, carried by QeqT.       *)
Theorem llm_rot_id_superseded_set : forall (n : nat) (l : list Q),
  QeqT (H_adj (rot n l)) (H_adj l).
Proof.
  intros n l. exact (fst (rot_H_adj_face_covered n l)).
Defined.

(* ==================== Section 2: deprecated-consumer certificates ==================== *)

(* Legacy monotone face of the prefix supremum, QleT'-carried.              *)
Theorem deprecated_Hsup_mono_set : forall (l : list Q) (n : nat),
  QleT' (Hsup l n) (Hsup l (S n)).
Proof.
  intros l n. exact (fst (deprecated_consumers_map_Hsup_mono l n)).
Defined.

(* Cross-phase lower bound: the P0 entropy is below the true-rotation       *)
(* family at every index, one QleT' face per phase operator.                *)
Theorem deprecated_H_adj_cross_phase_lb_set :
  forall (l : list Q) (s k : nat),
  (QleT' (H_adj (P0 l)) (H_adj (Pinf l s)) *
   (QleT' (H_adj (P0 l)) (H_adj (rotc k l)) *
   QleT' (H_adj (P0 l)) (H_adj (Pinf_c l s))))%type.
Proof.
  intros l s k. exact (deprecated_consumers_map_H_adj_cross_phase_lb l s k).
Defined.

(* The phase detector always reports zero, and the zero branch it selects   *)
(* carries the order root: detector value as Id witness, the selected       *)
(* branch as QleT' certificate.                                             *)
Theorem deprecated_u12_phase_side_set : forall (l : list Q) (s : nat),
  ({v : nat & Id (phase_side l s) v} *
   QleT' (H_adj (P0 l)) (H_adj (rotc s l)))%type.
Proof.
  intros l s. split.
  - apply (existT _ 0%nat).
    exact (fst (deprecated_consumers_map_u12_phase_side_always_zero l s)).
  - exact (rotc_P0_min l s).
Defined.

(* The middle-phase pair: content equation plus entropy equality, both on   *)
(* Set carriers.                                                            *)
Theorem dep_map_llm_Pmid_zero_set : forall (l : list Q) (s : nat),
  ({w : list Q & Id (Pmid l s 0%nat) w} *
   QeqT (H_adj (Pmid l s 0%nat)) (H_adj l))%type.
Proof.
  intros l s. split.
  - apply (existT _ l).
    exact (fst (deprecated_consumers_map_llm_Pmid_zero l s)).
  - exact (snd (deprecated_consumers_map_llm_Pmid_zero l s)).
Defined.

(* Guarded bound certificates: the legacy length bound (Prop membership     *)
(* premise of the landed bound law lifted to the Qmem guard inside this     *)
(* proof body) and the three-spread cyclic bound under the sorted and       *)
(* nonemptiness carriers.                                                   *)
Definition qle_Hsup_len_ub :
  forall (l : list Q) (n : nat) (B : Q),
  (forall x : Q, Qmem x l -> QleT' (Qabs x) B) ->
  QleT' (Hsup l n) (((Z.of_nat (length l) # 1)%Q * B * 2)%Q).
Proof.
  intros l n B HG. apply Qle_to_QleT'.
  rewrite (id_eq _ _ (Hsup_oldface_const l n)).
  apply (DTPT.DTPT.H_adj_bound l B).
  intros x Hx. apply QleT'_to_Qle. apply HG.
  apply xq_In_Qmem. exact Hx.
Defined.

Definition qle_Hsup_cyc_spread :
  forall (l : list Q) (n : nat),
  SortedQ l -> NeT l ->
  QleT' (Hsup_cyc l n) ((3 * (lastq l - hd 0 l))%Q).
Proof.
  intros l n HS Hne. exact (Hsup_cyc_ub l n HS Hne).
Defined.

(* ==================== Section 3: joint coverage certificate ==================== *)

(* Nine informative components covering every consumer of the deprecated    *)
(* identity cluster: the two phase-equation witnesses, the middle-phase     *)
(* entropy pair, the absorption witness, the two supremum order faces and   *)
(* the spread bound, the cross-phase lower-bound triple, and the phase      *)
(* detector pair.                                                           *)
Theorem deprecated_cluster_fully_covered :
  forall (l : list Q) (s k n : nat) (B : Q),
  (forall x : Q, Qmem x l -> QleT' (Qabs x) B) -> SortedQ l -> NeT l ->
  ({w : list Q & Id (Pinf l s) w} *
  {w : list Q & Id (Pinf_c l s) w} *
  ({w : list Q & Id (Pmid l s 0%nat) w} *
   QeqT (H_adj (Pmid l s 0%nat)) (H_adj l)) *
  {w : list Q & Id (P0 (Pmid l s k)) w} *
  QleT' (Hsup l n) (Hsup l (S n)) *
  QleT' (Hsup l n) (((Z.of_nat (length l) # 1)%Q * B * 2)%Q) *
  QleT' (Hsup_cyc l n) ((3 * (lastq l - hd 0 l))%Q) *
  (QleT' (H_adj (P0 l)) (H_adj (Pinf l s)) *
  (QleT' (H_adj (P0 l)) (H_adj (rotc k l)) *
  QleT' (H_adj (P0 l)) (H_adj (Pinf_c l s)))) *
  ({v : nat & Id (phase_side l s) v} *
   QleT' (H_adj (P0 l)) (H_adj (rotc s l))))%type.
Proof.
  intros l s k n B HG HS Hne.
  refine ((existT _ l (fst (deprecated_consumers_map_Pinf_eq_l l s)),
  existT _ (rotc (S s) l)
    (fst (snd (deprecated_consumers_map_Pinf_eq_l l s))),
  dep_map_llm_Pmid_zero_set l s,
  existT _ (P0 l)
    (deprecated_consumers_map_P0_absorbs_Pmid l s k HS),
  deprecated_Hsup_mono_set l n,
  qle_Hsup_len_ub l n B HG,
  qle_Hsup_cyc_spread l n HS Hne,
  deprecated_H_adj_cross_phase_lb_set l s k,
  deprecated_u12_phase_side_set l s)%type).
Defined.

(* ==================== Section 4: affine selector family ==================== *)

(* Anti-monotonicity of the lambda interpolation in the weight, QleT'       *)
(* premise and QleT' conclusion.                                            *)
Theorem H_lam_anti_mono_real_set :
  forall (l : list Q) (s : nat) (lam1 lam2 : Q),
  QleT' lam1 lam2 -> QleT' (H_lam l s lam2) (H_lam l s lam1).
Proof.
  intros l s lam1 lam2 Hlam.
  exact (H_lam_anti_mono_real l s lam1 lam2 Hlam).
Defined.

(* The cross-phase selector is constant at one: the landed equation         *)
(* rewritten through, then carried as a QeqT certificate.                   *)
Theorem lam_opt_cross_phase_real_set : forall (l : list Q) (s : nat),
  QeqT (lam_opt (H_adj (P0 l)) (H_adj (Pinf l s))) 1%Q.
Proof.
  intros l s.
  rewrite (id_eq _ _ (lam_opt_cross_phase_real l s)).
  apply qeq_imp_qeqT. apply Qeq_refl.
Defined.

(* Witness form of the selector output: the value one enters the            *)
(* certificate, the equation rides on QeqT.                                 *)
Theorem lam_opt_cross_phase_wit_set : forall (l : list Q) (s : nat),
  {v : Q & QeqT (lam_opt (H_adj (P0 l)) (H_adj (Pinf l s))) v}.
Proof.
  intros l s. apply (existT _ 1%Q).
  exact (lam_opt_cross_phase_real_set l s).
Defined.

(* ==================== Section 5: closed-form numeric anchors ==================== *)

(* Eight computed pins on explicit witness lists; each is a Set identity    *)
(* of the computed value, vm_compute-discharged.                            *)
Definition all_anchor_gate_pass_hi : Id (gate_pass 1 0) true.
Proof. vm_compute. exact id_refl. Defined.

Definition all_anchor_phase_dev_true : Id (phase_dev [0; 1; 2] 1) true.
Proof. vm_compute. exact id_refl. Defined.

Definition all_anchor_phase_dev_false : Id (phase_dev [0; 1; 2] 0) false.
Proof. vm_compute. exact id_refl. Defined.

Definition all_anchor_collide_012 : Id (Qeq_bool (collide [0; 1; 2]) (3 # 9)) true.
Proof. vm_compute. exact id_refl. Defined.

Definition all_anchor_mu_012 : Id (Qeq_bool (DTPT.DTPT.mu [0; 1; 2] 0) (1 # 3)) true.
Proof. vm_compute. exact id_refl. Defined.

Definition all_anchor_H_freq_zero : Id (Qeq_bool (H_freq [5; 5; 5]) 0) true.
Proof. vm_compute. exact id_refl. Defined.

Definition all_anchor_H_freq_value : Id (Qeq_bool (H_freq [0; 1; 2]) (2 # 3)) true.
Proof. vm_compute. exact id_refl. Defined.

Definition all_anchor_H_adj_012 : Id (Qeq_bool (H_adj [0; 1; 2]) 2) true.
Proof. vm_compute. exact id_refl. Defined.

(* ==================== Section 6: landed-bridge usage sampling ==================== *)

(* Read-only re-Port of landed Set-bridge faces, one alias per face, no     *)
(* re-proof: clusters B1/B2 (DTPT_Bridge), B4 (DTPT_Bridge_Dig), B5/B8      *)
(* (DTPT_Bridge). Aliases are transparent Definitions so extraction         *)
(* consumes them without opaque-access warnings.                            *)

(* ---------- cluster B4 ---------- *)

Definition all_B4_is_num_spec : forall d : DTPT.Dig,
  DTPT_Bridge_Dig.ddec (DTPT.Id (is_num d) true) (DTPT.Id (is_num d) false) :=
  DTPT_Bridge_Dig.is_num_spec.

Definition all_B4_u12_gate_chain_QleT : forall (l : list Q) (t : Q),
  DTPT.Id (u12_gate_chain l t) true ->
  prod (DTPT_Bridge_Dig.dQleT (H_adj l) t)
       (DTPT_Bridge_Dig.dQleT (H_adj (P0 l)) (H_adj (Pinf l 0%nat))) :=
  DTPT_Bridge_Dig.u12_gate_chain_QleT.

Definition all_B4_dig_Q_roundtrip_set : forall (d : DTPT.Dig) (x : Q),
  DTPT_Bridge_Dig.dId d (DTPT.DTPT.dQ x) -> DTPT_Bridge_Dig.dQeqT (dig_Q d) x :=
  DTPT_Bridge_Dig.dig_Q_roundtrip_set.

(* ---------- cluster B1 ---------- *)

Definition all_B1_C_sorted_min_adj_set :
  forall l : list Q,
  DTPT_Bridge.DTPT_Bridge.QleT (H_adj (P0 l)) (H_adj l) :=
  DTPT_Bridge.DTPT_Bridge.C_sorted_min_adj_set.

Definition all_B1_QeqT_of_Qeq : forall x y : Q, (x == y)%Q ->
  DTPT_Bridge.DTPT_Bridge.QeqT x y := @DTPT_Bridge.DTPT_Bridge.qeqT_intro.

(* ---------- cluster B2 ---------- *)

Definition all_B2_H_freq_perm_set : forall l p : list Q, Permutation l p ->
  DTPT_Bridge.DTPT_Bridge.QeqT (H_freq l) (H_freq p) :=
  DTPT_Bridge.DTPT_Bridge.H_freq_perm_set.

Definition all_B2_H_chain_set : forall l : list Q, (0 < length l)%nat ->
  DTPT_Bridge.DTPT_Bridge.And
    (DTPT_Bridge.DTPT_Bridge.QleT (1 / qn (length l)) (collide l))
    (DTPT_Bridge.DTPT_Bridge.And
      (DTPT_Bridge.DTPT_Bridge.QleT (collide l) (maxfreq l))
      (DTPT_Bridge.DTPT_Bridge.QleT (maxfreq l) 1)) :=
  DTPT_Bridge.DTPT_Bridge.H_chain_set.

(* ---------- clusters B5 and B8 ---------- *)

Definition all_B5_H_devsum_count_ub_set : forall l : list Q,
  DTPT_Bridge.DTPT_Bridge.QleT (H_devsum l)
    (H_adj l * (Z.of_nat (length l) # 1)) :=
  DTPT_Bridge.DTPT_Bridge.H_devsum_count_ub_set.

Definition all_B5_H_max_q_anti_set : forall l p : list Q,
  DTPT_Bridge.DTPT_Bridge.QleT (maxfreq l) (maxfreq p) ->
  DTPT_Bridge.DTPT_Bridge.QleT (H_max_q p) (H_max_q l) :=
  DTPT_Bridge.DTPT_Bridge.H_max_q_anti_set.

Definition all_B8_H_freq_dpi_set : forall f : Q -> Q,
  (forall x y : Q, x == y -> f x == f y) ->
  forall l : list Q,
  DTPT_Bridge.DTPT_Bridge.QleT (H_freq (map f l)) (H_freq l) :=
  DTPT_Bridge.DTPT_Bridge.H_freq_dpi_set.

Definition all_B8_H_min_q_anti_set : forall l p : list Q,
  DTPT_Bridge.DTPT_Bridge.QleT (collide l) (collide p) ->
  DTPT_Bridge.DTPT_Bridge.QleT (H_min_q p) (H_min_q l) :=
  DTPT_Bridge.DTPT_Bridge.H_min_q_anti_set.

(* ==================== Section 7: extraction self-check ==================== *)

Set Extraction Output Directory ".".
Extraction "DTPT_Bridge_Dep_ext.ml"
  rotc_supersedes_rot_id_set rotc_supersedes_rot_wit_set
  llm_rot_id_superseded_set deprecated_Hsup_mono_set
  deprecated_H_adj_cross_phase_lb_set deprecated_u12_phase_side_set
  dep_map_llm_Pmid_zero_set qle_Hsup_len_ub qle_Hsup_cyc_spread
  deprecated_cluster_fully_covered H_lam_anti_mono_real_set
  lam_opt_cross_phase_real_set lam_opt_cross_phase_wit_set
  all_anchor_gate_pass_hi all_anchor_phase_dev_true
  all_anchor_phase_dev_false all_anchor_collide_012 all_anchor_mu_012
  all_anchor_H_freq_zero all_anchor_H_freq_value all_anchor_H_adj_012
  all_B4_is_num_spec all_B4_u12_gate_chain_QleT all_B4_dig_Q_roundtrip_set
  all_B1_C_sorted_min_adj_set all_B1_QeqT_of_Qeq
  all_B2_H_freq_perm_set all_B2_H_chain_set
  all_B5_H_devsum_count_ub_set all_B5_H_max_q_anti_set
  all_B8_H_freq_dpi_set all_B8_H_min_q_anti_set.

(* ==================== Section 8: assumption audit, one line per item ==================== *)

Print Assumptions rotc_supersedes_rot_id_set.
Print Assumptions rotc_supersedes_rot_wit_set.
Print Assumptions llm_rot_id_superseded_set.
Print Assumptions deprecated_Hsup_mono_set.
Print Assumptions deprecated_H_adj_cross_phase_lb_set.
Print Assumptions deprecated_u12_phase_side_set.
Print Assumptions dep_map_llm_Pmid_zero_set.
Print Assumptions qle_Hsup_len_ub.
Print Assumptions qle_Hsup_cyc_spread.
Print Assumptions deprecated_cluster_fully_covered.
Print Assumptions H_lam_anti_mono_real_set.
Print Assumptions lam_opt_cross_phase_real_set.
Print Assumptions lam_opt_cross_phase_wit_set.
Print Assumptions all_anchor_gate_pass_hi.
Print Assumptions all_anchor_phase_dev_true.
Print Assumptions all_anchor_phase_dev_false.
Print Assumptions all_anchor_collide_012.
Print Assumptions all_anchor_mu_012.
Print Assumptions all_anchor_H_freq_zero.
Print Assumptions all_anchor_H_freq_value.
Print Assumptions all_anchor_H_adj_012.
Print Assumptions all_B4_is_num_spec.
Print Assumptions all_B4_u12_gate_chain_QleT.
Print Assumptions all_B4_dig_Q_roundtrip_set.
Print Assumptions all_B1_C_sorted_min_adj_set.
Print Assumptions all_B1_QeqT_of_Qeq.
Print Assumptions all_B2_H_freq_perm_set.
Print Assumptions all_B2_H_chain_set.
Print Assumptions all_B5_H_devsum_count_ub_set.
Print Assumptions all_B5_H_max_q_anti_set.
Print Assumptions all_B8_H_freq_dpi_set.
Print Assumptions all_B8_H_min_q_anti_set.
