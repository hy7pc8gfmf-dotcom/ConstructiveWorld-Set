(* ========================================================================= *)
(* Module   : PA_DTPT_Bridge_Dep                                            *)
(* Mission. Disposal-certificate layer for the identity-rotation cluster of  *)
(*           the DTPT list-entropy library: the legacy rotation face         *)
(*           [rot n l] equals [l] on every list, and every consumer theorem  *)
(*           of the deprecated cluster is re-issued as an informative        *)
(*           Set-carried certificate ([Id] witness equations, [QeqT] entropy *)
(*           equalities, [QleT'] order faces, [Qmem] membership), closed by  *)
(*           a nine-component coverage certificate over the phase operators  *)
(*           P0/Pmid/Pinf/Pinf_c, the suprema Hsup/Hsup_cyc, the detector    *)
(*           phase_side and the affine selector lam_opt.                    *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, DTPT, DTPT_Entropy,       *)
(*           DTPT_Rotation (all landed in the Set Live world); Stdlib        *)
(*           QArith/Qabs/List/Extraction.                                   *)
(* References. NsepBudgetVerify.v (header and audit-tail format);            *)
(*           DTPT_Rotation.v Section Q disposal map (consumed, not           *)
(*           re-proved); S01_BaseRing.v / LW0LeibWindow.v bridge style.     *)
(* Constructivity. Every statement face is Set-carried ([Id]/[QeqT]/         *)
(*           [QleT']/[Qmem]/[NeT]/[SortedQ]/[sigT]/[*-product]); no Prop     *)
(*           enters a witness type and no sigT body embeds Qlt.  The legacy  *)
(*           sumbool-over-Prop dichotomy has no Set carrier and is re-issued *)
(*           as the [Id] equation itself.  Prop stays inside proof bodies:   *)
(*           [xq_In_Qmem] lifts the Prop [In] premise of the landed          *)
(*           [H_adj_bound] to the [Qmem] guard; order read-outs use the      *)
(*           landed bridges [Qle_to_QleT']/[QleT'_to_Qle]/[qeq_imp_qeqT].   *)
(*           All closures are [Defined]; no [Qed]; zero axioms, zero admits. *)
(* Build. rocq c -native-compiler no -q -Q <Set Live world root> ""        *)
(*           PA_DTPT_Bridge_Dep.v (sandbox directory as workdir);           *)
(*           the extraction self-check emits one .ml beside this file.      *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import List.
From Stdlib Require Import Extraction.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import DTPT.
Require Import DTPT_Entropy.
Require Import DTPT_Rotation.
Import DTPT_Entropy.
Import DTPT_Entropy.DTPT_Entropy.
Import DTPT_Rotation.
Import DTPT_Rotation.DTPT_Rotation.
Open Scope Q_scope.

(* ---------- Section 1: guarded bound certificates ---------- *)

(* Length bound for the legacy prefix-supremum face: [Hsup l n] equals the
   adjacent-difference entropy [H_adj l] (landed identity disposal), and the
   landed boundedness law closes the order face.  The guard is the
   Set-carried membership [Qmem]; the Prop premise of [H_adj_bound] stays
   inside this proof body, discharged by the landed membership read-out. *)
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

(* Three-spread bound for the cyclic supremum, guarded by the landed
   sorted-list and nonemptiness carriers. *)
Definition qle_Hsup_cyc_spread :
  forall (l : list Q) (n : nat),
  SortedQ l -> NeT l ->
  QleT' (Hsup_cyc l n) ((3 * (lastq l - hd 0 l))%Q).
Proof.
  intros l n HS Hne. exact (Hsup_cyc_ub l n HS Hne).
Defined.

(* ---------- Section 2: identity-rotation disposal core ---------- *)

Theorem rotc_supersedes_rot_id_set : forall (n : nat) (l : list Q),
  Id (rot n l) l.
Proof.
  intros n l. exact (rotc_supersedes_rot_id n l).
Defined.

Theorem rotc_supersedes_rot_wit_set : forall (n : nat) (l : list Q),
  {w : list Q & Id (rot n l) w}.
Proof.
  intros n l. apply (existT _ l). exact (rotc_supersedes_rot_id n l).
Defined.

(* The legacy predicate-transfer statement over an arbitrary Prop-valued
   predicate has no Set carrier; its entropy face is issued here. *)
Theorem llm_rot_id_superseded_set : forall (n : nat) (l : list Q),
  QeqT (H_adj (rot n l)) (H_adj l).
Proof.
  intros n l. exact (fst (rot_H_adj_face_covered n l)).
Defined.

(* ---------- Section 3: deprecated-consumer certificates ---------- *)

Theorem deprecated_Hsup_mono_set : forall (l : list Q) (n : nat),
  QleT' (Hsup l n) (Hsup l (S n)).
Proof.
  intros l n. exact (fst (deprecated_consumers_map_Hsup_mono l n)).
Defined.

Theorem deprecated_H_adj_cross_phase_lb_set :
  forall (l : list Q) (s k : nat),
  (QleT' (H_adj (P0 l)) (H_adj (Pinf l s)) *
   (QleT' (H_adj (P0 l)) (H_adj (rotc k l)) *
   QleT' (H_adj (P0 l)) (H_adj (Pinf_c l s))))%type.
Proof.
  intros l s k. exact (deprecated_consumers_map_H_adj_cross_phase_lb l s k).
Defined.

Theorem deprecated_u12_phase_side_set : forall (l : list Q) (s : nat),
  ({v : nat & Id (phase_side l s) v} *
   QleT' (H_adj (P0 l)) (H_adj (rotc s l)))%type.
Proof.
  intros l s. split.
  - apply (existT _ 0%nat).
    exact (fst (deprecated_consumers_map_u12_phase_side_always_zero l s)).
  - exact (rotc_P0_min l s).
Defined.

Theorem dep_map_llm_Pmid_zero_set : forall (l : list Q) (s : nat),
  ({w : list Q & Id (Pmid l s 0%nat) w} *
   QeqT (H_adj (Pmid l s 0%nat)) (H_adj l))%type.
Proof.
  intros l s. split.
  - apply (existT _ l).
    exact (fst (deprecated_consumers_map_llm_Pmid_zero l s)).
  - exact (snd (deprecated_consumers_map_llm_Pmid_zero l s)).
Defined.

(* ---------- Section 4: joint coverage certificate ---------- *)
(* Nine informative components covering every consumer of the deprecated
   identity cluster: the two phase-equation witnesses, the middle-phase
   entropy pair, the absorption witness, the two supremum order faces and
   the spread bound, the cross-phase lower-bound triple, and the phase
   detector pair. *)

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

(* ---------- Section 5: affine selector family ---------- *)

Theorem H_lam_anti_mono_real_set :
  forall (l : list Q) (s : nat) (lam1 lam2 : Q),
  QleT' lam1 lam2 -> QleT' (H_lam l s lam2) (H_lam l s lam1).
Proof.
  intros l s lam1 lam2 Hlam.
  exact (H_lam_anti_mono_real l s lam1 lam2 Hlam).
Defined.

Theorem lam_opt_cross_phase_real_set : forall (l : list Q) (s : nat),
  QeqT (lam_opt (H_adj (P0 l)) (H_adj (Pinf l s))) 1%Q.
Proof.
  intros l s.
  rewrite (id_eq _ _ (lam_opt_cross_phase_real l s)).
  apply qeq_imp_qeqT. apply Qeq_refl.
Defined.

Theorem lam_opt_cross_phase_wit_set : forall (l : list Q) (s : nat),
  {v : Q & QeqT (lam_opt (H_adj (P0 l)) (H_adj (Pinf l s))) v}.
Proof.
  intros l s. apply (existT _ 1%Q).
  exact (lam_opt_cross_phase_real_set l s).
Defined.

(* ---------- Section 6: extraction self-check ---------- *)

Extraction "PA_DTPT_Bridge_Dep_ext.ml"
  rotc_supersedes_rot_id_set rotc_supersedes_rot_wit_set
  llm_rot_id_superseded_set deprecated_Hsup_mono_set
  deprecated_H_adj_cross_phase_lb_set deprecated_u12_phase_side_set
  dep_map_llm_Pmid_zero_set deprecated_cluster_fully_covered
  H_lam_anti_mono_real_set lam_opt_cross_phase_real_set
  lam_opt_cross_phase_wit_set.

(* ---------- Section 7: assumption audit, one line per theorem ---------- *)

Print Assumptions rotc_supersedes_rot_id_set.
Print Assumptions rotc_supersedes_rot_wit_set.
Print Assumptions llm_rot_id_superseded_set.
Print Assumptions deprecated_Hsup_mono_set.
Print Assumptions deprecated_H_adj_cross_phase_lb_set.
Print Assumptions deprecated_u12_phase_side_set.
Print Assumptions dep_map_llm_Pmid_zero_set.
Print Assumptions deprecated_cluster_fully_covered.
Print Assumptions H_lam_anti_mono_real_set.
Print Assumptions lam_opt_cross_phase_real_set.
Print Assumptions lam_opt_cross_phase_wit_set.
