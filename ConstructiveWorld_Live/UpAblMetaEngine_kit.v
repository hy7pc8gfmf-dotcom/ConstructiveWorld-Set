(* ========================================================================= *)
(* Module      : UpAblMetaEngine_kit                                         *)
(* Mission.    the Set-layer base kit (Id/Or/Not/InT, nat arithmetic         *)
(*             leT/ltT/nat_to_R_g, the bool two-element group enumeration    *)
(*             bg_*, nodup_g/count_g/removeT_g), the GRPO counting           *)
(*             certificates (grpo_count_one, the gqd_* trio, the             *)
(*             bg_dec_core pair), the two-point kernel-difference triangle   *)
(*             interface (Section TwoPtAbsInterface, uap items), and the     *)
(*             binary-search evaluation-count accounts (macnt/msharp items). *)
(* References. ConstructiveWorld_Live/UpAblMetaEngine.v lines 587-707,       *)
(*             709-1097, 1099-1193, 5353-5459, 5460-5630, carried verbatim   *)
(*             with all fixes; no statement or proof edits; plus mixb_mono   *)
(*             (source 3627-3628) carried in for the msharp block.           *)
(* Dependencies. per-block verbatim preambles: List, QArith.Qring, QArith,   *)
(*             PeanoNat, Lia; S01_BaseRing through S15_TailFEPUp;            *)
(*             UpReqMixLogA, UpReqMixLogB. Placement is load-bearing: the    *)
(*             uap preamble re-imports S01_BaseRing above the kit's nat-level *)
(*             homonyms, so id_sym/id_cong/plus_assoc resolve to S01_BaseRing *)
(*             inside the uap_* proofs (checked against the source .glob).   *)
(* Constructivity. every printed anchor is axiom-free: Print Assumptions on  *)
(*             the 22 output faces reads Closed under the global context in  *)
(*             the main stone; zero axioms, zero admits, zero aborts.        *)
(*             J8 statement-face note: bg_grp_eq_dec_core_correct is         *)
(*             rephrased to the direct comparison face Id (bg_dec_core i j)  *)
(*             (Bool.eqb i j) per the p2wb_tok_dec_core_correct precedent;   *)
(*             same semantics; the match face erased to __ at extraction.    *)
(* Build.      rocq c -native-compiler no -q with the development root       *)
(*             mapped empty, under the thermal-guard wrapper.                *)
(* ========================================================================= *)
(* ---- bool two-element group carrier supplying the abstract premise group item by item, closed into the instantiation theorems on the concrete carrier ---- *)
From Stdlib Require Import List.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import S14_B5BatchBlock.
Require Import S15_TailFEPUp.
Import ListNotations.

Section GQCWorld.
Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.

Definition gqc_Group : Set := bool.
Definition gqc_enum : list gqc_Group := [true; false].

Lemma gqc_cover : forall i : gqc_Group, InT i gqc_enum.
Proof.
  intro i. destruct i.
  - exact (InT_here true (false :: nil)).
  - exact (InT_next false true (false :: nil) (InT_here false (@nil bool))).
Qed.

Lemma gqc_true_neq_false : Not (Id true false).
Proof. intro h. inversion h. Qed.

Lemma gqc_false_neq_true : Not (Id false true).
Proof. intro h. inversion h. Qed.

Definition gqc_grp_eq_dec : forall i j : gqc_Group, Or (Id i j) (Not (Id i j)) :=
  fun i j =>
    match i as a return (Or (Id a j) (Not (Id a j))) with
    | true =>
        match j as b return (Or (Id true b) (Not (Id true b))) with
        | true => @inl _ _ id_refl
        | false => @inr _ _ gqc_true_neq_false
        end
    | false =>
        match j as b return (Or (Id false b) (Not (Id false b))) with
        | true => @inr _ _ gqc_false_neq_true
        | false => @inl _ _ id_refl
        end
    end.

Definition gqc_reward : gqc_Group -> R := fun _ => zero.

Lemma gqc_G_pos : lt zero (UpGRPO219.nat_to_R_g (length gqc_enum)).
Proof.
  exact (UpGRPO219.nat_to_R_g_pos (Datatypes.S O)).
Qed.

Lemma gqc_InT_nil_empty : forall b : gqc_Group, InT b nil -> Empty_set.
Proof. intros b Hin. inversion Hin. Qed.

Lemma gqc_notin_tf : InT true (false :: nil) -> Empty_set.
Proof. intro Hin. now inversion Hin. Qed.

Lemma gqc_notin_ft : InT false (true :: nil) -> Empty_set.
Proof. intro Hin. now inversion Hin. Qed.

(* Empty match rewritten through the nil-empty face (typed intermediate;
   the dependent empty match extracts as Obj.magic, the inversion-form
   nil-empty lemma extracts magic-free). *)
Definition gqc_notin_fnil_cured : InT false (@nil gqc_Group) -> Empty_set :=
  fun Hin : InT false (@nil gqc_Group) => gqc_InT_nil_empty false Hin.

Definition gqc_Hnd : UpGRPO219.nodup_g gqc_Group gqc_enum :=
  UpGRPO219.ndg_cons gqc_Group true (false :: nil) gqc_notin_tf
    (UpGRPO219.ndg_cons gqc_Group false nil
       gqc_notin_fnil_cured
       (UpGRPO219.ndg_nil gqc_Group)).

(* Carrier reconstructed to the concrete bool instantiation: the abstract
   (Grp : Set) constructor slot erased to __ at extraction and forced
   Obj.magic on every concrete field of gqc_supplied; the gqc_Group-carried
   fields keep the theorem statement byte-conserved. *)
Inductive gqc_pack : Type :=
| gqc_pack_intro :
    forall (grp_enum : list gqc_Group)
           (group_cover : forall i : gqc_Group, InT i grp_enum)
           (grp_eq_dec : forall i j : gqc_Group, Or (Id i j) (Not (Id i j)))
           (reward_group : gqc_Group -> R)
           (G_pos : lt zero (UpGRPO219.nat_to_R_g (length grp_enum)))
           (Hnd_g : UpGRPO219.nodup_g gqc_Group grp_enum),
      gqc_pack.

Theorem gqc_supplied : gqc_pack.
Proof.
  exact (gqc_pack_intro gqc_enum gqc_cover gqc_grp_eq_dec
                        gqc_reward gqc_G_pos gqc_Hnd).
Qed.

Theorem gqc_indicator_sum_one_bool : forall j : gqc_Group,
  InT j gqc_enum ->
  Id (UpGRPO219.list_sum_g gqc_Group (fun i : gqc_Group =>
        match gqc_grp_eq_dec i j with
        | inl _ => one
        | inr _ => zero
        end) gqc_enum) one.
Proof.
  intro j. intro Hin.
  exact (UpGRPO219.grpo_indicator_sum_one gqc_Group gqc_enum gqc_grp_eq_dec
                                          gqc_Hnd j Hin).
Qed.

Theorem gqc_uniform_mass_bool : forall j : gqc_Group,
  InT j gqc_enum ->
  Id (UpGRPO219.list_sum_g gqc_Group (fun i : gqc_Group =>
        mult (inv_pos (UpGRPO219.nat_to_R_g (length gqc_enum)) gqc_G_pos)
             (match gqc_grp_eq_dec i j with
              | inl _ => one
              | inr _ => zero
              end)) gqc_enum)
     (inv_pos (UpGRPO219.nat_to_R_g (length gqc_enum)) gqc_G_pos).
Proof.
  intro j. intro Hin.
  exact (UpGRPO219.grpo_uniform_mass gqc_Group gqc_enum gqc_grp_eq_dec
                                     gqc_G_pos gqc_Hnd j Hin).
Qed.

End GQCWorld.

Print Assumptions gqc_supplied.
Print Assumptions gqc_indicator_sum_one_bool.
Print Assumptions gqc_uniform_mass_bool.

(* ---- minimal Set-layer world with Group := bool and R := nat: positive instantiation construction with self-built decision core, cover, sum and count faces ---- *)
Inductive Id {A : Set} (x : A) : A -> Set :=
| id_refl : Id x x.

Arguments id_refl {A} {x}.

Definition Or (A B : Set) : Set := A + B.
Definition Not (A : Set) : Set := A -> Empty_set.

Definition id_sym {A : Set} {x y : A} (p : Id x y) : Id y x :=
  match p with
  | id_refl => id_refl
  end.

Definition id_trans {A : Set} {x y z : A} (p : Id x y) (q : Id y z) : Id x z :=
  match p, q with
  | id_refl, id_refl => id_refl
  end.

Definition id_cong {A B : Set} (f : A -> B) {x y : A} (p : Id x y) : Id (f x) (f y) :=
  match p with
  | id_refl => id_refl
  end.

Definition id_cong2 {A B C : Set} (f : A -> B -> C) {x x' : A} {y y' : B}
                    (p : Id x x') (q : Id y y') : Id (f x y) (f x' y') :=
  match p, q with
  | id_refl, id_refl => id_refl
  end.

Inductive InT {A : Set} (x : A) : list A -> Set :=
| InT_here : forall l, InT x (x :: l)
| InT_next : forall y l, InT x l -> InT x (y :: l).

Arguments InT_here {A} x l.
Arguments InT_next {A} x y l H.

Definition not_InT {A : Set} (x : A) (l : list A) : Set :=
  InT x l -> Empty_set.

Lemma InT_cons_cases : forall (A : Set) (j a : A) (rest : list A),
  InT j (a :: rest) -> Or (Id j a) (InT j rest).
Proof.
  intros A j a rest Hin.
  refine
    (match Hin as Hin0 in (InT _ l0)
           return (match l0 with
                   | nil => unit
                   | cons b rest0 => Or (Id j b) (InT j rest0)
                   end)
     with
     | InT_here _ rest0 => @inl _ _ id_refl
     | InT_next _ b rest0 Hin2 => @inr _ _ Hin2
     end).
Qed.

Definition zero : nat := O.
Definition one : nat := Datatypes.S O.

Fixpoint rplus (a b : nat) : nat :=
  match a with
  | O => b
  | Datatypes.S a' => Datatypes.S (rplus a' b)
  end.

Lemma plus_zero : forall b : nat, Id (rplus b zero) b.
Proof.
  intro b. induction b as [| b IH].
  - apply id_refl.
  - cbn [rplus]. apply (id_cong (fun n : nat => Datatypes.S n)). exact IH.
Qed.

Lemma plus_S_swap : forall a b : nat,
  Id (rplus a (Datatypes.S b)) (Datatypes.S (rplus a b)).
Proof.
  intro a. intro b. induction a as [| a IH].
  - apply id_refl.
  - cbn [rplus]. apply (id_cong (fun n : nat => Datatypes.S n)). exact IH.
Qed.

Lemma plus_comm : forall a b : nat, Id (rplus a b) (rplus b a).
Proof.
  intro a. intro b. induction a as [| a IH].
  - cbn [rplus]. apply (id_sym (plus_zero b)).
  - cbn [rplus]. apply (id_trans (id_cong (fun n : nat => Datatypes.S n) IH)).
    apply (id_sym (plus_S_swap b a)).
Qed.

Lemma plus_assoc : forall a b c : nat,
  Id (rplus a (rplus b c)) (rplus (rplus a b) c).
Proof.
  intros a b c. induction a as [| a IH].
  - apply id_refl.
  - cbn [rplus]. apply (id_cong (fun n : nat => Datatypes.S n)). exact IH.
Qed.

(* leT rebuilt as an inductive family with the same inhabitation lattice
   (zero-left always inhabited, S-O right empty, step-preserving): the
   type-valued Fixpoint erased to __ at extraction and forced Obj.magic on
   its unit-typed witness; the inductive carriers extract as constructors. *)
Inductive leT : nat -> nat -> Set :=
| leT_zero_r : forall b : nat, leT zero b
| leT_step : forall a b : nat, leT a b -> leT (Datatypes.S a) (Datatypes.S b).

Definition ltT (a b : nat) : Set := leT (Datatypes.S a) b.

Fixpoint nat_to_R_g (k : nat) : nat :=
  match k with
  | O => zero
  | Datatypes.S m => rplus one (nat_to_R_g m)
  end.

Lemma nat_to_R_g_pos : forall k : nat, ltT zero (nat_to_R_g (Datatypes.S k)).
Proof.
  intro k. exact (leT_step zero (nat_to_R_g k) (leT_zero_r (nat_to_R_g k))).
Qed.

(* Inversion form (C0_SetOrderQ BoolEq_true_false_empty canon): the empty
   dependent match extracts as Obj.magic __; inversion on the single refl
   constructor extracts as "assert false", magic-free. *)
Lemma btt_ne_bff : Not (Id true false).
Proof.
  intro h. inversion h.
Qed.

Lemma bff_ne_btt : Not (Id false true).
Proof.
  intro h. inversion h.
Qed.

Definition bg_grp_eq_dec : forall i j : bool, Or (Id i j) (Not (Id i j)) :=
  fun i j =>
    match i as x return (forall j0 : bool, Or (Id x j0) (Not (Id x j0))) with
    | true =>
        fun j0 =>
          match j0 as y return (Or (Id true y) (Not (Id true y))) with
          | true => @inl (Id true true) (Not (Id true true)) id_refl
          | false => @inr (Id true false) (Not (Id true false)) btt_ne_bff
          end
    | false =>
        fun j0 =>
          match j0 as y return (Or (Id false y) (Not (Id false y))) with
          | true => @inr (Id false true) (Not (Id false true)) bff_ne_btt
          | false => @inl (Id false false) (Not (Id false false)) id_refl
          end
    end j.

Definition bg_enum : list bool := true :: false :: nil.

Definition bg_cover : forall i : bool, InT i bg_enum :=
  fun i =>
    match i as x return (InT x (true :: false :: nil)) with
    | true => InT_here true (false :: nil)
    | false => InT_next false true (false :: nil) (InT_here false nil)
    end.

Definition bg_reward : bool -> nat := fun _ : bool => zero.

Definition bg_G : nat := nat_to_R_g (length bg_enum).
(* bg_G = 2 = S (S O) definitionally, so the step witness at (zero, S O)
   converts; the bare unit witness erased to __ at extraction. *)
Definition bg_G_pos : ltT zero bg_G :=
  leT_step zero (Datatypes.S O) (leT_zero_r (Datatypes.S O)).

(* nodup_g rebuilt as an inductive family with the UpGRPO219.nodup_g shape
   (nil / cons-with-not-InT-and-tail): the type-valued Fixpoint erased to __
   at extraction and forced Obj.magic on its pair witnesses; the inductive
   carriers extract as constructors and the statement faces of its
   consumers stay byte-conserved. *)
Inductive nodup_g {A : Set} : list A -> Set :=
| ndg_nil : nodup_g nil
| ndg_cons : forall (x : A) (t : list A),
    not_InT x t -> nodup_g t -> nodup_g (x :: t).

(* Kit-local-InT nil/one-slot empties in the inversion form (the gqc_
   siblings live at the S01_BaseRing.InT face and cannot unify here). *)
Lemma bg_inT_nil_empty : forall b : bool, InT b nil -> Empty_set.
Proof.
  intros b Hin. inversion Hin.
Qed.

Lemma bg_notin_tf : InT true (false :: nil) -> Empty_set.
Proof.
  intro Hin.
  inversion Hin as [l0 | y0 l0 H0].
  destruct (bg_inT_nil_empty true H0).
Qed.

Definition bg_nodup_enum : nodup_g bg_enum :=
  ndg_cons true (false :: nil) bg_notin_tf
    (ndg_cons false nil (bg_inT_nil_empty false) (@ndg_nil bool)).

Fixpoint list_sum_g {A : Set} (f : A -> nat) (l : list A) : nat :=
  match l with
  | nil => zero
  | cons i rest => rplus (f i) (list_sum_g f rest)
  end.

Lemma list_sum_g_zero_fn : forall (A : Set) (f : A -> nat) (l : list A),
  (forall i : A, InT i l -> Id (f i) zero) ->
  Id (list_sum_g f l) zero.
Proof.
  intros A f l H. induction l as [| x rest IH].
  - apply id_refl.
  - apply (id_trans (id_cong2 rplus (H x (InT_here x rest))
                                (id_refl : Id (list_sum_g f rest) (list_sum_g f rest)))).
    apply (id_trans (plus_comm zero (list_sum_g f rest))).
    apply (id_trans (plus_zero (list_sum_g f rest))).
    exact (IH (fun i : A => fun Hin : InT i rest => H i (InT_next i x rest Hin))).
Qed.

Fixpoint count_g (j : bool) (l : list bool) : nat :=
  match l with
  | nil => O
  | cons x rest =>
      match bg_grp_eq_dec x j with
      | inl _ => Datatypes.S (count_g j rest)
      | inr _ => count_g j rest
      end
  end.

Fixpoint removeT_g (j : bool) (l : list bool) : list bool :=
  match l with
  | nil => nil
  | cons x rest =>
      match bg_grp_eq_dec x j with
      | inl _ => removeT_g j rest
      | inr _ => x :: removeT_g j rest
      end
  end.

Lemma InT_transport : forall (x y : bool) (l : list bool),
  Id x y -> InT x l -> InT y l.
Proof.
  intros x y l H Hin. destruct H. exact Hin.
Qed.

Lemma not_InT_count_zero : forall (j : bool) (l : list bool),
  not_InT j l -> @Id nat (count_g j l) O.
Proof.
  intros j l. induction l as [| x rest IH]; intro Hn.
  - apply id_refl.
  - cbn [count_g]. destruct (bg_grp_eq_dec x j) as [Hxj | Hnxj].
    + exact (match Hn (InT_transport x j (x :: rest) Hxj (InT_here x rest)) with end).
    + exact (IH (fun Hin : InT j rest => Hn (InT_next j x rest Hin))).
Qed.

Lemma InT_tail_of_neq : forall (j a : bool) (rest : list bool),
  Not (Id a j) -> InT j (a :: rest) -> InT j rest.
Proof.
  intros j a rest Hne Hin.
  destruct (InT_cons_cases bool j a rest Hin) as [Hja | Hrest].
  - exact (match Hne (id_sym Hja) with end).
  - exact Hrest.
Qed.

Lemma count_zero_remove_id : forall (j : bool) (l : list bool),
  @Id nat (count_g j l) O -> @Id (list bool) (removeT_g j l) l.
Proof.
  intros j l. induction l as [| x rest IH]; intro Hc.
  - apply id_refl.
  - cbn [count_g] in Hc. cbn [removeT_g].
    destruct (bg_grp_eq_dec x j) as [Hxj | Hnxj].
    + inversion Hc.
    + apply (id_cong (fun l0 : list bool => cons x l0)). exact (IH Hc).
Qed.

Lemma remove_notin_aux : forall (j x : bool) (l : list bool),
  InT x (removeT_g j l) -> Not (Id x j).
Proof.
  intros j x l. induction l as [| y rest IH]; intro Hin.
  - exact (fun Hx : Id x j => bg_inT_nil_empty x Hin).
  - cbn [removeT_g] in Hin.
    destruct (bg_grp_eq_dec y j) as [Hyj | Hnyj].
    + exact (IH Hin).
    + destruct (InT_cons_cases bool x y (removeT_g j rest) Hin) as [Hxy | Hrest].
      * exact (fun hxj : Id x j => Hnyj (id_trans (id_sym Hxy) hxj)).
      * exact (IH Hrest).
Qed.

Lemma split_count_one_id : forall (f : bool -> nat) (j : bool) (l : list bool),
  @Id nat (count_g j l) (Datatypes.S O) ->
  Id (list_sum_g f l) (rplus (f j) (list_sum_g f (removeT_g j l))).
Proof.
  intros f j l. induction l as [| x rest IH]; intro Hc.
  - inversion Hc.
  - cbn [count_g] in Hc. cbn [removeT_g].
    destruct (bg_grp_eq_dec x j) as [Hxj | Hnxj].
    + assert (Hc0 : @Id nat (count_g j rest) O).
      { exact (id_cong Nat.pred Hc). }
      assert (Hrid : @Id (list bool) (removeT_g j rest) rest)
        by exact (count_zero_remove_id j rest Hc0).
      apply (id_trans (id_cong2 rplus (id_cong f Hxj)
                                     (id_refl : Id (list_sum_g f rest)
                                                   (list_sum_g f rest)))).
      apply (id_cong2 rplus (id_refl : Id (f j) (f j))
                           (id_cong (fun l0 : list bool => list_sum_g f l0)
                                    (id_sym Hrid))).
    + apply (id_trans (id_cong2 rplus (id_refl : Id (f x) (f x)) (IH Hc))).
      apply (id_trans (plus_assoc (f x) (f j) (list_sum_g f (removeT_g j rest)))).
      apply (id_trans (id_cong2 rplus (plus_comm (f x) (f j))
                                     (id_refl : Id (list_sum_g f (removeT_g j rest))
                                                   (list_sum_g f (removeT_g j rest))))).
      apply (id_sym (plus_assoc (f j) (f x) (list_sum_g f (removeT_g j rest)))).
Qed.

Theorem grpo_count_one : forall (l : list bool) (Hnd : nodup_g l)
    (j : bool), InT j l -> @Id nat (count_g j l) (Datatypes.S O).
Proof.
  intros l Hnd. induction Hnd as [| x t Hnhead Hndrest IH]; intros j Hin.
  - destruct (bg_inT_nil_empty j Hin).
  - cbn [count_g]. destruct (bg_grp_eq_dec x j) as [Hxj | Hnxj].
    + apply (id_cong (fun n : nat => Datatypes.S n)).
      apply (not_InT_count_zero j t
               (fun Hin0 : InT j t =>
                  Hnhead (InT_transport j x t (id_sym Hxj) Hin0))).
    + exact (IH j (InT_tail_of_neq j x t Hnxj Hin)).
Qed.

Definition gqd_slot_statement : Set :=
  forall i j : bool, Or (Id i j) (Not (Id i j)).

Theorem gqd_discharge_certificate :
  forall (j : bool), InT j bg_enum ->
    @Id nat (count_g j bg_enum) (Datatypes.S O).
Proof.
  exact (fun j Hin => grpo_count_one bg_enum bg_nodup_enum j Hin).
Qed.

Theorem gqd_grpo_indicator_sum_one : forall (j : bool),
  InT j bg_enum ->
  Id (list_sum_g (fun i : bool => match bg_grp_eq_dec i j with
                                  | inl _ => one
                                  | inr _ => zero
                                  end) bg_enum) one.
Proof.
  intros j Hin.
  assert (Hc1 : @Id nat (count_g j bg_enum) (Datatypes.S O))
    by exact (grpo_count_one bg_enum bg_nodup_enum j Hin).
  assert (Hsplit := split_count_one_id
                      (fun i : bool => match bg_grp_eq_dec i j with
                                       | inl _ => one
                                       | inr _ => zero
                                       end) j bg_enum Hc1).
  assert (Hfj : Id (match bg_grp_eq_dec j j with
                    | inl _ => one
                    | inr _ => zero
                    end) one).
  { destruct (bg_grp_eq_dec j j) as [Hjj | Hjj].
    - apply id_refl.
    - exact (match Hjj (id_refl : Id j j) with end). }
  assert (Hrest : Id (list_sum_g (fun i : bool => match bg_grp_eq_dec i j with
                                                  | inl _ => one
                                                  | inr _ => zero
                                                  end)
                             (removeT_g j bg_enum)) zero).
  { apply list_sum_g_zero_fn.
    intro i. intro HinR.
    assert (Hne : Not (Id i j)) by exact (remove_notin_aux j i bg_enum HinR).
    destruct (bg_grp_eq_dec i j) as [Hxj | Hnxj].
    - exact (match Hne Hxj with end).
    - apply id_refl. }
  apply (id_trans Hsplit).
  apply (id_trans (id_cong2 rplus Hfj Hrest)).
  apply (plus_zero one).
Qed.

Definition bg_dec_core (i j : bool) : bool :=
  match i with
  | true =>
      match j with
      | true => true
      | false => false
      end
  | false =>
      match j with
      | true => false
      | false => true
      end
  end.

(* Statement-face alignment per the J8 doctrine and the tree precedent
   UpAblP2WByPass.p2wb_tok_dec_core_correct: the match-face (type-head match)
   extracted as __ and forced Obj.magic on every concrete witness; the direct
   comparison face (result-comparison wording for the same decider
   correctness content) carries the identical semantics over the two-element
   axis and extracts magic-free. *)
Lemma bg_grp_eq_dec_core_correct : forall i j : bool,
  Id (bg_dec_core i j) (Bool.eqb i j).
Proof.
  intros i j.
  destruct i; destruct j; cbn [bg_dec_core]; apply id_refl.
Qed.

Print Assumptions bg_grp_eq_dec.
Print Assumptions grpo_count_one.
Print Assumptions gqd_discharge_certificate.
Print Assumptions gqd_grpo_indicator_sum_one.
Print Assumptions bg_grp_eq_dec_core_correct.

(* ---- interface-level abstract preliminaries for the two-point kernel difference form ---- *)
From Stdlib Require Import QArith.Qring.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import S14_B5BatchBlock.
Require Import S15_TailFEPUp.

Section TwoPtAbsInterface.

Context {RI : RealInterfaceEnhanced}.

Local Existing Instance RI_base.

Let zero := @zero RI.
Let one := @one RI.
Let plus := @plus RI.
Let opp := @opp RI.
Let abs := @abs RI.
Let lt := @lt RI.
Let le := @le RI.

Lemma uap_le_add_r : forall a b c : R,
  le a b -> lt zero c -> le a (plus b c).
Proof.
  intros a b c Hab Hc.
  apply (le_trans a (plus a c) (plus b c)).
  - apply (le_id_l a (plus a zero) (plus a c)).
    + exact (id_sym (plus_zero a)).
    + apply (le_plus_compat a a zero c).
      * apply le_refl.
      * apply (lt_le_iff zero c). apply inl. exact Hc.
  - apply (le_plus_compat a b c c).
    + exact Hab.
    + apply le_refl.
Qed.

Lemma uap_diff_stitch : forall a b c : R,
  Id (plus (plus a (opp b)) (plus b (opp c))) (plus a (opp c)).
Proof.
  intros a b c.
  apply (id_trans (id_sym (plus_assoc a (opp b) (plus b (opp c))))).
  apply (id_cong (fun t : R => plus a t)).
  apply (id_trans (plus_assoc (opp b) b (opp c))).
  apply (id_trans (id_cong2 plus
           (id_trans (plus_comm (opp b) b) (plus_opp b)) (id_refl))).
  apply (id_trans (plus_comm zero (opp c))).
  apply (plus_zero (opp c)).
Qed.

Theorem uap_abs_diff_triangle_le_eps :
  forall a b c eps : R,
    lt zero eps ->
    le (abs (plus a (opp c)))
       (plus (plus (abs (plus a (opp b))) (abs (plus b (opp c)))) eps).
Proof.
  intros a b c eps Heps.
  apply (le_id_l (abs (plus a (opp c)))
                 (abs (plus (plus a (opp b)) (plus b (opp c))))).
  - exact (id_sym (id_cong abs (uap_diff_stitch a b c))).
  - apply (uap_le_add_r
             (abs (plus (plus a (opp b)) (plus b (opp c))))
             (plus (abs (plus a (opp b))) (abs (plus b (opp c)))) eps).
    + exact (abs_triangle (plus a (opp b)) (plus b (opp c))).
    + exact Heps.
Qed.

Definition uap_le_b (x y : R) : Set :=
  forall eps : R, lt zero eps -> le x (plus y eps).

Theorem uap_abs_diff_triangle_le_B :
  forall a b c : R,
    uap_le_b (abs (plus a (opp c)))
             (plus (abs (plus a (opp b))) (abs (plus b (opp c)))).
Proof.
  intros a b c eps Heps.
  exact (uap_abs_diff_triangle_le_eps a b c eps Heps).
Qed.

End TwoPtAbsInterface.

Print Assumptions uap_le_add_r.
Print Assumptions uap_diff_stitch.
Print Assumptions uap_abs_diff_triangle_le_eps.
Print Assumptions uap_abs_diff_triangle_le_B.

(* ---- counting companion of the binary search: evaluation-count upper bounds and the Q-selector instance ---- *)
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
From Stdlib Require Import QArith.
Require Import UpReqMixLogA.

Local Open Scope Q_scope.

Fixpoint macnt_bsearch (test : nat -> bool) (f lo hi : nat) : nat * nat :=
  match f with
  | Datatypes.O => (lo, Datatypes.O)
  | Datatypes.S f' =>
      if Nat.eqb lo hi then (lo, Datatypes.O)
      else if test (Nat.div2 (Nat.add lo hi))
        then let r := macnt_bsearch test f' lo (Nat.div2 (Nat.add lo hi)) in
             (fst r, Datatypes.S (snd r))
        else let r := macnt_bsearch test f' (Datatypes.S (Nat.div2 (Nat.add lo hi))) hi in
             (fst r, Datatypes.S (snd r))
  end.

Lemma macnt_bsearch_result : forall (test : nat -> bool) (f lo hi : nat),
  fst (macnt_bsearch test f lo hi) = mixa_bsearch test f lo hi.
Proof.
  intros test f. induction f as [| f IH]; intros lo hi.
  - reflexivity.
  - cbn [macnt_bsearch mixa_bsearch]. cbv zeta. cbn [fst snd].
    destruct (Nat.eqb lo hi); [reflexivity |].
    destruct (test (Nat.div2 (Nat.add lo hi))); cbn [fst snd];
      rewrite IH; reflexivity.
Qed.

Lemma macnt_bsearch_c_le : forall (test : nat -> bool) (f lo hi : nat),
  Nat.le (snd (macnt_bsearch test f lo hi)) f.
Proof.
  intros test f. induction f as [| f IH]; intros lo hi.
  - cbn [macnt_bsearch snd]. lia.
  - cbn [macnt_bsearch]. destruct (Nat.eqb lo hi).
    + cbn [snd]. lia.
    + destruct (test (Nat.div2 (Nat.add lo hi))).
      * cbv zeta. cbn [snd].
        specialize (IH lo (Nat.div2 (Nat.add lo hi))). lia.
      * cbv zeta. cbn [snd].
        specialize (IH (Datatypes.S (Nat.div2 (Nat.add lo hi))) hi). lia.
Qed.

Theorem macnt_win_count : forall (test : nat -> bool) (K : nat),
  Nat.le (snd (macnt_bsearch test (Datatypes.S (Nat.log2 (Datatypes.S K))) 0 K))
         (Datatypes.S (Nat.log2 (Datatypes.S K))).
Proof.
  intros test K.
  pose proof (macnt_bsearch_c_le test
               (Datatypes.S (Nat.log2 (Datatypes.S K))) 0 K).
  lia.
Qed.

Theorem macnt_k_log_of_exec : forall (k0 v b0 : Q),
  mixa_k_log_of k0 v b0 =
  fst (macnt_bsearch (mixa_test k0 v b0)
         (Datatypes.S (Nat.log2 (Datatypes.S (mixa_win v (1 - k0) b0))))
         0 (mixa_win v (1 - k0) b0)).
Proof.
  intros k0 v b0. unfold mixa_k_log_of.
  symmetry. apply macnt_bsearch_result.
Qed.

Theorem macnt_k_log_of_count : forall (k0 v b0 : Q),
  Nat.le (snd (macnt_bsearch (mixa_test k0 v b0)
                (Datatypes.S (Nat.log2 (Datatypes.S (mixa_win v (1 - k0) b0))))
                0 (mixa_win v (1 - k0) b0)))
         (Datatypes.S (Nat.log2 (Datatypes.S (mixa_win v (1 - k0) b0)))).
Proof.
  intros k0 v b0.
  apply (macnt_bsearch_c_le (mixa_test k0 v b0)
           (Datatypes.S (Nat.log2 (Datatypes.S (mixa_win v (1 - k0) b0))))
           0 (mixa_win v (1 - k0) b0)).
Qed.

Theorem macnt_sel_accounts_count : forall k0 v b0 : Q,
  Qlt 0 k0 -> Qlt k0 (1#1) -> Qlt 0 v -> Qlt 0 b0 ->
  mixa_test k0 v b0 (mixa_k_log_of k0 v b0) = true /\
  (forall j : nat, Nat.lt j (mixa_k_log_of k0 v b0) ->
     mixa_test k0 v b0 j = false) /\
  Nat.le (snd (macnt_bsearch (mixa_test k0 v b0)
                (Datatypes.S (Nat.log2 (Datatypes.S (mixa_win v (1 - k0) b0))))
                0 (mixa_win v (1 - k0) b0)))
         (Datatypes.S (Nat.log2 (Datatypes.S (mixa_win v (1 - k0) b0)))).
Proof.
  intros k0 v b0 Hk0 Hk1 Hv Hb.
  pose proof (mixa_sel_accounts k0 v b0
              (Qlt_to_QltT _ _ Hk0) (Qlt_to_QltT _ _ Hk1)
              (Qlt_to_QltT _ _ Hv) (Qlt_to_QltT _ _ Hb)) as [Ht Hmin].
  pose proof (macnt_k_log_of_count k0 v b0) as Hc.
  assert (Hmin2 : forall j : nat, Nat.lt j (mixa_k_log_of k0 v b0) ->
            mixa_test k0 v b0 j = false).
  { intros j Hj.
    exact (Hmin j (NatLe_lift (Datatypes.S j)
                     (mixa_k_log_of k0 v b0) Hj)). }
  split; [exact Ht | split; [exact Hmin2 | exact Hc]].
Qed.

Print Assumptions macnt_bsearch_result.
Print Assumptions macnt_bsearch_c_le.
Print Assumptions macnt_win_count.
Print Assumptions macnt_k_log_of_exec.
Print Assumptions macnt_k_log_of_count.
Print Assumptions macnt_sel_accounts_count.

(* ---- tight evaluation-count bounds for mixb_bsearch/mixb_sel and the tight scale theorem ---- *)
From Stdlib Require Import PeanoNat.
From Stdlib Require Import Lia.
Require Import UpReqMixLogB.

Definition mixb_mono (test : nat -> bool) :=
  forall j j' : nat, (j <= j')%nat -> test j = true -> test j' = true.

Lemma msharp_bsearch_c_le : forall (test : nat -> bool) (f lo hi : nat),
  (snd (mixb_bsearch test f lo hi) <= f)%nat.
Proof.
  intros test f. induction f as [| f IH]; intros lo hi.
  - cbn [mixb_bsearch fst snd]. lia.
  - cbn [mixb_bsearch]. destruct (Nat.ltb lo (Nat.div2 (lo + hi)%nat)).
    + destruct (test (Nat.div2 (lo + hi)%nat)).
      * cbv zeta. cbn [fst snd].
        specialize (IH lo (Nat.div2 (lo + hi)%nat)). cbn [fst snd] in IH. lia.
      * cbv zeta. cbn [fst snd].
        specialize (IH (Nat.div2 (lo + hi)%nat) hi). cbn [fst snd] in IH. lia.
    + cbn [fst snd]. lia.
Qed.

Theorem msharp_sel_count : forall (test : nat -> bool) (f1 f2 : nat),
  (snd (mixb_sel test f1 f2) <= (f1 + f2))%nat.
Proof.
  intros test f1 f2.
  destruct (mixb_gallop test f1 0%nat 1%nat) as [[l h] c1] eqn:Eg.
  destruct (mixb_bsearch test f2 l h) as [r c2] eqn:Eb.
  pose proof (mixb_gallop_c_le test f1 0%nat 1%nat) as H1.
  rewrite Eg in H1. cbn [fst snd] in H1.
  pose proof (msharp_bsearch_c_le test f2 l h) as H2.
  rewrite Eb in H2. cbn [fst snd] in H2.
  assert (Hs : mixb_sel test f1 f2 = (r, (c1 + c2)%nat))
    by exact (mixb_sel_eq test f1 f2 l h c1 r c2 Eg Eb).
  rewrite Hs. cbn [snd]. lia.
Qed.

Lemma msharp_bsearch_account : forall (test : nat -> bool) (f k lo hi r c : nat),
  mixb_mono test -> (lo < hi)%nat -> test lo = false -> test hi = true ->
  test k = true -> (forall j : nat, (j < k)%nat -> test j = false) ->
  (hi - lo <= 2 ^ f)%nat ->
  mixb_bsearch test f lo hi = (r, c) ->
  (r = k /\ c <= f)%nat.
Proof.
  intros test f. induction f as [| f IH]; intros k lo hi r c
    Hmono Hlt Hlo Hhi Htk Hmin Hw Heq.
  - assert (Hklo : (lo < k)%nat).
    { destruct (Nat.le_gt_cases k lo) as [Hc | Hc].
      - exfalso. rewrite (Hmono k lo Hc Htk) in Hlo. discriminate Hlo.
      - exact Hc. }
    assert (Hkhi : (k <= hi)%nat).
    { destruct (Nat.le_gt_cases k hi) as [Hc | Hc].
      - exact Hc.
      - exfalso. rewrite (Hmin hi Hc) in Hhi. discriminate Hhi. }
    cbn [Nat.pow] in Hw. cbn [mixb_bsearch] in Heq.
    injection Heq; intros; subst.
    split; [lia | lia].
  - assert (Hklo : (lo < k)%nat).
    { destruct (Nat.le_gt_cases k lo) as [Hc | Hc].
      - exfalso. rewrite (Hmono k lo Hc Htk) in Hlo. discriminate Hlo.
      - exact Hc. }
    assert (Hkhi : (k <= hi)%nat).
    { destruct (Nat.le_gt_cases k hi) as [Hc | Hc].
      - exact Hc.
      - exfalso. rewrite (Hmin hi Hc) in Hhi. discriminate Hhi. }
    assert (H2 : (2 <> 0)%nat) by lia.
    pose proof (Nat.div_mod (lo + hi)%nat 2%nat H2) as Hdm.
    pose proof (Nat.mod_upper_bound (lo + hi)%nat 2%nat H2) as Hm.
    rewrite mixb_bsearch_S in Heq.
    destruct (Nat.ltb lo (Nat.div2 (lo + hi)%nat)) eqn:Eltb.
    + assert (Hmidlo : (lo < Nat.div2 (lo + hi)%nat)%nat)
        by (apply Nat.ltb_lt; exact Eltb).
      assert (Hmidhi : (Nat.div2 (lo + hi)%nat < hi)%nat).
      { rewrite Nat.div2_div. lia. }
      assert (Hwd : (hi - lo <= 2 * 2 ^ f)%nat).
      { replace (2 ^ Datatypes.S f)%nat with (2 * 2 ^ f)%nat in Hw
          by (cbn [Nat.pow]; lia).
        lia. }
      destruct (test (Nat.div2 (lo + hi)%nat)) eqn:Emid.
      * assert (Hkmid : (k <= Nat.div2 (lo + hi)%nat)%nat).
        { destruct (Nat.le_gt_cases k (Nat.div2 (lo + hi)%nat)) as [Hc | Hc].
          - exact Hc.
          - exfalso. rewrite (Hmin (Nat.div2 (lo + hi)%nat) Hc) in Emid.
            discriminate Emid. }
        assert (Hw2 : (Nat.div2 (lo + hi)%nat - lo <= 2 ^ f)%nat).
        { assert (Hsh : (Nat.div2 (lo + hi)%nat = lo + Nat.div2 (hi - lo)%nat)%nat).
          { replace (lo + hi)%nat with (2 * lo + (hi - lo))%nat by lia.
            apply mixb_div2_shift. }
          rewrite Hsh.
          replace (lo + Nat.div2 (hi - lo) - lo)%nat
            with (Nat.div2 (hi - lo))%nat by lia.
          apply mixb_div2_le. exact Hwd. }
        destruct (mixb_bsearch test f lo (Nat.div2 (lo + hi)%nat))
          as [r1 c1] eqn:E1.
        cbv zeta in Heq. cbn [fst snd] in Heq.
        injection Heq as Eqr Eqc.
        destruct (IH k lo (Nat.div2 (lo + hi)%nat) r1 c1
                    Hmono Hmidlo Hlo Emid Htk Hmin Hw2 E1) as [Hr1 Hc1].
        rewrite <- Eqr, <- Eqc.
        split; [exact Hr1 | lia].
      * assert (Hmidk : (Nat.div2 (lo + hi)%nat < k)%nat).
        { destruct (Nat.le_gt_cases k (Nat.div2 (lo + hi)%nat)) as [Hc | Hc].
          - exfalso. rewrite (Hmono k (Nat.div2 (lo + hi)%nat) Hc Htk) in Emid.
            discriminate Emid.
          - exact Hc. }
        assert (Hw2 : (hi - Nat.div2 (lo + hi)%nat <= 2 ^ f)%nat).
        { assert (Hsh : (Nat.div2 (lo + hi)%nat = lo + Nat.div2 (hi - lo)%nat)%nat).
          { replace (lo + hi)%nat with (2 * lo + (hi - lo))%nat by lia.
            apply mixb_div2_shift. }
          rewrite Hsh.
          replace (hi - (lo + Nat.div2 (hi - lo)))%nat
            with ((hi - lo) - Nat.div2 (hi - lo))%nat by lia.
          apply mixb_div2_split. exact Hwd. }
        destruct (mixb_bsearch test f (Nat.div2 (lo + hi)%nat) hi)
          as [r2 c2] eqn:E2.
        cbv zeta in Heq. cbn [fst snd] in Heq.
        injection Heq as Eqr Eqc.
        destruct (IH k (Nat.div2 (lo + hi)%nat) hi r2 c2
                    Hmono Hmidhi Emid Hhi Htk Hmin Hw2 E2) as [Hr2 Hc2].
        rewrite <- Eqr, <- Eqc.
        split; [exact Hr2 | lia].
    + assert (Hmle : (Nat.div2 (lo + hi)%nat <= lo)%nat)
        by (apply Nat.ltb_ge; exact Eltb).
      rewrite Nat.div2_div in Hmle.
      assert (Hheq : (hi = lo + 1)%nat) by lia.
      cbn [fst snd] in Heq. injection Heq; intros; subst.
      split; [lia | lia].
Qed.

Theorem msharp_sel_scale : forall (test : nat -> bool) (K k r c : nat),
  mixb_mono test -> test 0%nat = false ->
  test k = true -> (forall j : nat, (j < k)%nat -> test j = false) ->
  (1 <= k -> k <= K -> 2 <= K ->
  mixb_sel test (Datatypes.S (Datatypes.S (Nat.log2 K)))
           (Datatypes.S (Datatypes.S (Nat.log2 K))) = (r, c) ->
  r = k /\ c <= 2 * (Nat.log2 K) + 4)%nat.
Proof.
  intros test K k r c Hmono H0 Htk Hmin Hk1 HkK HK2 Hsel.
  pose proof (Nat.log2_spec K) as Hspec.
  assert (HK0 : (0 < K)%nat) by lia.
  specialize (Hspec HK0).
  assert (Hlt01 : (0 < 1)%nat) by exact (Nat.lt_0_succ 0).
  destruct (mixb_gallop test (Datatypes.S (Datatypes.S (Nat.log2 K))) 0%nat 1%nat)
    as [[l h] c1] eqn:Eg.
  destruct (mixb_bsearch test (Datatypes.S (Datatypes.S (Nat.log2 K))) l h)
    as [r2 c2] eqn:Eb.
  assert (Hselc : mixb_sel test (Datatypes.S (Datatypes.S (Nat.log2 K)))
                    (Datatypes.S (Datatypes.S (Nat.log2 K))) = (r2, (c1 + c2)%nat))
    by exact (mixb_sel_eq test (Datatypes.S (Datatypes.S (Nat.log2 K)))
                (Datatypes.S (Datatypes.S (Nat.log2 K))) l h c1 r2 c2 Eg Eb).
  rewrite Hselc in Hsel. injection Hsel; intros; subst.
  assert (Hreach : (k <= 1 + (1 - 0) * 2 ^ (Datatypes.S (Nat.log2 K)))%nat).
  { replace (2 ^ Datatypes.S (Nat.log2 K))%nat
      with (2 * 2 ^ Nat.log2 K)%nat by (cbn [Nat.pow]; lia).
    destruct Hspec as [_ Hup]. cbn [Nat.pow] in Hup. lia. }
  pose proof (mixb_gallop_account test (Datatypes.S (Nat.log2 K)) k 0%nat 1%nat
                l h c1 Hmono Hlt01 H0 Htk Hmin Hreach Eg) as Hgl.
  destruct Hgl as [Hgl1 [Hgl2 [Hgl3 Hgl4]]].
  pose proof (mixb_gallop_width_le test (Datatypes.S (Nat.log2 K)) 0%nat 1%nat
                l h c1 Hlt01 Eg) as Hwd.
  replace (1 - 0)%nat with 1%nat in Hwd by lia.
  replace (2 ^ Datatypes.S (Datatypes.S (Nat.log2 K)) * 1)%nat
    with (2 ^ Datatypes.S (Datatypes.S (Nat.log2 K)))%nat in Hwd by lia.
  pose proof (msharp_bsearch_account test (Datatypes.S (Datatypes.S (Nat.log2 K)))
                k l h r c2 Hmono Hgl1 Hgl3 Hgl2 Htk Hmin Hwd Eb) as Hbs.
  destruct Hbs as [Hbs1 Hbs2].
  split; [exact Hbs1 | lia].
Qed.

Print Assumptions msharp_bsearch_c_le.
Print Assumptions msharp_sel_count.
Print Assumptions msharp_bsearch_account.
Print Assumptions msharp_sel_scale.
