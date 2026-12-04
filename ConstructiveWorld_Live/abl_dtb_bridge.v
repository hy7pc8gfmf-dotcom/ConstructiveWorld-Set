(* ========================================================================= *)
(* Module   : abl_dtb_bridge                                                *)
(* Mission.  Guard-route and argument-resolved instance supplies for the    *)
(*            Q-list entropy bridges DTPT_Bridge and PA_DTPT_Bridge_Dep:    *)
(*            each host theorem with guard premises gets a Set-carried      *)
(*            route producing the guard certificate, plus a canonical       *)
(*            instance form closing its premises in the proof body.         *)
(* Dependencies. S01_BaseRing (Id/NatLe/InT), S02_CauchyComplete (QleT'),   *)
(*            DTPT (qsum/mu/fiber/freq/dedup), DTPT_Entropy, DTPT_Rotation, *)
(*            DTPT_Truth, DTPT_Bridge, PA_DTPT_Bridge_Dep; Stdlib QArith/   *)
(*            ZArith/List/Bool/Arith/Lia/Permutation/Extraction.            *)
(* References. Main-world abl_dtb_bridge.v (statement mirror);              *)
(*            DTPT_Bridge.v hosts; PA_DTPT_Bridge_Dep.v; NsepBudgetVerify.v.*)
(* Constructivity. Every statement face is Set-carried: order/equality on   *)
(*            decidable QleT'/QleT/QeqT/Id faces, membership on InT/Qmem,   *)
(*            nonemptiness NeT, sortedness the library SortedQ inductive    *)
(*            (consumed, not redefined; its cons branch keeps the library's *)
(*            existing Forall guard, mirrored here); the permutation-       *)
(*            specialized faces keep their Prop premises on the landed      *)
(*            hosts and are resolved at the canonical reversal instance.    *)
(*            Zero axioms, zero admits, zero premises, zero Prop statement  *)
(*            faces; constructive Prop derivations stay inside proof        *)
(*            bodies; every proof ends Defined; no vm_compute.  Extraction  *)
(*            face: the NeT witness at each guarded cons instance is the    *)
(*            unit value (forwarder dtb_neT_cons, plain Definition);        *)
(*            skipn_neT/firstn_neT map to their true unit values and        *)
(*            inT_lastq to its true recursive implementation (no casts).    *)
(* Build.    rocq c -native-compiler no -q -Q <Set Live world root> ""      *)
(*            abl_dtb_bridge.v (sandbox directory as workdir).              *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import List.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import Permutation.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Extraction.
Import ListNotations.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import DTPT.
Require Import DTPT_Entropy.
Require Import DTPT_Rotation.
Require Import DTPT_Truth.
Require Import DTPT_Bridge.
Require Import PA_DTPT_Bridge_Dep.
Import DTPT_Entropy.DTPT_Entropy.
Import DTPT_Rotation.DTPT_Rotation.
Import DTPT_Truth.DTPT_Truth.
Import DTPT_Bridge.DTPT_Bridge.
Open Scope Q_scope.

(* ============================================================ *)
(* Section -1: carrier-specialized NeT witness face.  At a cons      *)
(*    instance the library carrier NeT (DTPT_Rotation) is the unit   *)
(*    Set by definition; this forwarder names that value once so     *)
(*    every guard route shares one witness face.                     *)
(* ============================================================ *)

Definition dtb_neT_cons (x : Q) (l : list Q) : NeT (x :: l) := tt.

(* ============================================================ *)
(* Section 0: Q toolbox.  The two transport helpers behind the     *)
(*    Qmem-cons bound assembly: Qeq_bool reflects through Qabs,    *)
(*    and Qle_bool transports along a QeqT.  Both reduce the       *)
(*    representative-based carriers to Z-face arithmetic.          *)
(* ============================================================ *)

Lemma dtb_Qabs_extb : forall z y : Q,
  Id (Qeq_bool z y) true -> QeqT (Qabs z) (Qabs y).
Proof.
  intros [na da] [nb db] H.
  pose proof (id_eq_SI bool (Qeq_bool (na # da) (nb # db)) true H) as He.
  unfold Qeq_bool in He. cbn [Qnum Qden] in He.
  apply (proj1 (Z.eqb_eq _ _)) in He.
  assert (Hab : (Z.abs na * Z.pos db = Z.abs nb * Z.pos da)%Z).
  { pose proof (f_equal Z.abs He) as E2.
    rewrite Z.abs_mul in E2. rewrite Z.abs_mul in E2.
    rewrite (Z.abs_eq (Z.pos db) (Pos2Z.is_nonneg db)) in E2.
    rewrite (Z.abs_eq (Z.pos da) (Pos2Z.is_nonneg da)) in E2.
    exact E2. }
  apply qeqT_intro. unfold Qeq. cbn [Qnum Qden Qabs]. exact Hab.
Defined.

Lemma dtb_Qle_bool_extb : forall (a b B : Q),
  QeqT a b -> Id (Qle_bool b B) true -> Id (Qle_bool a B) true.
Proof.
  intros [na da] [nb db] B Hab Hb.
  pose proof (QeqT_to_Qeq Hab) as Heq.
  unfold Qeq in Heq. cbn [Qnum Qden] in Heq.
  pose proof (QleT'_to_Qle _ _ Hb) as Hb'.
  unfold Qle in Hb'. cbn [Qnum Qden] in Hb'.
  assert (Hle : (na * QDen B <= Qnum B * Z.pos da)%Z).
  { assert (daP : (0 < Z.pos da)%Z) by (apply Pos2Z.is_pos).
    assert (dbP : (0 < Z.pos db)%Z) by (apply Pos2Z.is_pos).
    assert (H1 : (na * Z.pos db * QDen B = nb * Z.pos da * QDen B)%Z)
      by (apply (f_equal (fun v : Z => (v * QDen B)%Z)); exact Heq).
    assert (H2 : (nb * QDen B * Z.pos da <= Qnum B * Z.pos db * Z.pos da)%Z)
      by (apply (proj1 (Z.mul_le_mono_pos_r _ _ _ daP)); exact Hb').
    apply (proj2 (Z.mul_le_mono_pos_l _ _ _ dbP)).
    apply Z.le_trans with (nb * Z.pos da * QDen B)%Z.
    - replace (Z.pos db * (na * QDen B))%Z
        with (na * Z.pos db * QDen B)%Z by ring.
      rewrite H1. apply Z.le_refl.
    - replace (Z.pos db * (Qnum B * Z.pos da))%Z
        with (Qnum B * Z.pos db * Z.pos da)%Z by ring.
      replace (nb * Z.pos da * QDen B)%Z
        with (nb * QDen B * Z.pos da)%Z by ring.
      exact H2. }
  apply (Qle_to_QleT' (na # da) B).
  unfold Qle. cbn [Qnum Qden]. exact Hle.
Defined.

(* ============================================================ *)
(* Section 1: guard routes (Set-carried certificates)              *)
(* ============================================================ *)

(* Length-positivity route at the cons instance, as a NatLe bool-identity  *)
(* certificate (S01 carrier).                                              *)
Lemma dtb_len_pos_cons : forall (x : Q) (l : list Q),
  NatLe 1 (length (x :: l)).
Proof.
  intros x l. unfold NatLe. cbn [length Nat.leb]. apply id_refl.
Defined.

(* Cons nonemptiness in the Set carrier NeT (DTPT_Rotation :63). *)
Lemma dtb_cons_NeT : forall (x : Q) (l : list Q), NeT (x :: l).
Proof.
  intros x l. exact (dtb_neT_cons x l).
Defined.

(* Extensionality route for the negation map on the decidable carrier:     *)
(* QeqT x y gives QeqT (- x) (- y) (Z.mul_opp_l chain at the Z face).      *)
Lemma dtb_ext_Qopp : forall x y : Q, QeqT x y -> QeqT (- x) (- y).
Proof.
  intros [nx dx] [ny dy] H.
  destruct H as [Hq]. unfold Qeq in Hq. cbn [Qnum Qden] in Hq.
  apply qeqT_intro. unfold Qeq. cbn [Qnum Qden Qopp].
  rewrite Z.mul_opp_l. rewrite Z.mul_opp_l. rewrite Hq. reflexivity.
Defined.

(* Fiber-membership route: InT x w with f x zero-valued places x in the    *)
(* fiber (the filter semantics of DTPT.fiber), carried in Set via InT.     *)
Lemma dtb_in_fiber_InT : forall (f : Q -> Q) (w : list Q) (x : Q),
  InT x w -> QeqT (f x) 0 -> InT x (DTPT.DTPT.fiber f w).
Proof.
  intros f w x Hin H0. revert H0. revert Hin. revert x.
  intros x Hin. induction Hin as [l0 | y l0 Hin IH]; intros H0.
  - unfold DTPT.DTPT.fiber. cbn [filter].
    destruct (Qeq_bool (f x) 0) eqn:E.
    + apply InT_here.
    + exfalso.
      pose proof (proj2 (Qeq_bool_iff (f x) 0) (QeqT_to_Qeq H0)) as E'.
      rewrite E' in E. discriminate E.
  - unfold DTPT.DTPT.fiber. cbn [filter].
    destruct (Qeq_bool (f y) 0).
    + apply InT_next. exact (IH H0).
    + exact (IH H0).
Defined.

(* Bool-certificate route: Qle_bool x y = true as an Id certificate lifts   *)
(* to the QleT face.                                                       *)
Lemma dtb_QleT_of_bool_id : forall x y : Q,
  Id (Qle_bool x y) true -> QleT x y.
Proof.
  intros x y H.
  exact (QleT_of_Qle (QleT'_to_Qle _ _ H)).
Defined.

(* Level-judge computation law: the Lv0 judge is unconditionally true      *)
(* (level_le matches on its first argument).                               *)
Lemma dtb_trLevel_geq_Lv0_true : forall t : TrNode,
  Id (trLevel_geq t Lv0) true.
Proof.
  intro t. unfold trLevel_geq, level_le. cbn. apply id_refl.
Defined.

(* Auditor route: a passing node audit certifies the Lv1 level judge       *)
(* (audit_node is the conjunction of that judge with a size test).         *)
Lemma dtb_trLevel_geq_of_audit : forall t : TrNode,
  Id (audit_node t) true -> Id (trLevel_geq t Lv1) true.
Proof.
  intros t Ha.
  pose proof (id_eq_SI bool (audit_node t) true Ha) as He.
  unfold audit_node in He.
  destruct (proj1 (Bool.andb_true_iff _ _) He) as [He1 _].
  rewrite He1. apply id_refl.
Defined.

(* Cons-assembly route for the bounded guard: a head bound and a tail      *)
(* bound assemble the bound over the cons list, on the Qmem carrier.       *)
Lemma dtb_in_bound_cons : forall (x : Q) (l : list Q) (B : Q),
  QleT' (Qabs x) B ->
  (forall z : Q, Qmem z l -> QleT' (Qabs z) B) ->
  forall z : Q, Qmem z (x :: l) -> QleT' (Qabs z) B.
Proof.
  intros x l B Hx Hl z Hz.
  destruct (fst (Qmem_cons z x l) Hz) as [He | Ht].
  - apply (dtb_Qle_bool_extb (Qabs z) (Qabs x) B).
    + exact (dtb_Qabs_extb z x He).
    + exact Hx.
  - exact (Hl z Ht).
Defined.

(* ============================================================ *)
(* Section 2: DTPT_Bridge instance supplies                         *)
(* ============================================================ *)

(* Permutation-specialized faces, resolved at the canonical reversal     *)
(* instance (the general forms keep their Prop premises on the landed      *)
(* hosts C_gen_set / H_freq_perm_set / freq_perm_set).                     *)
Theorem dtb_C_gen_rev : forall l : list Q,
  QleT (DTPT.DTPT.H_adj (DTPT.DTPT.P0 l)) (DTPT.DTPT.H_adj (rev l)).
Proof.
  intro l.
  exact (@DTPT_Bridge.DTPT_Bridge.C_gen_set l (rev l)
           (Permutation_rev l)).
Defined.

Theorem dtb_H_freq_perm_rev : forall l : list Q,
  QeqT (H_freq l) (H_freq (rev l)).
Proof.
  intro l.
  exact (@H_freq_perm_set l (rev l) (Permutation_rev l)).
Defined.

Theorem dtb_freq_perm_rev : forall (l : list Q) (x : Q),
  QeqT ((Z.of_nat (DTPT.DTPT.freq l x) # 1)%Q)
       ((Z.of_nat (DTPT.DTPT.freq (rev l) x) # 1)%Q).
Proof.
  intros l x.
  exact (@freq_perm_set l (rev l) x (Permutation_rev l)).
Defined.

(* Renyi-ladder cons instance: all three rungs over x :: l. *)
Theorem dtb_H_chain_cons : forall (x : Q) (l : list Q),
  And (QleT (1 / qn (length (x :: l))) (collide (x :: l)))
      (And (QleT (collide (x :: l)) (maxfreq (x :: l)))
           (QleT (maxfreq (x :: l)) 1)).
Proof.
  intros x l.
  assert (Hl : (0 < length (x :: l))%nat) by (cbn [length]; lia).
  exact (@H_chain_set (x :: l) Hl).
Defined.

(* Total-mass-one cons instance. *)
Theorem dtb_mu_total_mass_cons : forall (x : Q) (l : list Q),
  QeqT (DTPT.DTPT.qsum (map (DTPT.DTPT.mu (x :: l)) (DTPT.DTPT.dedup (x :: l)))) 1.
Proof.
  intros x l.
  assert (Hne : (x :: l) <> []) by (intro Hc; discriminate Hc).
  exact (@mu_total_mass_set (x :: l) Hne).
Defined.

(* Collide lower-bound cons instance. *)
Theorem dtb_collide_lower_cons : forall (x : Q) (l : list Q),
  QleT (1 / qn (length (x :: l))) (collide (x :: l)).
Proof.
  intros x l.
  assert (Hl : (0 < length (x :: l))%nat) by (cbn [length]; lia).
  exact (@collide_lower_set (x :: l) Hl).
Defined.

(* Contravariant H_max_q monotonicity from the bool decider certificate. *)
Theorem dtb_H_max_q_anti_bool : forall l p : list Q,
  Id (Qle_bool (maxfreq l) (maxfreq p)) true -> QleT (H_max_q p) (H_max_q l).
Proof.
  intros l p Hb.
  apply (@H_max_q_anti_set l p).
  apply dtb_QleT_of_bool_id. exact Hb.
Defined.

(* DPI instance for the negation map: coarse-graining by x ↦ -x does not   *)
(* increase H_freq; the extensionality guard is built in the proof body.   *)
Theorem dtb_H_freq_dpi_opp : forall l : list Q,
  QleT (H_freq (map (fun x : Q => - x) l)) (H_freq l).
Proof.
  intro l.
  exact (@H_freq_dpi_set (fun x : Q => - x)
           (fun x y H => QeqT_to_Qeq (dtb_ext_Qopp x y (QeqT_of_Qeq H))) l).
Defined.

(* Two-step composition instance: negating twice still does not increase   *)
(* at the intermediate stage. *)
Theorem dtb_H_freq_map_twice_opp : forall l : list Q,
  QleT (H_freq (map (fun x : Q => - x) (map (fun x : Q => - x) l)))
       (H_freq (map (fun x : Q => - x) l)).
Proof.
  intro l.
  exact (@H_freq_map_twice_set (fun x : Q => - x) (fun x : Q => - x)
           (fun x y H => QeqT_to_Qeq (dtb_ext_Qopp x y (QeqT_of_Qeq H)))
           (fun x y H => QeqT_to_Qeq (dtb_ext_Qopp x y (QeqT_of_Qeq H))) l).
Defined.

(* Chained instance: map-negation applied twice in one pass does not       *)
(* increase H_freq. *)
Theorem dtb_H_freq_map_chain_opp : forall l : list Q,
  QleT (H_freq (map (fun x : Q => - x) (map (fun x : Q => - x) l)))
       (H_freq l).
Proof.
  intro l.
  exact (@H_freq_map_chain_set (fun x : Q => - x) (fun x : Q => - x)
           (fun x y H => QeqT_to_Qeq (dtb_ext_Qopp x y (QeqT_of_Qeq H)))
           (fun x y H => QeqT_to_Qeq (dtb_ext_Qopp x y (QeqT_of_Qeq H))) l).
Defined.

(* Contravariant H_min_q monotonicity from the bool decider certificate. *)
Theorem dtb_H_min_q_anti_bool : forall l p : list Q,
  Id (Qle_bool (collide l) (collide p)) true -> QleT (H_min_q p) (H_min_q l).
Proof.
  intros l p Hb.
  apply (@H_min_q_anti_set l p).
  apply dtb_QleT_of_bool_id. exact Hb.
Defined.

(* Fiber mass lower bound at the cons instance. *)
Theorem dtb_mu_fiber_mass_lb_cons : forall (f : Q -> Q) (x : Q) (l : list Q),
  QleT (((Z.of_nat (length (DTPT.DTPT.fiber f (x :: l))) # 1)
         / (Z.of_nat (length (x :: l)) # 1))%Q)
       (DTPT.DTPT.qsum
          (map (DTPT.DTPT.mu (x :: l))
               (DTPT.DTPT.dedup (DTPT.DTPT.fiber f (x :: l))))).
Proof.
  intros f x l.
  assert (Hne : (x :: l) <> []) by (intro Hc; discriminate Hc).
  exact (@mu_fiber_mass_lb_set f (x :: l) Hne).
Defined.

(* Strict positivity of the membership measure from Set-carried premises:  *)
(* InT membership and the QeqT zero test lift to the fiber membership the  *)
(* host consumes. *)
Theorem dtb_mu_fiber_pos_of : forall (f : Q -> Q) (w : list Q) (x : Q),
  InT x w -> QeqT (f x) 0 -> QltT 0 (DTPT.DTPT.mu w x).
Proof.
  intros f w x Hin H0.
  apply (@mu_fiber_pos_set f w x).
  apply (proj2 (DTPT.DTPT.fiber_in f w x)). split.
  - induction Hin as [l0 | y l0 Hin IH].
    + left. reflexivity.
    + right. exact IH.
  - exact (proj2 (Qeq_bool_iff (f x) 0) (QeqT_to_Qeq H0)).
Defined.

(* The nat-equality lift at the reflexive instance. *)
Theorem dtb_QeqT_of_nat_refl : forall a : nat,
  QeqT ((Z.of_nat a # 1)%Q) ((Z.of_nat a # 1)%Q).
Proof.
  intro a. exact (@QeqT_of_nat_eq a a (eq_refl a)).
Defined.

(* Mass-conservation identity at the cons instance with the negation map. *)
Theorem dtb_mu_fiber_mass_eq_cons_opp : forall (x : Q) (l : list Q),
  QeqT (DTPT.DTPT.qsum
          (map (DTPT.DTPT.mu (x :: l))
               (DTPT.DTPT.dedup
                  (DTPT.DTPT.fiber (fun z : Q => - z) (x :: l)))))
       (((Z.of_nat (length (DTPT.DTPT.fiber (fun z : Q => - z) (x :: l))) # 1)
         / (Z.of_nat (length (x :: l)) # 1))%Q).
Proof.
  intros x l.
  assert (Hne : (x :: l) <> []) by (intro Hc; discriminate Hc).
  apply (@mu_fiber_mass_eq_set (fun z : Q => - z) (x :: l) Hne).
  intros a b Hab. exact (QeqT_to_Qeq (dtb_ext_Qopp a b (QeqT_of_Qeq Hab))).
Defined.

(* Collide append convolution at the double-cons instance. *)
Theorem dtb_collide_app_eq_cons_cons : forall (a1 : Q) (t1 : list Q)
    (a2 : Q) (t2 : list Q),
  QeqT (collide ((a1 :: t1) ++ (a2 :: t2)))
    ((qn (length (a1 :: t1)) / qn (length (a1 :: t1) + length (a2 :: t2))%nat)
      * (qn (length (a1 :: t1)) / qn (length (a1 :: t1) + length (a2 :: t2))%nat)
      * collide (a1 :: t1)
    + (qn (length (a2 :: t2)) / qn (length (a1 :: t1) + length (a2 :: t2))%nat)
      * (qn (length (a2 :: t2)) / qn (length (a1 :: t1) + length (a2 :: t2))%nat)
      * collide (a2 :: t2)
    + (qn (nsum (fun x => freq_q x (a2 :: t2)) (a1 :: t1))
       + qn (nsum (fun x => freq_q x (a1 :: t1)) (a2 :: t2)))
      / (qn (length (a1 :: t1) + length (a2 :: t2))%nat
         * qn (length (a1 :: t1) + length (a2 :: t2))%nat))%Q.
Proof.
  intros a1 t1 a2 t2.
  assert (H1 : (0 < length (a1 :: t1))%nat) by (cbn [length]; lia).
  assert (H2 : (0 < length (a2 :: t2))%nat) by (cbn [length]; lia).
  exact (@collide_app_eq_set (a1 :: t1) (a2 :: t2) H1 H2).
Defined.

(* H_freq append convolution at the double-cons instance. *)
Theorem dtb_H_freq_app_eq_cons_cons : forall (a1 : Q) (t1 : list Q)
    (a2 : Q) (t2 : list Q),
  QeqT (H_freq ((a1 :: t1) ++ (a2 :: t2)))
    ((qn (length (a1 :: t1)) / qn (length (a1 :: t1) + length (a2 :: t2))%nat)
      * (qn (length (a1 :: t1)) / qn (length (a1 :: t1) + length (a2 :: t2))%nat)
      * H_freq (a1 :: t1)
    + (qn (length (a2 :: t2)) / qn (length (a1 :: t1) + length (a2 :: t2))%nat)
      * (qn (length (a2 :: t2)) / qn (length (a1 :: t1) + length (a2 :: t2))%nat)
      * H_freq (a2 :: t2)
    + 2 * (qn (length (a1 :: t1)) / qn (length (a1 :: t1) + length (a2 :: t2))%nat)
        * (qn (length (a2 :: t2)) / qn (length (a1 :: t1) + length (a2 :: t2))%nat)
    - (qn (nsum (fun x => freq_q x (a2 :: t2)) (a1 :: t1))
       + qn (nsum (fun x => freq_q x (a1 :: t1)) (a2 :: t2)))
      / (qn (length (a1 :: t1) + length (a2 :: t2))%nat
         * qn (length (a1 :: t1) + length (a2 :: t2))%nat))%Q.
Proof.
  intros a1 t1 a2 t2.
  assert (H1 : (0 < length (a1 :: t1))%nat) by (cbn [length]; lia).
  assert (H2 : (0 < length (a2 :: t2))%nat) by (cbn [length]; lia).
  exact (@H_freq_app_eq_set (a1 :: t1) (a2 :: t2) H1 H2).
Defined.

(* ============================================================ *)
(* Section 3: PA_DTPT_Bridge_Dep instance supplies                  *)
(* ============================================================ *)

(* Coverage certificate at the cons instance: the three host guards (the   *)
(* Qmem bounded guard, SortedQ, NeT) are assembled from tail-side data     *)
(* obligations. *)
Theorem dtb_deprecated_cluster_cons : forall (x : Q) (l : list Q) (B : Q)
    (s k n : nat),
  SortedQ l -> (forall z : Q, Qmem z l -> QleT' x z) ->
  QleT' (Qabs x) B -> (forall z : Q, Qmem z l -> QleT' (Qabs z) B) ->
  ({w : list Q & Id (Pinf (x :: l) s) w} *
  {w : list Q & Id (Pinf_c (x :: l) s) w} *
  ({w : list Q & Id (Pmid (x :: l) s 0%nat) w} *
   S02_CauchyComplete.QeqT (H_adj (Pmid (x :: l) s 0%nat)) (H_adj (x :: l))) *
  {w : list Q & Id (P0 (Pmid (x :: l) s k)) w} *
  QleT' (Hsup (x :: l) n) (Hsup (x :: l) (S n)) *
  QleT' (Hsup (x :: l) n) (((Z.of_nat (length (x :: l)) # 1)%Q * B * 2)%Q) *
  QleT' (Hsup_cyc (x :: l) n) ((3 * (lastq (x :: l) - hd 0 (x :: l)))%Q) *
  (QleT' (H_adj (P0 (x :: l))) (H_adj (Pinf (x :: l) s)) *
  (QleT' (H_adj (P0 (x :: l))) (H_adj (rotc k (x :: l))) *
  QleT' (H_adj (P0 (x :: l))) (H_adj (Pinf_c (x :: l) s)))) *
  ({v : nat & Id (phase_side (x :: l) s) v} *
   QleT' (H_adj (P0 (x :: l))) (H_adj (rotc s (x :: l)))))%type.
Proof.
  intros x l B s k n HSort HHead Hx Hl.
  apply (deprecated_cluster_fully_covered (x :: l) s k n B).
  - exact (dtb_in_bound_cons x l B Hx Hl).
  - apply sortQ_cons; [ exact HSort | ].
    rewrite Forall_forall. intros z Hz0.
    apply QleT'_to_Qle. apply HHead. apply xq_In_Qmem. exact Hz0.
  - exact (dtb_neT_cons x l).
Defined.

(* Coverage certificate at the closed single-point instance: every guard   *)
(* is discharged in the proof body, leaving zero data premises. *)
Theorem dtb_deprecated_cluster_single : forall (y : Q) (s k n : nat),
  ({w : list Q & Id (Pinf (y :: nil) s) w} *
  {w : list Q & Id (Pinf_c (y :: nil) s) w} *
  ({w : list Q & Id (Pmid (y :: nil) s 0%nat) w} *
   S02_CauchyComplete.QeqT (H_adj (Pmid (y :: nil) s 0%nat)) (H_adj (y :: nil))) *
  {w : list Q & Id (P0 (Pmid (y :: nil) s k)) w} *
  QleT' (Hsup (y :: nil) n) (Hsup (y :: nil) (S n)) *
  QleT' (Hsup (y :: nil) n)
    (((Z.of_nat (length (y :: nil)) # 1)%Q * Qabs y * 2)%Q) *
  QleT' (Hsup_cyc (y :: nil) n) ((3 * (lastq (y :: nil) - hd 0 (y :: nil)))%Q) *
  (QleT' (H_adj (P0 (y :: nil))) (H_adj (Pinf (y :: nil) s)) *
  (QleT' (H_adj (P0 (y :: nil))) (H_adj (rotc k (y :: nil))) *
  QleT' (H_adj (P0 (y :: nil))) (H_adj (Pinf_c (y :: nil) s)))) *
  ({v : nat & Id (phase_side (y :: nil) s) v} *
   QleT' (H_adj (P0 (y :: nil))) (H_adj (rotc s (y :: nil)))))%type.
Proof.
  intros y s k n.
  apply (deprecated_cluster_fully_covered (y :: nil) s k n (Qabs y)).
  - intros z Hz.
    destruct (fst (Qmem_cons z y nil) Hz) as [He | Ht].
    + apply (dtb_Qle_bool_extb (Qabs z) (Qabs y) (Qabs y)).
      * exact (dtb_Qabs_extb z y He).
      * exact (Qle_to_QleT' (Qabs y) (Qabs y) (Qle_refl (Qabs y))).
    + unfold Qmem in Ht.
      pose proof (id_eq_SI bool
        (existsb (fun y0 : Q => Qeq_bool z y0) []) true Ht) as Hf.
      simpl in Hf. discriminate Hf.
  - apply sortQ_cons; [ apply sortQ_nil | apply Forall_nil ].
  - exact (dtb_neT_cons y nil).
Defined.

(* ============================================================ *)
(* Section 4: assumption audit (one line per theorem)               *)
(* ============================================================ *)

Print Assumptions dtb_Qabs_extb.
Print Assumptions dtb_Qle_bool_extb.
Print Assumptions dtb_len_pos_cons.
Print Assumptions dtb_cons_NeT.
Print Assumptions dtb_ext_Qopp.
Print Assumptions dtb_in_fiber_InT.
Print Assumptions dtb_QleT_of_bool_id.
Print Assumptions dtb_trLevel_geq_Lv0_true.
Print Assumptions dtb_trLevel_geq_of_audit.
Print Assumptions dtb_in_bound_cons.
Print Assumptions dtb_C_gen_rev.
Print Assumptions dtb_H_freq_perm_rev.
Print Assumptions dtb_freq_perm_rev.
Print Assumptions dtb_H_chain_cons.
Print Assumptions dtb_mu_total_mass_cons.
Print Assumptions dtb_collide_lower_cons.
Print Assumptions dtb_H_max_q_anti_bool.
Print Assumptions dtb_H_freq_dpi_opp.
Print Assumptions dtb_H_freq_map_twice_opp.
Print Assumptions dtb_H_freq_map_chain_opp.
Print Assumptions dtb_H_min_q_anti_bool.
Print Assumptions dtb_mu_fiber_mass_lb_cons.
Print Assumptions dtb_mu_fiber_pos_of.
Print Assumptions dtb_QeqT_of_nat_refl.
Print Assumptions dtb_mu_fiber_mass_eq_cons_opp.
Print Assumptions dtb_collide_app_eq_cons_cons.
Print Assumptions dtb_H_freq_app_eq_cons_cons.
Print Assumptions dtb_deprecated_cluster_cons.
Print Assumptions dtb_deprecated_cluster_single.

(* ============================================================ *)
(* Section 5: extraction-face value declarations, then self-check.   *)
(*    The three guarded routes below are declared on the extraction  *)
(*    face at their true values: the two sub-list witnesses are the  *)
(*    unit value wherever their NatLe guards hold (which is exactly  *)
(*    their guard face), and the last-element membership route is    *)
(*    its direct recursive implementation over the InT               *)
(*    constructors.  The self-check block covers the value faces     *)
(*    that are standalone-clean; dtb_deprecated_cluster_single is    *)
(*    verified through the probe's modular extraction instead.       *)
(* ============================================================ *)

Extract Inlined Constant dtb_neT_cons => "()".
Extract Constant skipn_neT => "fun _ _ _ -> ()".
Extract Constant firstn_neT => "fun _ _ _ _ -> ()".
Extract Constant inT_lastq =>
  "(let rec f l _ = match l with Coq_nil -> assert false | Coq_cons (a, rest) -> (match rest with Coq_nil -> InT_here Coq_nil | Coq_cons (_, _) -> InT_next (a, rest, f rest ()) in f)".

Set Extraction Output Directory ".".
Extraction "abl_dtb_bridge_ext.ml"
  dtb_len_pos_cons dtb_cons_NeT dtb_ext_Qopp dtb_QleT_of_bool_id
  dtb_H_chain_cons dtb_mu_total_mass_cons dtb_collide_lower_cons
  dtb_H_freq_dpi_opp dtb_mu_fiber_pos_of dtb_QeqT_of_nat_refl.
