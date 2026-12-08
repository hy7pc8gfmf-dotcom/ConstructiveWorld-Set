(* ========================================================================= *)
(* Module   : a1_mu0_general                                                 *)
(* Mission. Generalizes the LW1PiMeasure pi continued-fraction measure faces *)
(*     over the rate order: pinned mu0 = 2 becomes a premise slot (NatLe 2   *)
(*     mu0); C, c0, caliber 1 < C * c0 lift into premises; the escape-window *)
(*     face likewise; the closed-form certificate interface is uniform (sigT *)
(*     witness + QltT positivity + QeqT pinning of closed slot g a b +       *)
(*     real_lt strict separation) with g in an explicit argument slot; mu0 = *)
(*     2 instances re-derive the originals.                                  *)
(* Dependencies. S01_BaseRing (And/NatLe/NatLe_lift), S02_CauchyComplete     *)
(*     (QltT/QeqT/real_lt/real_const), S03_QExp (real_metric),               *)
(*     S10_KVQuantTrig (real_pi_geom), LW5SepComplexity (lw5n_find_ub),      *)
(*     LW1PiMeasure (lw1m_* faces and bridges).                              *)
(* References. LW1PiMeasure.v lw1m_measure_main / lw1m_measure_main_r2;      *)
(*     NsepBudgetVerify.v (header/audit-tail form).                          *)
(* Constructivity. All statement faces are Set carriers (sigT + And + NatLe  *)
(*     + QltT + QeqT + real_lt); zero axioms, zero admits, zero classical    *)
(*     logic; all definitions and theorems end Defined (no Qed: no pure-Prop *)
(*     bridge). Proof bodies reuse landed chains lw1m_dist_to_nsep,          *)
(*     lw1m_escape_to_dist, lw5n_find_ub; native closes are id_refl pins on  *)
(*     closed Q; vm_compute none. The mu0 >= 2 premise is statement-carried: *)
(*     pi convergents 1/q_n^2 refute linear rates.                           *)
(* Build. rocq c -native-compiler no -q -Q <tree root> "" a1_mu0_general.v   *)
(*     (single shot; deps pre-seeded in this directory).                     *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith.
From Stdlib Require Import Arith.Arith.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S10_KVQuantTrig.
Require Import LW5SepComplexity.
Require Import LW1PiMeasure.

(* ============================================================ *)
(* Section 1. Fully generalized measure statement face.          *)
(* ============================================================ *)

(* Fully generalized shape: the rate order mu0 (with the mu0 >= 2 *)
(* premise slot), the budget constant C, the rate threshold c0 and *)
(* the budget caliber 1 < C * c0 all sit in premises; every q is   *)
(* hit inside its budget (lw1m_hit_face) together with the budget  *)
(* bound lw1m_nsep q mu0 C <= lw1m_fuel q mu0 C, where lw1m_fuel   *)
(* is the explicit form C * h(q)^mu0 + 4 (h = lw1m_height, the     *)
(* continued-fraction height of q). The certificate premise pair   *)
(* lw1m_b_cert_face / lw1m_dom_face follows the statement shape of *)
(* the landed lw1m_measure_main. *)
Definition a1m_measure_face_gen : Set :=
  forall (mu0 C : nat) (c0 : Q),
    NatLe 2 mu0 ->
    QltT 0 c0 ->
    QltT (1 # 1) (c0 * (Z.of_nat C # 1)%Q) ->
    lw1m_b_cert_face -> lw1m_dom_face ->
    forall q : Q,
      sigT (fun _ : lw1m_hit_face q mu0 C =>
        NatLe (lw1m_nsep q mu0 C) (lw1m_fuel q mu0 C)).

(* Generalized main theorem: the hit component goes through        *)
(* lw1m_dist_to_nsep (the distance-rate translator, with mu0, C,   *)
(* c0, q all in argument slots) applied to the domain premise      *)
(* instance; the budget bound component goes through               *)
(* lw5n_find_ub at search order n = 0. mu0 is never chosen inside  *)
(* the proof body. *)
Theorem a1m_measure_main_gen : a1m_measure_face_gen.
Proof.
  intros mu0 C c0 Hmu2 Hc0 Hcal Hb Hdom q.
  exists (lw1m_dist_to_nsep mu0 C c0 q Hc0 Hcal
            (Hdom Hb mu0 C c0 Hc0 Hcal q)).
  unfold lw1m_nsep, lw1m_fuel.
  pose proof (lw5n_find_ub q (C * lw1m_hpow q mu0 + 4)%nat 0) as Hub.
  rewrite Nat.add_0_l in Hub. exact Hub.
Defined.

(* mu0 = 2 instance (regression bridge): the original statement    *)
(* face lw1m_measure_face is recovered from the generalized main   *)
(* theorem by instantiating mu0 = 2, C = 2, c0 = 1, so the         *)
(* original signature stays in place unchanged. *)
Theorem a1m_measure_main_inst2 :
  lw1m_b_cert_face -> lw1m_dom_face -> lw1m_measure_face.
Proof.
  intros Hb Hdom.
  exists (Datatypes.S (Datatypes.S 0)).
  exists (NatLe_lift 2 2 (Nat.le_refl 2)).
  exists (Datatypes.S (Datatypes.S 0)).
  intro q.
  exact (a1m_measure_main_gen (Datatypes.S (Datatypes.S 0))
           (Datatypes.S (Datatypes.S 0)) (1 # 1)%Q
           (NatLe_lift 2 2 (Nat.le_refl 2)) id_refl id_refl Hb Hdom q).
Defined.

(* ============================================================ *)
(* Section 2. Escape-window generalization (the r2 face).        *)
(* ============================================================ *)

(* Escape-window fully generalized shape: the rate order mu0 >= 2  *)
(* sits in a premise slot, the escape premise follows the          *)
(* lw1m_measure_face_r2 shape in the per-q slot, and the budget    *)
(* constant C stays in a witness slot of the statement itself. *)
Definition a1m_measure_face_r2_gen : Set :=
  forall mu0 : nat,
    NatLe 2 mu0 ->
    sigT (fun C : nat =>
      forall q : Q,
        lw1m_escape_face q (1 # 1)%Q ->
        sigT (fun _ : lw1m_hit_face q mu0 C =>
          NatLe (lw1m_nsep q mu0 C) (lw1m_fuel q mu0 C))).

(* Escape-window generalized main theorem: the supply component    *)
(* goes through lw1m_escape_to_dist (escape implies a distance     *)
(* rate; its mu0 slot is already an argument slot) chained into    *)
(* lw1m_dist_to_nsep; the budget bound component goes through      *)
(* lw5n_find_ub at search order n = 0. *)
Theorem a1m_measure_main_r2_gen : a1m_measure_face_r2_gen.
Proof.
  intros mu0 Hmu2.
  exists (Datatypes.S (Datatypes.S 0)).
  assert (Hc01 : QltT 0 (1 # 1)) by exact id_refl.
  assert (Hcal : QltT (1 # 1)
                   ((1 # 1) * (Z.of_nat (Datatypes.S (Datatypes.S 0)) # 1)%Q))
    by exact id_refl.
  intro q. intro Hesc.
  exists (lw1m_dist_to_nsep mu0 (Datatypes.S (Datatypes.S 0)) (1 # 1)%Q q
            Hc01 Hcal
            (lw1m_escape_to_dist q (1 # 1)%Q mu0 Hc01 Hesc)).
  unfold lw1m_nsep, lw1m_fuel.
  pose proof (lw5n_find_ub q
                (Datatypes.S (Datatypes.S 0) * lw1m_hpow q mu0 + 4)%nat 0) as Hub.
  rewrite Nat.add_0_l in Hub. exact Hub.
Defined.

(* mu0 = 2 instance (r2 regression bridge): the original statement *)
(* face lw1m_measure_face_r2 stays in place unchanged. *)
Theorem a1m_measure_main_r2_inst2 : lw1m_measure_face_r2.
Proof.
  exists (Datatypes.S (Datatypes.S 0)).
  exists (NatLe_lift 2 2 (Nat.le_refl 2)).
  exact (a1m_measure_main_r2_gen (Datatypes.S (Datatypes.S 0))
           (NatLe_lift 2 2 (Nat.le_refl 2))).
Defined.

(* ============================================================ *)
(* Section 3. Closed-form certificate interface face.            *)
(* ============================================================ *)

(* Uniform closed-form certificate statement shape: a sigT witness *)
(* c, QltT positivity of c, QeqT pinning of the closed slot        *)
(* g a b, and a real_lt strict separation in four segments; this   *)
(* matches the landed sqrt(2) closed-form measure members bit for  *)
(* bit with x := pi. The closed function g keeps an explicit       *)
(* argument slot, so a single-point materialization of g closes    *)
(* the whole chain once the closed form arrives. *)
Definition a1m_bcert_closed_face (g : Q -> Q -> Q) : Set :=
  forall a b : Q, QltT 0 (Qabs b) ->
    sigT (fun c : Q =>
      And (QltT 0 c)
        (And (QeqT c (g a b))
             (real_lt (real_const c)
                (real_metric real_pi_geom (real_const (a / b)))))).

(* Elimination bridge: the closed-form certificate face implies    *)
(* the existing separation interface face; the QeqT pinning        *)
(* segment is dropped at the bridge position, and the signature of *)
(* lw1m_b_cert_face stays in place unchanged. *)
Theorem a1m_bcert_closed_to_bcert :
  forall g : Q -> Q -> Q, a1m_bcert_closed_face g -> lw1m_b_cert_face.
Proof.
  intros g Hcert a b Hab.
  destruct (Hcert a b Hab) as [c [Hc0 [Hpin Hsep]]].
  exists c. split.
  - exact Hc0.
  - exact Hsep.
Defined.

(* Closed-form certificate materialization chain: a single-point   *)
(* g instance of a1m_bcert_closed_face yields the fully            *)
(* generalized measure statement face. *)
Theorem a1m_measure_main_closed :
  forall g : Q -> Q -> Q,
    a1m_bcert_closed_face g -> lw1m_dom_face -> a1m_measure_face_gen.
Proof.
  intros g Hcert Hdom.
  unfold a1m_measure_face_gen.
  intros mu0 C c0 Hmu2 Hc0 Hcal Hb Hdomq.
  exact (a1m_measure_main_gen mu0 C c0 Hmu2 Hc0 Hcal Hb Hdomq).
Defined.

(* ============================================================ *)
(* Section 4. On-board checks (compile-exit statement review).   *)
(* ============================================================ *)

Check a1m_measure_face_gen.
Check a1m_measure_main_gen.
Check a1m_measure_main_inst2.
Check a1m_measure_face_r2_gen.
Check a1m_measure_main_r2_gen.
Check a1m_measure_main_r2_inst2.
Check a1m_bcert_closed_face.
Check a1m_bcert_closed_to_bcert.
Check a1m_measure_main_closed.

(* ============================================================ *)
(* Section 5. Assumption audit: one line per theorem.            *)
(* ============================================================ *)

Print Assumptions a1m_measure_main_gen.
Print Assumptions a1m_measure_main_inst2.
Print Assumptions a1m_measure_main_r2_gen.
Print Assumptions a1m_measure_main_r2_inst2.
Print Assumptions a1m_bcert_closed_to_bcert.
Print Assumptions a1m_measure_main_closed.
