(* ========================================================================= *)
(* Module   : abl_ln2_integmachine_bridge                                   *)
(* Mission. Connect the endpoint-functional machine lw2_exp_L (the         *)
(*            truncated-antiderivative table of f with rational scalar E   *)
(*            for e^{-X}) to the ln2 weight chain. Part 1: fuel            *)
(*            normalization at K := length f -- every machine law a        *)
(*            premise-free QeqT statement. Part 2: the (1+t)*t^k/2^(k+1)   *)
(*            weight-core polynomial run through the machine -- bilinear   *)
(*            limb split, anchors 1/4 and -5/16, pairing anchors           *)
(*            co-locating w(n,k) (3/4, 7/16) with machine gaps 1/2, 3/4.   *)
(* Dependencies. LW0QPoly, LW2Hermite (lw2_len_*, lw2_qsum0),              *)
(*            LW2IntegMachine (lw2_exp_L family), abl_ln2_sharp_weight     *)
(*            (lnw_wterm, lnw_anchor_w00/w22); S01_BaseRing,               *)
(*            S02_CauchyComplete (QeqT bridge), S03_QExp; Stdlib           *)
(*            QArith/List/Arith/ListNotations.                             *)
(* References. Hermite 1873 (endpoint convergence, C. R. Acad. Sci. 77),   *)
(*            in-table algebraization; Beukers 1979 ln2 sharp-weight.      *)
(* Constructivity. Statement faces are Set-carried throughout: equality    *)
(*            via QeqT (boolean identity over Qcompare), conjunction via   *)
(*            the Set-level product And; zero Prop statements, premises,   *)
(*            axioms, classical logic, admits. Prop reasoning stays        *)
(*            inside proof bodies; no pure-Prop bridge survives on a       *)
(*            statement face, hence no Qed anywhere: every item ends       *)
(*            Defined; vm_compute confined to the numeric pins; the        *)
(*            extraction face carries only concrete carrier Definitions.   *)
(* Build. rocq c -native-compiler no -q -Q <live root> ""                   *)
(*            abl_ln2_integmachine_bridge.v (single shot, this file's       *)
(*            directory as workdir, dependency root on the -Q path).        *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith Lists.List Arith.Arith.
Import ListNotations.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp.
Require Import LW0QPoly LW2Hermite LW2IntegMachine.
Require Import abl_ln2_sharp_weight.

Open Scope nat_scope.

(* ================================================================== *)
(* Section A. Fuel normalization: the endpoint-functional machine at   *)
(*            the canonical table depth K := length f.  Every upstream *)
(*            premise (length f <= K) is discharged on the spot, so    *)
(*            all statements below carry zero premises.                *)
(* ================================================================== *)

(* Canonical-fuel endpoint functional: the machine value is independent *)
(* of any table depth K >= length f (lw2_exp_L_fuel), so length f is a   *)
(* canonical representative and no machine value is lost.                *)
Definition lni2_exp_L (E : Q) (f : QPoly) (X : Q) : Q :=
  lw2_exp_L E (length f) f X.

(* Nil base case: the machine integrates the zero polynomial to zero. *)
Lemma lni2_exp_L_nil_T : forall (E : Q) (X : Q),
  QeqT (lni2_exp_L E nil X) 0%Q.
Proof.
  intros E X. unfold lni2_exp_L. apply lw2_exp_L_nil.
Defined.

(* One integration-by-parts step: L f = f(0) - E*f(X) + L f', zero      *)
(* premises.  The upstream premise (length f <= K) is taken at           *)
(* K := length f; the f' limb is re-fueled from length f to its own      *)
(* table depth through the deriv-length bound read out of NatLe.         *)
Lemma lni2_exp_L_parts_T : forall (E : Q) (f : QPoly) (X : Q),
  QeqT (lni2_exp_L E f X)
    ((qpoly_eval f 0%Q - E * qpoly_eval f X
      + lni2_exp_L E (qpoly_deriv f) X)%Q).
Proof.
  intros E f X. apply qeq_imp_qeqT. unfold lni2_exp_L.
  rewrite (qeqT_imp_qeq _ _
    (lw2_exp_int_parts E (length f) f X (le_n (length f)))).
  rewrite <- (qeqT_imp_qeq _ _
    (lw2_exp_L_fuel E (length f) (qpoly_deriv f) X
       (NatLe_drop _ _ (lw2_len_deriv f)))).
  reflexivity.
Defined.

(* Bilinearity, additive limb: the machine is additive over polynomial  *)
(* addition.  The table depth is taken as the common fuel               *)
(* max(length u, length v), then each limb is re-fueled back.            *)
Lemma lni2_exp_L_add_T : forall (E : Q) (u v : QPoly) (X : Q),
  QeqT (lni2_exp_L E (qpoly_add u v) X)
       ((lni2_exp_L E u X + lni2_exp_L E v X)%Q).
Proof.
  intros E u v X. apply qeq_imp_qeqT. unfold lni2_exp_L.
  rewrite (id_eq_SI nat _ _ (lw2_len_add_max u v)).
  rewrite (qeqT_imp_qeq _ _
    (lw2_exp_L_add E (Nat.max (length u) (length v)) u v X)).
  rewrite (qeqT_imp_qeq _ _
    (lw2_exp_L_fuel E (Nat.max (length u) (length v)) u X
       (Nat.le_max_l (length u) (length v)))).
  rewrite (qeqT_imp_qeq _ _
    (lw2_exp_L_fuel E (Nat.max (length u) (length v)) v X
       (Nat.le_max_r (length u) (length v)))).
  reflexivity.
Defined.

(* Bilinearity, homogeneous limb: the machine is Q-linear in scalars. *)
Lemma lni2_exp_L_scalar_T : forall (E : Q) (c : Q) (f : QPoly) (X : Q),
  QeqT (lni2_exp_L E (qpoly_scalar c f) X) ((c * lni2_exp_L E f X)%Q).
Proof.
  intros E c f X. apply qeq_imp_qeqT. unfold lni2_exp_L.
  rewrite (id_eq_SI nat _ _ (lw2_len_scalar c f)).
  rewrite (qeqT_imp_qeq _ _ (lw2_exp_L_scalar E (length f) c f X)).
  reflexivity.
Defined.

(* Closed form: the machine value equals the endpoint derivative-table  *)
(* combination sum_{k<length f} f^(k)(0) - E * sum_{k<length f} f^(k)(X). *)
(* Infinity enters only through the explicit rational scalar E; there is *)
(* no limit construction anywhere.                                       *)
Lemma lni2_exp_L_closed_T : forall (E : Q) (f : QPoly) (X : Q),
  QeqT (lni2_exp_L E f X)
    ((lw2_qsum0 (fun k : nat => qpoly_eval (qpoly_deriv_iter k f) 0%Q)
                (length f)
      - E * lw2_qsum0 (fun k : nat => qpoly_eval (qpoly_deriv_iter k f) X)
                (length f))%Q).
Proof.
  intros E f X. exact (lw2_exp_L_closed_form E (length f) f X).
Defined.

(* ================================================================== *)
(* Section B. Weight-core registration: the machine applied to the     *)
(*            (1+t)*t^k/2^(k+1) core polynomial of the ln2 chain.      *)
(* ================================================================== *)

(* Monomial t^k as a coefficient list, lowest degree first: eval        *)
(* (a :: p) x = a + x * eval p x.                                       *)
Fixpoint lni2_mono (k : nat) : QPoly :=
  match k with
  | Datatypes.O => (1 # 1)%Q :: nil
  | Datatypes.S k' => (0 # 1)%Q :: lni2_mono k'
  end.

(* The weight-core polynomial (1+t)*t^k/2^(k+1), the integrand data of   *)
(* the ln2 core reading; the machine face below consumes the very same   *)
(* data object.                                                          *)
Definition lni2_lnw_wpoly (k : nat) : QPoly :=
  qpoly_scalar ((1 # 1)%Q / q_pow (2 # 1)%Q (Datatypes.S k))
    (qpoly_add (lni2_mono k) (lni2_mono (Datatypes.S k))).

(* Structural limb: the machine value on the weight-core polynomial     *)
(* splits along the (1+t) factor, by the scalar and additive limbs of   *)
(* Section A.  E := 1/2 is the explicit scalar weight slot (the         *)
(* geometric 2-power kernel's standard bracket, an upper stand-in for   *)
(* e^{-1} < 1/2); the machine face claims no integral reading.           *)
Lemma lni2_lnwpoly_limbs : forall (E : Q) (k : nat) (X : Q),
  QeqT (lni2_exp_L E (lni2_lnw_wpoly k) X)
    ((((1 # 1)%Q / q_pow (2 # 1)%Q (Datatypes.S k))
        * lni2_exp_L E (lni2_mono k) X
      + ((1 # 1)%Q / q_pow (2 # 1)%Q (Datatypes.S k))
        * lni2_exp_L E (lni2_mono (Datatypes.S k)) X)%Q).
Proof.
  intros E k X. apply qeq_imp_qeqT. unfold lni2_lnw_wpoly.
  pose proof (qeqT_imp_qeq _ _
    (lni2_exp_L_scalar_T E ((1 # 1)%Q / q_pow (2 # 1)%Q (Datatypes.S k))
       (qpoly_add (lni2_mono k) (lni2_mono (Datatypes.S k))) X)) as Hs.
  pose proof (qeqT_imp_qeq _ _
    (lni2_exp_L_add_T E (lni2_mono k) (lni2_mono (Datatypes.S k)) X)) as Ha.
  rewrite Hs. rewrite Ha. ring.
Defined.

(* Concrete machine carriers at the two anchor core data, for the       *)
(* extraction face: fully concrete Q-valued definitions.                 *)
Definition lni2_carrier_w00 : Q :=
  lni2_exp_L (1 # 2)%Q (lni2_lnw_wpoly 0) 1%Q.
Definition lni2_carrier_w22 : Q :=
  lni2_exp_L (1 # 2)%Q (lni2_lnw_wpoly 2) 1%Q.

(* Numeric machine anchor at k=0, core (1+t)/2: eps(0) = 1, eps(1) =    *)
(* 3/2, E = 1/2, hence 1 - 3/4 = 1/4 (vm_compute is the whole proof).   *)
Theorem lni2_anchor_machine_w00 : QeqT lni2_carrier_w00 (1 # 4)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* Numeric machine anchor at k=2, core (1+t)*t^2/8: eps(0) = 1,         *)
(* eps(1) = 21/8, E = 1/2, hence 1 - 21/16 = -5/16.  The negative       *)
(* value is a genuine fact of the endpoint combination, not a           *)
(* re-encoding of any integral reading.                                  *)
Theorem lni2_anchor_machine_w22 : QeqT lni2_carrier_w22 ((-5) # 16)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* Machine-to-integral gaps at the same core data: w(0,0) = 3/4 against *)
(* the machine 1/4, and w(2,2) = 7/16 against the machine -5/16.  The   *)
(* two algebraizations coexist with distinct closed values.              *)
Definition lni2_gap_w00 : Q := (lnw_wterm 0 0 - lni2_carrier_w00)%Q.
Definition lni2_gap_w22 : Q := (lnw_wterm 2 2 - lni2_carrier_w22)%Q.

(* Pairing anchor at k=0 (Set-level conjunction): the weight face       *)
(* 3/4 and the machine gap 1/2 on one core data.                         *)
Theorem lni2_pair_w00 :
  And (QeqT (lnw_wterm 0 0) (3 # 4)%Q) (QeqT lni2_gap_w00 (1 # 2)%Q).
Proof.
  split.
  - apply lnw_anchor_w00.
  - apply qeq_imp_qeqT. vm_compute. reflexivity.
Defined.

(* Pairing anchor at k=2 (Set-level conjunction): the weight face       *)
(* 7/16 and the machine gap 3/4 on one core data.                        *)
Theorem lni2_pair_w22 :
  And (QeqT (lnw_wterm 2 2) (7 # 16)%Q) (QeqT lni2_gap_w22 (3 # 4)%Q).
Proof.
  split.
  - apply lnw_anchor_w22.
  - apply qeq_imp_qeqT. vm_compute. reflexivity.
Defined.

(* ================================================================== *)
(* Section C. Assumption audit: one line per theorem of this piece.    *)
(* ================================================================== *)

Print Assumptions lni2_exp_L_nil_T.
Print Assumptions lni2_exp_L_parts_T.
Print Assumptions lni2_exp_L_add_T.
Print Assumptions lni2_exp_L_scalar_T.
Print Assumptions lni2_exp_L_closed_T.
Print Assumptions lni2_lnwpoly_limbs.
Print Assumptions lni2_anchor_machine_w00.
Print Assumptions lni2_anchor_machine_w22.
Print Assumptions lni2_pair_w00.
Print Assumptions lni2_pair_w22.

(* ================================================================== *)
(* Section D. Extraction face: concrete Q-valued carriers only.  The   *)
(*            generic lemmas of Sections A/B stay off extraction.      *)
(* ================================================================== *)

From Stdlib Require Import Extraction.
Separate Extraction lni2_carrier_w00 lni2_carrier_w22
  lni2_gap_w00 lni2_gap_w22.
