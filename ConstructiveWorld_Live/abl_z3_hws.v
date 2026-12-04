(* ========================================================================= *)
(* Module   : abl_z3_hws                                                     *)
(* Mission. Set-carried counterpart of the zeta(3) telescoping-step piece.   *)
(*   Three payloads.  (1) Independent resolution of the partial-fraction     *)
(*   step 1 - 1/(J'+2) = (1 - 1/(J'+1)) + 1/((J'+1)(J'+2)) at the Q layer in *)
(*   QeqT face, and its instance Wsum (S J') = Wsum J' + W J' on the         *)
(*   telescoping weight 1/((j+1)(j+2)); this re-proves, without reusing it,  *)
(*   the step that abl_z3_tail carries internally (an independent            *)
(*   cross-check).  (2) The two-premise closed form Isum(S m, M) <=          *)
(*   (1/4)(1/40)^m for every upper limit M, from 5 <= m and the pointwise    *)
(*   cap certificate Hpw (binding the library form zb3_ib_sep3_closed).      *)
(*   (3) The peak object h(n,j) = term(n,j)*(j+1)(j+2) and its step identity *)
(*   h(n,S j)*(S j)*((S j)*D^3) = h(n,j)*E^4*(j+3), D = n+S j+n+1, E = n+S j; *)
(*   plus two numeric pins.                                                  *)
(* Dependencies. S02_CauchyComplete (QeqT/QleT' faces, qeq_imp_qeqT,         *)
(*   qeqT_imp_qeq), S03_QExp (q_pow), abl_z3_itg_carrier (zb3_term,          *)
(*   zb3_Isum), abl_z3_tail (zb3_ia_W, zb3_ia_Wsum, zb3_term_ratio,          *)
(*   zb3_ib_sep3_closed); Stdlib QArith/ZArith/Arith/Qfield/Lia/Setoid.      *)
(* References. F. Beukers, A note on the irrationality of zeta(2) and        *)
(*   zeta(3), Bull. London Math. Soc. 11 (1979).                             *)
(* Constructivity. Statement faces are Set-carried throughout: equalities    *)
(*   as QeqT, order as QleT'; no sigT embedding; zero axioms, zero admits.   *)
(*   Propositional Qeq/Qlt appear only inside proof bodies.  Every statement *)
(*   lemma closes with Defined; no Qed is used, so no Prop-bridge exception  *)
(*   needs declaring.  vm_compute is confined to the two numeric pins;       *)
(*   [field] side conditions discharge from strict positivity via            *)
(*   Qlt_not_eq (stdlib).                                                    *)
(* Build.    rocq c -native-compiler no -q -Q <development root> ""          *)
(*   abl_z3_hws.v (Rocq 9.3), single shot, same .vo chain.                   *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith ZArith.ZArith Arith.Arith Lia.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import Setoid.
Require Import S02_CauchyComplete S03_QExp.
Require Import abl_z3_itg_carrier.
Require Import abl_z3_tail.

Open Scope Q_scope.

(* ============================================================ *)
(* Sec 1.  The partial-fraction step of the telescoping weight,  *)
(* resolved independently at the Q layer in QeqT face.           *)
(* ============================================================ *)

(* General step with a nat argument: writing a := Z.of_nat j, this is
   1 - 1/(a+2) = (1 - 1/(a+1)) + 1/((a+1)(a+2)).  The nonzero side
   conditions of [field] come from strict positivity (the rational
   images of j+1 and of j+2 are positive), discharged by Qlt_not_eq
   after flipping the equality with Qeq_sym. *)
Lemma zb3_ws_q_step_gen : forall j : nat,
  QeqT (1 - 1 / (Z.of_nat (Datatypes.S (Datatypes.S j)) # 1))
       ((1 - 1 / (Z.of_nat (Datatypes.S j) # 1))
        + 1 / ((Z.of_nat (Datatypes.S j) # 1)
               * (Z.of_nat (j + 2) # 1))).
Proof.
  intro j. apply qeq_imp_qeqT.
  replace (Z.of_nat (Datatypes.S (Datatypes.S j)))
    with ((Z.of_nat j + 1 + 1)%Z) by lia.
  replace (Z.of_nat (Datatypes.S j))
    with ((Z.of_nat j + 1)%Z) by lia.
  replace (Z.of_nat (j + 2)) with ((Z.of_nat j + 1 + 1)%Z) by lia.
  assert (HA : (0 < (Z.of_nat j + 1) # 1)%Q)
    by (unfold Qlt; cbn [Qnum Qden]; lia).
  assert (HB : (0 < (Z.of_nat j + 1 + 1) # 1)%Q)
    by (unfold Qlt; cbn [Qnum Qden]; lia).
  assert (HAne : ~ ((Z.of_nat j + 1) # 1 == 0)%Q).
  { intro Hz0. exact (Qlt_not_eq 0 ((Z.of_nat j + 1) # 1) HA
                       (Qeq_sym _ _ Hz0)). }
  assert (HBne : ~ ((Z.of_nat j + 1 + 1) # 1 == 0)%Q).
  { intro Hz0. exact (Qlt_not_eq 0 ((Z.of_nat j + 1 + 1) # 1) HB
                       (Qeq_sym _ _ Hz0)). }
  assert (HAB : (((Z.of_nat j + 1) # 1) + (1 # 1)
                 == ((Z.of_nat j + 1 + 1) # 1))%Q)
    by apply Qinv_plus_distr.
  rewrite <- HAB.
  assert (HAp1ne : ~ (((Z.of_nat j + 1) # 1) + (1 # 1) == 0)%Q)
    by (rewrite HAB; exact HBne).
  field. split; [exact HAp1ne | exact HAne].
Defined.

(* Instance on the weight partial sum Wsum J = 1 - 1/(J+1) with
   weight W j = 1/((j+1)(j+2)): telescoping step Wsum (S J') =
   Wsum J' + W J'.  Proved from zb3_ws_q_step_gen alone, so it is an
   independent twin of the step that abl_z3_tail carries internally. *)
Lemma zb3_ia_Wsum_step_indep : forall J' : nat,
  QeqT (zb3_ia_Wsum (Datatypes.S J')) (zb3_ia_Wsum J' + zb3_ia_W J').
Proof.
  intro J'. unfold zb3_ia_Wsum, zb3_ia_W. apply zb3_ws_q_step_gen.
Defined.

(* ============================================================ *)
(* Sec 2.  The two-premise closed form: threshold and pointwise   *)
(* cap in, the full tail bound out, for every upper limit M.      *)
(* ============================================================ *)

(* Binding of the library form zb3_ib_sep3_closed (abl_z3_tail), whose
   shape is already the released two-premise one: the cap premise is
   an explicit QleT' on the window j <= m^2 + 2m and the size premise
   is a decidable nat inequality. *)
Theorem zb3_ib_sep3_two_premise : forall m M : nat, (5 <= m)%nat ->
  (forall j : nat, (j <= m * m + 2 * m)%nat ->
     QleT' (zb3_term (Datatypes.S m) j
            * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1))
           ((1 # 8) * q_pow (1 # 40) m)) ->
  QleT' (zb3_Isum (Datatypes.S m) M) ((1 # 4) * q_pow (1 # 40) m).
Proof.
  intros m M Hm Hpw.
  exact (zb3_ib_sep3_closed m M Hm Hpw).
Defined.

(* ============================================================ *)
(* Sec 3.  The peak object h(n,j) = term(n,j)*(j+1)(j+2) (the     *)
(* left side of the cap window) and its step identity.            *)
(* ============================================================ *)

Definition zb3_ia_h (n j : nat) : Q :=
  zb3_term n j * (Z.of_nat (Datatypes.S j) # 1) * (Z.of_nat (j + 2) # 1).

(* Step identity: h(n,S j)*(S j)*((S j)*D^3) = h(n,j)*E^4*(j+3) with
   D = n+S j+n+1 and E = n+S j.  Rests on the exact ratio law
   zb3_term_ratio (division-free QeqT form); the first leg is a pure
   commutative-monoid rearrangement and the second leg rewrites the
   ratio law and rings. *)
Lemma zb3_ia_h_identity : forall n j : nat,
  QeqT (zb3_ia_h n (Datatypes.S j)
        * (Z.of_nat (Datatypes.S j) # 1)
        * ((Z.of_nat (Datatypes.S j) # 1)
           * ((Z.of_nat (n + Datatypes.S j + n + 1) # 1)
              * ((Z.of_nat (n + Datatypes.S j + n + 1) # 1)
                 * (Z.of_nat (n + Datatypes.S j + n + 1) # 1)))))
       (zb3_ia_h n j
        * ((Z.of_nat (n + Datatypes.S j) # 1)
           * ((Z.of_nat (n + Datatypes.S j) # 1)
              * ((Z.of_nat (n + Datatypes.S j) # 1)
                 * (Z.of_nat (n + Datatypes.S j) # 1))))
        * (Z.of_nat (j + 3) # 1)).
Proof.
  intros n j. apply qeq_imp_qeqT.
  pose proof (qeqT_imp_qeq _ _ (zb3_term_ratio n j)) as Hr.
  unfold zb3_ia_h.
  replace (Z.of_nat (Datatypes.S (Datatypes.S j)))
    with (Z.of_nat (Datatypes.S j + 1)) by lia.
  replace (Z.of_nat (Datatypes.S j + 2))
    with (Z.of_nat (Datatypes.S j + 1 + 1)) by lia.
  replace (Z.of_nat (j + 2)) with (Z.of_nat (Datatypes.S j + 1)) by lia.
  replace (Z.of_nat (j + 3)) with (Z.of_nat (Datatypes.S j + 1 + 1)) by lia.
  transitivity ((zb3_term n (Datatypes.S j)
                  * ((Z.of_nat (Datatypes.S j) # 1)
                     * ((Z.of_nat (n + Datatypes.S j + n + 1) # 1)
                        * ((Z.of_nat (n + Datatypes.S j + n + 1) # 1)
                           * (Z.of_nat (n + Datatypes.S j + n + 1) # 1)))))
                * ((Z.of_nat (Datatypes.S j + 1) # 1)
                   * ((Z.of_nat (Datatypes.S j + 1 + 1) # 1)
                      * (Z.of_nat (Datatypes.S j) # 1)))).
  - ring.
  - rewrite Hr. ring.
Defined.

(* ============================================================ *)
(* Sec 4.  Numeric pins (concrete values only).                   *)
(* ============================================================ *)

(* Telescoping pin: Wsum 1 = Wsum 0 + W 0, i.e. 1/2 = 1/2 + 1/2. *)
Lemma zb3_ia_Wsum_step_0_anchor :
  QeqT (zb3_ia_Wsum 1) (zb3_ia_Wsum 0 + zb3_ia_W 0).
Proof. exact (zb3_ia_Wsum_step_indep 0%nat). Defined.

(* Peak pin: h(3,0) = (1/140)^3 * 1 * 2 = 1/1372000. *)
Lemma zb3_ia_h_3_0_anchor : QeqT (zb3_ia_h 3 0) (1 # 1372000).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Sec 5.  Assumption audit: every theorem, one line.             *)
(* ============================================================ *)

Print Assumptions zb3_ws_q_step_gen.
Print Assumptions zb3_ia_Wsum_step_indep.
Print Assumptions zb3_ib_sep3_two_premise.
Print Assumptions zb3_ia_h_identity.
Print Assumptions zb3_ia_Wsum_step_0_anchor.
Print Assumptions zb3_ia_h_3_0_anchor.
