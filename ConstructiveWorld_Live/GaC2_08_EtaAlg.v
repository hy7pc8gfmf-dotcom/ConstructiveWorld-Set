(* ConstructiveWorld-Main - the eta-zeta finite-sum algebra face. *)
(** * GaC2_08_EtaAlg: node C2-08 face two, the eta-zeta algebra identity.

    Mission.  The finite-sum layer identity between the eta partial sum
    column and the zeta partial sum column on the shared n^{-s} carrier
    [c_powq]: the even-index sub-sum [d08_even_part] with its machine
    step faces, the algebra helpers [d08_opp_distr], [d08_plus_shunt],
    [d08_plus_opp_r], [d08_opp_pair_collapse], the additive engine
    [d08_eta_part_plus_two_even] (eta + 2 * even = zeta), and the
    mission identity [d08_eta_zeta_alg] (eta = zeta - 2 * even).

    Dependencies.  Stdlib QArith/Arith/Lia; S01_BaseRing (selective
    NatLe import), S02_CauchyComplete, S03_QExp, S07_RealSetoidExpLog,
    CxRealPairCore, CxRealPairExpLog, GaC2_01_DirichletPartialSum,
    GaC2_07_DirichletTestAbel ([eta_part], [eta_term], [alt_sign]);
    the C2.02 engine and [c_tail] are not consumed (shape mirrored).

    References.  cards_C2.md C2.08; drafts_C2.md C2.08 sketch; the
    GaC2_Iface_Eta row C2.08 (name [GaC2_08_EtaZetaRelation], file uses
    the work-order stem); GaC2_10_EtaContinuation slot; Titchmarsh Ch.2.

    Constructivity.  Every named construction is carried by [Set]; all
    predicate faces are the Set-sorted [c_eq]; the parity gate is the
    boolean [Nat.even]; pointwise [Qeq] steps live inside proof bodies
    only; no assumed constant, no abandoned proof, no classical choice;
    every named proof ends [Defined], closing under the global context.

    Build.  [coqc -native-compiler no -q -Q . "" GaC2_08_EtaAlg.v] (flat
    sandbox namespace, thermal guard wrapper, absolute 9.3 coqc path). *)

Require S01_BaseRing.
(* Selective import: only the Set-sorted nat bound face is consumed;   *)
(* a full import would shadow the nat constructor S (C2.01 precedent). *)
Import S01_BaseRing (NatLe, NatLe_lift, NatLe_drop).
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import CxRealPairCore.
Require Import CxRealPairExpLog.
Require Import GaC2_01_DirichletPartialSum.
Require Import GaC2_07_DirichletTestAbel.
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import Arith.Arith Lia.

Local Open Scope Q_scope.

(** Notes.  Registered adaptations over the C2.08 card row: (i) the eta
    column is consumed from C2.07 ([eta_part] / [eta_term] / [alt_sign]);
    the eta column is not re-cast here (single-carrier rule).  (ii) The
    even-index sub-sum is realized as the parity-gated prefix fixpoint
    [d08_even_part]; the gate is [Nat.even (S m)], the same conditional
    prefix shape as the C2.01 [c_tail] with a parity gate instead of a
    window bound.  (iii) The parity values of the sign column enter the
    bridges through one-step pointwise faces ([Hopp] / [Hmul] / [Hseq]
    inside the engine body); no value extraction from the non-canonical
    cauchy carrier is used.  (iv) The additive engine states
    eta + 2 * even = zeta; the mission identity reads the subtractive
    form eta = zeta - 2 * even off the engine by a six-step group
    algebra chain; the pair (engine, mission) is the finite carrier of
    the (1 - 2^{1-s}) factor form, whose limit face is not cast here. *)

(* ===================================================================== *)
(* Section 1. The even-index sub-sum carrier.                            *)
(* ===================================================================== *)

(* The even-index sub-sum: the prefix sum over the even indices only.   *)
(* The gate mirrors the C2.01 [c_tail] conditional prefix shape with    *)
(* [Nat.even] in the gate slot instead of the window comparison.        *)
Fixpoint d08_even_part
  (Hnpos : forall n : nat, NatLe 1 n -> real_lt real_zero (nat_real n))
  (N : nat) (s : Cx) : Cx :=
  match N with
  | O => c_zero
  | S m => c_plus (d08_even_part Hnpos m s)
             (if Nat.even (S m)
              then c_powq Hnpos (S m) (NatLe_one_S m) s
              else c_zero)
  end.

Lemma d08_even_part_zero :
  forall (Hnpos : forall n : nat, NatLe 1 n -> real_lt real_zero (nat_real n))
         (s : Cx), c_eq (d08_even_part Hnpos 0 s) c_zero.
Proof.
  intros Hnpos s. cbn [d08_even_part]. apply c_eq_refl.
Defined.

Lemma d08_even_part_step :
  forall (Hnpos : forall n : nat, NatLe 1 n -> real_lt real_zero (nat_real n))
         (N : nat) (s : Cx),
  c_eq (d08_even_part Hnpos (S N) s)
       (c_plus (d08_even_part Hnpos N s)
               (if Nat.even (S N)
                then c_powq Hnpos (S N) (NatLe_one_S N) s
                else c_zero)).
Proof.
  intros Hnpos N s. cbn [d08_even_part]. apply c_eq_refl.
Defined.

(* ===================================================================== *)
(* Section 2. Pointwise algebra helpers.                                 *)
(* ===================================================================== *)

(* The negation distributes over the pair addition.                     *)
Lemma d08_opp_distr : forall z w : Cx,
  c_eq (c_opp (c_plus z w)) (c_plus (c_opp z) (c_opp w)).
Proof.
  intros [p q] [r s].
  destruct p as [up Hp]. destruct q as [uq Hq].
  destruct r as [ur Hr]. destruct s as [us Hs].
  unfold c_eq, c_opp, c_plus, cRe, cIm. simpl.
  split; apply real_eq_of_zero_diff; intro n; simpl; apply qeq_imp_qeqT; ring.
Defined.

(* The four-term repack: (a + b) + (c + d) = (a + c) + (b + d).         *)
Lemma d08_plus_shunt : forall a b c d : Cx,
  c_eq (c_plus (c_plus a b) (c_plus c d)) (c_plus (c_plus a c) (c_plus b d)).
Proof.
  intros [p q] [r s] [t u] [v w].
  destruct p as [up Hp]. destruct q as [uq Hq].
  destruct r as [ur Hr]. destruct s as [us Hs].
  destruct t as [ut Ht]. destruct u as [uu Hu].
  destruct v as [uv Hv]. destruct w as [uw Hw].
  unfold c_eq, c_plus, cRe, cIm. simpl.
  split; apply real_eq_of_zero_diff; intro n; simpl; apply qeq_imp_qeqT; ring.
Defined.

(* The left-negated collapse: (-z) + z = 0.                             *)
Lemma d08_plus_opp_r : forall z : Cx, c_eq (c_plus (c_opp z) z) c_zero.
Proof.
  intro z. apply (c_eq_trans _ (c_plus z (c_opp z))).
  - apply c_plus_comm.
  - apply c_plus_opp.
Defined.

(* The negated-pair collapse: (-t) + (t + t) = t.                      *)
Lemma d08_opp_pair_collapse : forall t : Cx,
  c_eq (c_plus (c_opp t) (c_plus t t)) t.
Proof.
  intros [p q]. destruct p as [p1 Hp1]. destruct q as [p2 Hp2].
  unfold c_eq, c_plus, c_opp, cRe, cIm. simpl.
  split; apply real_eq_of_zero_diff; intro n; simpl; apply qeq_imp_qeqT; ring.
Defined.

(* ===================================================================== *)
(* Section 3. The additive engine and the mission identity.              *)
(* ===================================================================== *)

Lemma d08_eta_part_plus_two_even :
  forall (Hnpos : forall n : nat, NatLe 1 n -> real_lt real_zero (nat_real n))
         (N : nat) (s : Cx),
  c_eq (c_plus (eta_part Hnpos N s)
               (c_plus (d08_even_part Hnpos N s) (d08_even_part Hnpos N s)))
       (c_zeta_part Hnpos N s).
Proof.
  intros Hnpos N s. induction N as [|m IH].
  - cbn [eta_part c_zeta_part d08_even_part].
    apply (c_eq_trans _ (c_plus c_zero c_zero)).
    + apply c_plus_congr; [apply c_eq_refl | apply c_plus_zero].
    + apply c_plus_zero.
  - cbn [eta_part c_zeta_part d08_even_part].
    (* Pointwise projection faces (the reduction core of the bridges). *)
    assert (Hopp : forall (x : Real) (i : nat),
              projT1 (real_opp x) i == (- projT1 x i)%Q).
    { intros [u Hu] i. simpl. reflexivity. }
    assert (Hmul : forall (x y : Real) (i : nat),
              projT1 (real_mult x y) i == (projT1 x i * projT1 y i)%Q).
    { intros [u Hu] [v Hv] i. simpl. reflexivity. }
    (* The pointwise parity values of the sign column: -1 on even       *)
    (* indices, +1 on odd indices, routed through the two-step index    *)
    (* forms of the [Nat.even] recursion (the C2.07 parity-pair recipe).*)
    assert (Hse : forall k i : nat,
              projT1 (alt_sign (2 * k)%nat) i == (-1)%Q).
    { intro k. induction k as [|k IHk]; intro i.
      - cbn [alt_sign]. simpl. reflexivity.
      - assert (Hr : (2 * S k)%nat = (S (S (2 * k)))%nat) by lia.
        rewrite Hr. cbn [alt_sign]. rewrite !Hopp. rewrite (IHk i). ring. }
    assert (Hso : forall k i : nat,
              projT1 (alt_sign (S (2 * k))%nat) i == 1%Q).
    { intros k i. cbn [alt_sign]. rewrite !Hopp. rewrite (Hse k i). ring. }
    (* The parity index forms: an even index sits at the double form,   *)
    (* an odd index at the successor-of-double form.                    *)
    assert (Heq : forall k : nat, Nat.even k = true ->
              k = (2 * Nat.div2 k)%nat).
    { intros k Hk. rewrite (Nat.div2_odd k) at 1.
      change (Nat.odd k) with (negb (Nat.even k)). rewrite Hk.
      cbn [Nat.b2n negb]. rewrite Nat.add_0_r. reflexivity. }
    assert (Hod : forall k : nat, Nat.even k = false ->
              k = S (2 * Nat.div2 k)%nat).
    { intros k Hk. rewrite (Nat.div2_odd k) at 1.
      change (Nat.odd k) with (negb (Nat.even k)). rewrite Hk.
      cbn [Nat.b2n negb]. rewrite Nat.add_1_r. reflexivity. }
    (* The two parity bridges of the eta term at index S m.             *)
    assert (HTe : Nat.even (S m) = true ->
              c_eq (eta_term Hnpos (S m) (NatLe_one_S m) s)
                   (c_opp (c_powq Hnpos (S m) (NatLe_one_S m) s))).
    { intro Hpar. unfold eta_term, c_scale, c_opp, c_eq.
      destruct (c_powq Hnpos (S m) (NatLe_one_S m) s) as [p q].
      destruct p as [up Hp]. destruct q as [uq Hq].
      cbn [cRe cIm fst snd].
      split; apply real_eq_of_zero_diff; intro i;
        apply qeq_imp_qeqT;
        rewrite Hmul; rewrite (Heq (S m) Hpar); rewrite Hopp;
        rewrite (Hse (Nat.div2 (S m)) i); ring. }
    assert (HTo : Nat.even (S m) = false ->
              c_eq (eta_term Hnpos (S m) (NatLe_one_S m) s)
                   (c_powq Hnpos (S m) (NatLe_one_S m) s)).
    { intro Hpar. unfold eta_term, c_scale, c_eq.
      destruct (c_powq Hnpos (S m) (NatLe_one_S m) s) as [p q].
      destruct p as [up Hp]. destruct q as [uq Hq].
      cbn [cRe cIm fst snd].
      split; apply real_eq_of_zero_diff; intro i;
        apply qeq_imp_qeqT;
        rewrite Hmul; rewrite (Hod (S m) Hpar);
        rewrite (Hso (Nat.div2 (S m)) i); ring. }
    destruct (Nat.even (S m)) eqn:Hpar.
    + (* S m even: the eta term flips and the gate admits the term.    *)
      apply (c_eq_trans _
               (c_plus (c_plus (eta_part Hnpos m s) (c_opp (c_powq Hnpos (S m) (NatLe_one_S m) s)))
                       (c_plus (c_plus (d08_even_part Hnpos m s) (c_powq Hnpos (S m) (NatLe_one_S m) s)) (c_plus (d08_even_part Hnpos m s) (c_powq Hnpos (S m) (NatLe_one_S m) s))))).
      * apply c_plus_congr.
        -- apply c_plus_congr; [apply c_eq_refl | apply (HTe eq_refl)].
        -- apply c_eq_refl.
      * (* ((eta - T) + ((E + T) + (E + T))) = (X + T), the engine hop. *)
        apply (c_eq_trans _
                 (c_plus (eta_part Hnpos m s)
                    (c_plus (c_opp (c_powq Hnpos (S m) (NatLe_one_S m) s))
                       (c_plus (c_plus (d08_even_part Hnpos m s) (c_powq Hnpos (S m) (NatLe_one_S m) s)) (c_plus (d08_even_part Hnpos m s) (c_powq Hnpos (S m) (NatLe_one_S m) s)))))).
        -- (* ((eta - T) + W) -> (eta + (-T + W)): the mirrored face of  *)
           (* [c_plus_assoc], fully explicit.                            *)
           apply (c_eq_sym _ _
                    (c_plus_assoc (eta_part Hnpos m s)
                                  (c_opp (c_powq Hnpos (S m) (NatLe_one_S m) s))
                                  (c_plus (c_plus (d08_even_part Hnpos m s) (c_powq Hnpos (S m) (NatLe_one_S m) s))
                                          (c_plus (d08_even_part Hnpos m s) (c_powq Hnpos (S m) (NatLe_one_S m) s))))).
        -- apply (c_eq_trans _
                     (c_plus (eta_part Hnpos m s)
                        (c_plus (c_opp (c_powq Hnpos (S m) (NatLe_one_S m) s))
                           (c_plus (c_plus (d08_even_part Hnpos m s) (d08_even_part Hnpos m s)) (c_plus (c_powq Hnpos (S m) (NatLe_one_S m) s) (c_powq Hnpos (S m) (NatLe_one_S m) s)))))).
           ++ apply c_plus_congr; [apply c_eq_refl |].
              ** apply c_plus_congr;
                   [apply c_eq_refl | apply d08_plus_shunt].
           ++ apply (c_eq_trans _
                        (c_plus (c_plus (eta_part Hnpos m s) (c_opp (c_powq Hnpos (S m) (NatLe_one_S m) s)))
                                (c_plus (c_plus (d08_even_part Hnpos m s) (d08_even_part Hnpos m s)) (c_plus (c_powq Hnpos (S m) (NatLe_one_S m) s) (c_powq Hnpos (S m) (NatLe_one_S m) s))))).
              ** (* RIGHT-to-LEFT face of [c_plus_assoc], explicit.     *)
                 apply (c_plus_assoc (eta_part Hnpos m s) (c_opp (c_powq Hnpos (S m) (NatLe_one_S m) s))
                                     (c_plus (c_plus (d08_even_part Hnpos m s) (d08_even_part Hnpos m s))
                                             (c_plus (c_powq Hnpos (S m) (NatLe_one_S m) s) (c_powq Hnpos (S m) (NatLe_one_S m) s)))).
              ** (* then the four-term repack through the paired form,  *)
                 (* and the collapse closes the second component.        *)
                 apply (c_eq_trans _
                          (c_plus (c_plus (eta_part Hnpos m s)
                                     (c_plus (d08_even_part Hnpos m s) (d08_even_part Hnpos m s)))
                                  (c_plus (c_opp (c_powq Hnpos (S m) (NatLe_one_S m) s))
                                          (c_plus (c_powq Hnpos (S m) (NatLe_one_S m) s) (c_powq Hnpos (S m) (NatLe_one_S m) s))))).
                 *** apply d08_plus_shunt.
                 *** apply c_plus_congr;
                      [exact IH | apply d08_opp_pair_collapse].
    + (* S m odd: the eta term keeps and the gate admits zero.         *)
      apply (c_eq_trans _
               (c_plus (c_plus (eta_part Hnpos m s) (c_powq Hnpos (S m) (NatLe_one_S m) s))
                       (c_plus (c_plus (d08_even_part Hnpos m s) c_zero) (c_plus (d08_even_part Hnpos m s) c_zero)))).
      * apply c_plus_congr.
        -- apply c_plus_congr; [apply c_eq_refl | apply (HTo eq_refl)].
        -- apply c_eq_refl.
      * (* ((eta + T) + ((E + 0) + (E + 0))) = (X + T). *)
        apply (c_eq_trans _
                 (c_plus (c_plus (eta_part Hnpos m s) (c_powq Hnpos (S m) (NatLe_one_S m) s))
                         (c_plus (d08_even_part Hnpos m s) (d08_even_part Hnpos m s)))).
        -- apply c_plus_congr; [apply c_eq_refl |].
           ++ apply c_plus_congr;
                [apply c_plus_zero_r | apply c_plus_zero_r].
        -- apply (c_eq_trans _
                     (c_plus (eta_part Hnpos m s)
                        (c_plus (c_powq Hnpos (S m) (NatLe_one_S m) s) (c_plus (d08_even_part Hnpos m s) (d08_even_part Hnpos m s))))).
           ++ (* LEFT-to-RIGHT face, explicit. *)
              apply (c_eq_sym _ _
                        (c_plus_assoc (eta_part Hnpos m s)
                                      (c_powq Hnpos (S m) (NatLe_one_S m) s) (c_plus (d08_even_part Hnpos m s) (d08_even_part Hnpos m s)))).
           ++ apply (c_eq_trans _
                        (c_plus (eta_part Hnpos m s)
                           (c_plus (c_plus (d08_even_part Hnpos m s) (d08_even_part Hnpos m s)) (c_powq Hnpos (S m) (NatLe_one_S m) s)))).
              ** apply c_plus_congr;
                   [apply c_eq_refl | apply c_plus_comm].
              ** apply (c_eq_trans _
                           (c_plus (c_plus (eta_part Hnpos m s)
                                      (c_plus (d08_even_part Hnpos m s) (d08_even_part Hnpos m s))) (c_powq Hnpos (S m) (NatLe_one_S m) s))).
                 --- (* RIGHT-to-LEFT face, explicit. *)
                     apply (c_plus_assoc (eta_part Hnpos m s)
                                         (c_plus (d08_even_part Hnpos m s) (d08_even_part Hnpos m s)) (c_powq Hnpos (S m) (NatLe_one_S m) s)).
                 --- apply c_plus_congr; [exact IH | apply c_eq_refl].
Defined.

(* The mission identity: the eta partial sum equals the zeta partial    *)
(* sum minus twice the even-index sub-sum - the finite carrier of the   *)
(* (1 - 2^{1-s}) factor form.                                           *)
Theorem d08_eta_zeta_alg :
  forall (Hnpos : forall n : nat, NatLe 1 n -> real_lt real_zero (nat_real n))
         (N : nat) (s : Cx),
  c_eq (eta_part Hnpos N s)
       (c_plus (c_zeta_part Hnpos N s)
               (c_opp (c_plus (d08_even_part Hnpos N s)
                              (d08_even_part Hnpos N s)))).
Proof.
  intros Hnpos N s.
  apply (c_eq_trans _
           (c_plus (eta_part Hnpos N s)
                   (c_plus (c_plus (d08_even_part Hnpos N s)
                                   (d08_even_part Hnpos N s))
                           (c_opp (c_plus (d08_even_part Hnpos N s)
                                          (d08_even_part Hnpos N s)))))).
  - apply (c_eq_trans _ (c_plus (eta_part Hnpos N s) c_zero)).
    + apply (c_eq_sym _ _ (c_plus_zero_r (eta_part Hnpos N s))).
    + apply c_plus_congr;
        [apply c_eq_refl
         | apply (c_eq_sym _ _
                    (c_plus_opp (c_plus (d08_even_part Hnpos N s)
                                        (d08_even_part Hnpos N s))))].
  - apply (c_eq_trans _
             (c_plus (c_plus (eta_part Hnpos N s)
                             (c_plus (d08_even_part Hnpos N s)
                                     (d08_even_part Hnpos N s)))
                     (c_opp (c_plus (d08_even_part Hnpos N s)
                                    (d08_even_part Hnpos N s))))).
    + apply (c_plus_assoc (eta_part Hnpos N s)
                          (c_plus (d08_even_part Hnpos N s)
                                  (d08_even_part Hnpos N s))
                          (c_opp (c_plus (d08_even_part Hnpos N s)
                                         (d08_even_part Hnpos N s)))).
    + apply c_plus_congr;
        [apply d08_eta_part_plus_two_even | apply c_eq_refl].
Defined.
