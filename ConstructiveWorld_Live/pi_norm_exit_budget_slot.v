(* Mission. pi_norm_exit_budget_slot module (pi-normality breakthrough wave
   PI-NORM-BREAKTHROUGH-20261226; exit-budget supply leg, seat slot-minter).
Dependencies. the standard library; local modules: S01_BaseRing
   S02_CauchyComplete LW0LeibWindow PiEnvelope LW5SepComplexity.
References. work order W1-exitpin close 20261226 seat S1 (full-authority
   recipe); consumers DEFERRED-dep-gap pi_norm_333_106_exitpin.v and
   pi_norm_355_113_exitpin.v.
Constructivity. scan-clean: no Axiom, no Admitted, no sorry; statements
   carried on Set-compatible faces; conditional carriers marked in-body.
Build. coqc (Rocq 9.3) -native-compiler no -q -Q <ConstructiveWorld_Live
   root> "" pi_norm_exit_budget_slot.v. *)
(* * pi_norm_exit_budget_slot: supplies the exit-budget faces consumed by
   the two DEFERRED exitpin stems: the fuel-exhaustion theorem
   pi_norm_budget_fail_exit_false, the budget closed form budget_ok, the
   fall-through lemma lw5n_find_all_false (byte-mirror of the 355 stem) and
   the five small-rational pins (2, 3, 16/5, 19/6 land; 22/7 does not).
Mission.  The exit premise of the LW5SepComplexity bounded run asks
   whether the budgeted search separates q at its returned order.  When
   every order of the default budget fails to separate, the premise is
   false and the run lands nowhere; this module closes that face for an
   abstract q and pins the five small rationals.
Honesty boundary.  No normality statement appears anywhere in this
   module.  The pins are reading-level separation-face pins relative to
   the exit premise at the default budget lw5n_bnd: non-landing at the
   default budget is not non-landing at every budget, and the budget
   sufficiency question for general q remains the research-core
   candidate GAP-[PI-NORM]-[13a].  Pi normality (a public open problem)
   is untouched; zero proven-normality language (E-a honesty anchor).
Deviation note (machine-adjudicated 20261226).  The order's literal
   closed form (4 * Qden q + 6)%nat does not parse under Rocq 9.3: Qden
   returns positive and no positive-to-nat coercion exists (probe
   rc=1, first-hand).  The closed form is cast as
   (4 * Pos.to_nat (Qden q) + 6)%nat, same value, explicit injection.
Route note (fuel exhaustion).  The order's sketch walks the search by
   structural induction over the fuel of lw5n_find; the landed upper
   bound lw5n_find_ub (LW5SepComplexity.v:528) already pins the returned
   order inside the budget, so the theorem consumes it directly and the
   induction route survives byte-verbatim as Section 4
   lw5n_find_all_false (from pi_norm_355_113_exitpin.v:112-131).
Numeric discipline.  vm_compute only at the five budget pins (tiny Q),
   the four landing pins (budget at most 34) and the two 22/7
   cell-containment pins (partial sums of at most 565 terms, exact Q
   arithmetic throughout); no vm_compute ever touches an abstract-q
   statement or the 22/7 bounded run.
Constructivity.  Zero axiom tokens, zero admits, no classical logic;
   statements Set-carried (Id / leiblw_Id / NatLe); every proof [Defined].
Build.  coqc -native-compiler no -q -Q <ConstructiveWorld_Live root> ""
   pi_norm_exit_budget_slot.v  (cast in the seat sandbox by seat
   discipline: the Set repository tree stays read-only; placement and
   CI wiring are dispatcher authority). *)
From Stdlib Require Import QArith.QArith QArith.Qround ZArith.ZArith Lia.
Require Import S01_BaseRing S02_CauchyComplete LW0LeibWindow PiEnvelope LW5SepComplexity.
(* ============================================================ *)
(* Section 1. the budget closed form lw5n_bnd q = 4*Qden + 6        *)
(* (via Qceiling_Z; abstract q, algebraic route, zero computation)  *)
(* ============================================================ *)
Lemma budget_ok : forall q : Q, Id (lw5n_bnd q) (4 * Pos.to_nat (Qden q) + 6)%nat.
Proof.
  intros q.
  assert (Hnum : Qeq (4 / lw5n_dlt q) ((Z.pos (Pos.succ (Qden q)) * 4 # 1)%Q)).
  { unfold lw5n_dlt, Qeq, Qdiv, Qmult, Qinv. cbn [Qnum Qden].
    rewrite !Z.mul_1_r. cbn [Qnum Qden]. rewrite Pos.mul_1_l. lia. }
  assert (Hq : Qceiling ((Z.pos (Pos.succ (Qden q)) * 4 # 1)%Q)
             = (Z.pos (Pos.succ (Qden q)) * 4)%Z).
  { apply Qceiling_Z. }
  assert (Hz : Qceiling (4 / lw5n_dlt q) = (Z.of_nat (4 * Pos.to_nat (Qden q) + 4))%Z).
  { pose proof (QleT'_to_Qle _ _ (qeq_le _ _ (qeq_imp_qeqT _ _ Hnum))) as Hle1.
    pose proof (QleT'_to_Qle _ _
                 (qeq_le _ _ (qeq_imp_qeqT _ _ (Qeq_sym _ _ Hnum)))) as Hle2.
    assert (Hb : (Z.of_nat (4 * Pos.to_nat (Qden q) + 4)
                = 4 * Z.pos (Pos.succ (Qden q)))%Z) by lia.
    pose proof (Qceiling_resp_le _ _ Hle1) as K1.
    pose proof (Qceiling_resp_le _ _ Hle2) as K2.
    rewrite Hq in K1, K2. lia. }
  assert (Hn : (4 * Pos.to_nat (Qden q) + 6)%nat
             = Datatypes.S (Datatypes.S (4 * Pos.to_nat (Qden q) + 4))) by lia.
  rewrite Hn. apply lw5n_eq_id.
  unfold lw5n_bnd, pie_modulus. rewrite Hz. f_equal. f_equal.
  apply Nat2Z.inj. apply Z2Nat.id. apply Nat2Z.is_nonneg.
Defined.

(* Route note.  The order's proof sketch walks the search by structural
   induction over the fuel of lw5n_find.  The landed upper bound
   lw5n_find_ub (LW5SepComplexity.v:528) already pins the returned order
   inside the budget, so the all-false premise applies verbatim at the
   returned order; the induction route itself survives below as Section 4
   lw5n_find_all_false, byte-mirrored from pi_norm_355_113_exitpin.v.
   (Route choice registered in the header deviation ledger.) *)
(* ============================================================ *)
(* Section 2. fuel exhaustion (pi_norm_budget_fail_exit_false)     *)
(* ============================================================ *)
Theorem pi_norm_budget_fail_exit_false : forall q : Q,
  (forall n : nat, NatLe n (lw5n_bnd q) ->
     leiblw_Id (lw5n_sep_dec q n) false) ->
  leiblw_Id (lw5n_sep_dec q (lw5n_nsep q)) false.
Proof.
  intros q Hall. unfold lw5n_nsep. apply Hall.
  pose proof (lw5n_find_ub q (lw5n_bnd q) 0) as Hub.
  apply NatLe_lift. apply NatLe_drop in Hub. lia.
Defined.

(* The obligation is zero-search: lw5n_find_ub is landed upstream. *)
(* ============================================================ *)
(* Section 3. the budget pins (closed-form instances, vm_compute;  *)
(* machine truth 10/10/26/30/34 at 2/3/16/5/19/6/22/7)             *)
(* ============================================================ *)
(* (the work order's recollection 14/18/26/30/34 disagrees at 2 and *)
(* 3: Qden 2%Q = Qden 3%Q = 1, so the closed form gives 10 and 10;  *)
(* the machine adjudicates and the pins record machine truth.)      *)
Lemma lw5n_bnd_two : Id (lw5n_bnd 2%Q) 10%nat.
Proof. vm_compute. apply id_refl. Defined.
Lemma lw5n_bnd_three : Id (lw5n_bnd 3%Q) 10%nat.
Proof. vm_compute. apply id_refl. Defined.
Lemma lw5n_bnd_16_5 : Id (lw5n_bnd (16 # 5)%Q) 26%nat.
Proof. vm_compute. apply id_refl. Defined.
Lemma lw5n_bnd_19_6 : Id (lw5n_bnd (19 # 6)%Q) 30%nat.
Proof. vm_compute. apply id_refl. Defined.
Lemma lw5n_bnd_22_7 : Id (lw5n_bnd (22 # 7)%Q) 34%nat.
Proof. vm_compute. apply id_refl. Defined.

(* ============================================================ *)
(* Section 4. the fall-through lemma (NEW, no numeric content):    *)
(* when every order of [n, n+fuel] fails to separate, the bounded  *)
(* search walks to the endpoint and returns it verbatim            *)
(* ============================================================ *)
(* Byte-mirror of pi_norm_355_113_exitpin.v:112-131, restoring the *)
(* original Section 4 of this module as mandated by the order.     *)
(* Consumers: pi_norm_333_106_exitpin restates it module-locally   *)
(* (lw5n_find_all_false_333_106) to keep the two stems independent; *)
(* pi_norm_355_113_exitpin consumes this exact face by name.       *)
(* Zero numeric content: structural induction over the fuel only.  *)
Lemma lw5n_find_all_false : forall (q : Q) (n fuel : nat),
  (forall m : nat, NatLe m (n + fuel)%nat ->
     leiblw_Id (lw5n_sep_dec q m) false) ->
  Id (lw5n_find q n fuel) (n + fuel)%nat.
Proof.
  intros q n fuel. revert n.
  induction fuel as [|f IH]; intros n Hall.
  - apply lw5n_eq_id. cbn [lw5n_find]. lia.
  - assert (Hfn : leiblw_Id (lw5n_sep_dec q n) false).
    { apply Hall. apply NatLe_lift. lia. }
    assert (Hfeq : lw5n_sep_dec q n = false).
    { exact (lw5n_leib_id_eq bool _ _ Hfn). }
    rewrite (id_eq_SI nat _ _ (lw5n_find_S q n f)).
    rewrite Hfeq.
    assert (Hrec : Id (lw5n_find q (Datatypes.S n) f) (Datatypes.S n + f)%nat).
    { apply IH. intros m Hm.
      apply Hall. apply NatLe_lift. apply NatLe_drop in Hm. lia. }
    rewrite (id_eq_SI nat _ _ Hrec).
    apply lw5n_eq_id. cbn. lia.
Defined.

(* the general landing form: with every order of the default        *)
(* budget false, the budgeted run returns the budget endpoint.      *)
Corollary lw5n_nsep_all_false : forall q : Q,
  (forall m : nat, NatLe m (lw5n_bnd q) ->
     leiblw_Id (lw5n_sep_dec q m) false) ->
  Id (lw5n_nsep q) (lw5n_bnd q).
Proof. intros q Hall. unfold lw5n_nsep.
  rewrite (id_eq_SI nat _ _ (lw5n_find_all_false q 0 (lw5n_bnd q)
             (fun (m : nat) (Hm : NatLe m (0 + lw5n_bnd q)%nat) =>
                Hall m Hm))).
  apply lw5n_eq_id. lia.
Defined.
(* ============================================================ *)
(* Section 5. the five small-rational pins (reading-level, E-a)    *)
(* ============================================================ *)
Lemma lw5n_sep_lands_two : leiblw_Id (lw5n_sep_dec 2%Q (lw5n_nsep 2%Q)) true.
Proof. vm_compute. reflexivity. Defined.
Lemma lw5n_sep_lands_three : leiblw_Id (lw5n_sep_dec 3%Q (lw5n_nsep 3%Q)) true.
Proof. vm_compute. reflexivity. Defined.
Lemma lw5n_sep_lands_16_5 : leiblw_Id (lw5n_sep_dec (16 # 5)%Q (lw5n_nsep (16 # 5)%Q)) true.
Proof. vm_compute. reflexivity. Defined.
Lemma lw5n_sep_lands_19_6 : leiblw_Id (lw5n_sep_dec (19 # 6)%Q (lw5n_nsep (19 # 6)%Q)) true.
Proof. vm_compute. reflexivity. Defined.
(* the 22/7 non-landing mirror: the cell obstacle at m := 281 =      *)
(* 8*34+9 contains 22/7 on both sides, so every order of the         *)
(* default budget fails to separate (two single-order pins, no       *)
(* search); non-landing at the default budget is not non-landing     *)
(* at every budget (GAP-[PI-NORM]-[13a] stays open).                 *)
Lemma lw5n_cell_22_7_lo : leiblw_Id (leiblw_Qleb (lw5n_cell_lo 281) (22 # 7)%Q) true.
Proof. vm_compute. reflexivity. Defined.
Lemma lw5n_cell_22_7_hi : leiblw_Id (leiblw_Qleb (22 # 7)%Q (lw5n_cell_hi 281)) true.
Proof. vm_compute. reflexivity. Defined.
Theorem lw5n_22_7_budget_dead : forall n : nat,
  NatLe n (lw5n_bnd (22 # 7)%Q) ->
  leiblw_Id (lw5n_sep_dec (22 # 7)%Q n) false.
Proof.
  intros n Hn. rewrite (id_eq_SI nat _ _ lw5n_bnd_22_7) in Hn.
  apply NatLe_drop in Hn. apply (lw5n_cell_obstacle (22 # 7)%Q 281 n).
  - apply NatLe_lift. lia.
  - apply Qle_to_QleT'.
    exact (lw5n_qleb_inv_eq _ _ (lw5n_leib_id_eq bool _ _ lw5n_cell_22_7_lo)).
  - apply Qle_to_QleT'.
    exact (lw5n_qleb_inv_eq _ _ (lw5n_leib_id_eq bool _ _ lw5n_cell_22_7_hi)).
Defined.
(* the exit-premise corollary: the all-false premise feeds the       *)
(* landed fuel-exhaustion theorem with zero numeric content.         *)

Corollary lw5n_22_7_not_landed :
  leiblw_Id (lw5n_sep_dec (22 # 7)%Q (lw5n_nsep (22 # 7)%Q)) false.
Proof.
  exact (pi_norm_budget_fail_exit_false (22 # 7)%Q lw5n_22_7_budget_dead).
Defined.

(* ============================================================ *)
(* Section 6. assumption audit                                    *)
(* ============================================================ *)

Print Assumptions budget_ok.
Print Assumptions pi_norm_budget_fail_exit_false.
Print Assumptions lw5n_find_all_false.
Print Assumptions lw5n_nsep_all_false.
Print Assumptions lw5n_bnd_two.
Print Assumptions lw5n_bnd_three.
Print Assumptions lw5n_bnd_16_5.
Print Assumptions lw5n_bnd_19_6.
Print Assumptions lw5n_bnd_22_7.
Print Assumptions lw5n_sep_lands_two.
Print Assumptions lw5n_sep_lands_three.
Print Assumptions lw5n_sep_lands_16_5.
Print Assumptions lw5n_sep_lands_19_6.
Print Assumptions lw5n_cell_22_7_lo.
Print Assumptions lw5n_cell_22_7_hi.
Print Assumptions lw5n_22_7_budget_dead.
Print Assumptions lw5n_22_7_not_landed.
