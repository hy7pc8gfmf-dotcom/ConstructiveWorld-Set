(* Mission. pi_norm_355_113_exitpin module (Zeng-side pi-normality return batch 20261225-26).
   Dependencies. the standard library; local modules: LW0LeibWindow LW5SepComplexity S01_BaseRing S02_CauchyComplete pi_norm_exit_budget_slot.
   References. pi-norm-campaign return packs 20261225-26 (SETCI-RSI-MINT2-PI-ZENG);
     provenance: pi-exitpin-wave-return-20261226/.
   Constructivity. scan-clean: no Axiom, no Admitted, no sorry; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* * pi_norm_355_113_exitpin: non-landing pin of the deep sample 355/113
     under the default exit budget (wave-exitpin pin-1 / GAP-[PI-NORM]-[13b],
     Seat P module, byte-mirrors pi_norm_exit_budget_slot.v Section 4).
   Mission.  The assault-13 slot pinned the uacm exit premise on five small
     rationals (q := 2, 3, 16/5, 19/6 land; 22/7 does not) and left the deep
     355/113 family un-pinned because a full-search computation exceeds the
     assault window.  This module pins 355/113 WITHOUT any full search:
       (i)  the default budget is tiny: lw5n_bnd (355#113) = 458;
       (ii) the cell obstacle of LW5SepComplexity at m := 3673 = 8*458+9
            contains 355/113 on both sides (two single-order computations
            only), so by lw5n_cell_obstacle every order n <= 458 fails to
            separate;
       (iii) hence the exit premise is false at the default budget through
            the landed fuel-exhaustion theorem pi_norm_budget_fail_exit_false,
            and the budgeted run falls through: lw5n_nsep (355#113) = 458,
            pinned by the NEW fall-through lemma lw5n_find_all_false (a
            structural induction over the fuel of lw5n_find) consuming the
            budget-dead theorem with zero numeric search.  No vm_compute ever
            touches lw5n_nsep on this sample.
   Honesty boundary.  No normality statement appears anywhere in this module.
     The pin is a reading-level separation-face pin relative to the exit
     premise at the default budget lw5n_bnd: at 355/113 the exit premise is
     FALSE, so no separation face exists for this sample at this budget, and
     a fortiori nothing here touches pi normality (a public open problem).
     Non-landing at the default budget is not non-landing at every budget:
     the budget sufficiency question for general q remains the research-core
     candidate GAP-[PI-NORM]-[13a].
   Dependencies.  Stdlib [QArith.QArith] [Lia]; landed members S01_BaseRing
     S02_CauchyComplete LW0LeibWindow LW5SepComplexity and the landed slot
     module pi_norm_exit_budget_slot (its pi_norm_budget_fail_exit_false).
   Numeric discipline.  The only computations are vm_compute on the budget
     pin (tiny Q) and the two single-order cell containment pins at m := 3673
     (partial sums of 7347 and 7348 terms, exact Q arithmetic throughout).
     The Fraction mirror battery ran three times with byte-identical stdout
     (pin-1/work run1/2/3.out, md5 d225b28eeadeab5b1e37b7d7339f34ef x3, rc0
     x3, zero float tokens; negative controls f01..f06 all designed-red,
     rc=1 x3) and reads the same values on every line.
   References.  pi_norm_exit_budget_slot.v:57-59 (budget_ok), :92-98 (fuel
     exhaustion), :106-119 (bnd pins), :164-204 (the 22/7 mirror form);
     LW5SepComplexity.v:112 (eps), :114/:205 (M = 16n+19), :116-120 (window
     endpoints), :377-380 (inwin/sep_dec), :505-510/:525 (find/nsep), :513-516
     (bnd via pie_modulus), :654-656 (cells), :859-907 (cell obstacle).
   Constructivity.  Zero axiom tokens, zero admits, no classical logic;
     statements Set-carried (Id / leiblw_Id / NatLe); every proof closes with
     [Defined]; vm_compute only at the three numeric pins.
   Build.  coqc -native-compiler no -q -Q <ConstructiveWorld_Live root> ""
     pi_norm_355_113_exitpin.v  (module kept OUTSIDE the live tree by seat
     discipline: non-landing artifact of wave-exitpin/pin-1/coq; placement
     and CI wiring are dispatcher authority). *)
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import LW0LeibWindow.
Require Import LW5SepComplexity.
Require Import pi_norm_exit_budget_slot.
From Stdlib Require Import QArith.QArith Lia.

(* ============================================================ *)
(* Section 1. the budget pin (Qden 113, bnd = 4*Qden + 6)         *)
(* ============================================================ *)

Lemma pi_norm_bnd_355_113 : Id (lw5n_bnd (355 # 113)%Q) 458%nat.
Proof. vm_compute. apply id_refl. Defined.

(* ============================================================ *)
(* Section 2. cell containment pins at m := 3673 = 8*458+9        *)
(* (two single-order computations; no search over orders)         *)
(* ============================================================ *)

Lemma pi_norm_cell_355_113_lo :
  leiblw_Id (leiblw_Qleb (lw5n_cell_lo 3673) (355 # 113)%Q) true.
Proof. vm_compute. reflexivity. Defined.

Lemma pi_norm_cell_355_113_hi :
  leiblw_Id (leiblw_Qleb (355 # 113)%Q (lw5n_cell_hi 3673)) true.
Proof. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 3. budget dead: every order of the default budget      *)
(* fails to separate (cell obstacle route; slot :181-196 form)    *)
(* ============================================================ *)

Theorem pi_norm_355_113_budget_dead : forall n : nat,
  NatLe n (lw5n_bnd (355 # 113)%Q) ->
  leiblw_Id (lw5n_sep_dec (355 # 113)%Q n) false.
Proof.
  intros n Hn.
  rewrite (id_eq_SI nat _ _ pi_norm_bnd_355_113) in Hn.
  apply NatLe_drop in Hn.
  apply (lw5n_cell_obstacle (355 # 113)%Q 3673 n).
  - apply NatLe_lift. lia.
  - apply Qle_to_QleT'.
    exact (lw5n_qleb_inv_eq _ _
             (lw5n_leib_id_eq bool _ _ pi_norm_cell_355_113_lo)).
  - apply Qle_to_QleT'.
    exact (lw5n_qleb_inv_eq _ _
             (lw5n_leib_id_eq bool _ _ pi_norm_cell_355_113_hi)).
Defined.

(* ============================================================ *)
(* Section 4. the fall-through lemma (NEW, no numeric content):   *)
(* when every order of [n, n+fuel] fails to separate, the bounded *)
(* search walks to the endpoint and returns it verbatim           *)
(* ============================================================ *)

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

(* the exit-premise corollary chain: budget_dead makes the all-false *)
(* hypothesis hold verbatim, so the run result is the budget endpoint *)
Corollary pi_norm_nsep_355_113 : Id (lw5n_nsep (355 # 113)%Q) 458%nat.
Proof.
  unfold lw5n_nsep.
  rewrite (id_eq_SI nat _ _
            (lw5n_find_all_false (355 # 113)%Q 0 (lw5n_bnd (355 # 113)%Q)
               (fun (m : nat) (Hm : NatLe m (0 + lw5n_bnd (355 # 113)%Q)%nat) =>
                  pi_norm_355_113_budget_dead m Hm))).
  rewrite (id_eq_SI nat _ _ pi_norm_bnd_355_113).
  apply lw5n_eq_id. lia.
Defined.

(* ============================================================ *)
(* Section 5. non-landing: the exit premise is false at the       *)
(* default budget, via the landed fuel-exhaustion theorem         *)
(* (slot :92-98 pi_norm_budget_fail_exit_false; slot :200-204     *)
(* corollary form; zero numeric content of its own)               *)
(* ============================================================ *)

Corollary pi_norm_not_landed_355_113 :
  leiblw_Id (lw5n_sep_dec (355 # 113)%Q (lw5n_nsep (355 # 113)%Q)) false.
Proof.
  exact (pi_norm_budget_fail_exit_false (355 # 113)%Q
           pi_norm_355_113_budget_dead).
Defined.

(* ============================================================ *)
(* Section 6. assumption audit                                    *)
(* ============================================================ *)

Print Assumptions pi_norm_bnd_355_113.
Print Assumptions pi_norm_cell_355_113_lo.
Print Assumptions pi_norm_cell_355_113_hi.
Print Assumptions pi_norm_355_113_budget_dead.
Print Assumptions lw5n_find_all_false.
Print Assumptions pi_norm_nsep_355_113.
Print Assumptions pi_norm_not_landed_355_113.
