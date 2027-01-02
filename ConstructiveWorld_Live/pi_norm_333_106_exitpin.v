(* Mission. pi_norm_333_106_exitpin module (Zeng-side pi-normality return batch 回传批一-26).
   Dependencies. the standard library; local modules: LW0LeibWindow LW5SepComplexity S01_BaseRing S02_CauchyComplete pi_norm_exit_budget_slot.
   References. pi-norm-campaign return packs 回传批一-26 (SETCI-RSI-MINT2-PI-ZENG);
     provenance: pi-exitpin-wave-return-回传批/.
   Constructivity. scan-clean: no 公理, no 承认式, no sorry; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* * pi_norm_333_106_exitpin: non-landing pin of the deep sample 333/106
     under the default exit budget (wave-exitpin pin-1 / GAP-[PI-NORM]-[13b],
     Seat P module, same graph as pi_norm_355_113_exitpin).
   Mission.  333/106 is the under-pi twin of 355/113 at the same depth tier
     (delta = 333/106 - pi ~ -8.32e-5, q BELOW pi, so the binding cell side
     is the even column).  The graph mirrors pi_norm_355_113_exitpin:
       (i)  lw5n_bnd (333#106) = 430 (Qden 106, bnd = 4*Qden + 6);
       (ii) the cell obstacle at m := 3449 = 8*430+9 contains 333/106 on both
            sides (two single-order computations), so every order n <= 430
            fails to separate;
       (iii) the exit premise is false at the default budget through the
            landed pi_norm_budget_fail_exit_false, and the run falls through
            to lw5n_nsep (333#106) = 430 via the same NEW fall-through lemma
            lw5n_find_all_false (restated here under a module-local name to
            keep the two modules independent; zero numeric search either way).
   Honesty boundary.  No normality statement appears anywhere in this module.
     The pin is a reading-level separation-face pin relative to the exit
     premise at the default budget: at 333/106 that premise is FALSE, no
     separation face exists for this sample at this budget, and pi normality
     (a public open problem) is untouched.  Non-landing at the default budget
     is not non-landing at every budget (GAP-[PI-NORM]-[13a] stays open).
   Dependencies.  Stdlib [QArith.QArith] [Lia]; landed members S01_BaseRing
     S02_CauchyComplete LW0LeibWindow LW5SepComplexity and the landed slot
     module pi_norm_exit_budget_slot.
   Numeric discipline.  The only computations are the budget pin (tiny Q) and
     the two single-order cell containment pins at m := 3449 (partial sums of
     6899 and 6900 terms, exact Q arithmetic).  The Fraction mirror battery
     (three byte-identical fires, md5 d225b28eeadeab5b1e37b7d7339f34ef x3)
     reads the same values on every line (pin-1/work run1.out).
   References.  pi_norm_exit_budget_slot.v:57-59/:92-98/:106-119/:164-204;
     LW5SepComplexity.v:112/:114/:205/:116-120/:377-380/:505-510/:525/:513-516/
     :654-656/:859-907.
   Constructivity.  Zero axiom tokens, zero admits, no classical logic;
     statements Set-carried; every proof closes with [Defined]; vm_compute
     only at the three numeric pins.
   Build.  coqc -native-compiler no -q -Q <ConstructiveWorld_Live root> ""
     pi_norm_333_106_exitpin.v  (non-landing artifact of
     wave-exitpin/pin-1/coq; placement and CI wiring are dispatcher authority). *)
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import LW0LeibWindow.
Require Import LW5SepComplexity.
Require Import pi_norm_exit_budget_slot.
From Stdlib Require Import QArith.QArith Lia.

(* ============================================================ *)
(* Section 1. the budget pin (Qden 106, bnd = 4*Qden + 6)         *)
(* ============================================================ *)

Lemma pi_norm_bnd_333_106 : Id (lw5n_bnd (333 # 106)%Q) 430%nat.
Proof. vm_compute. apply id_refl. Defined.

(* ============================================================ *)
(* Section 2. cell containment pins at m := 3449 = 8*430+9        *)
(* ============================================================ *)

Lemma pi_norm_cell_333_106_lo :
  leiblw_Id (leiblw_Qleb (lw5n_cell_lo 3449) (333 # 106)%Q) true.
Proof. vm_compute. reflexivity. Defined.

Lemma pi_norm_cell_333_106_hi :
  leiblw_Id (leiblw_Qleb (333 # 106)%Q (lw5n_cell_hi 3449)) true.
Proof. vm_compute. reflexivity. Defined.

(* ============================================================ *)
(* Section 3. budget dead over the whole default budget           *)
(* ============================================================ *)

Theorem pi_norm_333_106_budget_dead : forall n : nat,
  NatLe n (lw5n_bnd (333 # 106)%Q) ->
  leiblw_Id (lw5n_sep_dec (333 # 106)%Q n) false.
Proof.
  intros n Hn.
  rewrite (id_eq_SI nat _ _ pi_norm_bnd_333_106) in Hn.
  apply NatLe_drop in Hn.
  apply (lw5n_cell_obstacle (333 # 106)%Q 3449 n).
  - apply NatLe_lift. lia.
  - apply Qle_to_QleT'.
    exact (lw5n_qleb_inv_eq _ _
             (lw5n_leib_id_eq bool _ _ pi_norm_cell_333_106_lo)).
  - apply Qle_to_QleT'.
    exact (lw5n_qleb_inv_eq _ _
             (lw5n_leib_id_eq bool _ _ pi_norm_cell_333_106_hi)).
Defined.

(* ============================================================ *)
(* Section 4. the fall-through lemma (module-local restatement of *)
(* the new lemma minted in pi_norm_355_113_exitpin; structural    *)
(* induction over the fuel of lw5n_find, zero numeric content)    *)
(* ============================================================ *)

Lemma lw5n_find_all_false_333_106 : forall (q : Q) (n fuel : nat),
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

Corollary pi_norm_nsep_333_106 : Id (lw5n_nsep (333 # 106)%Q) 430%nat.
Proof.
  unfold lw5n_nsep.
  rewrite (id_eq_SI nat _ _
            (lw5n_find_all_false_333_106 (333 # 106)%Q 0
               (lw5n_bnd (333 # 106)%Q)
               (fun (m : nat) (Hm : NatLe m (0 + lw5n_bnd (333 # 106)%Q)%nat) =>
                  pi_norm_333_106_budget_dead m Hm))).
  rewrite (id_eq_SI nat _ _ pi_norm_bnd_333_106).
  apply lw5n_eq_id. lia.
Defined.

(* ============================================================ *)
(* Section 5. non-landing at the default budget                   *)
(* ============================================================ *)

Corollary pi_norm_not_landed_333_106 :
  leiblw_Id (lw5n_sep_dec (333 # 106)%Q (lw5n_nsep (333 # 106)%Q)) false.
Proof.
  exact (pi_norm_budget_fail_exit_false (333 # 106)%Q
           pi_norm_333_106_budget_dead).
Defined.

(* ============================================================ *)
(* Section 6. assumption audit                                    *)
(* ============================================================ *)

Print Assumptions pi_norm_bnd_333_106.
Print Assumptions pi_norm_cell_333_106_lo.
Print Assumptions pi_norm_cell_333_106_hi.
Print Assumptions pi_norm_333_106_budget_dead.
Print Assumptions lw5n_find_all_false_333_106.
Print Assumptions pi_norm_nsep_333_106.
Print Assumptions pi_norm_not_landed_333_106.
