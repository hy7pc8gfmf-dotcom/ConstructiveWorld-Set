(* ========================================================================= *)
(* Module   : piu_zz_sigma18_unified_pin                                     *)
(* Mission. Single-declaration face for the sigma exponent of the ZZ        *)
(*          regeneration program. Three sigma pins coexist in the tree:     *)
(*          the zerotouch consumption template carries its band literals    *)
(*          at 17 (planb1_hcage_zerotouch_prescription.v:404-420, :437),    *)
(*          the value pin stands at 18 (planb1:47-59), and the canonical    *)
(*          e-carrier slot stands at 12 (piu_zz_e_carrier.v:55-60). This    *)
(*          piece declares the unified pin sigma = 18 as the one exponent   *)
(*          the program pins, machine-links it to the value pin             *)
(*          planb_b_sigma, records the three-pin census, and declares the   *)
(*          downward-with ban: a supply at 18 does not discharge a          *)
(*          consumer pinned at 12, and 18 does not solve the 12 slot.       *)
(*          Gap-key chain: GAP-[M3C]-[3] (three-pin coexistence under the   *)
(*          channel-search key) resolves its declaration half here;         *)
(*          GAP-[M2C]-[3] (consumption-template re-pin, literals 17 to      *)
(*          planb_b_sigma) keeps one open edit named by this face and       *)
(*          closes only when that edit lands.                               *)
(* Dependencies. Stdlib ZArith/Arith/Lia; piu_mu_criterion (piu_mu_ZleT);   *)
(*          LW0LeibWindow (leiblw_Id); planb1_hcage_zerotouch_prescription  *)
(*          (value pin planb_b_sigma, tau pin planb_b_tau).                 *)
(* References. planb1_hcage_zerotouch_prescription.v:47-59 (value pin 18),  *)
(*          :404-420/:427-437 (zerotouch consumption at 17);                *)
(*          piu_zz_e_carrier.v:55-60 (canonical slot 12, six-tau pin);      *)
(*          sl3_d1_sigma_lift.v:103-105 (downward band: no downward bridge  *)
(*          is cast or claimed); piu_zz_sigma_decay.v:87-91 (slot-12 refute *)
(*          pin |A_{2,0}| = 37324672 > 2^24, machine-checked in tree);      *)
(*          verdict VERDICT-M3C-20270101.md sections 2 and 6 (regeneration  *)
(*          program, gap keys); casting-spec ledger entry                   *)
(*          EXP-20261231-0074 (unified-pin declaration shape).              *)
(* Constructivity. Every statement is Set-carried (leiblw_Id, piu_mu_ZleT); *)
(*          zero axioms, zero hypotheses, zero admissions; every export     *)
(*          ends in Defined, following the tree convention of the linked    *)
(*          value pin (zero Qed); vm_compute on concrete pins only;         *)
(*          assumption audit at the file tail.                              *)
(* Build. rocq c -native-compiler no -q -Q <Live root> ""                   *)
(*          piu_zz_sigma18_unified_pin.v (Rocq 9.3, single lane); or the    *)
(*          sandbox certification battery over clean/ with the Live-tree    *)
(*          dependency fallback (S01_BaseRing and S02_CauchyComplete        *)
(*          staged ahead of the run).                                       *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Arith.Arith Lia.
Require Import piu_mu_criterion.
Require Import LW0LeibWindow.
Require Import planb1_hcage_zerotouch_prescription.

(* ================================================================== *)
(* Section 1. The single declaration pin: sigma = 18.                  *)
(* ================================================================== *)

Definition piu_zz_sigma18_unified : nat := 18%nat.

Lemma piu_zz_sigma18_unified_pin : leiblw_Id piu_zz_sigma18_unified 18%nat.
Proof. apply leiblw_eq_id. reflexivity. Defined.

(* The unification face: the single declaration is the value pin        *)
(* planb_b_sigma = 18 (planb1:48 and :58), not a second exponent       *)
(* record. After this face the program pins sigma once, at 18.         *)
Lemma piu_zz_sigma18_unified_is_value_pin :
  leiblw_Id piu_zz_sigma18_unified planb_b_sigma.
Proof. apply leiblw_eq_id. reflexivity. Defined.

(* The unified pin rides with tau = 2 alive: the (sigma, tau) = (18, 2) *)
(* pair of the escape pinning, span 20 (planb1:50 and :62).            *)
Lemma piu_zz_sigma18_span20_with_tau :
  leiblw_Id (piu_zz_sigma18_unified + planb_b_tau)%nat 20%nat.
Proof. apply leiblw_eq_id. reflexivity. Defined.

(* ================================================================== *)
(* Section 2. The three-pin census: the coexistence this face          *)
(*            declares and unifies.                                    *)
(* ================================================================== *)

(* (a) The zerotouch consumption template carries its band literals at *)
(* 17: hcoef17 band 2^(17*n) (planb1:404-408), hesc17 exponent 17*n    *)
(* and window 17+2 (planb1:413-420), MuBound slot 17 (planb1:437).     *)
(* The census value records that literal. GAP-[M2C]-[3] names the      *)
(* re-pin edit that moves the template to planb_b_sigma, one single    *)
(* declaration with Section 1.                                         *)
Definition piu_zz_zerotouch_consumption_sigma : nat := 17%nat.

Lemma piu_zz_zerotouch_consumption_pin :
  leiblw_Id piu_zz_zerotouch_consumption_sigma 17%nat.
Proof. apply leiblw_eq_id. reflexivity. Defined.

(* (b) The canonical e-carrier slot stands at 12 with tau = 2          *)
(* (piu_zz_ec_sigma and piu_zz_ec_tau, piu_zz_e_carrier.v:55-56,       *)
(* six-tau pin :60). The slot stays where it stands; the ban of        *)
(* Section 3 declares that the unified 18 supply does not reach it.    *)
Definition piu_zz_canonical_slot_sigma : nat := 12%nat.
Definition piu_zz_canonical_slot_tau : nat := 2%nat.

Lemma piu_zz_canonical_slot_pin :
  leiblw_Id piu_zz_canonical_slot_sigma 12%nat.
Proof. apply leiblw_eq_id. reflexivity. Defined.

Lemma piu_zz_canonical_slot_six_tau :
  leiblw_Id (6 * piu_zz_canonical_slot_tau)%nat piu_zz_canonical_slot_sigma.
Proof. apply leiblw_eq_id. reflexivity. Defined.

(* Census face: the three coexisting pin values on one arithmetic      *)
(* face, 17 + 18 + 12 = 47.                                            *)
Lemma piu_zz_sigma_three_pin_census :
  leiblw_Id (piu_zz_zerotouch_consumption_sigma
             + (piu_zz_sigma18_unified + piu_zz_canonical_slot_sigma))%nat
            47%nat.
Proof. apply leiblw_eq_id. reflexivity. Defined.

(* One-below face: the zerotouch template sits exactly one under the   *)
(* unified pin, 17 + 1 = 18; the re-pin is a single-step move.         *)
Lemma piu_zz_zerotouch_one_below :
  leiblw_Id (Datatypes.S piu_zz_zerotouch_consumption_sigma)
            piu_zz_sigma18_unified.
Proof. apply leiblw_eq_id. reflexivity. Defined.

(* ================================================================== *)
(* Section 3. The downward-with ban: 18 does not solve the 12 slot.    *)
(* ================================================================== *)

(* (i) Band monotonicity is upward-only at the exponent level: the     *)
(* 12-slot band face (|A n| <= 2^(12*n)) is pointwise stronger than    *)
(* the 18-band face (|A n| <= 2^(18*n)). An 18-supply therefore        *)
(* cannot discharge a 12-slot; the discharge would need the downward   *)
(* bridge, which no tree piece casts or claims                         *)
(* (sl3_d1_sigma_lift.v:103-105).                                      *)
Lemma piu_zz_sigma_upward_only_band : forall n : nat,
  piu_mu_ZleT (2 ^ (12 * Z.of_nat n)) (2 ^ (18 * Z.of_nat n))%Z.
Proof.
  intros n. apply piu_mu_ZleT_i.
  apply Z.pow_le_mono_r; lia.
Defined.

(* (ii) The canonical witness numeral 37324672, the tree-pinned        *)
(* |A_{2,0}| value machine-checked at piu_zz_sigma_decay.v:87-91,      *)
(* refutes the 12-band at depth 2 and lives inside the 18-band at the  *)
(* same depth: 2^24 < 37324672 <= 2^36. The tie of the numeral to      *)
(* |A_{2,0}| stays at the cited tree face; this shell carries the band *)
(* arithmetic only.                                                    *)
Lemma piu_zz_slot12_refute_shell : piu_mu_ZleT (Z.succ (2 ^ 24)) 37324672%Z.
Proof. apply piu_mu_ZleT_i. vm_compute. discriminate. Defined.

Lemma piu_zz_sigma18_band_alive_shell : piu_mu_ZleT 37324672 (2 ^ 36)%Z.
Proof. apply piu_mu_ZleT_i. vm_compute. discriminate. Defined.

(* ================================================================== *)
(* Section 4. Gap-key chain declaration (comment face; the keys are    *)
(*            ledger identifiers, not Rocq objects).                   *)
(* ================================================================== *)

(* GAP-[M3C]-[3] (sigma three-pin coexistence; channel-search key       *)
(* alias of GAP-[M2C]-[3]): the declaration half resolves here - the    *)
(* unified pin of Section 1 is the one sigma the program pins.          *)
(* GAP-[M2C]-[3] (consumption-template re-pin): one edit stays open,    *)
(* the planb1 template literals 17 to planb_b_sigma (faces :404-408,    *)
(* :413-420, :437). Until that edit lands, the zerotouch consumption    *)
(* face stays pinned at the census value 17, and consumers pinned at    *)
(* 12 stay unreachable by the 18 supply (Section 3 ban).                *)

(* Assumption audit: one Print Assumptions per face. *)
Print Assumptions piu_zz_sigma18_unified_pin.
Print Assumptions piu_zz_sigma18_unified_is_value_pin.
Print Assumptions piu_zz_sigma18_span20_with_tau.
Print Assumptions piu_zz_zerotouch_consumption_pin.
Print Assumptions piu_zz_canonical_slot_pin.
Print Assumptions piu_zz_canonical_slot_six_tau.
Print Assumptions piu_zz_sigma_three_pin_census.
Print Assumptions piu_zz_zerotouch_one_below.
Print Assumptions piu_zz_sigma_upward_only_band.
Print Assumptions piu_zz_slot12_refute_shell.
Print Assumptions piu_zz_sigma18_band_alive_shell.
