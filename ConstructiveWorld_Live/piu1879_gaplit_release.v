(* ============================================================================== *)
(* Module   : piu1879_gaplit_release                                              *)
(* Mission. Pin rational gap certificates between Leibniz partial sums            *)
(* [xL n = 4 * lp_odd n] and integral targets: m >= 3: 1/100 < xL m -             *)
(* 3 (lower gap); m >= 2: 1/60 < 10/3 - xL m (upper gap);                         *)
(* 4/((h+1) * q_fact(40h+48)) <= 1/60 for every h, paired with 0 < 1/60           *)
(* by a Set-level conjunction; one limb serves both certificate slots.            *)
(* Dependencies. S01_BaseRing (NatLe, NatLe_drop/lift, Set-level And, Id);        *)
(* S02_CauchyComplete (QltT :150, QleT' :201, bridges QltT_to_Qlt :153,           *)
(* Qlt_to_QltT :162, QleT'_to_Qle :205, Qle_to_QleT' :217); S03_QExp              *)
(* (q_fact, q_fact_pos :84); S10_KVQuantTrig (lp_four :2709, lp_a                 *)
(* :2699, sc_lp_* pins :2750/:2892/:2911/:8932/:8958); LW0MLicBridge              *)
(* (lw0m_xL :64); leibsep_band_ck_assembly (piu1872_qfact_mono :44,               *)
(* piu1872_bridge :76); Stdlib QArith/ZArith/Arith/Lia/Setoid.                    *)
(* References. Landing-form template NsepBudgetVerify (five-field                 *)
(* header, tail Print Assumptions audit).                                         *)
(* Constructivity. All four conclusion faces are Set-carried: QltT/QleT' are      *)
(* boolean-identity carriers, the conjunction is the Set-level pair;              *)
(* no Prop inside a Set carrier, no sigT. Prop-faced order lemmas                 *)
(* live only in proof bodies behind bridges Qle_to_QleT'/Qlt_to_QltT.             *)
(* No new Definitions, so no transparent extraction body; proofs end in           *)
(* Qed; zero axioms/admits/classical logic.                                       *)
(* Build. rocq c -native-compiler no -q -Q <Set tree root> ""                     *)
(* piu1879_gaplit_release.v (this directory as workdir).                          *)
(* ============================================================================== *)
From Stdlib Require Import QArith.QArith ZArith Arith.Arith Lia Setoid.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S10_KVQuantTrig.
Require Import LW0MLicBridge.
Require Import leibsep_band_ck_assembly.

(* ---------- Section 1: lower gap literal, 1/100 at N = 3 ---------- *)

Theorem piu1879_e3_lit : forall m : nat, NatLe 3 m ->
  QltT (1 # 100)%Q ((lw0m_xL m - 3)%Q).
Proof.
  intros m Hm.
  apply Qlt_to_QltT.
  unfold lw0m_xL.
  apply (Qlt_le_trans _ (lp_four * lp_odd 3 - 3)%Q _).
  - (* closed literal pin: 92/15 - 3 = 0.0170... > 1/100 *)
    vm_compute. reflexivity.
  - apply Qplus_le_compat.
    + setoid_replace (lp_four * lp_odd 3) with (lp_odd 3 * lp_four)%Q by ring.
      setoid_replace (lp_four * lp_odd m) with (lp_odd m * lp_four)%Q by ring.
      apply (Qmult_le_compat_r (lp_odd 3) (lp_odd m) lp_four).
      * apply QleT'_to_Qle. apply sc_lp_odd_chain. apply NatLe_drop in Hm. lia.
      * exact (QleT'_to_Qle _ _ sc_lp_four_nonneg).
    + apply Qle_refl.
Qed.

(* ---------- Section 2: upper gap literal, 1/60 at N = 2 ---------- *)

Theorem piu1879_el_lit : forall m : nat, NatLe 2 m ->
  QltT (1 # 60)%Q ((10 # 3)%Q - lw0m_xL m)%Q.
Proof.
  intros m Hm.
  apply Qlt_to_QltT.
  unfold lw0m_xL.
  apply (Qlt_le_trans _ ((10 / 3) - lp_four * (lp_odd 2 + lp_a 6))%Q _).
  - exact (QltT_to_Qlt _ _ sc_lp_six_margin).
  - apply Qplus_le_compat.
    + apply Qle_refl.
    + apply Qopp_le_compat.
      setoid_replace (lp_four * lp_odd m) with (lp_odd m * lp_four)%Q by ring.
      setoid_replace (lp_four * (lp_odd 2 + lp_a 6))
        with ((lp_odd 2 + lp_a 6) * lp_four)%Q by ring.
      apply (Qmult_le_compat_r (lp_odd m) (lp_odd 2 + lp_a 6) lp_four).
      * apply QleT'_to_Qle. apply sc_lp_odd_le_s6.
      * exact (QleT'_to_Qle _ _ sc_lp_four_nonneg).
Qed.

(* ---------- Section 3: certificate carrier limb ---------- *)

Theorem piu1879_cert4_le_lit60 : forall h : nat,
  QleT' ((4 # 1)%Q / ((Z.of_nat (Datatypes.S h) # 1)%Q
        * q_fact (40 * h + 48)%nat)) (1 # 60)%Q.
Proof.
  intros h.
  apply (piu1872_bridge (4 # 1)%Q (1 # 1)%Q
           ((Z.of_nat (Datatypes.S h) # 1)%Q * q_fact (40 * h + 48)%nat)%Q
           (60 # 1)%Q).
  - apply Qlt_to_QltT.
    apply Qmult_lt_0_compat.
    + assert (Hp : (0 < Z.of_nat (Datatypes.S h))%Z)
        by (apply Z2Nat.inj_lt; lia).
      unfold Qlt. cbn [Qnum Qden]. lia.
    + exact (QltT_to_Qlt _ _ (q_fact_pos (40 * h + 48)%nat)).
  - apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia.
  - apply Qle_to_QleT'.
    rewrite Qmult_1_l.
    apply (Qle_trans ((4 # 1)%Q * (60 # 1))%Q (q_fact 6)%Q).
    + (* closed literal pin: 240 <= q_fact 6 = 720 *)
      vm_compute. discriminate.
    + apply (Qle_trans (q_fact 6)%Q (q_fact (40 * h + 48)%nat)).
      * apply QleT'_to_Qle. apply piu1872_qfact_mono. apply NatLe_lift. lia.
      * (* route through the explicit 1* form: Qmult_le_compat_r does not
           unify against the bare q_fact left-hand side *)
        apply (Qle_trans (q_fact (40 * h + 48)%nat)
                         (1 * q_fact (40 * h + 48)%nat)%Q).
        -- rewrite Qmult_1_l. apply Qle_refl.
        -- apply (Qmult_le_compat_r 1 ((Z.of_nat (Datatypes.S h) # 1)%Q)
                    (q_fact (40 * h + 48)%nat)).
           ++ assert (Hh : (0 <= Z.of_nat (Datatypes.S h))%Z)
                by (apply Z2Nat.inj_le; lia).
              unfold Qle. cbn [Qnum Qden]. lia.
           ++ apply Qlt_le_weak.
              exact (QltT_to_Qlt _ _ (q_fact_pos (40 * h + 48)%nat)).
Qed.

(* ---------- Section 4: Set-carried conjunction form ---------- *)

Theorem piu1879_cert_limbs : forall h : nat,
  And (QleT' ((4 # 1)%Q / ((Z.of_nat (Datatypes.S h) # 1)%Q
        * q_fact (40 * h + 48)%nat)) (1 # 60)%Q)
      (QltT 0 (1 # 60)%Q).
Proof.
  intros h. split.
  - exact (piu1879_cert4_le_lit60 h).
  - apply Qlt_to_QltT. unfold Qlt. cbn [Qnum Qden]. lia.
Qed.

(* ---------- Tail: assumption audit ---------- *)

Print Assumptions piu1879_e3_lit.
Print Assumptions piu1879_el_lit.
Print Assumptions piu1879_cert4_le_lit60.
Print Assumptions piu1879_cert_limbs.
