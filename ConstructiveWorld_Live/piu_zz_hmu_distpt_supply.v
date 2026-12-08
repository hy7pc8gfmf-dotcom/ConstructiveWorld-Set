(* ========================================================================= *)
(* Mission. Supply face of the pi uniform-strength irrationality chain: the  *)
(*   pointwise-distance supply forall q > 0, exists ee > 0, lw1m_dist_pt q   *)
(*   (ck_alpha c0 8 q + 2*ee) from piu_zz_ec_mu_cond (reverse adapter face). *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp, S10_KVQuantTrig,*)
(*   PiEnvelope, LW0MLicBridge, LW1PiMeasure, Local.LW0LeibSeparation,       *)
(*   piu1932_tight_bound_instantiated, piu_mu_criterion, piu_zz_kernel_sum,  *)
(*   piu_zz_bridge_real, piu_zz_e_carrier, piu_zz_mu_assembly,               *)
(*   piu_zz_s2_headledger, piu_zz_ec_escwin_nescD, piu_zz_ec_escwin_bracket *)
(*   piu_zz_n1_linform, piu_zz_n2c_sigma_assembly, piu_zz_cage_constants,    *)
(*   piu_zz_sigma_decay, piu_zz_nail_mu; Stdlib QArith, Arith, Lia, ZArith,  *)
(*   Qring, Lqa, Qpower, Extraction.                                         *)
(* References. Zeilberger and Zudilin, Moscow J. Comb. Number Theory 9       *)
(*   (2020), 407-419, Lemma 2; pi transport in Local/LW0LeibSeparation.      *)
(* Constructivity. Every statement face is Set-carried (Id pins/products,    *)
(*   QltT, QleT', QeqT, piu_mu_* carriers, sigT, And, sum); Prop reasoning   *)
(*   stays inside proofs. Declared rewrites: the eight eq/le/conjunction     *)
(*   pins recast as S01_BaseRing.Id faces mirroring piu_zz_ec_q1_anchor;     *)
(*   qeq_le_l_raw, qeq_le_r_raw, abs_mult_le recast to piu_mu_QleT;          *)
(*   n2b_hcoef17_relay consumes piu_zz_hcoef17_A; supply slots Htri/Hexit    *)
(*   follow the landed q-first mirror convention, env_Htri stays p-first;    *)
(*   closures Defined via landed names and the NatLe_lift bridge; zero       *)
(*   axioms, zero admits.                                                    *)
(* Build. rocq c -native-compiler no -q -Q . "" (Rocq 9.3.0, cpu_guard).     *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import Arith.Arith Lia ZArith.
From Stdlib Require Import Qring.
From Stdlib Require Import Lqa.
From Stdlib Require Import Qpower.
From Stdlib Require Import Extraction.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S10_KVQuantTrig.
Require Import PiEnvelope.
Require Import LW0MLicBridge.
Require Import LW1PiMeasure.
Require Import Local.LW0LeibSeparation.
Require Import piu1932_tight_bound_instantiated.
Require Import piu_mu_criterion.
Require Import piu_zz_kernel_sum.
Require Import piu_zz_bridge_real.
Require Import piu_zz_e_carrier.
Require Import piu_zz_mu_assembly.
Require Import piu_zz_s2_headledger.
Require Import piu_zz_ec_escwin_nescD.
Require Import piu_zz_ec_escwin_bracket.
Require Import piu_zz_n1_linform.
Require Import piu_zz_n2c_sigma_assembly.
Require Import piu_zz_cage_constants.
Require Import piu_zz_sigma_decay.
Require Import piu_zz_nail_mu.

(* ==== Section 1. Criterion data pins (kappa, sigma span, tau) ==== *)

(* kappa decomposition and identity of the two landed kappa pins. *)
Example piu_zz_hmu_kappa_decomp :
  S01_BaseRing.Id (2 ^ 14 * 3 ^ 7)%Z 35831808%Z.
Proof. vm_compute. reflexivity. Defined.

Example piu_zz_hmu_kappa_pin :
  S01_BaseRing.Id piu_zz_ec_kappa piu_zz_mu_kappa.
Proof. reflexivity. Defined.

(* sigma = 14 pin (the 7*tau face of piu_zz_mu_assembly) and the span *)
(* reconciliation: the chain pins sigma = 12 at tau = 2, so the single *)
(* span sigma + tau = 14 carries both conventions. *)
Example piu_zz_hmu_sigma14_pin : S01_BaseRing.Id piu_zz_mu_sigma 14%nat.
Proof. reflexivity. Defined.

Example piu_zz_hmu_tau2_pin : S01_BaseRing.Id piu_zz_mu_tau 2%nat.
Proof. reflexivity. Defined.

Lemma piu_zz_hmu_span14 :
  S01_BaseRing.Id (piu_zz_ec_sigma + piu_zz_ec_tau)%nat piu_zz_mu_sigma.
Proof. reflexivity. Defined.

(* 2 * kappa * c0 = 1, vm_compute pinned (data level), in both the    *)
(* bool-reflection and the QeqT carrier of the registered pins. *)
Example piu_zz_hmu_kappa_c0_bool :
  S01_BaseRing.Id
    (Qeq_bool ((2 # 1) * (piu_zz_mu_kappa * piu_zz_c0_criterion)%Q)%Q
              (1 # 1)%Q) true.
Proof. vm_compute. reflexivity. Defined.

Lemma piu_zz_hmu_kappa_c0 :
  S02_CauchyComplete.QeqT
    ((2 # 1) * (piu_zz_mu_kappa * piu_zz_c0_criterion)%Q)%Q (1 # 1)%Q.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Lemma piu_zz_hmu_c0_inv :
  S02_CauchyComplete.QeqT
    ((1 # 1) / (2 * piu_zz_mu_kappa)%Q)%Q piu_zz_c0_criterion.
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

(* ==== Section 2. Tau-power cancellation use-faces (t = 2, t = 8) ==== *)

(* The alpha = 8 instance: the first-power exit of the rate-slot height *)
(* exponent, the tau-power-form to h^8 first-power step of the down-seat *)
(* contract. *)
Example piu_zz_hmu_qpow_inject_alpha8 : forall x y : Q,
  (0 < x)%Q -> (0 < y)%Q ->
  S02_CauchyComplete.QleT' (Qpower x (Z.of_nat 8)) (Qpower y (Z.of_nat 8))
    -> S02_CauchyComplete.QleT' x y.
Proof.
  intros x y Hx Hy H.
  assert (Ht : (1 <= 8)%nat) by lia.
  exact (piu_zz_mu_qpow_inject 8%nat x y Ht Hx Hy H).
Defined.

(* The tau = 2 instance: the chain tau value. *)
Example piu_zz_hmu_qpow_inject_tau2 : forall x y : Q,
  (0 < x)%Q -> (0 < y)%Q ->
  S02_CauchyComplete.QleT' (Qpower x (Z.of_nat 2)) (Qpower y (Z.of_nat 2))
    -> S02_CauchyComplete.QleT' x y.
Proof.
  intros x y Hx Hy H.
  assert (Ht : (1 <= 2)%nat) by lia.
  exact (piu_zz_mu_qpow_inject 2%nat x y Ht Hx Hy H).
Defined.

(* ==== Section 3. The dist_pt supply face (headline) ==== *)

(* Reverse adapter: a rate-form certificate at threshold d delivers the *)
(* pointwise certificate at the doubled threshold d + 2*ee, with the    *)
(* transport margin halved so a quarter of eps survives as ee.  This is *)
(* the converse direction of piu_zz_realcert_of_distpt. *)
Lemma piu_zz_hmu_distpt_of_realcert : forall (q d : Q),
  real_lt (real_const d) (real_metric real_pi_geom (real_const q)) ->
  sigT (fun ee : Q => And (S02_CauchyComplete.QltT 0 ee)
    (lw1m_dist_pt q ((d + (2 # 1) * ee)%Q))).
Proof.
  intros q d [eps [Heps [N HN]]].
  assert (Heps2 : S02_CauchyComplete.QltT 0 ((1 # 2) * eps)%Q).
  { apply Qlt_to_QltT.
    pose proof (QltT_to_Qlt _ _ Heps) as Hlt. lra. }
  destruct (leibsep_metric_pi_transport q ((1 # 2) * eps)%Q Heps2) as [Nr HNr].
  exists ((1 # 4) * eps)%Q.
  split.
  - apply Qlt_to_QltT.
    pose proof (QltT_to_Qlt _ _ Heps) as Hlt. lra.
  - exists (Nat.max N Nr). intros k Hk.
    assert (HkN : NatLe N k).
    { apply NatLe_lift.
      pose proof (NatLe_drop (Nat.max N Nr) k Hk) as Hmax.
      apply (Nat.le_trans N (Nat.max N Nr) k (Nat.le_max_l N Nr) Hmax). }
    assert (HkNr : NatLe Nr k).
    { apply NatLe_lift.
      pose proof (NatLe_drop (Nat.max N Nr) k Hk) as Hmax.
      apply (Nat.le_trans Nr (Nat.max N Nr) k (Nat.le_max_r N Nr) Hmax). }
    pose proof (HN k HkN) as Hlow.
    cbn [projT1 real_const] in Hlow.
    pose proof (HNr k HkNr) as Htr.
    apply Qlt_to_QltT'.
    set (P := projT1 (real_metric real_pi_geom (real_const q)) k) in *.
    set (X := Qabs ((lw0m_xL k - q)%Q)) in *.
    pose proof (QltT_to_Qlt _ _ Hlow) as HlowQ.
    pose proof (QltT_to_Qlt _ _ Htr) as HtrQ.
    (* HlowQ : eps < P - d ;  HtrQ : Qabs (P - X) < eps/2 ;  goal : d + eps/2 < X *)
    (* the Qabs band condition: -(eps/2) <= P - X <= eps/2 *)
    pose proof (proj1 (Qabs_Qle_condition (P - X)%Q ((1 # 2) * eps)%Q)
                  (Qlt_le_weak _ _ HtrQ)) as Hband.
    lra.
Defined.

(* The supply headline: the six-premise conditional chain drives the *)
(* exact landed rateslot target shape. *)
Theorem piu_zz_hmu_distpt_supply :
  forall (A B : nat -> Z) (dv : Z -> Z -> Q),
  (forall a b : Z, piu_mu_QleT 0 (dv a b)) ->
  (forall (a b p : Z) (q : nat), (1 <= q)%nat ->
     piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
       (inject_Z (Z.of_nat q) * dv a b
         + inject_Z (Z.abs b) * dv (Z.of_nat q) (- p)%Z)) ->
  (forall n : nat,
     piu_mu_and2
       (piu_mu_ZleT (Z.abs (A n)) (2 ^ Z.of_nat (piu_zz_ec_sigma * n)))
       (piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (piu_zz_ec_sigma * n)))) ->
  (forall (p : Z) (q : nat), (1 <= q)%nat ->
     sigT (fun n : nat => piu_mu_and3
       (piu_mu_QleT (inject_Z (Z.of_nat (2 * q)))
          (piu_mu_epos (piu_zz_ec_tau * n)))
       (piu_mu_ZleT 1 (Z.abs (A n * Z.of_nat q + B n * p)))
       (piu_mu_QleT (piu_mu_epos (piu_zz_ec_sigma * n) ^ Z.of_nat piu_zz_ec_tau)
          (piu_zz_ec_kappa ^ Z.of_nat piu_zz_ec_tau
            * inject_Z (Z.of_nat q)
              ^ Z.of_nat (piu_zz_ec_sigma + piu_zz_ec_tau))))) ->
  (forall n : nat,
     S02_CauchyComplete.QleT' (dv (A n) (B n)) ((13 # 400) ^ Z.of_nat n)) ->
  (forall a b : Z, (1 <= b)%Z ->
     sigT (fun K : nat => forall k : nat, (K <= k)%nat ->
       S02_CauchyComplete.QleT' (dv b (- a)%Z)
         (Qabs (inject_Z b * lw0m_xL k - inject_Z a)))) ->
  forall q : Q, (0 < q)%Q ->
  sigT (fun ee : Q => And (S02_CauchyComplete.QltT 0 ee)
    (lw1m_dist_pt q ((piu1932_ck_alpha piu_zz_c0_criterion 8 q
                      + (2 # 1) * ee)%Q))).
Proof.
  intros A B dv Hp Htri Hcoef Hesc Hcage Hexit q Hq.
  apply (piu_zz_hmu_distpt_of_realcert q).
  exact (piu_zz_ec_mu_cond A B dv Hp Htri Hcoef Hesc Hcage Hexit q Hq).
Defined.

(* Full-chain corollary: the supply reassembles to the rate-form slot   *)
(* certificate through the landed adapter, closing the two-form circuit *)
(* inside one statement. *)
Theorem piu_zz_hmu_realcert_of_chain :
  forall (A B : nat -> Z) (dv : Z -> Z -> Q),
  (forall a b : Z, piu_mu_QleT 0 (dv a b)) ->
  (forall (a b p : Z) (q : nat), (1 <= q)%nat ->
     piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
       (inject_Z (Z.of_nat q) * dv a b
         + inject_Z (Z.abs b) * dv (Z.of_nat q) (- p)%Z)) ->
  (forall n : nat,
     piu_mu_and2
       (piu_mu_ZleT (Z.abs (A n)) (2 ^ Z.of_nat (piu_zz_ec_sigma * n)))
       (piu_mu_ZleT (Z.abs (B n)) (2 ^ Z.of_nat (piu_zz_ec_sigma * n)))) ->
  (forall (p : Z) (q : nat), (1 <= q)%nat ->
     sigT (fun n : nat => piu_mu_and3
       (piu_mu_QleT (inject_Z (Z.of_nat (2 * q)))
          (piu_mu_epos (piu_zz_ec_tau * n)))
       (piu_mu_ZleT 1 (Z.abs (A n * Z.of_nat q + B n * p)))
       (piu_mu_QleT (piu_mu_epos (piu_zz_ec_sigma * n) ^ Z.of_nat piu_zz_ec_tau)
          (piu_zz_ec_kappa ^ Z.of_nat piu_zz_ec_tau
            * inject_Z (Z.of_nat q)
              ^ Z.of_nat (piu_zz_ec_sigma + piu_zz_ec_tau))))) ->
  (forall n : nat,
     S02_CauchyComplete.QleT' (dv (A n) (B n)) ((13 # 400) ^ Z.of_nat n)) ->
  (forall a b : Z, (1 <= b)%Z ->
     sigT (fun K : nat => forall k : nat, (K <= k)%nat ->
       S02_CauchyComplete.QleT' (dv b (- a)%Z)
         (Qabs (inject_Z b * lw0m_xL k - inject_Z a)))) ->
  forall q : Q, (0 < q)%Q ->
  real_lt (real_const (piu1932_ck_alpha piu_zz_c0_criterion 8 q))
          (real_metric real_pi_geom (real_const q)).
Proof.
  intros A B dv Hp Htri Hcoef Hesc Hcage Hexit q Hq.
  apply piu_zz_Hmu_rateslot_of_distpt.
  - exact Hq.
  - exact (piu_zz_hmu_distpt_supply A B dv Hp Htri Hcoef Hesc Hcage Hexit q Hq).
Defined.

(* ==== Section 4. Interface relays (first-wave meshing) ==== *)

(* A spot anchor at q = 3 beyond the q = 1 and q = 2 faces, on the      *)
(* same closed-form witness: the product of the two bool-reflection     *)
(* limbs, mirroring the landed piu_zz_ec_q1_anchor form. *)
Lemma piu_zz_hmu_n5_nescD3_limbs :
  (S01_BaseRing.Id
     (Nat.leb (2 * 3 * 3 ^ piu_zz_ec_nescD 3)%nat
              (20 ^ piu_zz_ec_nescD 3)%nat) true *
   S01_BaseRing.Id
     (Z.leb (2 ^ (Z.of_nat (17 * piu_zz_ec_nescD 3)))%Z
            (35831808 * 3 ^ 7)%Z) true)%type.
Proof. split; vm_compute; reflexivity. Defined.

(* The HescD supply contract instantiated at an abstract coefficient    *)
(* pair (the limb 2 slot stays explicit; the p-adic clearing gap stays  *)
(* an open registration slot). *)
Lemma piu_zz_hmu_n5_hescd_contract : forall (A B : nat -> Z) (p : Z) (q : nat),
  (1 <= q)%nat ->
  piu_mu_ZleT 1 (Z.abs (A (piu_zz_ec_nescD q) * Z.of_nat q
                          + B (piu_zz_ec_nescD q) * p)) ->
  piu_zz_ec_HescD_face A B p q.
Proof.
  intros A B p q Hq H2.
  exact (piu_zz_ec_HescD_of_window A B p q Hq H2).
Defined.

(* The q = 1 witness landing composed with the q = 1 forcing anchor:    *)
(* the index pin carries as an Id face, the anchor band as the landed   *)
(* product face. *)
Lemma piu_zz_hmu_n6b_q1_landing :
  (S01_BaseRing.Id (piu_zz_ec_nescD 1) 1%nat *
   (S01_BaseRing.Id (Z.leb (2 ^ 17)%Z 35831808%Z) true *
    S01_BaseRing.Id (Z.ltb 35831808%Z (2 ^ 34)%Z) true)%type)%type.
Proof.
  split.
  - vm_compute. reflexivity.
  - exact piu_zz_ec_q1_anchor.
Defined.

(* The combined head face plus the C1-branch account assembles into     *)
(* the max-form headline - the premise bundle the assembly carries      *)
(* forward. *)
Lemma piu_zz_hmu_n4_maxform_of_combined : forall (A B : nat -> Z) (s2f : nat -> Q),
  piu_zz_s2_head_combined_face A B s2f ->
  (forall n : nat,
     S02_CauchyComplete.QleT' (inject_Z 41%Z) (inject_Z (Z.of_nat n)) ->
     S02_CauchyComplete.QleT' (inject_Z (Z.of_nat n)) piu_zz_s2_w2 ->
     S02_CauchyComplete.QleT' (Qpower (s2f n) 4%Z)
       (Qpower piu_zz_s2_C1ln_hi 4%Z * inject_Z (Z.of_nat (n * n * n)))%Q) ->
  forall n : nat, (41 <= n)%nat ->
  sum (S02_CauchyComplete.QleT' (s2f n)
         (piu_zz_s2_C2ln_hi * inject_Z (Z.of_nat n))%Q)
      (S02_CauchyComplete.QleT' (Qpower (s2f n) 4%Z)
         (Qpower piu_zz_s2_C1ln_hi 4%Z
            * inject_Z (Z.of_nat (n * n * n)))%Q).
Proof.
  intros A B s2f [HA [H1 H2 H3]] HC1 n Hn.
  apply (piu_zz_s2_head_maxform s2f H1 H2 H3 HC1 n).
  apply NatLe_lift. exact Hn.
Defined.

(* The s1-length calibration relayed on the S02 carrier. *)
Lemma piu_zz_hmu_n1_s1len_relay : forall n j : nat, (18 <= n)%nat ->
  QleT' ((Z.of_nat (length (zz_Mj n j))) # 1)
        ((Z.of_nat (2 ^ (2 * n))) # 1).
Proof.
  intros n j Hn.
  exact (zz_s1_len_QleT' n j Hn).
Defined.

(* The Pell sqrt3 chain and the argmin/N0 column gap on one face        *)
(* (Set-carried product of the two faces). *)
Lemma piu_zz_hmu_n2a_chain :
  (S02_CauchyComplete.QltT (3 # 1)%Q ((1351 # 780)%Q * (1351 # 780)%Q)
   * S02_CauchyComplete.QltT (inject_Z 187) (inject_Z 1348))%type.
Proof.
  split.
  - exact piu_zz_c2_pell_sqrt3_lt_1351_780.
  - exact piu_zz_c7_argmin_lt_N0.
Defined.

(* The anchor kappa and 2*kappa*c0 faces on one face (Set-carried       *)
(* product), matching the Section 1 pins. *)
Lemma piu_zz_hmu_n2c_bank_pair :
  (S02_CauchyComplete.QeqT (inject_Z 35831808)%Q
     (inject_Z (2 ^ 14 * 3 ^ 7))%Q
   * S02_CauchyComplete.QeqT
       ((2 # 1)%Q * (35831808 # 1)%Q * (1 # 71663616)%Q)%Q (1 # 1)%Q)%type.
Proof.
  split.
  - exact piu_zz_anchor_kappa.
  - exact piu_zz_anchor_c0.
Defined.

(* The coefficient-side band slot (hcoef17 face) is the first component *)
(* of the combined head face - this relay assembles it with the three   *)
(* noise-piece slots into the combined face the assembly carries        *)
(* forward. *)
Lemma piu_zz_hmu_n2b_hcoef17_relay : forall (A B : nat -> Z) (s2f : nat -> Q),
  piu_zz_hcoef17_A A ->
  (forall n : nat,
     S02_CauchyComplete.QleT' piu_zz_s2_w1 (inject_Z (Z.of_nat n)) ->
     S02_CauchyComplete.QleT' (inject_Z (Z.of_nat n)) piu_zz_s2_w2 ->
     S02_CauchyComplete.QleT' (s2f n)
       (piu_zz_s2_C2ln_hi * inject_Z (Z.of_nat n))%Q) ->
  (forall n : nat,
     S02_CauchyComplete.QleT' piu_zz_s2_w2 (inject_Z (Z.of_nat n)) ->
     S02_CauchyComplete.QleT' (inject_Z (Z.of_nat n)) piu_zz_s2_w3 ->
     S02_CauchyComplete.QleT' (s2f n)
       (piu_zz_s2_C2ln_hi * inject_Z (Z.of_nat n))%Q) ->
  (forall n : nat,
     S02_CauchyComplete.QleT' piu_zz_s2_w3 (inject_Z (Z.of_nat n)) ->
     S02_CauchyComplete.QleT' (s2f n)
       (piu_zz_s2_C2ln_hi * inject_Z (Z.of_nat n))%Q) ->
  piu_zz_s2_head_combined_face A B s2f.
Proof.
  intros A B s2f HA H1 H2 H3.
  apply piu_mu_and2_i.
  - exact HA.
  - apply piu_mu_and3_i.
    + exact H1.
    + exact H2.
    + exact H3.
Defined.

(* ==== Section 5. Envelope carrier ==== *)

(* A concrete Q-valued carrier satisfying Hp and the revised-form Htri
   of piu_mu_criterion.  The modulus m(a,b) := pie_modulus (1/(|b|+1))
   is a computable pie_modulus-shaped function; the carrier value
   U(a,b) := |a + b*xL_m| + |b|*e_m is a computable Q-valued upper
   envelope of the true residual |a + b*pi_L| uniformly over the whole
   tail k >= m, through lw0m_tail_bounded_pi.  The triangle identity
   a*q + b*p = q*(a + b*xL_k) + b*(p - q*xL_k), taken at the join index
   k = max(m(a,b), m(-p,q)) of the two moduli, together with the two
   tail windows |xL_k - xL_m| < e_m and |xL_k - xL_m'| < e_m' yields
   exactly the revised-form Htri bound
   |a*q + b*p| <= q*U(a,b) + |b|*U(-p,q).
   Every Qeq transport below goes through the dedicated carrier lemmas
   (qeq_le_l/qeq_le_r/Qeq_trans at the Prop layer, abs_congr at the Z
   level); no Qeq term is ever rewritten under a Qle goal. *)

Definition piu_zz_env_modulus (a b : Z) : nat :=
  pie_modulus ((1 # 1) / inject_Z (Z.abs b + 1)).

Definition piu_zz_env_dval (a b : Z) : Q :=
  Qabs (inject_Z a + inject_Z b * lw0m_xL (piu_zz_env_modulus a b))
  + inject_Z (Z.abs b) * lw0m_e (piu_zz_env_modulus a b).

Lemma piu_zz_env_injZ_abs : forall z : Z,
  piu_mu_QeqT (Qabs (inject_Z z)) (inject_Z (Z.abs z)).
Proof.
  intros z. apply piu_mu_QeqT_i. unfold inject_Z. symmetry. apply Zabs_Qabs.
Defined.

Lemma piu_zz_env_injZ_nonneg : forall z : Z, (0 <= z)%Z ->
  piu_mu_QleT 0 (inject_Z z).
Proof.
  intros z Hz. apply piu_mu_QleT_i.
  change (inject_Z 0 <= inject_Z z)%Q. rewrite <- Zle_Qle. exact Hz.
Defined.

Lemma piu_zz_env_mult_le_l : forall x y z : Q,
  piu_mu_QleT x y -> piu_mu_QleT 0 z -> piu_mu_QleT (z * x) (z * y).
Proof.
  intros x y z Hxy H0z.
  destruct Hxy as [Hxy]. destruct H0z as [H0z].
  apply piu_mu_QleT_i.
  rewrite (Qmult_comm z x). rewrite (Qmult_comm z y).
  exact (Qmult_le_compat_r x y z Hxy H0z).
Defined.

Lemma piu_zz_env_le_plus_r : forall x y : Q,
  piu_mu_QleT 0 y -> piu_mu_QleT x (x + y).
Proof.
  intros x y H. destruct H as [H].
  apply piu_mu_QleT_i. lra.
Defined.

Lemma piu_zz_env_e_pos : forall k : nat, piu_mu_QltT 0 (lw0m_e k).
Proof.
  intros k. apply piu_mu_QltT_i. unfold lw0m_e.
  apply (Qmult_lt_0_compat 5 (pie_mag k)).
  - unfold Qlt. simpl. lia.
  - exact (QltT_to_Qlt _ _ (pie_mag_pos k)).
Defined.

Lemma piu_zz_env_qeq_le_l : forall x y : Q,
  piu_mu_QeqT x y -> piu_mu_QleT x y.
Proof.
  intros x y H. destruct H as [H].
  apply piu_mu_QleT_i.
  unfold Qeq in H. unfold Qle.
  rewrite H. apply Z.le_refl.
Defined.

Lemma piu_zz_env_qeq_le_r : forall x y : Q,
  piu_mu_QeqT x y -> piu_mu_QleT y x.
Proof.
  intros x y H. destruct H as [H].
  apply piu_mu_QleT_i.
  unfold Qeq in H. unfold Qle.
  rewrite <- H. apply Z.le_refl.
Defined.

Lemma piu_zz_env_qeq_le_l_raw : forall x y : Q,
  x == y -> piu_mu_QleT x y.
Proof.
  intros x y H.
  apply piu_mu_QleT_i.
  unfold Qeq in H. unfold Qle.
  rewrite H. apply Z.le_refl.
Defined.

Lemma piu_zz_env_qeq_le_r_raw : forall x y : Q,
  x == y -> piu_mu_QleT y x.
Proof.
  intros x y H.
  apply piu_mu_QleT_i.
  unfold Qeq in H. unfold Qle.
  rewrite <- H. apply Z.le_refl.
Defined.

Lemma piu_zz_env_qeq_sym : forall x y : Q,
  piu_mu_QeqT x y -> piu_mu_QeqT y x.
Proof.
  intros x y H. destruct H as [H].
  apply piu_mu_QeqT_i. exact (Qeq_sym _ _ H).
Defined.

Lemma piu_zz_env_qeq_trans : forall x y z : Q,
  piu_mu_QeqT x y -> piu_mu_QeqT y z -> piu_mu_QeqT x z.
Proof.
  intros x y z H1 H2. destruct H1 as [H1]. destruct H2 as [H2].
  apply piu_mu_QeqT_i. exact (Qeq_trans _ _ _ H1 H2).
Defined.

Lemma piu_zz_env_abs_mult : forall u v : Q,
  piu_mu_QeqT (Qabs (u * v)) (Qabs u * Qabs v).
Proof.
  intros u v. apply piu_mu_QeqT_i. apply Qabs_Qmult.
Defined.

Lemma piu_zz_env_abs_mult_le : forall u v : Q,
  piu_mu_QleT (Qabs (u * v)) (Qabs u * Qabs v).
Proof.
  intros u v. exact (piu_zz_env_qeq_le_l_raw _ _ (Qabs_Qmult u v)).
Defined.

Lemma piu_zz_env_abs_opp : forall x : Q,
  piu_mu_QeqT (Qabs (- x)) (Qabs x).
Proof.
  intros x. apply piu_mu_QeqT_i. apply Qabs_opp.
Defined.

Lemma piu_zz_env_qabs_qpos : forall q : nat,
  piu_mu_QeqT (Qabs (inject_Z (Z.of_nat q))) (inject_Z (Z.of_nat q)).
Proof.
  intros q. apply piu_mu_QeqT_i.
  assert (HidQ : inject_Z (Z.abs (Z.of_nat q)) == inject_Z (Z.of_nat q))
    by (apply (proj2 (inject_Z_injective _ _));
        apply Z.abs_eq; apply Nat2Z.is_nonneg).
  destruct (piu_zz_env_injZ_abs (Z.of_nat q)) as [H1].
  exact (Qeq_trans _ _ _ H1 HidQ).
Defined.

(* Qabs respects Qeq; proved at the Z level: destruct the record so
   every projection reduces by iota, then Z.abs_mul and the positivity
   of denominators close the equation by conversion. *)
Lemma piu_zz_env_abs_congr : forall x y : Q,
  piu_mu_QeqT x y -> piu_mu_QeqT (Qabs x) (Qabs y).
Proof.
  intros x y Hxy. destruct Hxy as [Hxy].
  destruct x as [nx dx]. destruct y as [ny dy].
  apply piu_mu_QeqT_i. unfold Qeq.
  cbn [Qnum Qden Qabs] in Hxy |- *.
  pose proof (f_equal Z.abs Hxy) as H0.
  rewrite !Z.abs_mul in H0.
  exact H0.
Defined.

(* |X| <= B transports along X == Y at the Qabs argument, through the
   two-sided conditional shape of Qabs_Qle_condition. *)
Lemma piu_zz_env_abs_le_congr : forall X Y B : Q,
  piu_mu_QeqT X Y -> piu_mu_QleT (Qabs Y) B -> piu_mu_QleT (Qabs X) B.
Proof.
  intros X Y B HXY HYB.
  apply piu_mu_QleT_i.
  destruct HYB as [HYB].
  destruct (proj1 (Qabs_Qle_condition Y B) HYB) as [Hle1 Hle2].
  apply (proj2 (Qabs_Qle_condition X B)).
  destruct (piu_zz_env_qeq_le_r X Y HXY) as [HYX].
  destruct (piu_zz_env_qeq_le_l X Y HXY) as [HXYle].
  split.
  + exact (Qle_trans (- B) Y X Hle1 HYX).
  + exact (Qle_trans X Y B HXYle Hle2).
Defined.

(* Hp face of the carrier, verbatim the Hp premise shape of
   piu_mu_criterion at dval := piu_zz_env_dval. *)
Theorem piu_zz_env_Hp : forall a b : Z, piu_mu_QleT 0 (piu_zz_env_dval a b).
Proof.
  intros a b.
  apply piu_mu_QleT_i.
  unfold piu_zz_env_dval.
  apply (Qle_trans 0 (Qabs (inject_Z a + inject_Z b * lw0m_xL (piu_zz_env_modulus a b)))).
  - apply Qabs_nonneg.
  - apply piu_zz_env_le_plus_r.
    apply piu_mu_QleT_i.
    apply Qmult_le_0_compat.
    * destruct (piu_zz_env_injZ_nonneg (Z.abs b) (Z.abs_nonneg b)) as [Hb0]. exact Hb0.
    * destruct (piu_zz_env_e_pos (piu_zz_env_modulus a b)) as [Hlt0].
      apply Qlt_le_weak. exact Hlt0.
Defined.

(* Revised-form Htri face of the carrier, verbatim the revised Htri
   premise shape of piu_mu_criterion at dval := piu_zz_env_dval
   (second slot carries |b|*dval(-p,q)). *)
Theorem piu_zz_env_Htri : forall (a b p : Z) (q : nat), (1 <= q)%nat ->
  piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
    ((inject_Z (Z.of_nat q) * piu_zz_env_dval a b
      + inject_Z (Z.abs b) * piu_zz_env_dval (- p) (Z.of_nat q))%Q).
Proof.
  intros a b p q Hq.
  assert (Hm1 : (1 <= piu_zz_env_modulus a b)%nat)
    by (unfold piu_zz_env_modulus, pie_modulus; apply Nat.lt_0_succ).
  assert (Hm'1 : (1 <= piu_zz_env_modulus (- p) (Z.of_nat q))%nat)
    by (unfold piu_zz_env_modulus, pie_modulus; apply Nat.lt_0_succ).
  pose proof (QltT_to_Qlt _ _
    (lw0m_tail_bounded_pi (piu_zz_env_modulus a b)
      (Nat.max (piu_zz_env_modulus a b) (piu_zz_env_modulus (- p) (Z.of_nat q)))
      Hm1 (Nat.le_max_l _ _))) as Htw1.
  pose proof (QltT_to_Qlt _ _
    (lw0m_tail_bounded_pi (piu_zz_env_modulus (- p) (Z.of_nat q))
      (Nat.max (piu_zz_env_modulus a b) (piu_zz_env_modulus (- p) (Z.of_nat q)))
      Hm'1 (Nat.le_max_r _ _))) as Htw2.
  apply piu_mu_QleT_i.
  unfold piu_zz_env_dval.
  set (m := piu_zz_env_modulus a b).
  set (m' := piu_zz_env_modulus (- p) (Z.of_nat q)).
  set (k := Nat.max m m').
  set (qQ := inject_Z (Z.of_nat q)).
  set (bQ := inject_Z b).
  set (pQ := inject_Z p).
  assert (HabsL : piu_mu_QeqT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
                   (Qabs (inject_Z a * qQ + bQ * pQ))).
  { assert (Hm13 : piu_mu_QeqT (inject_Z (a * Z.of_nat q + b * p))
                     (inject_Z a * qQ + bQ * pQ)).
    { apply piu_mu_QeqT_i.
      rewrite inject_Z_plus.
      rewrite (inject_Z_mult a (Z.of_nat q)).
      rewrite (inject_Z_mult b p).
      apply (Qeq_refl _). }
    exact (piu_zz_env_qeq_trans _ _ _
      (piu_zz_env_qeq_sym _ _ (piu_zz_env_injZ_abs (a * Z.of_nat q + b * p)))
      (piu_zz_env_abs_congr _ _ Hm13)). }
  assert (HtriEq : piu_mu_QeqT (inject_Z a * qQ + bQ * pQ)
                    (qQ * (inject_Z a + bQ * lw0m_xL k)
                     + (- bQ) * (inject_Z (- p) + qQ * lw0m_xL k))).
  { apply piu_mu_QeqT_i. unfold qQ, bQ, pQ. rewrite inject_Z_opp. lra. }
  assert (Htri1 : piu_mu_QleT (Qabs (qQ * (inject_Z a + bQ * lw0m_xL k))
                                + Qabs ((- bQ) * (inject_Z (- p) + qQ * lw0m_xL k)))
                  (qQ * Qabs (inject_Z a + bQ * lw0m_xL k)
                   + inject_Z (Z.abs b) * Qabs (inject_Z (- p) + qQ * lw0m_xL k))).
  { apply piu_mu_QleT_i.
    apply Qplus_le_compat.
    - apply (Qle_trans (Qabs (qQ * (inject_Z a + bQ * lw0m_xL k)))
             (Qabs qQ * Qabs (inject_Z a + bQ * lw0m_xL k))).
      + destruct (piu_zz_env_abs_mult_le qQ
            (inject_Z a + bQ * lw0m_xL k)) as [Hab].
        exact Hab.
      + apply (Qmult_le_compat_r (Qabs qQ) qQ
             (Qabs (inject_Z a + bQ * lw0m_xL k))).
        * destruct (piu_zz_env_qabs_qpos q) as [HqQ].
          destruct (piu_zz_env_qeq_le_l_raw _ _ HqQ) as [HqQle].
          exact HqQle.
        * apply piu_mu_QleT_i. apply Qabs_nonneg.
    - apply (Qle_trans (Qabs ((- bQ) * (inject_Z (- p) + qQ * lw0m_xL k)))
             (Qabs (- bQ) * Qabs (inject_Z (- p) + qQ * lw0m_xL k))).
      + destruct (piu_zz_env_abs_mult_le (- bQ)
            (inject_Z (- p) + qQ * lw0m_xL k)) as [Hab].
        exact Hab.
      + apply (Qmult_le_compat_r (Qabs (- bQ)) (inject_Z (Z.abs b))
             (Qabs (inject_Z (- p) + qQ * lw0m_xL k))).
        * apply (Qle_trans (Qabs (- bQ)) (Qabs bQ)).
          -- destruct (piu_zz_env_abs_opp bQ) as [Ho].
             destruct (piu_zz_env_qeq_le_l_raw _ _ Ho) as [Hole].
             exact Hole.
          -- destruct (piu_zz_env_injZ_abs b) as [Hb].
             destruct (piu_zz_env_qeq_le_l_raw _ _ Hb) as [Hble].
             exact Hble.
        * apply piu_mu_QleT_i. apply Qabs_nonneg. }
  assert (Htri1c : piu_mu_QleT (Qabs (qQ * (inject_Z a + bQ * lw0m_xL k)
                                  + (- bQ) * (inject_Z (- p) + qQ * lw0m_xL k)))
                  (qQ * Qabs (inject_Z a + bQ * lw0m_xL k)
                   + inject_Z (Z.abs b) * Qabs (inject_Z (- p) + qQ * lw0m_xL k))).
  { apply piu_mu_QleT_i.
    apply (Qle_trans _ (Qabs (qQ * (inject_Z a + bQ * lw0m_xL k))
            + Qabs ((- bQ) * (inject_Z (- p) + qQ * lw0m_xL k)))).
    - apply Qabs_triangle.
    - destruct Htri1 as [Htri1p]. exact Htri1p. }
  assert (Htri0 : piu_mu_QleT (Qabs (inject_Z a * qQ + bQ * pQ))
                  (qQ * Qabs (inject_Z a + bQ * lw0m_xL k)
                   + inject_Z (Z.abs b) * Qabs (inject_Z (- p) + qQ * lw0m_xL k)))
    by exact (piu_zz_env_abs_le_congr _ _ _ HtriEq Htri1c).
  assert (HX1Eq : piu_mu_QeqT (inject_Z a + bQ * lw0m_xL k)
                   ((inject_Z a + bQ * lw0m_xL m)
                    + bQ * (lw0m_xL k - lw0m_xL m))).
  { apply piu_mu_QeqT_i. lra. }
  assert (HX1win : piu_mu_QleT (Qabs ((inject_Z a + bQ * lw0m_xL m)
                                       + bQ * (lw0m_xL k - lw0m_xL m)))
                  (Qabs (inject_Z a + bQ * lw0m_xL m)
                   + inject_Z (Z.abs b) * lw0m_e m)).
  { apply piu_mu_QleT_i.
    apply (Qle_trans _ (Qabs (inject_Z a + bQ * lw0m_xL m)
            + Qabs (bQ * (lw0m_xL k - lw0m_xL m)))).
    - apply Qabs_triangle.
    - apply Qplus_le_compat.
      + apply Qle_refl.
      + apply (Qle_trans (Qabs (bQ * (lw0m_xL k - lw0m_xL m)))
               (Qabs bQ * Qabs (lw0m_xL k - lw0m_xL m))).
        * destruct (piu_zz_env_abs_mult_le bQ (lw0m_xL k - lw0m_xL m))
            as [Hab].
          exact Hab.
        * apply (Qle_trans _ (inject_Z (Z.abs b)
                                * Qabs (lw0m_xL k - lw0m_xL m))).
          -- apply (Qmult_le_compat_r (Qabs bQ) (inject_Z (Z.abs b))
                  (Qabs (lw0m_xL k - lw0m_xL m))).
             ++ destruct (piu_zz_env_injZ_abs b) as [Hb].
                destruct (piu_zz_env_qeq_le_l_raw _ _ Hb) as [Hble].
                exact Hble.
             ++ apply piu_mu_QleT_i. apply Qabs_nonneg.
          -- apply (piu_zz_env_mult_le_l _ _ _).
             ++ apply piu_mu_QleT_i. apply Qlt_le_weak. exact Htw1.
             ++ exact (piu_zz_env_injZ_nonneg (Z.abs b) (Z.abs_nonneg b)). }
  assert (HX1 : piu_mu_QleT (qQ * Qabs (inject_Z a + bQ * lw0m_xL k))
                (qQ * (Qabs (inject_Z a + bQ * lw0m_xL m)
                 + inject_Z (Z.abs b) * lw0m_e m))).
  { apply (piu_zz_env_mult_le_l _ _ _).
    - exact (piu_zz_env_abs_le_congr _ _ _ HX1Eq HX1win).
    - destruct (piu_zz_env_injZ_nonneg (Z.of_nat q) (Nat2Z.is_nonneg q))
        as [Hq0].
      exact (piu_mu_QleT_i _ _ Hq0). }
  assert (HX2Eq : piu_mu_QeqT (inject_Z (- p) + qQ * lw0m_xL k)
                   ((inject_Z (- p) + qQ * lw0m_xL m')
                    + qQ * (lw0m_xL k - lw0m_xL m'))).
  { apply piu_mu_QeqT_i. lra. }
  assert (HX2win : piu_mu_QleT (Qabs ((inject_Z (- p) + qQ * lw0m_xL m')
                                       + qQ * (lw0m_xL k - lw0m_xL m')))
                  (Qabs (inject_Z (- p) + qQ * lw0m_xL m')
                   + inject_Z (Z.abs (Z.of_nat q)) * lw0m_e m')).
  { apply piu_mu_QleT_i.
    apply (Qle_trans _ (Qabs (inject_Z (- p) + qQ * lw0m_xL m')
            + Qabs (qQ * (lw0m_xL k - lw0m_xL m')))).
    - apply Qabs_triangle.
    - apply Qplus_le_compat.
      + apply Qle_refl.
      + apply (Qle_trans (Qabs (qQ * (lw0m_xL k - lw0m_xL m')))
               (Qabs qQ * Qabs (lw0m_xL k - lw0m_xL m'))).
        * destruct (piu_zz_env_abs_mult_le qQ (lw0m_xL k - lw0m_xL m'))
            as [Hab].
          exact Hab.
        * apply (Qle_trans _ (inject_Z (Z.abs (Z.of_nat q))
                                * Qabs (lw0m_xL k - lw0m_xL m'))).
          -- apply (Qmult_le_compat_r (Qabs qQ)
                  (inject_Z (Z.abs (Z.of_nat q)))
                  (Qabs (lw0m_xL k - lw0m_xL m'))).
             ++ destruct (piu_zz_env_injZ_abs (Z.of_nat q)) as [HqZ].
                destruct (piu_zz_env_qeq_le_l_raw _ _ HqZ) as [HqZle].
                exact HqZle.
             ++ apply piu_mu_QleT_i. apply Qabs_nonneg.
          -- apply (piu_zz_env_mult_le_l _ _ _).
             ++ apply piu_mu_QleT_i. apply Qlt_le_weak. exact Htw2.
             ++ exact (piu_zz_env_injZ_nonneg (Z.abs (Z.of_nat q))
                        (Z.abs_nonneg (Z.of_nat q))). }
  assert (HX2 : piu_mu_QleT (inject_Z (Z.abs b)
                                * Qabs (inject_Z (- p) + qQ * lw0m_xL k))
                (inject_Z (Z.abs b) * (Qabs (inject_Z (- p) + qQ * lw0m_xL m')
                 + inject_Z (Z.abs (Z.of_nat q)) * lw0m_e m'))).
  { apply (piu_zz_env_mult_le_l _ _ _).
    - exact (piu_zz_env_abs_le_congr _ _ _ HX2Eq HX2win).
    - destruct (piu_zz_env_injZ_nonneg (Z.abs b) (Z.abs_nonneg b))
        as [Hb0].
      exact (piu_mu_QleT_i _ _ Hb0). }
  apply (Qle_trans _ (Qabs (inject_Z a * qQ + bQ * pQ))).
  - destruct HabsL as [HabsLp].
    destruct (piu_zz_env_qeq_le_l_raw _ _ HabsLp) as [HabsLle].
    exact HabsLle.
  - apply (Qle_trans _ (qQ * Qabs (inject_Z a + bQ * lw0m_xL k)
          + inject_Z (Z.abs b) * Qabs (inject_Z (- p) + qQ * lw0m_xL k))).
    + destruct Htri0 as [Htri0p]. exact Htri0p.
    + apply Qplus_le_compat;
        [destruct HX1 as [HX1p]; exact HX1p
        |destruct HX2 as [HX2p]; exact HX2p].
Defined.

(* Concrete Q-value witness: the envelope value at (a,b) = (-1,1),
   with modulus m(-1,1) = 9, is the exact rational
   393169913342246/166966608033225 (machine-computed and closed by
   vm_compute), and it dominates the rational bound 2. *)
Example piu_zz_env_dval_pin_small :
  S02_CauchyComplete.QeqT (piu_zz_env_dval (- 1) 1)
    ((393169913342246 # 166966608033225)%Q).
Proof. apply qeq_imp_qeqT. vm_compute. reflexivity. Defined.

Example piu_zz_env_dval_lower_pin :
  piu_mu_QleT ((2 # 1)%Q) (piu_zz_env_dval (- 1) 1).
Proof. apply piu_mu_QleT_i.
  assert (Hlt : ((2 # 1) < piu_zz_env_dval (- 1) 1)%Q)
    by (vm_compute; reflexivity).
  apply Qlt_le_weak. exact Hlt.
Defined.

(* ==== Section 6. Audit ==== *)

Print Assumptions piu_zz_hmu_kappa_decomp.
Print Assumptions piu_zz_hmu_kappa_pin.
Print Assumptions piu_zz_hmu_sigma14_pin.
Print Assumptions piu_zz_hmu_tau2_pin.
Print Assumptions piu_zz_hmu_span14.
Print Assumptions piu_zz_hmu_kappa_c0_bool.
Print Assumptions piu_zz_hmu_kappa_c0.
Print Assumptions piu_zz_hmu_c0_inv.
Print Assumptions piu_zz_hmu_qpow_inject_alpha8.
Print Assumptions piu_zz_hmu_qpow_inject_tau2.
Print Assumptions piu_zz_hmu_distpt_of_realcert.
Print Assumptions piu_zz_hmu_distpt_supply.
Print Assumptions piu_zz_hmu_realcert_of_chain.
Print Assumptions piu_zz_hmu_n5_nescD3_limbs.
Print Assumptions piu_zz_hmu_n5_hescd_contract.
Print Assumptions piu_zz_hmu_n6b_q1_landing.
Print Assumptions piu_zz_hmu_n4_maxform_of_combined.
Print Assumptions piu_zz_hmu_n1_s1len_relay.
Print Assumptions piu_zz_hmu_n2a_chain.
Print Assumptions piu_zz_hmu_n2c_bank_pair.
Print Assumptions piu_zz_hmu_n2b_hcoef17_relay.
Print Assumptions piu_zz_env_modulus.
Print Assumptions piu_zz_env_dval.
Print Assumptions piu_zz_env_Hp.
Print Assumptions piu_zz_env_Htri.
Print Assumptions piu_zz_env_dval_pin_small.
Print Assumptions piu_zz_env_dval_lower_pin.

(* Extraction differential: the named values and Set-carried statements *)
(* compile to OCaml with no Obj.magic and no lost names. *)
Extraction "piu_zz_hmu_distpt_supply_ext" piu_zz_hmu_kappa_c0 piu_zz_hmu_c0_inv
  piu_zz_env_modulus piu_zz_env_dval piu_zz_env_dval_pin_small
  piu_zz_hmu_qpow_inject_alpha8 piu_zz_hmu_qpow_inject_tau2
  piu_zz_hmu_distpt_of_realcert piu_zz_hmu_distpt_supply
  piu_zz_hmu_realcert_of_chain piu_zz_hmu_n5_hescd_contract
  piu_zz_hmu_n4_maxform_of_combined.
