(* planb3_g2_htri_22_7.v - the anchor triangle obligation at the
   rational anchor 22/7, discharged (WREPAIR-2).
   Mission. Discharge the anchor-parametric design debt face
     planb3_g2_htri_face at xpi = 22/7: the anchor triangle
     consistency obligation
     |a*q + b*p| <= q*|a + b*xpi| + |b|*|-p + q*xpi|
     holds for all (a,b,p,q) with 1 <= q, and the born x = 1 carrier
     proof planb3_dv_htri proves it at every rational anchor, since
     its exact identity and Qabs_triangle argument never use the
     anchor value.  This registers the examined premise face of the
     vacuity sentinel sub-face (c).1 as a true obligation: no
     counterinstance shape refutes it, the premise set of that
     sub-face is consistent, and the jointly unsatisfiable vacuity
     family is the carrier-slot faces only (abstract dv/dval premise
     interfaces), never this anchor face.
   Dependencies. S02_CauchyComplete (qeqT_imp_qeq); piu_mu_criterion
     (piu_mu_QleT); planb3_g1_g2_design (planb3_g2_htri_face,
     planb3_dv_anchor, planb3_qabs_inj_nat, planb3_inj_zabs_qabs);
     Stdlib QArith.QArith, QArith.Qabs, Qring, ZArith, Arith.Arith,
     Lia, Lqa.
   References. planb3_g1_g2_design.v:76-106 (planb3_dv_htri, the
     x = 1 proof transcribed here with the anchor threaded through);
     :115-116 (planb3_dv_anchor); :129-133 (the discharged face);
     vacuity_face_c.v:76-91 (the examined sentinel sub-face whose
     premise face this theorem closes).
   Constructivity. Set-carried statement (piu_mu_QleT); premise-free
     throughout; the examined files are consumed compiled and
     read-only.
   Build. coqc -q -native-compiler no -Q <live root> ""
     planb3_g2_htri_22_7.v (Rocq 9.3.0). *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import Qring.
From Stdlib Require Import ZArith Arith.Arith Lia.
From Stdlib Require Import Lqa.
Require Import S02_CauchyComplete.
Require Import piu_mu_criterion.
Require Import planb3_g1_g2_design.

Theorem planb3_g2_htri_22_7 : planb3_g2_htri_face (22 # 7)%Q.
Proof.
  intros a b p q Hq.
  apply piu_mu_QleT_i.
  unfold planb3_dv_anchor.
  rewrite (qeqT_imp_qeq _ _
    (planb3_inj_zabs_qabs (a * Z.of_nat q + b * p))).
  assert (Habsb : (Qabs (inject_Z (- b)) == inject_Z (Z.abs b))%Q).
  { unfold Qabs, inject_Z. rewrite Z.abs_opp. apply Qeq_refl. }
  assert (Hid : inject_Z (a * Z.of_nat q + b * p)
                == (inject_Z (Z.of_nat q)
                      * (inject_Z a + inject_Z b * (22 # 7)%Q)
                    + inject_Z (- b)
                      * (inject_Z (- p)%Z
                          + inject_Z (Z.of_nat q) * (22 # 7)%Q))%Q).
  { unfold inject_Z, Qplus, Qminus, Qmult, Qeq. cbn. ring. }
  rewrite Hid.
  pose proof (Qabs_triangle
    (inject_Z (Z.of_nat q) * (inject_Z a + inject_Z b * (22 # 7)%Q))
    (inject_Z (- b)
      * (inject_Z (- p)%Z + inject_Z (Z.of_nat q) * (22 # 7)%Q)))
    as Htri0.
  apply (Qle_trans _
    (Qabs (inject_Z (Z.of_nat q)
             * (inject_Z a + inject_Z b * (22 # 7)%Q))
     + Qabs (inject_Z (- b)
             * (inject_Z (- p)%Z
                 + inject_Z (Z.of_nat q) * (22 # 7)%Q)))%Q).
  - exact Htri0.
  - rewrite (Qabs_Qmult (inject_Z (Z.of_nat q))
               (inject_Z a + inject_Z b * (22 # 7)%Q)).
    rewrite (qeqT_imp_qeq _ _ (planb3_qabs_inj_nat q)).
    rewrite (Qabs_Qmult (inject_Z (- b))
               (inject_Z (- p)%Z + inject_Z (Z.of_nat q) * (22 # 7)%Q)).
    rewrite Habsb.
    apply Qle_refl.
Qed.

Print Assumptions planb3_g2_htri_22_7.
