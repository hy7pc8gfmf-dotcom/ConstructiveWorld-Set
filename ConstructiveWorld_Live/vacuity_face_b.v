(* vacuity_face_b.v - gate8 vacuity probe, face (b).
   Probe contract.  COMPILE-TO-CONFIRM PROBE.  The probe attempts a
     contradiction against the five-premise consumption face
     planb_b_mubound_zerotouch.  A successful compile is the machine
     verdict that the examined premise interface is jointly
     unsatisfiable (vacuous): no carrier dval meets its five premises
     together.  A kernel rejection of the attempt is the standing
     evidence that the interface resists this refutation shape.  The
     transcription below is type-checked against the shipped premise
     slots by the machine bite, so the attempt targets the real
     interface, not a strawman.
   Mission.  Refute the five-premise consumption face
     planb_b_mubound_zerotouch
     (planb1_hcage_zerotouch_prescription.v:427-437) at face (b): the
     shipped-form Htri (second residual slot
     dval (Z.of_nat q) (- p), premise piu_mu_NleT 1 q) joint with
     planb_b_hval_direct (:399-401) at the calibration pair
     planb3_g1_A / planb3_g1_B.  The Htri instance
     (a,b,p,q) = (22544,-7176,7176,22544) reads
     456736960 <= 22544 * dval 22544 (-7176)
                  + 7176 * dval (Z.of_nat 22544) (-7176),
     i.e. both residual slots name the one atom
     w := dval 22544 (-7176), while planb_b_hval_direct at n = 1 gives
     w * 4 <= 1; the readout (456736960 <= 29720 * w, 4 * w <= 1)
     closes, so Empty_set follows and the five premises are jointly
     unsatisfiable for every carrier dval.
   Dependencies.  S02_CauchyComplete, piu_mu_criterion (world closure,
     resolved from the compiled vo tree); planb3_g1_calib and
     planb1_hcage_zerotouch_prescription (tracked Live-tree sources).
   References.  planb1_hcage_zerotouch_prescription.v:427-437 (the
     five-premise zero-touch face, Htri slots :432-435); :399-401
     (planb_b_hval_direct); piu_mu_criterion.v:169-172 (Htri
     verbatim).
   Constructivity.  Set-carried statements only (piu_mu_QleT, sigT);
     premise-free throughout; the examined files are consumed compiled
     (read-only), never modified.
   Build.  coqc -q -native-compiler no -Q <live root> ""
     vacuity_face_b.v (Rocq 9.3.0). *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import Qring.
From Stdlib Require Import ZArith Arith.Arith Lia.
From Stdlib Require Import Lqa.
Require Import S02_CauchyComplete.
Require Import piu_mu_criterion.
Require Import planb3_g1_calib.
Require Import planb1_hcage_zerotouch_prescription.

(* ==== The verbatim shipped form (examined file
       planb1_hcage_zerotouch_prescription.v:432-435). ==== *)

Definition vac_b_Htri_written (dval : Z -> Z -> Q) : Set :=
  forall (a b p : Z) (q : nat), piu_mu_NleT 1 q ->
    piu_mu_QleT (inject_Z (Z.abs (a * Z.of_nat q + b * p)))
      ((inject_Z (Z.of_nat q) * dval a b
        + inject_Z (Z.abs b) * dval (Z.of_nat q) (- p)%Z)%Q).

(* ==== Machine bite: the transcribed form type-checks against the
       actual premise slot of the compiled consumption face
       planb_b_mubound_zerotouch (:432-435), i.e. the attempt targets
       the real shipped interface, not a strawman. ==== *)

Check (fun (A B : nat -> Z) (dval : Z -> Z -> Q)
         (Hp : forall a b : Z, piu_mu_QleT 0 (dval a b))
         (Hc : planb_b_hcoef17 A B)
         (Hv : planb_b_hval_direct A B dval)
         (Ht : vac_b_Htri_written dval)
         (He : planb_b_hesc17 A B dval) =>
       planb_b_mubound_zerotouch A B dval Hp Hc Hv Ht He).

(* ==== Arithmetic ground faces (documentary pins). ==== *)

Example vac_b_A1 : planb3_g1_A 1 = 22544%Z.
Proof. reflexivity. Qed.

Example vac_b_B1 : planb3_g1_B 1 = (-7176)%Z.
Proof. reflexivity. Qed.

Example vac_b_sum : 22544 + 7176 = 29720.
Proof. reflexivity. Qed.

Example vac_b_456736960 :
  inject_Z (Z.abs (22544 * 22544 + (-7176) * 7176)) = (456736960 # 1)%Q.
Proof. reflexivity. Qed.

(* ==== Face (b): the refutation attempt. ==== *)

Theorem vac_b_face_empty :
  forall dval : Z -> Z -> Q,
  vac_b_Htri_written dval ->
  planb_b_hval_direct planb3_g1_A planb3_g1_B dval ->
  Empty_set.
Proof.
  intros dval Htri Hv.
  assert (Hqn : (1 <= 22544)%nat)
    by (apply (proj1 (Nat.leb_le 1 22544)); vm_compute; reflexivity).
  assert (Hq : piu_mu_NleT 1 22544) by (apply piu_mu_NleT_i; exact Hqn).
  destruct (Htri (planb3_g1_A 1%nat) (planb3_g1_B 1%nat) 7176%Z
                 22544%nat Hq) as [Hle].
  assert (EA : planb3_g1_A 1 = 22544%Z) by reflexivity.
  assert (EB : planb3_g1_B 1 = (-7176)%Z) by reflexivity.
  rewrite EA, EB in Hle.
  assert (Eq : Z.of_nat 22544 = 22544%Z) by reflexivity.
  rewrite Eq in Hle.
  assert (EL : inject_Z (Z.abs (22544 * 22544 + (-7176) * 7176))
               = (456736960 # 1)%Q) by reflexivity.
  assert (EI : inject_Z 22544 = (22544 # 1)%Q) by reflexivity.
  assert (EAbB : inject_Z (Z.abs (-7176)) = (7176 # 1)%Q) by reflexivity.
  rewrite EL, EI, EAbB in Hle.
  (* fold the Z.opp form of the second slot into the negative-literal
     form shared with the first slot and with the hval atom *)
  assert (Ev : dval 22544%Z (- (7176))%Z = dval 22544%Z (-7176)%Z)
    by reflexivity.
  rewrite Ev in Hle.
  (* Hle : (456736960#1) <= (22544#1)*w + (7176#1)*w, both residual
     slots naming the one atom w := dval 22544 (-7176). *)
  destruct (Hv 1%nat) as [Hv1].
  rewrite EA, EB in Hv1.
  assert (EE : piu_mu_epos (2 * 1) = (4 # 1)%Q) by reflexivity.
  rewrite EE in Hv1.
  (* Hv1 : w * (4#1) <= (1#1); with Hle the readout
     456736960 <= 29720 * w <= 7430 closes and the five premises are
     jointly unsatisfiable. *)
  (* Hle/Hv1 are already the plain Qle facts (the [H] pattern names the
     piu_mu_QleT_i argument). *)
  assert (Hfin : False) by lra.
  exact (False_rect Empty_set Hfin).
Qed.

Print Assumptions vac_b_face_empty.
