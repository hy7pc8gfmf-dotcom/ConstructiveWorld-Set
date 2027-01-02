(* ConstructiveWorld-Set -- V-EQ class-expansion face of the Giraudin SZB family:
   the (3,3,5)-class g^2 root polynomial, integer-exact. References. The module's own batch receipts; no external anchor claimed here.
*)

(** * piu_veq335_gsq: the class-(3,3,5) analogue of the ZZ2020 indicator
      polynomial face, with the preregistered B2 counterexample criterion
      discharged, in exact integer and rational arithmetic.

    Mission.  lib-explore seat s4, wave-mu-068, batch SETCI-RSI-MU-068.  The
      ZZ2020 face of piu_zzc_single_source.v certifies that the indicator
      polynomial (18) 108N^3 - 2359989N^2 + 138304N - 2048 is the root
      polynomial of the three g(y_i), y_i running over the stationarity points
      of the saddle cubic S = 2y^3 - 125y^2 - 500y - 625.  This file runs the
      class-expansion ticket (MU-067 verdict, section 3.1 ticket 4: "for
      (3,3,5) and the Bai point each produce the root polynomial, with the B2
      counterexample criterion pinned before the run; do not recast the
      ZZ2020 face"):
      - the stationarity cubic of the class (a0,a1,b) = (3,3,5) on the carrier
        (P,w) = (5,1+2i), the Grid-A convention (LIBRE3 :3085), is derived
        from the tex-theorem-2 coefficient formula: 5y^3 - 381y^2 - 1525y - 1875;
      - cross-face: the same formula at (2,2,3) produces exactly twice the
        compiled cubic zzc_S, consumed read-only from piu_zzc_single_source.v;
      - odd-a0 obstruction: since a0 = 3 is odd, the g(y)-cubic of the ZZ2020
        face has no rational-face analogue here.  The machine receipt
        (veq335_prereg.py C08) shows the product of the three stationarity
        points is 375, not a rational square, so the elementary symmetric
        functions of the three g(y_i) live in Q(sqrt(375)), not in Q.  The
        natural rational-face object of the class is g^2, and this file
        certifies its integer root polynomial;
      - identity: with f = y^2+6y+25, A = y^3 f^6, B = (y-25)^10 (both as
        machine-written literal coefficient lists tied to their composed
        forms by expansion theorems), the composed polynomial
        P-tilde = c3 A^3 + c2 A^2 B + c1 A B^2 + c0 B^3 of degree 45
        is exactly Qt * S35, with the 43-coefficient integer quotient Qt
        machine-written by veq335_quotgen.py (remainder asserted zero, three
        runs byte-identical).  Equivalently: wherever S35 vanishes and B does
        not, the value A(y)/B(y) = g(y)^2 is a root of the target cubic
        c3N^3 + c2N^2 + c1N + c0;
      - B2 disalignment: each of the four target coefficients differs from its
        (18) counterpart zzc_A0..zzc_A3 consumed from piu_zzc_single_source.v.
        The preregistered criterion (lib-B peek 3; MU-067 verdict ticket 4)
        reads coefficient-wise equality of two classes' root polynomials as
        the B2 killer; all four differ, so the readings-level disalignment of
        the matched rational-face objects stands.

    Scope honesty (E-a anchor).  This file proves integer and rational
      identities.  It proves NOTHING about sigma, tau, Lambda, mu as closed
      forms, nothing about logarithms or pi, and [Reals] is not imported.  The
      B2 disalignment is a coefficient comparison between the integer cubic of
      one class and the ZZ2020 indicator polynomial; it is reading-level
      evidence for the 未证主张 B1/B2 shape, not a theorem that every class
      carries its own cubic (the odd-a0 obstruction above already qualifies
      the B1 statement for odd classes).  The ten-item calibration of the
      VSZB seat remains a reading (LIBRE3-VERDICTS-落岸批.md section 3.1).

    Machine-run receipt.  veq335_prereg.py md5 ef9b15eec360bceb2ad9e51113edeb9f
      (C00-C10 ALL_PASS=True, three-shot byte-identical); veq335_quotgen.py
      md5 96f115ee0a8ee7a02e3660a0e0574b82 (Q_LEN=43 A_LEN=16 B_LEN=11
      REMAINDER_ZERO=True REMUX_OK=True, three-shot byte-identical).  The
      [zzv_Qtilde], [zzv_A35] and [zzv_B35] literals were machine-written
      (zzv_Qtilde_lit.txt, zzv_AB35_lit.txt) and are re-verified end to end by
      [zzv_identity], [zzv_A35_expand] and [zzv_B35_expand]; every other
      integer below is re-derived in-file by [vm_compute] from formula
      literals.

    Dependencies.  Stdlib [ZArith], [List], [QArith.QArith], [QArith.Qpower];
      tree module [piu_zz_constants] for [zzQ_of_Z] (read only); wave module
      [piu_zzc_single_source] for the polynomial helpers [zzp_add], [zzp_scal],
      [zzp_mul], [zzp_eval] and the (18) faces [zzc_S], [zzc_A0..zzc_A3]
      (read only; nothing in either module is changed).

    Constructivity.  Same discipline as piu_zzc_single_source.v: closed
      equations on [list Z], [Z] and [Q] decided by [vm_compute]; the
      evaluation homomorphism bridge stated with [Qeq] (the setoid equality of
      Stdlib QArith, which lives in [Prop]) so that [field] and
      [setoid_rewrite] apply; the data are all in [Set].  No [Reals], no
      classical logic, no [公理], no [承认式], no [Hypothesis] anywhere:
      every theorem is unconditional.

    GRADE distribution.  T = 3 (the B-bridge, vanishing, root image);
      C = every [vm_compute] decision and the four discriminate
      disalignments.  Every [Qed] carries its tag.

    Build.  [coqc -native-compiler no -q -Q <Live> "" -Q <wave-mu-065> ""
      -Q . "" piu_veq335_gsq.v] exits 0; the artifact starts
      [436f7121 000160bc]. *)

From Stdlib Require Import ZArith List QArith.QArith QArith.Qpower.
Require Import piu_zz_constants.
Require Import piu_zzc_single_source.
Import ListNotations.

(* ============================================================ *)
(*  Section 0.  The four zzp_* helpers of piu_zzc_single_source are consumed
                read-only; powers are written as explicit zzp_mul chains so
                that every [zzp_eval] leaf of Section 5 stays an atom. *)
(* ============================================================ *)

Open Scope Z_scope.

(* ============================================================ *)
(*  Section 1.  The class-(3,3,5) stationarity cubic and the (2,2,3) cross-face. *)
(* ============================================================ *)

(* Stationarity cubic of the class (3,3,5) on the carrier (P,w)=(5,1+2i):
   D = u^2-v^2 = -3, N = u^2+v^2 = 5, M = P^2 = 25, f = y^2+6y+25. *)
Definition zzv_S35 : list Z := [-1875; -1525; -381; 5].

Theorem zzv_S35_lead_formula : (3 + 4 * 3 - 2 * 5)%Z = 5%Z.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Theorem zzv_S35_c2_formula :
  (-(3 * (2 * (-3) + 25) + 4 * 3 * ((-3) + 25) - 4 * 5 * (-3)))%Z = (-381)%Z.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Theorem zzv_S35_c1_formula :
  (3 * (25 + 2 * (-3) * 25) + 4 * 3 * (-3) * 25 - 2 * 5 * 25)%Z = (-1525)%Z.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Theorem zzv_S35_c0_formula : (-(3 * 25 * 25))%Z = (-1875)%Z.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

(* Cross-face: the same coefficient formula at (2,2,3) gives exactly twice the
   compiled ZZ2020 stationarity cubic [zzc_S] of piu_zzc_single_source.v. *)
Theorem zzv_S223_formula_is_twice_compiled :
  [-1250; -1000; -250; 4] = zzp_scal 2%Z zzc_S.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Theorem zzv_S223_formula_c2 :
  (-(2 * (2 * (-3) + 25) + 4 * 2 * ((-3) + 25) - 4 * 3 * (-3)))%Z = (-250)%Z.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Theorem zzv_S223_formula_c1 :
  (2 * (25 + 2 * (-3) * 25) + 4 * 2 * (-3) * 25 - 2 * 3 * 25)%Z = (-1000)%Z.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Theorem zzv_S223_formula_c0 : (-(2 * 25 * 25))%Z = (-1250)%Z.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

(* ============================================================ *)
(*  Section 2.  The class rational-face object: A = y^3 f^6, B = (y-25)^10. *)
(* ============================================================ *)

Definition zzv_f : list Z := [25; 6; 1].

Theorem zzv_f_expand :
  zzp_add (zzp_add [0; 0; 1] (zzp_scal 6%Z [0; 1])) [25%Z] = zzv_f.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

(* The A and B literal faces are machine-written (zzv_AB35_lit.txt, emitted by
   veq335_quotgen.py alongside the quotient) and are tied to the composed forms
   by the expansion theorems of Section 2b. *)


(* ============================================================ *)
(*  Section 3.  The target integer cubic (python -I direct receipt). *)
(* ============================================================ *)

(* Root polynomial of the three values g(y_i)^2 for the class (3,3,5),
   ascending coefficients, from veq335_prereg.py row C06 (md5
   ef9b15eec360bceb2ad9e51113edeb9f, three-shot byte-identical). *)
Definition zzv_RC0 : Z :=
  (-63107160369505763328000000000000000000000000000000000000)%Z.
Definition zzv_RC1 : Z :=
  (-128118008114782922185113600000000000000000000000000000000000000)%Z.
Definition zzv_RC2 : Z :=
  (-70109043279767293179985920000000000000000000000000000000000000000000)%Z.
Definition zzv_RC3 : Z :=
  320000000000000000000000000000000000000000000000000000000%Z.

Definition zzv_RC : list Z := [zzv_RC0; zzv_RC1; zzv_RC2; zzv_RC3].
Definition zzv_A35 : list Z :=
  [0;
   0;
   0;
   244140625;
   351562500;
   269531250;
   137812500;
   51759375;
   14891400;
   3356156;
   595656;
   82815;
   8820;
   690;
   36;
   1].

Definition zzv_B35 : list Z :=
  [95367431640625;
   -38146972656250;
   6866455078125;
   -732421875000;
   51269531250;
   -2460937500;
   82031250;
   -1875000;
   28125;
   -250;
   1].

(* ============================================================ *)
(*  Section 2b.  Expansion theorems tying the machine literals to the forms. *)
(* ============================================================ *)

Theorem zzv_A35_len : length zzv_A35 = 16%nat.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Theorem zzv_B35_len : length zzv_B35 = 11%nat.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Theorem zzv_B35_const : nth 0%nat zzv_B35 0%Z = 95367431640625%Z.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Theorem zzv_B35_lead : nth 10%nat zzv_B35 0%Z = 1%Z.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

(* A = y^3 f^6 exactly, coefficient by coefficient. *)
Theorem zzv_A35_expand :
  zzp_mul [0; 0; 0; 1]
          (zzp_mul zzv_f (zzp_mul zzv_f (zzp_mul zzv_f
                   (zzp_mul zzv_f (zzp_mul zzv_f zzv_f))))) = zzv_A35.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

(* B = (y-25)^10 exactly, coefficient by coefficient. *)
Theorem zzv_B35_expand :
  zzp_mul [-25; 1] (zzp_mul [-25; 1] (zzp_mul [-25; 1] (zzp_mul [-25; 1]
           (zzp_mul [-25; 1] (zzp_mul [-25; 1] (zzp_mul [-25; 1]
           (zzp_mul [-25; 1] (zzp_mul [-25; 1] [-25; 1])))))))) = zzv_B35.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)
Definition zzv_Qtilde : list Z :=
  [29192926025390625000000000000000000000000000000000000000000000000000000000000000000000000000000;
   -58775091064453125000000000000000000000000000000000000000000000000000000000000000000000000000000;
   62190014677734375000000000000000000000000000000000000000000000000000000000000000000000000000000;
   105576444447390747070312500000000000000000000000000000000000000000000000000000000000000000000000;
   487704215092895507812500000000000000000000000000000000000000000000000000000000000000000000000;
   16730922513824384765625000000000000000000000000000000000000000000000000000000000000000000000000;
   206182989235541716455459594726562500000000000000000000000000000000000000000000000000000000000000;
   356523149851751015839828491210937500000000000000000000000000000000000000000000000000000000000000;
   348469860826009338574072875976562500000000000000000000000000000000000000000000000000000000000000;
   238825588793692511398755010986328125000000000000000000000000000000000000000000000000000000000000;
   125242960876937145048521588134765625000000000000000000000000000000000000000000000000000000000000;
   52535896245673450721805253593750000000000000000000000000000000000000000000000000000000000000000;
   18072871014709741332151369618750000000000000000000000000000000000000000000000000000000000000000;
   5166705350467301890476712789875000000000000000000000000000000000000000000000000000000000000000;
   1233326940397100232605562193565000000000000000000000000000000000000000000000000000000000000000;
   244916631137326878384700092331200000000000000000000000000000000000000000000000000000000000000;
   39868120827048820310316401174176000000000000000000000000000000000000000000000000000000000000;
   5134531757584202174285097095520480000000000000000000000000000000000000000000000000000000000;
   477788334995762327479126570532960000000000000000000000000000000000000000000000000000000000;
   22009671500471585249195708366466048000000000000000000000000000000000000000000000000000000;
   -1809115282007731584311446816848650240000000000000000000000000000000000000000000000000000;
   -480321856484026011735188707457603174400000000000000000000000000000000000000000000000000;
   -43944459069862784689665698433716715520000000000000000000000000000000000000000000000000;
   -818683740213614148861946339949948436480000000000000000000000000000000000000000000000;
   269691356946748575852170967838853693440000000000000000000000000000000000000000000000;
   29725560543453358968151752358574276739072000000000000000000000000000000000000000000;
   452130495807421802315627428355415306403840000000000000000000000000000000000000000;
   -159336914629714142069284003280703345760665600000000000000000000000000000000000000;
   -11063729355965442271471327685897883863744512000000000000000000000000000000000000;
   328119905569404183817067642450589505290240000000000000000000000000000000000000;
   69721230557652933246069175904504066867200000000000000000000000000000000000000;
   -407896481658294509737330438223953920000000000000000000000000000000000000000;
   -234660736094800576123440649552160358400000000000000000000000000000000000000;
   -4625140316899389877382273162438246400000000000000000000000000000000000000;
   1452316816899065976669309792944128000000000000000000000000000000000000000;
   -69956647988598918118547977666560000000000000000000000000000000000000000;
   1490386427720437471160513331200000000000000000000000000000000000000000;
   -13237147249984746955997184000000000000000000000000000000000000000000;
   9704184282726400000000000000000000000000000000000000000000000000;
   116831926272000000000000000000000000000000000000000000000000000;
   1299138560000000000000000000000000000000000000000000000000000;
   11788800000000000000000000000000000000000000000000000000000;
   64000000000000000000000000000000000000000000000000000000].

(* ============================================================ *)
(*  Section 4.  P-tilde and the single-source identity of the class. *)
(* ============================================================ *)

(* Composed polynomial of degree 45: c3 A^3 + c2 A^2 B + c1 A B^2 + c0 B^3,
   the cubes written as explicit zzp_mul chains. *)
Definition zzv_A35_cube : list Z :=
  zzp_mul zzv_A35 (zzp_mul zzv_A35 zzv_A35).
Definition zzv_B35_cube : list Z :=
  zzp_mul zzv_B35 (zzp_mul zzv_B35 zzv_B35).

Definition zzv_Ptilde : list Z :=
  zzp_add (zzp_add (zzp_scal zzv_RC3 zzv_A35_cube)
                   (zzp_scal zzv_RC2 (zzp_mul (zzp_mul zzv_A35 zzv_A35) zzv_B35)))
          (zzp_add (zzp_scal zzv_RC1 (zzp_mul zzv_A35 (zzp_mul zzv_B35 zzv_B35)))
                   (zzp_scal zzv_RC0 zzv_B35_cube)).

(* The identity Qt * S35 = P-tilde, decided coefficient by coefficient.  The
   43-coefficient quotient was machine-written (zzv_Qtilde_lit.txt) and is
   re-verified here end to end: any transcription error in any of the 43
   integers turns this red. *)
Theorem zzv_identity : zzp_mul zzv_Qtilde zzv_S35 = zzv_Ptilde.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Theorem zzv_Ptilde_lead : nth 45%nat zzv_Ptilde 0%Z = zzv_RC3.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

(* ============================================================ *)
(*  Section 5.  Root image: A(y)/B(y) = g(y)^2 is a root of the target cubic. *)
(* ============================================================ *)

Open Scope Q_scope.

(* Evaluation of P-tilde is B^3 times the target cubic evaluated at A/B,
   whenever B does not vanish.  Every [zzp_eval] leaf below is the atom
   [zzp_eval y zzv_A35] or [zzp_eval y zzv_B35]; the explicit mul chains of
   Section 4 decompose under the four consumed homomorphism lemmas without
   ever unfolding the two Definitions. *)
Lemma zzv_Ptilde_eval_is_B3_cubic :
  forall y : Q, ~ zzp_eval y zzv_B35 == 0 ->
    zzp_eval y zzv_Ptilde
    == zzp_eval y zzv_B35 ^ 3
       * (zzQ_of_Z zzv_RC3 * (zzp_eval y zzv_A35 / zzp_eval y zzv_B35) ^ 3
          + zzQ_of_Z zzv_RC2 * (zzp_eval y zzv_A35 / zzp_eval y zzv_B35) ^ 2
          + zzQ_of_Z zzv_RC1 * (zzp_eval y zzv_A35 / zzp_eval y zzv_B35)
          + zzQ_of_Z zzv_RC0).
Proof.
  intros y HB. unfold zzv_Ptilde.
  repeat setoid_rewrite zzp_eval_add.
  repeat setoid_rewrite zzp_eval_scal.
  repeat setoid_rewrite zzp_eval_mul.
  set (g := zzp_eval y zzv_A35) in *. set (d := zzp_eval y zzv_B35) in *.
  assert (Hd : d ^ 3 == d * d * d) by ring.
  setoid_rewrite Hd. field. exact HB.
Qed. (* GRADE: T *)

(* P-tilde vanishes wherever S35 vanishes. *)
Theorem zzv_vanishing :
  forall y : Q, zzp_eval y zzv_S35 == 0 -> zzp_eval y zzv_Ptilde == 0.
Proof.
  intros y Hy. rewrite <- zzv_identity. setoid_rewrite zzp_eval_mul.
  setoid_rewrite Hy. unfold zzQ_of_Z. ring.
Qed. (* GRADE: T *)

(* Root image: at every rational y with S35(y) = 0 and B(y) <> 0, the value
   A(y)/B(y) = g(y)^2 satisfies the target integer cubic. *)
Theorem zzv_root_image :
  forall y : Q, zzp_eval y zzv_S35 == 0 -> ~ zzp_eval y zzv_B35 == 0 ->
    zzQ_of_Z zzv_RC3 * (zzp_eval y zzv_A35 / zzp_eval y zzv_B35) ^ 3
    + zzQ_of_Z zzv_RC2 * (zzp_eval y zzv_A35 / zzp_eval y zzv_B35) ^ 2
    + zzQ_of_Z zzv_RC1 * (zzp_eval y zzv_A35 / zzp_eval y zzv_B35)
    + zzQ_of_Z zzv_RC0 == 0.
Proof.
  intros y Hy HB.
  pose proof (zzv_vanishing y Hy) as HP.
  setoid_rewrite (zzv_Ptilde_eval_is_B3_cubic y HB) in HP.
  destruct (Qmult_integral _ _ HP) as [Hd | Hi].
  - exfalso. apply (Qpower_not_0 _ _ HB Hd).
  - exact Hi.
Qed. (* GRADE: T *)

(* ============================================================ *)
(*  Section 6.  Vieta readings of the target cubic (prereg row C09). *)
(* ============================================================ *)

Theorem zzv_vieta_sum :
  zzQ_of_Z (Z.opp (nth 2%nat zzv_RC 0%Z)) / zzQ_of_Z (nth 3%nat zzv_RC 0%Z)
  == (53488955138982615036 # 244140625)%Q.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Theorem zzv_vieta_pair :
  zzQ_of_Z (nth 1%nat zzv_RC 0%Z) / zzQ_of_Z (nth 3%nat zzv_RC 0%Z)
  == ((-305457134520489984) # 762939453125)%Q.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Theorem zzv_vieta_prod :
  zzQ_of_Z (Z.opp (nth 0%nat zzv_RC 0%Z)) / zzQ_of_Z (nth 3%nat zzv_RC 0%Z)
  == (3761479876608 # 19073486328125)%Q.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

(* ============================================================ *)
(*  Section 7.  B2 disalignment (preregistered criterion, rows C07). *)
(* ============================================================ *)

(* The preregistered B2 counterexample criterion (lib-B peek 3, MU-067
   verdict ticket 4): two different classes yielding coefficient-wise equal
   root polynomials would kill B2.  The matched rational-face object of the
   class (3,3,5) shares no coefficient with the ZZ2020 indicator polynomial
   (18); the four faces [zzc_A0..zzc_A3] are consumed from
   piu_zzc_single_source.v. *)
Theorem zzv_B2_c3_differs : zzv_RC3 <> zzc_A3.
Proof. intros H. vm_compute in H. discriminate H. Qed. (* GRADE: C *)

Theorem zzv_B2_c2_differs : zzv_RC2 <> zzc_A2.
Proof. intros H. vm_compute in H. discriminate H. Qed. (* GRADE: C *)

Theorem zzv_B2_c1_differs : zzv_RC1 <> zzc_A1.
Proof. intros H. vm_compute in H. discriminate H. Qed. (* GRADE: C *)

Theorem zzv_B2_c0_differs : zzv_RC0 <> zzc_A0.
Proof. intros H. vm_compute in H. discriminate H. Qed. (* GRADE: C *)

(* ============================================================ *)
(*  Section 8.  Closing audit: one [Print Assumptions] per theorem.  Every
                exit must read [Closed under the global context]. *)
(* ============================================================ *)

Print Assumptions zzv_Ptilde_eval_is_B3_cubic.
Print Assumptions zzv_vanishing.
Print Assumptions zzv_root_image.
Print Assumptions zzv_S35_lead_formula.
Print Assumptions zzv_S35_c2_formula.
Print Assumptions zzv_S35_c1_formula.
Print Assumptions zzv_S35_c0_formula.
Print Assumptions zzv_S223_formula_is_twice_compiled.
Print Assumptions zzv_S223_formula_c2.
Print Assumptions zzv_S223_formula_c1.
Print Assumptions zzv_S223_formula_c0.
Print Assumptions zzv_f_expand.
Print Assumptions zzv_A35_len.
Print Assumptions zzv_B35_len.
Print Assumptions zzv_B35_const.
Print Assumptions zzv_identity.
Print Assumptions zzv_Ptilde_lead.
Print Assumptions zzv_vieta_sum.
Print Assumptions zzv_vieta_pair.
Print Assumptions zzv_vieta_prod.
Print Assumptions zzv_B2_c3_differs.
Print Assumptions zzv_B2_c2_differs.
Print Assumptions zzv_B2_c1_differs.
Print Assumptions zzv_B2_c0_differs.

Check zzv_identity.
Check zzv_root_image.
Check zzv_B2_c3_differs.
Check zzv_vieta_prod.
