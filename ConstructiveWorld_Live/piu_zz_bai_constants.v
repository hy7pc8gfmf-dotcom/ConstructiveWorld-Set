(* ==================================================================
   piu_zz_bai_constants -- Bai family constants as exact Q truncations.
Mission.  Bai family constants fixed as exact rational (Q) truncation
   faces, the defining identity of the recorded Bai mean, and the exact
   delta face against the ZZ2020 constants; every arithmetic statement
   carries an extractable witness value re-verified by an independent
   exact Fraction machine leg.
Purpose.  One standalone source for the constants the certification
   leaves consume, with computation rather than derivation.
Interface.  Constants bai_sigma/bai_tau/bai_w/bai_ln2/bai_lambda/
   bai_mu_lit, derived and gap faces, boolean carriers baiZeqT/baiQeqT/
   baiQband, nine certification theorems, and value exits for the log.
Dependencies.  Stdlib only (ZArith, QArith.QArith, QArith.Qabs); zero
   in-tree Require; the file compiles standalone.
References.  [G26] arXiv:2609.37459v2 section 6 row 3 (Bai point);
   [ZZ2020] arXiv:1912.06345v2.  Literal co-source: the Main tree at
   anchor 5721a34, piu_zz_constants.v.
Evidence.  Witness integers produced by the exact machine leg (integer
   and Fraction arithmetic only, interpreter run with -I, zero floats);
   none transcribed from prose or hand calculation.
Constructivity.  Every named statement is carried in Set through
   boolean carriers (true branch unit, false branch Empty_set); no
   statement is cast in Prop; no global assumption, no postulated or
   interrupted proof, no classical real analysis, no unchecked
   virtual-machine cast; every proof closes with vm_compute, exact tt.
Build.  Certification pass recipe: rocq c -native-compiler no
   -bytecode-compiler yes -q -Q . "" piu_zz_bai_constants.v.
Exit-codes.  Zero on build success.  Known-face notes are recorded in
   the body beside the slots they govern.
   ================================================================== *)

From Stdlib Require Import ZArith QArith.QArith QArith.Qabs.
Open Scope Q_scope.

(* Key slots (bai_ prefix): constants bai_sigma bai_tau bai_sigma_coarse
   bai_tau_coarse bai_w bai_ln2 bai_c2_bai bai_r_bai bai_lambda
   bai_mu_lit; derived bai_zz_mu bai_lambda_rec bai_mu_zz_gap
   bai_mu_bai_delta; carriers baiZeqT baiQeqT baiQband; theorems
   bai_sigma_coarse_band bai_tau_coarse_band bai_w_offset_face
   bai_lambda_rec_floor13 bai_lambda_rec_band bai_mu_lit_identity
   bai_gap_raw_form bai_gap_twenty_digit_band bai_delta_negative_face. *)

(* ============================================================ *)
(* Section 0. Set-carried boolean carriers. Self-contained with  *)
(* the bai_ prefix to avoid collisions on the module layer; the  *)
(* shapes co-source the carriers of piu_zz_constants.v.          *)
(* ============================================================ *)

Definition baiZeqT (n m : Z) : Set :=
  match Z.eqb n m with true => unit | false => Empty_set end.

Definition baiQeqT (x y : Q) : Set :=
  match Qeq_bool x y with true => unit | false => Empty_set end.

(* Band carrier lo <= x <= hi; cross multiplication form, valid on
   non canonical denominators. *)
Definition baiQband (x lo hi : Q) : Set :=
  match andb (Qle_bool lo x) (Qle_bool x hi) with
  | true => unit | false => Empty_set
  end.

(* ============================================================ *)
(* Section 1. Literature constants as exact Q truncations.       *)
(* Fractional digit counts: sigma 32, tau 32, W_Bai 10, ln2 16,  *)
(* Lambda(Bai) 13, mu(Bai) 16.                                   *)
(* ============================================================ *)

(* Provenance note on sigma_B/tau_B: the work order names four constants
   sigma_B/tau_B/W_Bai/Lambda_Bai, but neither the shared document nor
   the disk co-source carries a Bai-point-specific sigma/tau pair; the
   only sigma/tau records on disk are the ZZ2020 pair, which the Bai
   family consumes per the shared document (shared cage ratio 400/13;
   the Bai closed form 1 + sigma/ln(400/13) reads sigma_ZZ).  The slots
   bai_sigma/bai_tau therefore carry the ZZ2020 records verbatim; the
   missing Bai-point pair is registered as GAP-[BAI]-[1], action-order
   material. *)

(* sigma record: 32 decimals, leading digits 11.6138900453310482
   (full literal in the definition below). [ZZ2020] second record
   form; slot sigma_B of the work order. *)
Definition bai_sigma : Q :=
  (1161389004533104820528984629866735 # 100000000000000000000000000000000).

(* tau record: 32 decimals, leading digits 1.9029164855999821
   (full literal in the definition below). [ZZ2020] first record
   form, absolute value; slot tau_B of the work order. *)
Definition bai_tau : Q :=
  (190291648559998216823282018815429 # 100000000000000000000000000000000).

(* Working coarse readings of the two records. *)
Definition bai_sigma_coarse : Q := (116139 # 10000).
Definition bai_tau_coarse : Q := (19029 # 10000).

(* W_Bai = 601.2828866806 [G26] Bai point window constant, 10
   recorded decimals. *)
Definition bai_w : Q := (6012828866806 # 10000000000).

(* log 2 = 0.6931471805599453... 16 decimals; explicit rational
   input of the recompute face below (honest interface). *)
Definition bai_ln2 : Q := (6931471805599453 # 10000000000000000).

(* c_2 at the Bai point = 5*a1 - (5/2)*b = 4645/2; co-source of
   the certified face piu_zzc_c2_bai. *)
Definition bai_c2_bai : Q := (4645 # 2).

(* R_lcm at the Bai point = 3715; co-source of the certified face
   piu_zzc_R_lcm_bai. *)
Definition bai_r_bai : Q := (3715 # 1).

(* Lambda(Bai) = 1503.8827864689270 [G26] section 6 row 3, 13
   recorded decimals. *)
Definition bai_lambda : Q := (15038827864689270 # 10000000000000).

(* mu(Bai) = 7.1018628323563507 [G26] section 6 row 3, 16
   decimals; co-source of piu_zzc_mu_bai_lit. *)
Definition bai_mu_lit : Q := (71018628323563507 # 10000000000000000).

(* ============================================================ *)
(* Section 2. Derived faces.                                     *)
(* ============================================================ *)

(* ZZ2020 closed form mu = 1 + sigma/tau; co-source of
   piu_zzc_mu_223. The delta face consumes this value. *)
Definition bai_zz_mu : Q := (1 # 1) + bai_sigma / bai_tau.

(* Lambda recompute face at the Bai point; co-source of
   piu_zzc_Lambda_bai_rec: 3715 - W - (4645/2) log 2. *)
Definition bai_lambda_rec : Q := bai_r_bai - bai_w - bai_c2_bai * bai_ln2.

(* Display note: the shared document displays the gap mu_ZZ - mu(Bai) as
   0.0013425017806510276 (19 written decimals), while the exact Fraction
   expansion of 1 + sigma/tau - mu(Bai) reads 0.00134250178065102750...
   so written decimal 19 is 5, not 6.  The exact expansion governs; no
   digit is repaired to match the display, and the display figure is
   recorded in the certification log (working suspicion: a binary
   floating-point subtraction artifact; no float was evaluated to
   confirm, floats are banned on judgment paths here). *)

(* Gap face zz_mu - mu(Bai), strictly positive; first twenty
   fractional digits 00134250178065102750. *)
Definition bai_mu_zz_gap : Q := bai_zz_mu - bai_mu_lit.

(* Signed delta face mu(Bai) - zz_mu; the exact negative of the
   gap face. *)
Definition bai_mu_bai_delta : Q := bai_mu_lit - bai_zz_mu.

(* ============================================================ *)
(* Section 3. Certification faces, one per constant plus the     *)
(* delta face; each closes with Print Assumptions.               *)
(* ============================================================ *)

(* sigma face: the 32 decimal record sits within 1/20000 of its
   coarse reading 11.6139. Machine leg: absolute difference
   strictly below 1/20000 in lowest terms; the exact reduced
   numerator and denominator ride the band statement and the
   certification log. *)
Theorem bai_sigma_coarse_band :
  baiQband (Qabs (bai_sigma - bai_sigma_coarse)) (0 # 1) (1 # 20000).
Proof. vm_compute. exact tt. (* GRADE: T *) Qed.
Print Assumptions bai_sigma_coarse_band.

(* tau face: the 32 decimal record sits within 1/20000 of its
   coarse reading 1.9029. Machine leg: absolute difference
   strictly below 1/20000; the exact reduced fraction rides the
   band statement and the certification log. *)
Theorem bai_tau_coarse_band :
  baiQband (Qabs (bai_tau - bai_tau_coarse)) (0 # 1) (1 # 20000).
Proof. vm_compute. exact tt. (* GRADE: T *) Qed.
Print Assumptions bai_tau_coarse_band.

(* W_Bai face: 3715 - W_Bai = 3113.7171133194, exact rational
   witness 31137171133194/10^10; the offset the Lambda recompute
   face consumes. *)
Theorem bai_w_offset_face :
  baiQeqT (bai_r_bai - bai_w) (31137171133194 # 10000000000).
Proof. vm_compute. exact tt. (* GRADE: T *) Qed.
Print Assumptions bai_w_offset_face.

(* Lambda recompute floor face: the 13 fractional digits of
   3715 - W_Bai - (4645/2) log 2 read 15038827864689270, matching
   the recorded Lambda(Bai) digit for digit. *)
Theorem bai_lambda_rec_floor13 :
  baiZeqT (Z.div (Qnum bai_lambda_rec * 10000000000000)%Z
                 (Z.pos (Qden bai_lambda_rec)))
         15038827864689270%Z.
Proof. vm_compute. exact tt. (* GRADE: T *) Qed.
Print Assumptions bai_lambda_rec_floor13.

(* Lambda band face: the recompute value agrees with the recorded
   Lambda(Bai) within 10^-13. Machine leg: absolute difference
   163/4000000000000000. *)
Theorem bai_lambda_rec_band :
  baiQband (Qabs (bai_lambda_rec - bai_lambda)) (0 # 1)
          (1 # 10000000000000).
Proof. vm_compute. exact tt. (* GRADE: T *) Qed.
Print Assumptions bai_lambda_rec_band.

(* mu(Bai) defining identity: the Q exact value of the recorded
   mean is 71018628323563507/10^16; the fraction is already in
   lowest terms (numerator coprime to 10). *)
Theorem bai_mu_lit_identity :
  baiQeqT bai_mu_lit (71018628323563507 # 10000000000000000).
Proof. vm_compute. exact tt. (* GRADE: T *) Qed.
Print Assumptions bai_mu_lit_identity.

(* Gap raw form face: the operational Qmake of 1 + sigma/tau -
   mu(Bai), numerator and denominator exactly as the kernel
   reduces it; extractable witness pair. *)
Theorem bai_gap_raw_form :
  baiQeqT bai_mu_zz_gap
    (255466877034817140213610439215793062780705049700000000000000000000000000000000
     # 190291648559998216823282018815429000000000000000000000000000000000000000000000000).
Proof. vm_compute. exact tt. (* GRADE: T *) Qed.
Print Assumptions bai_gap_raw_form.

(* Gap twenty digit band face: the gap lies in
   [134250178065102750/10^20, 134250178065102751/10^20]; its first
   twenty fractional digits are 00134250178065102750. The lower
   bound is positive, so the band also certifies mu(Bai) < zz_mu. *)
Theorem bai_gap_twenty_digit_band :
  baiQband bai_mu_zz_gap
    (134250178065102750 # 100000000000000000000)
    (134250178065102751 # 100000000000000000000).
Proof. vm_compute. exact tt. (* GRADE: T *) Qed.
Print Assumptions bai_gap_twenty_digit_band.

(* Signed delta face: mu(Bai) - zz_mu is the exact negative of the
   gap; the two faces sum to zero. Machine leg: the reduced signed
   delta is the exact negation of the reduced gap, certified by
   the sum-to-zero statement below. *)
Theorem bai_delta_negative_face :
  baiQeqT (bai_mu_zz_gap + bai_mu_bai_delta) (0 # 1).
Proof. vm_compute. exact tt. (* GRADE: T *) Qed.
Print Assumptions bai_delta_negative_face.

(* ============================================================ *)
(* Section 4. Value exits for the certification log, digit level *)
(* eyeball anchors for the machine leg cross check.              *)
(* ============================================================ *)

Eval vm_compute in bai_mu_zz_gap.
Eval vm_compute in bai_lambda_rec.
