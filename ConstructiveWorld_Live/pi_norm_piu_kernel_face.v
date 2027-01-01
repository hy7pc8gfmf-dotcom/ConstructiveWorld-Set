(* ConstructiveWorld-Set -- downstream consumption face for the sigma17 census kernel-sum leaf. *)

(** * pi_norm_piu_kernel_face: downstream consumption of piu_zz_kernel_sum.

    Mission.  First genuine downstream consumption of the compiled sigma17
    census leaf [piu_zz_kernel_sum] (Zeilberger-Zudilin discrete kernel):
    (F1) the full-range uniform bound [forall n j, |A_j| <= 2^(37n)]
    composed from [piu_zz_crude_size] (in-range branch, kernel_sum :964)
    and [piu_zz_Aj_out] (out-of-range zero branch, kernel_sum :1037);
    (F2) the whole-row mass bound [sum_{j<=3n} |A_j| <= (3n+1)*2^(37n)];
    (F3) numeric row-1 machine pins for the samples [piu_zz_sample_n1_j0]
    (kernel_sum :1050) and [piu_zz_sample_n1_j3] (kernel_sum :1053);
    (F4) the gauss-pair growth composite |(2+i)^m (2-i)^m|^2 = 5^m * 5^m
    from [gz_norm_mul] (gauss_pair :143) + [gz_norm_pow_2i] (:168) +
    [gz_norm_pow_2mi] (:182); (F5) the sharper-bound conjecture carrier,
    stated and deliberately NOT inhabited.  Face labels: F1-F4 theorems
    are PROVED faces (consumption of PROVED upstream faces); F5 is the
    CONJECTURE face.  E-a honesty anchor: pi normality is unproven; this
    module makes zero normality claims and stays a wall-front step.

    Dependencies.  Stdlib [QArith], [ZArith], [Qring], [Lia], [List],
    [QArith.Qabs].  Requires [piu_zz_gauss_pair] and [piu_zz_kernel_sum]
    of the sigma17 census root (compiled .vo read in place, single-root
    closure work/sigma17-survey/src).

    References.  piu_zz_kernel_sum.v :964-965, :1037-1038, :1050, :1053,
    :683 (zz_Qsum), :453 (gz_qZmul1); piu_zz_gauss_pair.v :143, :168,
    :182, :39-of-Qabs.v (Qabs_pos, stdlib).

    Constructivity.  Statements ride Set carriers ([qleT] / [qeqT]); the
    only Prop face is the reading-back proof bridge [piuz_face_qleT_proj]
    (Qed, pure Prop bridge, mirrors upstream qleT_of_Qle); zero
    Axiom/Admitted/sorry/vm_cast_no_check; zero Reals; the conjecture
    carrier is a Set type with no inhabitant.

    Build.  Bare rocq compile form (SHARED v5 sec-11.2: the shim
    -native-compiler no form reports .vos lesions on existing .vo
    dependencies):
      rocq compile -Q <sigma17-survey/src> "" pi_norm_piu_kernel_face.v
    then rocqchk -o -bytecode-compiler yes; the .vo starts with
    436f7121 000160bc. *)
From Stdlib Require Import QArith.
From Stdlib Require Import ZArith.
From Stdlib Require Import Qring.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
From Stdlib Require Import QArith.Qabs.
Require Import piu_zz_gauss_pair.
Require Import piu_zz_kernel_sum.

(* ===== Section 1. Proof-bridge and finite-sum helpers. ===== *)

(* Prop proof-bridge (reading-back from the Set carrier qleT).  Pure
   Prop bridge, Qed-kept, mirroring the in-proof match idiom documented
   at piu_zz_kernel_sum.v :47-50. *)
Lemma piuz_face_qleT_proj : forall {x y : Q}, qleT x y -> (x <= y)%Q.
Proof.
  intros x y H. destruct H as [a b Hh]. exact Hh.
Qed.

(* Prop proof-bridge for qeqT (reading-back).  The in-lemma destruct keeps
   the concrete indices linked (top-level destruct on a qeqT term whose
   indices do not occur in the goal loses the instantiation). *)
Lemma piuz_face_qeqT_proj : forall {a b : Q}, qeqT a b -> (a == b)%Q.
Proof.
  intros a b H. destruct H as [x y He]. exact He.
Qed.

(* The count-step Q identity (Z.of_nat (S K))#1 == (Z.of_nat K)#1 + 1,
   proved on the pure-Z core (all denominators are literal ones, so the
   unfolded Qeq reduces to a closed Z ring equation). *)
Lemma piuz_face_Qsucc : forall K : nat,
  qeqT (((Z.of_nat (S K)) # 1)%Q) ((((Z.of_nat K) # 1)%Q + (1 # 1)%Q)%Q).
Proof.
  intros K.
  assert (Hz : ((Z.of_nat (S K))%Z = (Z.of_nat K + 1)%Z)) by lia.
  apply qeqT_intro. unfold Qeq, Qplus. cbn [Qnum Qden Pos.mul]. rewrite Hz. ring.
Qed.

(* The count-step multiplier identity ((S K) count) * B == B + K count * B,
   by qeqT composition: succ fact, right-multiplication congruence,
   Q-level distributivity, unit absorption, commutativity. *)
Lemma piuz_face_Qsucc_mul : forall (K : nat) (B : Q),
  qeqT (((Z.of_nat (S K)) # 1)%Q * B) ((B + ((Z.of_nat K) # 1)%Q * B)%Q)%Q.
Proof.
  intros K B.
  eapply qeqT_trans.
  - apply qeqT_mul_r. apply piuz_face_Qsucc.
  - apply qeqT_intro.
    rewrite (Qmult_plus_distr_l ((Z.of_nat K) # 1)%Q (1 # 1)%Q B).
    rewrite (Qmult_1_l B).
    apply Qplus_comm.
Qed.

(* Finite geometric-window sum bound over [seq start K], stated at the
   fold_right level (zz_Qsum unfolds to exactly this fold). *)
Lemma piuz_face_fold_seq_le : forall (K start : nat) (f : nat -> Q) (B : Q),
  (forall j, (start <= j < start + K)%nat -> (Qabs (f j) <= B)%Q) ->
  (fold_right Qplus 0 (map (fun j => Qabs (f j)) (seq start K))
   <= ((Z.of_nat K) # 1)%Q * B)%Q.
Proof.
  induction K as [| K IH]; intros start f B HB.
  - cbn [seq map fold_right].
    replace (Z.of_nat 0) with (0%Z) by lia.
    unfold Qle. cbn [Qnum Qden Qmult]. rewrite !Z.mul_0_l. lia.
  - cbn [seq map fold_right].
    assert (Hsplit : (((Z.of_nat (S K)) # 1)%Q * B
                      == (B + ((Z.of_nat K) # 1)%Q * B)%Q)%Q).
    { destruct (piuz_face_Qsucc_mul K B) as [w5 w6 Hq]. exact Hq. }
    assert (Hprev : (fold_right Qplus 0 (map (fun j => Qabs (f j)) (seq (S start) K))
                     <= ((Z.of_nat K) # 1)%Q * B)%Q).
    { apply IH. intros j Hj. apply HB. lia. }
    assert (Hlast : (Qabs (f start) <= B)%Q) by (apply HB; lia).
    rewrite Hsplit.
    apply Qplus_le_compat; assumption.
Qed.

(* ===== Section 2. Full-range uniform bound (F1). ===== *)

(* PROVED downstream face.  Composes the in-range crude bound
   [piu_zz_crude_size] (piu_zz_kernel_sum.v :964-965) with the
   out-of-range zero [piu_zz_Aj_out] (piu_zz_kernel_sum.v :1037-1038):
   outside the range 3n the coefficient is exactly zero, so the crude
   bound holds uniformly in j with no hypothesis. *)
Theorem piuz_kernel_face_bound_all : forall n j : nat,
  qleT (Qabs (piu_zz_Aj n j)) ((Z.of_nat (2 ^ (37 * n))) # 1)%Q.
Proof.
  intros n j. destruct (Nat.leb_spec0 j (3 * n)) as [Hle | Hgt].
  - apply piu_zz_crude_size. exact Hle.
  - assert (Hlt : (3 * n < j)%nat) by lia.
    pose proof (piuz_face_qeqT_proj (piu_zz_Aj_out n j Hlt)) as He.
    assert (H0le : (0 <= piu_zz_Aj n j)%Q).
    { rewrite He. apply Qle_refl. }
    pose proof (Qabs_pos (piu_zz_Aj n j) H0le) as Habspos.
    apply qleT_intro. rewrite Habspos. rewrite He.
    unfold Qle. cbn [Qnum Qden]. rewrite !Z.mul_1_r. lia.
Qed.

(* ===== Section 3. Row mass bound (F2). ===== *)

(* PROVED downstream face.  Whole-row mass of absolute coefficients,
   sum over j in [0, 3n] of |A_j| <= (3n+1) * 2^(37n), by consuming
   [piu_zz_crude_size] per element through the finite-sum lemma. *)
Theorem piuz_kernel_face_row_sum : forall n : nat,
  (zz_Qsum (map (fun j => Qabs (piu_zz_Aj n j)) (seq 0 (3 * n + 1)))
   <= ((Z.of_nat (3 * n + 1)) # 1)%Q * ((Z.of_nat (2 ^ (37 * n))) # 1)%Q)%Q.
Proof.
  intros n. unfold zz_Qsum.
  apply (piuz_face_fold_seq_le (3 * n + 1) 0 (piu_zz_Aj n)).
  intros j Hj.
  apply (piuz_face_qleT_proj (piu_zz_crude_size n j ltac:(lia))).
Qed.

(* ===== Section 4. Numeric row-1 pins (F3, reading level). ===== *)

(* PROVED machine pins at reading level (n = 1 row).  The absolute
   sample values match the upstream vm_compute samples, and both sit
   strictly inside the crude 2^37 bound of the row. *)
Theorem piuz_kernel_face_sample0_abs_eq : qeqT (Qabs (piu_zz_Aj 1 0)) ((2392) # 1)%Q.
Proof. apply qeqT_intro. vm_compute. reflexivity. Qed.

Theorem piuz_kernel_face_sample3_abs_eq : qeqT (Qabs (piu_zz_Aj 1 3)) ((8000) # 1)%Q.
Proof. apply qeqT_intro. vm_compute. reflexivity. Qed.

Theorem piuz_kernel_face_row1_pin : qleT ((2392) # 1)%Q ((Z.of_nat (2 ^ 37)) # 1)%Q.
Proof.
  apply qleT_intro. unfold Qle. cbn [Qnum Qden]. rewrite !Z.mul_1_r.
  replace 2392%Z with (Z.of_nat 2392) by reflexivity.
  apply (proj1 (Nat2Z.inj_le 2392 (2 ^ 37))).
  assert (Hsmall : (2392 <= 2 ^ 12)%nat) by (apply Nat.leb_le; vm_compute; reflexivity).
  eapply Nat.le_trans; [ exact Hsmall | apply Nat.pow_le_mono_r; lia ].
Qed.

Theorem piuz_kernel_face_row3_pin : qleT ((8000) # 1)%Q ((Z.of_nat (2 ^ 37)) # 1)%Q.
Proof.
  apply qleT_intro. unfold Qle. cbn [Qnum Qden]. rewrite !Z.mul_1_r.
  replace 8000%Z with (Z.of_nat 8000) by reflexivity.
  apply (proj1 (Nat2Z.inj_le 8000 (2 ^ 37))).
  assert (Hsmall : (8000 <= 2 ^ 13)%nat) by (apply Nat.leb_le; vm_compute; reflexivity).
  eapply Nat.le_trans; [ exact Hsmall | apply Nat.pow_le_mono_r; lia ].
Qed.

(* ===== Section 5. Gauss-pair growth composite (F4). ===== *)

(* PROVED downstream face.  |(2+i)^m (2-i)^m|^2 = 5^m * 5^m composed
   from [gz_norm_mul] with the two atomic power facts
   [gz_norm_pow_2i]/[gz_norm_pow_2mi] of piu_zz_gauss_pair. *)
Theorem piuz_kernel_face_gauss_growth_comp : forall m : nat,
  qeqT (gz_norm (gz_mul (gz_pow (2, 1) m) (gz_pow (2, -1) m)))
       (((Z.of_nat (5 ^ m) * Z.of_nat (5 ^ m)) # 1)%Q).
Proof.
  intros m.
  pose proof (piuz_face_qeqT_proj (gz_norm_mul (gz_pow (2, 1) m) (gz_pow (2, -1) m))) as Hm.
  pose proof (piuz_face_qeqT_proj (gz_norm_pow_2i m)) as Hi.
  pose proof (piuz_face_qeqT_proj (gz_norm_pow_2mi m)) as Hj.
  apply qeqT_intro. rewrite Hm, Hi, Hj.
  assert (Hz : ((Z.of_nat (5 ^ m) * Z.of_nat (5 ^ m))%Z
                = (Z.of_nat (5 ^ m * 5 ^ m))%Z))
    by (rewrite Nat2Z.inj_mul; reflexivity).
  rewrite Hz.
  pose proof (piuz_face_qeqT_proj (gz_qZmul1 (5 ^ m) (5 ^ m))) as Hq.
  apply Qeq_sym. exact Hq.
Qed.

(* ===== Section 6. Conjecture carrier (F5, stated and NOT inhabited). ===== *)

(* CONJECTURE face [E-a label family: PROVED / CONJECTURE / HEURISTIC /
   PROGRAM].  Stated Set carrier, deliberately NOT inhabited in this
   module and never proved here: a one-binary-digit sharpening of the
   crude per-row bound from 2^(37n) to 2^(36n).  Heuristic basis: the
   2^(27n) per-term factor times the <= 2^(10n) term-count bound leaves
   visible slack in the machine-read n=1 row (readings 2392 and 8000
   against 2^37); the sharpening itself is unproven and the readings are
   reading-level evidence only.  Zero normality claims; E-a anchor: pi
   normality is unproven. *)
Definition piuz_kernel_sharper_pending : Set :=
  forall n j : nat, (j <= 3 * n)%nat ->
    qleT (Qabs (piu_zz_Aj n j)) ((Z.of_nat (2 ^ (36 * n))) # 1)%Q.

(* ===== Section 7. Tail audit. ===== *)

Print Assumptions piuz_face_qleT_proj.
Print Assumptions piuz_face_qeqT_proj.
Print Assumptions piuz_face_fold_seq_le.
Print Assumptions piuz_kernel_face_bound_all.
Print Assumptions piuz_kernel_face_row_sum.
Print Assumptions piuz_kernel_face_sample0_abs_eq.
Print Assumptions piuz_kernel_face_sample3_abs_eq.
Print Assumptions piuz_kernel_face_row1_pin.
Print Assumptions piuz_kernel_face_row3_pin.
Print Assumptions piuz_kernel_face_gauss_growth_comp.
Print Assumptions piuz_kernel_sharper_pending.
