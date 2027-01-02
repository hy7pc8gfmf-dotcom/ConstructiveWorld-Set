(* ========================================================================= *)
(* Mission. Self-contained companion-square identity face for                *)
(*   30720 * q(j) = w(j)^2 - 15424 on the BBP numerator quadratic            *)
(*   q(j) = 120*j^2 + 151*j + 47, scaled polynomial p_bbp(j) = 8*q(j), and   *)
(*   derivatives u(j) = q'(j) = 240*j + 151, w(j) = p_bbp'(j) = 1920*j+1208. *)
(*   Proves the exact Z-ring identity family, universal non-identity         *)
(*   refutations of 4*w(j)^2 - 61696 and w(j)^2 - 30720*p_bbp(j), coprime    *)
(*   divisibility equivalence 107^k | q(j) <-> 107^k | (w(j)^2 - 15424) via  *)
(*   gcd(30720, 107) = 1, and the 4-layer vm_compute reading battery         *)
(*   (k = 1..4, L4 roots {53076980, 111864850} mod 107^4).                   *)
(*   Label: [Pilot . Reading-level] (Sections 1-5).  E-a anchor: algebraic   *)
(*   identities and finite-layer readings only (zero normality claim; open   *)
(*   prime-sweep slot q30720_ea_open_prime_sweep_slot stays uninhabited).    *)
(* Dependencies. From Stdlib Require Import ZArith Ring Lia Bool.            *)
(*   Zero local imports; self-contained without hya_sweep_l107_base.         *)
(* References. BBP quadratic q(j) = 120*j^2 + 151*j + 47 with discriminant   *)
(*   1208^2 - 4*960*376 = 15424 = 64*241; distinct from mod-128/256 2-adic   *)
(*   quadratics in pi_norm_linform_ladder.v:264,:283 and                     *)
(*   pi_norm_ladder_down5..29.v, and self-contained beyond the external      *)
(*   one-way forward bridge hya_sweep_l107_base.v:1070 (p_bbp_quad :346).    *)
(* Constructivity. All carriers, equalities, equivalences, divisibility      *)
(*   predicates, and reading pins live in Set (zero Prop faces); transparent *)
(*   Defined proofs; axiom-free; every export closes under the global        *)
(*   context; zero classical/real imports; GRADE tags mark every proof.      *)
(* Build. rocq compile -native-compiler no -q -Q . ""                        *)
(*   pi_norm_hensel_q30720_identity_face.v ; rocqchk -o -bytecode-compiler   *)
(*   yes -Q . "" pi_norm_hensel_q30720_identity_face.                        *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Ring Lia Bool.
Open Scope Z_scope.

(* ===== Section 1. Set-level carriers and self-contained definitions.
   Label: [Pilot . Reading-level].  All logical and arithmetic carriers live
   in Set with zero Prop declarations.  The BBP quadratics and companion
   constants are defined self-containedly from Stdlib without importing
   hya_sweep_l107_base.  q30720_ea_open_prime_sweep_slot is an uninhabited
   E-a honesty carrier separating finite-layer algebraic readings from any
   external prime-sweep or normality claim. ===== *)

Inductive hq_Id {A : Set} (x : A) : A -> Set :=
| hq_id_refl : hq_Id x x.

Arguments hq_id_refl {A} {x}.

Definition hq_BoolT (b : bool) : Set := @hq_Id bool true b.

Definition hq_Zle (a b : Z) : Set := hq_BoolT (a <=? b)%Z.

Definition hq_Zlt (a b : Z) : Set := hq_BoolT (a <? b)%Z.

Inductive hq_False : Set := .

Definition hq_Not (A : Set) : Set := A -> hq_False.

Definition hq_NeqZ (x y : Z) : Set := hq_Not (hq_Id x y).

Inductive hq_and2 (A B : Set) : Set :=
| hq_and2_i : A -> B -> hq_and2 A B.

Inductive hq_and3 (A B C : Set) : Set :=
| hq_and3_i : A -> B -> C -> hq_and3 A B C.

Inductive hq_iff (A B : Set) : Set :=
| hq_iff_i : (A -> B) -> (B -> A) -> hq_iff A B.

Inductive hq_Zdiv (d n : Z) : Set :=
| hq_zdiv_i : forall q0 : Z, hq_Id n (q0 * d)%Z -> hq_Zdiv d n.

Arguments hq_zdiv_i {d n} q0 _.

Definition hq_v107_exact (k : nat) (n : Z) : Set :=
  hq_and2 (hq_Zdiv (107 ^ Z.of_nat k) n)
          (hq_Not (hq_Zdiv (107 ^ Z.of_nat (S k)) n)).

Definition q_bbp (j : Z) : Z := 120 * j * j + 151 * j + 47.

Definition p_bbp (j : Z) : Z := 8 * q_bbp j.

Definition u_bbp (j : Z) : Z := 240 * j + 151.

Definition w_bbp (j : Z) : Z := 1920 * j + 1208.

Definition bbp_disc_base : Z := 241.

Definition bbp_disc_scaled : Z := 15424.

Definition bbp_scale_q : Z := 30720.

Definition bbp_scale_p : Z := 3840.

Definition hensel_p : Z := 107.

Definition hensel_pk (k : nat) : Z := 107 ^ Z.of_nat k.

Definition err_form_4w (j : Z) : Z := 4 * w_bbp j * w_bbp j - 61696.

Definition err_form_wp (j : Z) : Z := w_bbp j * w_bbp j - 30720 * p_bbp j.

(* UNINHABITED open program carrier (E-a honesty anchor).
   Represents an external prime-sweep divisibility interface across an
   abstract prime modulus ell and external bridge predicate bridge_ok;
   only ell = 107 and layers k = 1..4 are proved below, with zero
   irrationality-measure or normality claim. *)
Definition q30720_ea_open_prime_sweep_slot
    (ell : Z) (bridge_ok : Z -> Set) : Set :=
  forall (k : nat) (j : Z),
    bridge_ok j ->
    hq_and2
      (hq_Zdiv (ell ^ Z.of_nat k) (q_bbp j))
      (hq_Zdiv (ell ^ Z.of_nat k) (w_bbp j * w_bbp j - 15424)).

(* Layer pointwise boolean checker verifying exact valuation v_107 = k for
   q(j), u(j)^2 - 241, and w(j)^2 - 15424, together with the valid 3840*p_bbp
   identity and non-vanishing discrepancies against the two mis-scaled forms. *)
Definition q30720_layer_point_ok_b (k : nat) (j : Z) : bool :=
  ((Z.modulo (q_bbp j) (hensel_pk k) =? 0)%Z
   && negb (Z.modulo (q_bbp j) (hensel_pk (S k)) =? 0)%Z
   && (Z.modulo (p_bbp j) (hensel_pk k) =? 0)%Z
   && negb (Z.modulo (p_bbp j) (hensel_pk (S k)) =? 0)%Z
   && (Z.modulo (u_bbp j * u_bbp j - 241) (hensel_pk k) =? 0)%Z
   && negb (Z.modulo (u_bbp j * u_bbp j - 241) (hensel_pk (S k)) =? 0)%Z
   && (Z.modulo (w_bbp j * w_bbp j - 15424) (hensel_pk k) =? 0)%Z
   && negb (Z.modulo (w_bbp j * w_bbp j - 15424) (hensel_pk (S k)) =? 0)%Z
   && ((w_bbp j * w_bbp j - 3840 * p_bbp j) =? 15424)%Z
   && negb (err_form_4w j =? 30720 * q_bbp j)%Z
   && negb (err_form_wp j =? 15424)%Z
   && negb (err_form_wp j =? 30720 * q_bbp j)%Z).

(* Full layer pair checker covering both roots, exact quotients, modular
   witness recovery, and Vieta sum/product identities modulo 107^k. *)
Definition q30720_layer_pair_ok_b
    (k : nat) (r_m r_p s_pos inv240 inv1920 inv120 q_m q_p : Z) : bool :=
  let m := hensel_pk k in
  let wm := (-8 * s_pos) mod m in
  let wp := (8 * s_pos) mod m in
  ((0 <=? r_m)%Z && (r_m <? m)%Z
   && (0 <=? r_p)%Z && (r_p <? m)%Z
   && negb (r_m =? r_p)%Z
   && q30720_layer_point_ok_b k r_m
   && q30720_layer_point_ok_b k r_p
   && (Z.div (q_bbp r_m) m =? q_m)%Z
   && (Z.div (q_bbp r_p) m =? q_p)%Z
   && (Z.div (w_bbp r_m * w_bbp r_m - 15424) m =? 30720 * q_m)%Z
   && (Z.div (w_bbp r_p * w_bbp r_p - 15424) m =? 30720 * q_p)%Z
   && (Z.div (u_bbp r_m * u_bbp r_m - 241) m =? 480 * q_m)%Z
   && (Z.div (u_bbp r_p * u_bbp r_p - 241) m =? 480 * q_p)%Z
   && (Z.modulo (s_pos * s_pos - 241) m =? 0)%Z
   && negb (Z.modulo (s_pos * s_pos - 241) (hensel_pk (S k)) =? 0)%Z
   && ((inv240 * 240) mod m =? 1)%Z
   && ((inv1920 * 1920) mod m =? 1)%Z
   && ((inv120 * 120) mod m =? 1)%Z
   && (w_bbp r_m mod m =? wm)%Z
   && (w_bbp r_p mod m =? wp)%Z
   && (((-1208 + wm) * inv1920) mod m =? r_m)%Z
   && (((-1208 + wp) * inv1920) mod m =? r_p)%Z
   && (((-151 - s_pos) * inv240) mod m =? r_m)%Z
   && (((-151 + s_pos) * inv240) mod m =? r_p)%Z
   && ((wm * wm) mod m =? 15424 mod m)%Z
   && ((wp * wp) mod m =? 15424 mod m)%Z
   && ((r_m + r_p) mod m =? (-151 * inv120) mod m)%Z
   && ((r_m * r_p) mod m =? (47 * inv120) mod m)%Z).

(* ===== Section 2. Universal Z-ring companion-square identities.
   Label: [Pilot . Reading-level].  Every universal polynomial identity below
   is closed directly by ring over Z. ===== *)

Theorem q30720_p_bbp_expanded :
  forall j : Z, hq_Id (p_bbp j) (960 * j * j + 1208 * j + 376).
Proof.
  intro j. unfold p_bbp, q_bbp.
  assert (H : 8 * (120 * j * j + 151 * j + 47) = 960 * j * j + 1208 * j + 376) by ring.
  destruct H. apply hq_id_refl.
Defined. (* GRADE: T *)

Theorem q30720_w_eq_8u :
  forall j : Z, hq_Id (w_bbp j) (8 * u_bbp j).
Proof.
  intro j. unfold w_bbp, u_bbp.
  assert (H : 1920 * j + 1208 = 8 * (240 * j + 151)) by ring.
  destruct H. apply hq_id_refl.
Defined. (* GRADE: T *)

Theorem q30720_disc_base_formula :
  hq_Id (151 * 151 - 4 * 120 * 47) bbp_disc_base.
Proof.
  unfold bbp_disc_base.
  assert (H : 151 * 151 - 4 * 120 * 47 = 241) by ring.
  destruct H. apply hq_id_refl.
Defined. (* GRADE: M *)

Theorem q30720_disc_scaled_factor :
  hq_Id bbp_disc_scaled (64 * bbp_disc_base).
Proof.
  unfold bbp_disc_scaled, bbp_disc_base.
  assert (H : 15424 = 64 * 241) by ring.
  destruct H. apply hq_id_refl.
Defined. (* GRADE: M *)

Theorem q30720_disc_quadratic_formula :
  hq_Id (1208 * 1208 - 4 * 960 * 376) bbp_disc_scaled.
Proof.
  unfold bbp_disc_scaled.
  assert (H : 1208 * 1208 - 4 * 960 * 376 = 15424) by ring.
  destruct H. apply hq_id_refl.
Defined. (* GRADE: T *)

Theorem q30720_scale_q_factor :
  hq_Id bbp_scale_q (64 * 480).
Proof.
  unfold bbp_scale_q.
  assert (H : 30720 = 64 * 480) by ring.
  destruct H. apply hq_id_refl.
Defined. (* GRADE: M *)

Theorem q30720_scale_p_factor :
  hq_Id bbp_scale_p (8 * 480).
Proof.
  unfold bbp_scale_p.
  assert (H : 3840 = 8 * 480) by ring.
  destruct H. apply hq_id_refl.
Defined. (* GRADE: M *)

Theorem q30720_main_identity :
  forall j : Z, hq_Id (30720 * q_bbp j) (w_bbp j * w_bbp j - 15424).
Proof.
  intro j. unfold q_bbp, w_bbp.
  assert (H : 30720 * (120 * j * j + 151 * j + 47) =
              (1920 * j + 1208) * (1920 * j + 1208) - 15424) by ring.
  destruct H. apply hq_id_refl.
Defined. (* GRADE: T *)

Theorem q30720_main_identity_const :
  forall j : Z,
    hq_Id (bbp_scale_q * q_bbp j) (w_bbp j * w_bbp j - bbp_disc_scaled).
Proof.
  intro j. unfold bbp_scale_q, bbp_disc_scaled, q_bbp, w_bbp.
  assert (H : 30720 * (120 * j * j + 151 * j + 47) =
              (1920 * j + 1208) * (1920 * j + 1208) - 15424) by ring.
  destruct H. apply hq_id_refl.
Defined. (* GRADE: T *)

Theorem q30720_alt_diff_identity :
  forall j : Z, hq_Id (w_bbp j * w_bbp j - 30720 * q_bbp j) 15424.
Proof.
  intro j. unfold q_bbp, w_bbp.
  assert (H : (1920 * j + 1208) * (1920 * j + 1208) -
              30720 * (120 * j * j + 151 * j + 47) = 15424) by ring.
  destruct H. apply hq_id_refl.
Defined. (* GRADE: T *)

Theorem q30720_reduced_identity :
  forall j : Z, hq_Id (u_bbp j * u_bbp j - 241) (480 * q_bbp j).
Proof.
  intro j. unfold u_bbp, q_bbp.
  assert (H : (240 * j + 151) * (240 * j + 151) - 241 =
              480 * (120 * j * j + 151 * j + 47)) by ring.
  destruct H. apply hq_id_refl.
Defined. (* GRADE: T *)

Theorem q30720_scale64_bridge :
  forall j : Z,
    hq_Id (64 * (u_bbp j * u_bbp j - 241)) (w_bbp j * w_bbp j - 15424).
Proof.
  intro j. unfold u_bbp, w_bbp.
  assert (H : 64 * ((240 * j + 151) * (240 * j + 151) - 241) =
              (1920 * j + 1208) * (1920 * j + 1208) - 15424) by ring.
  destruct H. apply hq_id_refl.
Defined. (* GRADE: T *)

Theorem q30720_p_bbp_identity :
  forall j : Z, hq_Id (w_bbp j * w_bbp j - 3840 * p_bbp j) 15424.
Proof.
  intro j. unfold p_bbp, q_bbp, w_bbp.
  assert (H : (1920 * j + 1208) * (1920 * j + 1208) -
              3840 * (8 * (120 * j * j + 151 * j + 47)) = 15424) by ring.
  destruct H. apply hq_id_refl.
Defined. (* GRADE: T *)

Theorem q30720_p_bbp_mul_bridge :
  forall j : Z, hq_Id (3840 * p_bbp j) (30720 * q_bbp j).
Proof.
  intro j. unfold p_bbp.
  assert (H : 3840 * (8 * q_bbp j) = 30720 * q_bbp j) by ring.
  destruct H. apply hq_id_refl.
Defined. (* GRADE: M *)

(* ===== Section 3. Positivity and universal refutation of mis-scaled forms.
   Label: [Pilot . Reading-level].  Proves q_bbp j >= 16 >= 1 for every
   integer j, establishes exact polynomial discrepancies for the two
   mis-scaled forms (4*w^2 - 61696 and w^2 - 30720*p_bbp(j)), and refutes
   both universally over Z as well as concretely at j = 0. ===== *)

Definition hq_Id_to_eq {A : Set} {x y : A} (H : hq_Id x y) : x = y :=
  match H in hq_Id _ z return (x = z) with
  | hq_id_refl => eq_refl
  end.

Lemma hq_id_sym :
  forall (A : Set) (x y : A), hq_Id x y -> hq_Id y x.
Proof.
  intros A x y H. pose proof (hq_Id_to_eq H) as Heq. destruct Heq. apply hq_id_refl.
Defined. (* GRADE: M *)

Lemma hq_id_trans :
  forall (A : Set) (x y z : A), hq_Id x y -> hq_Id y z -> hq_Id x z.
Proof.
  intros A x y z Hxy Hyz.
  pose proof (hq_Id_to_eq Hxy) as Heq1.
  pose proof (hq_Id_to_eq Hyz) as Heq2.
  destruct Heq1. destruct Heq2. apply hq_id_refl.
Defined. (* GRADE: M *)

Lemma hq_sq_nonneg :
  forall a : Z, hq_Zle 0 (a * a).
Proof.
  intro a. unfold hq_Zle, hq_BoolT.
  assert (Hnn : (0 <= a * a)%Z) by apply Z.square_nonneg.
  assert (Heq : (0 <=? a * a)%Z = true) by (apply Z.leb_le; exact Hnn).
  destruct Heq. apply hq_id_refl.
Defined. (* GRADE: M *)

Lemma hq_sq_ge_of_ge :
  forall a b : Z, hq_Zle 0 b -> hq_Zle b a -> hq_Zle (b * b) (a * a).
Proof.
  intros a b Hb Ha.
  assert (Hb' : (0 <= b)%Z) by (apply Z.leb_le; exact (eq_sym (hq_Id_to_eq Hb))).
  assert (Ha' : (b <= a)%Z) by (apply Z.leb_le; exact (eq_sym (hq_Id_to_eq Ha))).
  assert (Hsq : (b * b <= a * a)%Z) by nia.
  unfold hq_Zle, hq_BoolT.
  assert (Heq : (b * b <=? a * a)%Z = true) by (apply Z.leb_le; exact Hsq).
  destruct Heq. apply hq_id_refl.
Defined. (* GRADE: M *)

Lemma hq_sq_le_of_le_neg :
  forall a b : Z, hq_Zle 0 b -> hq_Zle a (- b) -> hq_Zle (b * b) (a * a).
Proof.
  intros a b Hb Ha.
  assert (Hb' : (0 <= b)%Z) by (apply Z.leb_le; exact (eq_sym (hq_Id_to_eq Hb))).
  assert (Ha' : (a <= - b)%Z) by (apply Z.leb_le; exact (eq_sym (hq_Id_to_eq Ha))).
  assert (Hneg : (b * b = (- b) * (- b))%Z) by ring.
  assert (Hsq : ((- b) * (- b) <= a * a)%Z) by nia.
  rewrite <- Hneg in Hsq.
  unfold hq_Zle, hq_BoolT.
  assert (Heq : (b * b <=? a * a)%Z = true) by (apply Z.leb_le; exact Hsq).
  destruct Heq. apply hq_id_refl.
Defined. (* GRADE: M *)

Theorem q30720_q_bbp_pos_all :
  forall j : Z, hq_Zle 1 (q_bbp j).
Proof.
  intro j. unfold hq_Zle, hq_BoolT.
  assert (Hpos : (1 <= q_bbp j)%Z).
  { assert (H0 : hq_Zle 0 89).
    { unfold hq_Zle, hq_BoolT.
      assert (E : (0 <=? 89)%Z = true) by reflexivity. destruct E. apply hq_id_refl. }
    assert (H151 : hq_Zle 0 151).
    { unfold hq_Zle, hq_BoolT.
      assert (E : (0 <=? 151)%Z = true) by reflexivity. destruct E. apply hq_id_refl. }
    destruct (j <=? -1)%Z eqn:Hle.
    - apply Z.leb_le in Hle.
      assert (Hule : hq_Zle (u_bbp j) (-89)).
      { unfold hq_Zle, hq_BoolT. unfold u_bbp.
        assert (E : (240 * j + 151 <=? -89)%Z = true) by (apply Z.leb_le; lia).
        destruct E. apply hq_id_refl. }
      pose proof (hq_sq_le_of_le_neg (u_bbp j) 89 H0 Hule) as Hsq.
      assert (Hsq' : (89 * 89 <= u_bbp j * u_bbp j)%Z)
        by (apply Z.leb_le; exact (eq_sym (hq_Id_to_eq Hsq))).
      pose proof (hq_Id_to_eq (hq_id_sym _ _ _ (q30720_reduced_identity j))) as Hred.
      unfold u_bbp, q_bbp in *. lia.
    - apply Z.leb_gt in Hle.
      assert (Huge : hq_Zle 151 (u_bbp j)).
      { unfold hq_Zle, hq_BoolT. unfold u_bbp.
        assert (E : (151 <=? 240 * j + 151)%Z = true) by (apply Z.leb_le; lia).
        destruct E. apply hq_id_refl. }
      pose proof (hq_sq_ge_of_ge (u_bbp j) 151 H151 Huge) as Hsq.
      assert (Hsq' : (151 * 151 <= u_bbp j * u_bbp j)%Z)
        by (apply Z.leb_le; exact (eq_sym (hq_Id_to_eq Hsq))).
      pose proof (hq_Id_to_eq (hq_id_sym _ _ _ (q30720_reduced_identity j))) as Hred.
      unfold u_bbp, q_bbp in *. lia. }
  assert (Heq : (1 <=? q_bbp j)%Z = true) by (apply Z.leb_le; exact Hpos).
  destruct Heq. apply hq_id_refl.
Defined. (* GRADE: T *)

Theorem q30720_err4w_discrepancy :
  forall j : Z,
    hq_Id (err_form_4w j - 30720 * q_bbp j) (3 * 30720 * q_bbp j).
Proof.
  intro j. unfold err_form_4w, q_bbp, w_bbp.
  assert (H : (4 * (1920 * j + 1208) * (1920 * j + 1208) - 61696 -
               30720 * (120 * j * j + 151 * j + 47) =
               3 * 30720 * (120 * j * j + 151 * j + 47))) by ring.
  destruct H. apply hq_id_refl.
Defined. (* GRADE: T *)

Theorem q30720_not_4w_sq_minus_61696_all :
  forall j : Z, hq_NeqZ (err_form_4w j) (30720 * q_bbp j).
Proof.
  intros j Heq.
  pose proof (hq_Id_to_eq (q30720_err4w_discrepancy j)) as Hdiff.
  pose proof (q30720_q_bbp_pos_all j) as Hpos.
  assert (Hpos' : (1 <= q_bbp j)%Z) by (apply Z.leb_le; exact (eq_sym (hq_Id_to_eq Hpos))).
  pose proof (hq_Id_to_eq Heq) as Heq'.
  lia.
Defined. (* GRADE: T *)

Theorem q30720_errwp_discrepancy :
  forall j : Z,
    hq_Id (err_form_wp j - 15424) (-7 * 30720 * q_bbp j).
Proof.
  intro j. unfold err_form_wp, p_bbp, q_bbp, w_bbp.
  assert (H : ((1920 * j + 1208) * (1920 * j + 1208) -
               30720 * (8 * (120 * j * j + 151 * j + 47)) - 15424 =
               -7 * 30720 * (120 * j * j + 151 * j + 47))) by ring.
  destruct H. apply hq_id_refl.
Defined. (* GRADE: T *)

Theorem q30720_not_wp_minus_15424_all :
  forall j : Z, hq_NeqZ (err_form_wp j) 15424.
Proof.
  intros j Heq.
  pose proof (hq_Id_to_eq (q30720_errwp_discrepancy j)) as Hdiff.
  pose proof (q30720_q_bbp_pos_all j) as Hpos.
  assert (Hpos' : (1 <= q_bbp j)%Z) by (apply Z.leb_le; exact (eq_sym (hq_Id_to_eq Hpos))).
  pose proof (hq_Id_to_eq Heq) as Heq'.
  lia.
Defined. (* GRADE: T *)

Theorem q30720_not_wp_minus_30720q_all :
  forall j : Z, hq_NeqZ (err_form_wp j) (30720 * q_bbp j).
Proof.
  intros j Heq.
  pose proof (hq_Id_to_eq (q30720_errwp_discrepancy j)) as Hdiff.
  pose proof (q30720_q_bbp_pos_all j) as Hpos.
  assert (Hpos' : (1 <= q_bbp j)%Z) by (apply Z.leb_le; exact (eq_sym (hq_Id_to_eq Hpos))).
  pose proof (hq_Id_to_eq Heq) as Heq'.
  lia.
Defined. (* GRADE: T *)

Theorem q30720_err4w_counterexample_j0 :
  hq_NeqZ (err_form_4w 0) (30720 * q_bbp 0).
Proof.
  intro H.
  assert (Hcheck : negb (err_form_4w 0 =? 30720 * q_bbp 0)%Z = true).
  { vm_compute. reflexivity. }
  pose proof (hq_Id_to_eq H) as Heq.
  rewrite Heq in Hcheck. discriminate Hcheck.
Defined. (* GRADE: C *)

Theorem q30720_errwp_counterexample_j0 :
  hq_and2 (hq_NeqZ (err_form_wp 0) 15424)
          (hq_NeqZ (err_form_wp 0) (30720 * q_bbp 0)).
Proof.
  assert (H1 : negb (err_form_wp 0 =? 15424)%Z = true).
  { vm_compute. reflexivity. }
  assert (H2 : negb (err_form_wp 0 =? 30720 * q_bbp 0)%Z = true).
  { vm_compute. reflexivity. }
  apply hq_and2_i; intro Heq; pose proof (hq_Id_to_eq Heq) as Heq';
    [rewrite Heq' in H1 | rewrite Heq' in H2]; discriminate.
Defined. (* GRADE: C *)

(* ===== Section 4. Coprimality gcd(30720, 107) = 1, universal divisibility
   equivalences, and bidirectional witness-root inversion.
   Label: [Pilot . Reading-level].  Proves Bezout power lifting for any
   coprime pair (c, m), instantiates c in {30720, 480, 3840} at m = 107 to
   give forall k j, 107^k | q(j) <-> 107^k | (w(j)^2 - 15424) (plus reduced,
   p_bbp, and exact-valuation variants), and proves bidirectional linear
   witness inversion j = (-1208 + w) * 1920^{-1} mod m. ===== *)

Theorem q30720_gcd_30720_107 :
  hq_Id (Z.gcd 30720 107) 1.
Proof.
  vm_compute. apply hq_id_refl.
Defined. (* GRADE: C *)

Theorem q30720_bezout_30720_107 :
  hq_Id (39 * 30720 + (-11197) * 107) 1.
Proof.
  assert (H : 39 * 30720 + (-11197) * 107 = 1) by ring.
  destruct H. apply hq_id_refl.
Defined. (* GRADE: M *)

Theorem q30720_bezout_480_107 :
  hq_Id (35 * 480 + (-157) * 107) 1.
Proof.
  assert (H : 35 * 480 + (-157) * 107 = 1) by ring.
  destruct H. apply hq_id_refl.
Defined. (* GRADE: M *)

Theorem q30720_bezout_3840_107 :
  hq_Id ((-9) * 3840 + 323 * 107) 1.
Proof.
  assert (H : (-9) * 3840 + 323 * 107 = 1) by ring.
  destruct H. apply hq_id_refl.
Defined. (* GRADE: M *)

Lemma hq_bezout_pow :
  forall (u v c m : Z),
    hq_Id (u * c + v * m) 1 ->
    forall k : nat,
      { uk : Z & { vk : Z & hq_Id (uk * c + vk * m ^ Z.of_nat k) 1 } }.
Proof.
  intros u v c m Hbez k.
  induction k as [| k' IH].
  - exists 0%Z. exists 1%Z.
    unfold hensel_pk.
    rewrite Nat2Z.inj_0, Z.pow_0_r.
    assert (H : (0 * c + 1 * 1 = 1)%Z) by ring.
    destruct H. apply hq_id_refl.
  - destruct IH as [uk' [vk' Hk']].
    pose proof (hq_Id_to_eq Hbez) as Hbez'.
    pose proof (hq_Id_to_eq Hk') as Hk'eq.
    set (uk := (uk' * u * c + uk' * v * m + vk' * u * m ^ Z.of_nat k')%Z).
    set (vk := (vk' * v)%Z).
    exists uk. exists vk.
    assert (Hpow : (m ^ Z.of_nat (S k') = m * m ^ Z.of_nat k')%Z).
    { rewrite Nat2Z.inj_succ. apply Z.pow_succ_r. apply Nat2Z.is_nonneg. }
    assert (Hstep : (uk * c + vk * m ^ Z.of_nat (S k') = 1)%Z).
    { rewrite Hpow. unfold uk, vk.
      assert (Halg : ((uk' * u * c + uk' * v * m + vk' * u * m ^ Z.of_nat k') * c +
                      (vk' * v) * (m * m ^ Z.of_nat k') =
                      (uk' * c + vk' * m ^ Z.of_nat k') * (u * c + v * m))%Z) by ring.
      rewrite Halg, Hk'eq, Hbez'. ring. }
    destruct Hstep. apply hq_id_refl.
Defined. (* GRADE: T *)

Lemma hq_div_mul_cancel :
  forall (u v c m : Z),
    hq_Id (u * c + v * m) 1 ->
    forall (k : nat) (x : Z),
      hq_iff (hq_Zdiv (m ^ Z.of_nat k) x)
             (hq_Zdiv (m ^ Z.of_nat k) (c * x)).
Proof.
  intros u v c m Hbez k x.
  apply hq_iff_i.
  - intros [q0 Hq0].
    pose proof (hq_Id_to_eq Hq0) as Hq0eq.
    exists (c * q0)%Z.
    assert (Halg : (c * (q0 * m ^ Z.of_nat k) = (c * q0) * m ^ Z.of_nat k)%Z) by ring.
    rewrite <- Hq0eq in Halg.
    destruct Halg. apply hq_id_refl.
  - intros [q0 Hq0].
    pose proof (hq_Id_to_eq Hq0) as Hq0eq.
    destruct (hq_bezout_pow u v c m Hbez k) as [uk [vk Hpow]].
    pose proof (hq_Id_to_eq Hpow) as Hpoweq.
    exists (uk * q0 + vk * x)%Z.
    assert (H1 : ((uk * q0 + vk * x) * m ^ Z.of_nat k =
                  uk * (q0 * m ^ Z.of_nat k) + x * (vk * m ^ Z.of_nat k))%Z) by ring.
    assert (H2 : (uk * (q0 * m ^ Z.of_nat k) = uk * (c * x))%Z) by (rewrite Hq0eq; ring).
    assert (H3 : (uk * (c * x) + x * (vk * m ^ Z.of_nat k) =
                  x * (uk * c + vk * m ^ Z.of_nat k))%Z) by ring.
    assert (H4 : (x * (uk * c + vk * m ^ Z.of_nat k) = x * 1)%Z) by (rewrite Hpoweq; ring).
    assert (H5 : (x * 1 = x)%Z) by ring.
    assert (Htot : (x = (uk * q0 + vk * x) * m ^ Z.of_nat k)%Z) by lia.
    destruct Htot. apply hq_id_refl.
Defined. (* GRADE: T *)

Lemma hq_iff_trans_aux :
  forall (A B C : Set), hq_iff A B -> hq_iff B C -> hq_iff A C.
Proof.
  intros A B C [HAB1 HAB2] [HBC1 HBC2].
  apply hq_iff_i.
  - intro a. exact (HBC1 (HAB1 a)).
  - intro c. exact (HAB2 (HBC2 c)).
Defined. (* GRADE: M *)

Lemma hq_div_iff_via_eq :
  forall (d a b : Z),
    hq_Id a b ->
    hq_iff (hq_Zdiv d a) (hq_Zdiv d b).
Proof.
  intros d a b Hab.
  pose proof (hq_Id_to_eq Hab) as Heq.
  apply hq_iff_i; intro H; destruct Heq; exact H.
Defined. (* GRADE: M *)

Theorem q30720_div_iff_all :
  forall (k : nat) (j : Z),
    hq_iff (hq_Zdiv (107 ^ Z.of_nat k) (q_bbp j))
           (hq_Zdiv (107 ^ Z.of_nat k) (w_bbp j * w_bbp j - 15424)).
Proof.
  intros k j.
  eapply hq_iff_trans_aux.
  - exact (hq_div_mul_cancel 39 (-11197) 30720 107 q30720_bezout_30720_107 k (q_bbp j)).
  - apply hq_div_iff_via_eq. exact (q30720_main_identity j).
Defined. (* GRADE: T *)

Theorem q30720_div_reduced_iff_all :
  forall (k : nat) (j : Z),
    hq_iff (hq_Zdiv (107 ^ Z.of_nat k) (q_bbp j))
           (hq_Zdiv (107 ^ Z.of_nat k) (u_bbp j * u_bbp j - 241)).
Proof.
  intros k j.
  eapply hq_iff_trans_aux.
  - exact (hq_div_mul_cancel 35 (-157) 480 107 q30720_bezout_480_107 k (q_bbp j)).
  - apply hq_div_iff_via_eq.
    exact (hq_id_sym _ _ _ (q30720_reduced_identity j)).
Defined. (* GRADE: T *)

Theorem q30720_div_p_bbp_iff_all :
  forall (k : nat) (j : Z),
    hq_iff (hq_Zdiv (107 ^ Z.of_nat k) (p_bbp j))
           (hq_Zdiv (107 ^ Z.of_nat k) (w_bbp j * w_bbp j - 15424)).
Proof.
  intros k j.
  eapply hq_iff_trans_aux.
  - exact (hq_div_mul_cancel (-9) 323 3840 107 q30720_bezout_3840_107 k (p_bbp j)).
  - apply hq_div_iff_via_eq.
    apply hq_id_sym.
    assert (Heq : (3840 * p_bbp j = w_bbp j * w_bbp j - 15424)%Z).
    { pose proof (hq_Id_to_eq (q30720_p_bbp_mul_bridge j)) as Hm.
      pose proof (hq_Id_to_eq (q30720_main_identity j)) as Hi.
      lia. }
    destruct Heq. apply hq_id_refl.
Defined. (* GRADE: T *)

Theorem q30720_exact_val_iff_all :
  forall (k : nat) (j : Z),
    hq_iff (hq_v107_exact k (q_bbp j))
           (hq_v107_exact k (w_bbp j * w_bbp j - 15424)).
Proof.
  intros k j.
  destruct (q30720_div_iff_all k j) as [Hk_f Hk_b].
  destruct (q30720_div_iff_all (S k) j) as [Hsk_f Hsk_b].
  apply hq_iff_i.
  - intros [Hdiv Hndiv].
    apply hq_and2_i.
    + exact (Hk_f Hdiv).
    + intro Hdiv_sk. exact (Hndiv (Hsk_b Hdiv_sk)).
  - intros [Hdiv Hndiv].
    apply hq_and2_i.
    + exact (Hk_b Hdiv).
    + intro Hdiv_sk. exact (Hndiv (Hsk_f Hdiv_sk)).
Defined. (* GRADE: T *)

Theorem q30720_linear_inv_forward :
  forall (m j w0 inv1920 : Z),
    hq_Zdiv m (inv1920 * 1920 - 1) ->
    hq_Zdiv m (w_bbp j - w0) ->
    hq_Zdiv m ((-1208 + w0) * inv1920 - j).
Proof.
  intros m j w0 inv1920 [a Ha] [b Hb].
  pose proof (hq_Id_to_eq Ha) as Haeq.
  pose proof (hq_Id_to_eq Hb) as Hbeq.
  exists (j * a - b * inv1920)%Z.
  unfold w_bbp in *.
  assert (H2 : ((-1208 + w0) * inv1920 - j =
                (- ((1920 * j + 1208) - w0)) * inv1920 +
                j * (inv1920 * 1920 - 1))%Z) by ring.
  rewrite Haeq in H2.
  assert (H3 : (j * (a * m) = j * a * m)%Z) by ring.
  assert (H4 : ((- ((1920 * j + 1208) - w0)) * inv1920 =
                - (b * inv1920) * m)%Z) by (rewrite Hbeq; ring).
  assert (H5 : ((-1208 + w0) * inv1920 - j = (j * a - b * inv1920) * m)%Z) by lia.
  destruct H5. apply hq_id_refl.
Defined. (* GRADE: T *)

Theorem q30720_linear_inv_backward :
  forall (m j w0 inv1920 : Z),
    hq_Zdiv m (inv1920 * 1920 - 1) ->
    hq_Zdiv m ((-1208 + w0) * inv1920 - j) ->
    hq_Zdiv m (w_bbp j - w0).
Proof.
  intros m j w0 inv1920 [a Ha] [c Hc].
  pose proof (hq_Id_to_eq Ha) as Haeq.
  pose proof (hq_Id_to_eq Hc) as Hceq.
  exists ((-1920) * c + a * (w0 - 1208))%Z.
  unfold w_bbp.
  assert (H1 : (1920 * j + 1208 - w0 =
                (-1920) * ((-1208 + w0) * inv1920 - j) +
                (inv1920 * 1920 - 1) * (w0 - 1208))%Z) by ring.
  rewrite Haeq in H1.
  assert (H3 : ((-1920) * (c * m) = (-1920) * c * m)%Z) by ring.
  assert (H3b : ((a * m) * (w0 - 1208) = a * (w0 - 1208) * m)%Z) by ring.
  assert (H4 : (1920 * j + 1208 - w0 =
                ((-1920) * c + a * (w0 - 1208)) * m)%Z) by lia.
  destruct H4. apply hq_id_refl.
Defined. (* GRADE: T *)

(* ===== Section 5. Four-layer vm_compute pointwise reading battery (k = 1..4).
   Label: [Pilot . Reading-level].  Pins every root pair, companion witness,
   exact quotient, strict v_107 = k non-divisibility by 107^(k+1), Vieta
   relation, bidirectional linear witness recovery, and Newton-Hensel lifts
   across k = 1, 2, 3, 4, including L4 roots {53076980, 111864850} mod 107^4
   and true modulus 107^5 = 14025517307. ===== *)

(* --- Layer 1 (k = 1, 107^1 = 107): roots {58, 95} --- *)

Definition l1_mod : Z := 107.
Definition l1_s_pos : Z := 53.
Definition l1_inv240 : Z := 70.
Definition l1_inv1920 : Z := 89.
Definition l1_inv120 : Z := 33.
Definition l1_r_m : Z := 58.
Definition l1_r_p : Z := 95.
Definition l1_w_m : Z := 4.
Definition l1_w_p : Z := 103.
Definition l1_q_m : Z := 3855.
Definition l1_q_p : Z := 10256.

Theorem q30720_pin_layer1_pair :
  hq_BoolT (q30720_layer_pair_ok_b 1%nat
              l1_r_m l1_r_p l1_s_pos l1_inv240 l1_inv1920 l1_inv120
              l1_q_m l1_q_p).
Proof.
  vm_compute. apply hq_id_refl.
Defined. (* GRADE: C *)

Theorem q30720_pin_layer1_exact_vals :
  hq_and3
    (hq_Id (q_bbp l1_r_m) (3855 * 107))
    (hq_Id (w_bbp l1_r_m * w_bbp l1_r_m - 15424) (118425600 * 107))
    (hq_Id (w_bbp l1_r_p * w_bbp l1_r_p - 15424) (315064320 * 107)).
Proof.
  vm_compute. apply hq_and3_i; apply hq_id_refl.
Defined. (* GRADE: C *)

(* --- Layer 2 (k = 2, 107^2 = 11449): roots {8120 (+s), 10865 (-s)} --- *)

Definition l2_mod : Z := 11449.
Definition l2_s_pos : Z := 2621.
Definition l2_inv240 : Z := 3387.
Definition l2_inv1920 : Z := 7579.
Definition l2_inv120 : Z := 6774.
Definition l2_r_m : Z := 10865.
Definition l2_r_p : Z := 8120.
Definition l2_w_m : Z := 1930.
Definition l2_w_p : Z := 9519.
Definition l2_q_m : Z := 1237438.
Definition l2_q_p : Z := 691183.

Theorem q30720_pin_layer2_pair :
  hq_BoolT (q30720_layer_pair_ok_b 2%nat
              l2_r_m l2_r_p l2_s_pos l2_inv240 l2_inv1920 l2_inv120
              l2_q_m l2_q_p).
Proof.
  vm_compute. apply hq_id_refl.
Defined. (* GRADE: C *)

Theorem q30720_pin_layer2_exact_vals :
  hq_and3
    (hq_Id (q_bbp l2_r_p) (691183 * 11449))
    (hq_Id (w_bbp l2_r_p * w_bbp l2_r_p - 15424) (21233141760 * 11449))
    (hq_Id (w_bbp l2_r_m * w_bbp l2_r_m - 15424) (38014095360 * 11449)).
Proof.
  vm_compute. apply hq_and3_i; apply hq_id_refl.
Defined. (* GRADE: C *)

(* --- Layer 3 (k = 3, 107^3 = 1225043): roots {385937 (+s), 400131 (-s)} --- *)

Definition l3_mod : Z := 1225043.
Definition l3_s_pos : Z := 746806.
Definition l3_inv240 : Z := 678878.
Definition l3_inv1920 : Z := 1003642.
Definition l3_inv120 : Z := 132713.
Definition l3_r_m : Z := 400131.
Definition l3_r_p : Z := 385937.
Definition l3_w_m : Z := 150767.
Definition l3_w_p : Z := 1074276.
Definition l3_q_m : Z := 15683236.
Definition l3_q_p : Z := 14590298.

Theorem q30720_pin_layer3_pair :
  hq_BoolT (q30720_layer_pair_ok_b 3%nat
              l3_r_m l3_r_p l3_s_pos l3_inv240 l3_inv1920 l3_inv120
              l3_q_m l3_q_p).
Proof.
  vm_compute. apply hq_id_refl.
Defined. (* GRADE: C *)

Theorem q30720_pin_layer3_exact_vals :
  hq_and3
    (hq_Id (q_bbp l3_r_p) (14590298 * 1225043))
    (hq_Id (w_bbp l3_r_p * w_bbp l3_r_p - 15424) (448213954560 * 1225043))
    (hq_Id (w_bbp l3_r_m * w_bbp l3_r_m - 15424) (481789009920 * 1225043)).
Proof.
  vm_compute. apply hq_and3_i; apply hq_id_refl.
Defined. (* GRADE: C *)

(* --- Layer 4 (k = 4, 107^4 = 131079601, 107^5 = 14025517307):
       L4 roots {53076980 (-s), 111864850 (+s)} --- *)

Definition l4_mod : Z := 131079601.
Definition l4_mod_next : Z := 14025517307.
Definition l4_s_pos : Z := 107325547.
Definition l4_s_neg : Z := 23754054.
Definition l4_inv240 : Z := 130533436.
Definition l4_inv1920 : Z := 81856480.
Definition l4_inv120 : Z := 129987271.
Definition l4_r_m : Z := 53076980.
Definition l4_r_p : Z := 111864850.
Definition l4_w_m : Z := 58952831.
Definition l4_w_p : Z := 72126770.
Definition l4_q_m : Z := 2579042827.
Definition l4_q_p : Z := 11456011197.

Theorem q30720_pin_layer4_moduli :
  hq_and2 (hq_Id (hensel_pk 4%nat) l4_mod)
          (hq_Id (hensel_pk 5%nat) l4_mod_next).
Proof.
  vm_compute. apply hq_and2_i; apply hq_id_refl.
Defined. (* GRADE: C *)

Theorem q30720_pin_layer4_pair :
  hq_BoolT (q30720_layer_pair_ok_b 4%nat
              l4_r_m l4_r_p l4_s_pos l4_inv240 l4_inv1920 l4_inv120
              l4_q_m l4_q_p).
Proof.
  vm_compute. apply hq_id_refl.
Defined. (* GRADE: C *)

Theorem q30720_pin_layer4_exact_vals :
  hq_and3
    (hq_Id (q_bbp l4_r_m) (2579042827 * 131079601))
    (hq_Id (w_bbp l4_r_m * w_bbp l4_r_m - 15424) (79228195645440 * 131079601))
    (hq_Id (w_bbp l4_r_p * w_bbp l4_r_p - 15424) (351928663971840 * 131079601)).
Proof.
  vm_compute. apply hq_and3_i; apply hq_id_refl.
Defined. (* GRADE: C *)

Theorem q30720_pin_layer4_nondiv_k5 :
  hq_and2
    (hq_BoolT (negb (Z.modulo (q_bbp l4_r_m) 14025517307 =? 0)%Z))
    (hq_BoolT (negb (Z.modulo (q_bbp l4_r_p) 14025517307 =? 0)%Z)).
Proof.
  vm_compute. apply hq_and2_i; apply hq_id_refl.
Defined. (* GRADE: C *)

Theorem q30720_pin_layer4_root_digits :
  hq_and2
    (hq_Id (Z.modulo l4_q_m 107) 106)
    (hq_Id (Z.modulo l4_q_p 107) 22).
Proof.
  vm_compute. apply hq_and2_i; apply hq_id_refl.
Defined. (* GRADE: C *)

(* --- Newton-Hensel lifting pins across k = 1 -> 2 -> 3 -> 4 --- *)

Definition q30720_newton_step_ok_b
    (k : nat) (s_k inv_2s s_next inv_um inv_up : Z) : bool :=
  let m := hensel_pk k in
  let m_next := hensel_pk (S k) in
  let inv240_k := match k with
                  | 1%nat => l1_inv240
                  | 2%nat => l2_inv240
                  | 3%nat => l3_inv240
                  | _ => l4_inv240
                  end in
  let inv240_next := match k with
                     | 1%nat => l2_inv240
                     | 2%nat => l3_inv240
                     | 3%nat => l4_inv240
                     | _ => l4_inv240
                     end in
  let r_m := Z.modulo ((-151 - s_k) * inv240_k) m in
  let r_p := Z.modulo ((-151 + s_k) * inv240_k) m in
  let r_m_next := Z.modulo ((-151 - s_next) * inv240_next) m_next in
  let r_p_next := Z.modulo ((-151 + s_next) * inv240_next) m_next in
  (((inv_2s * (2 * s_k)) mod m_next =? 1)%Z
   && (((s_k - (s_k * s_k - 241) * inv_2s) mod m_next) =? s_next)%Z
   && ((inv_um * u_bbp r_m) mod m_next =? 1)%Z
   && ((inv_up * u_bbp r_p) mod m_next =? 1)%Z
   && (((r_m - q_bbp r_m * inv_um) mod m_next) =? r_m_next)%Z
   && (((r_p - q_bbp r_p * inv_up) mod m_next) =? r_p_next)%Z
   && (r_m_next mod m =? r_m)%Z
   && (r_p_next mod m =? r_p)%Z).

Theorem q30720_pin_lift_1_to_2 :
  hq_BoolT (q30720_newton_step_ok_b 1%nat 53 11341 2621 965 11233).
Proof.
  vm_compute. apply hq_id_refl.
Defined. (* GRADE: C *)

Theorem q30720_pin_lift_2_to_3 :
  hq_BoolT (q30720_newton_step_ok_b 2%nat 2621 681696 746806 445550 928330).
Proof.
  vm_compute. apply hq_id_refl.
Defined. (* GRADE: C *)

Theorem q30720_pin_lift_3_to_4 :
  hq_BoolT (q30720_newton_step_ok_b 3%nat 746806 24919229 107325547 87366358 75564361).
Proof.
  vm_compute. apply hq_id_refl.
Defined. (* GRADE: C *)

(* --- Flagship Set-typed exact-valuation witness package at Layer 4
       (direct Set inhabitants for both L4 roots {53076980, 111864850}) --- *)

Lemma hq_not_zdiv_of_mod_nonzero :
  forall (d n : Z),
    hq_BoolT (negb (d =? 0)%Z) ->
    hq_BoolT (negb (Z.modulo n d =? 0)%Z) ->
    hq_Not (hq_Zdiv d n).
Proof.
  intros d n Hdn Hnz [q0 Hq0].
  pose proof (hq_Id_to_eq Hdn) as Hdn'.
  pose proof (hq_Id_to_eq Hnz) as Hnz'.
  pose proof (hq_Id_to_eq Hq0) as Hq0eq.
  assert (Hdn0 : d <> 0%Z).
  { intro Hd0. rewrite Hd0 in Hdn'. discriminate Hdn'. }
  assert (Hqdm : (q0 * d = d * (q0 * d / d) + (q0 * d) mod d)%Z)
    by (apply Z.div_mod; exact Hdn0).
  assert (Hqd : (q0 * d / d = q0)%Z) by (apply Z.div_mul; exact Hdn0).
  assert (Hmod0 : ((q0 * d) mod d = 0)%Z) by lia.
  assert (Hrem : (Z.modulo n d = 0)%Z).
  { rewrite Hq0eq. exact Hmod0. }
  rewrite Hrem in Hnz'. discriminate Hnz'.
Defined. (* GRADE: M *)

Theorem q30720_l4_roots_exact_v107_set :
  hq_and3
    (hq_v107_exact 4%nat (q_bbp l4_r_m))
    (hq_and2
       (hq_v107_exact 4%nat (w_bbp l4_r_m * w_bbp l4_r_m - 15424))
       (hq_v107_exact 4%nat (q_bbp l4_r_p)))
    (hq_v107_exact 4%nat (w_bbp l4_r_p * w_bbp l4_r_p - 15424)).
Proof.
  assert (Hnm : hq_Not (hq_Zdiv (hensel_pk 5%nat) (q_bbp l4_r_m))).
  { apply (hq_not_zdiv_of_mod_nonzero (hensel_pk 5%nat) (q_bbp l4_r_m));
      vm_compute; apply hq_id_refl. }
  assert (Hnp : hq_Not (hq_Zdiv (hensel_pk 5%nat) (q_bbp l4_r_p))).
  { apply (hq_not_zdiv_of_mod_nonzero (hensel_pk 5%nat) (q_bbp l4_r_p));
      vm_compute; apply hq_id_refl. }
  assert (Hqm : hq_Zdiv (hensel_pk 4%nat) (q_bbp l4_r_m)).
  { apply (hq_zdiv_i 2579042827%Z). vm_compute. apply hq_id_refl. }
  assert (Hqp : hq_Zdiv (hensel_pk 4%nat) (q_bbp l4_r_p)).
  { apply (hq_zdiv_i 11456011197%Z). vm_compute. apply hq_id_refl. }
  destruct (q30720_exact_val_iff_all 4%nat l4_r_m) as [Hiff_m _].
  destruct (q30720_exact_val_iff_all 4%nat l4_r_p) as [Hiff_p _].
  apply hq_and3_i.
  - exact (@hq_and2_i _ _ Hqm Hnm).
  - apply hq_and2_i.
    + exact (Hiff_m (@hq_and2_i _ _ Hqm Hnm)).
    + exact (@hq_and2_i _ _ Hqp Hnp).
  - exact (Hiff_p (@hq_and2_i _ _ Hqp Hnp)).
Defined. (* GRADE: T *)

(* ===== Section 6. Tail assumption audit (all exports). ===== *)

Print Assumptions hq_Id_to_eq.
Print Assumptions hq_id_sym.
Print Assumptions hq_id_trans.
Print Assumptions hq_sq_nonneg.
Print Assumptions hq_sq_ge_of_ge.
Print Assumptions hq_sq_le_of_le_neg.
Print Assumptions q30720_ea_open_prime_sweep_slot.
Print Assumptions q30720_p_bbp_expanded.
Print Assumptions q30720_w_eq_8u.
Print Assumptions q30720_disc_base_formula.
Print Assumptions q30720_disc_scaled_factor.
Print Assumptions q30720_disc_quadratic_formula.
Print Assumptions q30720_scale_q_factor.
Print Assumptions q30720_scale_p_factor.
Print Assumptions q30720_main_identity.
Print Assumptions q30720_main_identity_const.
Print Assumptions q30720_alt_diff_identity.
Print Assumptions q30720_reduced_identity.
Print Assumptions q30720_scale64_bridge.
Print Assumptions q30720_p_bbp_identity.
Print Assumptions q30720_p_bbp_mul_bridge.
Print Assumptions q30720_q_bbp_pos_all.
Print Assumptions q30720_err4w_discrepancy.
Print Assumptions q30720_not_4w_sq_minus_61696_all.
Print Assumptions q30720_errwp_discrepancy.
Print Assumptions q30720_not_wp_minus_15424_all.
Print Assumptions q30720_not_wp_minus_30720q_all.
Print Assumptions q30720_err4w_counterexample_j0.
Print Assumptions q30720_errwp_counterexample_j0.
Print Assumptions q30720_gcd_30720_107.
Print Assumptions q30720_bezout_30720_107.
Print Assumptions q30720_bezout_480_107.
Print Assumptions q30720_bezout_3840_107.
Print Assumptions hq_bezout_pow.
Print Assumptions hq_div_mul_cancel.
Print Assumptions hq_iff_trans_aux.
Print Assumptions hq_div_iff_via_eq.
Print Assumptions q30720_div_iff_all.
Print Assumptions q30720_div_reduced_iff_all.
Print Assumptions q30720_div_p_bbp_iff_all.
Print Assumptions q30720_exact_val_iff_all.
Print Assumptions q30720_linear_inv_forward.
Print Assumptions q30720_linear_inv_backward.
Print Assumptions q30720_pin_layer1_pair.
Print Assumptions q30720_pin_layer1_exact_vals.
Print Assumptions q30720_pin_layer2_pair.
Print Assumptions q30720_pin_layer2_exact_vals.
Print Assumptions q30720_pin_layer3_pair.
Print Assumptions q30720_pin_layer3_exact_vals.
Print Assumptions q30720_pin_layer4_moduli.
Print Assumptions q30720_pin_layer4_pair.
Print Assumptions q30720_pin_layer4_exact_vals.
Print Assumptions q30720_pin_layer4_nondiv_k5.
Print Assumptions q30720_pin_layer4_root_digits.
Print Assumptions q30720_pin_lift_1_to_2.
Print Assumptions q30720_pin_lift_2_to_3.
Print Assumptions q30720_pin_lift_3_to_4.
Print Assumptions hq_not_zdiv_of_mod_nonzero.
Print Assumptions q30720_l4_roots_exact_v107_set.
