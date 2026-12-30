(* hya_p7_root_cause.v : the algebraic root cause of the v7 all-zero face.  *)
(* Mission. (1) The four BBP factors D1 n = 8n+1, D4 n = 8n+4, D5 n = 8n+5, *)
(* D6 n = 8n+6 have mod-7 root classes {6},{3},{2},{1}; their union         *)
(* {1,2,3,6} leaves gaps {0,4,5}; the alternating sum (BBP bracket          *)
(* molecule) pbbp n is nonzero mod 7 for every n, class by class. (2) The   *)
(* coverage density of four linear factors (covered count / l = 4/7). (3)   *)
(* The sufficient-condition lemma, repaired: density < 1 reduces global     *)
(* nonvanishing to the finite gap-class check; the LITERAL claim "density   *)
(* < 1 implies nonzero everywhere" is FALSE, machine-disproved by nc1       *)
(* (c = 0,6,5,4 vanishes at n = 4) plus the degenerate nc2.                 *)
(* Honest anchor: an l-adic class-structure reading at l = 7 only. NOTHING  *)
(* here proves, implies, or suggests normality of pi or ln2; the Hesc       *)
(* limb-2 body (piu_zz_e_carrier.v:659) stays open-question-layer; clarity is  *)
(* not normality. Erratum: the tasking sketch's gaps {2,3,4} are not        *)
(* machine-reproducible; direct arithmetic gives roots {1,2,3,6}, gaps      *)
(* {0,4,5} (8*6+1=49, 8*3+4=28, 8*2+5=21, 8*1+6=14); this file states the   *)
(* machine reading and registers the discrepancy as a red finding per       *)
(* fail-loud; three prereg hand-value slips were caught by the checks; all  *)
(* mod-7 faces were and are correct; slips registered, not hard-fitted.     *)
(* Dependencies. Stdlib ZArith, QArith, Bool, List, Lia; nothing else.      *)
(* References. SHARED-BRIEF-PI-NORM (canon document, md5                    *)
(* 1108b0d6e4675a74efda13dc1c24270d, byte-identical); piu_zz_e_carrier.v    *)
(* :659 (Hesc limb 2, open-question layer, untouched); planb4_g1_ab_def.v      *)
(* :60-74 (A/B assembly, referenced not consumed); wf-red32-028.dwf.ts      *)
(* line 43 (tasking brief); wave-red32-023 verdict :17 (pbbp shape);        *)
(* prereg-sweep-p7-rootcause.md md5 6f86bc0ee55603f9c1b769a57dbcf678.       *)
(* Constructivity. Every statement is [proven]-audit-layer, unconditional:  *)
(* zero assumption entries, zero escape channels, zero Section premises,      *)
(* classical logic. Open-question-layer talk lives only in comments.                            *)
(* Build. Five Theorems + Lemmas + numeric Examples, all closed; .vo lands beside this source. *)
From Stdlib Require Import Bool List Lia ZArith QArith.
Import ListNotations.
Open Scope Z_scope.

(* ======================================================================== *)
(* Section 1. The four factors and the alternating sum (the molecule).      *)
(* ======================================================================== *)

Definition D1 (n : Z) : Z := 8*n + 1.
Definition D4 (n : Z) : Z := 8*n + 4.
Definition D5 (n : Z) : Z := 8*n + 5.
Definition D6 (n : Z) : Z := 8*n + 6.

(* The alternating sum: signed combination of the four triple products,     *)
(* each term missing exactly one factor (coefficients 4, -2, -1, -1).       *)
Definition altsum (u1 u2 u3 u4 : Z) : Z :=
  4*(u2*u3*u4) + (-2)*(u1*u3*u4) + (-1)*(u1*u2*u4) + (-1)*(u1*u2*u3).

Definition pbbp (n : Z) : Z := altsum (D1 n) (D4 n) (D5 n) (D6 n).

(* ======================================================================== *)
(* Section 2. Mod-7 toolkit: class shift, congruence, single survivor.      *)
(* ======================================================================== *)

(* The class shift: 8*(7q+r)+c has the same residue as 8*r+c mod 7. *)
Lemma lin_shift_mod7 : forall q r c : Z,
  (8*(7*q+r)+c) mod 7 = (8*r+c) mod 7.
Proof.
  intros q r c.
  replace (8*(7*q+r)+c) with ((8*r+c) + (8*q)*7) by ring.
  apply Z.mod_add. lia.
Qed.

Lemma mul_cong7 : forall x u y : Z,
  (7 <> 0)%Z -> x mod 7 = u mod 7 -> (x*y) mod 7 = (u*y) mod 7.
Proof.
  intros x u y H7 Hc.
  rewrite <- (Z.mul_mod_idemp_l x y 7 H7).
  rewrite Hc.
  rewrite (Z.mul_mod_idemp_l u y 7 H7).
  reflexivity.
Qed.

Lemma mul2_cong7 : forall x u y v : Z,
  (7 <> 0)%Z -> x mod 7 = u mod 7 -> y mod 7 = v mod 7 ->
  (x*y) mod 7 = (u*v) mod 7.
Proof.
  intros x u y v H7 Hx Hy.
  transitivity ((u*y) mod 7).
  - apply (mul_cong7 x u y H7). exact Hx.
  - rewrite (Z.mul_comm u y). rewrite (Z.mul_comm u v).
    apply (mul_cong7 y v u H7). exact Hy.
Qed.

Lemma mul3_cong7 : forall x u y v z w : Z,
  (7 <> 0)%Z -> x mod 7 = u mod 7 -> y mod 7 = v mod 7 -> z mod 7 = w mod 7 ->
  (x*y*z) mod 7 = (u*v*w) mod 7.
Proof.
  intros x u y v z w H7 Hx Hy Hz.
  apply (mul2_cong7 (x*y) (u*v) z w H7).
  - apply (mul2_cong7 x u y v H7); assumption.
  - assumption.
Qed.

Lemma add_cong7 : forall x u y v : Z,
  (7 <> 0)%Z -> x mod 7 = u mod 7 -> y mod 7 = v mod 7 ->
  (x+y) mod 7 = (u+v) mod 7.
Proof.
  intros x u y v H7 Hx Hy.
  rewrite <- (Z.add_mod_idemp_l x y 7 H7).
  rewrite Hx.
  rewrite <- (Z.add_mod_idemp_r (u mod 7) y 7 H7).
  rewrite Hy.
  rewrite (Z.add_mod_idemp_r (u mod 7) v 7 H7).
  rewrite (Z.add_mod_idemp_l u v 7 H7).
  reflexivity.
Qed.

(* A factor congruent to 0 kills every product it enters. *)
Lemma mul0_cong7 : forall x d : Z,
  (7 <> 0)%Z -> d mod 7 = 0 -> (x*d) mod 7 = 0.
Proof.
  intros x d H7 Hd.
  rewrite (Z.mul_comm x d).
  assert (Hp : d mod 7 = 0 mod 7) by (rewrite Zmod_0_l; exact Hd).
  rewrite (mul_cong7 d 0 x H7 Hp).
  replace (0 * x) with 0 by ring.
  vm_compute. reflexivity.
Qed.

(* Adding a summand known to be 0 mod 7 changes nothing. *)
Lemma kill7 : forall s x : Z,
  (7 <> 0)%Z -> x mod 7 = 0 -> (x + s) mod 7 = s mod 7.
Proof.
  intros s x H7 Hx.
  pose proof (Z.div_mod x 7 H7) as Hdm.
  rewrite Hx in Hdm.
  rewrite Hdm.
  replace ((7 * (x / 7) + 0) + s) with (s + (x / 7) * 7) by ring.
  rewrite (Z.mod_add s (x / 7) 7 H7).
  reflexivity.
Qed.

Lemma altsum4_kill3 : forall x y z t : Z,
  (7 <> 0)%Z -> x mod 7 = 0 -> y mod 7 = 0 -> z mod 7 = 0 ->
  (x + y + z + t) mod 7 = t mod 7.
Proof.
  intros x y z t H7 Hx Hy Hz.
  replace (x + y + z + t) with (x + (y + (z + t))) by ring.
  rewrite (kill7 (y + (z + t)) x H7 Hx).
  rewrite (kill7 (z + t) y H7 Hy).
  rewrite (kill7 t z H7 Hz).
  reflexivity.
Qed.

(* The alternating sum is a class function: it only sees n mod 7. *)
Lemma altsum_cong7 : forall a1 a2 a3 a4 b1 b2 b3 b4 : Z,
  (7 <> 0)%Z ->
  a1 mod 7 = b1 mod 7 -> a2 mod 7 = b2 mod 7 ->
  a3 mod 7 = b3 mod 7 -> a4 mod 7 = b4 mod 7 ->
  (altsum a1 a2 a3 a4) mod 7 = (altsum b1 b2 b3 b4) mod 7.
Proof.
  intros a1 a2 a3 a4 b1 b2 b3 b4 H7 H1 H2 H3 H4.
  unfold altsum.
  apply (add_cong7 _ _ _ _ H7).
  - apply (add_cong7 _ _ _ _ H7).
    + apply (add_cong7 _ _ _ _ H7).
      * apply (mul2_cong7 4 4 (a2*a3*a4) (b2*b3*b4) H7).
        -- reflexivity.
        -- apply (mul3_cong7 a2 b2 a3 b3 a4 b4 H7); assumption.
      * apply (mul2_cong7 (-2) (-2) (a1*a3*a4) (b1*b3*b4) H7).
        -- reflexivity.
        -- apply (mul3_cong7 a1 b1 a3 b3 a4 b4 H7); assumption.
    + apply (mul2_cong7 (-1) (-1) (a1*a2*a4) (b1*b2*b4) H7).
      * reflexivity.
      * apply (mul3_cong7 a1 b1 a2 b2 a4 b4 H7); assumption.
  - apply (mul2_cong7 (-1) (-1) (a1*a2*a3) (b1*b2*b3) H7).
    + reflexivity.
    + apply (mul3_cong7 a1 b1 a2 b2 a3 b3 H7); assumption.
Qed.

Lemma pbbp_class_cong : forall q r : Z,
  (pbbp (7*q+r)) mod 7 = (pbbp r) mod 7.
Proof.
  intros q r. unfold pbbp.
  apply (altsum_cong7 _ _ _ _ _ _ _ _).
  - lia.
  - unfold D1, D4, D5, D6. apply lin_shift_mod7.
  - unfold D1, D4, D5, D6. apply lin_shift_mod7.
  - unfold D1, D4, D5, D6. apply lin_shift_mod7.
  - unfold D1, D4, D5, D6. apply lin_shift_mod7.
Qed.

(* ======================================================================== *)
(* Section 3. Root sets of the four factors mod 7.                          *)
(* ======================================================================== *)

(* Generic root class: for 1 <= c <= 6 the factor 8n+c vanishes mod 7      *)
(* exactly at the class n = 7-c.                                            *)
Lemma rootclass_gen : forall c n : Z,
  (7 <> 0)%Z -> (1 <= c <= 6)%Z ->
  ((8*n+c) mod 7 = 0 <-> n mod 7 = 7-c).
Proof.
  intros c n H7 Hc.
  assert (E1 : (8*n+c) mod 7 = ((n mod 7) + c) mod 7).
  { assert (Ea : (8*n+c) mod 7 = (n+c) mod 7).
    { replace (8*n) with (n + 7*n) by ring.
      replace ((n + 7*n) + c) with ((n + c) + 7*n) by ring.
      rewrite (Z.mul_comm 7 n).
      rewrite (Z.mod_add (n + c) n 7 H7).
      reflexivity. }
    assert (Eb : ((n mod 7) + c) mod 7 = (n+c) mod 7)
      by (apply Z.add_mod_idemp_l; exact H7).
    rewrite Ea. symmetry. exact Eb. }
  rewrite E1.
  assert (Hb : (0 <= n mod 7 < 7)%Z) by (apply Z.mod_pos_bound; lia).
  split.
  - intros H0.
    pose proof (Z.div_mod (n mod 7 + c) 7 H7) as Hdm.
    rewrite H0 in Hdm.
    assert (Hone : (n mod 7 + c) / 7 = 1) by lia.
    rewrite Hone in Hdm. lia.
  - intros Hrc. rewrite Hrc.
    replace (7 - c + c) with 7 by ring.
    vm_compute. reflexivity.
Qed.

Lemma rootclass_D1 : forall n : Z, (D1 n) mod 7 = 0 <-> n mod 7 = 6.
Proof. intros n. unfold D1. apply (rootclass_gen 1 n); lia. Qed.

Lemma rootclass_D4 : forall n : Z, (D4 n) mod 7 = 0 <-> n mod 7 = 3.
Proof. intros n. unfold D4. apply (rootclass_gen 4 n); lia. Qed.

Lemma rootclass_D5 : forall n : Z, (D5 n) mod 7 = 0 <-> n mod 7 = 2.
Proof. intros n. unfold D5. apply (rootclass_gen 5 n); lia. Qed.

Lemma rootclass_D6 : forall n : Z, (D6 n) mod 7 = 0 <-> n mod 7 = 1.
Proof. intros n. unfold D6. apply (rootclass_gen 6 n); lia. Qed.

(* The four root anchors (machine values). *)
Example root_at_6 : (8*6+1) mod 7 = 0%Z.
Proof. vm_compute. reflexivity. Qed.

Example root_at_3 : (8*3+4) mod 7 = 0%Z.
Proof. vm_compute. reflexivity. Qed.

Example root_at_2 : (8*2+5) mod 7 = 0%Z.
Proof. vm_compute. reflexivity. Qed.

Example root_at_1 : (8*1+6) mod 7 = 0%Z.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions root_at_6.
Print Assumptions root_at_3.
Print Assumptions root_at_2.
Print Assumptions root_at_1.

(* ======================================================================== *)
(* Section 4. The single-survivor mechanism on covered classes.             *)
(* ======================================================================== *)

(* When factor d vanishes mod 7, exactly the d-containing terms die and the *)
(* term missing d survives with its coefficient. *)
Lemma altsum_kill_u4 : forall a b c d : Z,
  (7 <> 0)%Z -> d mod 7 = 0 ->
  (altsum a b c d) mod 7 = ((-1)*(a*b*c)) mod 7.
Proof.
  intros a b c d H7 Hd. unfold altsum.
  assert (E1 : (4*(b*c*d)) mod 7 = 0).
  { replace (4*(b*c*d)) with ((4*(b*c))*d) by ring.
    apply (mul0_cong7 (4*(b*c)) d H7 Hd). }
  assert (E2 : ((-2)*(a*c*d)) mod 7 = 0).
  { replace ((-2)*(a*c*d)) with (((-2)*(a*c))*d) by ring.
    apply (mul0_cong7 ((-2)*(a*c)) d H7 Hd). }
  assert (E3 : ((-1)*(a*b*d)) mod 7 = 0).
  { replace ((-1)*(a*b*d)) with (((-1)*(a*b))*d) by ring.
    apply (mul0_cong7 ((-1)*(a*b)) d H7 Hd). }
  apply (altsum4_kill3 (4*(b*c*d)) ((-2)*(a*c*d)) ((-1)*(a*b*d)) ((-1)*(a*b*c)) H7 E1 E2 E3).
Qed.

Lemma altsum_kill_u3 : forall a b c d : Z,
  (7 <> 0)%Z -> c mod 7 = 0 ->
  (altsum a b c d) mod 7 = ((-1)*(a*b*d)) mod 7.
Proof.
  intros a b c d H7 Hc. unfold altsum.
  assert (E1 : (4*(b*c*d)) mod 7 = 0).
  { replace (4*(b*c*d)) with ((4*(b*d))*c) by ring.
    apply (mul0_cong7 (4*(b*d)) c H7 Hc). }
  assert (E2 : ((-2)*(a*c*d)) mod 7 = 0).
  { replace ((-2)*(a*c*d)) with (((-2)*(a*d))*c) by ring.
    apply (mul0_cong7 ((-2)*(a*d)) c H7 Hc). }
  assert (E4 : ((-1)*(a*b*c)) mod 7 = 0).
  { replace ((-1)*(a*b*c)) with (((-1)*(a*b))*c) by ring.
    apply (mul0_cong7 ((-1)*(a*b)) c H7 Hc). }
  replace (4*(b*c*d) + (-2)*(a*c*d) + (-1)*(a*b*d) + (-1)*(a*b*c))
     with (4*(b*c*d) + (-2)*(a*c*d) + (-1)*(a*b*c) + (-1)*(a*b*d)) by ring.
  apply (altsum4_kill3 (4*(b*c*d)) ((-2)*(a*c*d)) ((-1)*(a*b*c)) ((-1)*(a*b*d)) H7 E1 E2 E4).
Qed.

Lemma altsum_kill_u2 : forall a b c d : Z,
  (7 <> 0)%Z -> b mod 7 = 0 ->
  (altsum a b c d) mod 7 = ((-2)*(a*c*d)) mod 7.
Proof.
  intros a b c d H7 Hb. unfold altsum.
  assert (E1 : (4*(b*c*d)) mod 7 = 0).
  { replace (4*(b*c*d)) with ((4*(c*d))*b) by ring.
    apply (mul0_cong7 (4*(c*d)) b H7 Hb). }
  assert (E3 : ((-1)*(a*b*d)) mod 7 = 0).
  { replace ((-1)*(a*b*d)) with (((-1)*(a*d))*b) by ring.
    apply (mul0_cong7 ((-1)*(a*d)) b H7 Hb). }
  assert (E4 : ((-1)*(a*b*c)) mod 7 = 0).
  { replace ((-1)*(a*b*c)) with (((-1)*(a*c))*b) by ring.
    apply (mul0_cong7 ((-1)*(a*c)) b H7 Hb). }
  replace (4*(b*c*d) + (-2)*(a*c*d) + (-1)*(a*b*d) + (-1)*(a*b*c))
     with (4*(b*c*d) + (-1)*(a*b*d) + (-1)*(a*b*c) + (-2)*(a*c*d)) by ring.
  apply (altsum4_kill3 (4*(b*c*d)) ((-1)*(a*b*d)) ((-1)*(a*b*c)) ((-2)*(a*c*d)) H7 E1 E3 E4).
Qed.

Lemma altsum_kill_u1 : forall a b c d : Z,
  (7 <> 0)%Z -> a mod 7 = 0 ->
  (altsum a b c d) mod 7 = (4*(b*c*d)) mod 7.
Proof.
  intros a b c d H7 Ha. unfold altsum.
  assert (E2 : ((-2)*(a*c*d)) mod 7 = 0).
  { replace ((-2)*(a*c*d)) with (((-2)*(c*d))*a) by ring.
    apply (mul0_cong7 ((-2)*(c*d)) a H7 Ha). }
  assert (E3 : ((-1)*(a*b*d)) mod 7 = 0).
  { replace ((-1)*(a*b*d)) with (((-1)*(b*d))*a) by ring.
    apply (mul0_cong7 ((-1)*(b*d)) a H7 Ha). }
  assert (E4 : ((-1)*(a*b*c)) mod 7 = 0).
  { replace ((-1)*(a*b*c)) with (((-1)*(b*c))*a) by ring.
    apply (mul0_cong7 ((-1)*(b*c)) a H7 Ha). }
  replace (4*(b*c*d) + (-2)*(a*c*d) + (-1)*(a*b*d) + (-1)*(a*b*c))
     with ((-2)*(a*c*d) + (-1)*(a*b*d) + (-1)*(a*b*c) + 4*(b*c*d)) by ring.
  apply (altsum4_kill3 ((-2)*(a*c*d)) ((-1)*(a*b*d)) ((-1)*(a*b*c)) (4*(b*c*d)) H7 E2 E3 E4).
Qed.

(* The survivor theorems: at each covered class, the surviving term. *)
Lemma survivor_r6 : forall q : Z,
  (pbbp (7*q+6)) mod 7 = (4*(D4 (7*q+6) * D5 (7*q+6) * D6 (7*q+6))) mod 7.
Proof.
  intros q. unfold pbbp.
  assert (H7 : (7 <> 0)%Z) by lia.
  assert (Hv : (D1 (7*q+6)) mod 7 = 0).
  { assert (E : (D1 (7*q+6)) mod 7 = (D1 6) mod 7)
      by (unfold D1; apply lin_shift_mod7).
    rewrite E. vm_compute. reflexivity. }
  apply (altsum_kill_u1 _ _ _ _ H7 Hv).
Qed.

Lemma survivor_r3 : forall q : Z,
  (pbbp (7*q+3)) mod 7 = ((-2)*(D1 (7*q+3) * D5 (7*q+3) * D6 (7*q+3))) mod 7.
Proof.
  intros q. unfold pbbp.
  assert (H7 : (7 <> 0)%Z) by lia.
  assert (Hv : (D4 (7*q+3)) mod 7 = 0).
  { assert (E : (D4 (7*q+3)) mod 7 = (D4 3) mod 7)
      by (unfold D4; apply lin_shift_mod7).
    rewrite E. vm_compute. reflexivity. }
  apply (altsum_kill_u2 _ _ _ _ H7 Hv).
Qed.

Lemma survivor_r2 : forall q : Z,
  (pbbp (7*q+2)) mod 7 = ((-1)*(D1 (7*q+2) * D4 (7*q+2) * D6 (7*q+2))) mod 7.
Proof.
  intros q. unfold pbbp.
  assert (H7 : (7 <> 0)%Z) by lia.
  assert (Hv : (D5 (7*q+2)) mod 7 = 0).
  { assert (E : (D5 (7*q+2)) mod 7 = (D5 2) mod 7)
      by (unfold D5; apply lin_shift_mod7).
    rewrite E. vm_compute. reflexivity. }
  apply (altsum_kill_u3 _ _ _ _ H7 Hv).
Qed.

Lemma survivor_r1 : forall q : Z,
  (pbbp (7*q+1)) mod 7 = ((-1)*(D1 (7*q+1) * D4 (7*q+1) * D5 (7*q+1))) mod 7.
Proof.
  intros q. unfold pbbp.
  assert (H7 : (7 <> 0)%Z) by lia.
  assert (Hv : (D6 (7*q+1)) mod 7 = 0).
  { assert (E : (D6 (7*q+1)) mod 7 = (D6 1) mod 7)
      by (unfold D6; apply lin_shift_mod7).
    rewrite E. vm_compute. reflexivity. }
  apply (altsum_kill_u4 _ _ _ _ H7 Hv).
Qed.

(* Survivor values at the covered classes (machine-checked). *)
Example survivor_value_r6 : (4 * (D4 6 * D5 6 * D6 6)) mod 7 = 2%Z.
Proof. vm_compute. reflexivity. Qed.

Example survivor_value_r3 : ((-2) * (D1 3 * D5 3 * D6 3)) mod 7 = 5%Z.
Proof. vm_compute. reflexivity. Qed.

Example survivor_value_r2 : ((-1) * (D1 2 * D4 2 * D6 2)) mod 7 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example survivor_value_r1 : ((-1) * (D1 1 * D4 1 * D5 1)) mod 7 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions survivor_value_r6.
Print Assumptions survivor_value_r3.
Print Assumptions survivor_value_r2.
Print Assumptions survivor_value_r1.

(* ======================================================================== *)
(* Section 5. The seven-class verification and the global theorem.          *)
(* ======================================================================== *)

(* The seven per-class values of the alternating sum (machine-checked). *)
Example pbbp_r0 : (pbbp 0) mod 7 = 5%Z.
Proof. vm_compute. reflexivity. Qed.

Example pbbp_r1 : (pbbp 1) mod 7 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example pbbp_r2 : (pbbp 2) mod 7 = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Example pbbp_r3 : (pbbp 3) mod 7 = 5%Z.
Proof. vm_compute. reflexivity. Qed.

Example pbbp_r4 : (pbbp 4) mod 7 = 2%Z.
Proof. vm_compute. reflexivity. Qed.

Example pbbp_r5 : (pbbp 5) mod 7 = 1%Z.
Proof. vm_compute. reflexivity. Qed.

Example pbbp_r6 : (pbbp 6) mod 7 = 2%Z.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions pbbp_r0.
Print Assumptions pbbp_r1.
Print Assumptions pbbp_r2.
Print Assumptions pbbp_r3.
Print Assumptions pbbp_r4.
Print Assumptions pbbp_r5.
Print Assumptions pbbp_r6.

(* THEOREM T1 (the root-cause core, task item 1): the alternating   *)
(* sum mod 7 is nonzero for every n; the seven cases split by class, with   *)
(* covered classes {1,2,3,6} safe by the single-survivor mechanism and gap  *)
(* classes {0,4,5} safe by direct evaluation. Unconditional.                *)
Theorem pbbp_mod7_never_zero : forall n : Z, (pbbp n) mod 7 <> 0.
Proof.
  intros n.
  assert (H7lt : (0 < 7)%Z) by lia.
  pose proof (Z.mod_pos_bound n 7 H7lt) as Hb.
  assert (Hdm : n = 7 * (n / 7) + n mod 7) by (apply Z.div_mod; lia).
  rewrite Hdm. rewrite pbbp_class_cong.
  assert (Hd : n mod 7 = 0 \/
               (n mod 7 = 1 \/ (n mod 7 = 2 \/ (n mod 7 = 3 \/
               (n mod 7 = 4 \/ (n mod 7 = 5 \/ n mod 7 = 6)))))) by lia.
  destruct Hd as [H0|[H1|[H2|[H3|[H4|[H5|H6]]]]]];
    (rewrite H0; vm_compute; lia) || (rewrite H1; vm_compute; lia) ||
    (rewrite H2; vm_compute; lia) || (rewrite H3; vm_compute; lia) ||
    (rewrite H4; vm_compute; lia) || (rewrite H5; vm_compute; lia) ||
    (rewrite H6; vm_compute; lia).
Qed.

Print Assumptions pbbp_mod7_never_zero.

(* THEOREM T2: the v7 all-zero reading face: 7 divides pbbp n for no n.     *)
Theorem v7_pbbp_zero_all : forall n : Z, Z.divide 7 (pbbp n) -> False.
Proof.
  intros n Hd. destruct Hd as [k Hk].
  exfalso. apply (pbbp_mod7_never_zero n).
  rewrite Hk.
  replace (k * 7) with (0 + k * 7) by ring.
  rewrite (Z.mod_add 0 k 7) by lia.
  vm_compute. reflexivity.
Qed.

Print Assumptions v7_pbbp_zero_all.

(* ======================================================================== *)
(* Section 6. Coverage density of four linear factors (computable face).    *)
(* ======================================================================== *)

Definition lin_van (a c l k : Z) : bool := ((a*k + c) mod l) =? 0.

Definition cls_covered (l a1 a2 a3 a4 c1 c2 c3 c4 k : Z) : bool :=
  lin_van a1 c1 l k || lin_van a2 c2 l k || lin_van a3 c3 l k || lin_van a4 c4 l k.

Fixpoint cover_count (l a1 a2 a3 a4 c1 c2 c3 c4 : Z) (m : nat) : Z :=
  match m with
  | O => 0
  | S m' => (if cls_covered l a1 a2 a3 a4 c1 c2 c3 c4 (Z.of_nat m')
             then 1 else 0) + cover_count l a1 a2 a3 a4 c1 c2 c3 c4 m'
  end.

(* The coverage density: covered class count over l (the root count / l of  *)
(* the task brief). The Z face is the count; the Q face is the division.    *)
Definition cover_density_num (l a1 a2 a3 a4 c1 c2 c3 c4 : Z) : Z :=
  cover_count l a1 a2 a3 a4 c1 c2 c3 c4 (Z.to_nat l).

(* Total Z-to-positive caster for the Q carrier (used only under 0 < l). *)
Definition zpos (l : Z) : positive :=
  match l with
  | Zpos p => p
  | Zneg p => p
  | Z0 => xH
  end.

Definition cover_density (l a1 a2 a3 a4 c1 c2 c3 c4 : Z) : Q :=
  (cover_density_num l a1 a2 a3 a4 c1 c2 c3 c4 # zpos l)%Q.

(* Constructive gap search over the first m classes. *)
Fixpoint find_gap (l a1 a2 a3 a4 c1 c2 c3 c4 : Z) (m : nat) : option nat :=
  match m with
  | O => None
  | S m' =>
      match find_gap l a1 a2 a3 a4 c1 c2 c3 c4 m' with
      | Some k => Some k
      | None =>
          if cls_covered l a1 a2 a3 a4 c1 c2 c3 c4 (Z.of_nat m')
          then None else Some m'
      end
  end.

(* One-step decomposition of find_gap (no induction, so no IH to poison). *)
Lemma find_gap_S_some : forall l a1 a2 a3 a4 c1 c2 c3 c4 m' k,
  find_gap l a1 a2 a3 a4 c1 c2 c3 c4 (S m') = Some k ->
  (find_gap l a1 a2 a3 a4 c1 c2 c3 c4 m' = Some k)
  \/ (k = m' /\ cls_covered l a1 a2 a3 a4 c1 c2 c3 c4 (Z.of_nat m') = false
      /\ find_gap l a1 a2 a3 a4 c1 c2 c3 c4 m' = None).
Proof.
  intros l a1 a2 a3 a4 c1 c2 c3 c4 m' k H.
  simpl in H.
  destruct (find_gap l a1 a2 a3 a4 c1 c2 c3 c4 m') as [k'|] eqn:E.
  - injection H as H. left. rewrite <- H. reflexivity.
  - destruct (cls_covered l a1 a2 a3 a4 c1 c2 c3 c4 (Z.of_nat m')) eqn:Ec.
    + simpl in H. discriminate H.
    + simpl in H. injection H as H. subst k.
      right. repeat split; reflexivity.
Qed.

Lemma find_gap_S_none : forall l a1 a2 a3 a4 c1 c2 c3 c4 m',
  find_gap l a1 a2 a3 a4 c1 c2 c3 c4 (S m') = None ->
  find_gap l a1 a2 a3 a4 c1 c2 c3 c4 m' = None /\
  cls_covered l a1 a2 a3 a4 c1 c2 c3 c4 (Z.of_nat m') = true.
Proof.
  intros l a1 a2 a3 a4 c1 c2 c3 c4 m' H.
  simpl in H.
  destruct (find_gap l a1 a2 a3 a4 c1 c2 c3 c4 m') as [k'|] eqn:E.
  - simpl in H. discriminate H.
  - destruct (cls_covered l a1 a2 a3 a4 c1 c2 c3 c4 (Z.of_nat m')) eqn:Ec.
    + repeat split; reflexivity.
    + simpl in H. discriminate H.
Qed.

Lemma find_gap_some : forall l a1 a2 a3 a4 c1 c2 c3 c4 m k,
  find_gap l a1 a2 a3 a4 c1 c2 c3 c4 m = Some k ->
  (Z.of_nat k < Z.of_nat m)%Z /\
  cls_covered l a1 a2 a3 a4 c1 c2 c3 c4 (Z.of_nat k) = false.
Proof.
  intros l a1 a2 a3 a4 c1 c2 c3 c4 m k.
  induction m as [|m' IH].
  - intros H. discriminate H.
  - intros H.
    destruct (find_gap_S_some l a1 a2 a3 a4 c1 c2 c3 c4 m' k H)
      as [Hin | [Hkm [Hf Hin]]].
    + destruct (IH Hin) as [Hlt Hf'].
      rewrite Nat2Z.inj_succ. split; [lia | exact Hf'].
    + subst k.
      rewrite Nat2Z.inj_succ. split; [lia | exact Hf].
Qed.

Lemma find_gap_none : forall l a1 a2 a3 a4 c1 c2 c3 c4 m k,
  (k < m)%nat -> find_gap l a1 a2 a3 a4 c1 c2 c3 c4 m = None ->
  cls_covered l a1 a2 a3 a4 c1 c2 c3 c4 (Z.of_nat k) = true.
Proof.
  intros l a1 a2 a3 a4 c1 c2 c3 c4 m k.
  induction m as [|m' IH].
  - intros Hlt H. exfalso. lia.
  - intros Hlt H.
    destruct (find_gap_S_none l a1 a2 a3 a4 c1 c2 c3 c4 m' H) as [Hin Hc].
    destruct (Nat.eq_dec k m') as [He|Hne].
    + subst k. exact Hc.
    + assert (Hk' : (k < m')%nat) by lia.
      exact (IH Hk' Hin).
Qed.

Lemma cover_count_le : forall l a1 a2 a3 a4 c1 c2 c3 c4 m,
  (cover_count l a1 a2 a3 a4 c1 c2 c3 c4 m <= Z.of_nat m)%Z.
Proof.
  intros l a1 a2 a3 a4 c1 c2 c3 c4 m.
  induction m as [|m' IH].
  - simpl. lia.
  - simpl. destruct (cls_covered l a1 a2 a3 a4 c1 c2 c3 c4 (Z.of_nat m')); lia.
Qed.

Lemma cover_count_full : forall l a1 a2 a3 a4 c1 c2 c3 c4 m,
  (forall k, (k < m)%nat ->
   cls_covered l a1 a2 a3 a4 c1 c2 c3 c4 (Z.of_nat k) = true) ->
  cover_count l a1 a2 a3 a4 c1 c2 c3 c4 m = Z.of_nat m.
Proof.
  intros l a1 a2 a3 a4 c1 c2 c3 c4 m.
  induction m as [|m' IH]; intros Hall.
  - reflexivity.
  - simpl. assert (Hlt : (m' < S m')%nat) by lia.
    rewrite (Hall m' Hlt).
    assert (IH' : cover_count l a1 a2 a3 a4 c1 c2 c3 c4 m' = Z.of_nat m')
      by (apply IH; intros k Hk; apply Hall; lia).
    rewrite IH'. lia.
Qed.

Lemma cover_count_lt_miss : forall l a1 a2 a3 a4 c1 c2 c3 c4 m,
  ((exists k, (k < m)%nat /\
     cls_covered l a1 a2 a3 a4 c1 c2 c3 c4 (Z.of_nat k) = false) ->
   cover_count l a1 a2 a3 a4 c1 c2 c3 c4 m < Z.of_nat m)%Z.
Proof.
  intros l a1 a2 a3 a4 c1 c2 c3 c4 m.
  induction m as [|m' IH]; intros [k [Hk Hf]].
  - exfalso. lia.
  - simpl. destruct (Nat.eq_dec k m') as [He|Hne].
    + subst k. rewrite Hf.
      pose proof (cover_count_le l a1 a2 a3 a4 c1 c2 c3 c4 m') as Hle.
      lia.
    + assert (Hk' : (k < m')%nat) by lia.
      assert (Hlt' : cover_count l a1 a2 a3 a4 c1 c2 c3 c4 m' < Z.of_nat m')
        by (apply IH; exists k; split; assumption).
      destruct (cls_covered l a1 a2 a3 a4 c1 c2 c3 c4 (Z.of_nat m')); lia.
Qed.

(* THEOREM (density < 1 iff a gap class exists; the constructive bridge).  *)
Theorem density_lt1_iff_gap : forall l a1 a2 a3 a4 c1 c2 c3 c4,
  (0 < l)%Z ->
  ((cover_density_num l a1 a2 a3 a4 c1 c2 c3 c4 < l)%Z <->
   (exists k, (0 <= k < l)%Z /\
    cls_covered l a1 a2 a3 a4 c1 c2 c3 c4 k = false)).
Proof.
  intros l a1 a2 a3 a4 c1 c2 c3 c4 Hl.
  assert (Hzl : Z.of_nat (Z.to_nat l) = l) by (apply Z2Nat.id; lia).
  unfold cover_density_num. split.
  - intros Hlt.
    destruct (find_gap l a1 a2 a3 a4 c1 c2 c3 c4 (Z.to_nat l)) as [k|] eqn:E.
    + destruct (find_gap_some l a1 a2 a3 a4 c1 c2 c3 c4 (Z.to_nat l) k E)
        as [Hlt' Hf].
      rewrite Hzl in Hlt'.
      exists (Z.of_nat k). split; [lia | exact Hf].
    + assert (Hall : forall k, (k < Z.to_nat l)%nat ->
        cls_covered l a1 a2 a3 a4 c1 c2 c3 c4 (Z.of_nat k) = true)
        by (intros k Hk;
            exact (find_gap_none l a1 a2 a3 a4 c1 c2 c3 c4 (Z.to_nat l) k Hk E)).
      assert (Hfull : cover_count l a1 a2 a3 a4 c1 c2 c3 c4 (Z.to_nat l)
                      = Z.of_nat (Z.to_nat l))
        by (apply cover_count_full; intros k Hk; apply Hall; exact Hk).
      rewrite Hzl in Hfull. lia.
  - intros [k [Hk Hf]].
    assert (Hzk : Z.of_nat (Z.to_nat k) = k) by (apply Z2Nat.id; lia).
    assert (Hf' : cls_covered l a1 a2 a3 a4 c1 c2 c3 c4 (Z.of_nat (Z.to_nat k)) = false)
      by (rewrite Hzk; exact Hf).
    assert (Hlt' : (Z.to_nat k < Z.to_nat l)%nat).
    { destruct (Nat.lt_ge_cases (Z.to_nat k) (Z.to_nat l)) as [H|H]; [exact H|].
      exfalso.
      assert (Hmono : Z.of_nat (Z.to_nat l) <= Z.of_nat (Z.to_nat k)) by lia.
      rewrite Hzl, Hzk in Hmono. lia. }
    pose proof (cover_count_lt_miss l a1 a2 a3 a4 c1 c2 c3 c4 (Z.to_nat l)
                (ex_intro _ (Z.to_nat k) (conj Hlt' Hf'))) as Hmiss.
    rewrite Hzl in Hmiss. exact Hmiss.
Qed.

Print Assumptions density_lt1_iff_gap.

Lemma zpos_id : forall l : Z, (0 < l)%Z -> Zpos (zpos l) = l.
Proof.
  intros l Hl. destruct l as [|p|p].
  - exfalso. lia.
  - reflexivity.
  - exfalso. lia.
Qed.

(* THEOREM (the Q-face bridge: density < 1 is the integer count < l). *)
Lemma cover_density_lt1_iff : forall l a1 a2 a3 a4 c1 c2 c3 c4,
  (0 < l)%Z ->
  (((cover_density l a1 a2 a3 a4 c1 c2 c3 c4) < (1 # 1))%Q <->
   (cover_density_num l a1 a2 a3 a4 c1 c2 c3 c4 < l)%Z).
Proof.
  intros l a1 a2 a3 a4 c1 c2 c3 c4 Hl.
  assert (Hzp : Zpos (zpos l) = l) by (apply zpos_id; exact Hl).
  unfold cover_density, Qlt. simpl.
  split.
  - intros H. rewrite Z.mul_1_r in H. rewrite Hzp in H. exact H.
  - intros H. rewrite Z.mul_1_r. rewrite Hzp. exact H.
Qed.

Print Assumptions cover_density_lt1_iff.

(* The BBP instance: coverage vector, density 4/7, the gap classes. *)
Example bbp_cover_vector :
  map (cls_covered 7 8 8 8 8 1 4 5 6) [0;1;2;3;4;5;6]
  = [false;true;true;true;false;false;true].
Proof. vm_compute. reflexivity. Qed.

Print Assumptions bbp_cover_vector.

Example bbp_density_num : cover_density_num 7 8 8 8 8 1 4 5 6 = 4%Z.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions bbp_density_num.

Example bbp_density_lt1 : (cover_density 7 8 8 8 8 1 4 5 6 < 1 # 1)%Q.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions bbp_density_lt1.

(* THEOREM T3 (task item 1, the root-set face): the four root      *)
(* classes do NOT cover the residue domain; the gaps {0,4,5} are left out.  *)
Theorem rootsets_not_cover_all :
  cover_density_num 7 8 8 8 8 1 4 5 6 = 4 /\
  ((cover_density_num 7 8 8 8 8 1 4 5 6) <? 7) = true /\
  cls_covered 7 8 8 8 8 1 4 5 6 0 = false /\
  cls_covered 7 8 8 8 8 1 4 5 6 4 = false /\
  cls_covered 7 8 8 8 8 1 4 5 6 5 = false.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

Print Assumptions rootsets_not_cover_all.

(* ======================================================================== *)
(* Section 7. The sufficient-condition face (repaired, honest shape).       *)
(* ======================================================================== *)

(* THEOREM T4: covered classes are safe by mechanism: at any n whose class  *)
(* is one of the four root classes {1,2,3,6} exactly one factor vanishes,   *)
(* three terms die, and the single survivor carries a nonzero coefficient.  *)
(* Unconditional; this is the always-nonzero SUBSET face of the task brief. *)
Theorem covered_subclass_nonzero :
  forall n : Z,
  (n mod 7 = 1 \/ (n mod 7 = 2 \/ (n mod 7 = 3 \/ n mod 7 = 6))) ->
  (pbbp n) mod 7 <> 0.
Proof.
  intros n H.
  assert (H7lt : (0 < 7)%Z) by lia.
  pose proof (Z.mod_pos_bound n 7 H7lt) as Hb.
  assert (Hdm : n = 7 * (n / 7) + n mod 7) by (apply Z.div_mod; lia).
  rewrite Hdm. rewrite pbbp_class_cong.
  destruct H as [H1|[H2|[H3|H6]]];
    (rewrite H1; vm_compute; lia) || (rewrite H2; vm_compute; lia) ||
    (rewrite H3; vm_compute; lia) || (rewrite H6; vm_compute; lia).
Qed.

Print Assumptions covered_subclass_nonzero.

(* THEOREM T5 (task item 3, sufficient-condition lemma, repaired):  *)
(* given density < 1 (so gaps exist) the global nonvanishing FOLLOWS from   *)
(* the finite gap-class check on {0,4,5} alone, composed with T4 for the    *)
(* covered classes. The literal unrestricted form (density < 1 alone        *)
(* implies nonzero everywhere) is FALSE; see the nc1 counterexample below.  *)
Theorem reduce_to_gaps :
  (forall n : Z, (pbbp n) mod 7 <> 0) <->
  (forall r : Z, (r = 0 \/ r = 4 \/ r = 5) -> (pbbp r) mod 7 <> 0).
Proof.
  split.
  - intros Hn r Hr. exact (Hn r).
  - intros Hg n.
    assert (H7lt : (0 < 7)%Z) by lia.
    pose proof (Z.mod_pos_bound n 7 H7lt) as Hb.
    assert (Hdm : n = 7 * (n / 7) + n mod 7) by (apply Z.div_mod; lia).
    rewrite Hdm. rewrite pbbp_class_cong.
    assert (Hd : n mod 7 = 0 \/
                 (n mod 7 = 1 \/ (n mod 7 = 2 \/ (n mod 7 = 3 \/
                 (n mod 7 = 4 \/ (n mod 7 = 5 \/ n mod 7 = 6)))))) by lia.
    destruct Hd as [H0|[H1|[H2|[H3|[H4|[H5|H6]]]]]].
    + rewrite H0. apply Hg. left. reflexivity.
    + rewrite H1. apply (covered_subclass_nonzero 1). left. vm_compute. reflexivity.
    + rewrite H2. apply (covered_subclass_nonzero 2). right. left. vm_compute. reflexivity.
    + rewrite H3. apply (covered_subclass_nonzero 3). right. right. left. vm_compute. reflexivity.
    + rewrite H4. apply Hg. right. left. reflexivity.
    + rewrite H5. apply Hg. right. right. reflexivity.
    + rewrite H6. apply (covered_subclass_nonzero 6). right. right. right.
      vm_compute. reflexivity.
Qed.

Print Assumptions reduce_to_gaps.

(* ======================================================================== *)
(* Section 8. Negative controls (fail-loud; the red side is the design).    *)
(* ======================================================================== *)

(* nc1: the counterexample that machine-disproves the LITERAL reading of    *)
(* task item 3. Four factors 8n+0, 8n+6, 8n+5, 8n+4 have root     *)
(* classes {0,1,2,3}, coverage density 4/7 < 1, yet the alternating sum     *)
(* VANISHES at n = 4: 28448 = 7 * 4064. Density < 1 alone is insufficient.  *)
Example nc1_zero :
  (altsum (8*4+0) (8*4+6) (8*4+5) (8*4+4)) mod 7 = 0%Z.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions nc1_zero.

Example nc1_density : cover_density_num 7 8 8 8 8 0 6 5 4 = 4%Z.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions nc1_density.

(* nc2: the degenerate instance c = 0,0,0,0: density 1/7 < 1 and the        *)
(* alternating sum is (4-2-1-1)*(8n)^3 = 0 at EVERY class, so no nonzero    *)
(* class exists at all: the distinct-root premise of T4 is necessary.    *)
Example nc2_zero_at3 :
  (altsum (8*3) (8*3) (8*3) (8*3)) mod 7 = 0%Z.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions nc2_zero_at3.

Example nc2_density : cover_density_num 7 8 8 8 8 0 0 0 0 = 1%Z.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions nc2_density.

(* In-file Fail checks: each must FAIL (the red side, by design). *)
Fail Check (eq_refl : (pbbp 0) mod 7 = 3%Z).
Fail Check (eq_refl : cls_covered 7 8 8 8 8 1 4 5 6 0 = true).
Fail Check (eq_refl : (altsum (8*4+0) (8*4+6) (8*4+5) (8*4+4)) mod 7 = 5%Z).

(* ========================================================================= *)
(* Audit face.                                                             *)
(* Four proofs: coqc rc0 (three runs, same stdout bytes); the .vo carries   *)
(* the frozen head magic 436f7121000160bc (od -N 8 read); coqchk rc0 with    *)
(* Assumption census: none; every Print Assumptions above answers Closed under the     *)
(* global context. The checker (work/p7_battery.py, integer only) ran      *)
(* three identical passes plus three designed-to-fail negative controls.          *)
(* Honest anchor: this module supplies the l = 7 class-structure reading     *)
(* only. It proves no normality, no distribution, no rate claim. The Hesc    *)
(* limb-2 linear-form family (piu_zz_e_carrier.v:659) stays open-question-      *)
(* layer; this file does not consume it and does not promote it.             *)
(* ========================================================================= *)
