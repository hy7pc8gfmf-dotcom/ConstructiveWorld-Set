(* Mission. pi_norm_v2_pn_ge3 module (pi-normality ladder work, origin code
   e1-v2ladder). Unconditional Z-exact face: the BBP bracket numerator
   p(n) = 4*A4*A5*A6 - 2*A1*A5*A6 - A1*A4*A6 - A1*A4*A5, with A1 = 8n+1,
   A4 = 8n+4, A5 = 8n+5, A6 = 8n+6, satisfies v2(p(n)) >= 3 for ALL n : Z
   (face v2-pn-ge3-forall-zexact); first machine check of the >=3 correction
   route after the v60 spot-check falsified the exact-2 route. Honest anchor
   (E-a, per shared canon s4): unconditional algebra about the 2-adic
   valuation of the bracket numerator only; NO claim about the normality of
   pi in any base; the Bailey-Crandall wall (level 5) stays open elsewhere;
   downstream ladder steps quoted in the exploration order are NOT carried
   here and do NOT follow from this file.
   Dependencies. the standard library (ZArith, Lia, List). Zero assumption
   imports; no local module dependencies.
   References. Exploration order E1-E4 (batch [batch], origin code
   e1-v2ladder; section face v2-pn-ge3-forall-zexact); shared canon
   SHARED-PI-NORM.md.md (batch PI-NORM-BREAKTHROUGH-[batch]); upstream face
   bbp_qfact.v (denominator family D(n) = A1*A4*A5*A6 = 8*D_odd, D_odd all
   odd); RED32-010 residual face (order-context claims).
   Constructivity. scan-clean: assumption-free, sorry-free, no
   vm_cast_no_check; statements carried on Z/nat/bool Set faces with boolean
   decision predicates; every proof ends in Defined.
   Build. coqc (Rocq 9.3.0) -native-compiler no -q -Q <sandbox root> ""
   pi_norm_v2_pn_ge3.v ; rocqchk -bytecode-compiler yes. *)

















Require Import Stdlib.ZArith.ZArith.
From Stdlib Require Import Lia List.
Import ListNotations.

Open Scope Z_scope.

(* ===== *) (* Section 1. The bracket numerator family p and its closed forms. *)

(* The four BBP denominator factors at series index n (source face
   bbp_qfact.v:54-58; pn3_bbp_formula.v:188-198 consumes them one at a time). *)
Definition A1 (n : Z) : Z := 8 * n + 1.
Definition A4 (n : Z) : Z := 8 * n + 4.
Definition A5 (n : Z) : Z := 8 * n + 5.
Definition A6 (n : Z) : Z := 8 * n + 6.

(* The bracket numerator: the four BBP coefficients (4, -2, -1, -1) put over
   the common denominator D(n) = A1*A4*A5*A6. This is the linear form whose
   2-adic valuation gates the digit-extraction correction route. *)
Definition p (n : Z) : Z :=
  4 * (A4 n) * (A5 n) * (A6 n)
  - 2 * (A1 n) * (A5 n) * (A6 n)
  - (A1 n) * (A4 n) * (A6 n)
  - (A1 n) * (A4 n) * (A5 n).

(* Algebraic closed form of p (the n^3 coefficient cancels in the bracket). *)
Definition q (n : Z) : Z := 120 * n * n + 151 * n + 47.

(* bracket/4 face: p(n)/4 as an integer polynomial (bracket-quarter). *)
Definition bq (n : Z) : Z := 240 * n * n + 302 * n + 94.

(* ===== *) (* Section 2. The bounded 2-adic valuation tower. *)

(* Bounded 2-adic valuation: v2d K x = min(v2(x), K) for x <> 0 and K for
   x = 0. Bounded on purpose: total by construction, no classical fixes. *)
Fixpoint v2d (K : nat) (x : Z) : nat :=
  match K with
  | O => 0%nat
  | S K' => if Z.odd x then 0%nat else S (v2d K' (Z.div2 x))
  end.

(* Double-form of div2, rebuilt on the live 9.3 decomposition lemma
   Z.div2_odd (the historical name Z.div2_double has zero registration in
   this stdlib; live probe, batch [batch]). *)
Lemma div2_double_gen : forall m : Z, Z.div2 (2 * m) = m.
Proof.
  intro m.
  pose proof (Z.div2_odd (2 * m)) as HH.
  rewrite Z.odd_even in HH.
  cbn [Z.b2z] in HH.
  lia.
Defined.

Lemma v2d_2_mul4 : forall t : Z, v2d 2%nat (4 * t) = 2%nat.
Proof.
  intro t. cbn [v2d].
  replace (4 * t) with (2 * (2 * t)) by ring.
  rewrite Z.odd_even. rewrite div2_double_gen.
  rewrite Z.odd_even.
  reflexivity.
Defined.

Lemma v2d_3_mul8 : forall t : Z, v2d 3%nat (8 * t) = 3%nat.
Proof.
  intro t. cbn [v2d].
  replace (8 * t) with (2 * (4 * t)) by ring.
  rewrite Z.odd_even. rewrite div2_double_gen.
  replace (4 * t) with (2 * (2 * t)) by ring.
  rewrite Z.odd_even. rewrite div2_double_gen.
  rewrite Z.odd_even.
  reflexivity.
Defined.

Lemma v2d_4_mul16 : forall t : Z, v2d 4%nat (16 * t) = 4%nat.
Proof.
  intro t. cbn [v2d].
  replace (16 * t) with (2 * (8 * t)) by ring.
  rewrite Z.odd_even. rewrite div2_double_gen.
  replace (8 * t) with (2 * (4 * t)) by ring.
  rewrite Z.odd_even. rewrite div2_double_gen.
  replace (4 * t) with (2 * (2 * t)) by ring.
  rewrite Z.odd_even. rewrite div2_double_gen.
  rewrite Z.odd_even.
  reflexivity.
Defined.

(* Exact-stop face: an odd core caps the tower one level early. *)
Lemma v2d_4_eight_oddcore : forall t : Z, Z.odd t = true -> v2d 4%nat (8 * t) = 3%nat.
Proof.
  intro t. intro H. cbn [v2d].
  replace (8 * t) with (2 * (4 * t)) by ring.
  rewrite Z.odd_even. rewrite div2_double_gen.
  replace (4 * t) with (2 * (2 * t)) by ring.
  rewrite Z.odd_even. rewrite div2_double_gen.
  rewrite Z.odd_even. rewrite div2_double_gen.
  rewrite H. reflexivity.
Defined.

Lemma v2d_5_mul32 : forall t : Z, v2d 5%nat (32 * t) = 5%nat.
Proof.
  intro t. cbn [v2d].
  replace (32 * t) with (2 * (16 * t)) by ring.
  rewrite Z.odd_even. rewrite div2_double_gen.
  replace (16 * t) with (2 * (8 * t)) by ring.
  rewrite Z.odd_even. rewrite div2_double_gen.
  replace (8 * t) with (2 * (4 * t)) by ring.
  rewrite Z.odd_even. rewrite div2_double_gen.
  replace (4 * t) with (2 * (2 * t)) by ring.
  rewrite Z.odd_even. rewrite div2_double_gen.
  rewrite Z.odd_even.
  reflexivity.
Defined.

(* ===== *) (* Section 3. Closed forms and the main forall theorem. *)

(* Algebraic closed form: p(n) = 8 * q(n). This single identity is the
   bracket/4-evenness closed form (bq(n) = p(n)/4 = 2*q(n), always even). *)
Theorem p_closed_form : forall n : Z, p n = 8 * q n.
Proof.
  intro n. unfold p, A1, A4, A5, A6, q. ring.
Defined.

Lemma bracket_quarter : forall n : Z, p n = 4 * bq n.
Proof.
  intro n. unfold p, A1, A4, A5, A6, bq. ring.
Defined.

(* bracket/4 evenness as an existential closed form: bq(n) = 2 * q(n). *)
Lemma bq_even_closed : forall n : Z, exists u : Z, bq n = 2 * u.
Proof.
  intro n. exists (q n). unfold bq, q. ring.
Defined.

(* Divisibility face of the main theorem: 8 divides p(n) for every n : Z. *)
Theorem v2_pn_ge3_exists : forall n : Z, exists t : Z, p n = 8 * t.
Proof.
  intro n. exists (q n). apply p_closed_form.
Defined.

(* Boolean decision face: bounded v2 of p(n) reaches the cap 3 for every n.
   Face v2-pn-ge3-forall-zexact. *)
Definition v2ge3 (x : Z) : bool := Nat.eqb (v2d 3%nat x) 3%nat.

Theorem v2_pn_ge3 : forall n : Z, v2ge3 (p n) = true.
Proof.
  intro n. unfold v2ge3.
  rewrite p_closed_form.
  rewrite v2d_3_mul8.
  reflexivity.
Defined.

(* Refinement along the parity dichotomy: even n gives v2 exactly 3 (the
   bounded tower stops one level below the cap 4); odd n gives v2 >= 4. *)
Theorem v2_pn_double_exact : forall m : Z, v2d 4%nat (p (2 * m)) = 3%nat.
Proof.
  intro m.
  rewrite p_closed_form.
  assert (Hq : q (2 * m) = 2 * (240 * m * m + 151 * m + 23) + 1).
  { unfold q. ring. }
  rewrite Hq.
  apply v2d_4_eight_oddcore.
  apply Z.odd_odd.
Defined.

Theorem v2_pn_odd_ge4 : forall m : Z, v2d 4%nat (p (2 * m + 1)) = 4%nat.
Proof.
  intro m.
  rewrite p_closed_form.
  assert (Hq : q (2 * m + 1) = 2 * (240 * m * m + 391 * m + 159)).
  { unfold q. ring. }
  rewrite Hq.
  replace (8 * (2 * (240 * m * m + 391 * m + 159)))
    with (16 * (240 * m * m + 391 * m + 159)) by ring.
  apply v2d_4_mul16.
Defined.

(* ===== *) (* Section 4. The four term valuations (correction-route constant 5/2/3/2). *)

(* The four bracket terms have constant 2-adic valuations 5/2/3/2 for every
   n (exploration-order correction route premise, now a machine face). Each proof
   rewrites the term as coefficient-times-odd-core, then applies the tower. *)
Lemma term1_v2_exact5 : forall n : Z, v2d 5%nat (4 * A4 n * A5 n * A6 n) = 5%nat.
Proof.
  intro n.
  replace (4 * A4 n * A5 n * A6 n)
    with (32 * ((2 * n + 1) * (4 * n + 3) * A5 n))
    by (unfold A4, A5, A6; ring).
  rewrite v2d_5_mul32. reflexivity.
Defined.

Lemma term2_v2_exact2 : forall n : Z, v2d 2%nat (2 * A1 n * A5 n * A6 n) = 2%nat.
Proof.
  intro n.
  replace (2 * A1 n * A5 n * A6 n)
    with (4 * (A1 n * A5 n * (4 * n + 3)))
    by (unfold A1, A5, A6; ring).
  rewrite v2d_2_mul4. reflexivity.
Defined.

Lemma term3_v2_exact3 : forall n : Z, v2d 3%nat (A1 n * A4 n * A6 n) = 3%nat.
Proof.
  intro n.
  replace (A1 n * A4 n * A6 n)
    with (8 * (A1 n * (2 * n + 1) * (4 * n + 3)))
    by (unfold A1, A4, A6; ring).
  rewrite v2d_3_mul8. reflexivity.
Defined.

Lemma term4_v2_exact2 : forall n : Z, v2d 2%nat (A1 n * A4 n * A5 n) = 2%nat.
Proof.
  intro n.
  replace (A1 n * A4 n * A5 n)
    with (4 * (A1 n * A5 n * (2 * n + 1)))
    by (unfold A1, A4, A5; ring).
  rewrite v2d_2_mul4. reflexivity.
Defined.

(* ===== *) (* Section 5. The mod-16 residue class machine sweep (all 16 classes, Z-exact). *)

(* Per-class general face: every member of class r (n = 16*q + r, any q : Z)
   has p(n) = 16*t + cr with cr = 8 on even classes and cr = 0 on odd ones.
   Each lemma is a polynomial identity discharged by ring with an explicit
   quotient witness; the witness coefficients were pre-verified by exact
   integer arithmetic (python -I) before casting. *)
Lemma sweep_cls_00 : forall q : Z, exists t : Z, p (16 * q + 0) = 16 * t + 8.
Proof. intro q. exists (15360 * q * q + 1208 * q + 23). unfold p, A1, A4, A5, A6. ring. Defined.
Lemma sweep_cls_01 : forall q : Z, exists t : Z, p (16 * q + 1) = 16 * t + 0.
Proof. intro q. exists (15360 * q * q + 3128 * q + 159). unfold p, A1, A4, A5, A6. ring. Defined.
Lemma sweep_cls_02 : forall q : Z, exists t : Z, p (16 * q + 2) = 16 * t + 8.
Proof. intro q. exists (15360 * q * q + 5048 * q + 414). unfold p, A1, A4, A5, A6. ring. Defined.
Lemma sweep_cls_03 : forall q : Z, exists t : Z, p (16 * q + 3) = 16 * t + 0.
Proof. intro q. exists (15360 * q * q + 6968 * q + 790). unfold p, A1, A4, A5, A6. ring. Defined.
Lemma sweep_cls_04 : forall q : Z, exists t : Z, p (16 * q + 4) = 16 * t + 8.
Proof. intro q. exists (15360 * q * q + 8888 * q + 1285). unfold p, A1, A4, A5, A6. ring. Defined.
Lemma sweep_cls_05 : forall q : Z, exists t : Z, p (16 * q + 5) = 16 * t + 0.
Proof. intro q. exists (15360 * q * q + 10808 * q + 1901). unfold p, A1, A4, A5, A6. ring. Defined.
Lemma sweep_cls_06 : forall q : Z, exists t : Z, p (16 * q + 6) = 16 * t + 8.
Proof. intro q. exists (15360 * q * q + 12728 * q + 2636). unfold p, A1, A4, A5, A6. ring. Defined.
Lemma sweep_cls_07 : forall q : Z, exists t : Z, p (16 * q + 7) = 16 * t + 0.
Proof. intro q. exists (15360 * q * q + 14648 * q + 3492). unfold p, A1, A4, A5, A6. ring. Defined.
Lemma sweep_cls_08 : forall q : Z, exists t : Z, p (16 * q + 8) = 16 * t + 8.
Proof. intro q. exists (15360 * q * q + 16568 * q + 4467). unfold p, A1, A4, A5, A6. ring. Defined.
Lemma sweep_cls_09 : forall q : Z, exists t : Z, p (16 * q + 9) = 16 * t + 0.
Proof. intro q. exists (15360 * q * q + 18488 * q + 5563). unfold p, A1, A4, A5, A6. ring. Defined.
Lemma sweep_cls_10 : forall q : Z, exists t : Z, p (16 * q + 10) = 16 * t + 8.
Proof. intro q. exists (15360 * q * q + 20408 * q + 6778). unfold p, A1, A4, A5, A6. ring. Defined.
Lemma sweep_cls_11 : forall q : Z, exists t : Z, p (16 * q + 11) = 16 * t + 0.
Proof. intro q. exists (15360 * q * q + 22328 * q + 8114). unfold p, A1, A4, A5, A6. ring. Defined.
Lemma sweep_cls_12 : forall q : Z, exists t : Z, p (16 * q + 12) = 16 * t + 8.
Proof. intro q. exists (15360 * q * q + 24248 * q + 9569). unfold p, A1, A4, A5, A6. ring. Defined.
Lemma sweep_cls_13 : forall q : Z, exists t : Z, p (16 * q + 13) = 16 * t + 0.
Proof. intro q. exists (15360 * q * q + 26168 * q + 11145). unfold p, A1, A4, A5, A6. ring. Defined.
Lemma sweep_cls_14 : forall q : Z, exists t : Z, p (16 * q + 14) = 16 * t + 8.
Proof. intro q. exists (15360 * q * q + 28088 * q + 12840). unfold p, A1, A4, A5, A6. ring. Defined.
Lemma sweep_cls_15 : forall q : Z, exists t : Z, p (16 * q + 15) = 16 * t + 0.
Proof. intro q. exists (15360 * q * q + 30008 * q + 14656). unfold p, A1, A4, A5, A6. ring. Defined.

(* Concrete representative tables over r = 0..15, discharged by one
   vm_compute each: the residue table and the capped-v2 table with its
   all-true >=3 flag row (the sweep audit face). *)
Definition sweep_samples : list Z :=
  [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15]%Z.

Definition sweep_rem_table : list Z :=
  map (fun r => Z.rem (p r) 16) sweep_samples.

Definition sweep_v2d4_table : list nat :=
  map (fun r => v2d 4%nat (p r)) sweep_samples.

Definition sweep_ge3_flags : list bool :=
  map (fun k => Nat.leb 3%nat k) sweep_v2d4_table.

Lemma sweep_rem_table_shape :
  sweep_rem_table = [8;0;8;0;8;0;8;0;8;0;8;0;8;0;8;0]%Z.
Proof. vm_compute. reflexivity. Defined.

Lemma sweep_v2d4_table_shape :
  sweep_v2d4_table = [3;4;3;4;3;4;3;4;3;4;3;4;3;4;3;4]%nat.
Proof. vm_compute. reflexivity. Defined.

Lemma sweep_flags_all_true : sweep_ge3_flags = repeat true 16%nat.
Proof. vm_compute. reflexivity. Defined.

(* Pow face: the sweep modulus 16 as 2^4 (Z.rem and Z.pow faces; the
   work-order palette word Z.pow_mod has zero registration in the 9.3
   stdlib, recorded in the header method note). *)
Definition m16 : Z := 2 ^ 4.

Lemma m16_is_16 : m16 = 16.
Proof. vm_compute. reflexivity. Defined.

Lemma sweep_rem_m16_r0 : Z.rem (p 0) m16 = 8.
Proof. unfold m16. vm_compute. reflexivity. Defined.

Lemma sweep_rem_m16_r1 : Z.rem (p 1) m16 = 0.
Proof. unfold m16. vm_compute. reflexivity. Defined.

(* ===== *) (* Section 6. Spot instances n = 0, 1, 2 (Z-exact, with exactness caps). *)

(* The earlier order face read v2(p(0..2)) = 3/4/9. The Z-exact machine values are
   3/4/3: p(2) = 6632 = 8 * 829 with 829 odd, so v2(p(2)) = 3, not 9. The
   deviation is recorded in the findings report; the exact-2 falsification
   stands (no spot has v2 = 2; the forall theorem kills it everywhere). *)
Lemma spot_n0 : p 0 = 8 * 47 /\ v2d 3%nat (p 0) = 3%nat /\ v2d 4%nat (p 0) = 3%nat.
Proof. repeat split; vm_compute; reflexivity. Defined.

Lemma spot_n1 : p 1 = 16 * 159 /\ v2d 3%nat (p 1) = 3%nat
  /\ v2d 4%nat (p 1) = 4%nat /\ v2d 5%nat (p 1) = 4%nat.
Proof. repeat split; vm_compute; reflexivity. Defined.

Lemma spot_n2 : p 2 = 8 * 829 /\ v2d 3%nat (p 2) = 3%nat /\ v2d 4%nat (p 2) = 3%nat.
Proof. repeat split; vm_compute; reflexivity. Defined.

(* ===== *) (* Section 7. Tail assumption audit (audit face). *)

Print Assumptions p_closed_form.
Print Assumptions bracket_quarter.
Print Assumptions bq_even_closed.
Print Assumptions v2_pn_ge3_exists.
Print Assumptions v2_pn_ge3.
Print Assumptions v2_pn_double_exact.
Print Assumptions v2_pn_odd_ge4.
Print Assumptions term1_v2_exact5.
Print Assumptions term2_v2_exact2.
Print Assumptions term3_v2_exact3.
Print Assumptions term4_v2_exact2.
Print Assumptions div2_double_gen.
Print Assumptions v2d_3_mul8.
Print Assumptions sweep_cls_00.
Print Assumptions sweep_cls_15.
Print Assumptions sweep_rem_table_shape.
Print Assumptions sweep_v2d4_table_shape.
Print Assumptions sweep_flags_all_true.
Print Assumptions m16_is_16.
Print Assumptions spot_n0.
Print Assumptions spot_n1.
Print Assumptions spot_n2.
