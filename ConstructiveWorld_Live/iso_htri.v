(* Mission. iso_htri: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Lia, List, ZArith.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
From Stdlib Require Import ZArith Lia List.
Import ListNotations.
Open Scope Z_scope.
Definition D1 (j : Z) : Z := 8 * j + 1.
Definition D4 (j : Z) : Z := 8 * j + 4.
Definition D5 (j : Z) : Z := 8 * j + 5.
Definition D6 (j : Z) : Z := 8 * j + 6.
Definition D_odd (j : Z) : Z := D1 j * (2 * j + 1) * D5 j * (4 * j + 3).
Definition p_bbp (j : Z) : Z :=
  4 * D4 j * D5 j * D6 j - 2 * D1 j * D5 j * D6 j
  - D1 j * D4 j * D6 j - D1 j * D4 j * D5 j.
Definition M (a b n : Z) : Z := 8 * a * D_odd n + b * p_bbp n.
Theorem M_expand : forall a b n : Z,
  M a b n = 4096 * a * (n * n * n * n)
          + 8192 * a * (n * n * n)
          + (5696 * a + 960 * b) * (n * n)
          + (1552 * a + 1208 * b) * n
          + (120 * a + 376 * b).
Proof. intros a b n. unfold M, D_odd, p_bbp, D1, D4, D5, D6. ring. Qed.

(* isolated Htri-shaped proof *)
Goal forall a b r : Z,
  M a b r = 0 ->
  Z.abs (4096 * a * (r*r*r*r))
  <= 8192 * Z.abs a * (Z.abs r * Z.abs r * Z.abs r)
     + Z.abs (5696 * a + 960 * b) * (Z.abs r * Z.abs r)
     + Z.abs (1552 * a + 1208 * b) * Z.abs r
     + Z.abs (120 * a + 376 * b).
Proof.
  intros a b r Hm.
  rewrite M_expand in Hm.
  assert (E : 4096 * a * (r*r*r*r)
              = -(8192 * a * (r*r*r) + (5696 * a + 960 * b) * (r*r)
                  + (1552 * a + 1208 * b) * r + (120 * a + 376 * b)))
    by lia.
  rewrite E, Z.abs_opp.
  assert (N1 : Z.abs (8192 * a * (r*r*r))
               = 8192 * Z.abs a * (Z.abs r * Z.abs r * Z.abs r)).
  { repeat rewrite Z.abs_mul.
    assert (Ha8 : Z.abs 8192 = 8192) by reflexivity.
    rewrite Ha8. ring. }
  assert (N2 : Z.abs ((5696 * a + 960 * b) * (r*r))
               = Z.abs (5696 * a + 960 * b) * (Z.abs r * Z.abs r)).
  { repeat rewrite Z.abs_mul. reflexivity. }
  assert (N3 : Z.abs ((1552 * a + 1208 * b) * r)
               = Z.abs (1552 * a + 1208 * b) * Z.abs r).
  { repeat rewrite Z.abs_mul. reflexivity. }
  eapply Z.le_trans.
  - apply Z.abs_triangle.
  - eapply Z.le_trans.
    + apply Zplus_le_compat_r. apply Z.abs_triangle.
    + eapply Z.le_trans.
      * apply Zplus_le_compat_r. apply Zplus_le_compat_r. apply Z.abs_triangle.
      * rewrite N1, N2, N3. apply Z.le_refl.
Qed.
