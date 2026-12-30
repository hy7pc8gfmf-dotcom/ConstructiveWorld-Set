(* Mission. pi_norm_linform_ladder module (pi-normality program,
   module linform-ladder, ref linform-v2-ladder-pm010-residual). The 2-adic
   valuation ladder of the BBP +-1-gate family, built THROUGH the q-structure:
   (1) the exact v2 face of q(n) = 120*n^2 + 151*n + 47 (the bracket/8 core
   from pi_norm_v2_pn_ge3.v): eleven exact congruence tiers (v2 = 0..10) plus
   two lower-bound residual tiers and depth witnesses to v2 = 13; (2) the
   linform(n) = n * (8*A*D_odd(n) + B*p(n)) lower-bound ladder through the
   q-structure (base rung 3 for all A,B,n; exact 3 on odd n for odd A,B; the
   generic even-n rung v2 >= j+4 through the parity-carry bite), with the
   falsified direct +v2(n) rung machine-pinned at the n=2 coordinate; (3) the
   residual-face bookkeeping the upstream ref names as the legal close.
   Honest anchor (E-a): unconditional valuation arithmetic; NO normality
   claim in any base; the digit non-congruence-to-+-1 family is NOT
   discharged here (open-question layer, never promoted): it would need the
   conditional bridge through bbp16_pending_face, the open main wall.
   Dependencies. Stdlib (ZArith, Lia, List) and the upstream module
   pi_norm_v2_pn_ge3 (p, q, v2d tower, p_closed_form; copied into this
   sandbox and compiled topo-first; no further local dependencies).
   References. Upstream ref tuijin-032, module linform-ladder section;
   shared pi-norm canon v2 document (md5 956bf6e9, batch
   PI-NORM-BREAKTHROUGH); upstream face pi_norm_v2_pn_ge3.v (e1-v2ladder,
   EXP card 0008) and its errata note v2 spot 3/4/3.
   Constructivity. scan-clean: assumption-free, sorry-free, no
   vm_cast_no_check, no Reals, no bare-Prop data statements; statements sit
   on Z/nat/bool Set faces with boolean predicates (Z.odd, v2d caps); every
   proof ends in Defined; coefficients pre-verified by exact integer
   arithmetic (python -I, out/preverify-ladder.log) before casting.
   Build. coqc (Rocq 9.3 shim) -native-compiler no -q -Q <sandbox src> ""
   pi_norm_v2_pn_ge3.v then pi_norm_linform_ladder.v ; rocqchk -o
   -bytecode-compiler yes. *)














Require Import Stdlib.ZArith.ZArith.
From Stdlib Require Import Lia List.
Import ListNotations.
Require Import pi_norm_v2_pn_ge3.

Open Scope Z_scope.

(* ===== *) (* Section 1. The odd part D_odd of the BBP bracket
   denominator, and a parity toolkit. *)

(* D_odd(n) = (8n+1)(2n+1)(8n+5)(4n+3): the full bracket denominator
   D(n) = (8n+1)(8n+4)(8n+5)(8n+6) divided by its 8 = 2^3 factor (source
   face bbp_qfact.v:54-58 upstream family). *)
Definition Dodd (n : Z) : Z := (8 * n + 1) * (2 * n + 1) * (8 * n + 5) * (4 * n + 3).

(* Exact-odd bridge: an odd Z carries a 2a+1 witness (rebuilt on the live
   9.3 decomposition Z.div2_odd, the pi_norm_v2_pn_ge3 idiom). *)
Lemma odd_exists_2a1 : forall x : Z, Z.odd x = true -> exists a : Z, x = 2 * a + 1.
Proof.
  intros x H. exists (Z.div2 x).
  pose proof (Z.div2_odd x) as HH. rewrite H in HH. cbn [Z.b2z] in HH. lia.
Defined.

Lemma even_exists_2a : forall x : Z, Z.odd x = false -> exists a : Z, x = 2 * a.
Proof.
  intros x H. exists (Z.div2 x).
  pose proof (Z.div2_odd x) as HH. rewrite H in HH. cbn [Z.b2z] in HH. lia.
Defined.

(* Boolean parity algebra (all kernel-exact, no classical step). *)
Lemma ld_mul_odd : forall x y : Z,
  Z.odd x = true -> Z.odd y = true -> Z.odd (x * y) = true.
Proof.
  intros x y Hx Hy.
  destruct (odd_exists_2a1 x Hx) as [a Ha].
  destruct (odd_exists_2a1 y Hy) as [b Hb].
  rewrite Ha, Hb.
  replace ((2 * a + 1) * (2 * b + 1)) with (2 * (2 * a * b + a + b) + 1) by ring.
  apply Z.odd_odd.
Defined.

Lemma ld_mul_odd_even_false : forall x y : Z,
  Z.odd x = true -> Z.odd y = false -> Z.odd (x * y) = false.
Proof.
  intros x y Hx Hy.
  destruct (odd_exists_2a1 x Hx) as [a Ha].
  destruct (even_exists_2a y Hy) as [b Hb].
  rewrite Ha, Hb.
  replace ((2 * a + 1) * (2 * b)) with (2 * (2 * a * b + b)) by ring.
  apply Z.odd_even.
Defined.

Lemma ld_add_odd_even : forall x y : Z,
  Z.odd x = true -> Z.odd y = false -> Z.odd (x + y) = true.
Proof.
  intros x y Hx Hy.
  destruct (odd_exists_2a1 x Hx) as [a Ha].
  destruct (even_exists_2a y Hy) as [b Hb].
  rewrite Ha, Hb.
  replace ((2 * a + 1) + (2 * b)) with (2 * (a + b) + 1) by ring.
  apply Z.odd_odd.
Defined.

Lemma ld_add_odd_odd_ex : forall x y : Z,
  Z.odd x = true -> Z.odd y = true -> exists c : Z, x + y = 2 * c.
Proof.
  intros x y Hx Hy.
  destruct (odd_exists_2a1 x Hx) as [a Ha].
  destruct (odd_exists_2a1 y Hy) as [b Hb].
  rewrite Ha, Hb.
  exists (a + b + 1). ring.
Defined.

(* D_odd is odd for every n: the quartic core 512n^4+1024n^3+712n^2+194n+15
   = 2*(256n^4+512n^3+356n^2+97n+7)+1 (pre-verified, preverify log). *)
Lemma dodd_odd : forall n : Z, Z.odd (Dodd n) = true.
Proof.
  intro n. unfold Dodd.
  replace ((8 * n + 1) * (2 * n + 1) * (8 * n + 5) * (4 * n + 3))
    with (2 * (256 * n * n * n * n + 512 * n * n * n + 356 * n * n + 97 * n + 7) + 1)
    by ring.
  apply Z.odd_odd.
Defined.

(* The bracket denominator splits as D(n) = 8 * D_odd(n): the 2-part of the
   BBP denominator family is exactly 8 for every n. *)
Lemma dodd_den_split : forall n : Z,
  (8 * n + 1) * (8 * n + 4) * (8 * n + 5) * (8 * n + 6) = 8 * Dodd n.
Proof. intro n. unfold Dodd. ring. Defined.

(* ===== *) (* Section 2. Generic faces of the bounded v2 tower (consuming pi_norm_v2_pn_ge3). *)

(* v2d 1 x = 0 is exactly the statement that x is odd (x = 0 gives 1). *)
Lemma v2d_1_odd : forall x : Z, Z.odd x = true -> v2d 1%nat x = 0%nat.
Proof. intros x H. cbn [v2d]. rewrite H. reflexivity. Defined.

Lemma v2d_1_eq0_odd : forall x : Z, v2d 1%nat x = 0%nat -> Z.odd x = true.
Proof.
  intros x H.
  destruct (Z.odd x) eqn:E.
  - reflexivity.
  - assert (Hbad : v2d 1%nat x = 1%nat) by (cbn [v2d]; rewrite E; reflexivity).
    congruence.
Defined.

(* Lower-bound face: if c = 2^k then v2d k (c*t) = k, whatever t is
   (the cap semantics absorb any extra 2-factors of t; generalizes the
   concrete v2d_2_mul4 / v2d_3_mul8 / v2d_4_mul16 / v2d_5_mul32 of the
   upstream module). *)
Lemma v2d_cap_pow2g : forall (k : nat) (c t : Z),
  c = 2 ^ Z.of_nat k -> v2d k (c * t) = k.
Proof.
  induction k as [|k IH]; intros c t Hc.
  - reflexivity.
  - rewrite Hc. rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia.
    rewrite <- Z.mul_assoc.
    cbn [v2d]. rewrite Z.odd_even. rewrite div2_double_gen.
    change (S (v2d k (2 ^ Z.of_nat k * t)) = S k).
    f_equal. apply IH. reflexivity.
Defined.

(* Exact face: if c = 2^k and the core t is odd then v2(c*t) = k exactly,
   read on the tower as v2d (S k) (c*t) = k (one level past the cap). *)
Lemma v2d_exact_powg : forall (k : nat) (c t : Z),
  c = 2 ^ Z.of_nat k -> Z.odd t = true -> v2d (S k) (c * t) = k.
Proof.
  induction k as [|k IH]; intros c t Hc Hodd.
  - rewrite Hc. rewrite Z.pow_0_r. rewrite Z.mul_1_l.
    apply v2d_1_odd. exact Hodd.
  - rewrite Hc. rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia.
    rewrite <- Z.mul_assoc.
    cbn [v2d]. rewrite Z.odd_even. rewrite div2_double_gen.
    change (S (v2d (S k) (2 ^ Z.of_nat k * t)) = S k).
    f_equal. apply IH. reflexivity. exact Hodd.
Defined.

(* ===== *) (* Section 3. The exact v2 ladder of q(n) = 120n^2+151n+47 (work-order item 1). *)

(* Parity gate: q is odd exactly on even n (mod 2: q = n+1, the e1 face). *)
Lemma q_even_n_odd_core : forall m0 : Z,
  q (2 * m0) = 2 * (240 * m0 * m0 + 151 * m0 + 23) + 1.
Proof. intro m0. unfold q. ring. Defined.

Lemma q_odd_n_even_ex : forall m0 : Z,
  q (2 * m0 + 1) = 2 * (240 * m0 * m0 + 391 * m0 + 159).
Proof. intro m0. unfold q. ring. Defined.

Lemma q_2u_odd : forall m0 : Z, Z.odd (q (2 * m0)) = true.
Proof. intro m0. rewrite q_even_n_odd_core. apply Z.odd_odd. Defined.

(* Even class: v2(q(n)) = 0 exactly for every even n. *)
Lemma q_e0 : forall m0 : Z, v2d 1%nat (q (2 * m0)) = 0%nat.
Proof. intro m0. rewrite q_even_n_odd_core. apply v2d_1_odd. apply Z.odd_odd. Defined.

(* Odd-class exact tiers: one congruence family per rung, each a polynomial
   identity with an odd core (every coefficient pre-verified in python -I). *)
Lemma q_e1 : forall m0 : Z, v2d 2%nat (q (4 * m0 + 1)) = 1%nat.
Proof.
  intro m0.
  replace (q (4 * m0 + 1)) with (2 * (960 * m0 * m0 + 782 * m0 + 159))
    by (unfold q; ring).
  apply (v2d_exact_powg 1%nat 2%Z).
  - reflexivity.
  - replace (960 * m0 * m0 + 782 * m0 + 159)
      with (2 * (480 * m0 * m0 + 391 * m0 + 79) + 1) by ring.
    apply Z.odd_odd.
Defined.

Lemma q_e2 : forall m0 : Z, v2d 3%nat (q (8 * m0 + 3)) = 2%nat.
Proof.
  intro m0.
  replace (q (8 * m0 + 3)) with (4 * (1920 * m0 * m0 + 1742 * m0 + 395))
    by (unfold q; ring).
  apply (v2d_exact_powg 2%nat 4%Z).
  - reflexivity.
  - replace (1920 * m0 * m0 + 1742 * m0 + 395)
      with (2 * (960 * m0 * m0 + 871 * m0 + 197) + 1) by ring.
    apply Z.odd_odd.
Defined.

Lemma q_e3 : forall m0 : Z, v2d 4%nat (q (16 * m0 + 7)) = 3%nat.
Proof.
  intro m0.
  replace (q (16 * m0 + 7)) with (8 * (3840 * m0 * m0 + 3662 * m0 + 873))
    by (unfold q; ring).
  apply (v2d_exact_powg 3%nat 8%Z).
  - reflexivity.
  - replace (3840 * m0 * m0 + 3662 * m0 + 873)
      with (2 * (1920 * m0 * m0 + 1831 * m0 + 436) + 1) by ring.
    apply Z.odd_odd.
Defined.

Lemma q_e4 : forall m0 : Z, v2d 5%nat (q (32 * m0 + 31)) = 4%nat.
Proof.
  intro m0.
  replace (q (32 * m0 + 31)) with (16 * (7680 * m0 * m0 + 15182 * m0 + 7503))
    by (unfold q; ring).
  apply (v2d_exact_powg 4%nat 16%Z).
  - reflexivity.
  - replace (7680 * m0 * m0 + 15182 * m0 + 7503)
      with (2 * (3840 * m0 * m0 + 7591 * m0 + 3751) + 1) by ring.
    apply Z.odd_odd.
Defined.

Lemma q_e5 : forall m0 : Z, v2d 6%nat (q (64 * m0 + 47)) = 5%nat.
Proof.
  intro m0.
  replace (q (64 * m0 + 47)) with (32 * (15360 * m0 * m0 + 22862 * m0 + 8507))
    by (unfold q; ring).
  apply (v2d_exact_powg 5%nat 32%Z).
  - reflexivity.
  - replace (15360 * m0 * m0 + 22862 * m0 + 8507)
      with (2 * (7680 * m0 * m0 + 11431 * m0 + 4253) + 1) by ring.
    apply Z.odd_odd.
Defined.

Lemma q_e6 : forall m0 : Z, v2d 7%nat (q (128 * m0 + 79)) = 6%nat.
Proof.
  intro m0.
  replace (q (128 * m0 + 79)) with (64 * (30720 * m0 * m0 + 38222 * m0 + 11889))
    by (unfold q; ring).
  apply (v2d_exact_powg 6%nat 64%Z).
  - reflexivity.
  - replace (30720 * m0 * m0 + 38222 * m0 + 11889)
      with (2 * (15360 * m0 * m0 + 19111 * m0 + 5944) + 1) by ring.
    apply Z.odd_odd.
Defined.

(* n = 15 mod 256: the class the mod-32 sweep reads as its deepest exact
   spot (q(15) = 29312 = 128*229); exact 7 for every member. *)
Lemma q_e7 : forall m0 : Z, v2d 8%nat (q (256 * m0 + 15)) = 7%nat.
Proof.
  intro m0.
  replace (q (256 * m0 + 15)) with (128 * (61440 * m0 * m0 + 7502 * m0 + 229))
    by (unfold q; ring).
  apply (v2d_exact_powg 7%nat 128%Z).
  - reflexivity.
  - replace (61440 * m0 * m0 + 7502 * m0 + 229)
      with (2 * (30720 * m0 * m0 + 3751 * m0 + 114) + 1) by ring.
    apply Z.odd_odd.
Defined.

Lemma q_e8 : forall m0 : Z, v2d 9%nat (q (512 * m0 + 399)) = 8%nat.
Proof.
  intro m0.
  replace (q (512 * m0 + 399)) with (256 * (122880 * m0 * m0 + 191822 * m0 + 74861))
    by (unfold q; ring).
  apply (v2d_exact_powg 8%nat 256%Z).
  - reflexivity.
  - replace (122880 * m0 * m0 + 191822 * m0 + 74861)
      with (2 * (61440 * m0 * m0 + 95911 * m0 + 37430) + 1) by ring.
    apply Z.odd_odd.
Defined.

Lemma q_e9 : forall m0 : Z, v2d 10%nat (q (1024 * m0 + 143)) = 9%nat.
Proof.
  intro m0.
  replace (q (1024 * m0 + 143)) with (512 * (245760 * m0 * m0 + 68942 * m0 + 4835))
    by (unfold q; ring).
  apply (v2d_exact_powg 9%nat 512%Z).
  - reflexivity.
  - replace (245760 * m0 * m0 + 68942 * m0 + 4835)
      with (2 * (122880 * m0 * m0 + 34471 * m0 + 2417) + 1) by ring.
    apply Z.odd_odd.
Defined.

Lemma q_e10 : forall m0 : Z, v2d 11%nat (q (2048 * m0 + 655)) = 10%nat.
Proof.
  intro m0.
  replace (q (2048 * m0 + 655)) with (1024 * (491520 * m0 * m0 + 314702 * m0 + 50373))
    by (unfold q; ring).
  apply (v2d_exact_powg 10%nat 1024%Z).
  - reflexivity.
  - replace (491520 * m0 * m0 + 314702 * m0 + 50373)
      with (2 * (245760 * m0 * m0 + 157351 * m0 + 25186) + 1) by ring.
    apply Z.odd_odd.
Defined.

(* Master residual identities: the ladder continues through the q-structure
   itself (32*(3840v^2+3751v+916) at the n=15[32] class, then the nested
   512/1024/2048 forms), machine-exact at every level cast. *)
Lemma q_master_r5 : forall v0 : Z,
  q (32 * v0 + 15) = 32 * (3840 * v0 * v0 + 3751 * v0 + 916).
Proof. intro v0. unfold q. ring. Defined.

Lemma q_master_r9 : forall u0 : Z,
  q (512 * u0 + 143) = 512 * (61440 * u0 * u0 + 34471 * u0 + 4835).
Proof. intro u0. unfold q. ring. Defined.

Lemma q_master_r10 : forall h0 : Z,
  q (1024 * h0 + 655) = 1024 * (122880 * h0 * h0 + 157351 * h0 + 50373).
Proof. intro h0. unfold q. ring. Defined.

Lemma q_master_r11 : forall h0 : Z,
  q (2048 * h0 + 1679) = 2048 * (245760 * h0 * h0 + 403111 * h0 + 165302).
Proof. intro h0. unfold q. ring. Defined.

(* Residual lower-bound tiers (honest layering: >= only, not exact). *)
Lemma q_r10_lb : forall h0 : Z, v2d 10%nat (q (1024 * h0 + 655)) = 10%nat.
Proof.
  intro h0. rewrite q_master_r10.
  apply (v2d_cap_pow2g 10%nat 1024%Z). reflexivity.
Defined.

Lemma q_r11_lb : forall h0 : Z, v2d 11%nat (q (2048 * h0 + 1679)) = 11%nat.
Proof.
  intro h0. rewrite q_master_r11.
  apply (v2d_cap_pow2g 11%nat 2048%Z). reflexivity.
Defined.

(* Mod-32 machine sweep (work-order face: even/odd classes read separately).
   Odd(q(r)) flags alternate true/false from r=0; the exact capped-v2 table
   shows 0 on the sixteen even classes and 1/2/3/7/4 on the odd ones
   (r=15 reads its exact class value 7; every entry < the cap 8). *)
Definition qsweep_samples : list Z :=
  [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;
   16;17;18;19;20;21;22;23;24;25;26;27;28;29;30;31]%Z.

Definition qsweep_odd_flags : list bool :=
  map (fun r => Z.odd (q r)) qsweep_samples.

Definition qsweep_v2_table : list nat :=
  map (fun r => v2d 8%nat (q r)) qsweep_samples.

Lemma qsweep_odd_flags_shape :
  qsweep_odd_flags =
  [true;false;true;false;true;false;true;false;
   true;false;true;false;true;false;true;false;
   true;false;true;false;true;false;true;false;
   true;false;true;false;true;false;true;false]%bool.
Proof. vm_compute. reflexivity. Defined.

Lemma qsweep_v2_table_shape :
  qsweep_v2_table =
  [0;1;0;2;0;1;0;3;0;1;0;2;0;1;0;7;
   0;1;0;2;0;1;0;3;0;1;0;2;0;1;0;4]%nat.
Proof. vm_compute. reflexivity. Defined.

(* Z-exact spot pins across the whole ladder, including the residual-depth
   witnesses (n=1679 at 12, n=2703 at 10, n=5775 at 13: the descent has no
   finite termination; the deepest entries are witnesses, not a class face). *)
Lemma qspot_n0 : q 0 = 47 /\ v2d 1%nat (q 0) = 0%nat.
Proof. repeat split; vm_compute; reflexivity. Defined.

Lemma qspot_n1 : q 1 = 318 /\ q 1 = 2 * 159 /\ v2d 2%nat (q 1) = 1%nat.
Proof. repeat split; vm_compute; reflexivity. Defined.

(* The n=2 coordinate the upstream ref pins: q(2) = 829 is odd, so v2(q(2))=0
   and every rung built on +v2(n)=+1 alone fails here at the q level. *)
Lemma qspot_n2 : q 2 = 829 /\ v2d 1%nat (q 2) = 0%nat.
Proof. repeat split; vm_compute; reflexivity. Defined.

Lemma qspot_n3 : q 3 = 1580 /\ q 3 = 4 * 395 /\ v2d 3%nat (q 3) = 2%nat.
Proof. repeat split; vm_compute; reflexivity. Defined.

Lemma qspot_n7 : q 7 = 6984 /\ q 7 = 8 * 873 /\ v2d 4%nat (q 7) = 3%nat.
Proof. repeat split; vm_compute; reflexivity. Defined.

Lemma qspot_n15 : q 15 = 29312 /\ q 15 = 128 * 229 /\ v2d 8%nat (q 15) = 7%nat.
Proof. repeat split; vm_compute; reflexivity. Defined.

Lemma qspot_n31 : q 31 = 120048 /\ q 31 = 16 * 7503 /\ v2d 5%nat (q 31) = 4%nat.
Proof. repeat split; vm_compute; reflexivity. Defined.

Lemma qspot_n47 : q 47 = 272224 /\ q 47 = 32 * 8507 /\ v2d 6%nat (q 47) = 5%nat.
Proof. repeat split; vm_compute; reflexivity. Defined.

Lemma qspot_n79 : q 79 = 760896 /\ q 79 = 64 * 11889 /\ v2d 7%nat (q 79) = 6%nat.
Proof. repeat split; vm_compute; reflexivity. Defined.

Lemma qspot_n143 : q 143 = 2475520 /\ q 143 = 512 * 4835 /\ v2d 10%nat (q 143) = 9%nat.
Proof. repeat split; vm_compute; reflexivity. Defined.

Lemma qspot_n399 : q 399 = 19164416 /\ q 399 = 256 * 74861 /\ v2d 9%nat (q 399) = 8%nat.
Proof. repeat split; vm_compute; reflexivity. Defined.

Lemma qspot_n655 : q 655 = 51581952 /\ q 655 = 1024 * 50373 /\ v2d 11%nat (q 655) = 10%nat.
Proof. repeat split; vm_compute; reflexivity. Defined.

Lemma qspot_n1679 : q 1679 = 338538496 /\ q 1679 = 4096 * 82651 /\ v2d 13%nat (q 1679) = 12%nat.
Proof. repeat split; vm_compute; reflexivity. Defined.

Lemma qspot_n2703 : q 2703 = 877153280 /\ q 2703 = 1024 * 856595 /\ v2d 11%nat (q 2703) = 10%nat.
Proof. repeat split; vm_compute; reflexivity. Defined.

Lemma qspot_n5775 : q 5775 = 4002947072 /\ q 5775 = 8192 * 488641 /\ v2d 14%nat (q 5775) = 13%nat.
Proof. repeat split; vm_compute; reflexivity. Defined.

(* ===== *) (* Section 4. The linform ladder through the q-structure (work-order item 2). *)

(* linform(n) = n * (8*A*D_odd(n) + B*p(n)) for integer parameters A, B. *)
Definition LF (A B n : Z) : Z := n * (8 * A * Dodd n + B * p n).

(* Master identity: the whole ladder routes through q, since p = 8*q
   (upstream p_closed_form). This is the through-the-q-structure shape the
   upstream ref demands (not the direct +v2(n) rung). *)
Lemma lf_master : forall A B n : Z,
  LF A B n = 8 * (n * (A * Dodd n + B * q n)).
Proof.
  intros A B n. unfold LF. rewrite p_closed_form. ring.
Defined.

(* Base rung: v2(linform) >= 3 for EVERY A, B, n (unconditional). *)
Lemma lf_base : forall A B n : Z, v2d 3%nat (LF A B n) = 3%nat.
Proof. intros A B n. rewrite lf_master. apply v2d_3_mul8. Defined.

(* Exact-3 face on odd n for odd A, B: the inner form A*D_odd + B*q is
   odd + even = odd (q is even on odd n), so v2(linform) = 3 exactly. *)
Lemma lf_odd_exact : forall A B n : Z,
  v2d 1%nat A = 0%nat -> v2d 1%nat B = 0%nat -> v2d 1%nat n = 0%nat ->
  v2d 4%nat (LF A B n) = 3%nat.
Proof.
  intros A B n HA HB HN.
  assert (HAo : Z.odd A = true) by (apply v2d_1_eq0_odd; exact HA).
  assert (HBo : Z.odd B = true) by (apply v2d_1_eq0_odd; exact HB).
  assert (HNo : Z.odd n = true) by (apply v2d_1_eq0_odd; exact HN).
  assert (Hq : Z.odd (q n) = false).
  { destruct (odd_exists_2a1 n HNo) as [a Ha].
    rewrite Ha. rewrite q_odd_n_even_ex. apply Z.odd_even. }
  rewrite lf_master.
  apply v2d_4_eight_oddcore.
  apply ld_mul_odd.
  - exact HNo.
  - apply ld_add_odd_even.
    + apply ld_mul_odd.
      * exact HAo.
      * apply dodd_odd.
    + apply ld_mul_odd_even_false.
      * exact HBo.
      * exact Hq.
Defined.

(* Generic even-n rung (the parity-carry bite): for odd A, B and n = 2^j*u
   with j >= 1, the inner form is odd + odd = even, so the q-structure adds
   exactly one 2-adic place over the base rung: v2(linform(2^j*u)) = j+4
   as a lower bound. This is the ladder the direct +v2(n) rung was reaching
   for; here it is machine-proved. *)
Lemma lf_rung_gen : forall (j : nat) (A B u : Z),
  (1 <= j)%nat -> v2d 1%nat A = 0%nat -> v2d 1%nat B = 0%nat ->
  v2d (Nat.add j 4)%nat (LF A B (2 ^ Z.of_nat j * u)) = (Nat.add j 4)%nat.
Proof.
  intros j A B u Hj HA HB.
  assert (HAo : Z.odd A = true) by (apply v2d_1_eq0_odd; exact HA).
  assert (HBo : Z.odd B = true) by (apply v2d_1_eq0_odd; exact HB).
  assert (Hn2 : exists t : Z, 2 ^ Z.of_nat j * u = 2 * t).
  { destruct j as [|j'].
    - lia.
    - rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia.
      exists (2 ^ Z.of_nat j' * u). symmetry. apply Z.mul_assoc. }
  destruct Hn2 as [t Ht].
  assert (Hqo : Z.odd (q (2 ^ Z.of_nat j * u)) = true).
  { rewrite Ht. apply q_2u_odd. }
  assert (Hin : exists c : Z,
    A * Dodd (2 ^ Z.of_nat j * u) + B * q (2 ^ Z.of_nat j * u) = 2 * c).
  { apply ld_add_odd_odd_ex.
    - apply ld_mul_odd.
      * exact HAo.
      * apply dodd_odd.
    - apply ld_mul_odd.
      * exact HBo.
      * exact Hqo. }
  destruct Hin as [c Hc].
  rewrite lf_master. rewrite Hc.
  assert (Hmul : 8 * ((2 ^ Z.of_nat j * u) * (2 * c))
                 = 2 ^ Z.of_nat (Nat.add j 4) * (u * c)).
  { remember (2 ^ Z.of_nat j) as pk eqn:Epk.
    rewrite Nat2Z.inj_add. rewrite Z.pow_add_r by lia.
    rewrite <- Epk.
    assert (H4 : (2 ^ Z.of_nat 4)%Z = 16) by reflexivity. rewrite H4. ring. }
  rewrite Hmul.
  apply (v2d_cap_pow2g (Nat.add j 4)%nat). reflexivity.
Defined.

(* Named rungs at j = 1 and j = 2 (even n and n = 0 mod 4). *)
Lemma lf_even5 : forall A B u : Z,
  v2d 1%nat A = 0%nat -> v2d 1%nat B = 0%nat ->
  v2d 5%nat (LF A B (2 * u)) = 5%nat.
Proof.
  intros A B u HA HB.
  change (2 * u) with (2 ^ Z.of_nat 1 * u).
  apply (lf_rung_gen 1%nat A B u); [lia | exact HA | exact HB].
Defined.

Lemma lf_n4 : forall A B u : Z,
  v2d 1%nat A = 0%nat -> v2d 1%nat B = 0%nat ->
  v2d 6%nat (LF A B (4 * u)) = 6%nat.
Proof.
  intros A B u HA HB.
  change (4 * u) with (2 ^ Z.of_nat 2 * u).
  apply (lf_rung_gen 2%nat A B u); [lia | exact HA | exact HB].
Defined.

(* The falsified direct rung, machine-pinned at the work-order coordinate
   n = 2 with the one-even-one-odd coefficient class (A = 2, B = 1): the head
   form 16*D_odd(2) + p(2) = 8*40099 with 40099 odd, so v2 = 3 < 4 = 3+v2(2).
   The ladder is adjudicated by the machine: the direct rung is simply false
   at this parity class, while the q-structure rung above holds everywhere. *)
Lemma direct_rung_n2_reading :
  16 * Dodd 2 + p 2 = 8 * 40099 /\ v2d 4%nat (16 * Dodd 2 + p 2) = 3%nat.
Proof. repeat split; vm_compute; reflexivity. Defined.

(* LF spot pins: the n=2 coordinate with the odd-odd lead case (A=B=1) carries
   the parity-carry all the way to exact 8; odd n=3 sits at the exact base. *)
Lemma lf_spot_n2 : LF 1 1 2 = 256 * 1279 /\ v2d 9%nat (LF 1 1 2) = 8%nat.
Proof. repeat split; vm_compute; reflexivity. Defined.

Lemma lf_spot_n3 : LF 1 1 3 = 8 * 233115 /\ v2d 4%nat (LF 1 1 3) = 3%nat.
Proof. repeat split; vm_compute; reflexivity. Defined.

(* ===== *) (* Section 5. Summary face and the residual bookkeeping (work-order item 3). *)

(* One-face summary of the delivered ladder (all conjuncts machine-proven
   above; nothing here is conjectural). *)
Theorem ladder_summary : forall A B : Z,
  (forall n : Z, v2d 3%nat (LF A B n) = 3%nat)
  /\ (forall n : Z, v2d 1%nat A = 0%nat -> v2d 1%nat B = 0%nat ->
        v2d 1%nat n = 0%nat -> v2d 4%nat (LF A B n) = 3%nat)
  /\ (forall (j : nat) (u : Z), (1 <= j)%nat -> v2d 1%nat A = 0%nat -> v2d 1%nat B = 0%nat ->
        v2d (Nat.add j 4)%nat (LF A B (2 ^ Z.of_nat j * u)) = (Nat.add j 4)%nat).
Proof.
  intros A B. repeat split.
  - intros n. apply lf_base.
  - intros n HA HB HN. apply lf_odd_exact; assumption.
  - intros j u Hj HA HB. apply (lf_rung_gen j A B u); assumption.
Defined.

(* Residual bookkeeping (E-a anchor, the legal close named by the work
   order): the digit non-congruence-to-+-1 family is NOT discharged by this
   ladder and this module casts NO face for it. What the ladder does deliver
   is the valuation half of that gate: v2(linform) >= 3 everywhere, exact 3
   on odd n, and the j+4 rung on even n. Turning a valuation face into a
   digit face would additionally need the odd-part residue of the head form
   modulo the BBP modulus and the conditional bridge through
   bbp16_pending_face, which dwells in pn3_bailey_crandall and is the
   program's open level-5 wall. Zero normality language is carried; no
   open question is promoted anywhere in this file. The q-side residual is
   likewise layered honestly: eleven exact tiers (e0..e10), two lower-bound
   residual tiers (r10/r11), and depth witnesses at v2 = 12 and 13; the
   nesting continues past every finite tier (the quadratic q has a pair of
   2-adic roots), so no totality/exhaustion claim is made over the deepest
   class. *)

(* ===== *) (* Section 6. Tail assumption audit (audit face). *)

Print Assumptions dodd_odd.
Print Assumptions dodd_den_split.
Print Assumptions odd_exists_2a1.
Print Assumptions even_exists_2a.
Print Assumptions ld_mul_odd.
Print Assumptions ld_mul_odd_even_false.
Print Assumptions ld_add_odd_even.
Print Assumptions ld_add_odd_odd_ex.
Print Assumptions v2d_1_odd.
Print Assumptions v2d_1_eq0_odd.
Print Assumptions v2d_cap_pow2g.
Print Assumptions v2d_exact_powg.
Print Assumptions q_even_n_odd_core.
Print Assumptions q_odd_n_even_ex.
Print Assumptions q_2u_odd.
Print Assumptions q_e0.
Print Assumptions q_e1.
Print Assumptions q_e2.
Print Assumptions q_e3.
Print Assumptions q_e4.
Print Assumptions q_e5.
Print Assumptions q_e6.
Print Assumptions q_e7.
Print Assumptions q_e8.
Print Assumptions q_e9.
Print Assumptions q_e10.
Print Assumptions q_master_r5.
Print Assumptions q_master_r9.
Print Assumptions q_master_r10.
Print Assumptions q_master_r11.
Print Assumptions q_r10_lb.
Print Assumptions q_r11_lb.
Print Assumptions qsweep_odd_flags_shape.
Print Assumptions qsweep_v2_table_shape.
Print Assumptions qspot_n0.
Print Assumptions qspot_n1.
Print Assumptions qspot_n2.
Print Assumptions qspot_n3.
Print Assumptions qspot_n7.
Print Assumptions qspot_n15.
Print Assumptions qspot_n31.
Print Assumptions qspot_n47.
Print Assumptions qspot_n79.
Print Assumptions qspot_n143.
Print Assumptions qspot_n399.
Print Assumptions qspot_n655.
Print Assumptions qspot_n1679.
Print Assumptions qspot_n2703.
Print Assumptions qspot_n5775.
Print Assumptions lf_master.
Print Assumptions lf_base.
Print Assumptions lf_odd_exact.
Print Assumptions lf_rung_gen.
Print Assumptions lf_even5.
Print Assumptions lf_n4.
Print Assumptions direct_rung_n2_reading.
Print Assumptions lf_spot_n2.
Print Assumptions lf_spot_n3.
Print Assumptions ladder_summary.
