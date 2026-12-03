(* ========================================================================= *)
(* Module        : sl4_d4_denom_skeleton                                     *)
(* Mission.        Reduction of the reduced-denominator lower bound          *)
(*                 2^((5*n - 1) / 2) <= |B n| / gcd(|A n|, |B n|) for n >= 3 *)
(*                 to two per-index integer inequalities: exponential growth *)
(*                 2^(6*(n - 1)) <= |B n| and the gcd upper bound            *)
(*                 gcd(|A n|, |B n|) <= 2^((7*n - 11) / 2), lifted to the    *)
(*                 named Set-carried interfaces [planb4_sl4_bgrowth] and     *)
(*                 [planb4_sl4_denom_reduced].                               *)
(* Dependencies.   Stdlib Arith, ZArith, Lia; [planb4_g1_ab_def]             *)
(*                 ([planb4_g1_A], [planb4_g1_B]); [planb4_sl4_skeleton]     *)
(*                 ([sl4_Id], [sl4_id_refl], [sl4_NatLeT], [sl4_ZleT],       *)
(*                 [planb4_sl4_bgrowth], [planb4_sl4_denom_reduced]).        *)
(* References.     Zeilberger and Zudilin (2020), MJCT 9, 407-419            *)
(*                 (denominator growth criterion for rational approximations *)
(*                 to pi); [planb4_sl4_skeleton] Sections 3 and 4.           *)
(* Constructivity. Every statement is Set-carried via the decidable boolean  *)
(*                 identity predicates [sl4_NatLeT] and [sl4_ZleT]; zero     *)
(*                 Prop statements and zero embedded Prop components; all    *)
(*                 proofs transparently Defined; axiom-free, postulate-free, *)
(*                 no classical principles; [lia] confined to auxiliary      *)
(*                 integer/natural proof-body steps.                         *)
(* Build.          coqc -native-compiler no -q -Q <live-tree-root> ""        *)
(*                 sl4_d4_denom_skeleton.v (Rocq 9.3.0).                     *)
(* ========================================================================= *)

From Stdlib Require Import Arith.Arith ZArith.ZArith Lia.
Require Import planb4_g1_ab_def.
Require Import planb4_sl4_skeleton.

(* ================================================================== *)
(* Section 1. Per-index integer reduction for n >= 3.                  *)
(* ================================================================== *)

(* For n >= 3, let a = |A n|, b = |B n|, and g = gcd(a, b). Since g   *)
(* divides b and b >= 2^(6*(n - 1)) > 0, we have g > 0 and exact      *)
(* division b = g * (b / g). Thus 2^((5*n - 1) / 2) <= b / g is       *)
(* equivalent to 2^((5*n - 1) / 2) * g <= b, which follows from       *)
(* g <= 2^((7*n - 11) / 2), 2^((5*n - 1) / 2 + (7*n - 11) / 2) <=     *)
(* 2^(6*(n - 1)), and 2^(6*(n - 1)) <= b. For n = 1, 2 the exponent   *)
(* (7*n - 11) / 2 is negative, so this reduction starts at n = 3.     *)
Theorem planb4_sl4_d4_denom_transfer :
  forall n : nat, sl4_NatLeT 3 n ->
    sl4_ZleT (2 ^ Z.of_nat ((6 * (n - 1))%nat)) (Z.abs (planb4_g1_B n)) ->
    sl4_ZleT (Z.gcd (Z.abs (planb4_g1_A n)) (Z.abs (planb4_g1_B n)))
             (2 ^ ((Z.of_nat n * 7 - 11) / 2)) ->
    sl4_ZleT (2 ^ ((Z.of_nat n * 5 - 1) / 2)) (planb4_sl4_denom_reduced n).
Proof.
  intros n Hn3 Hgrow Hgcd.
  assert (Hres : (2 ^ ((Z.of_nat n * 5 - 1) / 2)
                  <= planb4_sl4_denom_reduced n)%Z).
  { assert (Hn3_le : (3 <= n)%nat).
    { apply (proj1 (Nat.leb_le 3 n)).
      exact (match Hn3 in sl4_Id _ z return Nat.leb 3 n = z with
             | sl4_id_refl => eq_refl
             end). }
    assert (Hgrow_le : (2 ^ Z.of_nat ((6 * (n - 1))%nat)
                        <= Z.abs (planb4_g1_B n))%Z).
    { apply (proj1 (Z.leb_le _ _)).
      exact (match Hgrow in sl4_Id _ z return _ = z with
             | sl4_id_refl => eq_refl
             end). }
    assert (Hgcd_le : (Z.gcd (Z.abs (planb4_g1_A n)) (Z.abs (planb4_g1_B n))
                       <= 2 ^ ((Z.of_nat n * 7 - 11) / 2))%Z).
    { apply (proj1 (Z.leb_le _ _)).
      exact (match Hgcd in sl4_Id _ z return _ = z with
             | sl4_id_refl => eq_refl
             end). }
    unfold planb4_sl4_denom_reduced.
    set (a := (Z.abs (planb4_g1_A n))%Z).
    set (b := (Z.abs (planb4_g1_B n))%Z).
    (* Exponent bounds via explicit Euclidean division by 2. *)
    assert (Hz3 : (3 <= Z.of_nat n)%Z) by lia.
    assert (Hd1 : (Z.of_nat n * 5 - 1)%Z
                  = (2 * ((Z.of_nat n * 5 - 1) / 2)
                     + (Z.of_nat n * 5 - 1) mod 2)%Z)
      by (apply Z.div_mod; lia).
    assert (Hd2 : (Z.of_nat n * 7 - 11)%Z
                  = (2 * ((Z.of_nat n * 7 - 11) / 2)
                     + (Z.of_nat n * 7 - 11) mod 2)%Z)
      by (apply Z.div_mod; lia).
    assert (Hm1 : (0 <= (Z.of_nat n * 5 - 1) mod 2 < 2)%Z)
      by (apply Z.mod_pos_bound; lia).
    assert (Hm2 : (0 <= (Z.of_nat n * 7 - 11) mod 2 < 2)%Z)
      by (apply Z.mod_pos_bound; lia).
    assert (He1 : (0 <= (Z.of_nat n * 5 - 1) / 2)%Z) by lia.
    assert (He2 : (0 <= (Z.of_nat n * 7 - 11) / 2)%Z) by lia.
    assert (He3 : (0 <= Z.of_nat ((6 * (n - 1))%nat))%Z) by lia.
    assert (Hsum : ((Z.of_nat n * 5 - 1) / 2 + (Z.of_nat n * 7 - 11) / 2
                    <= Z.of_nat ((6 * (n - 1))%nat))%Z) by lia.
    (* Positivity of b and g = gcd(a, b), plus exact division b = g * (b / g). *)
    set (g := (Z.gcd a b)%Z).
    assert (Hgdiv : (g | b)%Z) by apply Z.gcd_divide_r.
    assert (Hb0 : (0 < b)%Z).
    { apply (Z.lt_le_trans _ (2 ^ Z.of_nat ((6 * (n - 1))%nat))).
      - apply Z.pow_pos_nonneg; [lia | exact He3].
      - exact Hgrow_le. }
    assert (Hgne : g <> 0%Z).
    { intro Hgz.
      rewrite Hgz in Hgdiv.
      assert (Hbz : b = 0%Z) by (apply Z.divide_0_l; exact Hgdiv).
      lia. }
    assert (Hgnn : (0 <= g)%Z) by (unfold g; apply Z.gcd_nonneg).
    assert (Hg0 : (0 < g)%Z) by lia.
    assert (Hbmod : (b mod g)%Z = 0%Z)
      by (apply (proj2 (Z.mod_divide b g Hgne)); exact Hgdiv).
    assert (Hbmul : b = (g * (b / g))%Z)
      by (apply (proj2 (Z.div_exact b g Hgne)); exact Hbmod).
    (* Multiply the desired bound by g > 0 and chain through power monotonicity. *)
    assert (Hp1 : (0 < 2 ^ ((Z.of_nat n * 5 - 1) / 2))%Z)
      by (apply Z.pow_pos_nonneg; [lia | exact He1]).
    assert (Hkey : (2 ^ ((Z.of_nat n * 5 - 1) / 2) * g <= b)%Z).
    { eapply Z.le_trans.
      - apply Z.mul_le_mono_pos_l.
        + exact Hp1.
        + exact Hgcd_le.
      - eapply Z.le_trans.
        + rewrite <- (Z.pow_add_r 2 ((Z.of_nat n * 5 - 1) / 2)
                       ((Z.of_nat n * 7 - 11) / 2) He1 He2).
          apply Z.pow_le_mono_r; [lia | exact Hsum].
        + exact Hgrow_le. }
    rewrite Hbmul in Hkey.
    rewrite (Z.mul_comm g (b / g)) in Hkey.
    exact (proj2 (Z.mul_le_mono_pos_r (2 ^ ((Z.of_nat n * 5 - 1) / 2))
                   (b / g) g Hg0) Hkey). }
  assert (Hres_bool : Z.leb (2 ^ ((Z.of_nat n * 5 - 1) / 2))
                            (planb4_sl4_denom_reduced n) = true)
    by (apply (proj2 (Z.leb_le _ _)); exact Hres).
  unfold sl4_ZleT.
  rewrite Hres_bool.
  exact sl4_id_refl.
Defined.

(* ================================================================== *)
(* Section 2. Lifted reductions over [planb4_sl4_bgrowth] (n >= 3).   *)
(* ================================================================== *)

(* Lifts the per-index transfer to the global growth premise          *)
(* [planb4_sl4_bgrowth] and an explicit gcd upper bound on n >= 3.    *)
Theorem planb4_sl4_d4_denom_bound_via_accounts :
  planb4_sl4_bgrowth ->
  (forall n : nat, sl4_NatLeT 3 n ->
    sl4_ZleT (Z.gcd (Z.abs (planb4_g1_A n)) (Z.abs (planb4_g1_B n)))
             (2 ^ ((Z.of_nat n * 7 - 11) / 2))) ->
  forall n : nat, sl4_NatLeT 3 n ->
    sl4_ZleT (2 ^ ((Z.of_nat n * 5 - 1) / 2)) (planb4_sl4_denom_reduced n).
Proof.
  intros Hgrow Hgcd n Hn3.
  assert (Hle1 : sl4_NatLeT 1 n).
  { assert (Hle1_bool : Nat.leb 1 n = true).
    { apply (proj2 (Nat.leb_le 1 n)).
      assert (Hn3_le : (3 <= n)%nat).
      { apply (proj1 (Nat.leb_le 3 n)).
        exact (match Hn3 in sl4_Id _ z return Nat.leb 3 n = z with
               | sl4_id_refl => eq_refl
               end). }
      lia. }
    unfold sl4_NatLeT.
    rewrite Hle1_bool.
    exact sl4_id_refl. }
  exact (planb4_sl4_d4_denom_transfer n Hn3 (Hgrow n Hle1) (Hgcd n Hn3)).
Defined.

(* Same reduction with an explicit [sl4_NatLeT 1 n] premise matching  *)
(* the quantified body of [planb4_sl4_denom_bound] restricted to      *)
(* n >= 3.                                                            *)
Theorem planb4_sl4_d4_skeleton_face_3up :
  planb4_sl4_bgrowth ->
  (forall n : nat, sl4_NatLeT 3 n ->
    sl4_ZleT (Z.gcd (Z.abs (planb4_g1_A n)) (Z.abs (planb4_g1_B n)))
             (2 ^ ((Z.of_nat n * 7 - 11) / 2))) ->
  forall n : nat, sl4_NatLeT 3 n -> sl4_NatLeT 1 n ->
    sl4_ZleT (2 ^ ((Z.of_nat n * 5 - 1) / 2)) (planb4_sl4_denom_reduced n).
Proof.
  intros Hgrow Hgcd n Hn3 Hle1.
  exact (planb4_sl4_d4_denom_transfer n Hn3 (Hgrow n Hle1) (Hgcd n Hn3)).
Defined.

(* ================================================================== *)
(* Section 3. Assumption audit.                                       *)
(* ================================================================== *)

Print Assumptions planb4_sl4_d4_denom_transfer.
Print Assumptions planb4_sl4_d4_denom_bound_via_accounts.
Print Assumptions planb4_sl4_d4_skeleton_face_3up.
