(* ===================================================================== *)
(* Module   : sl4_d4_denom_skeleton                                      *)
(* Mission. The forall-n reduction skeleton of the SL4 denominator row:  *)
(*            on the slice n >= 3, the reduced-denominator bound         *)
(*            2^((5n-1)/2) <= d_n, where d_n = |B n| / gcd(|A n|,|B n|), *)
(*            follows from the two per-n accounts - the B-side growth    *)
(*            account 2^(6(n-1)) <= |B n| and the gcd account            *)
(*            gcd(|A n|,|B n|) <= 2^((7n-11)/2); thin bridges lift the   *)
(*            reduction to the named faces.  Both accounts stay          *)
(*            premises (they are open upstream), nothing is claimed.     *)
(* Dependencies. planb4_g1_ab_def (the total carrier A/B : nat -> Z);    *)
(*            planb4_sl4_skeleton (the Set carrier family sl4_Id,        *)
(*            sl4_ZleT, sl4_NatLeT, the reduced denominator             *)
(*            planb4_sl4_denom_reduced, and the Set-carried growth       *)
(*            account planb4_sl4_bgrowth); Stdlib QArith, ZArith,        *)
(*            Arith, Lia (linear arithmetic in auxiliary steps only).    *)
(* References. ZZ2020, MJCT 9 (2020) 407-419 (reduced-denominator        *)
(*            criterion, threshold 2^(ceil(5n/2)-1)); g2_design:170-180  *)
(*            (gcd account registration); sl4_d4_denom_anchors (exact   *)
(*            table domain n = 1..40, covering the n = 1..2 slice).      *)
(* Constructivity. Every named theorem is Set-carried and extractable:  *)
(*            statement faces use only decidable Id-of-boolean          *)
(*            predicates (sl4_ZleT / sl4_NatLeT, the QltT/QeqT family   *)
(*            at the Z and nat faces); no sigT nesting, hence no Prop   *)
(*            component inside any Set carrier.  Premise-out bridges    *)
(*            (sl4_d4_id_true, sl4_d4_zle_of, sl4_d4_natle_of) are      *)
(*            transparent Prop-typed Definitions: zero Qed in this      *)
(*            file, every named item ends Defined.  Constructive Prop   *)
(*            derivations appear inside proofs only; no axioms, no      *)
(*            admits, no classical principles anywhere.                 *)
(* Build. coqc -native-compiler no -q -Q <live tree root> ""            *)
(*            sl4_d4_denom_skeleton.v                                   *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
From Stdlib Require Import Arith.Arith Lia.
Require Import planb4_g1_ab_def.
Require Import planb4_sl4_skeleton.

(* ================================================================== *)
(* Section 1. Decidable-carrier bridges on the concrete bool/Z/nat    *)
(*            faces, and the Set-carried per-n gcd account.           *)
(* ================================================================== *)

(* Read a truth-carrying identity into a boolean equation (Prop face). *)
Definition sl4_d4_id_true {b : bool} (p : sl4_Id b true) : b = true :=
  match p in sl4_Id _ y return b = y with
  | sl4_id_refl => eq_refl
  end.

(* Transport a boolean equation into the identity carrier (Set face). *)
Definition sl4_d4_beq_id {x y : bool} (H : x = y) : sl4_Id x y :=
  match H in (_ = y0) return sl4_Id x y0 with
  | eq_refl => sl4_id_refl
  end.

(* The decidable Z order face, out of and into the Set carrier. *)
Definition sl4_d4_zle_of (a b : Z) (H : sl4_ZleT a b) : (a <= b)%Z :=
  proj1 (Z.leb_le a b) (sl4_d4_id_true H).

Definition sl4_d4_zle_intro (a b : Z) (H : (a <= b)%Z) : sl4_ZleT a b :=
  sl4_d4_beq_id (proj2 (Z.leb_le a b) H).

(* The decidable nat order face, out of and into the Set carrier. *)
Definition sl4_d4_natle_of (a b : nat) (H : sl4_NatLeT a b) : (a <= b)%nat :=
  proj1 (Nat.leb_le a b) (sl4_d4_id_true H).

Definition sl4_d4_natle_intro (a b : nat) (H : (a <= b)%nat) : sl4_NatLeT a b :=
  sl4_d4_beq_id (proj2 (Nat.leb_le a b) H).

(* The per-n gcd account, Set-carried: gcd(|A n|,|B n|) <= 2^((7n-11)/2). *)
Definition sl4_d4_gcd_account (n : nat) : Set :=
  sl4_ZleT (Z.gcd (Z.abs (planb4_g1_A n)) (Z.abs (planb4_g1_B n)))
           (2 ^ ((Z.of_nat n * 7 - 11) / 2))%Z.

(* ================================================================== *)
(* Section 2. The per-n transfer bridge: the two accounts yield the   *)
(*            reduced-denominator bound on the n >= 3 slice.          *)
(* ================================================================== *)

(* Arithmetic spine: the gcd g of |A n| and |B n| divides |B n|, so    *)
(* d_n = |B n| / g is an exact division; for positive g the target     *)
(* 2^((5n-1)/2) <= d_n is equivalent to 2^((5n-1)/2) * g <= |B n|, and *)
(* that chain closes by 2^((5n-1)/2) * g <= 2^((5n-1)/2) *             *)
(* 2^((7n-11)/2) = 2^((5n-1)/2 + (7n-11)/2) <= 2^(6(n-1)) <= |B n|.    *)
(* The exponent bookkeeping (both threshold halves nonnegative, their  *)
(* sum at most 6n-6) is discharged through explicit div/mod            *)
(* decompositions, with linear arithmetic confined to auxiliary        *)
(* steps of the in-proof Prop derivation.                              *)
Theorem planb4_sl4_d4_denom_transfer :
  forall n : nat, sl4_NatLeT 3 n ->
    sl4_ZleT (2 ^ Z.of_nat ((6 * (n - 1))%nat))%Z (Z.abs (planb4_g1_B n)) ->
    sl4_d4_gcd_account n ->
    sl4_ZleT (2 ^ ((Z.of_nat n * 5 - 1) / 2))%Z
             (planb4_sl4_denom_reduced n).
Proof.
  intros n Hn3 Hgrow Hgcd.
  assert (Hn3' : (3 <= n)%nat) by exact (sl4_d4_natle_of _ _ Hn3).
  assert (Hgrow' : (2 ^ Z.of_nat ((6 * (n - 1))%nat)
                    <= Z.abs (planb4_g1_B n))%Z)
    by exact (sl4_d4_zle_of _ _ Hgrow).
  assert (Hgcd' : (Z.gcd (Z.abs (planb4_g1_A n)) (Z.abs (planb4_g1_B n))
                   <= 2 ^ ((Z.of_nat n * 7 - 11) / 2))%Z)
    by exact (sl4_d4_zle_of _ _ Hgcd).
  apply sl4_d4_zle_intro.
  unfold planb4_sl4_denom_reduced.
  set (a := (Z.abs (planb4_g1_A n))%Z).
  set (b := (Z.abs (planb4_g1_B n))%Z).
  (* exponent bookkeeping: both threshold halves are nonnegative; their   *)
  (* sum is at most the growth exponent Z.of_nat (6*(n-1)).               *)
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
  (* the gcd g divides |B n|, hence is nonzero as soon as |B n| is;       *)
  (* |B n| is positive off the growth account since 6(n-1) > 0 here, and  *)
  (* Z.gcd is nonnegative, so g is positive.                              *)
  set (g := (Z.gcd a b)%Z).
  assert (Hgdiv : (g | b)%Z) by apply Z.gcd_divide_r.
  assert (Hb0 : (0 < b)%Z).
  { apply (Z.lt_le_trans _ (2 ^ Z.of_nat ((6 * (n - 1))%nat))).
    - apply Z.pow_pos_nonneg; [lia | exact He3].
    - exact Hgrow'. }
  assert (Hgne : g <> 0%Z).
  { intro Hgz.
    rewrite Hgz in Hgdiv.
    assert (Hbz : b = 0%Z) by (apply Z.divide_0_l; exact Hgdiv).
    lia. }
  assert (Hgnn : (0 <= g)%Z) by (unfold g; apply Z.gcd_nonneg).
  assert (Hg0 : (0 < g)%Z) by lia.
  (* exact division face *)
  assert (Hbmod : (b mod g)%Z = 0%Z)
    by (apply (proj2 (Z.mod_divide b g Hgne)); exact Hgdiv).
  assert (Hbmul : b = (g * (b / g))%Z)
    by (apply (proj2 (Z.div_exact b g Hgne)); exact Hbmod).
  (* main chain: multiply the target by the positive g and cascade down   *)
  (* to the growth account through the power monotonicity.                *)
  assert (Hp1 : (0 < 2 ^ ((Z.of_nat n * 5 - 1) / 2))%Z)
    by (apply Z.pow_pos_nonneg; [lia | exact He1]).
  assert (Hkey : (2 ^ ((Z.of_nat n * 5 - 1) / 2) * g <= b)%Z).
  { eapply Z.le_trans.
    - apply Z.mul_le_mono_pos_l.
      + exact Hp1.
      + exact Hgcd'.
    - eapply Z.le_trans.
      + rewrite <- (Z.pow_add_r 2 ((Z.of_nat n * 5 - 1) / 2)
                     ((Z.of_nat n * 7 - 11) / 2) He1 He2).
        apply Z.pow_le_mono_r; [lia | exact Hsum].
      + exact Hgrow'. }
  rewrite Hbmul in Hkey.
  rewrite (Z.mul_comm g (b / g)) in Hkey.
  exact (proj2 (Z.mul_le_mono_pos_r (2 ^ ((Z.of_nat n * 5 - 1) / 2))
                 (b / g) g Hg0) Hkey).
Defined.

(* ================================================================== *)
(* Section 3. Named-face bridges: the accounts to the born faces on   *)
(*            the n >= 3 slice.                                       *)
(* ================================================================== *)

(* The accounts to the raw per-n bound.  The growth premise is the     *)
(* Set-carried account planb4_sl4_bgrowth; the gcd premise stays       *)
(* hypothetical - the open account.                                    *)
Theorem planb4_sl4_d4_denom_bound_via_accounts :
  planb4_sl4_bgrowth ->
  (forall n : nat, sl4_NatLeT 3 n -> sl4_d4_gcd_account n) ->
  forall n : nat, sl4_NatLeT 3 n ->
    sl4_ZleT (2 ^ ((Z.of_nat n * 5 - 1) / 2))%Z
             (planb4_sl4_denom_reduced n).
Proof.
  intros Hgrow Hgcd n Hn3.
  assert (Hn3' : (3 <= n)%nat) by exact (sl4_d4_natle_of _ _ Hn3).
  apply planb4_sl4_d4_denom_transfer;
    [ exact Hn3
    | apply (Hgrow n); apply sl4_d4_natle_intro; lia
    | apply Hgcd; exact Hn3 ].
Defined.

(* The same two accounts to the per-n body of the born denominator     *)
(* face (its face reads the applied reduced-denominator body verbatim  *)
(* over the n >= 3 slice; the extra 1 <= n premise is carried along).  *)
Theorem planb4_sl4_d4_skeleton_face_3up :
  planb4_sl4_bgrowth ->
  (forall n : nat, sl4_NatLeT 3 n -> sl4_d4_gcd_account n) ->
  forall n : nat, sl4_NatLeT 3 n -> sl4_NatLeT 1 n ->
    sl4_ZleT (2 ^ ((Z.of_nat n * 5 - 1) / 2))%Z
             (planb4_sl4_denom_reduced n).
Proof.
  intros Hgrow Hgcd n Hn3 Hle1.
  assert (Hn3' : (3 <= n)%nat) by exact (sl4_d4_natle_of _ _ Hn3).
  apply planb4_sl4_d4_denom_transfer;
    [ exact Hn3
    | apply (Hgrow n); apply sl4_d4_natle_intro; lia
    | apply Hgcd; exact Hn3 ].
Defined.

(* ================================================================== *)
(* Section 4. Assumption audit.                                       *)
(* ================================================================== *)

Print Assumptions planb4_sl4_d4_denom_transfer.
Print Assumptions planb4_sl4_d4_denom_bound_via_accounts.
Print Assumptions planb4_sl4_d4_skeleton_face_3up.

(* ================= end of reduction skeleton ====================== *)
