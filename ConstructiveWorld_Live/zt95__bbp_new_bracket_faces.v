(* ===================================================================== *)
(* s01-stmt-cast_bbp_new_bracket_faces.v                                  *)
(*                                                                        *)
(* Wave: zt95-bbpcoq-v3cast-20261219, seat s01-stmt-cast.                 *)
(*                                                                        *)
(* Five-field head:                                                       *)
(*   name        : bbp_new_bracket_faces                                  *)
(*   description : three statement faces for the BBP new bracket family   *)
(*                 readings (family indices k = 13, 14, 20), zero axiom,  *)
(*                 Set-carried, with exact-arithmetic companion facts     *)
(*   provenance  : externalized to work/zt95/findings/s01-stmt-cast.md    *)
(*   status      : statement-cast only; proof bodies and compilation      *)
(*                 belong to the compile-authorized wave (compile awaits  *)
(*                 orders; SHARED-zt95-20261219.md line 3)                *)
(*   discipline  : zero axiom, zero Admitted, zero Prop leakage into      *)
(*                 computational content; all data objects live in Set    *)
(*                                                                        *)
(* Pinned source (read in full before casting):                           *)
(*   SHARED-zt95-20261219.md section 0 anchor table line 13:              *)
(*     k = 13 -> reading 1486/1133055                                     *)
(*     k = 14 -> reading 25681/22621131                                   *)
(*     k = 20 -> reading 51067/90400695                                   *)
(*   WORKORDER-20261219.md section 2: k in {13,14,20} verified family,    *)
(*   BBP formula P(k)/D(k) shape, ZB51 route-verdict symbolic identity.   *)
(*                                                                        *)
(* Machine leg (this seat, self-cast, no dispatcher code path reused):    *)
(*   work/zt95/scripts/s01-stmt-cast_verify.py, python3.15 -I, Fraction   *)
(*   exact arithmetic, zero floats, zero network.  All checks PASS:       *)
(*   irreducibility x3, denominator slot decompositions x3, ordering      *)
(*   chain x2, gap containment x1.  Receipt:                              *)
(*   work/zt95/scripts/s01-stmt-cast_receipt.json                         *)
(*                                                                        *)
(* Compile-wave obligations (registered, not silently skipped):           *)
(*   - module pins (Qred / Qmake / Qpower / Qabs / Qlt homes, and the     *)
(*     "#" notation level) resolve at the compile-authorized wave;        *)
(*   - proof bodies for every statement face below close by               *)
(*     vm_compute/reflexivity on the literals, hence zero assumptions     *)
(*     (PA=0 expected; the compile wave verifies).                        *)
(* ===================================================================== *)

From Coq Require Import ZArith.
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import QArith.Qabs.
From Coq Require Import List.
From Coq Require Import QArith.
From Coq Require Import Arith.

(* ------------------------------------------------------------------ *)
(* The three pinned readings as exact rational constants.              *)
(* Q = Z * positive; both components are computational Set data.       *)
(* ------------------------------------------------------------------ *)

Definition bbp_new_bracket_reading_k13 : Q := (1486 # 1133055)%Q.
Definition bbp_new_bracket_reading_k14 : Q := (25681 # 22621131)%Q.
Definition bbp_new_bracket_reading_k20 : Q := (51067 # 90400695)%Q.

(* ------------------------------------------------------------------ *)
(* Statement face 1 of 3 (k = 13).                                     *)
(* Content: the pinned reading is already in lowest terms (Qred        *)
(* fixes it), the exact denominator slot decomposition holds, and the  *)
(* family index k = 13 is pinned by the slot 109 = 8*13+5.             *)
(* Machine leg: PASS (irreducible, gcd 1, slot product 1133055).       *)
(* ------------------------------------------------------------------ *)

Definition stmt_bbp_new_bracket_k13 : Prop :=
  (Qred bbp_new_bracket_reading_k13 = bbp_new_bracket_reading_k13)%Q
  /\ bbp_new_bracket_reading_k13 = (1486 # 1133055)%Q
  /\ (1133055 = 3 ^ 3 * 5 * 7 * 11 * 109)%Z
  /\ (109 = 8 * 13 + 5)%Z
  /\ (1486 = 2 * 743)%Z.

(* ------------------------------------------------------------------ *)
(* Statement face 2 of 3 (k = 14).                                     *)
(* Content: irreducibility, slot decomposition, family index pinned    *)
(* by the slot 113 = 8*14+1.                                           *)
(* Machine leg: PASS (irreducible, gcd 1, slot product 22621131).      *)
(* ------------------------------------------------------------------ *)

Definition stmt_bbp_new_bracket_k14 : Prop :=
  (Qred bbp_new_bracket_reading_k14 = bbp_new_bracket_reading_k14)%Q
  /\ bbp_new_bracket_reading_k14 = (25681 # 22621131)%Q
  /\ (22621131 = 3 ^ 2 * 13 * 29 * 59 * 113)%Z
  /\ (113 = 8 * 14 + 1)%Z
  /\ (25681 = 61 * 421)%Z.

(* ------------------------------------------------------------------ *)
(* Statement face 3 of 3 (k = 20).                                     *)
(* Content: irreducibility, slot decomposition, family index pinned    *)
(* by the slot 161 = 8*20+1 = 7*23 (both 7 and 23 divide the           *)
(* denominator, so the j = 20 slot divisor is present as a product).   *)
(* Machine leg: PASS (irreducible, gcd 1, slot product 90400695).      *)
(* ------------------------------------------------------------------ *)

Definition stmt_bbp_new_bracket_k20 : Prop :=
  (Qred bbp_new_bracket_reading_k20 = bbp_new_bracket_reading_k20)%Q
  /\ bbp_new_bracket_reading_k20 = (51067 # 90400695)%Q
  /\ (90400695 = 3 * 5 * 7 * 11 * 23 * 41 * 83)%Z
  /\ (161 = 8 * 20 + 1)%Z
  /\ (161 = 7 * 23)%Z
  /\ (51067 = 223 * 229)%Z.

(* ------------------------------------------------------------------ *)
(* Auxiliary band face (machine-certified this seat, exact rationals). *)
(* The three readings are strictly decreasing, and each of them lies   *)
(* strictly below the anchor-table mu-band gap                         *)
(*   7.103205334137 - 7.10186 = 1345334137 / 10^12.                    *)
(* Machine leg: PASS on all three conjuncts; quantified non-match:     *)
(*   gap - reading(k=13) = 7667514119707 / 226611000000000000.         *)
(* ------------------------------------------------------------------ *)

Definition mu_zz_published : Q := (7103205334137 # 1000000000000)%Q.
Definition mu_target_anchor : Q := (710186 # 100000)%Q.
Definition mu_band_gap : Q := (mu_zz_published - mu_target_anchor)%Q.

Definition stmt_readings_band_face : Prop :=
  (bbp_new_bracket_reading_k20 < bbp_new_bracket_reading_k14)%Q
  /\ (bbp_new_bracket_reading_k14 < bbp_new_bracket_reading_k13)%Q
  /\ (bbp_new_bracket_reading_k13 < mu_band_gap)%Q.

(* ------------------------------------------------------------------ *)
(* Anti-coincidence companion face (falsified claim at equal standing, *)
(* machine-certified this seat): identifying reading k=13 with the     *)
(* anchor-table mu-band gap is FALSE.  This kills the tempting         *)
(* "reading equals the remaining gap" coincidence before it propagates *)
(* into the compile wave.                                              *)
(* ------------------------------------------------------------------ *)

Definition stmt_reading_k13_not_gap : Prop :=
  bbp_new_bracket_reading_k13 <> mu_band_gap.

(* ------------------------------------------------------------------ *)
(* Identity template face (idea-level tier per SHARED section 9; never *)
(* consumed as a theorem).  The bracket identity of one family member  *)
(* at the grain the wave package pins: base-16 series, P(k)/D(k)       *)
(* bracket shape, reading c_k.  The bracket bytes (P_k, D_k) live in   *)
(* the ZB80 release register, outside this package (paths-not-contents; *)
(* the wave pack pre_state logs the minemap pointer gap and this seat  *)
(* re-registers it as GAP-[ZT95]-[1]).  Casting a closed identity here *)
(* would fabricate the object of study; the template pins only the     *)
(* pinned grain and is the shape the compile wave completes once the   *)
(* ZB80 bytes are reachable.                                          *)
(* ------------------------------------------------------------------ *)

Section BbpBracketIdentityTemplate.

(* The P(k)/D(k) bracket of one family member, abstracted at the      *)
(* pinned grain (rational function of the summation index).           *)
Variable bracket : nat -> Q.

Definition bbp_base16_weight (j : nat) : Q :=
  (Qpower (1 # 16) (Z.of_nat j))%Q.

Definition bbp_bracket_partial_sum (n : nat) : Q :=
  fold_right (fun j acc => ((bbp_base16_weight j * bracket j) + acc)%Q)
             0%Q (seq 0 n).

(* Convergence form of the identity face: the base-16 bracket series   *)
(* carries reading c_k.  Zero axioms by construction; the closed       *)
(* instances plug in concrete P_k/D_k.                                 *)
Definition bbp_bracket_identity_template (c : Q) : Prop :=
  forall eps : Q, (0 < eps)%Q ->
    exists n : nat, (Qabs (bbp_bracket_partial_sum n - c) < eps)%Q.

End BbpBracketIdentityTemplate.
