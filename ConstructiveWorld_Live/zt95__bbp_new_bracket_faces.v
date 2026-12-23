(* ===================================================================== *)
(* zt95__bbp_new_bracket_faces.v - statement face, repair43 wave,         *)
(* prop-face seat p01: Path-A recast of the six judgment faces from the   *)
(* Prop carrier to Set-carried bool predicates (carrier swap only; the    *)
(* pinned facts are untouched).                                           *)
(*                                                                        *)
(* Mission. Carry the three BBP new-bracket family readings (family       *)
(*   indices k = 13, 14, 20) as Set-carried statement faces:              *)
(*   irreducibility of each pinned reading, the exact denominator slot    *)
(*   decomposition, family-index pinning by the slot identity, the        *)
(*   strictly decreasing mu-band reading chain, the anti-coincidence      *)
(*   face for reading k = 13 versus the mu-band gap, and the base-16      *)
(*   bracket identity template at the pinned grain.                       *)
(* Dependencies. From Coq Require Import ZArith, List, QArith, Arith;     *)
(*   plus Stdlib QArith.Qabs for Qabs (9.3 keeps Qabs in its own          *)
(*   module); no sibling module requires.                                 *)
(* Constructivity. Set-carried statements only: bool predicates via       *)
(*   Qeq_bool, Qle_bool with negb for strict order (9.3 QArith has no     *)
(*   Qlt_bool), Z.eqb for integer slot identities, and a sig-carried      *)
(*   witness template for the convergence face; zero axioms, zero         *)
(*   assumptions, zero incomplete proofs.                                 *)
(* Build. coqc -Q ConstructiveWorld_Live "" zt95__bbp_new_bracket_faces.v *)
(*   under the thermal guard (temp limit 96, 2 cores).                    *)
(* References. repair-triage.json row zt95__bbp_new_bracket_faces         *)
(*   (class prop-face, gate6 ch1 = 6); prior batch SHARED-zt95 shared     *)
(*   brief section 0 anchor table; GAP-[ZT-95]-[1] re-registered for the  *)
(*   identity-template tier.                                              *)
(* ===================================================================== *)

From Coq Require Import ZArith.
From Coq Require Import List.
From Coq Require Import QArith.
From Coq Require Import Arith.
From Stdlib Require Import QArith.Qabs.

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
(* Carrier: bool conjunction; equality decisions via Qeq_bool /        *)
(* Z.eqb; the conjunction rides andb, not the Prop pair.               *)
(* ------------------------------------------------------------------ *)

Definition stmt_bbp_new_bracket_k13 : bool :=
  andb (Qeq_bool (Qred bbp_new_bracket_reading_k13) bbp_new_bracket_reading_k13)
       (andb (Qeq_bool bbp_new_bracket_reading_k13 (1486 # 1133055)%Q)
             (andb (Z.eqb 1133055%Z (3 ^ 3 * 5 * 7 * 11 * 109)%Z)
                   (andb (Z.eqb 109%Z (8 * 13 + 5)%Z)
                         (Z.eqb 1486%Z (2 * 743)%Z)))).

(* ------------------------------------------------------------------ *)
(* Statement face 2 of 3 (k = 14).                                     *)
(* Content: irreducibility, slot decomposition, family index pinned    *)
(* by the slot 113 = 8*14+1.                                           *)
(* Machine leg: PASS (irreducible, gcd 1, slot product 22621131).      *)
(* Carrier: bool conjunction, same decision forms as face 1.           *)
(* ------------------------------------------------------------------ *)

Definition stmt_bbp_new_bracket_k14 : bool :=
  andb (Qeq_bool (Qred bbp_new_bracket_reading_k14) bbp_new_bracket_reading_k14)
       (andb (Qeq_bool bbp_new_bracket_reading_k14 (25681 # 22621131)%Q)
             (andb (Z.eqb 22621131%Z (3 ^ 2 * 13 * 29 * 59 * 113)%Z)
                   (andb (Z.eqb 113%Z (8 * 14 + 1)%Z)
                         (Z.eqb 25681%Z (61 * 421)%Z)))).

(* ------------------------------------------------------------------ *)
(* Statement face 3 of 3 (k = 20).                                     *)
(* Content: irreducibility, slot decomposition, family index pinned    *)
(* by the slot 161 = 8*20+1 = 7*23 (both 7 and 23 divide the           *)
(* denominator, so the j = 20 slot divisor is present as a product).   *)
(* Machine leg: PASS (irreducible, gcd 1, slot product 90400695).      *)
(* Carrier: bool conjunction, same decision forms as face 1.           *)
(* ------------------------------------------------------------------ *)

Definition stmt_bbp_new_bracket_k20 : bool :=
  andb (Qeq_bool (Qred bbp_new_bracket_reading_k20) bbp_new_bracket_reading_k20)
       (andb (Qeq_bool bbp_new_bracket_reading_k20 (51067 # 90400695)%Q)
             (andb (Z.eqb 90400695%Z (3 * 5 * 7 * 11 * 23 * 41 * 83)%Z)
                   (andb (Z.eqb 161%Z (8 * 20 + 1)%Z)
                         (andb (Z.eqb 161%Z (7 * 23)%Z)
                               (Z.eqb 51067%Z (223 * 229)%Z))))).

(* ------------------------------------------------------------------ *)
(* Auxiliary band face (machine-certified this seat, exact rationals). *)
(* The three readings are strictly decreasing, and each of them lies   *)
(* strictly below the anchor-table mu-band gap                         *)
(*   7.103205334137 - 7.10186 = 1345334137 / 10^12.                    *)
(* Machine leg: PASS on all three conjuncts; quantified non-match:     *)
(*   gap - reading(k=13) = 7667514119707 / 226611000000000000.         *)
(* Carrier: bool conjunction; strict order decided as negb of the      *)
(* reversed Qle_bool (9.3 QArith ships no Qlt_bool).                   *)
(* ------------------------------------------------------------------ *)

Definition mu_zz_published : Q := (7103205334137 # 1000000000000)%Q.
Definition mu_target_anchor : Q := (710186 # 100000)%Q.
Definition mu_band_gap : Q := (mu_zz_published - mu_target_anchor)%Q.

Definition stmt_readings_band_face : bool :=
  andb (negb (Qle_bool bbp_new_bracket_reading_k14 bbp_new_bracket_reading_k20))
       (andb (negb (Qle_bool bbp_new_bracket_reading_k13 bbp_new_bracket_reading_k14))
             (negb (Qle_bool mu_band_gap bbp_new_bracket_reading_k13))).

(* ------------------------------------------------------------------ *)
(* Anti-coincidence companion face (falsified claim at equal standing, *)
(* machine-certified this seat): identifying reading k=13 with the     *)
(* anchor-table mu-band gap is FALSE.  This kills the tempting         *)
(* "reading equals the remaining gap" coincidence before it propagates *)
(* into the compile wave.                                              *)
(* Carrier: negb of the Qeq_bool decision, so the disequality is a     *)
(* computable bool, not a Prop-level inequality.                       *)
(* ------------------------------------------------------------------ *)

Definition stmt_reading_k13_not_gap : bool :=
  negb (Qeq_bool bbp_new_bracket_reading_k13 mu_band_gap).

(* ------------------------------------------------------------------ *)
(* Identity template face (idea-level tier per SHARED section 9; never *)
(* consumed as a theorem).  The bracket identity of one family member  *)
(* at the grain the wave package pins: base-16 series, P(k)/D(k)       *)
(* bracket shape, reading c_k.  The bracket bytes (P_k, D_k) live in   *)
(* the ZB80 release register, outside this package (paths-not-contents; *)
(* the wave pack pre_state logs the minemap pointer gap and this seat  *)
(* re-registers it as GAP-[ZT-95]-[1]).  Casting a closed identity here *)
(* would fabricate the object of study; the template pins only the     *)
(* pinned grain and is the shape the compile wave completes once the   *)
(* ZB80 bytes are reachable.                                           *)
(* Carrier: sig-carried witness template in Set - the convergence face *)
(* asks for a computable modulus-to-index witness function instead of  *)
(* an unextractable existential.                                       *)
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
Definition bbp_bracket_identity_template (c : Q) : Set :=
  forall eps : Q,
    negb (Qle_bool eps (0 # 1)%Q) = true ->
    {n : nat | negb (Qle_bool eps (Qabs (bbp_bracket_partial_sum n - c)%Q)) = true}.

End BbpBracketIdentityTemplate.
