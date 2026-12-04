(* ========================================================================= *)
(* Module   : abl_ln2_qpoly_gen_fix                                          *)
(* Mission. For the ln 2 q-polynomial denominator family this module gives  *)
(*   a pure boolean divisor test lng_den_ok_bool, proves it true at every   *)
(*   index n, and connects it with the Set certificate qpg_divisor_ok in    *)
(*   both directions; the generic division engine is then driven by the     *)
(*   boolean test, and the quotient remainder pairs agree with the          *)
(*   original engine, in particular at n = 4. The boolean test keeps the    *)
(*   extracted OCaml side free of Obj.magic.                                 *)
(* Dependencies. abl_qpoly_divmod, abl_qpoly_divmod_gen, abl_ln2_numer_int, *)
(*   abl_ln2_qpoly_consume, abl_ln2_qpoly_gen, BeukersLists, S01_BaseRing,  *)
(*   S02_CauchyComplete, S03_QExp, PolyIntegral; Stdlib QArith, Arith,      *)
(*   ZArith, List, Lia, Extraction.                                          *)
(* References. Divisor well-formedness account (positive degree, nonzero    *)
(*   leading coefficient) of abl_qpoly_divmod_gen; denominator family of    *)
(*   abl_ln2_qpoly_consume.                                                  *)
(* Constructivity. All conclusions live in Set; proofs are constructive,    *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.     *)
(* Build. rocq c -native-compiler no -q -Q <vo pool> "" -Q <vo cache> ""    *)
(*   -Q <module dir> "" abl_ln2_qpoly_gen_fix.v                             *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qring QArith.Qfield.
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Lia Extraction.
Require Import S01_BaseRing S02_CauchyComplete S03_QExp PolyIntegral.
Require Import BeukersLists.
Require Import abl_qpoly_divmod abl_qpoly_divmod_gen.
Require Import abl_ln2_numer_int.
Require Import abl_ln2_qpoly_consume.
Require Import abl_ln2_qpoly_gen.

Open Scope Q_scope.

(* Section 1: Set-level boolean divisor test. Boolean form of the two
   conjuncts of qpg_divisor_ok: positive degree on the Nat.ltb side and
   nonzero leading coefficient on the Qeq_bool side. *)

Definition lng_den_ok_bool (n : nat) : bool :=
  andb (Nat.ltb 0 (qpd_deg (lnc_bk_den n)))
       (negb (Qeq_bool (qpd_lead (lnc_bk_den n)) 0)).

(* Section 2: the test is true at every index. The degree account
   lng_den_deg fixes the degree at S n, so the Nat.ltb conjunct reduces to
   true; the single remaining case distinction on Qeq_bool is refuted in
   its true branch by the leading coefficient account lng_lead_den_ne0. *)

Theorem lng_den_ok_bool_total : forall n : nat, Id (lng_den_ok_bool n) true.
Proof.
  intro n. unfold lng_den_ok_bool. rewrite lng_den_deg.
  destruct (Qeq_bool (qpd_lead (lnc_bk_den n)) 0) eqn:Eb.
  - exact (False_rect _ (lng_lead_den_ne0 n (proj1 (Qeq_bool_iff _ _) Eb))).
  - exact id_refl.
Defined.

(* Section 3: bridge between the boolean test and the Set certificate
   qpg_divisor_ok = And qpg_degge1 qpg_leadne0. The two sides are stated
   as one theorem per direction; a single Prop-level iff cannot relate a
   Set-valued certificate to a boolean equation. *)

Theorem lng_den_ok_bool_true_ok : forall n : nat,
  Id (lng_den_ok_bool n) true -> qpg_divisor_ok (lnc_bk_den n).
Proof.
  intros n Hb. unfold qpg_divisor_ok. split.
  - unfold qpg_degge1. rewrite lng_den_deg. exact id_refl.
  - unfold qpg_leadne0.
    destruct (Qeq_bool (qpd_lead (lnc_bk_den n)) 0) eqn:Eb.
    + exact (False_rect _ (lng_lead_den_ne0 n (proj1 (Qeq_bool_iff _ _) Eb))).
    + exact id_refl.
Defined.

(* Completeness direction: the certificate implies the boolean test. The
   boolean test in fact holds for every index, so the implication follows
   from lng_den_ok_bool_total alone. *)

Theorem lng_den_ok_ok_bool : forall n : nat,
  qpg_divisor_ok (lnc_bk_den n) -> Id (lng_den_ok_bool n) true.
Proof. intros n Hok. exact (lng_den_ok_bool_total n). Defined.

(* Section 4: division engine driven by the boolean test. The quotient
   remainder pair selected by projT1 does not depend on the certificate
   term, so the boolean-driven engine and the original engine agree on
   projT1 definitionally, at every index and at n = 4 in particular. *)

Definition lng_div_gen_bool (n : nat)
  : sigT (qpd_divmod_gen_pred (lnc_bk_num n) (lnc_bk_den n)) :=
  qpg_divmod_gen (lnc_bk_num n) (lnc_bk_den n)
    (lng_den_ok_bool_true_ok n (lng_den_ok_bool_total n)).

Lemma lng_div_gen_bool_agree : forall n : nat,
  Id (projT1 (lng_div_gen_bool n)) (projT1 (lng_div_gen n)).
Proof. intro n. exact id_refl. Defined.

Lemma lng_pin_bool_w4 : Id (projT1 (lng_div_gen_bool 4)) lng_w4.
Proof. exact (lng_div_gen_bool_agree 4). Defined.

(* Section 5: extraction face and assumption audit. Both exported objects
   are pure boolean or integer functions, so the extracted OCaml side
   carries no Obj.magic; the witness log records the concrete values. *)

Separate Extraction lng_zneg2 lng_den_ok_bool.

Print Assumptions lng_den_ok_bool.
Print Assumptions lng_den_ok_bool_total.
Print Assumptions lng_den_ok_bool_true_ok.
Print Assumptions lng_den_ok_ok_bool.
Print Assumptions lng_div_gen_bool.
Print Assumptions lng_div_gen_bool_agree.
Print Assumptions lng_pin_bool_w4.
