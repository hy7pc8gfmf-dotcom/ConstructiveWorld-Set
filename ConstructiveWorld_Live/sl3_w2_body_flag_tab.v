(* ==================================================================== *)
(* Module   : sl3_w2_body_flag_tab                                       *)
(* Mission. The Pascal-row table over the integers: [row n] is the      *)
(*            n-th Pascal row, built by the pad-with-zero entrywise sum *)
(*            of the shifted pair (0 :: row n') and (row n' ++ [0]).    *)
(*            Faces: the row fixpoint, the lookup law on the empty      *)
(*            table, the entrywise sum law of the table addition at an  *)
(*            arbitrary index, and the linear row-length law -- giving  *)
(*            the finite flag tier a carrier whose per-term binomial    *)
(*            cost is a linear table lookup, not a recursive chain.     *)
(* Dependencies. Stdlib QArith, ZArith, Arith, Lia, List; project units *)
(*            S02_CauchyComplete, piu_zz_gauss_pair, piu_zz_kernel_sum, *)
(*            piu_zz_n2c_sigma_assembly, sl3_d3_gf_carrier (tbl,        *)
(*            add_tbl), sl3_d2_flag.                                    *)
(* References. sl3_d3_gf_carrier: the table carrier [tbl := list Z],    *)
(*            its entrywise addition add_tbl and its length law;        *)
(*            sl3_d2_flag: the recursive Pascal binomial the table      *)
(*            replaces.                                                 *)
(* Constructivity. Every statement face is carried by a Set carrier     *)
(*            (tbl := list Z, Z, nat); conclusions are plain equalities *)
(*            over those carriers, hence extractable. sl3_w2_row is a  *)
(*            transparent Fixpoint; sl3_w2_add_tbl_nth and              *)
(*            sl3_w2_row_len close Defined (transparent terms).         *)
(*            sl3_w2_nth_nil closes Qed as a pure Prop equality bridge  *)
(*            over a Set carrier -- this file's only Qed face, as       *)
(*            declared here. Zero axioms, zero admits, zero classical   *)
(*            logic.                                                    *)
(* Build. rocq c -native-compiler no -q -Q <live root> ""               *)
(*            sl3_w2_body_flag_tab.v (this directory as workdir).       *)
(* ==================================================================== *)

From Stdlib Require Import QArith ZArith Arith Lia List.
Import ListNotations.
Require Import S02_CauchyComplete.
Require Import piu_zz_gauss_pair.
Require Import piu_zz_kernel_sum.
Require Import piu_zz_n2c_sigma_assembly.
Require Import sl3_d3_gf_carrier.
Require Import sl3_d2_flag.

(* ------------------------------------------------------------------ *)
(* The Z-domain Pascal row table: row n is the n-th Pascal row, built  *)
(* by the pad-with-zero entrywise sum of the shifted pair              *)
(* (0 :: row n') and (row n' ++ [0]).                                  *)
(* ------------------------------------------------------------------ *)

Fixpoint sl3_w2_row (n : nat) : tbl :=
  match n with
  | O => [1%Z]
  | S n' => add_tbl (0%Z :: sl3_w2_row n') (sl3_w2_row n' ++ [0%Z])
  end.

Lemma sl3_w2_nth_nil : forall k : nat, nth k [] 0 = 0.
Proof. intros [| k]. reflexivity. reflexivity. Qed.

Lemma sl3_w2_add_tbl_nth : forall (f g : tbl) (i : nat),
  nth i (add_tbl f g) 0 = nth i f 0 + nth i g 0.
Proof.
  intros f g i. revert f g.
  induction i as [| i IH]; intros f g.
  - destruct f as [| a f]; destruct g as [| b g]; cbn [add_tbl nth].
    + reflexivity.
    + lia.
    + lia.
    + reflexivity.
  - destruct f as [| a f]; destruct g as [| b g]; cbn [add_tbl nth].
    + reflexivity.
    + lia.
    + lia.
    + apply IH.
Defined.

Lemma sl3_w2_row_len : forall n : nat, (length (sl3_w2_row n) = S n)%nat.
Proof.
  induction n as [| n IH].
  - reflexivity.
  - assert (Hmax : forall f g : tbl,
      (length (add_tbl f g) = Nat.max (length f) (length g))%nat).
    { intros f0. induction f0 as [| a f0 IHf]; intros g0.
      - cbn [add_tbl length]. lia.
      - destruct g0 as [| b g0]; cbn [add_tbl length].
        + lia.
        + rewrite IHf. lia. }
    cbn [sl3_w2_row].
    rewrite (Hmax (0%Z :: sl3_w2_row n) (sl3_w2_row n ++ [0%Z])).
    rewrite app_length.
    cbn [length].
    rewrite IH. lia.
Defined.

(* ------------------------------------------------------------------ *)
(* Assumption audit: each theorem of this unit, one line each.         *)
(* ------------------------------------------------------------------ *)

Print Assumptions sl3_w2_nth_nil.
Print Assumptions sl3_w2_add_tbl_nth.
Print Assumptions sl3_w2_row_len.
