(* ========================================================================= *)
(* Module   : sl3_d3_gf_anchors                                              *)
(* Mission.   Point-anchor verification of the rational generating-function  *)
(*            decomposition identity                                         *)
(*              inject_Z (poleZ n k) =                                       *)
(*                (-1)^(3n - k) * piu_zz_Aj n (3n - k) * 10^(3n + 1 + k)     *)
(*            at concrete head instances n = 1 (k = 3, 2, 1, 0) and          *)
(*            n = 2 (k = 6, 3, 0), where poleZ is the folded pole-numerator  *)
(*            table over Z built by polynomial convolution and piu_zz_Aj is  *)
(*            the Zeilberger-Zudilin multiple-sum rational carrier.          *)
(* Dependencies. Stdlib ZArith, Arith, List, QArith; S01_BaseRing (Id,       *)
(*            id_refl), S02_CauchyComplete (QeqT), piu_zz_kernel_sum         *)
(*            (piu_zz_Aj).                                                   *)
(* References. piu_zz_kernel_sum.v (Zeilberger-Zudilin Lemma 1, eq. (5) for  *)
(*            the rational coefficients piu_zz_Aj); S02_CauchyComplete.v     *)
(*            (decidable Set-valued rational equality QeqT).                 *)
(* Constructivity. All definitions and point-anchor lemmas are transparent   *)
(*            (closed with Defined) and carried in Set via the decidable     *)
(*            rational equality QeqT (Id on bool via Qcompare), with zero    *)
(*            axioms and zero propositional components. vm_compute is        *)
(*            confined strictly to these concrete numeric point anchors.     *)
(* Build.     rocq c -native-compiler no -q -Q <tree root> ""                *)
(*            sl3_d3_gf_anchors.v                                            *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Arith List QArith.
Require Import S01_BaseRing S02_CauchyComplete piu_zz_kernel_sum.
Import ListNotations.
Open Scope Q_scope.

(* ========================================================================= *)
(* Section 1: Polynomial table arithmetic and folded pole-numerator carrier  *)
(* ========================================================================= *)

Fixpoint binomP (n k : nat) {struct n} : nat :=
  match k with
  | O => 1%nat
  | Datatypes.S k' =>
      match n with
      | O => 0%nat
      | Datatypes.S n' => (binomP n' k' + binomP n' (Datatypes.S k'))%nat
      end
  end.

Definition tbl : Set := list Z.

Fixpoint add_tbl (f g : tbl) : tbl :=
  match f, g with
  | [], _ => g
  | _, [] => f
  | a :: f', b :: g' => (a + b)%Z :: add_tbl f' g'
  end.

Fixpoint conv (f g : tbl) : tbl :=
  match f with
  | [] => []
  | a :: f' => add_tbl (map (Z.mul a) g) (0%Z :: conv f' g)
  end.

Fixpoint gf_pow (f : tbl) (k : nat) : tbl :=
  match k with
  | O => [1]%Z
  | Datatypes.S k' => conv f (gf_pow f k')
  end.

Definition ptable (n : nat) : tbl :=
  map (Z.mul 5)
    (conv (gf_pow [5%Z; 1%Z] (2 * n))
          (conv (gf_pow [40%Z; 12%Z; 1%Z] (2 * n))
                (gf_pow [20%Z; 8%Z; 1%Z] (2 * n)))).

Definition kappaZ (n r : nat) : Z :=
  ((if Nat.odd r then -1 else 1) * Z.of_nat (binomP (3 * n + r) r))%Z.

Fixpoint pole_sumR (n k i : nat) : Z :=
  match i with
  | O => (nth k (ptable n) 0%Z * kappaZ n 0 * 10 ^ Z.of_nat k)%Z
  | Datatypes.S i' =>
      (pole_sumR n k i'
      + nth (k - Datatypes.S i') (ptable n) 0%Z * kappaZ n (Datatypes.S i')
        * 10 ^ Z.of_nat (k - Datatypes.S i'))%Z
  end.

Definition poleZ (n k : nat) : Z := pole_sumR n k k.

(* ========================================================================= *)
(* Section 2: Concrete point anchors (n = 1 and n = 2)                       *)
(* ========================================================================= *)

Lemma anchor_n1_0 :
  QeqT (inject_Z (poleZ 1 3))
       (((if Nat.odd 3 then (-1)#1 else (1)#1) * piu_zz_Aj 1 0) * ((10 ^ (3 * 1 + 1 + 3))#1)).
Proof. vm_compute. exact id_refl. Defined.

Lemma anchor_n1_1 :
  QeqT (inject_Z (poleZ 1 2))
       (((if Nat.odd 2 then (-1)#1 else (1)#1) * piu_zz_Aj 1 1) * ((10 ^ (3 * 1 + 1 + 2))#1)).
Proof. vm_compute. exact id_refl. Defined.

Lemma anchor_n1_2 :
  QeqT (inject_Z (poleZ 1 1))
       (((if Nat.odd 1 then (-1)#1 else (1)#1) * piu_zz_Aj 1 2) * ((10 ^ (3 * 1 + 1 + 1))#1)).
Proof. vm_compute. exact id_refl. Defined.

Lemma anchor_n1_3 :
  QeqT (inject_Z (poleZ 1 0))
       (((if Nat.odd 0 then (-1)#1 else (1)#1) * piu_zz_Aj 1 3) * ((10 ^ (3 * 1 + 1 + 0))#1)).
Proof. vm_compute. exact id_refl. Defined.

Lemma anchor_n2_0 :
  QeqT (inject_Z (poleZ 2 6))
       (((if Nat.odd 6 then (-1)#1 else (1)#1) * piu_zz_Aj 2 0) * ((10 ^ (3 * 2 + 1 + 6))#1)).
Proof. vm_compute. exact id_refl. Defined.

Lemma anchor_n2_3 :
  QeqT (inject_Z (poleZ 2 3))
       (((if Nat.odd 3 then (-1)#1 else (1)#1) * piu_zz_Aj 2 3) * ((10 ^ (3 * 2 + 1 + 3))#1)).
Proof. vm_compute. exact id_refl. Defined.

Lemma anchor_n2_6 :
  QeqT (inject_Z (poleZ 2 0))
       (((if Nat.odd 0 then (-1)#1 else (1)#1) * piu_zz_Aj 2 6) * ((10 ^ (3 * 2 + 1 + 0))#1)).
Proof. vm_compute. exact id_refl. Defined.

(* ========================================================================= *)
(* Section 3: Assumption audit                                               *)
(* ========================================================================= *)

Print Assumptions anchor_n1_0.
Print Assumptions anchor_n1_1.
Print Assumptions anchor_n1_2.
Print Assumptions anchor_n1_3.
Print Assumptions anchor_n2_0.
Print Assumptions anchor_n2_3.
Print Assumptions anchor_n2_6.
