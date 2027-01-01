(* ===== Mission. Exact finite-sum zero relations for the Adegoke arctan
   mother form P(1,4,4,(2,0,-1,0)) (Journal of Mathematics Research 2(2)
   2010, Eq. (9) at n = 2) and for its base-lift ray transports onto the
   (1,2^30,60) and (1,2^42,84) target faces with lift exponents 15 and 21.
   The zero relation is the difference elimination face: the lifted finite
   sum minus 4^(r-1) times the mother finite sum over the matched block
   range equals exactly zero. ===== *)
(* ===== Dependencies. Stdlib QArith and ZArith only. ===== *)
(* ===== References. K. Adegoke, A Non-PSLQ Route to BBP-type Formulas,
   Journal of Mathematics Research 2(2):56-64, 2010, Eqs. (6)-(10); the
   base-lift rewrite law at text line 309 (base b, length l rewrites to
   base b^r, length rl); work-stream-101 machine receipt receipt-lit-ray-check.txt. ===== *)
(* ===== Constructivity. Exact rational arithmetic over finite block ranges
   with binary integer carriers; every theorem statement is a boolean
   identity; zero axioms, zero admissions, zero classical imports. This is a
   reading-level algebra artifact about BBP-type series; it makes no claim
   about pi normality. ===== *)
(* ===== Build. coqc -native-compiler no -q -Q <sandbox> "" pi_norm_p1_faceAB_zerorel.v ===== *)
From Stdlib Require Import QArith.QArith.
From Stdlib Require Import ZArith.ZArith.

(* ===== Section 1. Mother form: Eq. (9) at n = 2. ===== *)
(* P(1,4,4,(2,0,-1,0)) = sum_{k>=0} 4^(-k) (2/(4k+1) + 0/(4k+2)
   - 1/(4k+3) + 0/(4k+4)). Entry A_i at 1-indexed position i. *)

(* Entry routing by Nat.eqb: numeral literals stay out of pattern position,
   so the open Q_scope numeral notation cannot capture them. *)
Definition m1A (i : nat) : Z :=
  if Nat.eqb i 1 then 2%Z
  else if Nat.eqb i 2 then 0%Z
  else if Nat.eqb i 3 then (-1)%Z
  else 0%Z.

(* 4^n as a binary positive, by recursion on the small nat exponent n. *)
Fixpoint pos_pow4 (n : nat) : positive :=
  match n with
  | O => 1%positive
  | S n' => Pos.mul 4%positive (pos_pow4 n')
  end.

(* Mother block entry: A_i / (4^k * (4k+i)) as an exact Q value. All
   arithmetic on the denominator rides binary positives, never unary nat. *)
Definition mterm (k i : nat) : Q :=
  Qmake (m1A i)
        (Pos.mul (pos_pow4 k) (Pos.of_succ_nat (4 * k + i - 1))).

(* One mother block k: entries i = 1..4. *)
Definition mblk (k : nat) : Q :=
  Qplus (Qplus (Qplus (mterm k 1) (mterm k 2)) (mterm k 3)) (mterm k 4).

(* Mother finite sum over blocks k = 0..n-1. *)
Fixpoint msum (n : nat) : Q :=
  match n with
  | O => Qmake 0 1
  | S n' => Qplus (mblk n') (msum n')
  end.

(* ===== Section 2. Base-lift rewrite law (text line 309). ===== *)
(* A formula P(1,b,l,A) rewrites to P(1,b^r,rl,A') with
   A'_{l*j+i} = b^(r-1-j) * A_i (j = 0..r-1, i = 1..l), and the values
   satisfy P(1,b^r,rl,A') = b^(r-1) * P(1,b,l,A). The paper's Eq. (10) is
   the r = 2 instance. The zero relation is the difference of the two
   same-value members. *)

(* Lifted block entry for base b = 4, length l = 4:
   (4^(r-1-j) * A_i) / (4^(r*k) * (4*(r*k+j)+i)). *)
Definition lterm (r k j i : nat) : Q :=
  Qmake (Z.mul (Z.pow 4 (Z.of_nat (r - 1 - j))) (m1A i))
        (Pos.mul (pos_pow4 (r * k))
                 (Pos.of_succ_nat (4 * (r * k + j) + i - 1))).

(* Inner sum over entries i = 1..4 of one lifted block. *)
Fixpoint linner (r k j i : nat) : Q :=
  match i with
  | O => Qmake 0 1
  | S i' => Qplus (lterm r k j i) (linner r k j i')
  end.

(* Sum over lifted sub-blocks j = 0..r-1 of one base row. *)
Fixpoint lblocks (r k j : nat) : Q :=
  match j with
  | O => Qmake 0 1
  | S j' => Qplus (linner r k j' 4) (lblocks r k j')
  end.

(* Lifted finite sum over base rows k = 0..n-1. *)
Fixpoint lift_sum (r n : nat) : Q :=
  match n with
  | O => Qmake 0 1
  | S n' => Qplus (lblocks r n' r) (lift_sum r n')
  end.

(* Difference elimination face: lifted sum minus 4^(r-1) times the mother
   sum over the matched r*k block range. *)
Definition rdiff (r k : nat) : Q :=
  Qminus (lift_sum r k)
         (Qmult (Qmake (Z.pow 4 (Z.of_nat (r - 1))) 1) (msum (r * k))).

(* Exact zero check on the difference, by integer cross multiplication. *)
Definition rz (r k : nat) : bool := Qeq_bool (rdiff r k) (Qmake 0 1).

(* ===== Section 3. Zero relation theorems (Qed sealed computational face). ===== *)
(* Mother form zero relation: the r = 2 base-lift instance (Eq. (9) to
   Eq. (10) rewrite), witnesses k = 1..4. *)
Theorem faceAB_mother_zerorel :
  (andb (rz 2 1) (andb (rz 2 2) (andb (rz 2 3) (rz 2 4)))) = true.
Proof. vm_compute. reflexivity. Qed.

(* Face A ray transport: lift exponent 15, faces (1,2^30,60); the three
   witnesses k = 1..3 match the work-stream-101 receipt rows J = 0,1,2. *)
Theorem faceAB_faceA_zerorel :
  (andb (rz 15 1) (andb (rz 15 2) (rz 15 3))) = true.
Proof. vm_compute. reflexivity. Qed.

(* Face B ray transport: lift exponent 21, face (1,2^42,84); witnesses
   k = 1..3. *)
Theorem faceAB_faceB_zerorel :
  (andb (rz 21 1) (andb (rz 21 2) (rz 21 3))) = true.
Proof. vm_compute. reflexivity. Qed.

(* ===== Section 4. Face membership battery (bare Z literals). ===== *)
(* 4^15 = 2^30 = 1073741824 with 4*15 = 60, and 4^21 = 2^42 = 4398046511104
   with 4*21 = 84. *)
Theorem faceAB_faceA_membership :
  (andb (Z.eqb (Z.pow 4 15) 1073741824) (Nat.eqb (4 * 15) 60)) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem faceAB_faceB_membership :
  (andb (Z.eqb (Z.pow 4 21) 4398046511104) (Nat.eqb (4 * 21) 84)) = true.
Proof. vm_compute. reflexivity. Qed.
