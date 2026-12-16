(* Mission. Zero-axiom closure leaf.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith QArith List.

Require Export leaf_constants.


(* ---------------- block C: ln-kit literals and bridges ---------------- *)
Definition Katanh : N := (8 : N).
Definition K2 : N := (40 : N).
Definition cp89_data_K8nat : nat := N.to_nat Katanh.

(* positive ln2 series: K=40 partial sum, geometric tail 1/(41*2^40)   *)
(* computed in-coq by the kernel, so no emitter constant is involved.  *)
Definition cp89_data_ln2_S40 : Q := (1017993251683865178040715701 # 1468653815862788621126860800)%Q.
Fixpoint cp89_data_ln2_series (k : nat) : Q :=
  match k with
  | O => cp89_data_Q0
  | S k1 =>
      Qplus (cp89_data_QN (1 : N)
                          (N.mul (N.of_nat (S k1)) (N.pow (2 : N) (N.of_nat (S k1)))))
            (cp89_data_ln2_series k1)
  end.
Lemma cp89_data_ln2_S40_series :
  Qeq_bool (Qred (cp89_data_ln2_series (N.to_nat K2))) (Qred cp89_data_ln2_S40) = true.
Proof. vm_compute. reflexivity. Qed.
Definition cp89_data_ln2_geo_tail : Q :=
  Qmake (1 : Z) (cp89_data_Npos (N.mul (41 : N) (N.pow (2 : N) (40 : N)))).
Definition cp89_data_ln2_hi : Q := Qplus cp89_data_ln2_S40 cp89_data_ln2_geo_tail.

Definition cp89_data_S8 : Q := (148969 # 215040)%Q.
Lemma cp89_data_ln2_S8_series :
  Qeq_bool (Qred (cp89_data_ln2_series (N.to_nat (8 : N)))) (Qred cp89_data_S8) = true.
Proof. vm_compute. reflexivity. Qed.
Definition cp89_data_9_13 : Q := (9 # 13)%Q.
(* exact-Q margin arithmetic behind S8 > 9/13: 13*num = 9*den + 1237. *)
Lemma cp89_data_S8_margin :
  N.eqb (N.mul (13 : N) (148969 : N))
        (N.add (N.mul (9 : N) (215040 : N)) (1237 : N)) = true.
Proof. vm_compute. reflexivity. Qed.

Definition cp89_data_L123400 : Q := (123 # 400)%Q.

(* ln(34/25) certificate: K=4 atanh partial sum at t = 9/59 plus the     *)
(* geometric tail 2*t^9/(9*(1-t^2)); the literal is derived from its     *)
(* series in-coq below, so no trust in the emitter is needed.            *)
Definition cp89_data_t3425 : Q := (9 # 59)%Q.
Definition L3425_cert : Q := (9106144830879687 # 29614952669346100)%Q.
Definition cp89_data_L3425_series : Q :=
  Qplus (cp89_data_atanh_part cp89_data_t3425 (0 : nat) (4 : nat))
        (Qmult (cp89_data_Qpow cp89_data_t3425 (9 : nat))
               (Qmake (Z.of_N (N.mul (2 : N) (N.mul (59 : N) (59 : N))))
                      (cp89_data_Npos (N.mul (9 : N)
                        (N.sub (N.mul (59 : N) (59 : N)) (N.mul (9 : N) (9 : N))))))).
Lemma cp89_data_L3425_series_eq :
  Qeq_bool (Qred cp89_data_L3425_series) (Qred L3425_cert) = true.
Proof. vm_compute. reflexivity. Qed.

(* h1208 exact-Q certificate and its margin literal. *)
Definition S1208_hi : Q :=
  Qplus (Qplus ((49153 # 1000)%Q) ((13419 # 1000)%Q)) ((47494 # 10000)%Q).
Lemma h1208_cert :
  Qle_bool (Qred (Qplus (Qmult cp89_data_cP S1208_hi)
                        (Qmult ((1208 # 1)%Q) L3425_cert)))
           (Qred (Qmult ((19 # 52)%Q) ((1208 # 1)%Q))) = true.
Proof. vm_compute. reflexivity. Qed.
Definition cp89_data_h1208_margin : Q := (158116555198934106737429 # 19249719235074965000000000)%Q.
Lemma cp89_data_h1208_margin_eq :
  Qeq_bool (Qred (Qminus (Qmult ((19 # 52)%Q) ((1208 # 1)%Q))
                         (Qplus (Qmult cp89_data_cP S1208_hi)
                                (Qmult ((1208 # 1)%Q) L3425_cert))))
           (Qred cp89_data_h1208_margin) = true.
Proof. vm_compute. reflexivity. Qed.

(* integer power certificates behind the root bounds at 2416. *)
Lemma cp89_data_sqrt2416_ub :
  N.ltb (N.mul (2416 : N) (N.pow (10 : N) (6 : N))) (N.pow (49153 : N) (2 : N)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cp89_data_cbrt2416_ub :
  N.ltb (N.mul (2416 : N) (N.pow (10 : N) (9 : N))) (N.pow (13419 : N) (3 : N)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cp89_data_fifth2416_ub :
  N.ltb (N.mul (2416 : N) (N.pow (10 : N) (20 : N))) (N.pow (47494 : N) (5 : N)) = true.
Proof. vm_compute. reflexivity. Qed.



Print Assumptions h1208_cert.

