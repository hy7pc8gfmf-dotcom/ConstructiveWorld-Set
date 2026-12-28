(* Mission. z2_period_battery module (Zeng-side pi-normality, return batch pi-red32-002).
   Dependencies. the standard library; local modules: z2_period.
   References. pi-normality return packs, batch SETCI-RSI-MINT2-PI-ZENG;
     provenance: return pack pi-red32-002.
   Constructivity. scan-clean: admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Mission.        Numeric battery for z2_period.v (pack pi-red32-002).      *)
(*                 Every fact below is certified by vm_compute over integer  *)
(*                 arithmetic only (Z and nat; no Q, no floats).  Content:   *)
(*                 (1) the least order of 2 mod D for the odd battery        *)
(*                 D in {3,5,7,9,11,13,15,17,19,21,25,27,31,33,35,39,45,63,  *)
(*                 85,99,127,255} (22 odd samples covering the odd factors   *)
(*                 of the BBP term family 8k+j of pn3_bbp_formula.v:191);    *)
(*                 (2) periodb at the computed order is true and periodb at  *)
(*                 the predecessor is false (minimality witness);            *)
(*                 (3) the stream m |-> (2^m * c) mod D is periodic with     *)
(*                 that period over m = 0..16 for c = 1 and c = 7;           *)
(*                 (4) negative controls (designed to fail; all do):         *)
(*                 even moduli 4 and 6 have NO order <= D (the gcd(2,D)=1    *)
(*                 assumption is essential), and wrong periods 2 (mod 7),    *)
(*                 4 (mod 31), 3 (mod 5) all fail the stream check.          *)
(* Honest anchor.  These are numeric checks of the theory module; they do    *)
(*                 not touch normality of pi.                                *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes -q        *)
(*                 -Q D:/ComplexAnalysis/ConstructiveWorld-Set/              *)
(*                 ConstructiveWorld_Live "" -Q . "" z2_period_battery.v     *)
(* ========================================================================= *)

From Stdlib Require Import ZArith List.
Require Import z2_period.
Open Scope Z_scope.
Import ListNotations.

(* Stream periodicity check over m = 0..M (same form as in z2_period). *)
Fixpoint stream_ok (D c p : Z) (M : nat) : bool :=
  match M with
  | 0%nat => Z.eqb ((2 ^ (Z.of_nat 0 + p) * c) mod D) ((2 ^ (Z.of_nat 0) * c) mod D)
  | S m' => andb
              (Z.eqb ((2 ^ (Z.of_nat (S m') + p) * c) mod D) ((2 ^ (Z.of_nat (S m')) * c) mod D))
              (stream_ok D c p m')
  end.

Definition all_true (l : list bool) : bool := forallb (fun b => b) l.

Definition odd_battery : list Z :=
  3::5::7::9::11::13::15::17::19::21::25::27::31::33::35::39::45::63::85::99::127::255::nil.

Definition ord_table : list (Z * nat) :=
  map (fun D => (D, match findleast D (Z.to_nat D) with
                    | Some k => k
                    | None => 0%nat
                    end)) odd_battery.

(* Order table anchors, each certified by vm_compute. *)
Example ord_3 : findleast 3 3 = Some 2%nat. Proof. vm_compute. reflexivity. Qed.
Example ord_5 : findleast 5 5 = Some 4%nat. Proof. vm_compute. reflexivity. Qed.
Example ord_7 : findleast 7 7 = Some 3%nat. Proof. vm_compute. reflexivity. Qed.
Example ord_9 : findleast 9 9 = Some 6%nat. Proof. vm_compute. reflexivity. Qed.
Example ord_11 : findleast 11 11 = Some 10%nat. Proof. vm_compute. reflexivity. Qed.
Example ord_13 : findleast 13 13 = Some 12%nat. Proof. vm_compute. reflexivity. Qed.
Example ord_15 : findleast 15 15 = Some 4%nat. Proof. vm_compute. reflexivity. Qed.
Example ord_17 : findleast 17 17 = Some 8%nat. Proof. vm_compute. reflexivity. Qed.
Example ord_19 : findleast 19 19 = Some 18%nat. Proof. vm_compute. reflexivity. Qed.
Example ord_21 : findleast 21 21 = Some 6%nat. Proof. vm_compute. reflexivity. Qed.
Example ord_25 : findleast 25 25 = Some 20%nat. Proof. vm_compute. reflexivity. Qed.
Example ord_27 : findleast 27 27 = Some 18%nat. Proof. vm_compute. reflexivity. Qed.
Example ord_31 : findleast 31 31 = Some 5%nat. Proof. vm_compute. reflexivity. Qed.
Example ord_33 : findleast 33 33 = Some 10%nat. Proof. vm_compute. reflexivity. Qed.
Example ord_35 : findleast 35 35 = Some 12%nat. Proof. vm_compute. reflexivity. Qed.
Example ord_39 : findleast 39 39 = Some 12%nat. Proof. vm_compute. reflexivity. Qed.
Example ord_45 : findleast 45 45 = Some 12%nat. Proof. vm_compute. reflexivity. Qed.
Example ord_63 : findleast 63 63 = Some 6%nat. Proof. vm_compute. reflexivity. Qed.
Example ord_85 : findleast 85 85 = Some 8%nat. Proof. vm_compute. reflexivity. Qed.
Example ord_99 : findleast 99 99 = Some 30%nat. Proof. vm_compute. reflexivity. Qed.
Example ord_127 : findleast 127 127 = Some 7%nat. Proof. vm_compute. reflexivity. Qed.
Example ord_255 : findleast 255 255 = Some 8%nat. Proof. vm_compute. reflexivity. Qed.

(* Sample minimality anchors: the predecessor exponent is not a period. *)
Example not_period_3_1 : periodb 3 1 = false. Proof. vm_compute. reflexivity. Qed.
Example not_period_7_2 : periodb 7 2 = false. Proof. vm_compute. reflexivity. Qed.
Example not_period_31_4 : periodb 31 4 = false. Proof. vm_compute. reflexivity. Qed.
Example not_period_127_6 : periodb 127 6 = false. Proof. vm_compute. reflexivity. Qed.

(* Sample stream anchors at the computed order. *)
Example stream_7_ord : stream_ok 7 1 3 16 = true. Proof. vm_compute. reflexivity. Qed.
Example stream_127_ord7 : stream_ok 127 7 7 16 = true. Proof. vm_compute. reflexivity. Qed.

(* Negative controls: each is designed to fail, and each does. *)
Example nc_even_4 : findleast 4 4 = None. Proof. vm_compute. reflexivity. Qed.
Example nc_even_6 : findleast 6 6 = None. Proof. vm_compute. reflexivity. Qed.
Example nc_wrong_period_7 : stream_ok 7 1 2 12 = false. Proof. vm_compute. reflexivity. Qed.
Example nc_wrong_period_31 : stream_ok 31 1 4 20 = false. Proof. vm_compute. reflexivity. Qed.
Example nc_wrong_period_5 : stream_ok 5 1 3 16 = false. Proof. vm_compute. reflexivity. Qed.

(* Master battery gate: everything above, in one boolean. *)
Definition battery_ok : bool :=
  all_true
    [all_true (map (fun P => periodb (fst P) (snd P)) ord_table);
     all_true (map (fun P => negb (periodb (fst P) (Nat.pred (snd P)))) ord_table);
     all_true (map (fun P => stream_ok (fst P) 1 (Z.of_nat (snd P)) 16) ord_table);
     all_true (map (fun P => stream_ok (fst P) 7 (Z.of_nat (snd P)) 16) ord_table);
     negb (periodb 4 4);
     negb (periodb 6 6);
     negb (stream_ok 7 1 2 12);
     negb (stream_ok 31 1 4 20);
     negb (stream_ok 5 1 3 16)].

Example battery_ok_true : battery_ok = true. Proof. vm_compute. reflexivity. Qed.
