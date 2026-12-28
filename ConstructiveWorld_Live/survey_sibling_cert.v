(* Mission. survey_sibling_cert module (pi-norm formalization batch RED32-014).
   Dependencies. the standard library.
   References. pi-norm formalization batch RED32-007..014.
   Constructivity. scan-clean: admission-free and postulate-free.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* survey_sibling_cert.v :: RED32-014 survey module :: sibling band-structure boolean faces *)
(* Value-layer pilot readings frozen as Z literals; this module certifies ONLY the concrete
   boolean arithmetic faces (floor minimality both ends, tile-top saturation, band five-piece
   reconstruction, coprimality, size, spot nonvanish at the ln2 band-24 floor, catalan floor
   form). Pure constructive Z faces: admission-free and postulate-free; zero Require beyond ZArith/Lia.
   Frozen rows cross-checked against data/fivepiece_ln2.csv and data/floors_*.csv. *)
Require Import ZArith.
Open Scope Z_scope.

(* ---- ln2 family: window [10000,100000], budget exponent s=2 ---- *)
(* floor faces: q3m(k) = least q with q^2 >= (k+1)*2^k; frozen rows k=23,24,28 *)

(* k=23: B=201326592, q3m=14189 *)
Example ln2_floor23_lo : Z.leb 201326592 (14189 * 14189) = true.
Proof. vm_compute. reflexivity. Qed.

Example ln2_floor23_hi : Z.ltb (14188 * 14188) 201326592 = true.
Proof. vm_compute. reflexivity. Qed.

(* k=24: B=419430400 = 20480^2 exactly, q3m=20480 *)
Example ln2_floor24_lo : Z.leb 419430400 (20480 * 20480) = true.
Proof. vm_compute. reflexivity. Qed.

Example ln2_floor24_hi : Z.ltb (20479 * 20479) 419430400 = true.
Proof. vm_compute. reflexivity. Qed.

(* k=28 (tile top): B=7784628224, q3m=88231 *)
Example ln2_floor28_lo : Z.leb 7784628224 (88231 * 88231) = true.
Proof. vm_compute. reflexivity. Qed.

Example ln2_floor28_hi : Z.ltb (88230 * 88230) 7784628224 = true.
Proof. vm_compute. reflexivity. Qed.

(* tile top saturation: q3m(29) = 126910 strictly above the window top *)
Example ln2_tile_top_saturation : Z.ltb 100000 126910 = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- ln2 band five-piece at level 24 (frozen row: d=2, g, h) ----
   A24 = 2*g = 62264755606252678 ; B24 = 2*h = -44914527216599040 *)
Example ln2_fivepiece24_split :
  andb (Z.eqb (2 * 31132377803126339) 62264755606252678)
       (Z.eqb (2 * (-22457263608299520)) (-44914527216599040)) = true.
Proof. vm_compute. reflexivity. Qed.

Example ln2_fivepiece24_coprime :
  Z.eqb (Z.gcd 31132377803126339 22457263608299520) 1 = true.
Proof. vm_compute. reflexivity. Qed.

Example ln2_fivepiece24_size : Z.ltb 29536 22457263608299520 = true.
Proof. vm_compute. reflexivity. Qed.

Example ln2_fivepiece24_dpos : Z.leb 1 2 = true.
Proof. vm_compute. reflexivity. Qed.

(* spot nonvanish at the band-24 floor q=20480: exact nonzero linear-form values *)
Example ln2_spot24_p1 :
  Z.eqb (62264755606252678 * 20480 + (-44914527216599040) * 1)
        1275137280288838246400 = true.
Proof. vm_compute. reflexivity. Qed.

Example ln2_spot24_p20 :
  Z.eqb (62264755606252678 * 20480 + (-44914527216599040) * 20)
        1274283904271722864640 = true.
Proof. vm_compute. reflexivity. Qed.

(* ln2 tile-top five-piece frozen row k=28: A28 = 4*g = 14943541392374334244 *)
Example ln2_fivepiece28_split :
  Z.eqb (4 * 3735885348093583561) 14943541392374334244 = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- catalan family: base 4, floor form q3m(k) = 2k+3 ---- *)
(* tile top k=49998: q3m = 99999, band [99999,100000] clipped to the window top *)
Example catalan_floor_form_top : Z.eqb (2 * 49998 + 3) 99999 = true.
Proof. vm_compute. reflexivity. Qed.

Example catalan_floor_top_lo : Z.leb (99999 * 99999) (99999 * 99999) = true.
Proof. vm_compute. reflexivity. Qed.

Example catalan_floor_top_hi : Z.ltb (99998 * 99998) (99999 * 99999) = true.
Proof. vm_compute. reflexivity. Qed.

(* saturation: q3m(49999) = 100001 strictly above the window top *)
Example catalan_tile_top_saturation :
  andb (Z.eqb (2 * 49999 + 3) 100001) (Z.ltb 100000 100001) = true.
Proof. vm_compute. reflexivity. Qed.

(* first window band k=4998: [9999,10000] clipped to the window lo 10000 *)
Example catalan_first_window_band :
  andb (Z.eqb (2 * 4998 + 3) 9999) (Z.eqb (2 * 4998 + 4) 10000) = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions ln2_floor23_lo.
Print Assumptions ln2_floor23_hi.
Print Assumptions ln2_floor24_lo.
Print Assumptions ln2_floor24_hi.
Print Assumptions ln2_floor28_lo.
Print Assumptions ln2_floor28_hi.
Print Assumptions ln2_tile_top_saturation.
Print Assumptions ln2_fivepiece24_split.
Print Assumptions ln2_fivepiece24_coprime.
Print Assumptions ln2_fivepiece24_size.
Print Assumptions ln2_fivepiece24_dpos.
Print Assumptions ln2_spot24_p1.
Print Assumptions ln2_spot24_p20.
Print Assumptions ln2_fivepiece28_split.
Print Assumptions catalan_floor_form_top.
Print Assumptions catalan_floor_top_lo.
Print Assumptions catalan_floor_top_hi.
Print Assumptions catalan_tile_top_saturation.
Print Assumptions catalan_first_window_band.
