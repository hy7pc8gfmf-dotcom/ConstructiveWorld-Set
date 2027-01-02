(* Mission. pi_norm_cyclo_table_h2_n10000 module (pi-norm campaign attack
   wave return 回传批, seat cyclo-h2, ticket cyclo-table-h2-n10000-exact):
   the h=2 exact cyclotomic table face at N=10000.  Three exact layers:
   (1) the phase hex-digit table of frac(2*16^n*pi) over slots 0..10000 by
   the certified bite machine (exact rational interval statements, zero
   approximation), reconciled byte-identically against the weyl pilot
   ledger on the 2001-slot prefix family; (2) the exact fresh-kick
   root-of-unity exponent table (2*p(j)) mod (8*D_odd(j)) plus the
   skip-ahead kick spot battery 2^(4*(n-j)-2)*p(j) mod D_odd(j) computed
   by fast modular power and by 16-shift fold, two paths crossing;
   (3) the exact class-sum cyclotomic integer over Z[zeta_8] with its
   exact magnitude pair (R0, R1): |W|^2 = R0 + R1*sqrt(2)/2.  The |W|/N
   numeric readings ride the Python (-I) receipts at reading level.
   Dependencies. the standard library; local: comp_orbit_bind (weyl pilot
     ledger cob_ledger_digits, read-only); pi_norm_cyclo_h2_data (the
     transcribed exact tables).
   References. comp_orbit_bind.v (machine shape, byte-identical restated
     with the harmonic 参数面 h); bbp_qfact.v:58 (D_odd definition,
     byte-identical restatement); campaign report 回传批 sections on
     S_h(N) in Z[zeta_L] and the skip-ahead scaling route.  E-a anchor:
     pi normality unproven; every face here is a wall-front step (bite
     values, kick exponents, class sums); no uniformity or normality
     language anywhere.
   Constructivity. scan-clean: no 公理, no 承认式, no sorry, no
     vm_cast_no_check, no Reals; statements carried as value-layer
     equalities on Z/N (comp_orbit_bind precedent); the three 256-slot
     kernel casts close Qed with the compile cost declared in-body (E6
     precedent); every other theorem ends Defined.
   Build. /Users/zuguangzhao/.rocqwash/bin/coqc -native-compiler no -q
     -Q <src> "" pi_norm_cyclo_table_h2_n10000.v *)
(* ========================================================================= *)
From Stdlib Require Import Bool PArith NArith ZArith List Arith.PeanoNat.
Require Import comp_orbit_bind.
Require Import pi_norm_cyclo_h2_data.

Import ListNotations.
Open Scope Z_scope.

(* ===== Section 1. The BBP bracket and the odd denominator family ======= *)

(* Byte-identical restatement of comp_orbit_bind.v:50-54 (bbp_p, bbp_q)
   and bbp_qfact.v:58 (D_odd).  q(j) = 8 * D_odd(j): the factor 8 collects
   the two even residues 8j+4 = 4(2j+1) and 8j+6 = 2(4j+3). *)
Definition cy2_bbp_p (j : Z) : Z :=
  4*(8*j+4)*(8*j+5)*(8*j+6) - 2*(8*j+1)*(8*j+5)*(8*j+6)
  - (8*j+1)*(8*j+4)*(8*j+6) - (8*j+1)*(8*j+4)*(8*j+5).

Definition cy2_bbp_q (j : Z) : Z := (8*j+1)*(8*j+4)*(8*j+5)*(8*j+6).

Definition cy2_D_odd (n : Z) : Z := (2*n+1)*(4*n+3)*(8*n+1)*(8*n+5).

(* Denominator factorization battery over the whole index range touched
   (heads to j=10000, tails to j=10010): q(j) = 8*D_odd(j) and the bracket
   stays a proper positive fraction 0 < p < q (cob_pbounds shape). *)
Definition cy2_qfact_ok (jmax : nat) : bool :=
  fold_left (fun acc j => acc && ((cy2_bbp_q (Z.of_nat j) =? 8 * cy2_D_odd (Z.of_nat j))
                              && (0 <? cy2_bbp_p (Z.of_nat j))
                              && (cy2_bbp_p (Z.of_nat j) <? cy2_bbp_q (Z.of_nat j))))
            (seq 1%nat jmax%nat) true.

Theorem cy2_qfact_battery_10010 : cy2_qfact_ok 10010%nat = true.
Proof. vm_compute. reflexivity. Defined.

(* ===== Section 2. Fast-power faces (the skip-ahead kernel) ============== *)

(* Binary square-and-multiply modular power: r <- r^2 mod m, acc <- acc*r
   mod m on odd exponent bits.  Fuel S (S (Nat.log2 e)) covers every
   e <= 2^62; the loop exits as soon as the exponent hits zero. *)
Fixpoint cy2_modpow (fuel : nat) (r acc : Z) (e : nat) (m : Z) : Z :=
  match fuel with
  | O => acc
  | S f => if Nat.eqb e 0%nat then acc
           else cy2_modpow f ((r * r) mod m)
                             (if Z.odd (Z.of_nat e) then (acc * r) mod m else acc)
                             (e / 2%nat) m
  end.

Definition cy2_modexp (b e : nat) (m : Z) : Z :=
  cy2_modpow (S (S (Nat.log2 e))) (Z.of_nat b mod m) 1 e m.

(* The incremental 16-shift fold: 16^k mod m by k successive shifts. *)
Fixpoint cy2_shift_mod (k : nat) (m : Z) : Z :=
  match k with
  | O => 1
  | S k' => (cy2_shift_mod k' m * 16) mod m
  end.

(* ===== Section 3. The harmonic bite machine (comp_orbit_bind + h) ======= *)
(* Byte-identical restatement of the certified machine comp_orbit_bind.v
   (cob_head1 :83-84, cob_fold3 :87-92, cob_map2 :95-99, cob_T0 :102,
   cob_tail_scaled :108-111, cob_bite_with :120-126, cob_shots_dn
   :138-149) with one 参数面 added: the harmonic multiplier h.  Slot n
   computes the scaled sum s of frac(x_n + 2/15 + tail corrections); the
   h-phase frac(h * 16^n * pi) is the masked doubling (h*s) mod 16^K with
   the error window doubled to h*(n+12) scaled units (every booked floor
   error is < 1 scaled unit, so the doubled window covers the doubled
   value exactly; the window stays inside one 1/16 bucket, Section 4).  At
   h = 1 the machine reduces literally to cob_shots_dn. *)

Definition cy2_SCALED : Z := 2 ^ 40.
Definition cy2_TWO36 : Z := 2 ^ 36.

Definition cy2_head1 (acc p q r : Z) : Z :=
  acc + Z.land (Z.shiftl (p * r) 40 / q) (cy2_SCALED - 1).

Fixpoint cy2_fold3 (f : Z -> Z -> Z -> Z -> Z) (a : Z)
         (ps qs rs : list Z) : Z :=
  match ps, qs, rs with
  | p :: ps', q :: qs', r :: rs' => cy2_fold3 f (f a p q r) ps' qs' rs'
  | _, _, _ => a
  end.

Fixpoint cy2_map2 (qs rs : list Z) : list Z :=
  match qs, rs with
  | q :: qs', r :: rs' => (Z.shiftl r 4 mod q) :: cy2_map2 qs' rs'
  | _, _ => []
  end.

Definition cy2_T0 : Z := (2 * cy2_SCALED) / 15.

Definition cy2_tail_scaled (n : Z) : Z :=
  fold_left (fun acc m => acc + (cy2_bbp_p (n + Z.of_nat m) * 2 ^ (40 - 4 * Z.of_nat m))
                               / cy2_bbp_q (n + Z.of_nat m))
            (seq 1%nat 10%nat) 0 + 1.

Definition cy2_bite_with (E1 S : Z) : option N :=
  let F := S mod cy2_SCALED in
  let lo := Z.max 0 (F - E1) in
  let hi := Z.min (cy2_SCALED - 1) (F + E1) in
  let dlo := lo / cy2_TWO36 in
  let dhi := hi / cy2_TWO36 in
  if (dlo =? dhi) && (dhi <? 16) then Some (Z.to_N dhi) else None.

Fixpoint cy2_shots_dn (h : Z) (remain cur : nat) (ps qs rs : list Z)
         (acc : list (option N)) : list (option N) :=
  match remain with
  | O => acc
  | S r =>
      let head := cy2_fold3 cy2_head1 0 ps qs rs in
      let s := cy2_T0 + head + cy2_tail_scaled (Z.of_nat cur) in
      let b := cy2_bite_with (h * (Z.of_nat cur + 12)) (h * s) in
      let j := Z.of_nat (S cur) in
      let rs2 := 1 :: cy2_map2 qs rs in
      cy2_shots_dn h r (S cur) (cy2_bbp_p j :: ps) (cy2_bbp_q j :: qs) rs2 (b :: acc)
  end.

(* Prefix-only shot: slots 0..k (the full-range fires ride the Python
   receipts and the 256-slot kernel casts; see the E6 precedent). *)
Definition cy2_shot_upto (h : Z) (k : nat) : list (option N) :=
  rev (cy2_shots_dn h (S k)%nat 0%nat [] [] [] []).

(* ===== Section 4. Kernel theorems ======================================= *)

(* Window fits at h=2 over the whole table: the doubled error window
   2*(10000+12) is far below the bucket width 16^9 = 2^36. *)
Theorem cy2_window_fits_h2 : ((2 * (10000 + 12)) <? 2 ^ 36) = true.
Proof. vm_compute. reflexivity. Defined.

(* T2 kick bind: the transcribed fresh-kick exponent table equals the
   computed face over all j = 1..10000. *)
Theorem cy2_kick_ledger_bind :
  map (fun j => (2 * cy2_bbp_p (Z.of_nat j)) mod (8 * cy2_D_odd (Z.of_nat j)))
      (seq 1%nat 10000%nat) = cy2_kick_ledger.
Proof. vm_compute. reflexivity. Defined.

(* T3 skip-ahead spot battery: two independent kernel paths (binary fast
   power vs 16-shift fold) both reproduce every transcribed spot value. *)
Definition cy2_spot_pow (t : Z * Z * Z) : Z :=
  match t with
  | ((n, jj), _) =>
      (4 * cy2_modexp 16%nat (Z.to_nat (n - jj - 1)) (cy2_D_odd jj) * cy2_bbp_p jj)
        mod (cy2_D_odd jj)
  end.

Definition cy2_spot_shift (t : Z * Z * Z) : Z :=
  match t with
  | ((n, jj), _) =>
      (4 * cy2_shift_mod (Z.to_nat (n - jj - 1)) (cy2_D_odd jj) * cy2_bbp_p jj)
        mod (cy2_D_odd jj)
  end.

Definition cy2_spot_stored (t : Z * Z * Z) : Z := match t with (_, e) => e end.

Theorem cy2_kick_spots_pow :
  map cy2_spot_pow cy2_kick_spots = map cy2_spot_stored cy2_kick_spots.
Proof. vm_compute. reflexivity. Defined.

Theorem cy2_kick_spots_shift :
  map cy2_spot_shift cy2_kick_spots = map cy2_spot_stored cy2_kick_spots.
Proof. vm_compute. reflexivity. Defined.

(* T4/T5/T7: the three 256-slot kernel casts (Qed with declared compile
   cost: the cast re-run in coqchk is the E6-precedent heavy segment). *)
Theorem cy2_h1_bind_cobledger_256 :
  firstn 256%nat (cy2_shot_upto 1 255%nat) = map Some (firstn 256%nat cob_ledger_digits).
Proof. vm_compute. reflexivity. Qed.

Theorem cy2_h1_bind_ledger_256 :
  firstn 256%nat (cy2_shot_upto 1 255%nat) = map Some (firstn 256%nat cy2_h1_ledger).
Proof. vm_compute. reflexivity. Qed.

Theorem cy2_h2_bind_ledger_256 :
  firstn 256%nat (cy2_shot_upto 2 255%nat) = map Some (firstn 256%nat cy2_h2_ledger).
Proof. vm_compute. reflexivity. Qed.

(* T6 the 2001-slot reconciliation subset: the transcribed h=1 table's
   first 2000 entries are byte-identical to the certified weyl pilot
   ledger (cob_ledger_digits carries slots 1..2000; slot 0 of the new
   table has no old-table counterpart, registered in the findings). *)
Theorem cy2_h1_reconcile_2000 :
  firstn 2000%nat cy2_h1_ledger = cob_ledger_digits.
Proof. vm_compute. reflexivity. Defined.

(* T8 transcription checksums (fold acc <- acc*17 + d mod 2^62). *)
Definition cy2_zsum (l : list N) : Z :=
  fold_left (fun acc d => (acc * 17 + Z.of_N d) mod 2 ^ 62) l 0.

Definition cy2_zsumZ (l : list Z) : Z :=
  fold_left (fun acc d => (acc * 17 + d) mod 2 ^ 62) l 0.

Theorem cy2_checksum_h2 : cy2_zsum cy2_h2_ledger = 115006615518611738.
Proof. vm_compute. reflexivity. Defined.

Theorem cy2_checksum_h1 : cy2_zsum cy2_h1_ledger = 1461604848128528839.
Proof. vm_compute. reflexivity. Defined.

Theorem cy2_checksum_kick : cy2_zsumZ cy2_kick_ledger = 454979200202096256.
Proof. vm_compute. reflexivity. Defined.

(* T9 the exact class-sum cyclotomic integer over Z[zeta_8].  The h=2
   phase classes d in 0..15 carry zeta_16^(2d) = zeta_8^d, so the class
   sum W = sum_n zeta_8^(d_n) has the 8-dimensional exact coefficient
   vector a_j = #(d_n = j) + #(d_n = j+8).  PROXY SEMANTICS (E-a): this
   is the exact cyclotomic integer OF THE PINNED CLASSES, a reading-level
   instrument standing in for sum_n e^(2*pi*i*2*x_n); it is not itself a
   statement about the orbit sum's true magnitude.  Exact magnitude pair:
   |W|^2 = R0 + R1*sqrt(2)/2 with (R0, R1) in Z^2. *)
Definition cy2_bump (c : list Z) (d : Z) : list Z :=
  map (fun p => if Z.of_nat (fst p) =? d then snd p + 1 else snd p)
      (combine (seq 0%nat 16%nat) c).

Definition cy2_counts (l : list N) : list Z :=
  fold_left (fun c d => cy2_bump c (Z.of_N d)) l (repeat 0 16%nat).

Fixpoint cy2_zipadd (x y : list Z) : list Z :=
  match x, y with
  | x0 :: x1, y0 :: y1 => (x0 + y0) :: cy2_zipadd x1 y1
  | _, _ => []
  end.

Definition cy2_zeta8_coeffs (c : list Z) : list Z :=
  cy2_zipadd (firstn 8%nat c) (skipn 8%nat c).

Definition cy2_idx (a : list Z) (j k : nat) : Z :=
  (nth j a 0) * (nth (k mod 8)%nat a 0).

Definition cy2_r0 (a : list Z) : Z :=
  fold_left (fun acc j => acc + (nth j a 0) * (nth j a 0) - cy2_idx a j (j + 4)%nat)
            (seq 0%nat 8%nat) 0.

Definition cy2_r1 (a : list Z) : Z :=
  fold_left (fun acc j => acc + cy2_idx a j (j + 1)%nat + cy2_idx a j (j + 7)%nat
                            - cy2_idx a j (j + 3)%nat - cy2_idx a j (j + 5)%nat)
            (seq 0%nat 8%nat) 0.

Theorem cy2_class_counts :
  cy2_counts cy2_h2_ledger = [626%Z; 623%Z; 590%Z; 655%Z; 628%Z; 646%Z; 636%Z; 633%Z; 600%Z; 591%Z; 630%Z; 602%Z; 654%Z; 666%Z; 617%Z; 604%Z].
Proof. vm_compute. reflexivity. Defined.

Theorem cy2_zeta8_face :
  cy2_zeta8_coeffs (cy2_counts cy2_h2_ledger) = [1226%Z; 1214%Z; 1220%Z; 1257%Z; 1282%Z; 1312%Z; 1253%Z; 1237%Z].
Proof. vm_compute. reflexivity. Defined.

Theorem cy2_magnitude_pair :
  (cy2_r0 (cy2_zeta8_coeffs (cy2_counts cy2_h2_ledger)),
   cy2_r1 (cy2_zeta8_coeffs (cy2_counts cy2_h2_ledger)))
  = (14229, 18364).
Proof. vm_compute. reflexivity. Defined.

(* ===== Section 5. Tail audit ============================================ *)

Print Assumptions cy2_qfact_battery_10010.
Print Assumptions cy2_window_fits_h2.
Print Assumptions cy2_kick_ledger_bind.
Print Assumptions cy2_kick_spots_pow.
Print Assumptions cy2_kick_spots_shift.
Print Assumptions cy2_h1_bind_cobledger_256.
Print Assumptions cy2_h1_bind_ledger_256.
Print Assumptions cy2_h2_bind_ledger_256.
Print Assumptions cy2_h1_reconcile_2000.
Print Assumptions cy2_checksum_h2.
Print Assumptions cy2_checksum_h1.
Print Assumptions cy2_checksum_kick.
Print Assumptions cy2_class_counts.
Print Assumptions cy2_zeta8_face.
Print Assumptions cy2_magnitude_pair.
