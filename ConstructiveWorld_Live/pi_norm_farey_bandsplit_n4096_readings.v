(* Mission. Reading-level statement face of the Farey capture-band analytic
   shape of the predicate prime set P_n at n=4096 (wave-3 replication of the
   wave-2 n=1024 face): the band decomposition P_4096 = union over j=0..35
   of the open-closed intervals (3n/(3j+2), 2n/(2j+1)], with bandwidth
   n/((2j+1)(3j+2)) and band count floor(sqrt(n/3)) = 36.  Carried in
   premise-carrier conditional form (every premise an explicit statement
   arrow) plus a vm_compute reading battery: exact-Q bandwidth rows 2048,
   4096/15, 4096/40, 4096/77; band-count row 36; base-window pins at the
   [1,1024] base window (21 predicate primes, 57-digit base product); one
   single-pass low-window band-table battery over [1,2731] carrying the
   36-slot interval-keyed band counts, the per-prime capture multiplicities,
   the per-prime quotient (band-index) assignment and the quotient-capture
   keying; and a 64-candidate top-window sample row for band 0 over
   6145..6208.  The full top-window pass (6145..8192) exceeds this seat's
   reading budget at this predicate's O(p*p) trial-division cost and is
   left as an open machine ticket, not asserted in this file.
   Liberation protocol: out-of-chain seat output, separate accounting from
   the receipt layer; open shapes stay open.
   Label regime (LIBRE-1 four-label regime, annotated per section):
   [Pilot · Reading-level] -> Sections 1, 2, 4 (readings and machine-pinned
   rows); [Conjecture] -> Section 3 statement faces (open, not proven here);
   [Program] and [Intuition] -> not used in this file.
   Zero normality language (E-a anchor).  Zero claim inflation: this file
   pins reading rows only and freezes no open conclusion as a theorem.
   Dependencies. Stdlib QArith/ZArith/Arith/Bool/List/Lia;
     piu_zz_padic_clearing (zz_in_Pn, zz_prodf), loaded from the closure
     library at /tmp/pr1_reverify.
   References. piu_zz_padic_clearing.v:365 (zz_in_Pn) and :567 (zz_prodf);
     wave-2 template face pi_norm_farey_band_split_face.v (n=1024, liberation
     seat out dir); blackboard SET-REPO-MAP.md ch.15 LIBRE-1 item 1 (band
     decomposition, n=4096 replication ticket) and item 9 (machine
     computation half-seat time); LIBRE-W2.md items 3-5 (base window
     semantics, band-table recomputation, exact-Q bandwidth rows).
   Constructivity. scan-clean: no Axiom, no postulated proof, no sorry, no
     vm_cast_no_check, no Reals; conditional propositions carry their
     premises as explicit arrows (premise-carrier form); open shapes are
     carried as Prop definitions, never as claimed theorems; every battery
     row closes by vm_compute on computable faces.
   Build. rocq compile -Q /tmp/pr1_reverify "" pi_norm_farey_bandsplit_n4096_readings.v
     ; rocqchk -o -Q /tmp/pr1_reverify "" pi_norm_farey_bandsplit_n4096_readings. *)

From Stdlib Require Import QArith ZArith Arith Bool List Lia.
Require Import piu_zz_padic_clearing.
Import ListNotations.

(* ZArith leaves Z_scope open on import; the nat arithmetic of the band
   faces below is read in nat_scope (Q literals carry %Q explicitly). *)
Open Scope nat_scope.

(* ===== Section 1. Band interval faces (nat arithmetic and exact Q).
   Label: [Pilot · Reading-level].
   Band j (zero-based) is the integer interval (3n/(3j+2), 2n/(2j+1)]:
   membership of p in integer arithmetic is  3*n < p*(3*j+2)  and
   p*(2*j+1) <= 2*n.  The open-boundary bandwidth is exactly
   n/((2j+1)(3j+2)); the exact-Q rows below pin it at n=4096. ===== *)

Definition zzfb4_in_band (n j p : nat) : bool :=
  andb (Nat.ltb (3 * n) (p * (3 * j + 2)))
       (Nat.leb (p * (2 * j + 1)) (2 * n)).

(* Exact-Q endpoints of band j: lo(n,j) = 3n/(3j+2) (open side) and
   hi(n,j) = 2n/(2j+1) (closed side); denominators are always positive,
   written through Pos.of_succ_nat. *)
Definition zzfb4_qlo (n j : nat) : Q :=
  (Z.of_nat (3 * n)) # (Pos.of_succ_nat (3 * j + 1))%positive.
Definition zzfb4_qhi (n j : nat) : Q :=
  (Z.of_nat (2 * n)) # (Pos.of_succ_nat (2 * j))%positive.
Definition zzfb4_qwidth (n j : nat) : Q :=
  Qminus (zzfb4_qhi n j) (zzfb4_qlo n j).

(* List faces for the reading battery: each band list re-tests the
   predicate, so list equality with the predicate list reads coverage plus
   disjointness (a double capture would duplicate an entry). *)
Definition zzfb4_plist_seg (n lo len : nat) : list nat :=
  List.filter (zz_in_Pn n) (List.seq lo len).
Definition zzfb4_band_list_seg (n j lo len : nat) : list nat :=
  List.filter (fun p => andb (zz_in_Pn n p) (zzfb4_in_band n j p))
              (List.seq lo len).
Definition zzfb4_band_union_seg (n cnt lo len : nat) : list nat :=
  List.fold_right (fun j acc => List.app (zzfb4_band_list_seg n j lo len) acc)
                  (@nil nat) (List.rev (List.seq 0 cnt)).

(* ===== Section 2. Conditional core (premise-carrier form).
   Label: [Pilot · Reading-level].
   With the Euclidean division shape n = p*j + d (so d = n mod p and
   j = n / p by uniqueness of division), band-j membership of p is
   equivalent to the fractional-part window p/2 <= d < 2p/3 - exactly the
   two modular tests carried by zz_in_Pn (piu_zz_padic_clearing.v:365).
   Both directions are proven; no P_n-level claim is frozen beyond this
   two-sided core. ===== *)

Theorem zzfb4_band_window_bicond : forall n j p d : nat,
  n = p * j + d ->
  (zzfb4_in_band n j p = true <-> (p <= 2 * d /\ 3 * d < 2 * p)).
Proof.
  intros n j p d Hn. unfold zzfb4_in_band. rewrite Hn.
  split.
  - intros Hb. apply andb_true_iff in Hb. destruct Hb as [E1 E2].
    apply Nat.ltb_lt in E1. apply Nat.leb_le in E2. split; lia.
  - intros [H1 H2]. apply andb_true_intro. split.
    + apply Nat.ltb_lt. lia.
    + apply Nat.leb_le. lia.
Qed.

(* Capture half, in quotient form: the zz_in_Pn modular window on the
   remainder places p inside band j = n/p. *)
Theorem zzfb4_capture_core : forall n p : nat,
  2 * (n mod p) >= p -> 3 * (n mod p) < 2 * p ->
  exists j : nat, zzfb4_in_band n j p = true /\ n / p = j.
Proof.
  intros n p H1 H2.
  assert (Hdm := Nat.div_mod_eq n p).
  destruct (zzfb4_band_window_bicond n (n / p) p (n mod p) Hdm) as [_ Hcap].
  exists (n / p). split.
  - apply Hcap. split.
    + exact H1.
    + exact H2.
  - reflexivity.
Qed.

(* Window half, in remainder form: band-j membership with j = n/p gives
   exactly the two modular tests of zz_in_Pn. *)
Corollary zzfb4_band_window_mod : forall n j p : nat,
  n / p = j ->
  zzfb4_in_band n j p = true ->
  2 * (n mod p) >= p /\ 3 * (n mod p) < 2 * p.
Proof.
  intros n j p Hj Hb.
  assert (Hdm := Nat.div_mod_eq n p).
  rewrite Hj in Hdm.
  destruct (zzfb4_band_window_bicond n j p (n mod p) Hdm) as [Himp _].
  apply Himp in Hb. exact Hb.
Qed.

(* ===== Section 3. Band-split statement faces (open shapes).
   Label: [Conjecture] for the coverage faces themselves; the n=4096
   instance they describe is machine-read in Section 4 at
   [Pilot · Reading-level].  These are Prop definitions, not theorems:
   freezing them as theorems is out of scope for this seat output. ===== *)

(* Instance face (LIBRE-1 item 1 verbatim shape at n=4096): every
   predicate prime is captured by one of the 36 bands. *)
Definition zzfb4_band_split_stmt_4096 : Prop :=
  forall p : nat, zz_in_Pn 4096 p = true ->
    exists j : nat, j < 36%nat /\ zzfb4_in_band 4096 j p = true.

(* General-n face with the provable-shape band bound j <= floor(sqrt(n/3));
   the strict bound j < floor(sqrt(n/3)) is instance-sensitive (band
   floor(sqrt(n/3)) can be empty only by accident of primality), so the
   general face keeps the non-strict shape. *)
Definition zzfb4_band_split_stmt_gen (n : nat) : Prop :=
  forall p : nat, zz_in_Pn n p = true ->
    exists j : nat, j <= Nat.sqrt (n / 3) /\ zzfb4_in_band n j p = true.

Check zzfb4_band_split_stmt_4096.
Check zzfb4_band_split_stmt_gen.

(* ===== Section 4. vm_compute reading battery.
   Label: [Pilot · Reading-level].  Rows pin readings at n=4096; no claim
   beyond the rows is made. ===== *)

(* Rows B1/B0 (base window [1,1024] pins, zero-deviation recomputation):
   the base product zz_prodf 4096 1024 recomputed from the predicate equals
   the 57-digit base literal, and the recomputed base prime list equals the
   21-entry literal (the wave-2 face pinned the [1,512] window at n=1024;
   the wave-3 replication ticket pins the [1,1024] window here). *)
Definition zzfb4_lit_Phibase_4096 : Z :=
  111100352489094774075877105574525776448590455376105418137%Z.

Lemma zzfb4_base_pin : zz_prodf 4096 1024 = zzfb4_lit_Phibase_4096.
Proof. vm_compute. reflexivity. Qed.

Lemma zzfb4_base_list_row :
  zzfb4_plist_seg 4096 1 1024 =
  [167;181;199;233;263;281;353;389;431;479;541;617;619;727;733;739;743;
   881;883;887;907]%nat.
Proof. vm_compute. reflexivity. Qed.

(* Rows W0..W3 (exact-Q bandwidth readings, j = 0..3): 2048, 4096/15
   (decimal 273.07 approx), 4096/40 (decimal 102.40), 4096/77
   (decimal 53.19). *)
Lemma zzfb4_width_row_0 : Qeq_bool (zzfb4_qwidth 4096 0) (2048#1)%Q = true.
Proof. vm_compute. reflexivity. Qed.

Lemma zzfb4_width_row_1 : Qeq_bool (zzfb4_qwidth 4096 1) (4096#15)%Q = true.
Proof. vm_compute. reflexivity. Qed.

Lemma zzfb4_width_row_2 : Qeq_bool (zzfb4_qwidth 4096 2) (4096#40)%Q = true.
Proof. vm_compute. reflexivity. Qed.

Lemma zzfb4_width_row_3 : Qeq_bool (zzfb4_qwidth 4096 3) (4096#77)%Q = true.
Proof. vm_compute. reflexivity. Qed.

(* Row C (band count reading): floor(sqrt(n/3)) = 36 at n=4096, the count
   used by the union index and the instance statement above. *)
Lemma zzfb4_count_row : Nat.sqrt (Nat.div 4096 3) = 36%nat.
Proof. vm_compute. reflexivity. Qed.

(* Row L (low-window band-table battery, single predicate pass over
   [1,2731], shared through the let-bound plist):
   component 1 - the 36-slot band table recount through the interval face
     zzfb4_in_band on the recomputed predicate list (the counts include the
     empty hole windows 12, 13, 16, 18, 19, 21, 23 and the empty tail
     25..35; band 0 counts only its members below 2731, which are none);
   component 2 - per-prime capture multiplicity, pinned all-ones (each
     low-window predicate prime lies in exactly one of the 36 bands: this
     one row carries both coverage and pairwise disjointness of the band
     lists);
   component 3 - per-prime quotient assignment n/p (the band index of each
     low-window predicate prime, 78 entries, ascending p);
   component 4 - quotient-capture keying: every low-window predicate prime
     passes the interval face at j = n/p. *)
Definition zzfb4_low_reading (n cnt lo len : nat)
  : (list nat * list nat) * (list nat * bool) :=
  let pl := zzfb4_plist_seg n lo len in
  ((List.map (fun j => List.length (List.filter (fun p => zzfb4_in_band n j p) pl))
             (List.seq 0 cnt),
    List.map (fun p => List.length (List.filter (fun j => zzfb4_in_band n j p)
                                                (List.seq 0 cnt))) pl),
   (List.map (fun p => Nat.div n p) pl,
    List.fold_right (fun p acc => andb (zzfb4_in_band n (Nat.div n p) p) acc)
                    true pl)).

Lemma zzfb4_low_reading_row :
  zzfb4_low_reading 4096 36 1 2731 =
  (([0;35;17;5;4;4;2;1;1;1;1;1;0;0;1;1;0;1;0;0;1;0;1;0;1;0;0;0;0;0;0;0;0;0;0;0]%nat,
    [1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1]%nat),
   ([24;22;20;17;15;14;11;10;9;8;7;6;6;5;5;5;5;4;4;4;4;3;3;3;3;3;2;2;2;2;2;2;2;2;2;2;2;2;2;2;2;2;2;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1]%nat,
    true)).
Proof. vm_compute. reflexivity. Qed.

(* Row T0 (top-window sample reading, band 0 over 6145..6208, 64 of the
   2048 candidates): the band-0 list recomputed from the predicate equals
   the predicate list on this sample window.  The full top-window pass
   (6145..8192) is out of this seat's reading budget at this predicate's
   O(p*p) trial-division cost and is left as an open machine ticket; the
   row pinned here is a sample, not a full-window reading. *)
Lemma zzfb4_band0_sample_row :
  zzfb4_band_list_seg 4096 0 6145 64 = zzfb4_plist_seg 4096 6145 64.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions zzfb4_band_window_bicond.
Print Assumptions zzfb4_capture_core.
Print Assumptions zzfb4_band_window_mod.
Print Assumptions zzfb4_base_pin.
Print Assumptions zzfb4_base_list_row.
Print Assumptions zzfb4_width_row_0.
Print Assumptions zzfb4_width_row_1.
Print Assumptions zzfb4_width_row_2.
Print Assumptions zzfb4_width_row_3.
Print Assumptions zzfb4_count_row.
Print Assumptions zzfb4_low_reading_row.
Print Assumptions zzfb4_band0_sample_row.
