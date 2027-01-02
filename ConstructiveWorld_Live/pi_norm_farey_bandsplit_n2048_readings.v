(* Mission. Reading-level statement face of the Farey capture-band analytic
   shape of the predicate prime set P_n at n=2048 (mid-band reading face
   between the wave-2 n=1024 template and the wave-3 n=4096 replication,
   same-form premise-carrier + vm_compute battery): the band decomposition
   P_2048 = union over j=0..25 of the open-closed intervals
   (3n/(3j+2), 2n/(2j+1)], with bandwidth n/((2j+1)(3j+2)) and band count
   floor(sqrt(n/3)) = 26.  Carried in premise-carrier conditional form
   (every premise an explicit statement arrow) plus a vm_compute reading
   battery: exact-Q bandwidth rows 1024, 2048/15, 2048/40, 2048/77;
   band-count row 26; base-window pins at the [1,1024] base window (23
   predicate primes, 60-digit base product); one single-pass low-window
   band-table battery over [1,1366] carrying the 26-slot interval-keyed
   band counts, the per-prime capture multiplicities, the per-prime
   quotient (band-index) assignment and the quotient-capture keying; and a
   64-candidate top-window sample row for band 0 over 3073..3136.  The
   full top-window pass (3073..4096) exceeds this seat's reading budget at
   this predicate's O(p*p) trial-division cost (the seat's full-window
   probe ran >673s wall without completing and was killed) and is left as
   an open machine ticket, not asserted in this file.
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
     library at /tmp/pr1_reverify (byte-identical copy in this sandbox,
     md5 piu_zz_padic_clearing.v 8381cdcaf5f4b757e023a563018b5e61 /
     piu_zz_padic_clearing.vo 610a67ebdb552c677750d7fc33c5e3c2).
   References. piu_zz_padic_clearing.v:365 (zz_in_Pn) and :567 (zz_prodf);
     wave-2 template face pi_norm_farey_band_split_face.v (n=1024) and
     wave-3 readings face pi_norm_farey_bandsplit_n4096_readings.v (n=4096)
     (liberation seat out dirs; byte copies under receipts/reference/);
     blackboard SET-REPO-MAP.md ch.15 LIBRE-1 item 1 (band decomposition,
     n=2048 mid-band replication ticket).
   Constructivity. scan-clean: no Axiom, no postulated proof, no sorry, no
     vm_cast_no_check, no Reals; conditional propositions carry their
     premises as explicit arrows (premise-carrier form); open shapes are
     carried as Prop definitions, never as claimed theorems; every battery
     row closes by vm_compute on computable faces.
   GRADE regime (W5-wave): GRADE: M marks mechanical template arithmetic;
     GRADE: C marks computational witness receipts; this module carries no
     GRADE: T proof.
   Build. rocq compile -Q <sbx> "" pi_norm_farey_bandsplit_n2048_readings.v
     ; rocqchk -o -Q <sbx> "" pi_norm_farey_bandsplit_n2048_readings. *)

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
   n/((2j+1)(3j+2)); the exact-Q rows below pin it at n=2048. ===== *)

Definition zzfb2_in_band (n j p : nat) : bool :=
  andb (Nat.ltb (3 * n) (p * (3 * j + 2)))
       (Nat.leb (p * (2 * j + 1)) (2 * n)).

(* Exact-Q endpoints of band j: lo(n,j) = 3n/(3j+2) (open side) and
   hi(n,j) = 2n/(2j+1) (closed side); denominators are always positive,
   written through Pos.of_succ_nat. *)
Definition zzfb2_qlo (n j : nat) : Q :=
  (Z.of_nat (3 * n)) # (Pos.of_succ_nat (3 * j + 1))%positive.
Definition zzfb2_qhi (n j : nat) : Q :=
  (Z.of_nat (2 * n)) # (Pos.of_succ_nat (2 * j))%positive.
Definition zzfb2_qwidth (n j : nat) : Q :=
  Qminus (zzfb2_qhi n j) (zzfb2_qlo n j).

(* List faces for the reading battery: each band list re-tests the
   predicate, so list equality with the predicate list reads coverage plus
   disjointness (a double capture would duplicate an entry). *)
Definition zzfb2_plist_seg (n lo len : nat) : list nat :=
  List.filter (zz_in_Pn n) (List.seq lo len).
Definition zzfb2_band_list_seg (n j lo len : nat) : list nat :=
  List.filter (fun p => andb (zz_in_Pn n p) (zzfb2_in_band n j p))
              (List.seq lo len).
Definition zzfb2_band_union_seg (n cnt lo len : nat) : list nat :=
  List.fold_right (fun j acc => List.app (zzfb2_band_list_seg n j lo len) acc)
                  (@nil nat) (List.rev (List.seq 0 cnt)).

(* ===== Section 2. Conditional core (premise-carrier form).
   Label: [Pilot · Reading-level].
   With the Euclidean division shape n = p*j + d (so d = n mod p and
   j = n / p by uniqueness of division), band-j membership of p is
   equivalent to the fractional-part window p/2 <= d < 2p/3 - exactly the
   two modular tests carried by zz_in_Pn (piu_zz_padic_clearing.v:365).
   Both directions are proven; no P_n-level claim is frozen beyond this
   two-sided core. ===== *)

Theorem zzfb2_band_window_bicond : forall n j p d : nat,
  n = p * j + d ->
  (zzfb2_in_band n j p = true <-> (p <= 2 * d /\ 3 * d < 2 * p)).
Proof.
  intros n j p d Hn. unfold zzfb2_in_band. rewrite Hn.
  split.
  - intros Hb. apply andb_true_iff in Hb. destruct Hb as [E1 E2].
    apply Nat.ltb_lt in E1. apply Nat.leb_le in E2. split; lia.
  - intros [H1 H2]. apply andb_true_intro. split.
    + apply Nat.ltb_lt. lia.
    + apply Nat.leb_le. lia.
Qed. (* GRADE: M *)

(* Capture half, in quotient form: the zz_in_Pn modular window on the
   remainder places p inside band j = n/p. *)
Theorem zzfb2_capture_core : forall n p : nat,
  2 * (n mod p) >= p -> 3 * (n mod p) < 2 * p ->
  exists j : nat, zzfb2_in_band n j p = true /\ n / p = j.
Proof.
  intros n p H1 H2.
  assert (Hdm := Nat.div_mod_eq n p).
  destruct (zzfb2_band_window_bicond n (n / p) p (n mod p) Hdm) as [_ Hcap].
  exists (n / p). split.
  - apply Hcap. split.
    + exact H1.
    + exact H2.
  - reflexivity.
Qed. (* GRADE: M *)

(* Window half, in remainder form: band-j membership with j = n/p gives
   exactly the two modular tests of zz_in_Pn. *)
Corollary zzfb2_band_window_mod : forall n j p : nat,
  n / p = j ->
  zzfb2_in_band n j p = true ->
  2 * (n mod p) >= p /\ 3 * (n mod p) < 2 * p.
Proof.
  intros n j p Hj Hb.
  assert (Hdm := Nat.div_mod_eq n p).
  rewrite Hj in Hdm.
  destruct (zzfb2_band_window_bicond n j p (n mod p) Hdm) as [Himp _].
  apply Himp in Hb. exact Hb.
Qed. (* GRADE: M *)

(* ===== Section 3. Band-split statement faces (open shapes).
   Label: [Conjecture] for the coverage faces themselves; the n=2048
   instance they describe is machine-read in Section 4 at
   [Pilot · Reading-level].  These are Prop definitions, not theorems:
   freezing them as theorems is out of scope for this seat output. ===== *)

(* Instance face (LIBRE-1 item 1 verbatim shape at n=2048): every
   predicate prime is captured by one of the 26 bands. *)
Definition zzfb2_band_split_stmt_2048 : Prop :=
  forall p : nat, zz_in_Pn 2048 p = true ->
    exists j : nat, j < 26%nat /\ zzfb2_in_band 2048 j p = true.

(* General-n face with the provable-shape band bound j <= floor(sqrt(n/3));
   the strict bound j < floor(sqrt(n/3)) is instance-sensitive (band
   floor(sqrt(n/3)) can be empty only by accident of primality), so the
   general face keeps the non-strict shape. *)
Definition zzfb2_band_split_stmt_gen (n : nat) : Prop :=
  forall p : nat, zz_in_Pn n p = true ->
    exists j : nat, j <= Nat.sqrt (n / 3) /\ zzfb2_in_band n j p = true.

Check zzfb2_band_split_stmt_2048.
Check zzfb2_band_split_stmt_gen.

(* ===== Section 4. vm_compute reading battery.
   Label: [Pilot · Reading-level].  Rows pin readings at n=2048; no claim
   beyond the rows is made. ===== *)

(* Rows B1/B0 (base window [1,1024] pins, zero-deviation recomputation):
   the base product zz_prodf 2048 1024 recomputed from the predicate equals
   the 60-digit base literal, and the recomputed base prime list equals the
   23-entry literal (the wave-2 face pinned the [1,512] window at n=1024
   and the wave-3 face the [1,1024] window at n=4096; the mid-band seat
   pins the [1,1024] window here, where 1024 = 2n/4 = n/2 base fraction
   matching the wave-2 relative shape). *)
Definition zzfb2_lit_Phibase_2048 : Z :=
  873250519002728315372014436165829236471129449249666389111671%Z.

Lemma zzfb2_base_pin : zz_prodf 2048 1024 = zzfb2_lit_Phibase_2048.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Lemma zzfb2_base_list_row :
  zzfb2_plist_seg 2048 1 1024 =
  [131;151;163;193;239;269;271;311;313;367;439;443;449;563;
   569;571;577;769;773;787;797;809;811]%nat.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

(* Rows W0..W3 (exact-Q bandwidth readings, j = 0..3): 1024, 2048/15
   (decimal 136.53 approx), 2048/40 (decimal 51.20), 2048/77
   (decimal 26.60). *)
Lemma zzfb2_width_row_0 : Qeq_bool (zzfb2_qwidth 2048 0) (1024#1)%Q = true.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Lemma zzfb2_width_row_1 : Qeq_bool (zzfb2_qwidth 2048 1) (2048#15)%Q = true.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Lemma zzfb2_width_row_2 : Qeq_bool (zzfb2_qwidth 2048 2) (2048#40)%Q = true.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Lemma zzfb2_width_row_3 : Qeq_bool (zzfb2_qwidth 2048 3) (2048#77)%Q = true.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

(* Row C (band count reading): floor(sqrt(n/3)) = 26 at n=2048, the count
   used by the union index and the instance statement above. *)
Lemma zzfb2_count_row : Nat.sqrt (Nat.div 2048 3) = 26%nat.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

(* Row L (low-window band-table battery, single predicate pass over
   [1,1366] = floor(2n/3)+1, shared through the let-bound plist):
   component 1 - the 26-slot band table recount through the interval face
     zzfb2_in_band on the recomputed predicate list (the counts include the
     empty hole windows 0, 9, 11, 14 and the empty tail 16..25; band 0
     counts only its members below 1366, which are none - its members live
     above 3n/2 = 3072);
   component 2 - per-prime capture multiplicity, pinned all-ones over the
     41 low-window predicate primes (each lies in exactly one of the 26
     bands: this one row carries both coverage and pairwise disjointness
     of the band lists on the low window);
   component 3 - per-prime quotient assignment n/p (the band index of each
     low-window predicate prime, 41 entries, ascending p);
   component 4 - quotient-capture keying: every low-window predicate prime
     passes the interval face at j = n/p. *)
Definition zzfb2_low_reading (n cnt lo len : nat)
  : (list nat * list nat) * (list nat * bool) :=
  let pl := zzfb2_plist_seg n lo len in
  ((List.map (fun j => List.length (List.filter (fun p => zzfb2_in_band n j p) pl))
             (List.seq 0 cnt),
    List.map (fun p => List.length (List.filter (fun j => zzfb2_in_band n j p)
                                                (List.seq 0 cnt))) pl),
   (List.map (fun p => Nat.div n p) pl,
    List.fold_right (fun p acc => andb (zzfb2_in_band n (Nat.div n p) p) acc)
                    true pl)).

Lemma zzfb2_low_reading_row :
  zzfb2_low_reading 2048 26 1 1366 =
  (([0;18;6;4;3;1;2;2;1;0;1;0;1;1;0;1;0;0;0;0;0;0;0;0;0;0]%nat,
    [1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;
     1;1;1;1;1;1;1;1;1;1;1]%nat),
   ([15;13;12;10;8;7;7;6;6;5;4;4;4;3;3;3;3;2;2;2;2;2;2;1;1;1;1;1;1;
     1;1;1;1;1;1;1;1;1;1;1;1]%nat,
    true)).
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

(* Row T0 (top-window sample reading, band 0 over 3073..3136, 64 of the
   1024 candidates): the band-0 list recomputed from the predicate equals
   the predicate list on this sample window.  The full top-window pass
   (3073..4096) is out of this seat's reading budget at this predicate's
   O(p*p) trial-division cost (full-window probe killed at >673s wall
   without completing) and is left as an open machine ticket; the row
   pinned here is a sample, not a full-window reading. *)
Lemma zzfb2_band0_sample_row :
  zzfb2_band_list_seg 2048 0 3073 64 = zzfb2_plist_seg 2048 3073 64.
Proof. vm_compute. reflexivity. Qed. (* GRADE: C *)

Print Assumptions zzfb2_band_window_bicond.
Print Assumptions zzfb2_capture_core.
Print Assumptions zzfb2_band_window_mod.
Print Assumptions zzfb2_base_pin.
Print Assumptions zzfb2_base_list_row.
Print Assumptions zzfb2_width_row_0.
Print Assumptions zzfb2_width_row_1.
Print Assumptions zzfb2_width_row_2.
Print Assumptions zzfb2_width_row_3.
Print Assumptions zzfb2_count_row.
Print Assumptions zzfb2_low_reading_row.
Print Assumptions zzfb2_band0_sample_row.
