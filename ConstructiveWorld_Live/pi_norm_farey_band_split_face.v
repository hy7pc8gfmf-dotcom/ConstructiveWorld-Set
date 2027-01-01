(* Mission. Reading-level statement face of the Farey capture-band analytic
   shape of the predicate prime set P_n at n=1024: the band decomposition
   P_1024 = union over j=0..17 of the open-closed intervals
   (3n/(3j+2), 2n/(2j+1)], with bandwidth n/((2j+1)(3j+2)) and band count
   floor(sqrt(n/3)) = 18.  Carried in premise-carrier conditional form
   (every premise an explicit statement arrow) plus a vm_compute reading
   battery: exact-Q bandwidth rows 512 and 1024/15 (decimal 68.27 approx,
   exact rational face), band-count row 18, base-product literal pin, and
   band-union list batteries over the low and top windows.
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
   References. piu_zz_padic_clearing.v:365 (zz_in_Pn);
     piu_zz_tau_enclosure_base.v:1351 (piu_zz_zprod_seg) and :1359
     (piu_zz_zprod_merge); piu_zz_tau_enclosure_phi1024_slim.v:31 (base
     product literal); blackboard SET-REPO-MAP.md ch.15 LIBRE-1 item 1
     (Farey capture band, wave-2 liberation seat ticket 1).
   Constructivity. scan-clean: no Axiom, no postulated proof, no sorry, no
     vm_cast_no_check, no Reals; conditional propositions carry their
     premises as explicit arrows (premise-carrier form); open shapes are
     carried as Prop definitions, never as claimed theorems; every battery
     row closes by vm_compute on computable faces.
   Build. rocq compile -Q /tmp/pr1_reverify "" pi_norm_farey_band_split_face.v
     ; rocqchk -o -Q /tmp/pr1_reverify "" pi_norm_farey_band_split_face. *)

From Stdlib Require Import QArith ZArith Arith Bool List Lia.
Require Import piu_zz_padic_clearing.

(* ZArith leaves Z_scope open on import; the nat arithmetic of the band
   faces below is read in nat_scope (Q literals carry %Q explicitly). *)
Open Scope nat_scope.

(* ===== Section 1. Band interval faces (nat arithmetic and exact Q).
   Label: [Pilot · Reading-level].
   Band j (zero-based) is the integer interval (3n/(3j+2), 2n/(2j+1)]:
   membership of p in integer arithmetic is  3*n < p*(3*j+2)  and
   p*(2*j+1) <= 2*n.  The open-boundary bandwidth is exactly
   n/((2j+1)(3j+2)); the exact-Q rows below pin it at n=1024. ===== *)

Definition zzfb_in_band (n j p : nat) : bool :=
  andb (Nat.ltb (3 * n) (p * (3 * j + 2)))
       (Nat.leb (p * (2 * j + 1)) (2 * n)).

(* Exact-Q endpoints of band j: lo(n,j) = 3n/(3j+2) (open side) and
   hi(n,j) = 2n/(2j+1) (closed side); denominators are always positive,
   written through Pos.of_succ_nat. *)
Definition zzfb_qlo (n j : nat) : Q :=
  (Z.of_nat (3 * n)) # (Pos.of_succ_nat (3 * j + 1))%positive.
Definition zzfb_qhi (n j : nat) : Q :=
  (Z.of_nat (2 * n)) # (Pos.of_succ_nat (2 * j))%positive.
Definition zzfb_qwidth (n j : nat) : Q :=
  Qminus (zzfb_qhi n j) (zzfb_qlo n j).

(* ===== Section 2. Conditional core (premise-carrier form).
   Label: [Pilot · Reading-level].
   With the Euclidean division shape n = p*j + d (so d = n mod p and
   j = n / p by uniqueness of division), band-j membership of p is
   equivalent to the fractional-part window p/2 <= d < 2p/3 - exactly the
   two modular tests carried by zz_in_Pn (piu_zz_padic_clearing.v:365).
   Both directions are proven; no P_n-level claim is frozen beyond this
   two-sided core. ===== *)

Theorem zzfb_band_window_bicond : forall n j p d : nat,
  n = p * j + d ->
  (zzfb_in_band n j p = true <-> (p <= 2 * d /\ 3 * d < 2 * p)).
Proof.
  intros n j p d Hn. unfold zzfb_in_band. rewrite Hn.
  split.
  - intros Hb. apply andb_true_iff in Hb. destruct Hb as [E1 E2].
    apply Nat.ltb_lt in E1. apply Nat.leb_le in E2. split; lia.
  - intros [H1 H2]. apply andb_true_intro. split.
    + apply Nat.ltb_lt. lia.
    + apply Nat.leb_le. lia.
Qed.

(* Capture half, in quotient form: the zz_in_Pn modular window on the
   remainder places p inside band j = n/p. *)
Theorem zzfb_capture_core : forall n p : nat,
  2 * (n mod p) >= p -> 3 * (n mod p) < 2 * p ->
  exists j : nat, zzfb_in_band n j p = true /\ n / p = j.
Proof.
  intros n p H1 H2.
  assert (Hdm := Nat.div_mod_eq n p).
  destruct (zzfb_band_window_bicond n (n / p) p (n mod p) Hdm) as [_ Hcap].
  exists (n / p). split.
  - apply Hcap. split.
    + exact H1.
    + exact H2.
  - reflexivity.
Qed.

(* Window half, in remainder form: band-j membership with j = n/p gives
   exactly the two modular tests of zz_in_Pn. *)
Corollary zzfb_band_window_mod : forall n j p : nat,
  n / p = j ->
  zzfb_in_band n j p = true ->
  2 * (n mod p) >= p /\ 3 * (n mod p) < 2 * p.
Proof.
  intros n j p Hj Hb.
  assert (Hdm := Nat.div_mod_eq n p).
  rewrite Hj in Hdm.
  destruct (zzfb_band_window_bicond n j p (n mod p) Hdm) as [Himp _].
  apply Himp in Hb. exact Hb.
Qed.

(* ===== Section 3. Band-split statement faces (open shapes).
   Label: [Conjecture] for the coverage faces themselves; the n=1024
   instance they describe is machine-read in Section 4 at
   [Pilot · Reading-level].  These are Prop definitions, not theorems:
   freezing them as theorems is out of scope for this seat output. ===== *)

(* Instance face (LIBRE-1 item 1 verbatim shape at n=1024): every
   predicate prime is captured by one of the 18 bands. *)
Definition zzfb_band_split_stmt_1024 : Prop :=
  forall p : nat, zz_in_Pn 1024 p = true ->
    exists j : nat, j < 18%nat /\ zzfb_in_band 1024 j p = true.

(* General-n face with the provable-shape band bound j <= floor(sqrt(n/3));
   the strict bound j < floor(sqrt(n/3)) is instance-sensitive (band
   floor(sqrt(n/3)) can be empty only by accident of primality), so the
   general face keeps the non-strict shape. *)
Definition zzfb_band_split_stmt_gen (n : nat) : Prop :=
  forall p : nat, zz_in_Pn n p = true ->
    exists j : nat, j <= Nat.sqrt (n / 3) /\ zzfb_in_band n j p = true.

Check zzfb_band_split_stmt_1024.
Check zzfb_band_split_stmt_gen.

(* ===== Section 4. vm_compute reading battery.
   Label: [Pilot · Reading-level].  Rows pin readings at n=1024; no claim
   beyond the rows is made. ===== *)

(* Row B1 (base product literal pin, zero-deviation recomputation): the
   512-window base product zz_prodf 1024 512 recomputed from the predicate
   equals the base literal (piu_zz_tau_enclosure_phi1024_slim.v:31). *)
Definition zzfb_lit_Phibase_1024 : Z := 2676424583214047812886498025277%Z.

Lemma zzfb_base_pin : zz_prodf 1024 512 = zzfb_lit_Phibase_1024.
Proof. vm_compute. reflexivity. Qed.

(* Rows W0..W3 (exact-Q bandwidth readings, j = 0..3): 512, 1024/15
   (decimal 68.27 approx), 1024/40 (decimal 25.60), 1024/77
   (decimal 13.30). *)
Lemma zzfb_width_row_0 : Qeq_bool (zzfb_qwidth 1024 0) (512#1)%Q = true.
Proof. vm_compute. reflexivity. Qed.

Lemma zzfb_width_row_1 : Qeq_bool (zzfb_qwidth 1024 1) (1024#15)%Q = true.
Proof. vm_compute. reflexivity. Qed.

Lemma zzfb_width_row_2 : Qeq_bool (zzfb_qwidth 1024 2) (1024#40)%Q = true.
Proof. vm_compute. reflexivity. Qed.

Lemma zzfb_width_row_3 : Qeq_bool (zzfb_qwidth 1024 3) (1024#77)%Q = true.
Proof. vm_compute. reflexivity. Qed.

(* Row C (band count reading): floor(sqrt(n/3)) = 18 at n=1024, the count
   used by the union index below. *)
Lemma zzfb_count_row : Nat.sqrt (Nat.div 1024 3) = 18%nat.
Proof. vm_compute. reflexivity. Qed.

(* List faces for the union batteries: each band list re-tests the
   predicate, so equality with the predicate list reads coverage plus
   disjointness (a double capture would duplicate an entry). *)
Definition zzfb_band_list_seg (n j lo len : nat) : list nat :=
  List.filter (fun p => andb (zz_in_Pn n p) (zzfb_in_band n j p))
              (List.seq lo len).
Definition zzfb_plist_seg (n lo len : nat) : list nat :=
  List.filter (zz_in_Pn n) (List.seq lo len).
Definition zzfb_band_union_seg (n cnt lo len : nat) : list nat :=
  List.fold_right (fun j acc => List.app (zzfb_band_list_seg n j lo len) acc)
                  (@nil nat) (List.rev (List.seq 0 cnt)).

(* Row U1 (union reading, low window 1..683): the 18-band union recomputed
   from the predicate equals the predicate list; band j=0 is empty in this
   window (its members live above 3n/2). *)
Lemma zzfb_union_row_lo :
  zzfb_band_union_seg 1024 18 1 683 = zzfb_plist_seg 1024 1 683.
Proof. vm_compute. reflexivity. Qed.

(* Row U2 (capture reading, top window 1537..2048): every predicate prime
   in the top window is captured by band j=0 alone. *)
Lemma zzfb_union_row_hi :
  zzfb_band_list_seg 1024 0 1537 512 = zzfb_plist_seg 1024 1537 512.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions zzfb_band_window_bicond.
Print Assumptions zzfb_capture_core.
Print Assumptions zzfb_band_window_mod.
Print Assumptions zzfb_base_pin.
Print Assumptions zzfb_width_row_0.
Print Assumptions zzfb_width_row_1.
Print Assumptions zzfb_width_row_2.
Print Assumptions zzfb_width_row_3.
Print Assumptions zzfb_count_row.
Print Assumptions zzfb_union_row_lo.
Print Assumptions zzfb_union_row_hi.
