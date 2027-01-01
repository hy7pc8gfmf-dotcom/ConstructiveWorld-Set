(* Mission. Statement-only survey face of the three-stage lock-frame
   skeleton in general n: window tiling x segment fold x integer witness.
   Stage faces mirror the source anchors piu_zz_tau_enclosure_base.v:1351
   (piu_zz_zprod_seg segment fold) and :1359 (piu_zz_zprod_merge prefix
   decomposition), restated on the closure-library predicate product
   zz_prodf with a locally defined segment fold zzsk_seg; the tiling fold
   zzsk_tiled_prod and its correctness zzsk_tiled_correct are proven
   generic-n; the band-split coverage shell and the skeleton promotion
   statement are carried as open Prop faces with the coverage premise made
   explicit (premise-carrier form).  The integer-witness battery pins the
   base literal and the full tiled witness at n=1024.
   Liberation protocol: out-of-chain seat output, separate accounting from
   the receipt layer.  Per blackboard SET-REPO-MAP.md ch.15 LIBRE-1 item 5
   this whole face sits under the [Conjecture] label (wave-2 liberation
   seat ticket 2); the machine battery rows are additionally marked
   [Pilot · Reading-level].  Label map: Sections 1-2 = generic lemma
   statement faces, proven at definitional depth, infrastructure for the
   conjecture shell; Section 3 = [Conjecture] open faces; Section 4 =
   [Pilot · Reading-level] battery; [Program] and [Intuition] not used.
   Zero normality language (E-a anchor).  Zero claim inflation: nothing
   here is presented as closing the 96-leaf table; the promotion shape
   stays an open statement face.
   Dependencies. Stdlib ZArith/Arith/List/Lia;
     piu_zz_padic_clearing (zz_in_Pn, zz_prodf), loaded from the closure
     library at /tmp/pr1_reverify.
   References. piu_zz_tau_enclosure_base.v:1351/:1359;
     piu_zz_padic_clearing.v:365 (zz_in_Pn) and :565 (zz_prodf);
     piu_zz_tau_enclosure_phi1024_slim.v:31 (base product literal);
     planb4_sl4_skeleton.v:64 (planb4_sl4_delta, determinant hook shape);
     blackboard SET-REPO-MAP.md ch.15 LIBRE-1 item 5.
   Constructivity. scan-clean: no Axiom, no postulated proof, no sorry, no
     vm_cast_no_check, no Reals; generic lemmas proven by cbn/induction
     arithmetic only; open shapes carried as Prop definitions, never as
     claimed theorems; every battery row closes by vm_compute.
   Build. rocq compile -Q /tmp/pr1_reverify "" zzphi_skeleton_segfold_face.v
     ; rocqchk -o -Q /tmp/pr1_reverify "" zzphi_skeleton_segfold_face. *)

From Stdlib Require Import ZArith Arith List Lia.
Require Import piu_zz_padic_clearing.

(* ZArith leaves Z_scope open on import; the nat arithmetic of the segment
   faces below is read in nat_scope (Z literals carry %Z explicitly). *)
Open Scope nat_scope.

(* ===== Section 1. Segment fold faces (anchor piu_zz_tau_enclosure_base.v:1351).
   Generic statement faces of the window segment product, proven here at
   definitional depth for all n, lo, len.  The shape matches the anchor
   segment fold factor by factor. ===== *)

Fixpoint zzsk_seg (n lo len : nat) {struct len} : Z :=
  match len with
  | 0%nat => 1%Z
  | S l =>
      Z.mul (zzsk_seg n lo l)
        (if zz_in_Pn n (S (lo + l))%nat
         then Z.of_nat (S (lo + l))%nat
         else 1%Z)
  end.

(* Fold equations of the segment product (definitional). *)
Lemma zzsk_seg_0 : forall n lo : nat, zzsk_seg n lo 0 = 1%Z.
Proof. reflexivity. Qed.

Lemma zzsk_seg_S : forall n lo l : nat,
  zzsk_seg n lo (S l) =
  Z.mul (zzsk_seg n lo l)
    (if zz_in_Pn n (S (lo + l))%nat
     then Z.of_nat (S (lo + l))%nat
     else 1%Z).
Proof. reflexivity. Qed.

(* Prefix decomposition of the full predicate product (anchor :1359). *)
Lemma zzsk_seg_merge : forall n x y : nat,
  zz_prodf n (x + y)%nat = Z.mul (zz_prodf n x) (zzsk_seg n x y).
Proof.
  intros n x y. induction y as [|c IH].
  - cbn [zzsk_seg]. rewrite Nat.add_0_r, Z.mul_1_r. reflexivity.
  - replace (x + S c)%nat with (S (x + c))%nat by lia.
    cbn [zz_prodf zzsk_seg]. rewrite IH.
    destruct (zz_in_Pn n (S (x + c))%nat).
    + symmetry. apply Z.mul_assoc.
    + rewrite Z.mul_1_r. reflexivity.
Qed.

(* ===== Section 2. Window tiling fold (generic n; the tiling x segment
   fold joint face).  The tile of step w starting above lo: k successive
   segments of width w on top of the lo-prefix product. ===== *)

Fixpoint zzsk_tiled_prod (n lo w k : nat) : Z :=
  match k with
  | 0%nat => zz_prodf n lo
  | S k' => Z.mul (zzsk_tiled_prod n lo w k') (zzsk_seg n (lo + k' * w)%nat w)
  end.

Lemma zzsk_tiled_correct : forall n lo w k : nat,
  zzsk_tiled_prod n lo w k = zz_prodf n (lo + k * w)%nat.
Proof.
  intros n lo w k. induction k as [|k' IH].
  - rewrite Nat.mul_0_l, Nat.add_0_r. reflexivity.
  - rewrite Nat.mul_succ_l, Nat.add_assoc. cbn [zzsk_tiled_prod].
    rewrite IH. symmetry. apply zzsk_seg_merge.
Qed.

(* ===== Section 3. Band-split shell and skeleton promotion faces.
   Label: [Conjecture] (LIBRE-1 item 5).  Open Prop faces: nothing here is
   proven and nothing is postulated; the faces stay statement-only, with
   the coverage premise explicit on the skeleton statement. ===== *)

(* Band membership in integer arithmetic: band j is (3n/(3j+2), 2n/(2j+1)]. *)
Definition zzsk_in_band (n j p : nat) : bool :=
  andb (Nat.ltb (3 * n) (p * (3 * j + 2)))
       (Nat.leb (p * (2 * j + 1)) (2 * n)).

(* Coverage premise shell (explicit): every predicate prime up to 2n
   lands in some band below the band count floor(sqrt(n/3)). *)
Definition zzsk_band_cov (n : nat) : Prop :=
  forall p : nat, zz_in_Pn n p = true ->
    exists j : nat, j <= Nat.sqrt (n / 3) /\ zzsk_in_band n j p = true.

(* Band product over the predicate-filtered band list, and the band fold
   over the band index (generic-n, computable). *)
Definition zzsk_band_prod (n j hi : nat) : Z :=
  List.fold_right Z.mul 1%Z
    (List.map Z.of_nat
       (List.filter (fun p => andb (zz_in_Pn n p) (zzsk_in_band n j p))
                    (List.seq 1 hi))).
Definition zzsk_band_fold (n cnt hi : nat) : Z :=
  List.fold_right (fun j acc => Z.mul (zzsk_band_prod n j hi) acc)
                  1%Z (List.seq 0 cnt).

(* Skeleton promotion statement face (open): under the coverage premise,
   the full predicate product equals the band fold.  LIBRE-1 item 5
   conjecture shape: band split plus segment fold turn the black-box leaf
   table into small band tables plus one skeleton; changing n changes
   only the tables.  Not proven here; carried as a statement face. *)
Definition zzsk_skeleton_stmt (n : nat) : Prop :=
  zzsk_band_cov n ->
  zz_prodf n (2 * n)%nat = zzsk_band_fold n (Nat.sqrt (n / 3)) (2 * n).

(* Planb joint hook face: the consecutive-witness determinant shape
   (anchor planb4_sl4_skeleton.v:64, planb4_sl4_delta).  Definition face
   only; no claim attached. *)
Definition zzsk_delta_face (a b : nat -> Z) (n : nat) : Z :=
  (a n * b (S n) - a (S n) * b n)%Z.

Check zzsk_band_cov.
Check zzsk_skeleton_stmt.
Check zzsk_delta_face.

(* ===== Section 4. Integer-witness battery at n=1024.
   Label: [Pilot · Reading-level].  Rows pin machine readings; no claim
   beyond the rows is made. ===== *)

(* Witness row 1: the base product literal, recomputed from the predicate
   (anchor piu_zz_tau_enclosure_phi1024_slim.v:31). *)
Definition zzsk_lit_Phibase_1024 : Z := 2676424583214047812886498025277%Z.

Lemma zzsk_base_pin : zz_prodf 1024 512 = zzsk_lit_Phibase_1024.
Proof. vm_compute. reflexivity. Qed.

(* Witness row 2 (tiling x segment fold x integer witness, end to end):
   the three-window tile of step 512 over the base prefix recomputes the
   full predicate product witness zz_prodf 1024 2048. *)
Definition zzsk_lit_Phi_1024 : Z :=
  1247265667207878743564411746639630465837680150403967205716038259439454683881228755169778368855472723728093086558056377142445765017511506443750179754482867083617905365271468235023582470869802861523534438052014857889150368227303863291555158486883485396025660116039962900929732129927%Z.

Lemma zzsk_tiled_witness :
  zzsk_tiled_prod 1024 512 512 3 = zzsk_lit_Phi_1024.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions zzsk_seg_merge.
Print Assumptions zzsk_tiled_correct.
Print Assumptions zzsk_base_pin.
Print Assumptions zzsk_tiled_witness.
