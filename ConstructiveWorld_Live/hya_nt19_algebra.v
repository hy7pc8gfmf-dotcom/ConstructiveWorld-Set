(* Mission. hya_nt19_algebra module: pi-norm algebra face, orbit circulant
   matrix cast, Sawin rank lower bound application, component decay
   translation (batch SETCI-RSI-W2-001).
   Dependencies. the standard library; local: Lqa QArith_base atg_sawin_lemma.
   References. pi-norm project document set (batch SETCI-RSI-W2-001).
   Constructivity. scan-clean: admission-free and postulate-free.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)

(* Provenance block (source header, wording normalized): *)
(* ==================================================================== *)
(* Title  : NT-19 direct-hit algebra face: orbit circulant matrix cast,  *)
(*          Sawin rank-lower-bound application, component decay          *)
(*          translation (ATG-2 line, algebra facet atk-1)                *)
(* Status : cast face unconditional; Sawin application face is explicit- *)
(*          premise implications consuming the certified ATG-1 leaf;     *)
(*          decay face is the deviation-supported bound with the loss    *)
(*          coefficient devcount * (x + delta) explicit in every         *)
(*          statement; the rank-to-deviation bridge stays a conditional  *)
(*          Section face and is never claimed                            *)
(* Layer  : proven core consumed = atg_sawin_lemma (MO 519908 head       *)
(*          answer, discrete Z face, wave-atg001 four-proof receipts);   *)
(*          claim-layer content (ATG paper, GRH/abc/BSD): zero entry     *)
(* Route  : SHARED-BRIEF-PI-NORM (md5 1108b0d6e4675a74efda13dc1c24270d)  *)
(*          + wave-atg002 cast.md (C4 collapse finding, phase carrier    *)
(*          gap G-ATG2-1) + prereg-fcast.md (this module, written        *)
(*          before any compilation)                                      *)
(* Scope  : pure Set, no Coq.Reals, no classical logic; bounds in Z/N;   *)
(*          Q face rides QArith with Lqa only (pn3_bbp_formula.v         *)
(*          precedent); honest anchor: NT-19 direct hit approaches the   *)
(*          load-bearing wall, it does not settle Hypothesis A and no    *)
(*          normality is claimed anywhere                                *)
(* ==================================================================== *)

Require Import ZArith QArith QArith_base Lia Lqa List PeanoNat.
Import ListNotations.
Require Import atg_sawin_lemma.
Open Scope Z_scope.

(* ================================================================= *)
(* Section A. Orbit circulant cast face (A_k definition, Z carrier)  *)
(* ================================================================= *)

Lemma nth_repeat_le : forall (A : Type) (x : A) (n i : nat) (d : A),
  (i < n)%nat -> nth i (repeat x n) d = x.
Proof.
  induction n as [|n IH]; intros i d Hi.
  - lia.
  - destruct i as [|i']; simpl.
    + reflexivity.
    + apply IH. lia.
Qed.

(* the orbit deviance row: entries g 0 .. g (T-1) *)
Definition orbit_row (g : nat -> Z) (T : nat) : list Z := map g (seq 0 T).

Lemma orbit_row_length : forall (g : nat -> Z) (T : nat), length (orbit_row g T) = T.
Proof. intros g T. unfold orbit_row. rewrite map_length, seq_length. reflexivity. Qed.

Lemma seq_nth0 : forall (len i : nat), (i < len)%nat -> nth i (seq 0 len) 0%nat = i.
Proof. intros len i H. apply seq_nth. exact H. Qed.

Lemma orbit_row_nth : forall (g : nat -> Z) (T a : nat), (a < T)%nat ->
  nth a (orbit_row g T) 0%Z = g a.
Proof.
  intros g T a Ha. unfold orbit_row.
  assert (Ha2 : (a < length (seq 0 T))%nat) by (rewrite seq_length; lia).
  rewrite (nth_map_in nat Z g (seq 0 T) a 0%nat 0%Z Ha2).
  rewrite seq_nth0 by lia. reflexivity.
Qed.

(* cyclic shift by s: entry j reads row (j+s) mod n *)
Definition circ_shift (s : nat) (row : list Z) : list Z :=
  map (fun j => nth (Nat.modulo (j + s) (length row)) row 0%Z) (seq 0 (length row)).

Definition circulant (row : list Z) : matrix :=
  map (fun s => circ_shift s row) (seq 0 (length row)).

(* A_k: the orbit circulant matrix (rows are orbit points, columns are
   the cyclic orbit phases; the shell-column refinement is part of the
   cast-facet design and rides the same carrier) *)
Definition A_orbit (g : nat -> Z) (T : nat) : matrix := circulant (orbit_row g T).

(* B_k uniform comparison faces (cast.md section 2.5): the all-ones
   shell-uniform matrix and the strip matrix, which is the identity
   because on [0,T) m = c mod T holds exactly at m = c *)
Definition B_ones (T : nat) : matrix := repeat (repeat 1%Z T) T.
Definition B_strip (T : nat) : matrix :=
  map (fun i => map (fun j => if Nat.eqb i j then 1%Z else 0%Z) (seq 0 T)) (seq 0 T).

Lemma circ_shift_length : forall (s : nat) (row : list Z),
  length (circ_shift s row) = length row.
Proof. intros s row. unfold circ_shift. rewrite map_length. apply seq_length. Qed.

Lemma circ_shift_0 : forall row : list Z, circ_shift 0%nat row = row.
Proof.
  intros row. unfold circ_shift.
  apply (nth_ext _ _ 0%Z 0%Z).
  - rewrite map_length. apply seq_length.
  - intros n0 Hn0.
    rewrite map_length, seq_length in Hn0.
    assert (Hn1 : (n0 < length (seq 0 (length row)))%nat) by (rewrite seq_length; lia).
    rewrite (nth_map_in nat Z (fun j => nth (Nat.modulo (j + 0) (length row)) row 0%Z)
               (seq 0 (length row)) n0 0%nat 0%Z Hn1).
    rewrite seq_nth0 by lia.
    rewrite Nat.add_0_r.
    rewrite Nat.mod_small by lia. reflexivity.
Qed.

Lemma circ_shift_succ_commute : forall (s : nat) (row : list Z),
  circ_shift (S s) row = circ_shift 1%nat (circ_shift s row).
Proof.
  intros s row. unfold circ_shift.
  destruct (length row) as [|n] eqn:Hn; [reflexivity |].
  rewrite map_length, seq_length.
  apply (map_ext_in (A:=nat) (B:=Z)
           (fun j => nth (Nat.modulo (j + S s) (S n)) row 0%Z)
           (fun j => nth (Nat.modulo (j + 1) (S n))
                       (map (fun j0 => nth (Nat.modulo (j0 + s) (S n)) row 0%Z)
                          (seq 0 (S n))) 0%Z)).
  intros j Hj. apply in_seq in Hj.
  assert (Hmlt : ((j + 1) mod (S n) < S n)%nat) by (apply Nat.mod_upper_bound; lia).
  assert (Hmlt2 : ((j + 1) mod (S n) < length (seq 0 (S n)))%nat)
    by (rewrite seq_length; lia).
  rewrite (nth_map_in nat Z (fun j0 => nth (Nat.modulo (j0 + s) (S n)) row 0%Z)
             (seq 0 (S n)) ((j + 1) mod (S n)) 0%nat 0%Z Hmlt2).
  rewrite seq_nth0 by lia.
  replace (j + S s)%nat with (S (j + s))%nat by lia.
  replace (S (j + s))%nat with ((j + 1) + s)%nat by lia.
  rewrite Nat.add_mod_idemp_l by lia. reflexivity.
Qed.

Lemma zsum_app : forall l1 l2 : list Z, zsum (l1 ++ l2) = zsum l1 + zsum l2.
Proof.
  induction l1 as [|x t IH]; intros l2; simpl.
  - reflexivity.
  - rewrite IH. ring.
Qed.

Lemma zsum_circ_shift_1 : forall row : list Z, zsum (circ_shift 1%nat row) = zsum row.
Proof.
  intros [|x t].
  - reflexivity.
  - unfold circ_shift.
    change (length (x :: t)) with (S (length t)).
    assert (Hsplit : (seq 0 (S (length t)))%nat
                     = (seq 0 (length t)) ++ [0 + (length t)]%nat)
      by apply seq_S.
    rewrite Hsplit, map_app, zsum_app.
    assert (Hmid : map (fun j => nth (Nat.modulo (j + 1) (S (length t))) (x :: t) 0%Z)
                     (seq 0 (length t)) = t).
    { apply (nth_ext _ _ 0%Z 0%Z).
      - rewrite map_length, seq_length. reflexivity.
      - intros n Hn.
        assert (Hn1 : (n < length (seq 0 (length t)))%nat)
          by (rewrite map_length in Hn; exact Hn).
        assert (Hn2 : (n < length t)%nat) by (rewrite seq_length in Hn1; lia).
        rewrite (nth_map_in nat Z
                   (fun j => nth (Nat.modulo (j + 1) (S (length t))) (x :: t) 0%Z)
                   (seq 0 (length t)) n 0%nat 0%Z Hn1).
        rewrite seq_nth0 by exact Hn2.
        rewrite (Nat.mod_small (n + 1) (S (length t)) ltac:(lia)).
        rewrite Nat.add_1_r. reflexivity. }
    rewrite Hmid.
    assert (Hs : map (fun j => nth (Nat.modulo (j + 1) (S (length t))) (x :: t) 0%Z)
                 [0 + (length t)]%nat = [x%Z]).
    { cbn [map]. cbv beta.
      rewrite Nat.add_0_l.
      replace (length t + 1)%nat with (S (length t)) by lia.
      rewrite Nat.mod_same by lia. reflexivity. }
    rewrite Hs.
    change (zsum (x%Z :: nil)) with (x%Z + 0%Z).
    change (zsum (x :: t)) with (x + zsum t).
    lia.
Qed.

Lemma zsum_circ_shift : forall (s : nat) (row : list Z),
  zsum (circ_shift s row) = zsum row.
Proof.
  induction s as [|s IH]; intros row.
  - rewrite circ_shift_0. reflexivity.
  - rewrite circ_shift_succ_commute, zsum_circ_shift_1. exact (IH row).
Qed.

Lemma zsum_const : forall (c : Z) (l : list nat),
  zsum (map (fun _ => c) l) = Z.of_nat (length l) * c.
Proof.
  induction l as [|x t IH].
  - reflexivity.
  - change (zsum (map (fun _ => c) (x :: t))) with (c + zsum (map (fun _ => c) t)).
    change (length (x :: t)) with (S (length t)).
    rewrite IH, Nat2Z.inj_succ.
    replace (Z.succ (Z.of_nat (length t)) * c)
      with (Z.of_nat (length t) * c + c) by ring.
    lia.
Qed.

Lemma circulant_length : forall row : list Z, length (circulant row) = length row.
Proof. intros row. unfold circulant. rewrite map_length. apply seq_length. Qed.

Lemma circulant_square : forall row : list Z, square_m (circulant row).
Proof.
  unfold square_m. intros row. apply Forall_forall. intros r Hin.
  apply in_map_iff in Hin. destruct Hin as [s [Heq _]].
  rewrite <- Heq, circulant_length. apply circ_shift_length.
Qed.

Lemma circulant_row_at_in : forall (row : list Z) (i : nat), (i < length row)%nat ->
  row_at (circulant row) i = circ_shift i row.
Proof.
  intros row i Hi. unfold row_at, circulant.
  assert (Hi2 : (i < length (seq 0 (length row)))%nat) by (rewrite seq_length; lia).
  rewrite (nth_map_in nat (list Z) (fun s => circ_shift s row) (seq 0 (length row))
             i 0%nat (@nil Z) Hi2).
  rewrite seq_nth0 by lia. reflexivity.
Qed.

Lemma val_at_circulant : forall (row : list Z) (i j : nat),
  (i < length row)%nat -> (j < length row)%nat ->
  val_at (circulant row) i j = nth (Nat.modulo (j + i) (length row)) row 0%Z.
Proof.
  intros row i j Hi Hj. unfold val_at.
  rewrite (circulant_row_at_in row i Hi). unfold circ_shift.
  rewrite (nth_map_in nat Z (fun jj => nth (Nat.modulo (jj + i) (length row)) row 0%Z)
             (seq 0 (length row)) j 0%nat 0%Z).
  - rewrite seq_nth0 by lia. reflexivity.
  - rewrite seq_length. exact Hj.
Qed.

Lemma A_orbit_square : forall (g : nat -> Z) (T : nat), square_m (A_orbit g T).
Proof. intros g T. unfold A_orbit. apply circulant_square. Qed.

Lemma A_orbit_length : forall (g : nat -> Z) (T : nat), length (A_orbit g T) = T.
Proof. intros g T. unfold A_orbit. rewrite circulant_length, orbit_row_length. reflexivity. Qed.

Lemma A_orbit_row_len : forall (g : nat -> Z) (T : nat), (1 <= T)%nat ->
  row_len (A_orbit g T) = T.
Proof.
  intros g T HT. unfold row_len, A_orbit.
  rewrite (circulant_row_at_in (orbit_row g T) 0%nat).
  - rewrite circ_shift_length, orbit_row_length. reflexivity.
  - rewrite orbit_row_length. lia.
Qed.

Lemma B_ones_length : forall T : nat, length (B_ones T) = T.
Proof. intros T. unfold B_ones. apply repeat_length. Qed.

Lemma B_ones_square : forall T : nat, square_m (B_ones T).
Proof.
  unfold square_m. intros T. apply Forall_forall. intros r Hin.
  apply repeat_spec in Hin. rewrite Hin. unfold B_ones.
  rewrite !repeat_length. reflexivity.
Qed.

Lemma B_ones_row_len : forall T : nat, (1 <= T)%nat -> row_len (B_ones T) = T.
Proof.
  intros T HT. unfold row_len, row_at, B_ones.
  rewrite (nth_repeat_le (list Z) (repeat 1%Z T) T 0%nat (@nil Z)).
  - apply repeat_length.
  - lia.
Qed.

Lemma val_at_B_ones : forall (T i j : nat), (i < T)%nat -> (j < T)%nat ->
  val_at (B_ones T) i j = 1%Z.
Proof.
  intros T i j Hi Hj. unfold val_at, row_at, B_ones.
  rewrite (nth_repeat_le (list Z) (repeat 1%Z T) T i (@nil Z) Hi).
  apply nth_repeat_le. exact Hj.
Qed.

Lemma val_at_B_ones_out : forall (T i j : nat), (T <= i)%nat \/ (T <= j)%nat ->
  val_at (B_ones T) i j = 0%Z.
Proof.
  intros T i j Hout. unfold val_at, row_at, B_ones.
  destruct Hout as [Hle | Hle].
  - rewrite (nth_overflow (repeat (repeat 1%Z T) T) (@nil Z)).
    + rewrite (nth_overflow (@nil Z) 0%Z (Nat.le_0_l j)). reflexivity.
    + rewrite repeat_length. exact Hle.
  - destruct (Nat.lt_ge_cases i T) as [Hlt | Hge].
    + rewrite (nth_repeat_le (list Z) (repeat 1%Z T) T i (@nil Z) Hlt).
      apply nth_overflow. rewrite repeat_length. exact Hle.
    + rewrite (nth_overflow (repeat (repeat 1%Z T) T) (@nil Z)).
      * rewrite (nth_overflow (@nil Z) 0%Z (Nat.le_0_l j)). reflexivity.
      * rewrite repeat_length. exact Hge.
Qed.

(* rank one of the uniform comparison matrix, unconditional *)
Lemma rank_ge_B_ones_one : forall T : nat, (1 <= T)%nat -> rank_ge (B_ones T) 1.
Proof.
  intros T HT. exists [0%nat], [0%nat].
  split; [reflexivity |]. split; [reflexivity |].
  split.
  { unfold in_range_rows. constructor;
      [rewrite B_ones_length; lia | constructor]. }
  split.
  { unfold in_range_cols. constructor;
      [rewrite (B_ones_row_len T HT); lia | constructor]. }
  assert (Hsub : submatrix (B_ones T) [0%nat] [0%nat] = [[1]%Z]).
  { unfold submatrix, pick_rows, pick_cols, row_at, B_ones.
    cbn [map]. cbv beta.
    rewrite (nth_repeat_le (list Z) (repeat 1%Z T) T 0%nat (@nil Z) ltac:(lia)).
    rewrite (nth_repeat_le Z 1%Z T 0%nat 0%Z ltac:(lia)).
    reflexivity. }
  rewrite Hsub. intro Hd. vm_compute in Hd. discriminate Hd.
Qed.

(* the two-by-two determinant, explicit (rank against coherence germ) *)
Lemma det_2x2 : forall a b c d : Z, det [[a; b]; [c; d]] = a * d - b * c.
Proof.
  intros a b c d. unfold det.
  cbn [det_aux zsum zsign Nat.even map seq remove_nth nth length fold_right].
  ring.
Qed.

(* rank two forces an incoherent entry pair: the discrete seed of
   "row sums cannot coherently superpose" *)
Lemma rank_ge_2_diff : forall M : matrix,
  rank_ge M 2 ->
  exists i1 i2 j : nat,
    (i1 < length M)%nat /\ (i2 < length M)%nat /\
    val_at M i1 j <> val_at M i2 j.
Proof.
  intros M [rs [cs [Hlr [Hlc [Hrow [Hcol Hd]]]]]].
  destruct rs as [|i1 [|i2 tl1]]; destruct cs as [|j1 [|j2 tl2]];
    simpl in Hlr, Hlc; try discriminate.
  assert (Htl1 : tl1 = []) by (destruct tl1 as [|a tl]; [reflexivity |] ;
    simpl in Hlr; discriminate).
  assert (Htl2 : tl2 = []) by (destruct tl2 as [|a tl]; [reflexivity |] ;
    simpl in Hlc; discriminate).
  rewrite Htl1 in Hd, Hrow. rewrite Htl2 in Hd.
  assert (Hsub : submatrix M [i1; i2] [j1; j2]
    = [nth j1 (nth i1 M (@nil Z)) 0%Z; nth j2 (nth i1 M (@nil Z)) 0%Z] ::
      [nth j1 (nth i2 M (@nil Z)) 0%Z; nth j2 (nth i2 M (@nil Z)) 0%Z] :: nil).
  { unfold submatrix, pick_rows, pick_cols. simpl. reflexivity. }
  rewrite Hsub in Hd. rewrite det_2x2 in Hd.
  unfold in_range_rows in Hrow.
  inversion Hrow as [|a1 rest1 Ha1 Hrest1]; subst rest1.
  inversion Hrest1 as [|a2 rest2 Ha2 Hrest2]; subst rest2.
  assert (Hi1 : (i1 < length M)%nat) by exact Ha1.
  assert (Hi2 : (i2 < length M)%nat) by exact Ha2.
  destruct (Z.eq_dec (nth j1 (nth i1 M (@nil Z)) 0%Z) (nth j1 (nth i2 M (@nil Z)) 0%Z))
    as [Ea | Ea];
  destruct (Z.eq_dec (nth j2 (nth i1 M (@nil Z)) 0%Z) (nth j2 (nth i2 M (@nil Z)) 0%Z))
    as [Eb | Eb].
  - exfalso. apply Hd. rewrite Ea, Eb. ring.
  - exists i1, i2, j2. split; [exact Hi1 | split; [exact Hi2 |]]. intro Heq.
    unfold val_at, row_at in Heq. apply Eb. rewrite Heq. reflexivity.
  - exists i1, i2, j1. split; [exact Hi1 | split; [exact Hi2 |]]. intro Heq.
    unfold val_at, row_at in Heq. apply Ea. rewrite Heq. reflexivity.
  - exists i1, i2, j1. split; [exact Hi1 | split; [exact Hi2 |]]. intro Heq.
    unfold val_at, row_at in Heq. apply Ea. rewrite Heq. reflexivity.
Qed.

Lemma uniform_no_rank2 : forall M : matrix,
  (forall i1 i2 j : nat, (i1 < length M)%nat -> (i2 < length M)%nat ->
     val_at M i1 j = val_at M i2 j) -> rank_ge M 2 -> False.
Proof.
  intros M Hu Hr.
  destruct (rank_ge_2_diff M Hr) as [i1 [i2 [j [Hi1 [Hi2 Hd]]]]].
  rewrite (Hu i1 i2 j Hi1 Hi2) in Hd. congruence.
Qed.

Lemma ones_no_rank2 : forall T : nat, (2 <= T)%nat -> rank_ge (B_ones T) 2 -> False.
Proof.
  intros T HT Hr.
  apply (uniform_no_rank2 (B_ones T)); [ | exact Hr].
  intros i1 i2 j Hi1 Hi2.
  rewrite B_ones_length in Hi1, Hi2.
  destruct (Nat.lt_ge_cases j T) as [Hj | Hj].
  - rewrite (val_at_B_ones T i1 j Hi1 Hj), (val_at_B_ones T i2 j Hi2 Hj).
    reflexivity.
  - rewrite (val_at_B_ones_out T i1 j (or_intror Hj)),
      (val_at_B_ones_out T i2 j (or_intror Hj)). reflexivity.
Qed.

Lemma val_at_A_orbit_bounded : forall (g : nat -> Z) (T : nat) (x : Z),
  (1 <= T)%nat ->
  (forall j, (j < T)%nat -> Z.abs (nth j (orbit_row g T) 0%Z) <= x) ->
  forall i j, Z.abs (val_at (A_orbit g T) i j) <= x.
Proof.
  intros g T x HT Hb i j.
  assert (Hx : (0 <= x)%Z).
  { pose proof (Hb 0%nat ltac:(lia)) as Hp.
    pose proof (Z.abs_nonneg (nth 0%nat (orbit_row g T) 0%Z)) as Hn. lia. }
  destruct (Nat.lt_ge_cases i (length (A_orbit g T))) as [Hi | Hi];
  destruct (Nat.lt_ge_cases j (row_len (A_orbit g T))) as [Hj | Hj].
  - rewrite A_orbit_length in Hi.
    rewrite (A_orbit_row_len g T HT) in Hj.
    assert (Hi2 : (i < length (orbit_row g T))%nat) by (rewrite orbit_row_length; lia).
    assert (Hj2 : (j < length (orbit_row g T))%nat) by (rewrite orbit_row_length; lia).
    unfold A_orbit.
    rewrite (val_at_circulant (orbit_row g T) i j Hi2 Hj2).
    assert (Hm : (Nat.modulo (j + i) (length (orbit_row g T)) <
                  length (orbit_row g T))%nat)
      by (apply Nat.mod_upper_bound; rewrite orbit_row_length; lia).
    assert (Hm2 : (Nat.modulo (j + i) (length (orbit_row g T)) < T)%nat).
    { rewrite orbit_row_length. rewrite (orbit_row_length g T) in Hm. lia. }
    exact (Hb (Nat.modulo (j + i) (length (orbit_row g T))) Hm2).
  - rewrite (A_orbit_row_len g T HT) in Hj.
    unfold val_at, A_orbit.
    rewrite (circulant_row_at_in (orbit_row g T) i)
      by (rewrite orbit_row_length; rewrite A_orbit_length in Hi; lia).
    unfold circ_shift.
    assert (Hlen : (length (map (fun jj => nth (Nat.modulo (jj + i) (length (orbit_row g T)))
                                  (orbit_row g T) 0%Z)
                         (seq 0 (length (orbit_row g T)))) <= j)%nat).
    { rewrite map_length, seq_length, orbit_row_length. exact Hj. }
    rewrite (nth_overflow (map (fun jj => nth (Nat.modulo (jj + i) (length (orbit_row g T)))
                                  (orbit_row g T) 0%Z)
                         (seq 0 (length (orbit_row g T)))) 0%Z Hlen).
    rewrite Z.abs_0. lia.
  - unfold val_at, row_at.
    rewrite (nth_overflow (A_orbit g T) (@nil Z) Hi).
    rewrite (nth_overflow (@nil Z) 0%Z (Nat.le_0_l j)).
    rewrite Z.abs_0. lia.
  - unfold val_at, row_at.
    rewrite (nth_overflow (A_orbit g T) (@nil Z) Hi).
    rewrite (nth_overflow (@nil Z) 0%Z (Nat.le_0_l j)).
    rewrite Z.abs_0. lia.
Qed.

Lemma orbit_row_entries_bounded : forall (g : nat -> Z) (T : nat) (x : Z),
  (forall j, (j < T)%nat -> Z.abs (nth j (orbit_row g T) 0%Z) <= x) ->
  forall v, In v (orbit_row g T) -> - x <= v /\ v <= x.
Proof.
  intros g T x Hb v Hv. unfold orbit_row in Hv.
  apply in_map_iff in Hv. destruct Hv as [a [Ha Hin]].
  apply in_seq in Hin. destruct Hin as [_ Halt].
  pose proof (Hb a Halt) as Habs.
  rewrite (orbit_row_nth g T a Halt) in Habs.
  apply Z.abs_le in Habs. rewrite <- Ha. exact Habs.
Qed.

(* ================================================================= *)
(* Section B. Sawin application face (consumes the certified leaf;   *)
(* parametric antecedent system: every premise of the leaf is an     *)
(* explicit premise here, and the shell congruence zcongr_mat is     *)
(* carried, never instantiated: the cast-facet audit found the 0/1   *)
(* incidence face collapses elementwise (its C4 finding) and the     *)
(* phase Z-carrier face is the open gap G-ATG2-1)                    *)
(* ================================================================= *)

Theorem sawin_app_orbit : forall (g : nat -> Z) (T : nat) (p k x : Z) (r : nat),
  2 <= p -> 1 <= k -> 0 <= k -> 0 <= x -> (1 <= T)%nat ->
  zcongr_mat (p ^ k) (A_orbit g T) (B_ones T) ->
  (forall i j, Z.abs (val_at (B_ones T) i j) <= x) ->
  rank_ge (B_ones T) r ->
  (fact r * x ^ Z.of_nat r <? p ^ k) = true ->
  rank_ge (A_orbit g T) r.
Proof.
  intros g T p k x r Hp Hk Hk0 Hx HT Hc Hb Hrank Hcond.
  apply (sawin_rank_lower (A_orbit g T) (B_ones T) p k x r).
  - exact Hp.
  - exact Hk.
  - exact Hk0.
  - exact Hx.
  - apply A_orbit_square.
  - apply B_ones_square.
  - rewrite A_orbit_length, B_ones_length. reflexivity.
  - exact Hc.
  - exact Hb.
  - exact Hrank.
  - exact Hcond.
Qed.

Theorem sawin_app_orbit_one : forall (g : nat -> Z) (T : nat) (p k x : Z),
  2 <= p -> 1 <= k -> 0 <= k -> 0 <= x -> (1 <= T)%nat ->
  zcongr_mat (p ^ k) (A_orbit g T) (B_ones T) ->
  (forall i j, Z.abs (val_at (B_ones T) i j) <= x) ->
  (fact 1 * x ^ Z.of_nat 1 <? p ^ k) = true ->
  rank_ge (A_orbit g T) 1.
Proof.
  intros g T p k x Hp Hk Hk0 Hx HT Hc Hb Hcond.
  apply (sawin_app_orbit g T p k x 1).
  - exact Hp.
  - exact Hk.
  - exact Hk0.
  - exact Hx.
  - exact HT.
  - exact Hc.
  - exact Hb.
  - apply rank_ge_B_ones_one. exact HT.
  - exact Hcond.
Qed.

(* the power ceiling face: rank below r forces the Sawin power
   condition to fail (contrapositive consumption of the leaf) *)
Theorem sawin_no_rank_no_power : forall (A B : matrix) (p k x : Z) (r : nat),
  2 <= p -> 1 <= k -> 0 <= k -> 0 <= x ->
  square_m A -> square_m B -> length A = length B ->
  zcongr_mat (p ^ k) A B ->
  (forall i j, Z.abs (val_at B i j) <= x) ->
  rank_ge B r ->
  has_rank A r = false ->
  (fact r * x ^ Z.of_nat r <? p ^ k) = false.
Proof.
  intros A B p k x r Hp Hk Hk0 Hx HsA HsB Hlen Hc Hb HrankB Hfalse.
  destruct (fact r * x ^ Z.of_nat r <? p ^ k) eqn:E.
  - exfalso.
    assert (Hra : rank_ge A r).
    { apply (sawin_rank_lower A B p k x r).
      - exact Hp.
      - exact Hk.
      - exact Hk0.
      - exact Hx.
      - exact HsA.
      - exact HsB.
      - exact Hlen.
      - exact Hc.
      - exact Hb.
      - exact HrankB.
      - exact E. }
    rewrite (rank_ge_true_has_rank A r Hra) in Hfalse. discriminate Hfalse.
  - reflexivity.
Qed.

Theorem sawin_ceiling_ones : forall (g : nat -> Z) (T : nat) (p k x : Z) (r : nat),
  2 <= p -> 1 <= k -> 0 <= k -> 0 <= x -> (1 <= T)%nat ->
  zcongr_mat (p ^ k) (A_orbit g T) (B_ones T) ->
  (forall i j, Z.abs (val_at (B_ones T) i j) <= x) ->
  rank_ge (B_ones T) r ->
  has_rank (A_orbit g T) r = false ->
  (fact r * x ^ Z.of_nat r <? p ^ k) = false.
Proof.
  intros g T p k x r Hp Hk Hk0 Hx HT Hc Hb HrankB Hfalse.
  apply (sawin_no_rank_no_power (A_orbit g T) (B_ones T) p k x r).
  - exact Hp.
  - exact Hk.
  - exact Hk0.
  - exact Hx.
  - apply A_orbit_square.
  - apply B_ones_square.
  - rewrite A_orbit_length, B_ones_length. reflexivity.
  - exact Hc.
  - exact Hb.
  - exact HrankB.
  - exact Hfalse.
Qed.

(* ================================================================= *)
(* Section C. Component decay translation face (standard pieces:     *)
(* triangle aggregation over rows, the Cauchy-Schwarz degenerate     *)
(* linear step; the loss coefficient is devcount * (x + delta),      *)
(* explicit in every statement). Honest boundary: the bridge from    *)
(* rank to deviation counts is NOT proven here, it rides the         *)
(* conditional Section at the end (cast.md gaps G-ATG2-1/G-ATG2-3,   *)
(* and Sawin's own note in the certification volume section 1.2: Z1  *)
(* is not a complete analogue)                                       *)
(* ================================================================= *)

Definition matrix_sum (M : matrix) : Z := zsum (map zsum M).
Definition total_len (M : matrix) : Z := zsum (map (fun r => Z.of_nat (length r)) M).

Definition devlow (delta : Z) (row : list Z) : nat :=
  length (filter (fun v => Z.leb v (- delta)) row).
Definition devhigh (delta : Z) (row : list Z) : nat :=
  length (filter (fun v => Z.leb delta v) row).

Lemma devlow_cons_true : forall (delta : Z) (v : Z) (l : list Z),
  (v <= - delta)%Z -> devlow delta (v :: l) = S (devlow delta l).
Proof.
  intros delta v l H. unfold devlow.
  destruct (Z.leb v (- delta)) eqn:Hleb.
  - cbn [filter]. rewrite Hleb. cbn [length]. reflexivity.
  - apply Z.leb_gt in Hleb. lia.
Qed.

Lemma devlow_cons_false : forall (delta : Z) (v : Z) (l : list Z),
  (- delta < v)%Z -> devlow delta (v :: l) = devlow delta l.
Proof.
  intros delta v l H. unfold devlow.
  destruct (Z.leb v (- delta)) eqn:Hleb.
  - apply Z.leb_le in Hleb. lia.
  - cbn [filter]. rewrite Hleb. reflexivity.
Qed.

Lemma devhigh_cons_true : forall (delta : Z) (v : Z) (l : list Z),
  (delta <= v)%Z -> devhigh delta (v :: l) = S (devhigh delta l).
Proof.
  intros delta v l H. unfold devhigh.
  destruct (Z.leb delta v) eqn:Hleb.
  - cbn [filter]. rewrite Hleb. cbn [length]. reflexivity.
  - apply Z.leb_gt in Hleb. lia.
Qed.

Lemma devhigh_cons_false : forall (delta : Z) (v : Z) (l : list Z),
  (v < delta)%Z -> devhigh delta (v :: l) = devhigh delta l.
Proof.
  intros delta v l H. unfold devhigh.
  destruct (Z.leb delta v) eqn:Hleb.
  - apply Z.leb_le in Hleb. lia.
  - cbn [filter]. rewrite Hleb. reflexivity.
Qed.

Definition devlow_total (delta : Z) (M : matrix) : Z :=
  zsum (map (fun row => Z.of_nat (devlow delta row)) M).
Definition devhigh_total (delta : Z) (M : matrix) : Z :=
  zsum (map (fun row => Z.of_nat (devhigh delta row)) M).

Lemma matrix_sum_nil : matrix_sum (@nil (list Z)) = 0%Z.
Proof. reflexivity. Qed.

Lemma matrix_sum_cons : forall (row : list Z) (t : matrix),
  matrix_sum (row :: t) = zsum row + matrix_sum t.
Proof. reflexivity. Qed.

Lemma total_len_nil : total_len (@nil (list Z)) = 0%Z.
Proof. reflexivity. Qed.

Lemma total_len_cons : forall (row : list Z) (t : matrix),
  total_len (row :: t) = Z.of_nat (length row) + total_len t.
Proof. reflexivity. Qed.

Lemma devlow_total_nil : forall delta : Z, devlow_total delta (@nil (list Z)) = 0%Z.
Proof. reflexivity. Qed.

Lemma devlow_total_cons : forall (delta : Z) (row : list Z) (t : matrix),
  devlow_total delta (row :: t) = Z.of_nat (devlow delta row) + devlow_total delta t.
Proof. reflexivity. Qed.

Lemma devhigh_total_nil : forall delta : Z, devhigh_total delta (@nil (list Z)) = 0%Z.
Proof. reflexivity. Qed.

Lemma devhigh_total_cons : forall (delta : Z) (row : list Z) (t : matrix),
  devhigh_total delta (row :: t) = Z.of_nat (devhigh delta row) + devhigh_total delta t.
Proof. reflexivity. Qed.

Lemma matrix_sum_circulant : forall row : list Z,
  matrix_sum (circulant row) = Z.of_nat (length row) * zsum row.
Proof.
  intros row. unfold matrix_sum, circulant.
  rewrite map_map.
  rewrite (map_ext (fun s => zsum (circ_shift s row)) (fun _ => zsum row)
             (fun s => zsum_circ_shift s row)).
  rewrite zsum_const, seq_length. reflexivity.
Qed.

Lemma matrix_sum_orbit : forall (g : nat -> Z) (T : nat),
  matrix_sum (A_orbit g T) = Z.of_nat T * zsum (orbit_row g T).
Proof.
  intros g T. unfold A_orbit.
  rewrite matrix_sum_circulant, orbit_row_length. reflexivity.
Qed.

Lemma total_len_orbit : forall (g : nat -> Z) (T : nat),
  total_len (A_orbit g T) = Z.of_nat T * Z.of_nat T.
Proof.
  intros g T. unfold total_len, A_orbit, circulant.
  rewrite map_map.
  rewrite (map_ext (fun s => Z.of_nat (length (circ_shift s (orbit_row g T))))
             (fun _ => Z.of_nat T)
             (fun s => f_equal Z.of_nat (eq_trans (circ_shift_length s (orbit_row g T))
                                                  (orbit_row_length g T)))).
  rewrite zsum_const, seq_length, orbit_row_length. reflexivity.
Qed.

Lemma zsum_le_all : forall (l : list Z) (x : Z),
  (forall v, In v l -> v <= x) -> zsum l <= Z.of_nat (length l) * x.
Proof.
  induction l as [|v t IH]; intros x Hall.
  - change (zsum (@nil Z)) with 0%Z.
    change (length (@nil nat)) with 0%nat.
    change (Z.of_nat 0) with 0%Z.
    rewrite Z.mul_0_l. lia.
  - assert (Hv : v <= x) by (apply Hall; left; reflexivity).
    assert (Ht := IH x (fun w Hw => Hall w (or_intror Hw))).
    change (zsum (v :: t)) with (v + zsum t).
    change (length (v :: t)) with (S (length t)).
    rewrite Nat2Z.inj_succ.
    replace (Z.succ (Z.of_nat (length t)) * x)
      with (Z.of_nat (length t) * x + x) by ring.
    replace (Z.of_nat (length t) * x + x)
      with (x + Z.of_nat (length t) * x) by ring.
    lia.
Qed.

(* row sum upper bound with the explicit loss coefficient dc * (x+delta) *)
Lemma zsum_upper_devlow : forall (row : list Z) (x delta : Z),
  0 <= x -> 0 <= delta ->
  (forall v, In v row -> v <= x) ->
  zsum row + Z.of_nat (devlow delta row) * (x + delta) <= Z.of_nat (length row) * x.
Proof.
  induction row as [|v l IH]; intros x delta Hx Hd Hall.
  - change (zsum (@nil Z)) with 0%Z.
    change (length (@nil nat)) with 0%nat.
    change (Z.of_nat 0) with 0%Z.
    change (devlow delta (@nil Z)) with 0%nat.
    change (Z.of_nat 0) with 0%Z.
    rewrite !Z.mul_0_l. lia.
  - assert (Hv : v <= x) by (apply Hall; left; reflexivity).
    assert (Hl := IH x delta Hx Hd (fun w Hw => Hall w (or_intror Hw))).
    change (zsum (v :: l)) with (v + zsum l).
    change (length (v :: l)) with (S (length l)).
    destruct (Z.leb_spec v (- delta)) as [Hdev | Hgt].
    + rewrite devlow_cons_true by exact Hdev.
      rewrite Nat2Z.inj_succ, Nat2Z.inj_succ.
      replace (Z.succ (Z.of_nat (devlow delta l)) * (x + delta))
        with (Z.of_nat (devlow delta l) * (x + delta) + (x + delta)) by ring.
      replace (Z.succ (Z.of_nat (length l)) * x)
        with (Z.of_nat (length l) * x + x) by ring.
      lia.
    + rewrite devlow_cons_false by exact Hgt.
      rewrite Nat2Z.inj_succ.
      replace (Z.succ (Z.of_nat (length l)) * x)
        with (Z.of_nat (length l) * x + x) by ring.
      lia.
Qed.

(* row sum lower bound with the explicit loss coefficient ac * (x+delta) *)
Lemma zsum_lower_devhigh : forall (row : list Z) (x delta : Z),
  0 <= x -> 0 <= delta ->
  (forall v, In v row -> - x <= v) ->
  - (Z.of_nat (length row) * x) + Z.of_nat (devhigh delta row) * (x + delta) <= zsum row.
Proof.
  induction row as [|v l IH]; intros x delta Hx Hd Hall.
  - change (zsum (@nil Z)) with 0%Z.
    change (length (@nil nat)) with 0%nat.
    change (Z.of_nat 0) with 0%Z.
    change (devhigh delta (@nil Z)) with 0%nat.
    change (Z.of_nat 0) with 0%Z.
    rewrite !Z.mul_0_l. lia.
  - assert (Hv : - x <= v) by (apply Hall; left; reflexivity).
    assert (Hl := IH x delta Hx Hd (fun w Hw => Hall w (or_intror Hw))).
    change (zsum (v :: l)) with (v + zsum l).
    change (length (v :: l)) with (S (length l)).
    destruct (Z.leb_spec delta v) as [Hdev | Hgt].
    + rewrite devhigh_cons_true by exact Hdev.
      rewrite Nat2Z.inj_succ, Nat2Z.inj_succ.
      replace (Z.succ (Z.of_nat (devhigh delta l)) * (x + delta))
        with (Z.of_nat (devhigh delta l) * (x + delta) + (x + delta)) by ring.
      replace (- (Z.succ (Z.of_nat (length l)) * x))
        with (- (Z.of_nat (length l) * x) - x) by ring.
      lia.
    + rewrite devhigh_cons_false by exact Hgt.
      rewrite Nat2Z.inj_succ.
      replace (- (Z.succ (Z.of_nat (length l)) * x))
        with (- (Z.of_nat (length l) * x) - x) by ring.
      lia.
Qed.

Lemma row_entries_le : forall (M : matrix) (x : Z) (row : list Z),
  (forall i j, Z.abs (val_at M i j) <= x) -> In row M ->
  forall v, In v row -> v <= x.
Proof.
  intros M x row Hb Hin v Hvin.
  apply (In_nth row v 0%Z) in Hvin. destruct Hvin as [j [Hj Hveq]].
  apply (In_nth M row (@nil Z)) in Hin. destruct Hin as [i [Hi Hieq]].
  rewrite <- Hieq in Hveq.
  assert (Habs := Hb i j).
  unfold val_at, row_at in Habs.
  apply Z.abs_le in Habs. rewrite <- Hveq. exact (proj2 Habs).
Qed.

Lemma row_entries_ge : forall (M : matrix) (x : Z) (row : list Z),
  (forall i j, Z.abs (val_at M i j) <= x) -> In row M ->
  forall v, In v row -> - x <= v.
Proof.
  intros M x row Hb Hin v Hvin.
  apply (In_nth row v 0%Z) in Hvin. destruct Hvin as [j [Hj Hveq]].
  apply (In_nth M row (@nil Z)) in Hin. destruct Hin as [i [Hi Hieq]].
  rewrite <- Hieq in Hveq.
  assert (Habs := Hb i j).
  unfold val_at, row_at in Habs.
  apply Z.abs_le in Habs. rewrite <- Hveq. exact (proj1 Habs).
Qed.

Lemma matrix_sum_upper : forall (M : matrix) (x delta : Z),
  0 <= x -> 0 <= delta ->
  (forall i j, Z.abs (val_at M i j) <= x) ->
  matrix_sum M + devlow_total delta M * (x + delta) <= total_len M * x.
Proof.
  induction M as [|row t IH]; intros x delta Hx Hd Hb.
  - rewrite matrix_sum_nil, devlow_total_nil, total_len_nil.
    rewrite !Z.mul_0_l. lia.
  - rewrite matrix_sum_cons, devlow_total_cons, total_len_cons.
    assert (Hrow := row_entries_le (row :: t) x row Hb (or_introl (eq_refl))).
    assert (Hrowf := zsum_upper_devlow row x delta Hx Hd Hrow).
    assert (Ht := IH x delta Hx Hd (fun i j => Hb (S i) j)).
    replace ((Z.of_nat (devlow delta row) + devlow_total delta t) * (x + delta))
      with (Z.of_nat (devlow delta row) * (x + delta) + devlow_total delta t * (x + delta))
      by ring.
    replace ((Z.of_nat (length row) + total_len t) * x)
      with (Z.of_nat (length row) * x + total_len t * x) by ring.
    lia.
Qed.

Lemma matrix_sum_lower : forall (M : matrix) (x delta : Z),
  0 <= x -> 0 <= delta ->
  (forall i j, Z.abs (val_at M i j) <= x) ->
  - (total_len M * x) + devhigh_total delta M * (x + delta) <= matrix_sum M.
Proof.
  induction M as [|row t IH]; intros x delta Hx Hd Hb.
  - rewrite matrix_sum_nil, devhigh_total_nil, total_len_nil.
    rewrite !Z.mul_0_l. lia.
  - rewrite matrix_sum_cons, devhigh_total_cons, total_len_cons.
    assert (Hrow := row_entries_ge (row :: t) x row Hb (or_introl (eq_refl))).
    assert (Hrowf := zsum_lower_devhigh row x delta Hx Hd Hrow).
    assert (Ht := IH x delta Hx Hd (fun i j => Hb (S i) j)).
    replace ((Z.of_nat (devhigh delta row) + devhigh_total delta t) * (x + delta))
      with (Z.of_nat (devhigh delta row) * (x + delta) + devhigh_total delta t * (x + delta))
      by ring.
    replace (- ((Z.of_nat (length row) + total_len t) * x))
      with (- (Z.of_nat (length row) * x) - total_len t * x) by ring.
    lia.
Qed.

Lemma matrix_sum_abs_dev : forall (M : matrix) (x delta : Z),
  0 <= x -> 0 <= delta ->
  (forall i j, Z.abs (val_at M i j) <= x) ->
  matrix_sum M + Z.min (devlow_total delta M) (devhigh_total delta M) * (x + delta)
    <= total_len M * x /\
  - (total_len M * x) + Z.min (devlow_total delta M) (devhigh_total delta M) * (x + delta)
    <= matrix_sum M.
Proof.
  intros M x delta Hx Hd Hb.
  assert (Hu := matrix_sum_upper M x delta Hx Hd Hb).
  assert (Hl := matrix_sum_lower M x delta Hx Hd Hb).
  split.
  - destruct (Z.le_gt_cases (devlow_total delta M) (devhigh_total delta M)) as [Hle | Hgt].
    + replace (Z.min (devlow_total delta M) (devhigh_total delta M))
        with (devlow_total delta M) by (symmetry; apply Z.min_l; exact Hle).
      exact Hu.
    + replace (Z.min (devlow_total delta M) (devhigh_total delta M))
        with (devhigh_total delta M) by (symmetry; apply Z.min_r; lia).
      apply Z.le_trans with (matrix_sum M + devlow_total delta M * (x + delta)).
      * apply Z.add_le_mono; [lia | apply Z.mul_le_mono_nonneg_r; lia].
      * exact Hu.
  - destruct (Z.le_gt_cases (devlow_total delta M) (devhigh_total delta M)) as [Hle | Hgt].
    + replace (Z.min (devlow_total delta M) (devhigh_total delta M))
        with (devlow_total delta M) by (symmetry; apply Z.min_l; exact Hle).
      apply Z.le_trans with (- (total_len M * x)
                + devhigh_total delta M * (x + delta)).
      * apply Z.add_le_mono; [lia | apply Z.mul_le_mono_nonneg_r; lia].
      * exact Hl.
    + replace (Z.min (devlow_total delta M) (devhigh_total delta M))
        with (devhigh_total delta M) by (symmetry; apply Z.min_r; lia).
      exact Hl.
Qed.

(* ================================================================= *)
(* Q-layer mean faces (the mean_k carrier). Every division leg goes  *)
(* through the multiply-by-Qinv trick, so each step stays exact      *)
(* rational arithmetic: no float, no Reals                           *)
(* ================================================================= *)

Definition mean_Q (M : matrix) : Q :=
  inject_Z (matrix_sum M) / inject_Z (total_len M).

Definition orbit_mean (g : nat -> Z) (T : nat) : Q :=
  inject_Z (zsum (orbit_row g T)) / inject_Z (Z.of_nat T).

Lemma inj_add : forall a b : Z, inject_Z (a + b) == inject_Z a + inject_Z b.
Proof. intros a b. unfold inject_Z, Qeq, Qplus. simpl. ring. Qed.

Lemma inj_mul : forall a b : Z, inject_Z (a * b) == inject_Z a * inject_Z b.
Proof. intros a b. unfold inject_Z, Qeq, Qmult. simpl. ring. Qed.

Lemma inj_opp : forall a : Z, inject_Z (- a) == - inject_Z a.
Proof. intros a. unfold inject_Z, Qeq, Qopp. simpl. ring. Qed.

Lemma inj_le : forall a b : Z, a <= b -> (inject_Z a <= inject_Z b)%Q.
Proof. intros a b H. unfold inject_Z, Qle. simpl. lia. Qed.

Lemma inj_pos : forall a : Z, 1 <= a -> (0 < inject_Z a)%Q.
Proof. intros a H. unfold inject_Z, Qlt. simpl. lia. Qed.

Lemma inj_opp_Q : forall a : Z, inject_Z (- a) == (- inject_Z a)%Q.
Proof. intros a. unfold inject_Z, Qeq, Qopp. simpl. ring. Qed.

Lemma qeq_le_r : forall x y z : Q, x == y -> (x <= z)%Q -> (y <= z)%Q.
Proof. intros x y z Heq Hle. lra. Qed.

Lemma qeq_le_l : forall x y z : Q, x == y -> (y <= z)%Q -> (x <= z)%Q.
Proof. intros x y z Heq Hle. lra. Qed.

Lemma qeq_le : forall x y : Q, x == y -> (x <= y)%Q.
Proof. intros x y Heq. lra. Qed.

Lemma qle_move : forall a b c : Q, (a + b <= c)%Q -> (a <= c - b)%Q.
Proof. intros a b c H. lra. Qed.

Lemma qinv_pos_my : forall x : Q, (0 < x)%Q -> (0 < Qinv x)%Q.
Proof.
  intros [xn xd] Hx.
  assert (Hxd : (0 < Z.pos xd)%Z) by apply Pos2Z.is_pos.
  unfold Qlt in Hx. simpl in Hx.
  destruct xn as [ | p | p].
  - exfalso. lia.
  - unfold Qlt, Qinv. simpl. lia.
  - assert (Hp : (0 < Z.pos p)%Z) by apply Pos2Z.is_pos.
    pose proof (Pos2Z.opp_neg p).
    unfold Qlt, Qinv. simpl. exfalso. lia.
Qed.

Lemma qmul_inv_right : forall c b : Q, ~ (c == 0)%Q -> (c * b) * Qinv c == b.
Proof.
  intros c b Hc.
  rewrite <- Qmult_assoc, (Qmult_comm b (Qinv c)), Qmult_assoc.
  rewrite (Qmult_inv_r c Hc), Qmult_1_l. reflexivity.
Qed.

Lemma qmean_bound : forall s t b c : Z,
  1 <= t -> s + c <= t * b ->
  (inject_Z s / inject_Z t <= inject_Z b - inject_Z c / inject_Z t)%Q.
Proof.
  intros s t b c Ht Hle.
  assert (HD : (0 < inject_Z t)%Q) by (apply inj_pos; exact Ht).
  assert (HD0 : ~ (inject_Z t == 0)%Q) by (intro Hz; lra).
  assert (Hp : (0 <= Qinv (inject_Z t))%Q) by (apply Qlt_le_weak; apply qinv_pos_my; exact HD).
  replace (inject_Z s / inject_Z t)%Q with (inject_Z s * Qinv (inject_Z t))%Q
    by reflexivity.
  replace (inject_Z c / inject_Z t)%Q with (inject_Z c * Qinv (inject_Z t))%Q
    by reflexivity.
  assert (Hcomp : ((inject_Z s + inject_Z c) * Qinv (inject_Z t)
             <= (inject_Z t * inject_Z b) * Qinv (inject_Z t))%Q).
  { apply Qmult_le_compat_r; [ | exact Hp].
    apply (Qle_trans _ (inject_Z (s + c))%Q).
    - apply qeq_le. apply Qeq_sym. apply inj_add.
    - apply (Qle_trans _ (inject_Z (t * b))%Q).
      + apply inj_le. exact Hle.
      + apply qeq_le. apply inj_mul. }
  assert (Hstep : (inject_Z s * Qinv (inject_Z t) + inject_Z c * Qinv (inject_Z t)
             <= (inject_Z t * inject_Z b) * Qinv (inject_Z t))%Q).
  { assert (Hd : ((inject_Z s + inject_Z c) * Qinv (inject_Z t)
              == inject_Z s * Qinv (inject_Z t) + inject_Z c * Qinv (inject_Z t))%Q)
        by (rewrite Qmult_plus_distr_l; reflexivity).
    apply (qeq_le_r _ _ _ Hd). exact Hcomp. }
  rewrite (qmul_inv_right (inject_Z t) (inject_Z b) HD0) in Hstep.
  apply qle_move. exact Hstep.
Qed.

Lemma qmean_bound_lower : forall s t b c : Z,
  1 <= t -> t * b + c <= s ->
  (inject_Z b + inject_Z c / inject_Z t <= inject_Z s / inject_Z t)%Q.
Proof.
  intros s t b c Ht Hle.
  assert (HD : (0 < inject_Z t)%Q) by (apply inj_pos; exact Ht).
  assert (HD0 : ~ (inject_Z t == 0)%Q) by (intro Hz; lra).
  assert (Hp : (0 <= Qinv (inject_Z t))%Q) by (apply Qlt_le_weak; apply qinv_pos_my; exact HD).
  replace (inject_Z s / inject_Z t)%Q with (inject_Z s * Qinv (inject_Z t))%Q
    by reflexivity.
  replace (inject_Z c / inject_Z t)%Q with (inject_Z c * Qinv (inject_Z t))%Q
    by reflexivity.
  assert (Hcomp : ((inject_Z t * inject_Z b + inject_Z c) * Qinv (inject_Z t)
             <= inject_Z s * Qinv (inject_Z t))%Q).
  { apply Qmult_le_compat_r; [ | exact Hp].
    apply (Qle_trans _ (inject_Z (t * b + c))%Q).
    - apply qeq_le. rewrite <- (inj_mul t b). rewrite (inj_add (t * b) c).
      reflexivity.
    - apply inj_le. exact Hle. }
  assert (Hstep : (inject_Z t * inject_Z b * Qinv (inject_Z t) + inject_Z c * Qinv (inject_Z t)
             <= inject_Z s * Qinv (inject_Z t))%Q).
  { assert (Hd : ((inject_Z t * inject_Z b + inject_Z c) * Qinv (inject_Z t)
              == inject_Z t * inject_Z b * Qinv (inject_Z t) + inject_Z c * Qinv (inject_Z t))%Q)
        by (rewrite Qmult_plus_distr_l; reflexivity).
    apply (qeq_le_r _ _ _ Hd). exact Hcomp. }
  rewrite (qmul_inv_right (inject_Z t) (inject_Z b) HD0) in Hstep.
  exact Hstep.
Qed.

Lemma mean_upper_decay_Q : forall (M : matrix) (x delta : Z),
  0 <= x -> 0 <= delta -> 1 <= total_len M ->
  (forall i j, Z.abs (val_at M i j) <= x) ->
  (mean_Q M <= inject_Z x - inject_Z (devlow_total delta M * (x + delta)) / inject_Z (total_len M))%Q.
Proof.
  intros M x delta Hx Hd Htl Hb.
  assert (Hrow := matrix_sum_upper M x delta Hx Hd Hb).
  apply (qmean_bound (matrix_sum M) (total_len M) x (devlow_total delta M * (x + delta)));
    [exact Htl | exact Hrow].
Qed.

Lemma mean_lower_decay_Q : forall (M : matrix) (x delta : Z),
  0 <= x -> 0 <= delta -> 1 <= total_len M ->
  (forall i j, Z.abs (val_at M i j) <= x) ->
  (- inject_Z x + inject_Z (devhigh_total delta M * (x + delta)) / inject_Z (total_len M)
     <= mean_Q M)%Q.
Proof.
  intros M x delta Hx Hd Htl Hb.
  assert (Hrow := matrix_sum_lower M x delta Hx Hd Hb).
  replace (- (total_len M * x)) with (total_len M * (- x)) in Hrow by ring.
  pose proof (qmean_bound_lower (matrix_sum M) (total_len M) (- x)
    (devhigh_total delta M * (x + delta)) Htl Hrow) as HC.
  assert (Hconv : (inject_Z (- x) + inject_Z (devhigh_total delta M * (x + delta))
                     / inject_Z (total_len M)
                 == - inject_Z x + inject_Z (devhigh_total delta M * (x + delta))
                      / inject_Z (total_len M))%Q).
  { rewrite inj_opp_Q. reflexivity. }
  apply (qeq_le_r _ _ _ Hconv). exact HC.
Qed.

(* the mean faces are the honest translation: mean is clamped by the
   deviation-support loss min(dc, ac) * (x + delta) over the total
   length; the ceiling is x itself, so the face says mean decays BELOW
   x by the loss share, nothing more is claimed *)
Lemma mean_abs2_decay_Q : forall (M : matrix) (x delta : Z),
  0 <= x -> 0 <= delta -> 1 <= total_len M ->
  (forall i j, Z.abs (val_at M i j) <= x) ->
  (- (inject_Z x - inject_Z (Z.min (devlow_total delta M) (devhigh_total delta M) * (x + delta))
        / inject_Z (total_len M)) <= mean_Q M
   /\ mean_Q M <= (inject_Z x - inject_Z (Z.min (devlow_total delta M) (devhigh_total delta M) * (x + delta))
        / inject_Z (total_len M)))%Q.
Proof.
  intros M x delta Hx Hd Htl Hb.
  destruct (matrix_sum_abs_dev M x delta Hx Hd Hb) as [Hu Hl].
  assert (Hu2 : (mean_Q M <= inject_Z x
                   - inject_Z (Z.min (devlow_total delta M) (devhigh_total delta M) * (x + delta))
                   / inject_Z (total_len M))%Q).
  { apply (qmean_bound (matrix_sum M) (total_len M) x
             (Z.min (devlow_total delta M) (devhigh_total delta M) * (x + delta)));
      [exact Htl | exact Hu]. }
  split.
  - assert (Hminl : - (total_len M * x)
              + Z.min (devlow_total delta M) (devhigh_total delta M) * (x + delta)
              <= matrix_sum M).
    { destruct (Z.le_gt_cases (devlow_total delta M) (devhigh_total delta M))
        as [Hle2 | Hgt2].
      - replace (Z.min (devlow_total delta M) (devhigh_total delta M))
          with (devlow_total delta M) by (symmetry; apply Z.min_l; exact Hle2).
        apply Z.le_trans with (- (total_len M * x)
                  + devhigh_total delta M * (x + delta)).
        + apply Z.add_le_mono; [lia | apply Z.mul_le_mono_nonneg_r; lia].
        + exact (matrix_sum_lower M x delta Hx Hd Hb).
      - replace (Z.min (devlow_total delta M) (devhigh_total delta M))
          with (devhigh_total delta M) by (symmetry; apply Z.min_r; lia).
        exact (matrix_sum_lower M x delta Hx Hd Hb). }
    replace (- (total_len M * x)) with (total_len M * (- x)) in Hminl by ring.
    pose proof (qmean_bound_lower (matrix_sum M) (total_len M) (- x)
      (Z.min (devlow_total delta M) (devhigh_total delta M) * (x + delta)) Htl Hminl)
      as HC.
    assert (Hconv : (inject_Z (- x)
                       + inject_Z (Z.min (devlow_total delta M) (devhigh_total delta M) * (x + delta))
                       / inject_Z (total_len M)
                   == - (inject_Z x
                          - inject_Z (Z.min (devlow_total delta M) (devhigh_total delta M) * (x + delta))
                          / inject_Z (total_len M)))%Q).
    { rewrite inj_opp_Q. ring. }
    apply (qeq_le_r _ _ _ Hconv). exact HC.
  - exact Hu2.
Qed.

(* ================================================================= *)
(* orbit instantiation: the mean_k decay face for the orbit          *)
(* circulant matrix, all premises explicit, unconditional            *)
(* ================================================================= *)

Theorem orbit_mean_decay_Q : forall (g : nat -> Z) (T : nat) (delta x : Z) (d : nat),
  (1 <= T)%nat -> 0 <= x -> 0 <= delta ->
  (forall j, (j < T)%nat -> Z.abs (nth j (orbit_row g T) 0%Z) <= x) ->
  (d <= devlow delta (orbit_row g T))%nat ->
  (d <= devhigh delta (orbit_row g T))%nat ->
  (- (inject_Z x - inject_Z (Z.of_nat d * (x + delta)) / inject_Z (Z.of_nat T))
     <= orbit_mean g T
   <= (inject_Z x - inject_Z (Z.of_nat d * (x + delta)) / inject_Z (Z.of_nat T)))%Q.
Proof.
  intros g T delta x d HT Hx Hd Hb Hdl Hdh.
  assert (Hrowb : forall v, In v (orbit_row g T) -> - x <= v /\ v <= x)
    by (apply orbit_row_entries_bounded; exact Hb).
  assert (Hup : (orbit_mean g T
           <= inject_Z x - inject_Z (Z.of_nat d * (x + delta)) / inject_Z (Z.of_nat T))%Q).
  { unfold orbit_mean.
    assert (Hrow := zsum_upper_devlow (orbit_row g T) x delta Hx Hd
              (fun v Hv => proj2 (Hrowb v Hv))).
    rewrite orbit_row_length in Hrow.
    apply (qmean_bound (zsum (orbit_row g T)) (Z.of_nat T) x (Z.of_nat d * (x + delta)));
      [lia |].
    apply Z.le_trans with (zsum (orbit_row g T)
              + Z.of_nat (devlow delta (orbit_row g T)) * (x + delta)).
    - apply Z.add_le_mono; [lia | apply Z.mul_le_mono_nonneg_r; lia].
    - exact Hrow. }
  assert (Hlo : (- inject_Z x + inject_Z (Z.of_nat d * (x + delta)) / inject_Z (Z.of_nat T)
                   <= orbit_mean g T)%Q).
  { unfold orbit_mean.
    assert (Hrow := zsum_lower_devhigh (orbit_row g T) x delta Hx Hd
              (fun v Hv => proj1 (Hrowb v Hv))).
    rewrite orbit_row_length in Hrow.
    assert (Hzl : Z.of_nat T * (- x) + Z.of_nat d * (x + delta) <= zsum (orbit_row g T)).
    { apply Z.le_trans with (- (Z.of_nat T * x)
                + Z.of_nat (devhigh delta (orbit_row g T)) * (x + delta)).
      - apply Z.add_le_mono; [lia | apply Z.mul_le_mono_nonneg_r; lia].
      - replace (Z.of_nat T * (- x)) with (- (Z.of_nat T * x)) by ring. exact Hrow. }
    pose proof (qmean_bound_lower (zsum (orbit_row g T)) (Z.of_nat T) (- x)
      (Z.of_nat d * (x + delta)) ltac:(lia) Hzl) as HC.
    assert (Hconv : (inject_Z (- x) + inject_Z (Z.of_nat d * (x + delta)) / inject_Z (Z.of_nat T)
                 == - inject_Z x + inject_Z (Z.of_nat d * (x + delta)) / inject_Z (Z.of_nat T))%Q).
    { rewrite inj_opp_Q. reflexivity. }
    apply (qeq_le_r _ _ _ Hconv). exact HC. }
  assert (Hconv : ((- inject_Z x + inject_Z (Z.of_nat d * (x + delta)) / inject_Z (Z.of_nat T))%Q
             == (- (inject_Z x - inject_Z (Z.of_nat d * (x + delta)) / inject_Z (Z.of_nat T)))%Q))
    by ring.
  split.
  - apply (qeq_le_r _ _ _ Hconv). exact Hlo.
  - exact Hup.
Qed.

(* ================================================================= *)
(* Section H. CONDITIONAL face: the rank-to-deviation bridge rides   *)
(* as an explicit assumption. This is the open translation face      *)
(* (cast.md gaps G-ATG2-1 phase carrier and G-ATG2-3 rank gap;       *)
(* Sawin's own note in the certification volume section 1.2 says Z1  *)
(* is not a complete analogue). Carried, never claimed.              *)
(* Label: CONDITIONAL                                                *)
(* ================================================================= *)

Section WithRankDeviationBridge.

Hypothesis rank_dev_bridge : forall (g : nat -> Z) (T d : nat) (delta x : Z) (p k : Z) (r : nat),
  (1 <= T)%nat -> 0 <= x -> 0 <= delta ->
  (forall j, (j < T)%nat -> Z.abs (nth j (orbit_row g T) 0%Z) <= x) ->
  zcongr_mat (p ^ k) (A_orbit g T) (B_ones T) ->
  (forall i j, Z.abs (val_at (B_ones T) i j) <= x) ->
  rank_ge (B_ones T) r ->
  (fact r * x ^ Z.of_nat r <? p ^ k) = true ->
  (d <= devlow delta (orbit_row g T))%nat /\
  (d <= devhigh delta (orbit_row g T))%nat.

Theorem nt19_chain_cond : forall (g : nat -> Z) (T d : nat) (delta x : Z) (p k : Z) (r : nat),
  (1 <= T)%nat -> 0 <= x -> 0 <= delta ->
  (forall j, (j < T)%nat -> Z.abs (nth j (orbit_row g T) 0%Z) <= x) ->
  zcongr_mat (p ^ k) (A_orbit g T) (B_ones T) ->
  (forall i j, Z.abs (val_at (B_ones T) i j) <= x) ->
  rank_ge (B_ones T) r ->
  (fact r * x ^ Z.of_nat r <? p ^ k) = true ->
  (- (inject_Z x - inject_Z (Z.of_nat d * (x + delta)) / inject_Z (Z.of_nat T))
     <= orbit_mean g T
   <= (inject_Z x - inject_Z (Z.of_nat d * (x + delta)) / inject_Z (Z.of_nat T)))%Q.
Proof.
  intros g T d delta x p k r HT Hx Hd Hb Hc Hboner Hrank Hcond.
  destruct (rank_dev_bridge g T d delta x p k r HT Hx Hd Hb Hc Hboner Hrank Hcond)
    as [Hdl Hdh].
  apply (orbit_mean_decay_Q g T delta x d); assumption.
Qed.

End WithRankDeviationBridge.

(* ================================================================= *)
(* Section K. battery: small-size Smith NF numeric examples and      *)
(* negative controls, all vm_compute (zero float; exact Z/nat)       *)
(* ================================================================= *)

(* positive: Smith NF numeric example on a small matrix:
   A = [[2,2],[2,4]], U = [[1,0],[-1,1]] (det 1), V = [[1,-1],[0,1]] (det 1),
   U*A*V = diag(2,2), invariant factors 2 divides 2 *)
Lemma battery_smith_nf :
  mat_mul (mat_mul [[1; 0]; [-1; 1]] [[2; 2]; [2; 4]]) [[1; -1]; [0; 1]] = [[2; 0]; [0; 2]].
Proof. vm_compute. reflexivity. Qed.

Lemma battery_smith_unimod :
  det [[1; 0]; [-1; 1]] * det [[1; -1]; [0; 1]] = 1%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma battery_smith_diagcount :
  Z.of_nat (nz_diag_count [[2; 0]; [0; 2]]) = 2%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma battery_smith_divides : Z.divide 2%Z 2%Z.
Proof. exists 1%Z. reflexivity. Qed.

Lemma battery_det2 : det [[3; 8]; [4; 7]] = (-11)%Z.
Proof. vm_compute. reflexivity. Qed.

(* positive: the strip matrix carries rank two *)
Lemma battery_rank_strip : has_rank (B_strip 3) 2 = true.
Proof. vm_compute. reflexivity. Qed.

(* positive: trivial congruence holds *)
Lemma battery_congr_triv : congr_check 3%Z (B_ones 2) (B_ones 2) = true.
Proof. vm_compute. reflexivity. Qed.

(* positive: the p-adic valuation witness on a small value *)
Lemma battery_vpow : vpow_count 2%Z 40%Z 10%nat = 3%nat.
Proof. vm_compute. reflexivity. Qed.

(* positive: tight decay instance, the row sum hits the loss bound *)
Lemma battery_decay_tight :
  (Z.abs (matrix_sum [[1; -1]; [1; 1]])
     <=? Z.of_nat 4 - Z.of_nat 1 * (1 + 1))%Z = true.
Proof. vm_compute. reflexivity. Qed.

(* negative control NC1: the uniform matrix refutes the rank-two claim *)
Lemma battery_negctrl_rank : has_rank (B_ones 4) 2 = false.
Proof. vm_compute. reflexivity. Qed.

(* negative control NC2: ones vs strip congruence fails mod 2, the
   C4a collapse mirror of the cast-facet audit *)
Lemma battery_negctrl_congr : congr_check 2%Z (B_ones 2) (B_strip 2) = false.
Proof. vm_compute. reflexivity. Qed.

(* negative control NC3: the coherent matrix defeats the decayed
   bound (the loss term is load-bearing) *)
Lemma battery_negctrl_decay :
  (Z.abs (matrix_sum [[1; 1]; [1; 1]])
     <=? Z.of_nat 4 - Z.of_nat 1 * (1 + 1))%Z = false.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================= *)
(* layer ledger of this face (ATG two-layer iron law)                *)
(* ================================================================= *)
(* proven closed (certification chain, axiom-free): Section A cast   *)
(* face (circ_shift, circulant, A_orbit, B_ones structure, rank one  *)
(* of B_ones, det_2x2, rank_ge_2_diff, uniform_no_rank2,             *)
(* ones_no_rank2, orbit row access), Section B application face      *)
(* (sawin_app_orbit, sawin_app_orbit_one, sawin_no_rank_no_power,    *)
(* sawin_ceiling_ones; every leaf premise explicit, the shell        *)
(* congruence carried and never instantiated), Section C translation *)
(* face (deviation-supported row and mean bounds with the explicit   *)
(* loss coefficient min(dc, ac) * (x + delta)).                      *)
(* CONDITIONAL: nt19_chain_cond rides rank_dev_bridge (the rank to   *)
(* deviation bridge, open faces G-ATG2-1/G-ATG2-3; Sawin's own note: *)
(* Z1 is not a complete analogue).                                   *)
(* claim layer (ATG paper, GRH/abc/BSD): zero entry.                 *)
(* NT-19 honest anchor: this face approaches the load-bearing wall;  *)
(* it does not settle Hypothesis A and claims no normality.          *)
(* ==================================================================== *)

Print Assumptions det_2x2.
Print Assumptions rank_ge_B_ones_one.
Print Assumptions rank_ge_2_diff.
Print Assumptions uniform_no_rank2.
Print Assumptions ones_no_rank2.
Print Assumptions sawin_app_orbit.
Print Assumptions sawin_app_orbit_one.
Print Assumptions sawin_no_rank_no_power.
Print Assumptions sawin_ceiling_ones.
Print Assumptions zsum_upper_devlow.
Print Assumptions zsum_lower_devhigh.
Print Assumptions matrix_sum_upper.
Print Assumptions matrix_sum_lower.
Print Assumptions mean_upper_decay_Q.
Print Assumptions mean_lower_decay_Q.
Print Assumptions mean_abs2_decay_Q.
Print Assumptions orbit_mean_decay_Q.
Print Assumptions battery_smith_nf.
Print Assumptions battery_negctrl_congr.
