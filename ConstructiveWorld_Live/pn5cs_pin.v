(* ========================================================================= *)
(* Mission:        First-segment empirical pin over the base-16              *)
(*                 Champernowne prefix: the prefix builder cnBuild with hex  *)
(*                 length and value fuels, the pin numerator and denominator *)
(*                 pinNum and pinDen over the power table pows16, the        *)
(*                 reading head hexAtZ with 64-position segments, the        *)
(*                 segment-to-counter equalities pinDigitTotal_eq and        *)
(*                 pinLtTotal_eq, the pin certificate and statistic face,    *)
(*                 the consolidated batch evaluation, the certified pin      *)
(*                 faces, the assumption audit, and the separate extraction  *)
(*                 of the statistics functions.                              *)
(* Dependencies:   pn5cs_windows (certified_stats_sound, StatFace);          *)
(*                 pn5cs_intervals (audited remainder faces);                *)
(*                 pn5cs_extractor (StreamCert, clamp_range);                *)
(*                 pn5cs_counts (counters, statistics); pn5cs_base;          *)
(*                 C0_SetOrderQ; Stdlib Bool, PeanoNat, NArith, ZArith,      *)
(*                 QArith, Qabs, Qminmax, Lia, Lqa, List.                    *)
(* References:     Bailey-Borwein-Plouffe, Math. Comp. 66, 903-913;          *)
(*                 Champernowne prefix of the base-16 stream.                *)
(* Constructivity: Zero assumption imports, zero Prop statement faces, zero Obj.magic.   *)
(*                 All proofs end in Defined.                                *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                   -Q <project root> "" pn5cs_pin.v                        *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Qminmax Lia Lqa List.
Require Import C0_SetOrderQ pn5cs_base pn5cs_counts pn5cs_intervals pn5cs_extractor pn5cs_windows.

Open Scope Q_scope.

(* ---------------------------------------------------------------- *)
(* Section J.  First-segment empirical pin                           *)
(*                                                                   *)
(* Data source: the base-16 Champernowne prefix.  The numbers 0, 1,   *)
(* 2, ... up to 1455 contribute exactly 16 + 240*2 + 1200*3 = 4096    *)
(* hex digits; the prefix integer cnNum = fst cnPair encodes them as  *)
(* the fraction cnNum / 16^4096, and the certified extractor hexAtZ   *)
(* reads back that stream position by position.  The count table is  *)
(* computed segment by segment (64 positions per segment) and the    *)
(* interval certificates are unconditional instances of              *)
(* certified_stats_sound.                                            *)
(* ---------------------------------------------------------------- *)

Fixpoint hexLenF (fuel k : nat) : nat :=
  match fuel with
  | O => 0%nat
  | S f => if Nat.ltb k 16 then 1%nat else 1 + hexLenF f (k / 16)
  end.

Fixpoint hexValF (fuel k : nat) : nat :=
  match fuel with
  | O => 0%nat
  | S f => if Nat.ltb k 16 then k else hexValF f (k / 16) * 16 + k mod 16
  end.

Definition cnStep (p : prod N N) (k : nat) : prod N N :=
  ((fst p * N.pow 16%N (N.of_nat (hexLenF 8 k)) + N.of_nat (hexValF 8 k)),
   (snd p + N.of_nat (hexLenF 8 k)))%N.

Fixpoint cnBuild (k count : nat) (acc : prod N N) : prod N N :=
  match count with
  | O => acc
  | S c => cnBuild (S k) c (cnStep acc k)
  end.

Definition cnPair : prod N N := cnBuild 0%nat 1456%nat (0%N, 0%N).
Definition pinNum : Z := Z.of_N (fst cnPair).
Definition pinDen : positive := pospow16 4096%nat.

Fixpoint pows16aux (k : nat) (p : Z) : list Z :=
  match k with
  | O => nil
  | S k' => cons p (pows16aux k' (16 * p))
  end.

Definition pows16 : list Z := pows16aux 4096%nat 1%Z.

Definition hexAtZ (pz : list Z) (num : Z) (den : positive) (n : nat) : nat :=
  Z.to_nat (Z.min 15%Z (Z.max 0%Z (Z.modulo (Z.div (nth n pz 1%Z * num) (Z.pos den)) 16%Z))).

Definition pinAt : nat -> nat := hexAtZ pows16 pinNum pinDen.

Definition segDigits (pz : list Z) (j : nat) : list nat :=
  map (hexAtZ pz pinNum pinDen) (seq (64 * j) 64).

Definition pinSeg (j : nat) : list nat := segDigits pows16 j.

Definition pinDigitTotal (d : nat) : nat :=
  fold_right (fun j acc => (cntL (fun x => Nat.eqb x d) (pinSeg j) + acc)%nat) 0%nat (seq 0%nat 64).

Definition pinLtTotal (j : nat) : nat :=
  fold_right (fun k acc => (cntL (fun x => Nat.ltb x j) (pinSeg k) + acc)%nat) 0%nat (seq 0%nat 64).

Lemma map_pinAt_seg : forall j : nat, map pinAt (seq (64 * j) 64) = segDigits pows16 j.
Proof.
  intro j. unfold pinAt, segDigits, pows16. reflexivity.
Defined.

Lemma cntGen_seq0 : forall (g : nat -> bool) (K : nat),
  NatEqS (cntGen g K) (cntL g (seq 0%nat K)).
Proof.
  intros g K. induction K as [|K IH].
  - simpl. exact (nateqS_intro _ _ eq_refl).
  - simpl cntGen. rewrite seq_S.
    rewrite (nateqS_eq _ _ (cntL_app g (seq 0%nat K) ((0%nat + K)%nat :: nil))).
    rewrite (nateqS_eq _ _ IH).
    rewrite Nat.add_0_l.
    rewrite (cntL_singleton g K).
    destruct (g K); apply nateqS_intro; lia.
Defined.

Lemma fold_right_nat_list_eq : forall (f g : nat -> nat -> nat) (a : nat) (l : list nat),
  (forall x acc : nat, f x acc = g x acc) -> fold_right f a l = fold_right g a l.
Proof.
  intros f g a l H. induction l as [|x r IH].
  - reflexivity.
  - simpl fold_right. rewrite (H x). rewrite IH. reflexivity.
Defined.

Lemma seq_cons : forall (s m : nat), seq s (S m) = s :: seq (S s) m.
Proof.
  intros s m. destruct m. reflexivity. reflexivity.
Defined.

Lemma fold_right_cntL_seq : forall (g : nat -> bool) (W m s : nat),
  fold_right (fun l acc => (cntL g l + acc)%nat) 0%nat (map (fun j => seq (W * j) W) (seq s m))
  = fold_right (fun j acc => (cntGen (fun n => (g (W * j + n))%nat) W + acc)%nat) 0%nat (seq s m).
Proof.
  intros g W m. induction m as [|m IH]; intros s.
  - reflexivity.
  - rewrite seq_cons. simpl map. simpl fold_right.
    rewrite (nateqS_eq _ _ (cntGen_seq_shift g W (W * s))).
    rewrite (IH (S s)).
    reflexivity.
Defined.

Lemma cntGen_concat_segs : forall (g : nat -> bool) (W m : nat),
  NatEqS (cntGen g (W * m))
         (fold_right (fun j acc => (cntGen (fun n => (g (W * j + n))%nat) W + acc)%nat) 0%nat (seq 0%nat m)).
Proof.
  intros g W m.
  rewrite (nateqS_eq _ _ (cntGen_seq0 g (W * m))).
  rewrite seq_concat_segs.
  rewrite (nateqS_eq _ _ (cntL_concat g (map (fun j => seq (W * j) W) (seq 0%nat m)))).
  apply nateqS_intro.
  apply (fold_right_cntL_seq g W m 0%nat).
Defined.

Lemma pin_step_eq : forall (d j : nat),
  NatEqS (cntGen (fun n => Nat.eqb (pinAt ((64 * j + n)%nat)) d) 64)
         (cntL (fun x => Nat.eqb x d) (pinSeg j)).
Proof.
  intros d j. unfold pinSeg.
  rewrite <- map_pinAt_seg.
  apply (cntL_comp_seq (fun x => Nat.eqb x d) pinAt 64 (64 * j)).
Defined.

Lemma pin_step_eq_lt : forall (j k : nat),
  NatEqS (cntGen (fun n => Nat.ltb (pinAt ((64 * j + n)%nat)) k) 64)
         (cntL (fun x => Nat.ltb x k) (pinSeg j)).
Proof.
  intros j k. unfold pinSeg.
  rewrite <- map_pinAt_seg.
  apply (cntL_comp_seq (fun x => Nat.ltb x k) pinAt 64 (64 * j)).
Defined.

Lemma pinDigitTotal_eq : forall d : nat,
  NatEqS (pinDigitTotal d) (countDigit pinAt (64 * 64) d).
Proof.
  intro d.
  rewrite (nateqS_eq _ _ (countDigit_cntGen pinAt (64 * 64) d)).
  rewrite (nateqS_eq _ _ (cntGen_concat_segs (fun n => Nat.eqb (pinAt n) d) 64 64)).
  apply nateqS_intro.
  apply (fold_right_nat_list_eq
    (fun j acc => (cntL (fun x => Nat.eqb x d) (pinSeg j) + acc)%nat)
    (fun j acc => (cntGen (fun n => Nat.eqb (pinAt (64 * j + n)) d) 64 + acc)%nat)
    0%nat (seq 0%nat 64)).
  intros j acc. cbn beta.
  rewrite (nateqS_eq _ _ (pin_step_eq d j)).
  reflexivity.
Defined.

Lemma blockVal_1_lt : forall (dAt : nat -> nat) (n k : nat),
  BoolEq (Nat.ltb (blockVal dAt 1%nat n) k) (Nat.ltb (dAt n) k).
Proof.
  intros dAt n k.
  pose proof (nateqS_eq _ _ (blockVal_1 dAt n)) as Heq.
  rewrite Heq. exact (booleq_refl _).
Defined.

Lemma pinLtTotal_eq : forall k : nat,
  NatEqS (pinLtTotal k) (cntLtWin pinAt (64 * 64) 1%nat k).
Proof.
  intro k.
  rewrite (nateqS_eq _ _ (cntLtWin_cntGen pinAt (64 * 64) 1%nat k)).
  rewrite (nateqS_eq _ _ (cntGen_ext
    (fun n => Nat.ltb (blockVal pinAt 1%nat n) k) (fun n => Nat.ltb (pinAt n) k) (64 * 64)
    (fun n Hn => blockVal_1_lt pinAt n k))).
  rewrite (nateqS_eq _ _ (cntGen_concat_segs (fun n => Nat.ltb (pinAt n) k) 64 64)).
  apply nateqS_intro.
  apply (fold_right_nat_list_eq
    (fun s acc => (cntL (fun x => Nat.ltb x k) (pinSeg s) + acc)%nat)
    (fun s acc => (cntGen (fun n => Nat.ltb (pinAt (64 * s + n)) k) 64 + acc)%nat)
    0%nat (seq 0%nat 64)).
  intros s acc. cbn beta.
  rewrite (nateqS_eq _ _ (pin_step_eq_lt s k)).
  reflexivity.
Defined.

Lemma pin_cert : StreamCert pinAt.
Proof.
  apply mkStreamCert. intro n.
  exact (clamp_range (Z.modulo (Z.div (nth n pows16 1%Z * pinNum) (Z.pos pinDen)) 16%Z)).
Defined.

Definition pin_stats : StatFace pinAt (64 * 64) 1%nat :=
  certified_stats_sound pinAt pin_cert (64 * 64) 1%nat
    (ltac:(lia))
    (ltac:(lia)).

(* ---------------------------------------------------------------- *)
(* Section K.  Consolidated batch computation and count print        *)
(*                                                                   *)
(* One vm_compute evaluates all 64 certified segments once (let-bound*)
(* so the pin table and the pows16 table are shared across every     *)
(* derived print); the 16 per-digit count vectors, their Q frequency *)
(* faces, the 17 grid counts and the grid maximum are all derived    *)
(* from that single shared computation.  All totals are certified    *)
(* equal to the engine statistics by pinDigitTotal_eq and            *)
(* pinLtTotal_eq.                                                    *)
(* ---------------------------------------------------------------- *)

Eval vm_compute in (snd cnPair).

Eval vm_compute in
  let segs := map pinSeg (seq 0 64) in
  let digcnt := fun d => Z.of_nat (fold_right (fun l acc => (cntL (fun x => Nat.eqb x d) l + acc)%nat) 0%nat segs) in
  let gridcnt := fun j => Z.of_nat (fold_right (fun l acc => (cntL (fun x => Nat.ltb x j) l + acc)%nat) 0%nat segs) in
  (segs,
   map digcnt (seq 0 16),
   map (fun d => Qmake (digcnt d) (Pos.of_nat (64 * 64))) (seq 0 16),
   map gridcnt (seq 0 17),
   fold_right (fun j acc =>
     qmax2 (Qabs (Qmake (gridcnt j) (Pos.of_nat (64 * 64))
                 - Qmake (Z.of_nat j) (pospow16 1))) acc)
     0%Q (seq 0 17)).

(* Section L.  Certified pin faces and assumption audit               *)
(* ---------------------------------------------------------------- *)

Lemma pinDigitTotal_le : forall d : nat, NatLeS (pinDigitTotal d) (64 * 64).
Proof.
  intro d.
  rewrite (nateqS_eq _ _ (pinDigitTotal_eq d)).
  apply countDigit_le.
Defined.

Theorem pin_table_sound : forall d : nat,
  prod (NatLeS 0%nat (pinDigitTotal d)) (NatLeS (pinDigitTotal d) (64 * 64)).
Proof.
  intro d. split.
  - apply natleS_intro. apply Nat.le_0_l.
  - apply pinDigitTotal_le.
Defined.

Definition pin_freq_face (d : nat) :
  prod (QleS 0 (freqDigit pinAt (64 * 64) d)) (QleS (freqDigit pinAt (64 * 64) d) 1) :=
  sf_freq_digit pinAt (64 * 64) 1%nat pin_stats d.

Definition pin_freq_block_face (w : nat) :
  prod (QleS 0 (freqBlock pinAt (64 * 64) 1%nat w))
       (QleS (freqBlock pinAt (64 * 64) 1%nat w) 1) :=
  sf_freq_block pinAt (64 * 64) 1%nat pin_stats w.

Definition pin_dev_block_face (w : nat) :
  prod (QleS 0 (devBlock pinAt (64 * 64) 1%nat w))
       (QleS (devBlock pinAt (64 * 64) 1%nat w) (1 - q16inv 1%nat)) :=
  sf_dev_block pinAt (64 * 64) 1%nat pin_stats w.

Definition pin_star_face :
  prod (QleS 0 (starDev pinAt (64 * 64) 1%nat))
       (QleS (starDev pinAt (64 * 64) 1%nat) (1 - q16inv 1%nat)) :=
  sf_star pinAt (64 * 64) 1%nat pin_stats.

Definition pin_grid_face (j : nat) : (j <= npow16 1%nat)%nat ->
  prod (QleS 0 (devGrid pinAt (64 * 64) 1%nat j))
       (QleS (devGrid pinAt (64 * 64) 1%nat j) 1) :=
  sf_dev_grid pinAt (64 * 64) 1%nat pin_stats j.

Definition pin_full_face :
  prod (QleS 0 (fullDev pinAt (64 * 64) 1%nat))
       (QleS (fullDev pinAt (64 * 64) 1%nat) 1) :=
  sf_full pinAt (64 * 64) 1%nat pin_stats.

Definition pin_remainder_face (d : nat) (K2 : nat) : (64 * 64 <= K2)%nat ->
  QleS (Qabs (freqDigit pinAt K2 d - freqDigit pinAt (64 * 64) d)) (remBound (64 * 64) K2) :=
  sf_remainder pinAt (64 * 64) 1%nat pin_stats d K2.

Print Assumptions certified_stats_sound.
Print Assumptions window_geo_mu_twoinone.
Print Assumptions win_index_unique.
Print Assumptions win_verdict_agree.
Print Assumptions starDev_remainder.
Print Assumptions fullDev_remainder.
Print Assumptions srcStream_cert.
Print Assumptions pin_table_sound.
Print Assumptions pin_stats.

(* ---------------------------------------------------------------- *)
(* Section M.  Separate extraction of the statistics functions        *)
(* ---------------------------------------------------------------- *)

Separate Extraction
  zpow16 npow16 pospow16 q16n q16inv qpowQ
  cntGen cntL countDigit blockVal countBlock cntLtWin
  freqDigit freqBlock devBlock devGrid qmax2
  devMaxAux starDev gridMaxAux fullDev remBound
  hexAtZ segDigits pinSeg pinDigitTotal pinLtTotal.
