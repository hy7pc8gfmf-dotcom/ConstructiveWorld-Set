(* ========================================================================= *)
(* Mission.        First true-pi consumption face of the certified           *)
(*                 statistics engine: the BBP stream carrier piStream        *)
(*                 (hexDigitAt shifted to zero-based positions), the         *)
(*                 StreamCert pi_cert, the StatFace pi_stats at K = 512,     *)
(*                 the eight engine interval faces, the one-shot shared      *)
(*                 BBP truncation window at cutoff K0 = 527 read through     *)
(*                 a division-free Horner pair with the sequential clamped   *)
(*                 head piAt, the segment-to-counter bridges                 *)
(*                 piCountTotal_eq and piLtTotal_eq, the consolidated        *)
(*                 run-statistics battery with its certified maximum, the    *)
(*                 twelve-position pinned cross face against the pn3 window  *)
(*                 decisions, the retired direct-stream K_A = 64 face        *)
(*                 (pilot-reading annotation only), the three prediction     *)
(*                 annotation faces, the published-mu                        *)
(*                 forbidden-run reference row, the assumption audit, and    *)
(*                 the separate extraction of the pi statistics machinery.   *)
(* Dependencies.   pn3_hex_extractor (hexDigitAt, window theorems, pinned    *)
(*                 digits); pn5cs_windows (certified_stats_sound, StatFace); *)
(*                 pn5cs_intervals; pn5cs_extractor (StreamCert,             *)
(*                 clamp_range); pn5cs_counts (counters, statistics);        *)
(*                 pn5cs_base (Set carriers, powers of sixteen);             *)
(*                 pn6_run_stats_lib (run statistics, prediction faces);     *)
(*                 C0_SetOrderQ; Stdlib Bool, PeanoNat, NArith, ZArith,      *)
(*                 QArith, Qabs, Qminmax, Lia, Lqa, List, Extraction.        *)
(* References.     Bailey-Borwein-Plouffe, Math. Comp. 66, 903-913;          *)
(*                 zt95__bbp_new_bracket_faces mu anchor (mu_zz_published);  *)
(*                 pn16_assembly_header conditional-consumption note;        *)
(*                 pn6_run_stats_lib registered window semantics.            *)
(* Downgrade.      Honest K downgrade 4096 -> 512, batch                     *)
(*                 T6ENG-PR-20261231-01 heavy-piece verdict: the K = 4096    *)
(*                 shared-table Horner+vm battery missed the 1500 s compile  *)
(*                 cap and the 5400 s long-window cap (three cap-kill runs,  *)
(*                 zero .vo); the pin is re-cast at K = 512.  The            *)
(*                 4096-window readings are python-side pilot readings       *)
(*                 (logs/readings_pi.out), not certificate inputs.           *)
(*                 F-face demotion, batch T6ENG-PR-20261231-02: the          *)
(*                 direct-stream K_A = 64 certificate statements are         *)
(*                 retired as a pilot-reading annotation face (Section F);   *)
(*                 the Z.div bitwise fallback of the numBz hexDigitAt        *)
(*                 division chain is K-independent and exceeds the compile   *)
(*                 budget at every tier, so the direct battery is not        *)
(*                 stated; the certified statistics face rides the piAt      *)
(*                 shared table (Section E) anchored by the F7 cross.        *)
(* Constructivity. Honesty frame: the statistics below are statistics of     *)
(*                 the BBP stream values, the flow hexDigitAt defines;       *)
(*                 reading them as hex digits of pi rides the BBP-pi         *)
(*                 agreement premise stated-not-discharged                   *)
(*                 (pn16_assembly_header.v:25; pn3_bbp_formula.v:943-950),   *)
(*                 so no pi-normality claim is made anywhere.  The           *)
(*                 published-mu row and the prediction reference columns     *)
(*                 are annotation only and are never inputs of any           *)
(*                 certificate.  Positions beyond the built digit list       *)
(*                 read the nth default zero (pn6 registered window          *)
(*                 semantics); the scan fuel 16 exceeds every witnessed      *)
(*                 run (certified max 3 at the 512 window), and a run        *)
(*                 reaching the fuel cap would report 17 and fail the        *)
(*                 verdict table.  Zero assumption imports, zero Prop        *)
(*                 statement faces, zero Obj.magic; proofs end Defined.      *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes           *)
(*                   -Q <sandbox root> "" pn5cs_pi_pin.v                     *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Qminmax Lia Lqa List.
From Stdlib Require Import Extraction.
Require Import C0_SetOrderQ pn3_hex_extractor pn5cs_base pn5cs_counts pn5cs_intervals.
Require Import pn5cs_extractor pn5cs_windows pn6_run_stats_lib.

Open Scope Q_scope.

(* -- *)
(* Section A.  The BBP stream carrier                                 *)
(*                                                                    *)
(* piStream is the zero-based carrier of the BBP stream: position n   *)
(* carries hexDigitAt (S n), the BBP window decision at stream        *)
(* position n + 1.  The statistics of this leaf are statistics of     *)
(* these BBP stream values; the reading "hex digits of pi" rides the  *)
(* BBP-pi agreement premise stated-not-discharged (see the header),   *)
(* so nothing here claims pi-normality.                               *)
(* -- *)

Definition piStream (n : nat) : nat := hexDigitAt (S n).

Lemma piStream_le15 : forall n : nat, NatLeS (piStream n) 15%nat.
Proof.
  intro n. unfold piStream.
  apply natleS_intro.
  destruct (hexDigitAt_window (S n)) as [_ Hlt]. lia.
Defined.

Lemma pi_cert : StreamCert piStream.
Proof.
  apply mkStreamCert. exact piStream_le15.
Defined.

Definition pi_stats : StatFace piStream 512%nat 1%nat :=
  certified_stats_sound piStream pi_cert 512%nat 1%nat
    (ltac:(lia)) (ltac:(lia)).

(* -- *)
(* Section B.  The eight certified engine interval faces              *)
(* -- *)

Definition pi_cnt_face (d : nat) :
  prod (NatLeS 0%nat (countDigit piStream 512%nat d))
       (NatLeS (countDigit piStream 512%nat d) 512%nat) :=
  sf_cnt_digit piStream 512%nat 1%nat pi_stats d.

Definition pi_freq_face (d : nat) :
  prod (QleS 0 (freqDigit piStream 512%nat d))
       (QleS (freqDigit piStream 512%nat d) 1) :=
  sf_freq_digit piStream 512%nat 1%nat pi_stats d.

Definition pi_freq_block_face (w : nat) :
  prod (QleS 0 (freqBlock piStream 512%nat 1%nat w))
       (QleS (freqBlock piStream 512%nat 1%nat w) 1) :=
  sf_freq_block piStream 512%nat 1%nat pi_stats w.

Definition pi_dev_block_face (w : nat) :
  prod (QleS 0 (devBlock piStream 512%nat 1%nat w))
       (QleS (devBlock piStream 512%nat 1%nat w) (1 - q16inv 1%nat)) :=
  sf_dev_block piStream 512%nat 1%nat pi_stats w.

Definition pi_star_face :
  prod (QleS 0 (starDev piStream 512%nat 1%nat))
       (QleS (starDev piStream 512%nat 1%nat) (1 - q16inv 1%nat)) :=
  sf_star piStream 512%nat 1%nat pi_stats.

Definition pi_grid_face (j : nat) : (j <= npow16 1%nat)%nat ->
  prod (QleS 0 (devGrid piStream 512%nat 1%nat j))
       (QleS (devGrid piStream 512%nat 1%nat j) 1) :=
  sf_dev_grid piStream 512%nat 1%nat pi_stats j.

Definition pi_full_face :
  prod (QleS 0 (fullDev piStream 512%nat 1%nat))
       (QleS (fullDev piStream 512%nat 1%nat) 1) :=
  sf_full piStream 512%nat 1%nat pi_stats.

Definition pi_remainder_face (d : nat) (K2 : nat) : (512 <= K2)%nat ->
  QleS (Qabs (freqDigit piStream K2 d - freqDigit piStream 512%nat d))
       (remBound 512%nat K2) :=
  sf_remainder piStream 512%nat 1%nat pi_stats d K2.

(* -- *)
(* Section C.  One-shot shared window and the sequential reading head *)
(*                                                                    *)
(* The per-position windows of hexDigitAt unify into one shared       *)
(* truncation: at cutoff K0 = 512 + 15 the registered 15-term tail    *)
(* margin is maximal, and the rational B = numBz 527 0 / denBz 527    *)
(* is the scaled BBP window sum 16^0 * (first 527 terms) over the     *)
(* common denominator, that is the truncated BBP value itself.  The   *)
(* window pair is carried in division-free Horner form: piAccP k =    *)
(* (g_k, p_k) runs the numerator g_k = sum_{i<k} 16^(k-1-i) * Wz i *  *)
(* p_k / Dz i over the running product p_k of Dz 0 .. Dz (k-1),       *)
(* multiplying by 16 * Dz k' and adding Wz k' * p_k' at each step;    *)
(* the identities denBz_piWin and numBz_piWinNum below certify that   *)
(* (g_K0, 16^(K0-1) * p_K0) represents the same rational B as the     *)
(* numBz / denBz window pair.  The Horner form was introduced at the  *)
(* retired K = 4096 scale, where the direct numBz / denBz build       *)
(* multiplies two gigabyte-scale accumulator chains (~17 GB of        *)
(* intermediate allocation at cutoff 4111, a 617-kilobit window) and  *)
(* misses the compile caps; the same division-free mechanism is       *)
(* retained unchanged at cutoff 527, where it carries the 512 window  *)
(* with two orders of magnitude less arithmetic.  The reading head    *)
(* piDigitsC walks the truncation sequentially (quotient digit, then  *)
(* sixteen times the remainder); every consed digit is clamped        *)
(* through the Z.min 15 / Z.max 0 window and clamp_range certifies    *)
(* the StreamCert over the head.  The digit walk avoids Z.div and     *)
(* Z.modulo entirely: in this Rocq 9.3 build those reduce through a   *)
(* per-bit fallback whose cost grows with the numerator bit length,   *)
(* measured inaccessibly slow at the retired 617-kilobit window       *)
(* scale; the search rides Z.leb and Z.mul, both VM-primitive fast.   *)
(* The digit list is built once per consumer through a single let     *)
(* binding (Section E); positions beyond it read the nth default      *)
(* zero per the pn6 registered window semantics.  Full-window         *)
(* agreement between piAt and the per-position windows is pinned on   *)
(* the twelve-position cross (Section E) and is otherwise neither     *)
(* claimed nor discharged.                                            *)
(* -- *)

Fixpoint sumK (k : nat) : nat :=
  match k with
  | O => 0%nat
  | S k' => (sumK k' + k')%nat
  end.

Fixpoint piAccP (k : nat) : prod Z Z :=
  match k with
  | O => (0%Z, 1%Z)
  | S k' =>
      let gp := piAccP k' in
      (fst gp * 16 * Dz k' + Wz k' * snd gp, snd gp * Dz k')%Z
  end.

Definition piWinNum : Z := fst (piAccP 527%nat).
Definition piWinDen : Z := (pow16z 526%nat * snd (piAccP 527%nat))%Z.

(* Division-free digit search: the largest d in [lo, hi) with
   d * den <= w, by fuel-bounded binary search over Z.leb / Z.mul;
   fuel 5 covers the full [0, 16) range with one halving to spare. *)
Fixpoint piDigSearch (den w : Z) (fuel lo hi : nat) : nat :=
  match fuel with
  | O => lo
  | S f =>
      let mid := Nat.div2 (lo + hi) in
      if Z.leb ((Z.of_nat mid * den)%Z) w
      then piDigSearch den w f mid hi
      else piDigSearch den w f lo mid
  end.

Definition piDigAt (den w : Z) : nat := piDigSearch den w 5%nat 0%nat 16%nat.

(* Sequential digit walk, division-free: the digit is the search result
   over [0, 16) against the current window; the window is multiplied by
   sixteen after subtracting the digit's share.  The first step searches
   num directly (the integer part of the carried truncation is below
   sixteen); every later step operates on the sixteen-fold of the
   previous window remainder. *)
Fixpoint piDigitsC (num den : Z) (k : nat) : list nat :=
  match k with
  | O => nil
  | S k' =>
      let d0 := piDigAt den num in
      cons (Z.to_nat (Z.min 15%Z (Z.max 0%Z (Z.of_nat d0))))
           (piDigitsC (Z.mul 16%Z (num - (Z.of_nat d0 * den)%Z)%Z) den k')
  end.

Definition piDigits : list nat := piDigitsC piWinNum piWinDen 528%nat.
Definition piDigitsAt (n : nat) : nat := nth n piDigits 0%nat.
Definition piAt : nat -> nat := piDigitsAt.

(* Reflexivity-backed one-step equations (kernel conversion each). *)
Lemma sumK_0 : sumK 0 = 0%nat.
Proof. reflexivity. Defined.

Lemma sumK_S : forall k : nat, sumK (S k) = (sumK k + k)%nat.
Proof. reflexivity. Defined.

Lemma pow16z_0 : pow16z 0 = 1%Z.
Proof. reflexivity. Defined.

Lemma pow16z_S : forall k : nat, pow16z (S k) = (16 * pow16z k)%Z.
Proof. reflexivity. Defined.

Lemma denBz_S : forall k : nat, (denBz (S k) = denBz k * Fz k)%Z.
Proof. reflexivity. Defined.

Lemma Fz_eval : forall k : nat, Fz k = (pow16z k * Dz k)%Z.
Proof. reflexivity. Defined.

Lemma numBz_S : forall k : nat,
  (numBz (S k) 0 = numBz k 0 * Fz k + pow16z 0 * Wz k * denBz k)%Z.
Proof. reflexivity. Defined.

Lemma piAccP_fst : forall k : nat,
  fst (piAccP (S k)) = (fst (piAccP k) * 16 * Dz k + Wz k * snd (piAccP k))%Z.
Proof. reflexivity. Defined.

Lemma piAccP_snd : forall k : nat, snd (piAccP (S k)) = (snd (piAccP k) * Dz k)%Z.
Proof. reflexivity. Defined.

Lemma sigma_ge : forall k : nat, (k <= S (sumK k))%nat.
Proof.
  induction k as [|k IH].
  - rewrite sumK_0. lia.
  - rewrite sumK_S. lia.
Defined.

Lemma pow16z_add : forall a b : nat, pow16z (a + b) = (pow16z a * pow16z b)%Z.
Proof.
  induction a as [|a IH]; intros b.
  - rewrite Nat.add_0_l. rewrite pow16z_0. ring.
  - rewrite Nat.add_succ_l.
    rewrite (pow16z_S (a + b)).
    rewrite (pow16z_S a).
    rewrite IH. ring.
Defined.

(* Truncation identity, denominator: denBz K is 16^sigma(K) times the  *)
(* running product carried by the fold.                               *)
Lemma denBz_piWin : forall k : nat, denBz k = (pow16z (sumK k) * snd (piAccP k))%Z.
Proof.
  induction k as [|k IH].
  - reflexivity.
  - rewrite denBz_S. rewrite Fz_eval. rewrite sumK_S. rewrite piAccP_snd.
    rewrite IH. rewrite pow16z_add. ring.
Defined.

(* Truncation identity, numerator: numBz K 0 is 16^(sigma(K)+1-K)      *)
(* times the Horner numerator.  Together with denBz_piWin this        *)
(* certifies that the carried pair represents the same rational as    *)
(* the numBz / denBz window pair at the shared cutoff.                *)
Lemma numBz_piWinNum : forall k : nat,
  (numBz k 0 * pow16z k)%Z = (pow16z (S (sumK k)) * fst (piAccP k))%Z.
Proof.
  induction k as [|k IH].
  - reflexivity.
  - pose proof (sigma_ge k) as Hsg.
    pose proof (denBz_piWin k) as Hdw.
    rewrite numBz_S. rewrite Fz_eval. rewrite pow16z_0. rewrite Hdw.
    rewrite pow16z_S.
    rewrite sumK_S. rewrite piAccP_fst.
    rewrite pow16z_S.
    rewrite (pow16z_add (sumK k) k).
    replace (numBz k 0 * (pow16z k * Dz k))%Z
      with ((numBz k 0 * pow16z k) * Dz k)%Z by ring.
    rewrite IH.
    rewrite pow16z_S.
    ring.
Defined.

Lemma piDigitsC_eq : forall (num den : Z) (k : nat),
  piDigitsC num den (S k) =
  cons (Z.to_nat (Z.min 15%Z (Z.max 0%Z (Z.of_nat (piDigAt den num)))))
       (piDigitsC (Z.mul 16%Z
          (num - (Z.of_nat (piDigAt den num) * den)%Z)) den k).
Proof. reflexivity. Defined.

Lemma nth_cons_head : forall (A : Type) (x y : A) (l : list A),
  nth 0 (x :: l) y = x.
Proof. reflexivity. Defined.

Lemma nth_cons_tail : forall (A : Type) (n : nat) (x y : A) (l : list A),
  nth (S n) (x :: l) y = nth n l y.
Proof. reflexivity. Defined.

Lemma piDigitsC_length : forall (k : nat) (num den : Z),
  length (piDigitsC num den k) = k.
Proof.
  induction k as [|k IH]; intros num den.
  - reflexivity.
  - rewrite piDigitsC_eq. cbn [length]. rewrite IH. reflexivity.
Defined.

Lemma piDigitsC_nth_le15 : forall (k : nat) (num den : Z) (n : nat),
  (n < k)%nat -> NatLeS (nth n (piDigitsC num den k) 0%nat) 15%nat.
Proof.
  induction k as [|k IH]; intros num den n Hn.
  - exfalso. lia.
  - destruct n as [|n'].
    + rewrite piDigitsC_eq. rewrite nth_cons_head. apply clamp_range.
    + rewrite piDigitsC_eq. rewrite nth_cons_tail.
      apply (IH (Z.mul 16%Z
        (num - (Z.of_nat (piDigAt den num) * den)%Z)) den n').
      lia.
Defined.

Lemma piAt_le15 : forall n : nat, NatLeS (piAt n) 15%nat.
Proof.
  intro n. unfold piAt, piDigitsAt, piDigits.
  apply natleS_intro.
  destruct (Nat.lt_ge_cases n 528%nat) as [Hlt | Hge].
  - pose proof (piDigitsC_nth_le15 528%nat piWinNum piWinDen n Hlt) as Hx.
    pose proof (natleS_le _ _ Hx). exact H.
  - rewrite nth_overflow.
    + apply Nat.le_0_l.
    + rewrite piDigitsC_length. exact Hge.
Defined.

Lemma piAt_cert : StreamCert piAt.
Proof.
  apply mkStreamCert. exact piAt_le15.
Defined.

Definition piAt_stats : StatFace piAt 512%nat 1%nat :=
  certified_stats_sound piAt piAt_cert 512%nat 1%nat
    (ltac:(lia)) (ltac:(lia)).

(* -- *)
(* Section D.  Segment-to-counter bridges (pn5cs_pin isomorphic)      *)
(*                                                                    *)
(* piCountTotal and piLtTotal fold the 8 certified 64-position        *)
(* segments (512 = 8 x 64); the bridges below certify every folded    *)
(* total against the engine statistics countDigit and cntLtWin.  The  *)
(* segments are never materialized: the certified statistics ride     *)
(* certified_stats_sound and these symbolic bridges.                  *)
(* -- *)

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

Lemma fold_right_nat_list_eq :
  forall (f g : nat -> nat -> nat) (a : nat) (l : list nat),
  (forall x acc : nat, f x acc = g x acc) ->
  fold_right f a l = fold_right g a l.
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
  fold_right (fun l acc => (cntL g l + acc)%nat) 0%nat
             (map (fun j => seq (W * j) W) (seq s m))
  = fold_right (fun j acc => (cntGen (fun n => (g (W * j + n))%nat) W + acc)%nat)
               0%nat (seq s m).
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
         (fold_right
            (fun j acc => (cntGen (fun n => (g (W * j + n))%nat) W + acc)%nat)
            0%nat (seq 0%nat m)).
Proof.
  intros g W m.
  rewrite (nateqS_eq _ _ (cntGen_seq0 g (W * m))).
  rewrite seq_concat_segs.
  rewrite (nateqS_eq _ _
    (cntL_concat g (map (fun j => seq (W * j) W) (seq 0%nat m)))).
  apply nateqS_intro.
  apply (fold_right_cntL_seq g W m 0%nat).
Defined.

Definition piSeg (j : nat) : list nat := map piAt (seq (64 * j) 64).

Definition piCountTotal (d : nat) : nat :=
  fold_right (fun j acc => (cntL (fun x => Nat.eqb x d) (piSeg j) + acc)%nat)
             0%nat (seq 0%nat 8).

Definition piLtTotal (j : nat) : nat :=
  fold_right (fun k acc => (cntL (fun x => Nat.ltb x j) (piSeg k) + acc)%nat)
             0%nat (seq 0%nat 8).

Lemma pi_step_eq : forall (d j : nat),
  NatEqS (cntGen (fun n => Nat.eqb (piAt ((64 * j + n)%nat)) d) 64)
         (cntL (fun x => Nat.eqb x d) (piSeg j)).
Proof.
  intros d j. unfold piSeg.
  apply (cntL_comp_seq (fun x => Nat.eqb x d) piAt 64 (64 * j)).
Defined.

Lemma pi_step_eq_lt : forall (j k : nat),
  NatEqS (cntGen (fun n => Nat.ltb (piAt ((64 * j + n)%nat)) k) 64)
         (cntL (fun x => Nat.ltb x k) (piSeg j)).
Proof.
  intros j k. unfold piSeg.
  apply (cntL_comp_seq (fun x => Nat.ltb x k) piAt 64 (64 * j)).
Defined.

Lemma piCountTotal_eq : forall d : nat,
  NatEqS (piCountTotal d) (countDigit piAt (64 * 8) d).
Proof.
  intro d.
  rewrite (nateqS_eq _ _ (countDigit_cntGen piAt (64 * 8) d)).
  rewrite (nateqS_eq _ _
    (cntGen_concat_segs (fun n => Nat.eqb (piAt n) d) 64 8)).
  apply nateqS_intro.
  apply (fold_right_nat_list_eq
    (fun j acc => (cntL (fun x => Nat.eqb x d) (piSeg j) + acc)%nat)
    (fun j acc => (cntGen (fun n => Nat.eqb (piAt (64 * j + n)) d) 64 + acc)%nat)
    0%nat (seq 0%nat 8)).
  intros j acc. cbn beta.
  rewrite (nateqS_eq _ _ (pi_step_eq d j)).
  reflexivity.
Defined.

Lemma blockVal_1_lt : forall (dAt : nat -> nat) (n k : nat),
  BoolEq (Nat.ltb (blockVal dAt 1%nat n) k) (Nat.ltb (dAt n) k).
Proof.
  intros dAt n k.
  pose proof (nateqS_eq _ _ (blockVal_1 dAt n)) as Heq.
  rewrite Heq. exact (booleq_refl _).
Defined.

Lemma piLtTotal_eq : forall k : nat,
  NatEqS (piLtTotal k) (cntLtWin piAt (64 * 8) 1%nat k).
Proof.
  intro k.
  rewrite (nateqS_eq _ _ (cntLtWin_cntGen piAt (64 * 8) 1%nat k)).
  rewrite (nateqS_eq _ _ (cntGen_ext
    (fun n => Nat.ltb (blockVal piAt 1%nat n) k)
    (fun n => Nat.ltb (piAt n) k) (64 * 8)
    (fun n Hn => blockVal_1_lt piAt n k))).
  rewrite (nateqS_eq _ _
    (cntGen_concat_segs (fun n => Nat.ltb (piAt n) k) 64 8)).
  apply nateqS_intro.
  apply (fold_right_nat_list_eq
    (fun s acc => (cntL (fun x => Nat.ltb x k) (piSeg s) + acc)%nat)
    (fun s acc => (cntGen (fun n => Nat.ltb (piAt (64 * s + n)) k) 64 + acc)%nat)
    0%nat (seq 0%nat 8)).
  intros s acc. cbn beta.
  rewrite (nateqS_eq _ _ (pi_step_eq_lt s k)).
  reflexivity.
Defined.

Lemma piCountTotal_le : forall d : nat, NatLeS (piCountTotal d) (64 * 8).
Proof.
  intro d.
  rewrite (nateqS_eq _ _ (piCountTotal_eq d)).
  apply countDigit_le.
Defined.

Theorem pi_table_sound : forall d : nat,
  prod (NatLeS 0%nat (piCountTotal d)) (NatLeS (piCountTotal d) (64 * 8)).
Proof.
  intro d. split.
  - apply natleS_intro. apply Nat.le_0_l.
  - apply piCountTotal_le.
Defined.

(* -- *)
(* Section E.  The consolidated battery and the certified run faces   *)
(*                                                                    *)
(* ONE let binding builds the Horner pair and the digit list once;    *)
(* the twelve-position cross against the pn3 window decisions, the    *)
(* exhaustive run verdict table at the witnessed maximum over the     *)
(* 512 window, and the witness equation close in a single             *)
(* vm_compute.  Every certified face below projects from that one     *)
(* lemma through andb_true_iff, so the kernel never recomputes the    *)
(* table.  The statistics computed here are statistics of the BBP     *)
(* stream values carried by piAt (the shared-truncation reading of    *)
(* the flow hexDigitAt defines; pinned equal to it on the             *)
(* twelve-position cross).  The 512-window maximum 3 at position 7    *)
(* is witnessed in-Rocq; the retired 4096-window readings (max 4 at   *)
(* 1665) are python-side pilot readings (logs/readings_pi.out), not   *)
(* certificate inputs.                                                *)
(* -- *)

Lemma pi_battery_true :
  let hp := piAccP 527%nat in
  let dg := piDigitsC (fst hp) (pow16z 526%nat * snd hp) 528%nat in
  andb
    (forallb (fun i => Nat.eqb (nth i dg 0%nat) (hexDigitAt (S i)))
             (seq 0%nat 12))
    (andb (checkAllRuns (fun n => nth n dg 0%nat) 512%nat 16%nat 3%nat)
          (Nat.eqb (runLenAt (fun n => nth n dg 0%nat) 7%nat 16%nat)
                   3%nat))
  = true.
Proof. vm_compute. reflexivity. Defined.

Lemma pi_battery_split :
  andb
    (forallb (fun i => Nat.eqb (piAt i) (piStream i)) (seq 0%nat 12))
    (andb (checkAllRuns piAt 512%nat 16%nat 3%nat)
          (Nat.eqb (runLenAt piAt 7%nat 16%nat) 3%nat))
  = true.
Proof. exact pi_battery_true. Defined.

Lemma pi_cross_true :
  forallb (fun i => Nat.eqb (piAt i) (piStream i)) (seq 0%nat 12) = true.
Proof.
  exact (proj1 (proj1 (andb_true_iff _ _) pi_battery_split)).
Defined.

Lemma pi_check_runs : checkAllRuns piAt 512%nat 16%nat 3%nat = true.
Proof.
  exact (proj1
           (proj1 (andb_true_iff _ _)
                  (proj2 (proj1 (andb_true_iff _ _) pi_battery_split)))).
Defined.

Lemma pi_witness_run : runLenAt piAt 7%nat 16%nat = 3%nat.
Proof.
  apply Nat.eqb_eq.
  exact (proj2
           (proj1 (andb_true_iff _ _)
                  (proj2 (proj1 (andb_true_iff _ _) pi_battery_split)))).
Defined.

Lemma pi_cross12 : forall i : nat, (i < 12)%nat -> piAt i = piStream i.
Proof.
  intros i Hi. pose proof pi_cross_true as H.
  rewrite forallb_forall in H.
  apply Nat.eqb_eq. apply (H i). apply in_seq. lia.
Defined.

Definition pi_max_cert :
  BoolEq (Nat.eqb (maxRunUpto piAt 512%nat 16%nat) 3%nat) true :=
  stats_sound_max piAt 512%nat 16%nat 3%nat 7%nat 16%nat
    pi_check_runs pi_witness_run (ltac:(lia)) (Nat.le_refl 16%nat).

Definition pi_counts_cert (L : nat) :
  BoolEq (Nat.eqb (countRunsGe piAt 512%nat L 16%nat)
                  (length (filter (fun b : bool => b)
                                  (verdictTable piAt 512%nat L 16%nat))))
         true :=
  stats_sound_counts piAt 512%nat L 16%nat.

Definition pi_records_sorted :
  BoolEq (recordsSortedB (recordList piAt 512%nat 16%nat)) true :=
  stats_sound_records_sorted piAt 512%nat 16%nat.

Definition pi_records_witnessed :
  BoolEq (recordsWitnessedB piAt 16%nat (recordList piAt 512%nat 16%nat))
         true :=
  stats_sound_records_witnessed piAt 512%nat 16%nat.

Definition pi_records_covered :
  BoolEq (recordsCoverB piAt 512%nat 16%nat
                        (recordList piAt 512%nat 16%nat)) true :=
  stats_sound_records_covered piAt 512%nat 16%nat.

(* Twelve-position pinned cross corroboration: the shared-truncation  *)
(* reading reproduces the twelve pinned pn3 window decisions          *)
(* 3, 2, 4, 3, F, 6, A, 8, 8, 8, 5, A.  vm-pinned equivalence on the  *)
(* twelve-window only; full-window agreement is not claimed.          *)
Definition pi_digits_12 : list nat := map piAt (seq 0%nat 12).

Lemma pi_digits_12_pinned :
  pi_digits_12
  = (3 :: 2 :: 4 :: 3 :: 15 :: 6 :: 10 :: 8 :: 8 :: 8 :: 5 :: 10 :: nil)%nat.
Proof.
  unfold pi_digits_12.
  change (map piAt (seq 0%nat 12)) with
    (piAt 0%nat :: piAt 1%nat :: piAt 2%nat :: piAt 3%nat :: piAt 4%nat ::
     piAt 5%nat :: piAt 6%nat :: piAt 7%nat :: piAt 8%nat :: piAt 9%nat ::
     piAt 10%nat :: piAt 11%nat :: nil)%nat.
  rewrite (pi_cross12 0%nat (ltac:(lia))).
  rewrite (pi_cross12 1%nat (ltac:(lia))).
  rewrite (pi_cross12 2%nat (ltac:(lia))).
  rewrite (pi_cross12 3%nat (ltac:(lia))).
  rewrite (pi_cross12 4%nat (ltac:(lia))).
  rewrite (pi_cross12 5%nat (ltac:(lia))).
  rewrite (pi_cross12 6%nat (ltac:(lia))).
  rewrite (pi_cross12 7%nat (ltac:(lia))).
  rewrite (pi_cross12 8%nat (ltac:(lia))).
  rewrite (pi_cross12 9%nat (ltac:(lia))).
  rewrite (pi_cross12 10%nat (ltac:(lia))).
  rewrite (pi_cross12 11%nat (ltac:(lia))).
  unfold piStream.
  rewrite hexDigitAt_1, hexDigitAt_2, hexDigitAt_3, hexDigitAt_4,
          hexDigitAt_5, hexDigitAt_6, hexDigitAt_7, hexDigitAt_8,
          hexDigitAt_9, hexDigitAt_10, hexDigitAt_11, hexDigitAt_12.
  reflexivity.
Defined.

(* -- *)
(* Section F.  Direct-stream face at K_A = 64 (annotation only)       *)
(*                                                                    *)
(* DIRECT-STREAM CERTIFICATE FACE RETIRED, batch                      *)
(* T6ENG-PR-20261231-02 F-correction: the Z.div bitwise fallback in   *)
(* the numBz hexDigitAt division chain makes any K tier exceed the    *)
(* compile budget (the fallback is K-independent; it was measured     *)
(* beyond the cap on the scratch hdiv95 probe and on the direct-run   *)
(* compile attempts of this leaf), so no direct-stream battery is     *)
(* stated here.  The certified statistics face rides the piAt shared  *)
(* table (Section E), anchored to the direct stream by the            *)
(* twelve-position cross (F7).  Python pilot readings for the direct  *)
(* stream are in logs/readings_pi.out and are never certificate       *)
(* inputs.  This is an honest demotion to a pilot-reading annotation  *)
(* face, not a deletion of the direct-stream semantics.               *)
(* -- *)

(* -- *)
(* Section G.  Three prediction comparison faces (annotation only)    *)
(*                                                                    *)
(* DEFINITION FACES, NOT CERTIFICATES: the measured columns ride the  *)
(* certified run machinery (maxRunUpto, recordList, countRunsGe,      *)
(* avgGap, closePairs) over the shared-table stream; the reference    *)
(* columns (exact-Q log16 rows, spacing ratios, gap rows) are         *)
(* annotation in the sense registered at pn6_run_stats_lib.v:536-542  *)
(* and are never inputs of any certificate in this leaf.  At K = 512  *)
(* the certified shared window is 512; the grid rows 1024 and 4096    *)
(* lie beyond it and their measured columns would read the nth        *)
(* default zero past position 528 (pn6 registered window semantics),  *)
(* so the 4096-window rows are python-side pilot readings             *)
(* (logs/readings_pi.out), not certificate inputs.  The rows below    *)
(* feed the E-line experiment loop; no normality claim is made or     *)
(* implied.                                                           *)
(* -- *)

Definition pi_pred_grid : list (nat * Q) :=
  (256%nat, (2#1)%Q) :: (1024%nat, (5#2)%Q) :: (4096%nat, (3#1)%Q) :: nil.

Definition pi_pred_growth : list (nat * nat * Q) :=
  pred_growth_face_on pi_pred_grid piAt 16%nat.

Definition pi_pred_spacing : list Q :=
  pred_record_spacing_face piAt 512%nat 16%nat.

Definition pi_pred_gap : list (nat * Q * nat) :=
  pred_gap_face piAt 512%nat 16%nat 16%nat.

(* -- *)
(* Section H.  Published-mu forbidden-run reference row               *)
(*                                                                    *)
(* ANNOTATION ONLY, NEVER AN INPUT OF ANY CERTIFICATE.  The mu anchor *)
(* is the zt95 published value 7103205334137 / 10^12; the run-        *)
(* forbidden reading "no run of length L with L >= (mu - 2) * N +     *)
(* O(1)" is stated, not discharged, and enters here only as a numeric *)
(* comparison constant at the retired pilot scale N = 4096.  The      *)
(* observed-run column 4 is a 4096-window python-side pilot reading   *)
(* (logs/readings_pi.out), not certificate input; the certified       *)
(* 512-window maximum of this leaf is 3.  This row carries no         *)
(* stream-level statistical claim and is not a fuel justification.    *)
(* -- *)

Definition mu_pi_published : Q := (7103205334137 # 1000000000000)%Q.
Definition mu_pi_run_forbid_line : Q := ((mu_pi_published - 2) * 4096)%Q.
Definition mu_pi_observed_run : Q := (Z.of_nat 4%nat # 1)%Q.
Definition mu_pi_line_check : bool :=
  Qle_bool mu_pi_observed_run mu_pi_run_forbid_line.

Lemma mu_pi_line_check_true : mu_pi_line_check = true.
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* Section I.  Assumption audit                                       *)
(* -- *)

Print Assumptions pi_cert.
Print Assumptions piAt_cert.
Print Assumptions pi_stats.
Print Assumptions piAt_stats.
Print Assumptions denBz_piWin.
Print Assumptions numBz_piWinNum.
Print Assumptions pi_battery_true.
Print Assumptions pi_digits_12_pinned.
Print Assumptions pi_max_cert.
Print Assumptions piCountTotal_eq.
Print Assumptions piLtTotal_eq.
Print Assumptions pi_table_sound.
Print Assumptions mu_pi_line_check_true.

(* -- *)
(* Section J.  Separate extraction                                    *)
(*                                                                    *)
(* The threshold-count and mean-gap consumers ride concretely typed   *)
(* bool-predicate wrappers (the registered _drv_pn6 shape: the        *)
(* polymorphic-identity filter of countRunsGe would materialize as    *)
(* an Obj.magic cast in the extracted module); the build gate scans   *)
(* the produced modules and requires the Obj.magic count to be zero.  *)
(* -- *)

Definition pi_countRunsGe (digitAt : nat -> nat) (N L fuel : nat) : nat :=
  length (filter (fun b : bool => b) (verdictTable digitAt N L fuel)).

Definition pi_avgGap (digitAt : nat -> nat) (N L fuel : nat) : Q :=
  match pi_countRunsGe digitAt N L fuel with
  | O => 0%Q
  | S c => Qmake (Z.of_nat N) (Pos.of_nat (S c))
  end.

Definition pi_pred_gap_row (digitAt : nat -> nat) (N g fuel : nat)
  : list (nat * Q * nat) :=
  map (fun L => (pi_countRunsGe digitAt N L fuel,
                 pi_avgGap digitAt N L fuel,
                 closePairs digitAt N L g fuel))
      gapLevels.

Print Assumptions pi_pred_gap_row.

Separate Extraction
  piStream piAccP piDigSearch piDigitsC piAt
  runLenAt maxRunUpto checkAllRuns verdictTable
  pi_countRunsGe pi_avgGap closePairs recordList
  recordsSortedB recordsWitnessedB recordsCoverB
  pred_growth_face_on pred_record_spacing_face pi_pred_gap_row.
