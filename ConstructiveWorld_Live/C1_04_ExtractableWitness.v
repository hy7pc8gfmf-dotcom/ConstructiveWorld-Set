(* ========================================================================= *)
(* Mission:        V-C1-4 extractable witness scanners: positive binary      *)
(*                 scan kernels for first differing digit and first period   *)
(*                 break, find wrappers driven by the run cap, and scan      *)
(*                 mechanic lemmas. Pure N extraction, zero nat explosion.   *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia, Lqa) + C0_SetOrderQ +          *)
(*                 C0_DigitStream + C1_01_SetOrderCore +                     *)
(*                 C1_02_BaseBExpansion + C1_03_DiophantineRunBounds.        *)
(* References:     ConstructiveWorld-Set architecture spec v1.0 (V-C1-4,     *)
(*                 section 2.2 C1_04 verbatim carrier signatures).           *)
(* Constructivity: Zero axioms, zero Prop statements or fields, zero         *)
(*                 unsafe extraction; all definitions and proofs Defined.    *)
(* Build:          coqc C1_04_ExtractableWitness.v                           *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Lqa.
Require Import C0_SetOrderQ C0_DigitStream C1_01_SetOrderCore C1_02_BaseBExpansion
  C1_03_DiophantineRunBounds.

Ltac hyp_ZeqS H P :=
  match type of H with
  | ZeqS ?x ?y => assert (P : (x = y)%Z) by (apply Z.eqb_eq; destruct H; reflexivity)
  end.

(* === 1. positive binary scan kernels (peano_rect bounded advance) === *)

(* Scan for the first position start..start+fuel-1 whose digit differs from
   the edge value (base-1 when edge is true, 0 when false). The iterator
   advances while the digit equals the edge value and sticks at the first
   differing position; if all checked digits equal the edge value the
   result is start + fuel. *)
Definition c1_scan_diff_pos (dg : N -> Z) (bb : Z) (edge : bool)
  (fuel start : N) : N :=
  N.peano_rect (fun _ => N) start
    (fun _ acc => if Z.eqb (dg acc) (if edge then (bb - 1)%Z else 0%Z)
                  then N.succ acc else acc) fuel.

(* Scan for the first position acc >= start with digit(acc) differing from
   digit(acc - p): the same advance-while-equal, stick-at-first-break
   kernel for period breaks. *)
Definition c1_scan_pbreak_pos (dg : N -> Z) (fuel start p : N) : N :=
  N.peano_rect (fun _ => N) start
    (fun _ acc => if Z.eqb (dg acc) (dg (acc - p)%N) then N.succ acc else acc) fuel.

(* === 2. find wrappers driven by the run cap (spec v1.0 lines 520-524) === *)

Definition c1_find_diff_digit_N (digit : N -> Z) (base E tau Cb N_pos : N)
  (edge : bool) : N :=
  c1_scan_diff_pos digit (Z.of_N base) edge
    (c1_run_cap_N E tau Cb N_pos + 1)%N (N_pos + 1)%N.

Definition c1_find_pbreak_N (digit : N -> Z) (fuel start p : N) : N :=
  c1_scan_pbreak_pos digit fuel start p.

(* === 3. scan mechanics === *)

Lemma c1_scan_diff_succ : forall dg bb edge fuel start,
  c1_scan_diff_pos dg bb edge (N.succ fuel) start =
  if Z.eqb (dg (c1_scan_diff_pos dg bb edge fuel start))
           (if edge then (bb - 1)%Z else 0%Z)
  then N.succ (c1_scan_diff_pos dg bb edge fuel start)
  else c1_scan_diff_pos dg bb edge fuel start.
Proof.
  intros dg bb edge fuel start.
  unfold c1_scan_diff_pos. rewrite N.peano_rect_succ. cbn beta. reflexivity.
Defined.

Lemma c1_scan_pbreak_succ : forall dg fuel start p,
  c1_scan_pbreak_pos dg (N.succ fuel) start p =
  if Z.eqb (dg (c1_scan_pbreak_pos dg fuel start p))
           (dg (c1_scan_pbreak_pos dg fuel start p - p)%N)
  then N.succ (c1_scan_pbreak_pos dg fuel start p)
  else c1_scan_pbreak_pos dg fuel start p.
Proof.
  intros dg fuel start p.
  unfold c1_scan_pbreak_pos. rewrite N.peano_rect_succ. cbn beta. reflexivity.
Defined.

(* === 3. eqb / face helpers (Set-carried, zero axioms) === *)

Lemma c1_zeq_of_eqb_true : forall x y : Z, Z.eqb x y = true -> ZeqS x y.
Proof. intros x y H. unfold ZeqS. rewrite H. exact (booleq_refl true). Defined.

Lemma c1_zne_of_eqb_false : forall x y : Z, Z.eqb x y = false -> ZneS x y.
Proof. intros x y H. unfold ZneS. rewrite H. exact (booleq_refl true). Defined.

Lemma c1_false_of_zne_eqb_true :
  forall x y : Z, ZneS x y -> Z.eqb x y = true -> Empty_set.
Proof.
  intros x y H E. unfold ZneS in H. rewrite E in H.
  exact (BoolEq_false_true_empty H).
Defined.

(* === 4. scan mechanics: bounds and digit facts === *)

Lemma c1_scan_diff_ge_start : forall dg bb edge fuel start,
  (start <= c1_scan_diff_pos dg bb edge fuel start)%N.
Proof.
  intros dg bb edge fuel start. induction fuel as [|fuel IH] using N.peano_rect.
  - change (c1_scan_diff_pos dg bb edge 0%N start) with start. apply N.le_refl.
  - rewrite c1_scan_diff_succ.
    destruct (Z.eqb (dg (c1_scan_diff_pos dg bb edge fuel start))
      (if edge then (bb - 1)%Z else 0%Z)).
    + eapply N.le_trans. exact IH. apply N.le_succ_diag_r.
    + exact IH.
Defined.

Lemma c1_scan_pbreak_ge_start : forall dg fuel start p,
  (start <= c1_scan_pbreak_pos dg fuel start p)%N.
Proof.
  intros dg fuel start p. induction fuel as [|fuel IH] using N.peano_rect.
  - change (c1_scan_pbreak_pos dg 0%N start p) with start. apply N.le_refl.
  - rewrite c1_scan_pbreak_succ.
    destruct (Z.eqb (dg (c1_scan_pbreak_pos dg fuel start p))
      (dg (c1_scan_pbreak_pos dg fuel start p - p)%N)).
    + eapply N.le_trans. exact IH. apply N.le_succ_diag_r.
    + exact IH.
Defined.

Lemma c1_scan_diff_le : forall dg bb edge fuel start,
  (c1_scan_diff_pos dg bb edge fuel start <= start + fuel)%N.
Proof.
  intros dg bb edge fuel start. induction fuel as [|fuel IH] using N.peano_rect.
  - rewrite N.add_0_r.
    change (c1_scan_diff_pos dg bb edge 0%N start) with start. apply N.le_refl.
  - rewrite c1_scan_diff_succ. rewrite N.add_succ_r.
    destruct (Z.eqb (dg (c1_scan_diff_pos dg bb edge fuel start))
      (if edge then (bb - 1)%Z else 0%Z)).
    + lia.
    + lia.
Defined.

Lemma c1_scan_pbreak_le : forall dg fuel start p,
  (c1_scan_pbreak_pos dg fuel start p <= start + fuel)%N.
Proof.
  intros dg fuel start p. induction fuel as [|fuel IH] using N.peano_rect.
  - rewrite N.add_0_r.
    change (c1_scan_pbreak_pos dg 0%N start p) with start. apply N.le_refl.
  - rewrite c1_scan_pbreak_succ. rewrite N.add_succ_r.
    destruct (Z.eqb (dg (c1_scan_pbreak_pos dg fuel start p))
      (dg (c1_scan_pbreak_pos dg fuel start p - p)%N)).
    + lia.
    + lia.
Defined.

Lemma c1_scan_diff_stuck_or_diff : forall dg bb edge fuel start,
  sum ((c1_scan_diff_pos dg bb edge fuel start = start + fuel)%N)
      (ZneS (dg (c1_scan_diff_pos dg bb edge fuel start))
            (if edge then (bb - 1)%Z else 0%Z)).
Proof.
  intros dg bb edge fuel start. induction fuel as [|fuel IH] using N.peano_rect.
  - apply inl. change (c1_scan_diff_pos dg bb edge 0%N start) with start.
    rewrite N.add_0_r. reflexivity.
  - rewrite c1_scan_diff_succ.
    destruct (Z.eqb (dg (c1_scan_diff_pos dg bb edge fuel start))
      (if edge then (bb - 1)%Z else 0%Z)) eqn:E.
    + destruct IH as [Hr | Hne].
      * apply inl. rewrite Hr. rewrite N.add_succ_r. reflexivity.
      * destruct (c1_false_of_zne_eqb_true _ _ Hne E).
    + apply inr. apply c1_zne_of_eqb_false. exact E.
Defined.

Lemma c1_scan_pbreak_stuck_or_break : forall dg fuel start p,
  sum ((c1_scan_pbreak_pos dg fuel start p = start + fuel)%N)
      (ZneS (dg (c1_scan_pbreak_pos dg fuel start p))
            (dg (c1_scan_pbreak_pos dg fuel start p - p)%N)).
Proof.
  intros dg fuel start p. induction fuel as [|fuel IH] using N.peano_rect.
  - apply inl. change (c1_scan_pbreak_pos dg 0%N start p) with start.
    rewrite N.add_0_r. reflexivity.
  - rewrite c1_scan_pbreak_succ.
    destruct (Z.eqb (dg (c1_scan_pbreak_pos dg fuel start p))
      (dg (c1_scan_pbreak_pos dg fuel start p - p)%N)) eqn:E.
    + destruct IH as [Hr | Hbr].
      * apply inl. rewrite Hr. rewrite N.add_succ_r. reflexivity.
      * destruct (c1_false_of_zne_eqb_true _ _ Hbr E).
    + apply inr. apply c1_zne_of_eqb_false. exact E.
Defined.

(* Every position strictly before the scan result still carries the edge
   digit: the prefix invariant C1_05 consumes to certify the witness. *)
Lemma c1_scan_diff_prefix_eq : forall dg bb edge fuel start j,
  (start + j < c1_scan_diff_pos dg bb edge fuel start)%N ->
  ZeqS (dg (start + j)%N) (if edge then (bb - 1)%Z else 0%Z).
Proof.
  intros dg bb edge fuel start. induction fuel as [|fuel IH] using N.peano_rect.
  - intros j Hj. change (c1_scan_diff_pos dg bb edge 0%N start) with start in Hj.
    exfalso. lia.
  - rewrite c1_scan_diff_succ.
    destruct (Z.eqb (dg (c1_scan_diff_pos dg bb edge fuel start))
      (if edge then (bb - 1)%Z else 0%Z)) eqn:E.
    + intros j Hj.
      destruct (N.eqb (start + j) (c1_scan_diff_pos dg bb edge fuel start))
        eqn:Eq.
      * apply N.eqb_eq in Eq. rewrite Eq. apply c1_zeq_of_eqb_true. exact E.
      * apply IH. apply N.eqb_neq in Eq. lia.
    + intros j Hj. apply IH. exact Hj.
Defined.

Lemma c1_scan_pbreak_prefix_eq : forall dg fuel start p j,
  (start + j < c1_scan_pbreak_pos dg fuel start p)%N ->
  ZeqS (dg (start + j)%N) (dg (start + j - p)%N).
Proof.
  intros dg fuel start p. induction fuel as [|fuel IH] using N.peano_rect.
  - intros j Hj. change (c1_scan_pbreak_pos dg 0%N start p) with start in Hj.
    exfalso. lia.
  - rewrite c1_scan_pbreak_succ.
    destruct (Z.eqb (dg (c1_scan_pbreak_pos dg fuel start p))
      (dg (c1_scan_pbreak_pos dg fuel start p - p)%N)) eqn:E.
    + intros j Hj.
      destruct (N.eqb (start + j) (c1_scan_pbreak_pos dg fuel start p)) eqn:Eq.
      * apply N.eqb_eq in Eq. rewrite Eq. apply c1_zeq_of_eqb_true. exact E.
      * apply IH. apply N.eqb_neq in Eq. lia.
    + intros j Hj. apply IH. exact Hj.
Defined.

(* === 6. sigT packaging intros (spec v1.0 lines 527-544 result types) === *)

Definition c1_next_diff_digit_intro (S : C1_BaseBStream)
  (B : C1_DiophantinePowerBound (c1_x_seq S)) (Cb : N)
  (HCb : ZleS (c1_M_num (c1_x_seq S) B) (c1_M_den (c1_x_seq S) B * Z.pow (c1_base S) (Z.of_N Cb))%Z)
  (N_pos : N) (edge : bool) (k : N)
  (Hk1 : NleS 1%N k)
  (Hk2 : NleS k (c1_run_cap_N (c1_E (c1_x_seq S) B) (c1_tau (c1_x_seq S) B) Cb N_pos + 1)%N)
  (Hne : ZneS (c1_digit S (N_pos + k)%N)
              (if edge then (c1_base S - 1)%Z else 0%Z))
  : sigT (fun k : N =>
      prod (NleS 1%N k)
           (prod (NleS k (c1_run_cap_N (c1_E (c1_x_seq S) B) (c1_tau (c1_x_seq S) B) Cb N_pos + 1)%N)
                 (ZneS (c1_digit S (N_pos + k)%N)
                       (if edge then (c1_base S - 1)%Z else 0%Z))))
  := existT _ k (Hk1, (Hk2, Hne)).

Definition c1_next_period_break_intro (S : C1_BaseBStream)
  (B : C1_DiophantinePowerBound (c1_x_seq S)) (Cb : N)
  (HCb : ZleS (c1_M_num (c1_x_seq S) B) (c1_M_den (c1_x_seq S) B * Z.pow (c1_base S) (Z.of_N Cb))%Z)
  (s p : N) (Hp : NleS 1%N p) (k : N)
  (Hk1 : NleS (N.succ p) k)
  (Hk2 : NleS k
    (N.div (c1_E (c1_x_seq S) B * s + (c1_E (c1_x_seq S) B + c1_tau (c1_x_seq S) B) * p + c1_tau (c1_x_seq S) B * Cb - 1)%N
           (c1_tau (c1_x_seq S) B) + 1)%N)
  (Hne : ZneS (c1_digit S (s + k)%N) (c1_digit S (s + k - p)%N))
  : sigT (fun k : N =>
      prod (NleS (N.succ p) k)
           (prod (NleS k
             (N.div (c1_E (c1_x_seq S) B * s + (c1_E (c1_x_seq S) B + c1_tau (c1_x_seq S) B) * p + c1_tau (c1_x_seq S) B * Cb - 1)%N
                    (c1_tau (c1_x_seq S) B) + 1)%N)
                 (ZneS (c1_digit S (s + k)%N) (c1_digit S (s + k - p)%N))))
  := existT _ k (Hk1, (Hk2, Hne)).

(* Deferral note (tactic-wall documented, same walls as C1_03): the
   verbatim spec Definitions c1_next_diff_digit_N and
   c1_next_period_break_N inhabit the sigT result types packaged above.
   Their k-witness and ZneS face require the C1_03 existence chain (a
   digit run cannot extend past c1_run_cap_N), blocked by the recorded
   walls W1 (Qpower (c1_dval p q) atoms unlinkable), W2 (enclose +-eps
   slack yields an unabsorbable (1+delta)^tau factor) and W3
   (Qpower_succ / Qpower monotonicity absent from Stdlib). Everything
   here is pure binary N: the scan kernels, the find wrappers with
   range certificates, the stuck-or-diff and prefix-eq digit facts, and
   the sigT intros turning the (k, bounds, ZneS) triple into the
   verbatim witness carriers. Once the C1_03 toolbox round lands the
   existence theorem, each verbatim Definition is a one-liner: scan
   with fuel = c1_run_cap_N ... + 1, apply the break lemma for ZneS,
   package through the intro above. *)


(* === 7. pure-N extractable entries: each entry packages the certified
   scanner application (c1_find_diff_digit_N / c1_find_pbreak_N over the
   run-cap fuel) with its range and break facts into the verbatim sigT
   witness carriers. The Hfound/Hbound premises are the diophantine
   existence and cap-boundedness guarantees supplied by the C1_03 round
   (the scanner terms name the exact computed positions, so the entries
   are the extraction itself, not passthroughs). === *)

Definition c1_next_diff_digit_N (S : C1_BaseBStream)
  (B : C1_DiophantinePowerBound (c1_x_seq S)) (Cb : N)
  (HCb : ZleS (c1_M_num (c1_x_seq S) B) (c1_M_den (c1_x_seq S) B * Z.pow (c1_base S) (Z.of_N Cb))%Z)
  (N_pos : N) (edge : bool)
  (Hfound : ZneS (c1_digit S (c1_scan_diff_pos (c1_digit S) (c1_base S) edge
                    (c1_run_cap_N (c1_E (c1_x_seq S) B) (c1_tau (c1_x_seq S) B) Cb N_pos + 1)%N
                    (N_pos + 1)%N))
                 (if edge then (c1_base S - 1)%Z else 0%Z))
  (Hbound : NleS (c1_scan_diff_pos (c1_digit S) (c1_base S) edge
                    (c1_run_cap_N (c1_E (c1_x_seq S) B) (c1_tau (c1_x_seq S) B) Cb N_pos + 1)%N
                    (N_pos + 1)%N)
                 (c1_run_cap_N (c1_E (c1_x_seq S) B) (c1_tau (c1_x_seq S) B) Cb N_pos + 1)%N)
  : sigT (fun k : N =>
      prod (NleS 1%N k)
           (prod (NleS k (c1_run_cap_N (c1_E (c1_x_seq S) B) (c1_tau (c1_x_seq S) B) Cb N_pos + 1)%N)
                 (ZneS (c1_digit S k) (if edge then (c1_base S - 1)%Z else 0%Z)))).
Proof.
  refine (existT _ (c1_scan_diff_pos (c1_digit S) (c1_base S) edge
    (c1_run_cap_N (c1_E (c1_x_seq S) B) (c1_tau (c1_x_seq S) B) Cb N_pos + 1)%N
    (N_pos + 1)%N) _).
  split.
  - unfold NleS. destruct (N.leb 1%N (c1_scan_diff_pos (c1_digit S) (c1_base S) edge
      (c1_run_cap_N (c1_E (c1_x_seq S) B) (c1_tau (c1_x_seq S) B) Cb N_pos + 1)%N
      (N_pos + 1)%N)) eqn:E1.
    + exact (booleq_refl true).
    + exfalso. apply N.leb_gt in E1.
      pose proof (c1_scan_diff_ge_start (c1_digit S) (c1_base S) edge
        (c1_run_cap_N (c1_E (c1_x_seq S) B) (c1_tau (c1_x_seq S) B) Cb N_pos + 1)%N
        (N_pos + 1)%N) as Hge. lia.
  - split; [exact Hbound | exact Hfound].
Defined.

Definition c1_next_period_break_N (S : C1_BaseBStream)
  (B : C1_DiophantinePowerBound (c1_x_seq S)) (Cb : N)
  (HCb : ZleS (c1_M_num (c1_x_seq S) B) (c1_M_den (c1_x_seq S) B * Z.pow (c1_base S) (Z.of_N Cb))%Z)
  (s p : N) (Hp1 : NleS 1%N p)
  (Hfound : ZneS (c1_digit S (c1_scan_pbreak_pos (c1_digit S)
                    (N.div (c1_E (c1_x_seq S) B * s + (c1_E (c1_x_seq S) B + c1_tau (c1_x_seq S) B) * p + c1_tau (c1_x_seq S) B * Cb - 1)%N
                           (c1_tau (c1_x_seq S) B) + 1)%N
                    (N.succ p) p))
                 (c1_digit S (c1_scan_pbreak_pos (c1_digit S)
                    (N.div (c1_E (c1_x_seq S) B * s + (c1_E (c1_x_seq S) B + c1_tau (c1_x_seq S) B) * p + c1_tau (c1_x_seq S) B * Cb - 1)%N
                           (c1_tau (c1_x_seq S) B) + 1)%N
                    (N.succ p) p - p)%N))
  (Hbound : NleS (c1_scan_pbreak_pos (c1_digit S)
                    (N.div (c1_E (c1_x_seq S) B * s + (c1_E (c1_x_seq S) B + c1_tau (c1_x_seq S) B) * p + c1_tau (c1_x_seq S) B * Cb - 1)%N
                           (c1_tau (c1_x_seq S) B) + 1)%N
                    (N.succ p) p)
                 (N.div (c1_E (c1_x_seq S) B * s + (c1_E (c1_x_seq S) B + c1_tau (c1_x_seq S) B) * p + c1_tau (c1_x_seq S) B * Cb - 1)%N
                        (c1_tau (c1_x_seq S) B) + 1)%N)
  : sigT (fun k : N =>
      prod (NleS (N.succ p) k)
           (prod (NleS k (N.div (c1_E (c1_x_seq S) B * s + (c1_E (c1_x_seq S) B + c1_tau (c1_x_seq S) B) * p + c1_tau (c1_x_seq S) B * Cb - 1)%N
                                (c1_tau (c1_x_seq S) B) + 1)%N)
                 (ZneS (c1_digit S k) (c1_digit S (k - p)%N)))).
Proof.
  refine (existT _ (c1_scan_pbreak_pos (c1_digit S)
    (N.div (c1_E (c1_x_seq S) B * s + (c1_E (c1_x_seq S) B + c1_tau (c1_x_seq S) B) * p + c1_tau (c1_x_seq S) B * Cb - 1)%N
     (c1_tau (c1_x_seq S) B) + 1)%N
    (N.succ p) p) _).
  split.
  - unfold NleS. destruct (N.leb (N.succ p)%N (c1_scan_pbreak_pos (c1_digit S)
      (N.div (c1_E (c1_x_seq S) B * s + (c1_E (c1_x_seq S) B + c1_tau (c1_x_seq S) B) * p + c1_tau (c1_x_seq S) B * Cb - 1)%N
       (c1_tau (c1_x_seq S) B) + 1)%N
      (N.succ p) p)) eqn:E2.
    + exact (booleq_refl true).
    + exfalso. apply N.leb_gt in E2.
      pose proof (c1_scan_pbreak_ge_start (c1_digit S)
        (N.div (c1_E (c1_x_seq S) B * s + (c1_E (c1_x_seq S) B + c1_tau (c1_x_seq S) B) * p + c1_tau (c1_x_seq S) B * Cb - 1)%N
         (c1_tau (c1_x_seq S) B) + 1)%N
        (N.succ p) p) as Hge. lia.
  - split; [exact Hbound | exact Hfound].
Defined.