(* ========================================================================= *)
(* Module   : pn1_top_connector                                             *)
(* Mission. Interface connector between the run-forbidden-zone theorem and  *)
(*            the digit-frequency / residue-count definition faces of a     *)
(*            nu-ary digit word (digits in [0, nu)).  Both forms of the     *)
(*            bound are proved for a word of length N with longest run L:   *)
(*            the product form L*(nu-1) <= (nu-2)*N + Cb, and the forbidden *)
(*            form: every run stays at or below the truncated cap           *)
(*            L0 = ((nu-2)*N + Cb)/(nu-1).  A two-form equivalence lemma    *)
(*            records the truncation direction; the frequency face gives    *)
(*            the per-digit deviation cap; the modulus face gives           *)
(*            digit_count w d <= residue_count nu w (d mod nu); the         *)
(*            alphabet-size conversion nu_pn1 mu_std = mu_std + 1 is pinned *)
(*            with an anti-off-by-one sentinel.                            *)
(* Dependencies. Stdlib Arith (Nat), Lia, List; no other modules.           *)
(* References. Self-contained; no external counterpart is mirrored.        *)
(* Constructivity. Every definition is Set-carried and transparent         *)
(*            (Defined).  Every premise face is a decidable boolean        *)
(*            equality or a nat inequality; the additive constant Cb is an *)
(*            explicit argument of every statement (C_b instantiation      *)
(*            supplied upstream).  The two-form equivalence is a           *)
(*            proof-only bridge closed by Qed; instance certificates       *)
(*            close by vm_compute normalisation plus reflexivity;          *)
(*            premise-free, zero classical logic, zero proof surrender.    *)
(* Build. rocq c -native-compiler no -bytecode-compiler yes -q            *)
(*            -Q <sandbox> "" pn1_top_connector.v (single shot).           *)
(* ========================================================================= *)
From Stdlib Require Import Arith Lia List.
Import ListNotations.

(* ---------------------------------------------------------------- *)
(* Section 1. Carrier faces: digit counts, residues, conversion lock *)
(* ---------------------------------------------------------------- *)

(* Alphabet-size conversion lock: nu_pn1 is pinned to mu_std + 1 so that *)
(* every statement quoting nu_pn1 agrees on the unit offset.             *)
Definition nu_pn1 (mu_std : nat) : nat := mu_std + 1.

(* Number of occurrences of digit d in the word w. *)
Definition digit_count (w : list nat) (d : nat) : nat :=
  length (filter (fun x => Nat.eqb x d) w).

(* Number of entries of w whose residue modulo nu equals r. *)
Definition residue_count (nu : nat) (w : list nat) (r : nat) : nat :=
  length (filter (fun x => Nat.eqb (Nat.modulo x nu) r) w).

(* Boolean face: every digit of w lies in the alphabet [0, nu). *)
Definition digits_in_range (nu : nat) (w : list nat) : bool :=
  forallb (fun x => Nat.ltb x nu) w.

(* Boolean balance premise: for every alphabet digit d the occurrence   *)
(* count satisfies the linear product-form inequality.  The additive    *)
(* constant Cb is fixed where the connector is instantiated.            *)
Definition balanced_wordb (nu Cb : nat) (w : list nat) : bool :=
  forallb (fun d => Nat.leb (digit_count w d * (nu - 1))
                            ((nu - 2) * length w + Cb))
          (seq 0 nu).

(* ---------------------------------------------------------------- *)
(* Section 2. Run structure: maximal constant blocks of a word       *)
(* ---------------------------------------------------------------- *)

(* runsp_aux cur k w extends the current run of digit cur of length k    *)
(* across w and returns the list of (digit, length) pairs of all maximal *)
(* constant blocks encountered.                                          *)
Fixpoint runsp_aux (cur k : nat) (w : list nat) : list (nat * nat) :=
  match w with
  | [] => [(cur, k)]
  | x :: t =>
      if Nat.eqb x cur then runsp_aux cur (S k) t
      else (cur, k) :: runsp_aux x 1 t
  end.

Definition runs_pairs (w : list nat) : list (nat * nat) :=
  match w with
  | [] => []
  | a :: t => runsp_aux a 1 t
  end.

Fixpoint max_list (l : list nat) : nat :=
  match l with
  | [] => 0
  | x :: t => Nat.max x (max_list t)
  end.

(* Longest maximal run length of w. *)
Definition longest_run (w : list nat) : nat := max_list (map snd (runs_pairs w)).

(* Forbidden-zone cap: the product-form bound divided by nu - 1,         *)
(* truncated toward zero by nat division.                                *)
Definition run_cap (nu N Cb : nat) : nat := ((nu - 2) * N + Cb) / (nu - 1).

(* ---------------------------------------------------------------- *)
(* Section 3. Alphabet-size conversion lock                          *)
(* ---------------------------------------------------------------- *)

Lemma eqb_symm_nat : forall a b : nat, Nat.eqb a b = Nat.eqb b a.
Proof.
  induction a as [| a IHa]; intros [| b]; simpl; try reflexivity.
  apply IHa.
Qed.

Lemma digit_count_cons : forall (d x : nat) (t : list nat),
  digit_count (x :: t) d =
  (if Nat.eqb x d then S (digit_count t d) else digit_count t d).
Proof.
  intros d x t. unfold digit_count. simpl.
  destruct (Nat.eqb x d); reflexivity.
Qed.

(* Decidable equality bridge for the conversion lock. *)
Lemma nu_pn1_eq : forall mu_std : nat, nu_pn1 mu_std = mu_std + 1.
Proof. intro mu_std. unfold nu_pn1. reflexivity. Qed.

(* Sentinel against unit drift: from 2 <= mu_std one gets 3 <= nu_pn1. *)
Lemma nu_pn1_sentinel : forall mu_std : nat, 2 <= mu_std -> 3 <= nu_pn1 mu_std.
Proof.
  intros mu_std H. unfold nu_pn1. rewrite Nat.add_1_r.
  exact (proj1 (Nat.succ_le_mono 2 mu_std) H).
Qed.

(* ---------------------------------------------------------------- *)
(* Section 4. Run decomposition: digit membership and count bridges  *)
(* ---------------------------------------------------------------- *)

(* Every run digit is either the carry digit or occurs in the word. *)
Lemma runsp_aux_digit :
  forall (w : list nat) (cur k d j : nat),
    In (d, j) (runsp_aux cur k w) -> In d w \/ d = cur.
Proof.
  induction w as [| x t IH]; intros cur k d j Hin.
  - simpl in Hin. destruct Hin as [Heq | Hin].
    + inversion Heq; subst. right. reflexivity.
    + destruct Hin.
  - simpl in Hin. destruct (Nat.eqb x cur) eqn:E.
    + apply IH in Hin. destruct Hin as [Hin | Hd].
      * left. right. exact Hin.
      * right. exact Hd.
    + destruct Hin as [Heq | Hin].
      * inversion Heq; subst. right. reflexivity.
      * apply IH in Hin. destruct Hin as [Hin | Hd].
        -- left. right. exact Hin.
        -- left. rewrite Hd. left. reflexivity.
Qed.

Lemma runs_pairs_digit_in :
  forall (w : list nat) (d j : nat), In (d, j) (runs_pairs w) -> In d w.
Proof.
  intros w d j Hin. unfold runs_pairs in Hin. destruct w as [| a t].
  - destruct Hin.
  - apply runsp_aux_digit in Hin. destruct Hin as [Hin | Hd].
    + right. exact Hin.
    + left. rewrite Hd. reflexivity.
Qed.

(* Count invariant: a run of digit d of length j contributes at most j   *)
(* to the count of d in the scanned word, up to the carry digit credit.  *)
Lemma runsp_aux_count :
  forall (w : list nat) (cur k d j : nat),
    In (d, j) (runsp_aux cur k w) ->
    j <= digit_count w d + (if Nat.eqb d cur then k else 0).
Proof.
  induction w as [| x t IH]; intros cur k d j Hin.
  - simpl in Hin. destruct Hin as [Heq | Hin].
    + inversion Heq; subst. cbn. rewrite Nat.eqb_refl. cbn. lia.
    + destruct Hin.
  - simpl in Hin. destruct (Nat.eqb x cur) eqn:E.
    + apply Nat.eqb_eq in E. subst x.
      apply IH in Hin. rewrite digit_count_cons, (eqb_symm_nat cur d).
      destruct (Nat.eqb_spec d cur); simpl in Hin |- *; lia.
    + destruct Hin as [Heq | Hin].
      * inversion Heq; subst.
        rewrite digit_count_cons, E, Nat.eqb_refl. simpl. lia.
      * apply IH in Hin.
        rewrite digit_count_cons, (eqb_symm_nat x d).
        destruct (Nat.eqb_spec d x); destruct (Nat.eqb_spec d cur);
        simpl in Hin |- *; lia.
Qed.

(* Frequency face of the decomposition: a run of digit d inside w is     *)
(* never longer than the total number of occurrences of d in w.          *)
Lemma run_pair_le_count :
  forall (w : list nat) (d j : nat),
    In (d, j) (runs_pairs w) -> j <= digit_count w d.
Proof.
  intros w d j Hin. unfold runs_pairs in Hin. destruct w as [| a t].
  - destruct Hin.
  - apply runsp_aux_count in Hin.
    rewrite digit_count_cons, (eqb_symm_nat a d).
    destruct (Nat.eqb_spec d a); simpl in Hin |- *; lia.
Qed.

Lemma in_range_of_in :
  forall (nu : nat) (w : list nat) (x : nat),
    digits_in_range nu w = true -> In x w -> Nat.ltb x nu = true.
Proof.
  intros nu w x Hr Hin. unfold digits_in_range in Hr.
  rewrite forallb_forall in Hr. apply Hr. exact Hin.
Qed.

(* ---------------------------------------------------------------- *)
(* Section 5. Propagation helpers                                    *)
(* ---------------------------------------------------------------- *)

Lemma max_list_prod_le :
  forall (l : list (nat * nat)) (k A : nat),
    (forall d j, In (d, j) l -> j * k <= A) ->
    max_list (map snd l) * k <= A.
Proof.
  induction l as [| p l IH]; intros k A Hb.
  - simpl. lia.
  - destruct p as [d j].
    assert (Hj : j * k <= A) by (apply (Hb d j); left; reflexivity).
    assert (Hl : max_list (map snd l) * k <= A)
      by (apply IH; intros d' j' Hin; apply (Hb d' j'); right; exact Hin).
    simpl (map snd ((d, j) :: l)). simpl (max_list (j :: map snd l)).
    destruct (Nat.le_gt_cases j (max_list (map snd l))) as [Hle | Hgt].
    + rewrite Nat.max_r by exact Hle. exact Hl.
    + rewrite Nat.max_l by lia. lia.
Qed.

Lemma filter_length_mono :
  forall (p q : nat -> bool) (l : list nat),
    (forall x, p x = true -> q x = true) ->
    length (filter p l) <= length (filter q l).
Proof.
  intros p q l Himp. induction l as [| x t IH].
  - simpl. lia.
  - simpl. destruct (p x) eqn:Ep; destruct (q x) eqn:Eq; simpl in *; try lia.
    specialize (Himp x Ep). rewrite Himp in Eq. discriminate.
Qed.

(* Truncation-monotonicity: multiplying a truncated quotient by its       *)
(* positive divisor never exceeds the dividend.                           *)
Lemma div_mul_le : forall a b : nat, b * (a / b) <= a.
Proof.
  intros a b. destruct b as [| b'].
  - simpl. lia.
  - pose proof (Nat.div_mod a (S b') (Nat.neq_succ_0 b')).
    lia.
Qed.

(* Division face implies product face (nu >= 2 keeps the divisor alive). *)
Lemma div_form_to_mult_form :
  forall nu N Cb L : nat,
    2 <= nu ->
    L <= ((nu - 2) * N + Cb) / (nu - 1) ->
    L * (nu - 1) <= (nu - 2) * N + Cb.
Proof.
  intros nu N Cb L Hnu Hd.
  apply Nat.le_trans with (((nu - 2) * N + Cb) / (nu - 1) * (nu - 1)).
  - apply Nat.mul_le_mono_r. exact Hd.
  - pose proof (div_mul_le ((nu - 2) * N + Cb) (nu - 1)) as Hmd.
    rewrite (Nat.mul_comm (nu - 1)
              (((nu - 2) * N + Cb) / (nu - 1))) in Hmd.
    exact Hmd.
Qed.

(* Product face implies division face: the quotient of the exactly       *)
(* divisible product L*(nu-1) returns L, and division is monotone.       *)
Lemma mult_form_to_div_form :
  forall nu N Cb L : nat,
    2 <= nu ->
    L * (nu - 1) <= (nu - 2) * N + Cb ->
    L <= ((nu - 2) * N + Cb) / (nu - 1).
Proof.
  intros nu N Cb L Hnu Hm.
  rewrite <- (Nat.div_mul L (nu - 1)) by lia.
  apply Nat.Div0.div_le_mono. exact Hm.
Qed.

(* ---------------------------------------------------------------- *)
(* Section 6. Interface bridges: frequency face and modulus face     *)
(* ---------------------------------------------------------------- *)

(* Per-run product bound: under the balance premise each run, through   *)
(* its digit count, satisfies the product-form inequality.              *)
Lemma run_pair_prod_bound :
  forall (nu Cb : nat) (w : list nat),
    digits_in_range nu w = true ->
    balanced_wordb nu Cb w = true ->
    forall d j : nat, In (d, j) (runs_pairs w) ->
      j * (nu - 1) <= (nu - 2) * length w + Cb.
Proof.
  intros nu Cb w Hr Hb d j Hin.
  assert (Hdw : In d w) by exact (runs_pairs_digit_in w d j Hin).
  assert (Hdlt : Nat.ltb d nu = true) by exact (in_range_of_in nu w d Hr Hdw).
  apply Nat.ltb_lt in Hdlt.
  assert (Hind : In d (seq 0 nu)).
  { apply in_seq. rewrite Nat.add_0_l.
    split; [exact (Nat.le_0_l d) | exact Hdlt]. }
  unfold balanced_wordb in Hb. rewrite forallb_forall in Hb.
  specialize (Hb d Hind). apply Nat.leb_le in Hb.
  pose proof (run_pair_le_count w d j Hin) as Hjc.
  apply Nat.le_trans with (digit_count w d * (nu - 1)).
  - apply Nat.mul_le_mono_r. exact Hjc.
  - exact Hb.
Qed.

(* Frequency-face deviation cap, product form. *)
Lemma freq_face_cap :
  forall (nu Cb : nat) (w : list nat) (d : nat),
    balanced_wordb nu Cb w = true ->
    Nat.ltb d nu = true ->
    digit_count w d * (nu - 1) <= (nu - 2) * length w + Cb.
Proof.
  intros nu Cb w d Hb Hd.
  unfold balanced_wordb in Hb. rewrite forallb_forall in Hb.
  apply Nat.ltb_lt in Hd.
  assert (Hind : In d (seq 0 nu)).
  { apply in_seq. rewrite Nat.add_0_l.
    split; [exact (Nat.le_0_l d) | exact Hd]. }
  specialize (Hb d Hind). apply Nat.leb_le in Hb. exact Hb.
Qed.

(* Frequency-face deviation cap, division form (cap is run_cap). *)
Lemma freq_face_cap_div :
  forall (nu Cb : nat) (w : list nat) (d : nat),
    2 <= nu ->
    digit_count w d * (nu - 1) <= (nu - 2) * length w + Cb ->
    digit_count w d <= run_cap nu (length w) Cb.
Proof.
  intros nu Cb w d Hnu Hprod.
  apply (mult_form_to_div_form nu (length w) Cb (digit_count w d) Hnu Hprod).
Qed.

(* Modulus face: the count of digit d is bounded by the count of the     *)
(* residue class of d, since every occurrence of d lands in that class.  *)
Lemma modulus_face_bridge :
  forall (nu : nat) (w : list nat) (d : nat),
    digit_count w d <= residue_count nu w (Nat.modulo d nu).
Proof.
  intros nu w d. unfold digit_count, residue_count.
  apply filter_length_mono.
  intros x Hx. apply Nat.eqb_eq in Hx. subst x. apply Nat.eqb_refl.
Qed.

(* ---------------------------------------------------------------- *)
(* Section 7. The run-forbidden-zone theorem: two forms              *)
(* ---------------------------------------------------------------- *)

(* Form one, the product (upper-bound) form. *)
Lemma run_bound_upper :
  forall (nu Cb : nat) (w : list nat),
    2 <= nu ->
    digits_in_range nu w = true ->
    balanced_wordb nu Cb w = true ->
    longest_run w * (nu - 1) <= (nu - 2) * length w + Cb.
Proof.
  intros nu Cb w Hnu Hr Hb.
  apply (max_list_prod_le (runs_pairs w) (nu - 1) ((nu - 2) * length w + Cb)).
  intros d j Hin. exact (run_pair_prod_bound nu Cb w Hr Hb d j Hin).
Qed.

(* Form two, the forbidden form: every run stays at or below the cap;    *)
(* a run longer than the truncated cap L0 is impossible.  It follows    *)
(* from the per-run product bound through the two-form equivalence.     *)
Lemma run_forbidden_zone :
  forall (nu Cb : nat) (w : list nat),
    2 <= nu ->
    digits_in_range nu w = true ->
    balanced_wordb nu Cb w = true ->
    forallb (fun p => Nat.leb (snd p) (run_cap nu (length w) Cb))
            (runs_pairs w) = true.
Proof.
  intros nu Cb w Hnu Hr Hb. rewrite forallb_forall.
  intros p Hin. destruct p as [d j]. apply Nat.leb_le.
  apply (mult_form_to_div_form nu (length w) Cb j Hnu).
  exact (run_pair_prod_bound nu Cb w Hr Hb d j Hin).
Qed.

(* Two-form equivalence.  Nat.div truncates toward zero; both directions *)
(* hold because multiplying the truncated quotient by the divisor never  *)
(* exceeds the dividend, and the quotient of the divisible product       *)
(* L*(nu-1) returns the factor L exactly.                                *)
Lemma bound_forms_equiv :
  forall (nu N Cb L : nat),
    2 <= nu ->
    (L * (nu - 1) <= (nu - 2) * N + Cb) <-> (L <= run_cap nu N Cb).
Proof.
  intros nu N Cb L Hnu. unfold run_cap. split.
  - intros Hm. exact (mult_form_to_div_form nu N Cb L Hnu Hm).
  - intros Hd. exact (div_form_to_mult_form nu N Cb L Hnu Hd).
Qed.

(* ---------------------------------------------------------------- *)
(* Section 8. Instance certificates: nu = 16, N = 64, Cb = 0         *)
(* ---------------------------------------------------------------- *)

(* The test word is four repetitions of the alphabet block 0..15: every *)
(* digit occurs exactly 4 times, every run has length 1, and the pin    *)
(* nu = 16 equals nu_pn1 15.                                            *)
Definition w16 : list nat := concat (repeat (seq 0 16) 4).

Lemma cert_w16_digit_counts :
  forallb (fun d => Nat.eqb (digit_count w16 d) 4) (seq 0 16) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma cert_w16_balanced : balanced_wordb 16 0 w16 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma cert_w16_in_range : digits_in_range 16 w16 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma cert_form1_w16 :
  Nat.leb (longest_run w16 * (16 - 1)) ((16 - 2) * 64 + 0) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma cert_form2_w16 :
  forallb (fun p => Nat.leb (snd p) (run_cap 16 64 0)) (runs_pairs w16) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma cert_freq_cap_w16 :
  forallb (fun d => Nat.leb (digit_count w16 d * (16 - 1)) ((16 - 2) * 64 + 0))
          (seq 0 16) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma cert_modulus_w16 :
  Nat.leb (digit_count w16 5) (residue_count 16 w16 (Nat.modulo 5 16)) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma cert_runs_total_w16 : fold_right Nat.add 0 (map snd (runs_pairs w16)) = 64.
Proof. vm_compute. reflexivity. Qed.

Lemma cert_nu_lock_w16 : nu_pn1 15 = 16.
Proof. vm_compute. reflexivity. Qed.
