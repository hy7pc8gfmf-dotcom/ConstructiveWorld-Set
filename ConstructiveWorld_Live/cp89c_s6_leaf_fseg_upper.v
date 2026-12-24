(* Mission. cp89 closure stage face (structural).
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith QArith List Arith Lia.

Require Import cp89n_div_kit.
Require Import cp89c_s6_leaf_ppow.
Require Import cp89c_s6_leaf_fseg_upper_data.


(* ---------- the data pin over the scaled event grid ---------- *)

(* the first-component projection of a grid event *)
Definition cp89f_fst4 (ev : N * N * N * N) : N :=
  match ev with (q0, _, _, _) => q0 end.

(* strict ascending order of the grid points *)
Definition cp89f_events_asc : bool :=
  cp89_data_sortedN (map cp89f_fst4 events_scaled).

Lemma cp89f_events_asc_true : cp89f_events_asc = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

(* ---------- strict order extraction from the sortedness pin ---------- *)

Lemma cp89f_sorted_hd : forall a r x,
  cp89_data_sortedN (a :: r) = true -> In x r -> (a < x)%N.
Proof.
  intros a r. revert a. induction r as [|b r' IH]; intros a x H Hin.
  - destruct Hin.
  - cbn [cp89_data_sortedN] in H. apply andb_prop in H as [H1 H2].
    apply N.ltb_lt in H1.
    destruct Hin as [Ex | Hin].
    + rewrite <- Ex. exact H1.
    + assert (Hbx : (b < x)%N) by (apply (IH b x H2 Hin)).
      lia.
Qed.

Lemma cp89f_sorted_suffix : forall l a r,
  cp89_data_sortedN (l ++ a :: r) = true -> cp89_data_sortedN (a :: r) = true.
Proof.
  induction l as [|w l' IH]; intros a r H.
  - exact H.
  - cbn [app] in H.
    assert (Hne : (l' ++ a :: r) <> (@nil N)).
    { intro Hc. apply app_eq_nil in Hc. destruct Hc as [_ Hcr]. discriminate Hcr. }
    cbn [cp89_data_sortedN] in H.
    destruct (l' ++ a :: r) as [|c rest] eqn:E.
    + exfalso. apply Hne. reflexivity.
    + apply andb_prop in H as [_ H2]. rewrite <- E in H2.
      exact (IH a r H2).
Qed.

Lemma cp89f_sorted_before : forall l x y r,
  cp89_data_sortedN (l ++ y :: r) = true -> In x l -> (x < y)%N.
Proof.
  induction l as [|w l' IH]; intros x y r H Hin.
  - destruct Hin.
  - cbn [app] in H. destruct l' as [|w' l''].
    + cbn [cp89_data_sortedN] in H. apply andb_prop in H as [H1 _].
      apply N.ltb_lt in H1.
      destruct Hin as [Ex | Hin]; [|destruct Hin].
      rewrite <- Ex. exact H1.
    + cbn [cp89_data_sortedN] in H. apply andb_prop in H as [H1 H2].
      apply N.ltb_lt in H1.
      assert (Hyin : In y (l'' ++ y :: r))
        by (apply in_or_app; right; simpl; left; reflexivity).
      assert (Hwy : (w' < y)%N)
        by exact (cp89f_sorted_hd w' (l'' ++ y :: r) y H2 Hyin).
      destruct Hin as [Ex | Hin].
      * rewrite <- Ex. lia.
      * apply (IH x y r H2 Hin).
Qed.

Lemma cp89f_sorted_after : forall l y r x,
  cp89_data_sortedN (l ++ y :: r) = true -> In x r -> (y < x)%N.
Proof.
  intros l y r x H Hin.
  apply (cp89f_sorted_hd y r x).
  - exact (cp89f_sorted_suffix l y r H).
  - exact Hin.
Qed.

(* ---------- small carrier helpers ---------- *)

Lemma cp89f_two40_pos : N.ltb (0 : N) cp89_data_two40 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma cp89f_Npos_Z : forall n, (0 < n)%N -> Z.pos (cp89_data_Npos n) = Z.of_N n.
Proof.
  intros n H. destruct n as [|p]; [lia |]. destruct p; reflexivity.
Qed.

Lemma cp89f_nat_inj_le : forall a b : nat, (a <= b)%nat -> (N.of_nat a <= N.of_nat b)%N.
Proof. intros a b H. lia. Qed.

Lemma cp89f_lcm_ge : forall a b, (1 <= a)%N -> (1 <= b)%N -> (1 <= N.lcm a b)%N.
Proof.
  intros a b Ha Hb.
  assert (Hg : N.gcd a b <> 0%N).
  { intro Hg0. destruct (N.gcd_divide_l a b) as [t Ht].
    rewrite Hg0, N.mul_0_r in Ht. lia. }
  assert (Hg1 : (1 <= N.gcd a b)%N) by lia.
  destruct (N.gcd_divide_r a b) as [u Hbu].
  rewrite (N.mul_comm u (N.gcd a b)) in Hbu.
  assert (Hu1 : (1 <= u)%N) by nia.
  assert (Hbq : u = N.div b (N.gcd a b)).
  { apply (N.div_unique b (N.gcd a b) u (0 : N)).
    - apply N.lt_le_trans with (1 : N); [lia | exact Hg1].
    - rewrite Hbu at 1. rewrite N.add_0_r. reflexivity. }
  assert (Htex : exists t, a = N.mul t (N.gcd a b)).
  { apply N.gcd_divide_l. }
  destruct Htex as [t Ht].
  assert (Ht1 : (1 <= t)%N) by nia.
  unfold N.lcm. rewrite <- Hbq, Ht. nia.
Qed.

Lemma cp89f_lcm_upto_ge1 : forall m, (1 <= lcm_upto m)%N.
Proof.
  intro m. unfold lcm_upto.
  assert (Hgen : forall n : nat, (1 <= lcm_nat n)%N).
  { induction n as [|n IH]; cbn [lcm_nat].
    - lia.
    - apply cp89f_lcm_ge; [exact IH | cbn [N.of_nat Nat.succ]; lia]. }
  apply Hgen.
Qed.

(* ---------- the grid replay and the pointwise upper function ---------- *)

(* the numerator sum over the grid events with q0 <= n *)
Fixpoint cp89f_scan (evs : list (N * N * N * N)) (n : N) : N :=
  match evs with
  | nil => 0%N
  | (q0, _, cu, _) :: rest =>
      if N.leb q0 n then N.add cu (cp89f_scan rest n) else cp89f_scan rest n
  end.

Fixpoint cp89f_sum_cu (evs : list (N * N * N * N)) : N :=
  match evs with
  | nil => 0%N
  | (_, _, cu, _) :: rest => N.add cu (cp89f_sum_cu rest)
  end.

(* the replay walker: checks, per grid event with q0 >= 114, the running
   accumulator against Lplus_cert * q0, at the fixed scale 2^40 *)
Fixpoint cp89f_walk (evs : list (N * N * N * N)) (acc : N) : bool :=
  match evs with
  | nil => true
  | (q0, _, cu, _) :: rest =>
      let acc2 := N.add acc cu in
      let chk := if N.leb (114 : N) q0
                 then N.leb (N.mul (10000000000 : N) acc2)
                            (N.mul (10383834979 : N) (N.mul q0 cp89_data_two40))
                 else true
      in andb chk (cp89f_walk rest acc2)
  end.

(* the pointwise certified upper log-sum at n, in units of 1/2^40 *)
Definition psiN (n : nat) : Q :=
  Qmake (Z.of_N (cp89f_scan events_scaled (N.of_nat n))) cp89_data_two40pos.

Definition cp89f_upper_ok (n : nat) : bool :=
  Qle_bool (psiN n) (Qmult Lplus_cert (cp89_data_qN (N.of_nat n))).

Definition cp89f_find_event (n : N) : option (N * N * N * N) :=
  find (fun ev => N.eqb (match ev with (q0, _, _, _) => q0 end) n) events_scaled.

Definition cp89f_walk_run : bool := cp89f_walk events_scaled (0 : N).

Lemma cp89f_walk_true : cp89f_walk_run = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

(* the segment-start pin: the grid sum at 114, which carries the numerals
   of all events up to 113, is below Lplus_cert * 114 *)
Definition cp89f_start_run : bool :=
  N.leb (N.mul (10000000000 : N) (cp89f_scan events_scaled (114 : N)))
        (N.mul (10383834979 : N) (N.mul (114 : N) cp89_data_two40)).

Lemma cp89f_start_true : cp89f_start_run = true.
Proof. vm_cast_no_check (eq_refl true). Qed.

(* keep the kernel from delta-walking the 9700-event list while it
   checks the small proof terms below *)
Opaque events_scaled cp89f_scan cp89f_sum_cu cp89f_walk.

(* ---------- the walker extraction lemmas ---------- *)

Lemma cp89f_walk_app : forall pre suf acc,
  cp89f_walk (pre ++ suf) acc = true -> cp89f_walk suf (N.add acc (cp89f_sum_cu pre)) = true.
Proof.
  induction pre as [|e pre' IH]; intros suf acc H.
  - cbn [app cp89f_walk cp89f_sum_cu] in *. rewrite N.add_0_r. exact H.
  - destruct e as [[[q0 p] cu] cl].
    cbn [app] in H. cbn [cp89f_walk] in H. cbn [cp89f_sum_cu].
    apply andb_prop in H as [_ H2].
    specialize (IH suf (N.add acc cu) H2).
    rewrite N.add_assoc. exact IH.
Qed.

Lemma cp89f_walk_head : forall q0 p cu cl rest acc,
  cp89f_walk ((q0, p, cu, cl) :: rest) acc = true -> (114 <= q0)%N ->
  N.leb (N.mul (10000000000 : N) (N.add acc cu))
        (N.mul (10383834979 : N) (N.mul q0 cp89_data_two40)) = true.
Proof.
  intros q0 p cu cl rest acc H Hq.
  cbn [cp89f_walk] in H. apply andb_prop in H as [Hchk _].
  rewrite (proj2 (N.leb_le (114 : N) q0) Hq) in Hchk. exact Hchk.
Qed.

(* ---------- the scan lemmas ---------- *)

Lemma cp89f_scan_app : forall l1 l2 n,
  cp89f_scan (l1 ++ l2) n = N.add (cp89f_scan l1 n) (cp89f_scan l2 n).
Proof.
  induction l1 as [|e l1 IH]; intros l2 n.
  - cbn [app cp89f_scan]. rewrite N.add_0_l. reflexivity.
  - destruct e as [[[q0 p] cu] cl].
    cbn [app cp89f_scan]. rewrite IH.
    destruct (N.leb q0 n).
    + rewrite N.add_assoc. reflexivity.
    + reflexivity.
Qed.

Lemma cp89f_scan_all_le : forall evs n,
  (forall q0 p cu cl, In (q0, p, cu, cl) evs -> (q0 <= n)%N) ->
  cp89f_scan evs n = cp89f_sum_cu evs.
Proof.
  induction evs as [|e evs IH]; intros n Hall.
  - reflexivity.
  - destruct e as [[[q0 p] cu] cl].
    cbn [cp89f_scan cp89f_sum_cu].
    rewrite (proj2 (N.leb_le q0 n)
      (Hall q0 p cu cl (or_introl (eq_refl : (q0, p, cu, cl) = (q0, p, cu, cl))))).
    rewrite (IH n (fun q0' p' cu' cl' Hin => Hall q0' p' cu' cl' (or_intror Hin))).
    reflexivity.
Qed.

Lemma cp89f_scan_all_gt : forall evs n,
  (forall q0 p cu cl, In (q0, p, cu, cl) evs -> (n < q0)%N) ->
  cp89f_scan evs n = 0%N.
Proof.
  induction evs as [|e evs IH]; intros n Hall.
  - reflexivity.
  - destruct e as [[[q0 p] cu] cl].
    cbn [cp89f_scan].
    assert (Hlt : (n < q0)%N) by (apply (Hall q0 p cu cl); left; reflexivity).
    rewrite (proj2 (N.leb_gt q0 n) Hlt).
    exact (IH n (fun q0' p' cu' cl' Hin => Hall q0' p' cu' cl' (or_intror Hin))).
Qed.

Lemma cp89f_scan_step : forall evs n,
  (forall q0 p cu cl, In (q0, p, cu, cl) evs -> q0 <> N.succ n)%N ->
  cp89f_scan evs (N.succ n) = cp89f_scan evs n.
Proof.
  induction evs as [|e evs IH]; intros n Hall.
  - reflexivity.
  - destruct e as [[[q0 p] cu] cl].
    cbn [cp89f_scan].
    destruct (N.leb q0 (N.succ n)) eqn:E1.
    + apply N.leb_le in E1.
      destruct (N.le_gt_cases q0 n) as [Hle | Hgt].
      * rewrite (proj2 (N.leb_le q0 n) Hle).
        rewrite (IH n (fun q0' p' cu' cl' Hin => Hall q0' p' cu' cl' (or_intror Hin))).
        reflexivity.
      * exfalso.
        assert (Heq : q0 = N.succ n) by lia.
        exact (Hall q0 p cu cl
                 (or_introl (eq_refl : (q0, p, cu, cl) = (q0, p, cu, cl))) Heq).
    + apply N.leb_gt in E1.
      rewrite (IH n (fun q0' p' cu' cl' Hin => Hall q0' p' cu' cl' (or_intror Hin))).
      assert (Hlt2 : (n < q0)%N) by lia.
      rewrite (proj2 (N.leb_gt q0 n) Hlt2).
      reflexivity.
Qed.

(* ---------- the Q translation of the scale-2^40 inequality ---------- *)

Lemma cp89f_scale_le : forall num qn,
  N.leb (N.mul (10000000000 : N) num)
        (N.mul (10383834979 : N) (N.mul qn cp89_data_two40)) = true ->
  Qle_bool (Qmake (Z.of_N num) cp89_data_two40pos)
           (Qmult Lplus_cert (cp89_data_qN qn)) = true.
Proof.
  intros num qn H.
  unfold Qle_bool, Qmult, Lplus_cert, cp89_data_qN.
  cbn [Qnum Qden].
  change (Z.pos (10000000000 * 1)) with (Z.pos 10000000000).
  assert (HP2 : Z.pos cp89_data_two40pos = Z.of_N cp89_data_two40).
  { unfold cp89_data_two40pos. apply cp89f_Npos_Z. apply N.ltb_lt. exact cp89f_two40_pos. }
  rewrite HP2.
  apply Z.leb_le.
  apply N.leb_le in H.
  pose proof (proj1 (N2Z.inj_le
    (N.mul (10000000000 : N) num)
    (N.mul (10383834979 : N) (N.mul qn cp89_data_two40))) H) as HZ.
  rewrite !N2Z.inj_mul in HZ.
  cbn [Z.of_N] in HZ.
  set (T := Z.of_N cp89_data_two40) in *.
  set (N2 := Z.of_N num) in *. set (Q2 := Z.of_N qn) in *.
  assert (HT : (0 < T)%Z).
  { apply (proj1 (N2Z.inj_lt (0 : N) cp89_data_two40)).
    apply N.ltb_lt. exact cp89f_two40_pos. }
  assert (Hm : (Z.pos 10000000000 * N2 * T
                <= Z.pos 10383834979 * (Q2 * T) * T)%Z).
  { apply Z.mul_le_mono_nonneg_r; [lia | exact HZ]. }
  nia.
Qed.

Lemma cp89f_qN_scale_mono : forall a b : N, (a <= b)%N ->
  Qle_bool (Qmult Lplus_cert (cp89_data_qN a)) (Qmult Lplus_cert (cp89_data_qN b)) = true.
Proof.
  intros a b Hab.
  unfold Qle_bool, Qmult, Lplus_cert, cp89_data_qN.
  cbn [Qnum Qden].
  change (Z.pos (10000000000 * 1)) with (Z.pos 10000000000).
  pose proof (proj1 (N2Z.inj_le a b) Hab) as HZ.
  nia.
Qed.

(* ---------- the per-event bound as a universal statement ---------- *)

Lemma cp89f_scan_suffix_zero : forall pre q0 suf,
  cp89_data_sortedN (map cp89f_fst4 pre ++ q0 :: map cp89f_fst4 suf) = true ->
  cp89f_scan suf q0 = 0%N.
Proof.
  intros pre q0 suf Has.
  apply cp89f_scan_all_gt. intros q0' p' cu' cl' Hin'.
  exact (cp89f_sorted_after
          (map cp89f_fst4 pre)
          q0
          (map cp89f_fst4 suf)
          q0' Has
          (in_map cp89f_fst4 suf (q0', p', cu', cl') Hin')).
Qed.

Lemma cp89f_scan_prefix_sum : forall pre q0 suf,
  cp89_data_sortedN (map cp89f_fst4 pre ++ q0 :: map cp89f_fst4 suf) = true ->
  cp89f_scan pre q0 = cp89f_sum_cu pre.
Proof.
  intros pre q0 suf Has.
  apply cp89f_scan_all_le. intros q0' p' cu' cl' Hin'.
  apply N.lt_le_incl.
  exact (cp89f_sorted_before
          (map cp89f_fst4 pre)
          q0' q0
          (map cp89f_fst4 suf)
          Has
          (in_map cp89f_fst4 pre (q0', p', cu', cl') Hin')).
Qed.

Lemma cp89f_upper_ok_at_event : forall q0 p cu cl pre suf,
  events_scaled = pre ++ (q0, p, cu, cl) :: suf -> (114 <= q0)%N ->
  cp89f_upper_ok (N.to_nat q0) = true.
Proof.
  intros q0 p cu cl pre suf Hsplit Hq.
  unfold cp89f_upper_ok, psiN. rewrite !N2Nat.id.
  pose proof cp89f_walk_true as Hw. unfold cp89f_walk_run in Hw.
  rewrite Hsplit in Hw.
  apply cp89f_walk_app in Hw.
  cbn [cp89f_walk] in Hw.
  destruct (N.leb (114 : N) q0) eqn:Eg.
  - apply andb_prop in Hw as [Hw _].
    rewrite Hsplit. rewrite cp89f_scan_app.
    cbn [cp89f_scan]. rewrite N.leb_refl.
    pose proof cp89f_events_asc_true as Has. unfold cp89f_events_asc in Has.
    rewrite Hsplit, map_app, map_cons in Has.
    assert (Hsuf0 := cp89f_scan_suffix_zero pre q0 suf Has).
    assert (Hpre := cp89f_scan_prefix_sum pre q0 suf Has).
    rewrite Hpre, Hsuf0. rewrite N.add_0_r.
    rewrite N.add_0_l in Hw.
    apply (cp89f_scale_le (N.add (cp89f_sum_cu pre) cu) q0). exact Hw.
  - exfalso. apply N.leb_gt in Eg. lia.
Qed.

Lemma cp89f_event_upper : forall q0 p cu cl,
  In (q0, p, cu, cl) events_scaled -> (114 <= q0)%N ->
  cp89f_upper_ok (N.to_nat q0) = true.
Proof.
  intros q0 p cu cl Hin Hq.
  apply in_split in Hin. destruct Hin as [pre [suf Heq]].
  exact (cp89f_upper_ok_at_event q0 p cu cl pre suf Heq Hq).
Qed.

(* ---------- the deliverable ---------- *)

(* the segment-start point: psiN is constant on [114, 121) and the pin
   cp89f_start_true closes it *)
Lemma cp89f_upper_ok_at_114 : cp89f_upper_ok 114%nat = true.
Proof.
  unfold cp89f_upper_ok, psiN.
  apply (cp89f_scale_le (cp89f_scan events_scaled (114 : N)) (114 : N)).
  exact cp89f_start_true.
Qed.

(* a grid point of the domain carries its per-event bound *)
Lemma cp89f_upper_ok_event_at : forall k q0 p cu cl : N,
  (114 <= k)%N ->
  cp89f_find_event k = Some (q0, p, cu, cl) ->
  cp89f_upper_ok (N.to_nat k) = true.
Proof.
  intros k q0 p cu cl Hk Hfind.
  unfold cp89f_find_event in Hfind. apply find_some in Hfind.
  destruct Hfind as [Hin Hpred].
  apply N.eqb_eq in Hpred.
  assert (Hq : (114 <= q0)%N).
  { rewrite Hpred. exact Hk. }
  pose proof (cp89f_event_upper q0 p cu cl Hin Hq) as Hv.
  rewrite Hpred in Hv. exact Hv.
Qed.

(* between grid points psiN is constant *)
Lemma cp89f_psiN_step_none : forall k : nat,
  cp89f_find_event (N.of_nat (S k)) = None -> psiN (S k) = psiN k.
Proof.
  intros k Hnone.
  unfold psiN.
  rewrite Nat2N.inj_succ.
  do 2 f_equal.
  apply cp89f_scan_step.
  rewrite Nat2N.inj_succ in Hnone.
  intros q0' p' cu' cl' Hin.
  assert (Hf := find_none
    (fun ev => N.eqb (match ev with (q0, _, _, _) => q0 end)
                     (N.succ (N.of_nat k)))
    events_scaled Hnone (q0', p', cu', cl') Hin).
  apply N.eqb_neq. exact Hf.
Qed.

Lemma cp89f_upper_ok_step : forall k : nat,
  cp89f_upper_ok k = true ->
  cp89f_find_event (N.of_nat (S k)) = None ->
  cp89f_upper_ok (S k) = true.
Proof.
  intros k IHk Hnone.
  assert (Hstep : psiN (S k) = psiN k) by (apply cp89f_psiN_step_none; exact Hnone).
  unfold cp89f_upper_ok in IHk. unfold cp89f_upper_ok.
  rewrite Hstep.
  apply Qle_bool_iff.
  apply (Qle_trans _ (Qmult Lplus_cert (cp89_data_qN (N.of_nat k)))).
  - apply Qle_bool_iff. exact IHk.
  - apply (proj1 (Qle_bool_iff
        (Qmult Lplus_cert (cp89_data_qN (N.of_nat k)))
        (Qmult Lplus_cert (cp89_data_qN (N.of_nat (S k)))))).
    apply cp89f_qN_scale_mono.
    rewrite Nat2N.inj_succ. apply N.le_succ_diag_r.
Qed.

(* the bounded strong induction behind the deliverable *)
Lemma cp89f_upper_ok_bounded : forall bd : nat, forall n : nat, (n <= bd)%nat ->
  (114 <= n)%nat -> (n < 100000)%nat -> cp89f_upper_ok n = true.
Proof.
  induction bd as [|bd IH]; intros n Hnb Hlo Hhi.
  - lia.
  - destruct (Nat.eq_dec n (S bd)) as [Es | NE].
    + destruct (Nat.eq_dec n (114 : nat)) as [E114 | NE114].
      * rewrite E114. exact cp89f_upper_ok_at_114.
      * destruct n as [|k].
        { lia. }
        destruct (cp89f_find_event (N.of_nat (S k)))
          as [[[[q0 p] cu] cl] | ] eqn:Ef.
        -- pose proof (cp89f_upper_ok_event_at (N.of_nat (S k)) q0 p cu cl
                          (cp89f_nat_inj_le 114%nat (S k) Hlo) Ef) as Hv.
           rewrite Nat2N.id in Hv. exact Hv.
        -- apply (cp89f_upper_ok_step k).
           ++ apply (IH k); lia.
           ++ exact Ef.
    + apply (IH n); [lia | exact Hlo | exact Hhi].
Qed.

Lemma psi_upper_finite_segment : forall n : nat,
  (114 <= n)%nat -> (n < 100000)%nat -> cp89f_upper_ok n = true.
Proof.
  intros n Hlo Hhi.
  exact (cp89f_upper_ok_bounded n n (Nat.le_refl n) Hlo Hhi).
Qed.

(* ---------- the discrete psi skeleton on the lcm side ---------- *)

Lemma cp89f_coprime_mul_divide : forall a b c,
  (a | c)%N -> (b | c)%N -> N.gcd a b = 1%N -> (a * b | c)%N.
Proof.
  intros a b c Ha Hb Hg.
  destruct Ha as [k Hk]. rewrite Hk in Hb.
  rewrite (N.mul_comm k a) in Hb.
  assert (Hbk : (b | k)%N).
  { apply (N.gauss b a k Hb). rewrite N.gcd_comm. exact Hg. }
  destruct Hbk as [j Hj].
  exists j. rewrite Hk, Hj. ring.
Qed.

Lemma cp89f_lcm_absorb : forall a b, (a <> 0)%N -> (b | a)%N -> N.lcm a b = a%N.
Proof.
  intros a b Ha Hb.
  assert (Hb0 : b <> 0%N).
  { intro Eb. destruct Hb as [t Ht]. rewrite Eb, N.mul_0_r in Ht. lia. }
  assert (Hgcd : N.gcd a b = b%N).
  { apply N.divide_antisym.
    - exact (N.gcd_divide_r a b).
    - apply N.gcd_greatest; [exact Hb | apply N.divide_refl]. }
  unfold N.lcm. rewrite Hgcd.
  assert (Hbb : (b / b = 1)%N).
  { symmetry. apply (N.div_unique b b 1 (0 : N));
      [lia | rewrite N.mul_1_r; lia]. }
  rewrite Hbb, N.mul_1_r. reflexivity.
Qed.

(* the jump identity: at the prime power p^e the exact p-adic exponent
   of lcm_upto is exactly e *)
Lemma cp89f_pex_lcm_upto_ppow : forall p e, cp89c_primespec p -> (1 <= e)%N ->
  cp89_pex p e (lcm_upto (N.pow p e)).
Proof.
  intros p e Hp He. unfold cp89_pex. split.
  - apply divide_lcm_upto.
    + assert (Hp2 : (2 <= p)%N) by (destruct Hp as [H _]; exact H).
      assert (Hge : (2 <= N.pow p e)%N).
      { pose proof (N.pow_le_mono_r p (1 : N) e ltac:(lia) He) as H1.
        rewrite N.pow_1_r in H1. lia. }
      lia.
    + apply N.le_refl.
  - intro Hc.
    assert (Hp2 : (2 <= p)%N) by (destruct Hp as [H _]; exact H).
    pose proof (cp89_ppow_le_lcm_upto (N.pow p e) p (N.succ e) Hp
                  (proj1 (N.succ_le_mono (0 : N) e) (N.le_0_l e)) Hc) as Hle.
    assert (H1p : (1 < p)%N) by lia.
    assert (Hes : (e < N.succ e)%N) by (apply N.lt_succ_diag_r).
    pose proof (N.pow_lt_mono_r p e (N.succ e) H1p Hes) as Hlt.
    lia.
Qed.

(* the twin: just below the prime power the exact exponent is e - 1 *)
Lemma cp89f_pex_lcm_upto_ppow_pred : forall p e, cp89c_primespec p -> (1 <= e)%N ->
  cp89_pex p (N.pred e) (lcm_upto (N.pred (N.pow p e))).
Proof.
  intros p e Hp He.
  assert (Hp2 : (2 <= p)%N) by (destruct Hp as [H _]; exact H).
  assert (Hsp : N.succ (N.pred e) = e) by (apply N.succ_pred; lia).
  assert (Hlt : (N.pow p (N.pred e) < N.pow p e)%N).
  { apply N.pow_lt_mono_r; lia. }
  assert (Hpe2 : (2 <= N.pow p e)%N).
  { pose proof (N.pow_le_mono_r p (1 : N) e ltac:(lia) He) as H1.
    rewrite N.pow_1_r in H1. lia. }
  assert (Hpe1 : (1 <= N.pow p (N.pred e))%N).
  { pose proof (N.pow_le_mono_r p (0 : N) (N.pred e) ltac:(lia)
                  (N.le_0_l (N.pred e))) as H1.
    rewrite N.pow_0_r in H1. lia. }
  unfold cp89_pex. split.
  + apply divide_lcm_upto; lia.
  + rewrite Hsp. exact (cp89_ppow_notdivides_below p e Hp He).
Qed.

(* every integer at least 2 either divides the lcm of the integers below
   it or is a prime power *)
Lemma cp89f_div_lcm_pred_or_ppow : forall m, (2 <= m)%N ->
  (m | lcm_upto (N.pred m))%N \/ exists p f, cp89c_primespec p /\ m = N.pow p f.
Proof.
  assert (Hb : forall bd : nat, forall m : N, (m <= N.of_nat bd)%N -> (2 <= m)%N ->
    (m | lcm_upto (N.pred m))%N \/ exists p f, cp89c_primespec p /\ m = N.pow p f).
  { induction bd as [|bd IH]; intros m Hmb H2.
    - cbn [N.of_nat] in Hmb. lia.
    - destruct (N.eq_dec m (N.succ (N.of_nat bd))) as [Em | NE].
      + destruct (cp89c_prime_divisor m H2) as [q [Hq Hqm]].
        destruct Hqm as [s Hs].
        assert (Hq1 : (1 <= m)%N) by lia.
        destruct (cp89_pex_exists q Hq m m Hq1 (N.le_refl m)) as [a [Ha1 Ha2]].
        destruct (cp89_pex_split q a m Hq (conj Ha1 Ha2) Hq1) as [Hsplit Hnotdiv].
        remember (N.div m (N.pow q a)) as t eqn:Etf.
        destruct (N.eq_dec t (1 : N)) as [Et | NEt].
        * right. exists q, a. split; [exact Hq |].
          rewrite Hsplit, Et, N.mul_1_r. reflexivity.
        * assert (Hqa : (1 <= a)%N).
          { destruct (N.eq_dec a (0 : N)) as [Ea | NEa].
            - exfalso. apply Ha2.
              rewrite Ea, cp89c_pow_succ, N.pow_0_r, N.mul_1_r.
              exists s. exact Hs.
            - lia. }
          assert (Hq2 : (2 <= q)%N) by exact (proj1 Hq).
          assert (Hq0 : q <> 0%N).
          { intro Hq0x. pose proof (proj1 Hq) as Hp2x. lia. }
          assert (Hpa : (2 <= N.pow q a)%N).
          { pose proof (N.pow_le_mono_r q (1 : N) a Hq0 Hqa) as H1.
            rewrite N.pow_1_r in H1. lia. }
          assert (Ht2 : (2 <= t)%N) by lia.
          assert (Htlt : (t < m)%N).
          { assert (H2t : (N.mul (2 : N) t <= m)%N).
            { rewrite Hsplit. apply N.mul_le_mono_r. exact Hpa. }
            nia. }
          assert (Htle : (t <= N.pred m)%N) by lia.
          assert (Hposm : (0 < m)%N).
          { apply N.lt_le_trans with (1 : N); [lia | exact Hq1]. }
          assert (Hqam : (N.pow q a <= m)%N).
          { apply N.divide_pos_le; [exact Hposm | exact Ha1]. }
          assert (Hqale : (N.pow q a <= N.pred m)%N) by nia.
          assert (H1qa : (1 <= N.pow q a)%N) by lia.
          destruct (IH t ltac:(lia) Ht2) as [Htdiv | [r [g [Hr Hrt]]]].
          -- left. rewrite Hsplit. apply cp89f_coprime_mul_divide.
             ++ apply divide_lcm_upto; lia.
             ++ apply divide_lcm_upto; lia.
             ++ apply cp89_gcd_ppow_coprime; [exact Hq | exact Hnotdiv].
          -- destruct (N.eq_dec r q) as [Erq | NErq].
             ++ right. exists q, (N.add a g). split; [exact Hq |].
                rewrite Hsplit, Hrt, Erq, <- N.pow_add_r. reflexivity.
             ++ left. rewrite Hrt in Hnotdiv. rewrite Hsplit, Hrt.
                apply cp89f_coprime_mul_divide.
                ** apply divide_lcm_upto; lia.
                ** apply divide_lcm_upto; lia.
                ** apply cp89_gcd_ppow_coprime.
                   --- exact Hq.
                   --- exact Hnotdiv.
    + assert (Hmb2 : (m <= N.of_nat bd)%N) by (rewrite Nat2N.inj_succ in Hmb; lia).
      apply (IH m Hmb2 H2). }
  intros m H2.
  assert (Hml : (m <= N.of_nat (N.to_nat m))%N) by (rewrite N2Nat.id; apply N.le_refl).
  exact (Hb (N.to_nat m) m Hml H2).
Qed.

(* constancy between jumps: the lcm of 1 .. m does not move at m exactly
   when m is not a prime power *)
Lemma cp89f_lcm_upto_const_nonjump : forall m, (2 <= m)%N ->
  (forall p f, cp89c_primespec p -> N.pow p f <> m)%N ->
  lcm_upto m = lcm_upto (N.pred m).
Proof.
  intros m H2 Hno.
  replace m with (N.succ (N.pred m)) by (apply N.succ_pred; lia).
  replace m with (N.succ (N.pred m)) in Hno by (apply N.succ_pred; lia).
  replace (N.pred (N.succ (N.pred m))) with (N.pred m)
    by (symmetry; apply N.pred_succ).
  rewrite cp89_lcm_upto_succ.
  apply cp89f_lcm_absorb.
  - pose proof (cp89f_lcm_upto_ge1 (N.pred m)). lia.
  - destruct (cp89f_div_lcm_pred_or_ppow (N.succ (N.pred m)) ltac:(lia))
      as [Hd | [p [f [Hp Hpf]]]].
    + rewrite N.pred_succ in Hd. exact Hd.
    + exfalso. apply (Hno p f Hp (eq_sym Hpf)).
Qed.

Print Assumptions psi_upper_finite_segment.
Print Assumptions cp89f_event_upper.
Print Assumptions cp89f_lcm_upto_const_nonjump.
Print Assumptions cp89f_walk_true.
Print Assumptions cp89f_start_true.
