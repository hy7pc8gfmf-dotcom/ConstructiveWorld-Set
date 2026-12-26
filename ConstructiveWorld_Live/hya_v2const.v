(* ========================================================================= *)
(* Mission.        v2-constancy of the ZZ2020 linear-form family (A_n, B_n)  *)
(*                 by the premise-volume route, plus the band-family face:   *)
(*                 the linear form is never congruent to +1 or -1 modulo     *)
(*                 2^c on the residual band.  LN2V2 landing wave, cleaned    *)
(*                 (dated) (comment/header face only; statements kept).   *)
(* Dependencies.   Rocq Stdlib only (ZArith, Lia, List); self-contained, no  *)
(*                 in-tree module dependencies.                              *)
(* References.     Source face (paths-not-contents): ConstructiveWorld_Live/ *)
(*                 piu_zz_e_carrier.v:659 = piu_mu_ZleT 1 (Z.abs (A n *      *)
(*                 Z.of_nat q + B n * p)), limb 2 of escape premise Hesc     *)
(*                 (Section EC :638-672); survey wave-red32-007/local premise.md*)
(*                 (s4.1-4.4, s5, gap s5.4); census wave-red32-003/clear-1/  *)
(*                 findings/report.md r06; tables_extracted.json planb3_g1_A *)
(*                 l.47-50 planb3_g1_B l.94-97, d_n 30464/512/128/320.       *)
(* Constructivity. Zero assumption imports, zero Postulated, zero Coq.Reals; *)
(*                 no Section-level assumption variables: every conditionality *)
(*                 is an explicit antecedent.  [proved-machine] v2_constancy_*)
(*                 C2, v2const_q_invariant, linform_not_pm1(_dv), face/band  *)
(*                 tables, batteries (red32-007 return-package four-proof    *)
(*                 receipt rc0/coqchk-postulates-none/Closed; seat did not       *)
(*                 recompile).  [conditional] parity_route_conditional:      *)
(*                 engine proved, HE/HO channel-step carriers are antecedents*)
(*                 NOT discharged (s5.4 gap); [program] n<=40; E-a: nothing  *)
(*                 about pi normality; numerals self-pinned by vm_compute;   *)
(*                 exact2 c x := x mod 2^c = 0 /\ x mod 2^(c+1) = 2^c        *)
(*                 renders v2(x) = c for x <> 0.                             *)
(* Build.          coqc -Q <sandbox root> "" hya_v2const.v  (900 s cap; .vo  *)
(*                 magic 60bc; gates: poison zero, five fields, coqchk       *)
(*                 postulates zero).                                             *)
(* ========================================================================= *)

Require Import ZArith.
Require Import Lia.
Require Import List.
Import ListNotations.
Open Scope Z_scope.
Local Open Scope bool_scope.

(* ================================================================= *)
(* 1. parity dichotomy (the Z.even / Z.odd path, existence form)      *)
(* ================================================================= *)

Lemma parity_split : forall u : Z,
  (exists k : Z, u = 2 * k) \/ (exists k : Z, u = 2 * k + 1).
Proof.
  intros u. destruct (Z.eq_dec (u mod 2) 0) as [H0 | H1].
  - left. exists (u / 2).
    pose proof (Z.div_mod u 2 ltac:(lia)) as Hdm. rewrite H0 in Hdm. lia.
  - right. exists (u / 2).
    pose proof (Z.div_mod u 2 ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound u 2 ltac:(lia)) as Hb.
    assert (Hu1 : u mod 2 = 1) by lia. lia.
Qed.

Definition oddz (u : Z) : Prop := exists k : Z, u = 2 * k + 1.

(* ================================================================= *)
(* 2. powers of two                                                   *)
(* ================================================================= *)

Lemma pow2_pos : forall c : Z, 0 <= c -> 0 < 2 ^ c.
Proof.
  intros c Hc.
  assert (Hle : 2 ^ 0 <= 2 ^ c) by (apply Z.pow_le_mono_r; lia).
  rewrite Z.pow_0_r in Hle. lia.
Qed.

Lemma pow2_ge2 : forall c : Z, 1 <= c -> 2 <= 2 ^ c.
Proof.
  intros c Hc.
  assert (Hle : 2 ^ 1 <= 2 ^ c) by (apply Z.pow_le_mono_r; lia).
  rewrite Z.pow_1_r in Hle. lia.
Qed.

(* (X * t) mod X = 0 for positive X (rides Z.mod_mul: (a*b) mod b = 0) *)
Lemma mul_mod0 : forall X t : Z, 0 < X -> (X * t) mod X = 0.
Proof.
  intros X t HX. rewrite Z.mul_comm. apply Z.mod_mul. lia.
Qed.

(* ================================================================= *)
(* 3. exact valuation of an odd multiple (the residue-form core)      *)
(* ================================================================= *)

Lemma val_odd_mult : forall (c u : Z), 0 <= c -> oddz u ->
  (2 ^ c * u) mod 2 ^ c = 0 /\ (2 ^ c * u) mod 2 ^ Z.succ c = 2 ^ c.
Proof.
  intros c u Hc [j Hj]. rewrite Hj.
  assert (Hp : 0 < 2 ^ c) by (apply pow2_pos; lia).
  split.
  - apply mul_mod0; exact Hp.
  - assert (Hs : 2 ^ Z.succ c = 2 * 2 ^ c) by (apply Z.pow_succ_r; lia).
    rewrite Hs.
    replace (2 ^ c * (2 * j + 1)) with (2 ^ c + j * (2 * 2 ^ c)) by ring.
    rewrite Z.mod_add by lia.
    apply Z.mod_small. lia.
Qed.

(* divisibility form: x = 2^c * w from x mod 2^c = 0 *)
Lemma exact_val_form : forall (c x : Z), 0 <= c -> x mod 2 ^ c = 0 ->
  exists w : Z, x = 2 ^ c * w.
Proof.
  intros c x Hc Hm.
  assert (Hp : 2 ^ c <> 0) by (pose proof (pow2_pos c Hc); lia).
  exists (x / 2 ^ c).
  pose proof (Z.div_mod x (2 ^ c) Hp) as Hdm. rewrite Hm in Hdm. lia.
Qed.

(* the quotient of an exactly-c-valued number is odd *)
Lemma quotient_odd : forall (c x w : Z), 0 <= c -> x = 2 ^ c * w ->
  x mod 2 ^ Z.succ c <> 0 -> oddz w.
Proof.
  intros c x w Hc Hxw Hne.
  destruct (parity_split w) as [[k Hk] | [k Hk]].
  - exfalso. apply Hne.
    assert (Hs : 2 ^ Z.succ c = 2 * 2 ^ c) by (apply Z.pow_succ_r; lia).
    assert (Hp : 0 < 2 * 2 ^ c) by (pose proof (pow2_pos c Hc); lia).
    rewrite Hxw, Hk, Hs.
    replace (2 ^ c * (2 * k)) with ((2 * 2 ^ c) * k) by ring.
    apply mul_mod0; exact Hp.
  - unfold oddz. exists k. exact Hk.
Qed.

(* odd times odd is odd *)
Lemma odd_mul : forall x y : Z, oddz x -> oddz y -> oddz (x * y).
Proof.
  intros x y [a Ha] [b Hb].
  exists (2 * (a * b) + a + b). rewrite Ha, Hb. ring.
Qed.

(* multiplying an exact-c-valued p by an odd h preserves the exact value c *)
Lemma odd_mul_exact : forall (h p c : Z), oddz h -> 0 <= c ->
  p mod 2 ^ c = 0 -> p mod 2 ^ Z.succ c <> 0 ->
  (h * p) mod 2 ^ c = 0 /\ (h * p) mod 2 ^ Z.succ c = 2 ^ c.
Proof.
  intros h p c Hh Hc Hm1 Hm2.
  destruct (exact_val_form c p Hc Hm1) as [w Hw].
  destruct (quotient_odd c p w Hc Hw Hm2) as [i Hi].
  assert (How : oddz (h * w)) by (apply odd_mul; [exact Hh | unfold oddz; exists i; exact Hi]).
  assert (Hhp : h * p = 2 ^ c * (h * w)) by (rewrite Hw; ring).
  rewrite Hhp.
  destruct (val_odd_mult c (h * w) Hc How) as [V1 V2]. split; [exact V1 | exact V2].
Qed.

(* ================================================================= *)
(* 4. the C2 theorem (local premise.md section 4.2, three-line 2-adic    *)
(*    bookkeeping, all hypotheses as explicit antecedents)            *)
(* ================================================================= *)

(* exact-residue rendering of v2(x) = c (x <> 0 follows from the second conjunct) *)
Definition exact2 (c x : Z) : Prop :=
  x mod 2 ^ c = 0 /\ x mod 2 ^ Z.succ c = 2 ^ c.

(* the premise-volume antecedent block, packaged once *)
Definition c2hyp (d g h p delta beta : Z) : Prop :=
  0 <= delta /\ 0 <= beta /\ h mod 2 = 1 /\
  g mod 2 ^ Z.succ beta = 0 /\
  p mod 2 ^ beta = 0 /\ p mod 2 ^ Z.succ beta <> 0 /\
  d mod 2 ^ delta = 0 /\ d mod 2 ^ Z.succ delta <> 0.

(* C2: if v2(h)=0 (h odd), 2^(beta+1) divides g, v2(p)=beta (p <> 0),
   and v2(d)=delta exactly, then for every q in Z:
   v2(A*q + B*p) = delta + beta = v2(B) + v2(p), independent of q.
   Rendering: exact2 (delta + beta) (A*q + B*p). Unconditional theorem:
   the antecedents are arithmetic statements about the parameters, carried
   by no Section-level assumption variable and no axiom. *)
Theorem v2_constancy_C2 : forall (A B d g h p q delta beta : Z),
  A = d * g -> B = d * h -> c2hyp d g h p delta beta ->
  exact2 (delta + beta) (A * q + B * p).
Proof.
  intros A B d g h p q delta beta HAd HBh
         [Hd0 [Hb0 [Hh [Hg [Hpb1 [Hpb2 [Hdd1 Hdd2]]]]]]].
  (* oddness of h from the residue fact *)
  assert (Hodd_h : oddz h).
  { unfold oddz. destruct (parity_split h) as [[k Hk] | [k Hk]].
    - exfalso. assert (H0 : (2 * k) mod 2 = 0) by (apply mul_mod0; lia).
      rewrite Hk in Hh. lia.
    - exists k. exact Hk. }
  (* exact beta at h*p *)
  assert (Hhp : exact2 beta (h * p)).
  { unfold exact2. apply odd_mul_exact; assumption. }
  destruct Hhp as [Hhp1 Hhp2].
  (* g*q is divisible by 2^(beta+1) *)
  destruct (exact_val_form (Z.succ beta) g ltac:(lia) Hg) as [g' Hg'].
  assert (Hs : 2 ^ Z.succ beta = 2 * 2 ^ beta) by (apply Z.pow_succ_r; lia).
  rewrite Hs in Hg'.
  assert (Hgq : (g * q) mod 2 ^ Z.succ beta = 0).
  { assert (Hp : 0 < 2 * 2 ^ beta) by (pose proof (pow2_pos beta Hb0); lia).
    rewrite Hg', Hs.
    replace (2 * 2 ^ beta * g' * q) with ((2 * 2 ^ beta) * (g' * q)) by ring.
    apply mul_mod0; exact Hp. }
  (* the sum g*q + h*p is exactly beta-valued (dominance: the two valuations
     beta and beta+1+v2(q) differ, the odd part survives) *)
  destruct (exact_val_form beta (h * p) Hb0 Hhp1) as [w Hw].
  assert (Hhp2n : (h * p) mod 2 ^ Z.succ beta <> 0).
  { rewrite Hhp2. pose proof (pow2_pos beta Hb0). lia. }
  destruct (quotient_odd beta (h * p) w Hb0 Hw Hhp2n) as [i Hi].
  assert (Hsum : g * q + h * p = 2 ^ beta * (2 * (g' * q + i) + 1)).
  { rewrite Hg', Hw, Hi. ring. }
  assert (Hsumval :
    (2 ^ beta * (2 * (g' * q + i) + 1)) mod 2 ^ beta = 0 /\
    (2 ^ beta * (2 * (g' * q + i) + 1)) mod 2 ^ Z.succ beta = 2 ^ beta).
  { apply val_odd_mult; [lia | exists (g' * q + i); reflexivity]. }
  (* scale by d, exact delta *)
  destruct (exact_val_form delta d Hd0 Hdd1) as [d' Hd'].
  destruct (quotient_odd delta d d' Hd0 Hd' Hdd2) as [j' Hj'].
  assert (HL : A * q + B * p =
    2 ^ (delta + beta) * ((2 * j' + 1) * (2 * (g' * q + i) + 1))).
  { rewrite HAd, HBh.
    replace (d * g * q + d * h * p) with (d * (g * q + h * p)) by ring.
    rewrite Hd', Hj', Hsum.
    rewrite (Z.pow_add_r 2 delta beta ltac:(lia) ltac:(lia)). ring. }
  assert (HoddL : exists m, (2 * j' + 1) * (2 * (g' * q + i) + 1) = 2 * m + 1).
  { apply odd_mul.
    - unfold oddz. exists j'. reflexivity.
    - unfold oddz. exists (g' * q + i). reflexivity. }
  destruct HoddL as [m Hm].
  unfold exact2. rewrite HL, Hm.
  apply (val_odd_mult (delta + beta) (2 * m + 1)); [lia | exists m; reflexivity].
Qed.

(* q-invariance corollary: equal residues for all q, q' *)
Theorem v2const_q_invariant : forall (A B d g h p q q' delta beta : Z),
  A = d * g -> B = d * h -> c2hyp d g h p delta beta ->
  (A * q + B * p) mod 2 ^ Z.succ (delta + beta) =
  (A * q' + B * p) mod 2 ^ Z.succ (delta + beta).
Proof.
  intros A B d g h p q q' delta beta HAd HBh Hc.
  destruct (v2_constancy_C2 A B d g h p q delta beta HAd HBh Hc) as [_ Hr1].
  destruct (v2_constancy_C2 A B d g h p q' delta beta HAd HBh Hc) as [_ Hr2].
  rewrite Hr1, Hr2. reflexivity.
Qed.

(* self-contained divides wrapper (no reliance on library notation) *)
Definition dv (a b : Z) : Prop := exists k : Z, b = a * k.

(* ================================================================= *)
(* 5. the band-family statement face: never +1 or -1 modulo 2^c       *)
(* ================================================================= *)

Theorem linform_not_pm1 : forall (A B d g h p q delta beta : Z),
  A = d * g -> B = d * h -> c2hyp d g h p delta beta -> 1 <= delta + beta ->
  (A * q + B * p) mod 2 ^ (delta + beta) <> 1 /\
  (A * q + B * p) mod 2 ^ (delta + beta) <> 2 ^ (delta + beta) - 1.
Proof.
  intros A B d g h p q delta beta HAd HBh Hc Hge.
  destruct (v2_constancy_C2 A B d g h p q delta beta HAd HBh Hc) as [Hz _].
  split; intro He; rewrite Hz in He.
  - lia.
  - pose proof (pow2_ge2 (delta + beta) Hge) as Hp. lia.
Qed.

(* divides form: 2^(delta+beta) never divides L-1 nor L+1 *)
Theorem linform_not_pm1_dv : forall (A B d g h p q delta beta : Z),
  A = d * g -> B = d * h -> c2hyp d g h p delta beta -> 1 <= delta + beta ->
  ~ dv (2 ^ (delta + beta)) (A * q + B * p - 1) /\
  ~ dv (2 ^ (delta + beta)) (A * q + B * p + 1).
Proof.
  intros A B d g h p q delta beta HAd HBh Hc Hge.
  assert (HM : 2 <= 2 ^ (delta + beta)) by (apply pow2_ge2; exact Hge).
  assert (HpM : 2 ^ (delta + beta) <> 0)
    by (pose proof (pow2_pos (delta + beta) ltac:(lia)); lia).
  destruct (v2_constancy_C2 A B d g h p q delta beta HAd HBh Hc) as [Hz _].
  assert (HdvL : dv (2 ^ (delta + beta)) (A * q + B * p)).
  { unfold dv.
    pose proof (Z.div_mod (A * q + B * p) (2 ^ (delta + beta)) HpM) as Hdm.
    exists ((A * q + B * p) / 2 ^ (delta + beta)).
    rewrite Hz in Hdm. lia. }
  split; intro Hdvd; exfalso.
  - unfold dv in Hdvd. destruct Hdvd as [k Hk].
    destruct HdvL as [w Hw].
    assert (Hex : exists u, 1 = 2 ^ (delta + beta) * u).
    { exists (w - k).
      replace (2 ^ (delta + beta) * (w - k))
        with (2 ^ (delta + beta) * w - 2 ^ (delta + beta) * k) by ring.
      lia. }
    destruct Hex as [u Hu].
    assert (A1 : 1 mod 2 ^ (delta + beta) = 0)
      by (rewrite Hu; apply mul_mod0; pose proof (pow2_pos (delta + beta) ltac:(lia)); lia).
    assert (A2 : 1 mod 2 ^ (delta + beta) = 1) by (apply Z.mod_small; lia).
    lia.
  - unfold dv in Hdvd. destruct Hdvd as [k Hk].
    destruct HdvL as [w Hw].
    assert (Hex : exists u, 1 = 2 ^ (delta + beta) * u).
    { exists (k - w).
      replace (2 ^ (delta + beta) * (k - w))
        with (2 ^ (delta + beta) * k - 2 ^ (delta + beta) * w) by ring.
      lia. }
    destruct Hex as [u Hu].
    assert (A1 : 1 mod 2 ^ (delta + beta) = 0)
      by (rewrite Hu; apply mul_mod0; pose proof (pow2_pos (delta + beta) ltac:(lia)); lia).
    assert (A2 : 1 mod 2 ^ (delta + beta) = 1) by (apply Z.mod_small; lia).
    lia.
Qed.

(* ================================================================= *)
(* 6. the parity induction engine (unconditional) and the channel     *)
(*    step carriers (CONDITIONAL: the census gap, not discharged)     *)
(* ================================================================= *)

(* nat parity by two-step recursion: the parity-induction structure itself *)
Fixpoint natpar (n : nat) : bool :=
  match n with
  | O => true
  | S O => false
  | S (S k) => natpar k
  end.

Lemma natpar_alt : forall n : nat, natpar n = negb (natpar (S n)).
Proof.
  assert (H2 : forall n : nat,
    natpar n = negb (natpar (S n)) /\ natpar (S n) = negb (natpar (S (S n)))).
  { induction n as [| n IH].
    - split; reflexivity.
    - destruct IH as [H1 H2']. split; [exact H2' | simpl; exact H1]. }
  intros n. destruct (H2 n) as [H _]. exact H.
Qed.

(* The two-step parity route. The engine is unconditional. The two carriers
   HE / HO state the per-parity channel step laws (odd-to-even E step,
   even-to-odd O step of local premise.md section 5.2). Supplying them is the
   channel recursion 2-adic bookkeeping program (local premise.md section 5.4,
   source-only beyond the certified k=1..6 literals): they are antecedents,
   NOT discharged in this file. Per-theorem label: CONDITIONAL. *)
Theorem parity_route_conditional : forall (delta : nat -> Z),
  (5 <= delta 4%nat)%Z -> (5 <= delta 5%nat)%Z ->
  (forall n : nat, natpar n = true -> (4%nat <= n)%nat -> (5 <= delta n)%Z -> (5 <= delta (S n))%Z) ->
  (forall n : nat, natpar n = false -> (4%nat <= n)%nat -> (5 <= delta n)%Z -> (5 <= delta (S n))%Z) ->
  forall n : nat, (4%nat <= n)%nat -> (5 <= delta n)%Z.
Proof.
  intros delta Hb4 Hb5 HE HO.
  assert (Hs : forall m : nat, (5 <= delta ((4 + m)%nat))%Z /\ (5 <= delta (S ((4 + m)%nat)))%Z).
  { induction m as [| m IHm].
    - rewrite Nat.add_0_r. split; assumption.
    - rewrite Nat.add_succ_r.
      split; [exact (proj2 IHm) |].
      destruct (natpar (S ((4 + m)%nat))) eqn:Ep.
      + apply HE; [exact Ep | lia | exact (proj2 IHm)].
      + apply HO; [exact Ep | lia | exact (proj2 IHm)]. }
  intros n Hn. destruct (Hs (n - 4)%nat) as [H _].
  replace ((4 + (n - 4))%nat) with n in H by lia. exact H.
Qed.

(* ================================================================= *)
(* 7. residual-band faces n = 9, 10, 11, 12 (pinned numerals)         *)
(* ================================================================= *)

Definition A9 := 268291249986503741300139391472573324642484224.
Definition B9 := (-85399757247310936434547446993881556250886400)%Z.
Definition D9 := 30464.
Definition G9 := 8806829371930926381963609226384365961216.
Definition H9 := (-2803300855019397860902949284200418731975)%Z.

Definition A10 := 1354133153103621265219656119343503679599270690816.
Definition B10 := (-431033969842111272679713625800004336371600806400)%Z.
Definition D10 := 512.
Definition G10 := 2644791314655510283632140858092780624217325568.
Definition H10 := (-841863222347873579452565675390633469475782825)%Z.

Definition A11 := 1776717192655809973715531712942507171769967540923531264.
Definition B11 := (-565546647375054955941962293513669761210560446724169600)%Z.
Definition D11 := 128.
Definition G11 := 13880603067623515419652591507363337279452871413465088.
Definition H11 := (-4418333182617616843296580418075545009457503490032575)%Z.

Definition A12 := 1130050022478355843389594407333460371479208703173241822248960.
Definition B12 := (-359706094037075538479341958504245342201097233184198048155200)%Z.
Definition D12 := 320.
Definition G12 := 3531406320244862010592482522917063660872527197416380694528.
Definition H12 := (-1124081543865861057747943620325766694378428853700618900485)%Z.

(* face facts, all discharged on the pinned numerals: any typo turns red *)
Lemma facts9 : D9 * G9 = A9 /\ D9 * H9 = B9 /\ H9 mod 2 = 1 /\
  G9 mod 2 ^ 5 = 0 /\ D9 mod 2 ^ 8 = 0 /\ D9 mod 2 ^ 9 <> 0.
Proof. repeat split; vm_compute; try lia. Qed.

Lemma facts10 : D10 * G10 = A10 /\ D10 * H10 = B10 /\ H10 mod 2 = 1 /\
  G10 mod 2 ^ 5 = 0 /\ D10 mod 2 ^ 9 = 0 /\ D10 mod 2 ^ 10 <> 0.
Proof. repeat split; vm_compute; try lia. Qed.

Lemma facts11 : D11 * G11 = A11 /\ D11 * H11 = B11 /\ H11 mod 2 = 1 /\
  G11 mod 2 ^ 5 = 0 /\ D11 mod 2 ^ 7 = 0 /\ D11 mod 2 ^ 8 <> 0.
Proof. repeat split; vm_compute; try lia. Qed.

Lemma facts12 : D12 * G12 = A12 /\ D12 * H12 = B12 /\ H12 mod 2 = 1 /\
  G12 mod 2 ^ 5 = 0 /\ D12 mod 2 ^ 6 = 0 /\ D12 mod 2 ^ 7 <> 0.
Proof. repeat split; vm_compute; try lia. Qed.

(* per-face C2 instantiation over the pinned numerals *)
Lemma face9_c2 : forall (p q beta : Z), 0 <= beta ->
  p mod 2 ^ beta = 0 -> p mod 2 ^ Z.succ beta <> 0 ->
  G9 mod 2 ^ Z.succ beta = 0 ->
  exact2 (8 + beta) (A9 * q + B9 * p).
Proof.
  intros p q beta Hb H1 H2 H3.
  destruct facts9 as [HdG [HdH [Hh [Hg [Hd1 Hd2]]]]].
  apply (v2_constancy_C2 A9 B9 D9 G9 H9 p q 8 beta).
  - symmetry. exact HdG.
  - symmetry. exact HdH.
  - unfold c2hyp. repeat split; try lia.
    + exact Hd2.
Qed.

Lemma face10_c2 : forall (p q beta : Z), 0 <= beta ->
  p mod 2 ^ beta = 0 -> p mod 2 ^ Z.succ beta <> 0 ->
  G10 mod 2 ^ Z.succ beta = 0 ->
  exact2 (9 + beta) (A10 * q + B10 * p).
Proof.
  intros p q beta Hb H1 H2 H3.
  destruct facts10 as [HdG [HdH [Hh [Hg [Hd1 Hd2]]]]].
  apply (v2_constancy_C2 A10 B10 D10 G10 H10 p q 9 beta).
  - symmetry. exact HdG.
  - symmetry. exact HdH.
  - unfold c2hyp. repeat split; try lia.
    + exact Hd2.
Qed.

Lemma face11_c2 : forall (p q beta : Z), 0 <= beta ->
  p mod 2 ^ beta = 0 -> p mod 2 ^ Z.succ beta <> 0 ->
  G11 mod 2 ^ Z.succ beta = 0 ->
  exact2 (7 + beta) (A11 * q + B11 * p).
Proof.
  intros p q beta Hb H1 H2 H3.
  destruct facts11 as [HdG [HdH [Hh [Hg [Hd1 Hd2]]]]].
  apply (v2_constancy_C2 A11 B11 D11 G11 H11 p q 7 beta).
  - symmetry. exact HdG.
  - symmetry. exact HdH.
  - unfold c2hyp. repeat split; try lia.
    + exact Hd2.
Qed.

Lemma face12_c2 : forall (p q beta : Z), 0 <= beta ->
  p mod 2 ^ beta = 0 -> p mod 2 ^ Z.succ beta <> 0 ->
  G12 mod 2 ^ Z.succ beta = 0 ->
  exact2 (6 + beta) (A12 * q + B12 * p).
Proof.
  intros p q beta Hb H1 H2 H3.
  destruct facts12 as [HdG [HdH [Hh [Hg [Hd1 Hd2]]]]].
  apply (v2_constancy_C2 A12 B12 D12 G12 H12 p q 6 beta).
  - symmetry. exact HdG.
  - symmetry. exact HdH.
  - unfold c2hyp. repeat split; try lia.
    + exact Hd2.
Qed.

(* the census 80-face table: 20 p-values x 4 faces, theorem-backed for all q.
   beta(p) = v2(p): 1:0 2:1 3:0 4:2 5:0 6:1 7:0 8:3 9:0 10:1 11:0 12:2 13:0
   14:1 15:0 16:4 17:0 18:1 19:0 20:2. Each conjunct is an instance of the
   unconditional C2 theorem with computationally discharged antecedents. *)
Theorem face9_table : forall q : Z,
  exact2 (8 + 0) (A9 * q + B9 * 1) /\ exact2 (8 + 1) (A9 * q + B9 * 2) /\
  exact2 (8 + 0) (A9 * q + B9 * 3) /\ exact2 (8 + 2) (A9 * q + B9 * 4) /\
  exact2 (8 + 0) (A9 * q + B9 * 5) /\ exact2 (8 + 1) (A9 * q + B9 * 6) /\
  exact2 (8 + 0) (A9 * q + B9 * 7) /\ exact2 (8 + 3) (A9 * q + B9 * 8) /\
  exact2 (8 + 0) (A9 * q + B9 * 9) /\ exact2 (8 + 1) (A9 * q + B9 * 10) /\
  exact2 (8 + 0) (A9 * q + B9 * 11) /\ exact2 (8 + 2) (A9 * q + B9 * 12) /\
  exact2 (8 + 0) (A9 * q + B9 * 13) /\ exact2 (8 + 1) (A9 * q + B9 * 14) /\
  exact2 (8 + 0) (A9 * q + B9 * 15) /\ exact2 (8 + 4) (A9 * q + B9 * 16) /\
  exact2 (8 + 0) (A9 * q + B9 * 17) /\ exact2 (8 + 1) (A9 * q + B9 * 18) /\
  exact2 (8 + 0) (A9 * q + B9 * 19) /\ exact2 (8 + 2) (A9 * q + B9 * 20).
Proof.
  intro q.
  split.
  exact (face9_c2 1 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face9_c2 2 q 1 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face9_c2 3 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face9_c2 4 q 2 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face9_c2 5 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face9_c2 6 q 1 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face9_c2 7 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face9_c2 8 q 3 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face9_c2 9 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face9_c2 10 q 1 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face9_c2 11 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face9_c2 12 q 2 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face9_c2 13 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face9_c2 14 q 1 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face9_c2 15 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face9_c2 16 q 4 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face9_c2 17 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face9_c2 18 q 1 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face9_c2 19 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  exact (face9_c2 20 q 2 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
Qed.

Theorem face10_table : forall q : Z,
  exact2 (9 + 0) (A10 * q + B10 * 1) /\ exact2 (9 + 1) (A10 * q + B10 * 2) /\
  exact2 (9 + 0) (A10 * q + B10 * 3) /\ exact2 (9 + 2) (A10 * q + B10 * 4) /\
  exact2 (9 + 0) (A10 * q + B10 * 5) /\ exact2 (9 + 1) (A10 * q + B10 * 6) /\
  exact2 (9 + 0) (A10 * q + B10 * 7) /\ exact2 (9 + 3) (A10 * q + B10 * 8) /\
  exact2 (9 + 0) (A10 * q + B10 * 9) /\ exact2 (9 + 1) (A10 * q + B10 * 10) /\
  exact2 (9 + 0) (A10 * q + B10 * 11) /\ exact2 (9 + 2) (A10 * q + B10 * 12) /\
  exact2 (9 + 0) (A10 * q + B10 * 13) /\ exact2 (9 + 1) (A10 * q + B10 * 14) /\
  exact2 (9 + 0) (A10 * q + B10 * 15) /\ exact2 (9 + 4) (A10 * q + B10 * 16) /\
  exact2 (9 + 0) (A10 * q + B10 * 17) /\ exact2 (9 + 1) (A10 * q + B10 * 18) /\
  exact2 (9 + 0) (A10 * q + B10 * 19) /\ exact2 (9 + 2) (A10 * q + B10 * 20).
Proof.
  intro q.
  split.
  exact (face10_c2 1 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face10_c2 2 q 1 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face10_c2 3 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face10_c2 4 q 2 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face10_c2 5 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face10_c2 6 q 1 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face10_c2 7 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face10_c2 8 q 3 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face10_c2 9 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face10_c2 10 q 1 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face10_c2 11 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face10_c2 12 q 2 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face10_c2 13 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face10_c2 14 q 1 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face10_c2 15 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face10_c2 16 q 4 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face10_c2 17 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face10_c2 18 q 1 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face10_c2 19 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  exact (face10_c2 20 q 2 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
Qed.

Theorem face11_table : forall q : Z,
  exact2 (7 + 0) (A11 * q + B11 * 1) /\ exact2 (7 + 1) (A11 * q + B11 * 2) /\
  exact2 (7 + 0) (A11 * q + B11 * 3) /\ exact2 (7 + 2) (A11 * q + B11 * 4) /\
  exact2 (7 + 0) (A11 * q + B11 * 5) /\ exact2 (7 + 1) (A11 * q + B11 * 6) /\
  exact2 (7 + 0) (A11 * q + B11 * 7) /\ exact2 (7 + 3) (A11 * q + B11 * 8) /\
  exact2 (7 + 0) (A11 * q + B11 * 9) /\ exact2 (7 + 1) (A11 * q + B11 * 10) /\
  exact2 (7 + 0) (A11 * q + B11 * 11) /\ exact2 (7 + 2) (A11 * q + B11 * 12) /\
  exact2 (7 + 0) (A11 * q + B11 * 13) /\ exact2 (7 + 1) (A11 * q + B11 * 14) /\
  exact2 (7 + 0) (A11 * q + B11 * 15) /\ exact2 (7 + 4) (A11 * q + B11 * 16) /\
  exact2 (7 + 0) (A11 * q + B11 * 17) /\ exact2 (7 + 1) (A11 * q + B11 * 18) /\
  exact2 (7 + 0) (A11 * q + B11 * 19) /\ exact2 (7 + 2) (A11 * q + B11 * 20).
Proof.
  intro q.
  split.
  exact (face11_c2 1 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face11_c2 2 q 1 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face11_c2 3 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face11_c2 4 q 2 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face11_c2 5 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face11_c2 6 q 1 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face11_c2 7 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face11_c2 8 q 3 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face11_c2 9 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face11_c2 10 q 1 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face11_c2 11 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face11_c2 12 q 2 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face11_c2 13 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face11_c2 14 q 1 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face11_c2 15 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face11_c2 16 q 4 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face11_c2 17 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face11_c2 18 q 1 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face11_c2 19 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  exact (face11_c2 20 q 2 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
Qed.

Theorem face12_table : forall q : Z,
  exact2 (6 + 0) (A12 * q + B12 * 1) /\ exact2 (6 + 1) (A12 * q + B12 * 2) /\
  exact2 (6 + 0) (A12 * q + B12 * 3) /\ exact2 (6 + 2) (A12 * q + B12 * 4) /\
  exact2 (6 + 0) (A12 * q + B12 * 5) /\ exact2 (6 + 1) (A12 * q + B12 * 6) /\
  exact2 (6 + 0) (A12 * q + B12 * 7) /\ exact2 (6 + 3) (A12 * q + B12 * 8) /\
  exact2 (6 + 0) (A12 * q + B12 * 9) /\ exact2 (6 + 1) (A12 * q + B12 * 10) /\
  exact2 (6 + 0) (A12 * q + B12 * 11) /\ exact2 (6 + 2) (A12 * q + B12 * 12) /\
  exact2 (6 + 0) (A12 * q + B12 * 13) /\ exact2 (6 + 1) (A12 * q + B12 * 14) /\
  exact2 (6 + 0) (A12 * q + B12 * 15) /\ exact2 (6 + 4) (A12 * q + B12 * 16) /\
  exact2 (6 + 0) (A12 * q + B12 * 17) /\ exact2 (6 + 1) (A12 * q + B12 * 18) /\
  exact2 (6 + 0) (A12 * q + B12 * 19) /\ exact2 (6 + 2) (A12 * q + B12 * 20).
Proof.
  intro q.
  split.
  exact (face12_c2 1 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face12_c2 2 q 1 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face12_c2 3 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face12_c2 4 q 2 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face12_c2 5 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face12_c2 6 q 1 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face12_c2 7 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face12_c2 8 q 3 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face12_c2 9 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face12_c2 10 q 1 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face12_c2 11 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face12_c2 12 q 2 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face12_c2 13 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face12_c2 14 q 1 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face12_c2 15 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face12_c2 16 q 4 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face12_c2 17 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face12_c2 18 q 1 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  split.
  exact (face12_c2 19 q 0 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
  exact (face12_c2 20 q 2 ltac:(lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia) ltac:(vm_compute; lia)).
Qed.

(* ================================================================= *)
(* 8. band corollaries (the residual-band statement face)             *)
(*    q in [558241, 1000000], p in [1, 20]; the bounds are recorded   *)
(*    as antecedents, but the divisibility holds for every q in Z     *)
(*    (stronger than the band claim, honestly noted). c = delta_n.    *)
(* ================================================================= *)

Theorem band9_not_pm1 : forall q p : Z,
  558241 <= q -> q <= 1000000 -> 1 <= p -> p <= 20 ->
  (A9 * q + B9 * p) mod 2 ^ 8 = 0 /\
  (A9 * q + B9 * p) mod 2 ^ 8 <> 1 /\
  (A9 * q + B9 * p) mod 2 ^ 8 <> 2 ^ 8 - 1.
Proof.
  intros q p Hq1 Hq2 Hp1 Hp2.
  destruct facts9 as [HdG [HdH _]].
  assert (HD : D9 = 2 ^ 8 * 119) by (vm_compute; reflexivity).
  assert (HL : A9 * q + B9 * p = 2 ^ 8 * (119 * (G9 * q + H9 * p))).
  { rewrite <- HdG, <- HdH, HD. ring. }
  assert (Hmod : (A9 * q + B9 * p) mod 2 ^ 8 = 0)
    by (rewrite HL; apply mul_mod0; pose proof (pow2_pos 8 ltac:(lia)); lia).
  split; [exact Hmod | split].
  - intro He. rewrite Hmod in He. lia.
  - intro He. rewrite Hmod in He. vm_compute in He. lia.
Qed.

Theorem band10_not_pm1 : forall q p : Z,
  558241 <= q -> q <= 1000000 -> 1 <= p -> p <= 20 ->
  (A10 * q + B10 * p) mod 2 ^ 9 = 0 /\
  (A10 * q + B10 * p) mod 2 ^ 9 <> 1 /\
  (A10 * q + B10 * p) mod 2 ^ 9 <> 2 ^ 9 - 1.
Proof.
  intros q p Hq1 Hq2 Hp1 Hp2.
  destruct facts10 as [HdG [HdH _]].
  assert (HD : D10 = 2 ^ 9 * 1) by (vm_compute; reflexivity).
  assert (HL : A10 * q + B10 * p = 2 ^ 9 * (1 * (G10 * q + H10 * p))).
  { rewrite <- HdG, <- HdH, HD. ring. }
  assert (Hmod : (A10 * q + B10 * p) mod 2 ^ 9 = 0)
    by (rewrite HL; apply mul_mod0; pose proof (pow2_pos 9 ltac:(lia)); lia).
  split; [exact Hmod | split].
  - intro He. rewrite Hmod in He. lia.
  - intro He. rewrite Hmod in He. vm_compute in He. lia.
Qed.

Theorem band11_not_pm1 : forall q p : Z,
  558241 <= q -> q <= 1000000 -> 1 <= p -> p <= 20 ->
  (A11 * q + B11 * p) mod 2 ^ 7 = 0 /\
  (A11 * q + B11 * p) mod 2 ^ 7 <> 1 /\
  (A11 * q + B11 * p) mod 2 ^ 7 <> 2 ^ 7 - 1.
Proof.
  intros q p Hq1 Hq2 Hp1 Hp2.
  destruct facts11 as [HdG [HdH _]].
  assert (HD : D11 = 2 ^ 7 * 1) by (vm_compute; reflexivity).
  assert (HL : A11 * q + B11 * p = 2 ^ 7 * (1 * (G11 * q + H11 * p))).
  { rewrite <- HdG, <- HdH, HD. ring. }
  assert (Hmod : (A11 * q + B11 * p) mod 2 ^ 7 = 0)
    by (rewrite HL; apply mul_mod0; pose proof (pow2_pos 7 ltac:(lia)); lia).
  split; [exact Hmod | split].
  - intro He. rewrite Hmod in He. lia.
  - intro He. rewrite Hmod in He. vm_compute in He. lia.
Qed.

Theorem band12_not_pm1 : forall q p : Z,
  558241 <= q -> q <= 1000000 -> 1 <= p -> p <= 20 ->
  (A12 * q + B12 * p) mod 2 ^ 6 = 0 /\
  (A12 * q + B12 * p) mod 2 ^ 6 <> 1 /\
  (A12 * q + B12 * p) mod 2 ^ 6 <> 2 ^ 6 - 1.
Proof.
  intros q p Hq1 Hq2 Hp1 Hp2.
  destruct facts12 as [HdG [HdH _]].
  assert (HD : D12 = 2 ^ 6 * 5) by (vm_compute; reflexivity).
  assert (HL : A12 * q + B12 * p = 2 ^ 6 * (5 * (G12 * q + H12 * p))).
  { rewrite <- HdG, <- HdH, HD. ring. }
  assert (Hmod : (A12 * q + B12 * p) mod 2 ^ 6 = 0)
    by (rewrite HL; apply mul_mod0; pose proof (pow2_pos 6 ltac:(lia)); lia).
  split; [exact Hmod | split].
  - intro He. rewrite Hmod in He. lia.
  - intro He. rewrite Hmod in He. vm_compute in He. lia.
Qed.

(* ================================================================= *)
(* 9. battery (vm_compute per sample) and census bites                *)
(* ================================================================= *)

(* fuel-based v2 readout; fuel 400 is ample (reads stay below 40) *)
Fixpoint v2fuel (fuel : nat) (x : Z) : nat :=
  match fuel with
  | O => O
  | S f => if (x =? 0)%Z || negb (Z.even x) then 0%nat else S (v2fuel f (x / 2))
  end.

Definition L9 (q p : Z) : Z := A9 * q + B9 * p.
Definition L10 (q p : Z) : Z := A10 * q + B10 * p.
Definition L11 (q p : Z) : Z := A11 * q + B11 * p.
Definition L12 (q p : Z) : Z := A12 * q + B12 * p.

Definition QS5 : list Z := [558241; 600001; 777777; 999999; 1000000].
Definition PS20 : list Z := [1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16;17;18;19;20].

Definition S9 : list (Z * Z) := flat_map (fun q : Z => map (fun p : Z => (q, p)) PS20) QS5.
Definition S10 : list (Z * Z) := flat_map (fun q : Z => map (fun p : Z => (q, p)) PS20) QS5.
Definition S11 : list (Z * Z) := flat_map (fun q : Z => map (fun p : Z => (q, p)) PS20) QS5.
Definition S12 : list (Z * Z) := flat_map (fun q : Z => map (fun p : Z => (q, p)) PS20) QS5.

(* per-sample check: L nonzero and v2(L) = delta + v2(p), the C2 formula.
   100 samples per face, 400 total; each element computed by vm_compute. *)
Definition ok9 (s : Z * Z) : bool :=
  match s with
  | (q, p) => negb ((L9 q p) =? 0)%Z && Nat.eqb (v2fuel 400 (L9 q p)) (Nat.add 8%nat (v2fuel 400 p))
  end.
Definition ok10 (s : Z * Z) : bool :=
  match s with
  | (q, p) => negb ((L10 q p) =? 0)%Z && Nat.eqb (v2fuel 400 (L10 q p)) (Nat.add 9%nat (v2fuel 400 p))
  end.
Definition ok11 (s : Z * Z) : bool :=
  match s with
  | (q, p) => negb ((L11 q p) =? 0)%Z && Nat.eqb (v2fuel 400 (L11 q p)) (Nat.add 7%nat (v2fuel 400 p))
  end.
Definition ok12 (s : Z * Z) : bool :=
  match s with
  | (q, p) => negb ((L12 q p) =? 0)%Z && Nat.eqb (v2fuel 400 (L12 q p)) (Nat.add 6%nat (v2fuel 400 p))
  end.

Lemma bat9 : forallb ok9 S9 = true.  Proof. vm_compute. reflexivity. Qed.
Lemma bat10 : forallb ok10 S10 = true.  Proof. vm_compute. reflexivity. Qed.
Lemma bat11 : forallb ok11 S11 = true.  Proof. vm_compute. reflexivity. Qed.
Lemma bat12 : forallb ok12 S12 = true.  Proof. vm_compute. reflexivity. Qed.

(* census bites: gcd(g,h)=1 (report r06), h odd (P1), v2(g) (section 4.3),
   v2(B) = delta (mode read) *)
Lemma gcd9 : (Z.gcd G9 H9 =? 1)%Z = true.  Proof. vm_compute. reflexivity. Qed.
Lemma gcd10 : (Z.gcd G10 H10 =? 1)%Z = true.  Proof. vm_compute. reflexivity. Qed.
Lemma gcd11 : (Z.gcd G11 H11 =? 1)%Z = true.  Proof. vm_compute. reflexivity. Qed.
Lemma gcd12 : (Z.gcd G12 H12 =? 1)%Z = true.  Proof. vm_compute. reflexivity. Qed.

Lemma hodd9 : Z.even H9 = false.  Proof. vm_compute. reflexivity. Qed.
Lemma hodd10 : Z.even H10 = false.  Proof. vm_compute. reflexivity. Qed.
Lemma hodd11 : Z.even H11 = false.  Proof. vm_compute. reflexivity. Qed.
Lemma hodd12 : Z.even H12 = false.  Proof. vm_compute. reflexivity. Qed.

Lemma vg9 : Nat.eqb (v2fuel 400 G9) 14 = true.  Proof. vm_compute. reflexivity. Qed.
Lemma vg10 : Nat.eqb (v2fuel 400 G10) 14 = true.  Proof. vm_compute. reflexivity. Qed.
Lemma vg11 : Nat.eqb (v2fuel 400 G11) 18 = true.  Proof. vm_compute. reflexivity. Qed.
Lemma vg12 : Nat.eqb (v2fuel 400 G12) 25 = true.  Proof. vm_compute. reflexivity. Qed.

Lemma vb9 : Nat.eqb (v2fuel 400 B9) 8 = true.  Proof. vm_compute. reflexivity. Qed.
Lemma vb10 : Nat.eqb (v2fuel 400 B10) 9 = true.  Proof. vm_compute. reflexivity. Qed.
Lemma vb11 : Nat.eqb (v2fuel 400 B11) 7 = true.  Proof. vm_compute. reflexivity. Qed.
Lemma vb12 : Nat.eqb (v2fuel 400 B12) 6 = true.  Proof. vm_compute. reflexivity. Qed.

(* delta spot on the certified channel literals k=1..6 (zzm1b bridge):
   delta(k) = v2(r_k) - v2(s_k) = 1,1,2,10,6,9; the bases at k=4,5,6 are
   10,6,9, all >= 5 (the base legs of the parity route). *)
Definition r1 := 5636.  Definition s1 := (-598)%Z.
Definition r2 := (-3078046528)%Z.  Definition s2 := 9331168.
Definition r3 := 51944898563072.  Definition s3 := (-167015906560)%Z.
Definition r4 := (-5817877665436663808)%Z.  Definition s4 := 3165620474386944.
Definition r5 := 134796340984657486420639744.  Definition s5 := (-61929619544072921088)%Z.
Definition r6 := (-118140646202686780368786468896768)%Z.  Definition s6 := 1236133012262333670572032.

Lemma spot1 : (Z.of_nat (v2fuel 400 r1) - Z.of_nat (v2fuel 400 s1) =? 1)%Z = true.  Proof. vm_compute. reflexivity. Qed.
Lemma spot2 : (Z.of_nat (v2fuel 400 r2) - Z.of_nat (v2fuel 400 s2) =? 1)%Z = true.  Proof. vm_compute. reflexivity. Qed.
Lemma spot3 : (Z.of_nat (v2fuel 400 r3) - Z.of_nat (v2fuel 400 s3) =? 2)%Z = true.  Proof. vm_compute. reflexivity. Qed.
Lemma spot4 : (Z.of_nat (v2fuel 400 r4) - Z.of_nat (v2fuel 400 s4) =? 10)%Z = true.  Proof. vm_compute. reflexivity. Qed.
Lemma spot5 : (Z.of_nat (v2fuel 400 r5) - Z.of_nat (v2fuel 400 s5) =? 6)%Z = true.  Proof. vm_compute. reflexivity. Qed.
Lemma spot6 : (Z.of_nat (v2fuel 400 r6) - Z.of_nat (v2fuel 400 s6) =? 9)%Z = true.  Proof. vm_compute. reflexivity. Qed.

(* boundary readouts at p = 2^v2(g_n), outside the C2 domain: q-dependence
   appears (data face, honestly registered; no claim) *)
Lemma b9o : Nat.eqb (v2fuel 400 (L9 558241 16384)) 29 = true.  Proof. vm_compute. reflexivity. Qed.
Lemma b9e : Nat.eqb (v2fuel 400 (L9 558242 16384)) 22 = true.  Proof. vm_compute. reflexivity. Qed.
Lemma b10o : Nat.eqb (v2fuel 400 (L10 558241 16384)) 25 = true.  Proof. vm_compute. reflexivity. Qed.
Lemma b10e : Nat.eqb (v2fuel 400 (L10 558242 16384)) 23 = true.  Proof. vm_compute. reflexivity. Qed.
Lemma b11o : Nat.eqb (v2fuel 400 (L11 558241 262144)) 26 = true.  Proof. vm_compute. reflexivity. Qed.
Lemma b11e : Nat.eqb (v2fuel 400 (L11 558242 262144)) 25 = true.  Proof. vm_compute. reflexivity. Qed.
Lemma b12o : Nat.eqb (v2fuel 400 (L12 558241 33554432)) 33 = true.  Proof. vm_compute. reflexivity. Qed.
Lemma b12e : Nat.eqb (v2fuel 400 (L12 558242 33554432)) 31 = true.  Proof. vm_compute. reflexivity. Qed.

(* ================================================================= *)
(* 10. assumption accounting                                          *)
(* ================================================================= *)

Print Assumptions v2_constancy_C2.
Print Assumptions v2const_q_invariant.
Print Assumptions linform_not_pm1.
Print Assumptions linform_not_pm1_dv.
Print Assumptions parity_route_conditional.
Print Assumptions face9_table.
Print Assumptions face10_table.
Print Assumptions face11_table.
Print Assumptions face12_table.
Print Assumptions band9_not_pm1.
Print Assumptions band10_not_pm1.
Print Assumptions band11_not_pm1.
Print Assumptions band12_not_pm1.
