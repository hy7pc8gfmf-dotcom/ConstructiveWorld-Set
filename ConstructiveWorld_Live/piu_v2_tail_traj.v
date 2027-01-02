(* ===================================================================== Dependencies. Stdlib Bool PeanoNat Lia List; certified upstream closure.
 References. The module's own batch receipts; no external anchor claimed here.
 Constructivity. Zero axiom face; every statement is carried on the Set layer with explicit witnesses.
 Build. Rocq 9.3.0 (magic 60bc), single Live tree compile.
*)
(* piu_v2_tail_traj.v                                                    *)
(*                                                                       *)
(* Mission.  v2 trajectory reading anchoring face, wave-mu-066 s1,       *)
(*   seat A (seat A (trajectory)).  Carrier: nat only.  Zero floating point, zero   *)
(*   axiom, zero 承认式, no classical logic, no Coq.Reals.             *)
(*   Three deliverables:                                                 *)
(*   (A) a nat-level 2-adic valuation [v2] with odd-part decomposition,  *)
(*       decidable by vm_compute (unconditional math face);              *)
(*   (B) the LIBRE3 §6.4 published trajectory reading table as pointwise *)
(*       nat constants (12@200; 13 constant on 225..400 with endpoints   *)
(*       225/400; 18@330 spike; 15@450; 16@500), the plateau segment     *)
(*       theorem over 225 <= n <= 400 (published spike row 330 excluded) *)
(*       with a vm_compute battery, and the spike isolation theorem      *)
(*       (18 at row 330, neighborhood falls back to 13);                 *)
(*   (C) negative controls (4 blocks, >= 2 required): spike row is not   *)
(*       a plateau row; tail rows 450/500 are distinct readings; rows    *)
(*       without a published reading yield None (no second reading       *)
(*       source); the true valuation of the row index [v2 330 = 1]       *)
(*       stays separate from the reading anchor [Some 18].               *)
(*                                                                       *)
(* Honest anchor (E-a).  Every statement of sections B and C is          *)
(*   READING-LEVEL: [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)].  The empirical      *)
(*   content lives in the anchor, not in this file.  The face consumes   *)
(*   exactly the published readings of                                   *)
(*   D:/ComplexAnalysis/sandbox-落岸批/heibanbao/heibanbao/ (pinyin of the vol dir name)LIBRE3-VERDICTS-落岸批.md *)
(*   §6.4 (volume lines 513..515, XREDLAD seat) plus its ticket rows:    *)
(*   death-mode vote 2 at volume line 540 ("dies in the v2 tail window"), the vote-2   *)
(*   linear discrimination table at volume line 554, and residual R4     *)
(*   (g-column three-channel row) at volume line 1603.  No second       *)
(*   reading source enters this face.  The 550..700 machine-vote band    *)
(*   is untouched this wave (zero-recompute law); this file provides no  *)
(*   550..700 readings.                                                  *)
(*                                                                       *)
(* Liberation-state labeling.  Conjecture-layer material is carried in   *)
(*   comments only, never as Coq statements:                             *)
(*   [CONJECTURE: v2 saturation law] v2(n) = 13 + O(oscillation), plateau as long-run state  *)
(*     (volume line 515).                                                *)
(*   [CONJECTURE: linear-ladder 假设面] v2(550/600/650/700) predicted 17/18/19/20,    *)
(*     s = 0.03, mu_red -> 7.027 (volume line 554, ticket 2 table).      *)
(*   [DEATH-MODE ticket 2] if rows 550..700 walk out a 17..19 linear ladder then   *)
(*     the plateau is a false plateau (volume line 540; §6.4 death      *)
(*     sentence at line 515).                                            *)
(*   Account separation: 未证主张 layer never leaks into the receipt   *)
(*   layer; reading-level anchors are never upgraded to proven claims.   *)
(*                                                                       *)
(* Theorem status stamps.  Every Lemma/Example/Theorem below is stamped  *)
(*   (* status: unconditional *): no 假设面 carrier, no CONDITIONAL  *)
(*   face, nothing admitted.  Reading-level stamps sit next to the       *)
(*   reading face statements.                                            *)
(* ===================================================================== *)

From Stdlib Require Import Bool PeanoNat Lia List.

(* ===================================================================== *)
(* Section A.  nat-level 2-adic valuation v2 and odd-part decomposition. *)
(*   Unconditional math face (reading-free, table-free).                 *)
(* ===================================================================== *)

(* Fuel-carried definitions: structural recursion on fuel; each step    *)
(* halves n for n > 0, so fuel = S n always suffices.  Conventions:     *)
(* v2 0 = 0 and odd_part 0 = 0 (documented convention; the spec theorem *)
(* below is restricted to 0 < n and is unaffected by it).               *)

Fixpoint vp2f (fuel n : nat) : nat :=
  match fuel with
  | 0 => 0
  | S f =>
      match n with
      | 0 => 0
      | S m => if Nat.odd (S m) then 0 else S (vp2f f (Nat.div2 (S m)))
      end
  end.

Definition v2 (n : nat) : nat := vp2f (S n) n.

Fixpoint opf (fuel n : nat) : nat :=
  match fuel with
  | 0 => 0
  | S f =>
      match n with
      | 0 => 0
      | S m => if Nat.odd (S m) then S m else opf f (Nat.div2 (S m))
      end
  end.

Definition odd_part (n : nat) : nat := opf (S n) n.

(* --- vm_compute decidability battery on the definition (per-item      *)
(*     fail loud; every line is its own gate) ---                       *)

(* status: unconditional *)
Example v2_1 : v2 1 = 0.
Proof. vm_compute. reflexivity. Qed.

(* status: unconditional *)
Example v2_2 : v2 2 = 1.
Proof. vm_compute. reflexivity. Qed.

(* status: unconditional *)
Example v2_8 : v2 8 = 3.
Proof. vm_compute. reflexivity. Qed.

(* status: unconditional *)
Example v2_200 : v2 200 = 3.
Proof. vm_compute. reflexivity. Qed.

(* status: unconditional *)
Example v2_330 : v2 330 = 1.
Proof. vm_compute. reflexivity. Qed.

(* status: unconditional *)
Example v2_450 : v2 450 = 1.
Proof. vm_compute. reflexivity. Qed.

(* status: unconditional *)
Example v2_500 : v2 500 = 2.
Proof. vm_compute. reflexivity. Qed.

(* status: unconditional *)
Example odd_part_200 : odd_part 200 = 25.
Proof. vm_compute. reflexivity. Qed.

(* status: unconditional *)
Example odd_part_330 : odd_part 330 = 165.
Proof. vm_compute. reflexivity. Qed.

(* status: unconditional *)
Example odd_part_500 : odd_part 500 = 125.
Proof. vm_compute. reflexivity. Qed.

(* --- helper lemmas for the odd-part decomposition spec --- *)

(* status: unconditional *)
Lemma div2_even_id : forall n, Nat.odd n = false -> 2 * Nat.div2 n = n.
Proof.
  intros n H.
  pose proof (Nat.div2_odd n) as Hd.
  rewrite H in Hd.
  cbn [Nat.b2n] in Hd.
  lia.
Qed.

(* status: unconditional *)
Lemma div2_bounds :
  forall m f,
    Nat.odd (S m) = false -> S m <= S f ->
    0 < Nat.div2 (S m) /\ Nat.div2 (S m) <= f.
Proof.
  intros m f Hodd Hle.
  pose proof (div2_even_id (S m) Hodd) as Hd.
  split; lia.
Qed.

(* status: unconditional *)
Lemma vp2f_fuel_irr :
  forall f1 f2 n, 0 < n -> n <= f1 -> n <= f2 -> vp2f f1 n = vp2f f2 n.
Proof.
  induction f1 as [|f IH]; intros f2 n Hn H1 H2.
  - lia.
  - destruct n as [|m]; [lia|].
    destruct f2 as [|f'].
    + lia.
    + destruct (Nat.odd (S m)) eqn:Hodd; cbn [vp2f].
      * rewrite Hodd. reflexivity.
      * destruct (div2_bounds m f Hodd H1) as [Hdpos Hdle].
        destruct (div2_bounds m f' Hodd H2) as [_ Hdle2].
        rewrite (IH f' (Nat.div2 (S m)) Hdpos Hdle Hdle2).
        reflexivity.
Qed.

(* Odd-part decomposition spec, fuel-parametric form.                   *)
(* status: unconditional *)
Lemma vp2f_spec :
  forall fuel n, 0 < n -> n <= fuel ->
    2 ^ (vp2f fuel n) * opf fuel n = n /\ Nat.odd (opf fuel n) = true.
Proof.
  induction fuel as [|f IH]; intros n Hn Hle.
  - lia.
  - destruct n as [|m]; [lia|].
    destruct (Nat.odd (S m)) eqn:Hodd.
    + cbn [vp2f opf]. rewrite Hodd. cbn [vp2f opf].
      split.
      * cbn [Nat.pow]. lia.
      * exact Hodd.
    + destruct (div2_bounds m f Hodd Hle) as [Hdpos Hdle].
      destruct (IH (Nat.div2 (S m)) Hdpos Hdle) as [Hval Hodd2].
      pose proof (div2_even_id (S m) Hodd) as Hdm.
      cbn [vp2f opf]. rewrite Hodd. cbn [vp2f opf].
      split.
      * cbn [Nat.pow]. rewrite <- Nat.mul_assoc. rewrite Hval. lia.
      * exact Hodd2.
Qed.

(* Main spec: n = 2^(v2 n) * odd_part n with odd_part odd, for 0 < n.   *)
(* status: unconditional *)
Theorem v2_odd_part_spec :
  forall n, 0 < n ->
    n = 2 ^ (v2 n) * odd_part n /\ Nat.odd (odd_part n) = true.
Proof.
  intros n Hn. unfold v2, odd_part.
  destruct (vp2f_spec (S n) n Hn (Nat.le_succ_diag_r n)) as [Ha Hb].
  split.
  - symmetry. exact Ha.
  - exact Hb.
Qed.

(* Definitional unfolding lemma (pure conversion, no reduction tactics). *)
(* status: unconditional *)
Lemma vp2f_S :
  forall f m,
    vp2f (S f) (S m) =
    if Nat.odd (S m) then 0 else S (vp2f f (Nat.div2 (S m))).
Proof. intros f m. reflexivity. Qed.

(* Odd step, equation form.                                             *)
(* status: unconditional *)
Lemma vp2f_S_odd : forall f m, Nat.odd (S m) = true -> vp2f (S f) (S m) = 0.
Proof.
  intros f m H. rewrite (vp2f_S f m). rewrite H. reflexivity.
Qed.

(* Even step, equation form.                                            *)
(* status: unconditional *)
Lemma vp2f_S_even :
  forall f m, Nat.odd (S m) = false ->
    vp2f (S f) (S m) = S (vp2f f (Nat.div2 (S m))).
Proof.
  intros f m H. rewrite (vp2f_S f m). rewrite H. reflexivity.
Qed.

(* Odd rows carry valuation zero (definitional transparency check).     *)
(* status: unconditional *)
Lemma v2_odd_zero : forall n, Nat.odd n = true -> v2 n = 0.
Proof.
  intros n H. unfold v2. destruct n as [|k]; [discriminate|].
  apply (vp2f_S_odd (S k) k). exact H.
Qed.

(* Even rows step: v2 n = 1 + v2 (div2 n).                              *)
(* status: unconditional *)
Lemma v2_step_even :
  forall n, Nat.odd n = false -> 0 < n -> v2 n = S (v2 (Nat.div2 n)).
Proof.
  intros n Hodd Hn.
  destruct n as [|k]; [lia|].
  unfold v2. rewrite (vp2f_S_even (S k) k Hodd).
  f_equal. unfold v2.
  apply (vp2f_fuel_irr (S k) (S (Nat.div2 (S k))) (Nat.div2 (S k))).
  - pose proof (div2_even_id (S k) Hodd) as Hd. lia.
  - pose proof (div2_even_id (S k) Hodd) as Hd. lia.
  - lia.
Qed.

(* ===================================================================== *)
(* Section B.  LIBRE3 §6.4 trajectory reading table.                     *)
(*   [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)]  Reading-level anchor: the encoding  *)
(*   below pins the published readings of volume lines 513..515 as      *)
(*   pointwise nat constants.  The Coq theorems prove consistency of    *)
(*   this encoding; the empirical claim lives in the §6.4 anchor.       *)
(*   Published trajectory (volume line 515):                            *)
(*     v2(g) = 12@200; 13 constant @225..400 (175-row dead plateau);    *)
(*     15@450; 16@500; isolated spike 18@330 (odd part carries no       *)
(*     exception; a one-shot 2-adic event).                             *)
(* ===================================================================== *)

(* Published plateau segment [225, 400], §6.4 volume line 515.          *)
Definition in_plateau_seg (n : nat) : bool := (225 <=? n) && (n <=? 400).

(* Reading table.  Row 200 -> Some 12; spike row 330 -> Some 18 (inside *)
(* the plateau range, §6.4); plateau segment -> Some 13; tail rows      *)
(* 450 -> Some 15 and 500 -> Some 16; every other row -> None: no       *)
(* published reading, and no second reading source is admitted.         *)
Definition v2_read (n : nat) : option nat :=
  if n =? 200 then Some 12
  else if n =? 330 then Some 18
  else if in_plateau_seg n then Some 13
  else if n =? 450 then Some 15
  else if n =? 500 then Some 16
  else None.

(* Pointwise nat constant table, §6.4 published anchor rows.            *)
(* status: unconditional (constants only; reading-level anchor)         *)
Definition anchor_rows : list (nat * nat) :=
  (200, 12) :: (225, 13) :: (330, 18) :: (400, 13) :: (450, 15) :: (500, 16) :: nil.

(* Boolean pointwise cmp face against the reading table.                *)
(* status: unconditional                                                *)
Definition read_cmp (n v : nat) : bool :=
  match v2_read n with
  | Some w => w =? v
  | None => false
  end.

(* ===================================================================== *)
(* Section C.  Reading battery: pointwise vm_compute gates, each row a   *)
(*   standalone fail-loud check.  [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)]        *)
(* ===================================================================== *)

(* Anchor rows published in §6.4 (volume line 515).                     *)
(* status: unconditional; [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)]                *)
Example read_200 : v2_read 200 = Some 12.
Proof. vm_compute. reflexivity. Qed.

(* Plateau lower endpoint, published pointwise constant.                *)
(* status: unconditional; [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)]                *)
Example read_225 : v2_read 225 = Some 13.
Proof. vm_compute. reflexivity. Qed.

(* Spike row inside the plateau range, published pointwise constant.    *)
(* status: unconditional; [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)]                *)
Example read_330_spike : v2_read 330 = Some 18.
Proof. vm_compute. reflexivity. Qed.

(* Plateau upper endpoint, published pointwise constant.                *)
(* status: unconditional; [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)]                *)
Example read_400 : v2_read 400 = Some 13.
Proof. vm_compute. reflexivity. Qed.

(* status: unconditional; [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)]                *)
Example read_450 : v2_read 450 = Some 15.
Proof. vm_compute. reflexivity. Qed.

(* status: unconditional; [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)]                *)
Example read_500 : v2_read 500 = Some 16.
Proof. vm_compute. reflexivity. Qed.

(* Plateau interior battery (segment-encoding consistency samples).     *)
(* status: unconditional; [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)]                *)
Example read_plateau_interior :
  v2_read 226 = Some 13 /\ v2_read 250 = Some 13 /\ v2_read 300 = Some 13 /\
  v2_read 350 = Some 13 /\ v2_read 399 = Some 13.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Spike neighborhood fallback battery (rows adjacent to 330 sit on the *)
(* plateau reading).                                                    *)
(* status: unconditional; [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)]                *)
Example read_spike_neighborhood :
  v2_read 329 = Some 13 /\ v2_read 331 = Some 13 /\
  v2_read 320 = Some 13 /\ v2_read 340 = Some 13.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Table agrees with every published anchor row (pointwise cmp, Prop face).  *)
(* status: unconditional; [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)]                *)
Theorem read_table_anchor_agree :
  forall p, In p anchor_rows -> v2_read (fst p) = Some (snd p).
Proof.
  intros [n v] Hin.
  unfold anchor_rows in Hin. simpl in Hin.
  destruct Hin as [H|[H|[H|[H|[H|[H|H]]]]]]; inversion H; subst; vm_compute; reflexivity.
Qed.

(* Boolean cmp battery over the anchor rows (pointwise cmp, bool face).      *)
(* status: unconditional; [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)]                *)
Example cmp_battery :
  read_cmp 200 12 = true /\ read_cmp 225 13 = true /\ read_cmp 400 13 = true /\
  read_cmp 330 18 = true /\ read_cmp 450 15 = true /\ read_cmp 500 16 = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ===================================================================== *)
(* Section D.  Plateau segment theorem.  [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)]  *)
(*   The published plateau reading ("13 constant @225..400", volume line 515)  *)
(*   is encoded by in_plateau_seg; the spike row 330 carries the        *)
(*   published pointwise exception 18 and is therefore excluded here.   *)
(* ===================================================================== *)

(* status: unconditional; [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)]                *)
Theorem plateau_seg_reading :
  forall n, 225 <= n -> n <= 400 -> n <> 330 -> v2_read n = Some 13.
Proof.
  intros n Hlo Hhi Hsp.
  unfold v2_read, in_plateau_seg.
  destruct (n =? 200) eqn:E1.
  - apply Nat.eqb_eq in E1. lia.
  - destruct (n =? 330) eqn:E2.
    + apply Nat.eqb_eq in E2. lia.
    + assert (HA : (225 <=? n) && (n <=? 400) = true).
      * rewrite andb_true_iff. split; apply Nat.leb_le; lia.
      * rewrite HA. reflexivity.
Qed.

(* Plateau endpoints corollary (published pointwise constants 225/400). *)
(* status: unconditional; [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)]                *)
Theorem plateau_endpoints :
  v2_read 225 = Some 13 /\ v2_read 400 = Some 13.
Proof.
  split; apply plateau_seg_reading; lia.
Qed.

(* ===================================================================== *)
(* Section E.  Spike isolation theorem.  [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)]  *)
(*   §6.4 volume line 515: row 330 reads 18 as an isolated protrusion   *)
(*   ("isolated protrusion"), one-shot on the 2-adic side; the neighborhood falls  *)
(*   back to the plateau reading 13.  Pointwise cmp pins both facts.    *)
(* ===================================================================== *)

(* status: unconditional; [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)]                *)
Theorem spike_isolated :
  v2_read 330 = Some 18 /\ v2_read 329 = Some 13 /\ v2_read 331 = Some 13.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Spike isolation under the boolean cmp face: 330 cmp 18 passes, its   *)
(* neighborhood cmps 13, and 330 does not cmp the plateau value.        *)
(* status: unconditional; [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)]                *)
Example spike_cmp_isolated :
  read_cmp 330 18 = true /\ read_cmp 329 13 = true /\ read_cmp 331 13 = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ===================================================================== *)
(* Section F.  Negative controls (4 blocks; discipline requires >= 2).   *)
(*   Each control would fail loud if the encoding collapsed.            *)
(* ===================================================================== *)

(* Negctl 1: the spike row is NOT a plateau row (the battery can see a  *)
(* mis-plateaued spike).                                                *)
(* status: unconditional; [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)]                *)
Example negctl_spike_not_plateau : v2_read 330 <> Some 13.
Proof. vm_compute. discriminate. Qed.

(* Negctl 2: tail rows 450/500 are distinct readings (transposition     *)
(* guard on the §6.4 tail values 15@450 and 16@500).                    *)
(* status: unconditional; [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)]                *)
Example negctl_tail_rows :
  v2_read 450 <> Some 16 /\ v2_read 500 <> Some 15 /\
  v2_read 450 <> Some 13 /\ v2_read 500 <> Some 13.
Proof. repeat split; vm_compute; discriminate. Qed.

(* Negctl 3: rows without a §6.4 published reading yield None,          *)
(* including the boundary row just below the plateau.  No second        *)
(* reading source enters the face.                                      *)
(* status: unconditional; [PILOT-READING-LEVEL (LIBRE3 s6.4 anchor)]                *)
Example negctl_outside_none :
  v2_read 100 = None /\ v2_read 224 = None /\ v2_read 501 = None.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Negctl 4: account separation.  The true 2-adic valuation of the row  *)
(* index 330 is 1 (math face, section A); the §6.4 reading anchor at    *)
(* row 330 is Some 18 (reading face, section B).  The two accounts      *)
(* never merge (no cross-layer seepage).                                            *)
(* status: unconditional                                                *)
Example negctl_account_split : v2 330 = 1 /\ v2_read 330 = Some 18.
Proof. split; vm_compute; reflexivity. Qed.

(* ===================================================================== *)
(* Conjecture layer (comments only, never Coq statements).               *)
(*                                                                       *)
(* [CONJECTURE: v2 saturation law] v2(n) = 13 + O(oscillation), plateau as long-run state   *)
(*   (§6.4 volume line 515).  If rows 550..700 hold <= 17 oscillating,  *)
(*   the plateau law enters the verdict volume (§9 ticket 2 criterion,  *)
(*   volume line 554).                                                  *)
(*                                                                       *)
(* [CONJECTURE: linear-ladder 假设面] v2(550/600/650/700) = 17/18/19/20 under the    *)
(*   linear-ladder reading, s = 0.03, mu_red -> 7.027 (§9 ticket 2      *)
(*   table, volume line 554; ticketed as "free with ticket 2" in the master    *)
(*   action order, volume line 6951).                                   *)
(*                                                                       *)
(* [DEATH-MODE ticket 2] "dies in the v2 tail window" (volume line 540): if 13->15->16 is the    *)
(*   front segment of a linear ladder, s = 0.03 breaks 7.05 and kills   *)
(*   the three-channel-exhausted claim; ticket already open.  The       *)
(*   discriminating vote belongs to the 550..700 machine band, which    *)
(*   this wave may not touch (zero-recompute law): this face casts no   *)
(*   550..700 reading and takes no side.                                *)
(*                                                                       *)
(* Residual R4 (volume line 1603): the g-column three-channel residual  *)
(*   (v2 / small prime / window hit) stays judged by the REDLAD P3      *)
(*   extension plus the L1 lemma; H1/H2 remain suspended there.  This   *)
(*   face changes nothing about that suspension.                        *)
(* ===================================================================== *)

(* ===================================================================== *)
(* Assumption audit (four-proof leg 4; every receipt-layer constant      *)
(* must print Closed under the global context).                          *)
(* ===================================================================== *)

Print Assumptions vp2f_fuel_irr.
Print Assumptions vp2f_spec.
Print Assumptions v2_odd_part_spec.
Print Assumptions v2_odd_zero.
Print Assumptions v2_step_even.
Print Assumptions read_table_anchor_agree.
Print Assumptions plateau_seg_reading.
Print Assumptions plateau_endpoints.
Print Assumptions spike_isolated.
Print Assumptions cmp_battery.
Print Assumptions spike_cmp_isolated.
Print Assumptions negctl_spike_not_plateau.
Print Assumptions negctl_tail_rows.
Print Assumptions negctl_outside_none.
Print Assumptions negctl_account_split.
Print Assumptions read_200.
Print Assumptions read_225.
Print Assumptions read_330_spike.
Print Assumptions read_400.
Print Assumptions read_450.
Print Assumptions read_500.
