(* Mission. Reading-level battery face of the (q0, q_esc) dual-wall gap
   sweep at wall slots E=2..200 (LIBRE-1 item 8 self-prescribed next
   step, pilot reading level).  The nlo wall is planb_b_nlo (real name
   required from the closure library; planb1_hcage_zerotouch_prescription.v
   lines 223-226), and q0(E) is the least power-plus-one 2^k+1 with
   nlo(2^k+1) = E.  The escape wall is the limb-3 face at the shifted
   witness S(nlo q) carried by planb5_hesc18_assembly.v:181-185, whose
   118-digit difference literal 3^14*558241^20 - 2^404 (positive at
   q = 558241, failing at q = 558240 by the non-reach pin at lines
   188-191) reads: escape(E) iff 3^14*q^20 >= 2^(36*E+8), with
   epos(k) = 2^k (piu_mu_criterion.v:145) and kappa^2 = 2^28*3^14.
   The battery pins: real-name nlo anchors at the E=11 slot; the
   118-digit difference and non-reach pins; nlo-band rows E=2..11 on
   the real-name function; Z-domain rows at sample slots E in
   {2,3,5,7,11,12,14,20,50,100,200}: q0 hit and power-form rows,
   escape hit and tightness rows, and gap-ratio exact-Q rows
   (Qeq_bool against the reduced fraction, Qle_bool against 1 at the
   E=11 / E=12 crossing).  All readings machine-computed from
   integer arithmetic; no claim beyond the rows is frozen.
   Liberation protocol: out-of-chain seat output, separate accounting
   from the receipt layer; open shapes stay open.
   Label regime (LIBRE-1 four-label regime, annotated per section):
   [Pilot · Reading-level] -> Sections 1, 2 theorems, 4 (readings and
   machine-pinned rows); [Conjecture] -> Section 3 statement faces
   (open, not proven here); [Program] and [Intuition] -> not used in
   this file.
   Zero normality language (E-a anchor).  Zero claim inflation: this
   file pins reading rows only and freezes no open conclusion as a
   theorem.
   Dependencies. Stdlib QArith/ZArith/Arith/Bool/Lia;
     planb1_hcage_zerotouch_prescription (planb_b_nlo), loaded from
     the closure library at /tmp/pr1_reverify.
   References. planb1_hcage_zerotouch_prescription.v:223-226
     (planb_b_nlo); planb5_hesc18_assembly.v:181-185
     (planb5_esc_E3p_diff_z, 118-digit literal) and :188-191
     (planb5_esc_E3p_noreach_z); piu_mu_criterion.v:145 (epos = 2^k);
     blackboard SET-REPO-MAP.md ch.15 LIBRE-1 item 8 (558241 dual
     wall, wave-4 liberation seat ticket, sweep next step).
   Constructivity. scan-clean: no Axiom, no postulated proof, no
     sorry, no vm_cast_no_check, no Reals; conditional propositions
     carry their premises as explicit arrows (premise-carrier form);
     open shapes are carried as Prop definitions, never as claimed
     theorems; every battery row closes by vm_compute on computable
     faces.
   Build. rocq compile -Q /tmp/pr1_reverify ""
     pi_norm_dualwall_gap_readings.v (under taskpolicy -c utility
     nice -n 10) ; rocqchk -o -Q /tmp/pr1_reverify ""
     pi_norm_dualwall_gap_readings. *)

From Stdlib Require Import QArith ZArith Arith.Arith Bool.Bool Lia.
Require Import planb1_hcage_zerotouch_prescription.
Require Import LW0LeibWindow.

Open Scope Z_scope.

(* ===== Section 1. Dual-wall faces (Z-domain reading mirrors).
   Label: [Pilot · Reading-level].  dw_nlo_z mirrors planb_b_nlo
   (planb1_hcage_zerotouch_prescription.v:223-226) in the Z domain so
   the sweep rows stay binary-computable at slot E=200; dw_esc_pass is
   the escape face 3^14*q^20 >= 2^(36*E+8) at wall slot E, the
   E=11 instance of which is exactly the 118-digit literal wall of
   planb5_hesc18_assembly.v:181-185. ===== *)

Definition dw_nlo_z (q : Z) : Z :=
  let m := Z.div2 (Z.log2 q + 2) in
  if Z.ltb (2 ^ (2 * m)) (2 * q) then m + 1 else m.

Definition dw_esc_pass (E q : Z) : bool :=
  Z.leb (2 ^ (36 * E + 8)) (3 ^ 14 * q ^ 20).

Definition dw_qZ (x : Z) : Q := x # 1.

Definition dw_gap_ratio (qe q0 : Z) : Q :=
  Qmult (dw_qZ qe) (Qinv (dw_qZ q0)).

(* ===== Section 2. Conditional core (premise-carrier form).
   Label: [Pilot · Reading-level].  The two k-paths of the nlo wall at
   power-plus-one inputs and the slot characterization k = 2E-3 or
   k = 2E-2 (both directions the battery rows rely on), plus escape-
   face monotonicity in q and the minimal-intro arrow (hit at qe plus
   miss at qe-1 force every miss below qe).  No wall-level claim is
   frozen beyond these arrows. ===== *)

Lemma dw_div2_even2 : forall e : Z, Z.div2 (2 * e + 2) = e + 1.
Proof.
  intros e. rewrite Z.div2_div.
  replace (2 * e + 2) with (2 * (e + 1)) by ring.
  symmetry. apply (Z.div_unique _ _ (e + 1) 0).
  left; lia. ring.
Qed.

Lemma dw_div2_odd3 : forall e : Z, Z.div2 (2 * e + 3) = e + 1.
Proof.
  intros e. rewrite Z.div2_div.
  replace (2 * e + 3) with (2 * (e + 1) + 1) by ring.
  symmetry. apply (Z.div_unique _ _ (e + 1) 1).
  left; lia. ring.
Qed.

Lemma dw_path_even : forall e : Z, (1 <= e)%Z ->
  dw_nlo_z (2 ^ (2 * e) + 1) = e + 1.
Proof.
  intros e He.
  assert (Hlog : Z.log2 (2 ^ (2 * e) + 1) = 2 * e).
  { apply Z.log2_unique; [lia |].
    assert (Hgt : (1 < 2 ^ (2 * e))%Z) by (apply Z.pow_gt_1; lia).
    split.
    - lia.
    - rewrite Z.pow_succ_r by lia. lia. }
  unfold dw_nlo_z. rewrite Hlog. rewrite dw_div2_even2.
  assert (Hcmp : (2 ^ (2 * (e + 1)) < 2 * (2 ^ (2 * e) + 1))%Z -> False).
  { intro Hlt.
    assert (H5 : (2 ^ (2 * (e + 1)) = 4 * 2 ^ (2 * e))%Z).
    { replace (2 * (e + 1))%Z with ((2 * e) + 2)%Z by ring.
      rewrite Z.pow_add_r by lia. ring. }
    assert (H6 : (1 < 2 ^ (2 * e))%Z) by (apply Z.pow_gt_1; lia).
    lia. }
  destruct (Z.ltb (2 ^ (2 * (e + 1))) (2 * (2 ^ (2 * e) + 1))) eqn:Hc.
  - exfalso. apply Z.ltb_lt in Hc. apply Hcmp. exact Hc.
  - reflexivity.
Qed.

Lemma dw_path_odd : forall e : Z, (0 <= e)%Z ->
  dw_nlo_z (2 ^ (2 * e + 1) + 1) = e + 2.
Proof.
  intros e He.
  assert (Hlog : Z.log2 (2 ^ (2 * e + 1) + 1) = 2 * e + 1).
  { apply Z.log2_unique; [lia |].
    assert (Hgt : (1 < 2 ^ (2 * e + 1))%Z) by (apply Z.pow_gt_1; lia).
    split.
    - lia.
    - rewrite Z.pow_succ_r by lia. lia. }
  assert (H6 : (2 ^ (2 * e + 1) = 2 * 2 ^ (2 * e))%Z).
  { replace (2 * e + 1)%Z with ((2 * e) + 1)%Z by ring.
    rewrite Z.pow_add_r by lia. ring. }
  assert (H5 : (2 ^ (2 * (e + 1)) = 4 * 2 ^ (2 * e))%Z).
  { replace (2 * (e + 1))%Z with ((2 * e) + 2)%Z by ring.
    rewrite Z.pow_add_r by lia. ring. }
  unfold dw_nlo_z. rewrite Hlog.
  replace (Z.div2 (2 * e + 1 + 2)) with (Z.div2 (2 * e + 3))
    by (f_equal; ring).
  rewrite dw_div2_odd3.
  assert (Hb : (2 ^ (2 * (e + 1)) <? 2 * (2 ^ (2 * e + 1) + 1))%Z = true)
    by (apply Z.ltb_lt; lia).
  rewrite Hb. cbv iota. lia.
Qed.

(* Slot pin for the characterization: dw_nlo_z 2 = 1 (the k=0 point
   sits outside the wall slots E>=2 of this sweep). *)
Lemma dw_row_nlo_2 : dw_nlo_z 2 = 1%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_q0_char : forall E k : Z, (2 <= E)%Z -> (0 <= k)%Z ->
  dw_nlo_z (2 ^ k + 1) = E -> k = 2 * E - 3 \/ k = 2 * E - 2.
Proof.
  intros E k HE Hkpos Hhit.
  destruct (Z.Even_or_Odd k) as [[e Hk]|[e Hk]].
  - subst k.
    destruct (Z.eq_dec e 0) as [He0|He0].
    + rewrite He0 in Hhit.
      assert (H2 : dw_nlo_z (2 ^ (2 * 0) + 1) = 1%Z)
        by (vm_compute; reflexivity).
      rewrite H2 in Hhit. lia.
    + assert (Hpath : dw_nlo_z (2 ^ (2 * e) + 1) = e + 1)
        by (apply dw_path_even; lia).
      rewrite Hpath in Hhit. right. lia.
  - subst k.
    assert (Hpath : dw_nlo_z (2 ^ (2 * e + 1) + 1) = e + 2)
      by (apply dw_path_odd; lia).
    rewrite Hpath in Hhit. left. lia.
Qed.

Lemma dw_esc_mono : forall E q1 q2 : Z, (0 <= q1 <= q2)%Z ->
  dw_esc_pass E q1 = true -> dw_esc_pass E q2 = true.
Proof.
  intros E q1 q2 Hq Hpass.
  unfold dw_esc_pass in *. apply Z.leb_le in Hpass.
  apply Z.leb_le.
  assert (Hp : (q1 ^ 20 <= q2 ^ 20)%Z).
  { destruct (Z.eq_dec q1 0) as [H0|H0].
    - rewrite H0.
      assert (H00 : (0 ^ 20 = 0)%Z) by reflexivity.
      rewrite H00. apply Z.pow_nonneg. lia.
    - apply Z.pow_le_mono; lia. }
  assert (Hm : (3 ^ 14 * q1 ^ 20 <= 3 ^ 14 * q2 ^ 20)%Z)
    by (apply Z.mul_le_mono_pos_l;
       [apply Z.pow_pos_nonneg; lia | exact Hp]).
  lia.
Qed.

Lemma dw_esc_minimal_below : forall E qe q : Z, (1 <= qe)%Z ->
  (0 < q)%Z -> (q <= qe - 1)%Z ->
  dw_esc_pass E qe = true -> dw_esc_pass E (qe - 1) = false ->
  dw_esc_pass E q = false.
Proof.
  intros E qe q Hqe Hq0 Hle Hhit Htight.
  destruct (dw_esc_pass E q) eqn:Hq'.
  - exfalso.
    assert (Hbelow : dw_esc_pass E (qe - 1) = true)
      by (apply (dw_esc_mono E q (qe - 1)); [lia | exact Hq']).
    rewrite Htight in Hbelow. discriminate Hbelow.
  - reflexivity.
Qed.

(* ===== Section 3. Statement faces (open shapes).
   Label: [Conjecture] for the general faces themselves; the pinned
   instances they describe are machine-read in Section 4 at
   [Pilot · Reading-level].  Prop definitions, not theorems: freezing
   them as theorems is out of scope for this seat output. ===== *)

(* General mirror agreement between the real-name planb_b_nlo and the
   Z-domain battery mirror; the pinned instances at the anchor slots
   are Section 4 rows on the real-name function itself. *)
Definition dw_mirror_stmt : Prop :=
  forall q : nat, (1 <= q)%nat ->
    Z.of_nat (planb_b_nlo q) = dw_nlo_z (Z.of_nat q).

(* q0 leastness face at slot E: q0 hits the nlo wall and no smaller
   power-plus-one does (the battery pins the two hit rows; the
   quantified face stays open). *)
Definition dw_q0_min_stmt (E q0 : Z) : Prop :=
  dw_nlo_z q0 = E /\ forall k : Z, dw_nlo_z (2 ^ k + 1) = E -> (q0 <= 2 ^ k + 1)%Z.

(* qesc leastness face at slot E: qe passes the escape wall and no
   smaller q does (hit plus tightness rows below carry the pinned
   instance through dw_esc_minimal_below). *)
Definition dw_qesc_min_stmt (E qe : Z) : Prop :=
  dw_esc_pass E qe = true /\ forall q : Z, dw_esc_pass E q = true -> (qe <= q)%Z.

Check dw_mirror_stmt.
Check dw_q0_min_stmt.
Check dw_qesc_min_stmt.

(* ===== Section 4. vm_compute reading battery.
   Label: [Pilot · Reading-level].  Rows pin readings at the anchor
   slot E=11 and at sample slots; no claim beyond the rows is made.
   ===== *)

(* --- Anchor rows, real-name nlo wall (nat domain). --- *)
Lemma dw_anchor_nlo_2p19m1 : planb_b_nlo (Nat.pow 2 19)%nat = 10%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_anchor_nlo_2p19p1 : planb_b_nlo (Nat.pow 2 19 + 1)%nat = 11%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_anchor_nlo_558240 : planb_b_nlo 558240%nat = 11%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_anchor_nlo_558241 : planb_b_nlo 558241%nat = 11%nat.
Proof. vm_compute. reflexivity. Qed.

(* --- nlo-band rows E=2..11 on the real-name function: the q0 value
   2^(2E-3)+1 of the sweep is a hit at every slot of the anchor band. --- *)
Lemma dw_anchor_band_02 : planb_b_nlo (Nat.pow 2 1 + 1)%nat = 2%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_anchor_band_03 : planb_b_nlo (Nat.pow 2 3 + 1)%nat = 3%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_anchor_band_04 : planb_b_nlo (Nat.pow 2 5 + 1)%nat = 4%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_anchor_band_05 : planb_b_nlo (Nat.pow 2 7 + 1)%nat = 5%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_anchor_band_06 : planb_b_nlo (Nat.pow 2 9 + 1)%nat = 6%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_anchor_band_07 : planb_b_nlo (Nat.pow 2 11 + 1)%nat = 7%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_anchor_band_08 : planb_b_nlo (Nat.pow 2 13 + 1)%nat = 8%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_anchor_band_09 : planb_b_nlo (Nat.pow 2 15 + 1)%nat = 9%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_anchor_band_10 : planb_b_nlo (Nat.pow 2 17 + 1)%nat = 10%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_anchor_band_11 : planb_b_nlo (Nat.pow 2 19 + 1)%nat = 11%nat.
Proof. vm_compute. reflexivity. Qed.

(* --- Escape-wall anchor rows: the 118-digit difference literal and
   the non-reach pin, mirrored from planb5_hesc18_assembly.v:181-185
   and :188-191 in stdlib-only leiblw_Id form; then the escape hit and
   tightness rows at slot E=11 on the battery face. --- *)
Example dw_anchor_diff118 :
  leiblw_Id (3 ^ 14 * 558241 ^ 20 - 2 ^ 404)%Z 1324215486919340883998652641212999504656683129697344240072442297383674950759829516550371797744109912635043423515356153%Z.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Example dw_anchor_noreach :
  leiblw_Id (Z.leb (2 ^ 404) (3 ^ 14 * 558240 ^ 20)) false.
Proof. vm_compute. exact (leiblw_id_intro _). Defined.

Lemma dw_anchor_esc11_hit : dw_esc_pass 11 558241 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_anchor_esc11_tight : dw_esc_pass 11 558240 = false.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_anchor_ratio11 :
  Qeq_bool (dw_gap_ratio 558241 524289) (558241 # 524289)%Q = true.
Proof. vm_compute. reflexivity. Qed.

(* --- Sample-slot rows, Z domain (machine sweep at E=2..200; pinned
   rows at the sample slots). --- *)
Lemma dw_row_q0_02 : dw_nlo_z (2 ^ (2 * 2 - 3) + 1) = 2%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_q0lit_02 : 3%Z = 2 ^ (2 * 2 - 3) + 1.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esc_02 : dw_esc_pass 2 8 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esctight_02 : dw_esc_pass 2 7 = false.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_ratio_02 : Qeq_bool (dw_gap_ratio 8 3) (8 # 3)%Q = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_q0_03 : dw_nlo_z (2 ^ (2 * 3 - 3) + 1) = 3%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_q0lit_03 : 9%Z = 2 ^ (2 * 3 - 3) + 1.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esc_03 : dw_esc_pass 3 26 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esctight_03 : dw_esc_pass 3 25 = false.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_ratio_03 : Qeq_bool (dw_gap_ratio 26 9) (26 # 9)%Q = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_q0_05 : dw_nlo_z (2 ^ (2 * 5 - 3) + 1) = 5%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_q0lit_05 : 129%Z = 2 ^ (2 * 5 - 3) + 1.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esc_05 : dw_esc_pass 5 314 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esctight_05 : dw_esc_pass 5 313 = false.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_ratio_05 : Qeq_bool (dw_gap_ratio 314 129) (314 # 129)%Q = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_q0_07 : dw_nlo_z (2 ^ (2 * 7 - 3) + 1) = 7%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_q0lit_07 : 2049%Z = 2 ^ (2 * 7 - 3) + 1.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esc_07 : dw_esc_pass 7 3797 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esctight_07 : dw_esc_pass 7 3796 = false.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_ratio_07 : Qeq_bool (dw_gap_ratio 3797 2049) (3797 # 2049)%Q = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_q0_11 : dw_nlo_z (2 ^ (2 * 11 - 3) + 1) = 11%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_q0lit_11 : 524289%Z = 2 ^ (2 * 11 - 3) + 1.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esc_11 : dw_esc_pass 11 558241 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esctight_11 : dw_esc_pass 11 558240 = false.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_ratio_11 : Qeq_bool (dw_gap_ratio 558241 524289) (558241 # 524289)%Q = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_q0_12 : dw_nlo_z (2 ^ (2 * 12 - 3) + 1) = 12%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_q0lit_12 : 2097153%Z = 2 ^ (2 * 12 - 3) + 1.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esc_12 : dw_esc_pass 12 1943905 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esctight_12 : dw_esc_pass 12 1943904 = false.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_ratio_12 : Qeq_bool (dw_gap_ratio 1943905 2097153) (1943905 # 2097153)%Q = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_q0_14 : dw_nlo_z (2 ^ (2 * 14 - 3) + 1) = 14%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_q0lit_14 : 33554433%Z = 2 ^ (2 * 14 - 3) + 1.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esc_14 : dw_esc_pass 14 23571272 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esctight_14 : dw_esc_pass 14 23571271 = false.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_ratio_14 : Qeq_bool (dw_gap_ratio 23571272 33554433) (23571272 # 33554433)%Q = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_q0_20 : dw_nlo_z (2 ^ (2 * 20 - 3) + 1) = 20%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_q0lit_20 : 137438953473%Z = 2 ^ (2 * 20 - 3) + 1.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esc_20 : dw_esc_pass 20 42024926628 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esctight_20 : dw_esc_pass 20 42024926627 = false.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_ratio_20 : Qeq_bool (dw_gap_ratio 42024926628 137438953473) (14008308876 # 45812984491)%Q = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_q0_50 : dw_nlo_z (2 ^ (2 * 50 - 3) + 1) = 50%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_q0lit_50 : 158456325028528675187087900673%Z = 2 ^ (2 * 50 - 3) + 1.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esc_50 : dw_esc_pass 50 757053775599382478026692447 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esctight_50 : dw_esc_pass 50 757053775599382478026692446 = false.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_ratio_50 : Qeq_bool (dw_gap_ratio 757053775599382478026692447 158456325028528675187087900673) (252351258533127492675564149 # 52818775009509558395695966891)%Q = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_q0_100 : dw_nlo_z (2 ^ (2 * 100 - 3) + 1) = 100%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_q0lit_100 : 200867255532373784442745261542645325315275374222849104412673%Z = 2 ^ (2 * 100 - 3) + 1.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esc_100 : dw_esc_pass 100 937187180706645007818251964612271693766520487091240277 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esctight_100 : dw_esc_pass 100 937187180706645007818251964612271693766520487091240276 = false.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_ratio_100 : Qeq_bool (dw_gap_ratio 937187180706645007818251964612271693766520487091240277 200867255532373784442745261542645325315275374222849104412673) (312395726902215002606083988204090564588840162363746759 # 66955751844124594814248420514215108438425124740949701470891)%Q = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_q0_200 : dw_nlo_z (2 ^ (2 * 200 - 3) + 1) = 200%Z.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_q0lit_200 : 322781234760863573706989896500376484291213224103652939103832419567580952752105149328705669160017228929487896496593436673%Z = 2 ^ (2 * 200 - 3) + 1.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esc_200 : dw_esc_pass 200 1436235175389607460814890985285297302885840692651232752597817851342784033288938290931341701538764838644509490 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_esctight_200 : dw_esc_pass 200 1436235175389607460814890985285297302885840692651232752597817851342784033288938290931341701538764838644509489 = false.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_ratio_200 : Qeq_bool (dw_gap_ratio 1436235175389607460814890985285297302885840692651232752597817851342784033288938290931341701538764838644509490 322781234760863573706989896500376484291213224103652939103832419567580952752105149328705669160017228929487896496593436673) (1436235175389607460814890985285297302885840692651232752597817851342784033288938290931341701538764838644509490 # 322781234760863573706989896500376484291213224103652939103832419567580952752105149328705669160017228929487896496593436673)%Q = true.
Proof. vm_compute. reflexivity. Qed.

(* --- Crossing rows: the gap ratio is superunit at E=11 (the LIBRE-1
   item 8 anchor slot) and subunit from E=12 on. --- *)
Lemma dw_row_cross_hi :
  Qle_bool (dw_qZ 1) (dw_gap_ratio 558241 524289) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dw_row_cross_lo :
  Qle_bool (dw_gap_ratio 1943905 2097153) (dw_qZ 1) = true.
Proof. vm_compute. reflexivity. Qed.

(* --- Assumption scan over the battery. --- *)
Print Assumptions dw_div2_even2.
Print Assumptions dw_div2_odd3.
Print Assumptions dw_path_even.
Print Assumptions dw_path_odd.
Print Assumptions dw_row_nlo_2.
Print Assumptions dw_q0_char.
Print Assumptions dw_esc_mono.
Print Assumptions dw_esc_minimal_below.
Print Assumptions dw_anchor_nlo_2p19m1.
Print Assumptions dw_anchor_nlo_2p19p1.
Print Assumptions dw_anchor_nlo_558240.
Print Assumptions dw_anchor_nlo_558241.
Print Assumptions dw_anchor_diff118.
Print Assumptions dw_anchor_noreach.
Print Assumptions dw_anchor_esc11_hit.
Print Assumptions dw_anchor_esc11_tight.
Print Assumptions dw_anchor_ratio11.
Print Assumptions dw_row_cross_hi.
Print Assumptions dw_row_cross_lo.
Print Assumptions dw_row_q0_02.
Print Assumptions dw_row_q0lit_02.
Print Assumptions dw_row_esc_02.
Print Assumptions dw_row_esctight_02.
Print Assumptions dw_row_ratio_02.
Print Assumptions dw_row_q0_03.
Print Assumptions dw_row_q0lit_03.
Print Assumptions dw_row_esc_03.
Print Assumptions dw_row_esctight_03.
Print Assumptions dw_row_ratio_03.
Print Assumptions dw_row_q0_05.
Print Assumptions dw_row_q0lit_05.
Print Assumptions dw_row_esc_05.
Print Assumptions dw_row_esctight_05.
Print Assumptions dw_row_ratio_05.
Print Assumptions dw_row_q0_07.
Print Assumptions dw_row_q0lit_07.
Print Assumptions dw_row_esc_07.
Print Assumptions dw_row_esctight_07.
Print Assumptions dw_row_ratio_07.
Print Assumptions dw_row_q0_11.
Print Assumptions dw_row_q0lit_11.
Print Assumptions dw_row_esc_11.
Print Assumptions dw_row_esctight_11.
Print Assumptions dw_row_ratio_11.
Print Assumptions dw_row_q0_12.
Print Assumptions dw_row_q0lit_12.
Print Assumptions dw_row_esc_12.
Print Assumptions dw_row_esctight_12.
Print Assumptions dw_row_ratio_12.
Print Assumptions dw_row_q0_14.
Print Assumptions dw_row_q0lit_14.
Print Assumptions dw_row_esc_14.
Print Assumptions dw_row_esctight_14.
Print Assumptions dw_row_ratio_14.
Print Assumptions dw_row_q0_20.
Print Assumptions dw_row_q0lit_20.
Print Assumptions dw_row_esc_20.
Print Assumptions dw_row_esctight_20.
Print Assumptions dw_row_ratio_20.
Print Assumptions dw_row_q0_50.
Print Assumptions dw_row_q0lit_50.
Print Assumptions dw_row_esc_50.
Print Assumptions dw_row_esctight_50.
Print Assumptions dw_row_ratio_50.
Print Assumptions dw_row_q0_100.
Print Assumptions dw_row_q0lit_100.
Print Assumptions dw_row_esc_100.
Print Assumptions dw_row_esctight_100.
Print Assumptions dw_row_ratio_100.
Print Assumptions dw_row_q0_200.
Print Assumptions dw_row_q0lit_200.
Print Assumptions dw_row_esc_200.
Print Assumptions dw_row_esctight_200.
Print Assumptions dw_row_ratio_200.
