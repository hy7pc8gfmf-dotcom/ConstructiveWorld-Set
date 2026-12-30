(* Mission. pi_norm_linform_downstream (pi-normality program, module
   linform-downstream, ref linform-exact-tier-downstream-instances): the
   downstream instance face of the linform exact tier ladder. It instantiates
   the generic parity-carry rung lf_rung_gen at eight calibration coordinates
   (A,B) odd-odd, n = 2^j*u in {2,4,8,10,16,286}, each with a theorem-level
   pass through the rung plus Z-exact machine readings (vm_compute) of value,
   exact v2, and q-side tier; it also pins the +-1-gate account face at four
   odd anchors (n in {3,7,15,31}): exact v2(linform) = 3 there, q-side exact
   tiers 2/3/7/4, and the machine reading that the strong combined form
   2^(3+v2(q)) | linform does NOT survive odd anchors (falsified at reading
   level, never promoted). Zero claims about the normality of pi.
   Honest anchor (E-a): the +-1 full family stays the open main wall
   (bbp16_pending not built): every account is a READING, not a family theorem.
   Dependencies. Stdlib (ZArith, Lia, List) and the upstream module
   pi_norm_linform_ladder (LF, lf_rung_gen, lf_even5, lf_n4, lf_odd_exact;
   transitively pi_norm_v2_pn_ge3 for q, v2d), plus pi_norm_v2_pn_ge3
   re-imported for direct q/v2d access; all sandbox-copied, rebuilt
   topo-first (same-generation closure, no foreign .vo).
   References. Upstream ref push-035 (module linform-downstream section); the
   pi-norm canon v2 document (md5 956bf6e9, batch PI-NORM-BREAKTHROUGH);
   upstream faces pi_norm_linform_ladder.v (module linform-ladder, push-032)
   and pi_norm_v2_pn_ge3.v (e1-v2ladder, EXP card 0008); numeric literals
   pre-verified (python -I, out/preverify-downstream.log) before casting.
   Constructivity. Scan-clean: assumption-free, sorry-free, no
   vm_cast_no_check, no Reals, no bare-Prop statements; statements sit on
   Z/nat/bool Set faces with boolean predicates (v2d caps, Z.rem, Nat.leb);
   proofs end Defined.
   Build. coqc (Rocq 9.3 shim) -native-compiler no -q -Q <sandbox src> ""
   pi_norm_v2_pn_ge3.v, then pi_norm_linform_ladder.v, then
   pi_norm_linform_downstream.v; rocqchk -o -bytecode-compiler yes. *)
















Require Import Stdlib.ZArith.ZArith.
From Stdlib Require Import Lia List.
Import ListNotations.
Require Import pi_norm_v2_pn_ge3.
Require Import pi_norm_linform_ladder.

Open Scope Z_scope.

(* ===== *) (* Section 1. Even-n rung instantiation battery: eight concrete
   (A,B,j,u) coordinates, theorem-level passes plus Z-exact readings. *)

(* Coordinate R1: the n=2 lead coordinate (A,B) = (1,1), j=1, u=1. The rung pass
   goes through lf_even5 (the j=1 named rung); readings: exact value
   327424 = 2^8 * 1279, exact v2 = 8 (deep over the rung bound 5), and the
   q-side accounting v2(q(2)) = 0 with the 2^3 divisibility closing. *)
Lemma ds_rung_A1B1_n2 :
  v2d 5%nat (LF 1 1 2) = 5%nat /\
  LF 1 1 2 = 327424 /\
  v2d 12%nat (LF 1 1 2) = 8%nat /\
  v2d 1%nat (q 2) = 0%nat /\
  Z.rem (LF 1 1 2) 8 = 0.
Proof.
  split.
  - change (LF 1 1 2) with (LF 1 1 (2 * 1)). apply lf_even5; vm_compute; reflexivity.
  - repeat split; vm_compute; reflexivity.
Defined.

(* Coordinate R2: (A,B) = (1,1), j=2, u=1 (n=4, the lf_n4 named rung; the
   rung bound 6 is exact here). *)
Lemma ds_rung_A1B1_n4 :
  v2d 6%nat (LF 1 1 4) = 6%nat /\
  LF 1 1 4 = 6763584 /\
  v2d 12%nat (LF 1 1 4) = 6%nat /\
  v2d 1%nat (q 4) = 0%nat /\
  Z.rem (LF 1 1 4) 8 = 0.
Proof.
  split.
  - change (LF 1 1 4) with (LF 1 1 (4 * 1)). apply lf_n4; vm_compute; reflexivity.
  - repeat split; vm_compute; reflexivity.
Defined.

(* Coordinate R3: (A,B) = (1,1), j=3, u=1 (n=8; generic rung at j=3, bound
   7 exact here). *)
Lemma ds_rung_A1B1_n8 :
  v2d 7%nat (LF 1 1 8) = 7%nat /\
  LF 1 1 8 = 171360640 /\
  v2d 12%nat (LF 1 1 8) = 7%nat /\
  v2d 1%nat (q 8) = 0%nat /\
  Z.rem (LF 1 1 8) 8 = 0.
Proof.
  split.
  - change (LF 1 1 8) with (LF 1 1 (2 ^ Z.of_nat 3 * 1)).
    apply (lf_rung_gen 3%nat 1 1 1); [lia | vm_compute; reflexivity | vm_compute; reflexivity].
  - repeat split; vm_compute; reflexivity.
Defined.

(* Coordinate R4: (A,B) = (3,1), j=1, u=1 (n=2; rung bound 5 exact here). *)
Lemma ds_rung_A3B1_n2 :
  v2d 5%nat (LF 3 1 2) = 5%nat /\
  LF 3 1 2 = 955744 /\
  v2d 12%nat (LF 3 1 2) = 5%nat /\
  v2d 1%nat (q 2) = 0%nat /\
  Z.rem (LF 3 1 2) 8 = 0.
Proof.
  split.
  - change (LF 3 1 2) with (LF 3 1 (2 * 1)). apply lf_even5; vm_compute; reflexivity.
  - repeat split; vm_compute; reflexivity.
Defined.

(* Coordinate R5: (A,B) = (1,3), j=2, u=1 (n=4; rung bound 6, exact v2 = 8
   is deeper - the rung is a lower bound and the reading shows the slack). *)
Lemma ds_rung_A1B3_n4 :
  v2d 6%nat (LF 1 3 4) = 6%nat /\
  LF 1 3 4 = 6928128 /\
  v2d 12%nat (LF 1 3 4) = 8%nat /\
  v2d 1%nat (q 4) = 0%nat /\
  Z.rem (LF 1 3 4) 8 = 0.
Proof.
  split.
  - change (LF 1 3 4) with (LF 1 3 (4 * 1)). apply lf_n4; vm_compute; reflexivity.
  - repeat split; vm_compute; reflexivity.
Defined.

(* Coordinate R6: (A,B) = (5,3), j=1, u=5 (n=10; rung bound 5 exact). *)
Lemma ds_rung_A5B3_n10 :
  v2d 5%nat (LF 5 3 10) = 5%nat /\
  LF 5 3 10 = 2490115680 /\
  v2d 12%nat (LF 5 3 10) = 5%nat /\
  v2d 1%nat (q 10) = 0%nat /\
  Z.rem (LF 5 3 10) 8 = 0.
Proof.
  split.
  - change (LF 5 3 10) with (LF 5 3 (2 * 5)). apply lf_even5; vm_compute; reflexivity.
  - repeat split; vm_compute; reflexivity.
Defined.

(* Coordinate R7: (A,B) = (3,5), j=4, u=1 (n=16; generic rung at j=4, bound
   8, exact v2 = 10 shows slack). *)
Lemma ds_rung_A3B5_n16 :
  v2d 8%nat (LF 3 5 16) = 8%nat /\
  LF 3 5 16 = 14587941888 /\
  v2d 12%nat (LF 3 5 16) = 10%nat /\
  v2d 1%nat (q 16) = 0%nat /\
  Z.rem (LF 3 5 16) 8 = 0.
Proof.
  split.
  - change (LF 3 5 16) with (LF 3 5 (2 ^ Z.of_nat 4 * 1)).
    apply (lf_rung_gen 4%nat 3 5 1); [lia | vm_compute; reflexivity | vm_compute; reflexivity].
  - repeat split; vm_compute; reflexivity.
Defined.

(* Coordinate R8: (A,B) = (1,1), j=1, u=143 (n=286 = 2*143, using the
   ladder's q_e9 depth anchor 143; rung bound 5, exact v2 = 6). *)
Lemma ds_rung_A1B1_n286 :
  v2d 5%nat (LF 1 1 286) = 5%nat /\
  LF 1 1 286 = 7892691874816320 /\
  v2d 12%nat (LF 1 1 286) = 6%nat /\
  v2d 1%nat (q 286) = 0%nat /\
  Z.rem (LF 1 1 286) 8 = 0.
Proof.
  split.
  - change (LF 1 1 286) with (LF 1 1 (2 * 143)). apply lf_even5; vm_compute; reflexivity.
  - repeat split; vm_compute; reflexivity.
Defined.

(* ===== *) (* Section 2. Odd-anchor gate accounts: exact v2(linform) = 3 at four
   calibration points, with the q-side exact-tier accounting and the honest
   strong-form falsification readings. *)

(* At odd anchors with odd (A,B) the head form A*Dodd + B*q is odd + even =
   odd, so v2(linform) = 3 exactly (lf_odd_exact, theorem face). The q-side
   tiers are the ladder's own exact congruence classes (q 3 = 4*395 at tier
   2, q 15 = 128*229 at tier 7, q 7 = 8*873 at tier 3, q 31 = 16*7503 at
   tier 4). The strong combined form 2^(3+v2(q)) | LF is falsified there:
   the machine reading Z.rem (LF) 16 = 8 pins 16 does not divide LF, i.e.
   v2(LF) = 3 < 3 + v2(q). These are per-coordinate readings (E-a), never a
   family face. *)

(* Gate account G1: (A,B) = (1,1), n=3 (the q_e2 anchor). *)
Lemma ds_gate_A1B1_n3 :
  v2d 4%nat (LF 1 1 3) = 3%nat /\
  LF 1 1 3 = 1864920 /\
  LF 1 1 3 = 8 * 233115 /\
  v2d 12%nat (LF 1 1 3) = 3%nat /\
  q 3 = 1580 /\ q 3 = 4 * 395 /\ v2d 8%nat (q 3) = 2%nat /\
  Z.rem (LF 1 1 3) 8 = 0 /\ Z.rem (LF 1 1 3) 16 = 8.
Proof.
  split.
  - apply lf_odd_exact; vm_compute; reflexivity.
  - repeat split; vm_compute; reflexivity.
Defined.

(* Gate account G2: (A,B) = (1,1), n=15 (the q_e7 deep anchor, v2(q)=7). *)
Lemma ds_gate_A1B1_n15 :
  v2d 4%nat (LF 1 1 15) = 3%nat /\
  LF 1 1 15 = 3548212440 /\
  LF 1 1 15 = 8 * 443526555 /\
  v2d 12%nat (LF 1 1 15) = 3%nat /\
  q 15 = 29312 /\ q 15 = 128 * 229 /\ v2d 8%nat (q 15) = 7%nat /\
  Z.rem (LF 1 1 15) 8 = 0 /\ Z.rem (LF 1 1 15) 16 = 8.
Proof.
  split.
  - apply lf_odd_exact; vm_compute; reflexivity.
  - repeat split; vm_compute; reflexivity.
Defined.

(* Gate account G3: (A,B) = (3,1), n=7 (the q_e3 anchor, v2(q)=3). *)
Lemma ds_gate_A3B1_n7 :
  v2d 4%nat (LF 3 1 7) = 3%nat /\
  LF 3 1 7 = 272014344 /\
  LF 3 1 7 = 8 * 34001793 /\
  v2d 12%nat (LF 3 1 7) = 3%nat /\
  q 7 = 6984 /\ q 7 = 8 * 873 /\ v2d 8%nat (q 7) = 3%nat /\
  Z.rem (LF 3 1 7) 8 = 0 /\ Z.rem (LF 3 1 7) 16 = 8.
Proof.
  split.
  - apply lf_odd_exact; vm_compute; reflexivity.
  - repeat split; vm_compute; reflexivity.
Defined.

(* Gate account G4: (A,B) = (1,3), n=31 (the q_e4 anchor, v2(q)=4). *)
Lemma ds_gate_A1B3_n31 :
  v2d 4%nat (LF 1 3 31) = 3%nat /\
  LF 1 3 31 = 125090986968 /\
  LF 1 3 31 = 8 * 15636373371 /\
  v2d 12%nat (LF 1 3 31) = 3%nat /\
  q 31 = 120048 /\ q 31 = 16 * 7503 /\ v2d 8%nat (q 31) = 4%nat /\
  Z.rem (LF 1 3 31) 8 = 0 /\ Z.rem (LF 1 3 31) 16 = 8.
Proof.
  split.
  - apply lf_odd_exact; vm_compute; reflexivity.
  - repeat split; vm_compute; reflexivity.
Defined.

(* ===== *) (* Section 3. The machine account battery over all twelve coordinates. *)

(* The >= 3 lower-bound flag at every calibration coordinate, read
   off the bounded tower at cap 12 (clipping cannot affect the >= 3
   verdict: v2d 12 (LF) >= 3 iff v2(LF) >= 3). This battery is the
   reading-level account summary of this module; the universal statement
   behind it is upstream lf_base, imported, not re-cast. *)
Definition ds_pt_lb3 (A B n : Z) : bool := Nat.leb 3%nat (v2d 12%nat (LF A B n)).

Definition ds_points : list (Z * (Z * Z)) :=
  [(1%Z,(1%Z,2%Z)); (1%Z,(1%Z,4%Z)); (1%Z,(1%Z,8%Z)); (3%Z,(1%Z,2%Z));
   (1%Z,(3%Z,4%Z)); (5%Z,(3%Z,10%Z)); (3%Z,(5%Z,16%Z)); (1%Z,(1%Z,286%Z));
   (1%Z,(1%Z,3%Z)); (1%Z,(1%Z,15%Z)); (3%Z,(1%Z,7%Z)); (1%Z,(3%Z,31%Z))].

Definition ds_lb3_flags : list bool :=
  map (fun pt => match pt with (A0, (B0, n0)) => ds_pt_lb3 A0 B0 n0 end) ds_points.

Lemma ds_lb3_flags_shape :
  ds_lb3_flags =
  [true;true;true;true;true;true;true;true;
   true;true;true;true]%bool.
Proof. vm_compute. reflexivity. Defined.

(* One-face summary of the twelve rung/gate theorem faces plus the battery
   (all conjuncts machine-proven above or upstream-imported). *)
Theorem ds_battery_summary :
  (v2d 5%nat (LF 1 1 2) = 5%nat /\ v2d 6%nat (LF 1 1 4) = 6%nat /\
   v2d 7%nat (LF 1 1 8) = 7%nat /\ v2d 5%nat (LF 3 1 2) = 5%nat /\
   v2d 6%nat (LF 1 3 4) = 6%nat /\ v2d 5%nat (LF 5 3 10) = 5%nat /\
   v2d 8%nat (LF 3 5 16) = 8%nat /\ v2d 5%nat (LF 1 1 286) = 5%nat /\
   v2d 4%nat (LF 1 1 3) = 3%nat /\ v2d 4%nat (LF 1 1 15) = 3%nat /\
   v2d 4%nat (LF 3 1 7) = 3%nat /\ v2d 4%nat (LF 1 3 31) = 3%nat) /\
  ds_lb3_flags = [true;true;true;true;true;true;true;true;
                  true;true;true;true]%bool.
Proof. repeat split; vm_compute; reflexivity. Defined.

(* ===== *) (* Section 4. Residual bookkeeping (E-a anchor, the honest close). *)

(* What this module does NOT deliver, per the upstream ref honesty line: the
   +-1 full-family account. The bbp16_pending bridge is not built, so the
   digit non-congruence family of the program stays open at level 5
   (Bailey-Crandall wall). Every account above is a READING at one concrete
   coordinate; the strong combined divisibility form 2^(3+v2(q(n))) | LF
   holds at the eight even anchors (v2(q) = 0 there) and FAILS at the four
   odd anchors (pinned by the Z.rem = 8 readings), so no combined-form
   family statement could even be stated from this data - the honest
   deliverable is exactly the layered per-instance account. The falsified
   one-even-one-odd coefficient class (A even, e.g. (2,1) at n=2, exact v2 = 4
   < 5) is the designed negative-control face, archived separately. Zero
   normality language; nothing conjectural is promoted anywhere. *)

(* ===== *) (* Section 5. Tail assumption audit (audit face). *)

Print Assumptions ds_rung_A1B1_n2.
Print Assumptions ds_rung_A1B1_n4.
Print Assumptions ds_rung_A1B1_n8.
Print Assumptions ds_rung_A3B1_n2.
Print Assumptions ds_rung_A1B3_n4.
Print Assumptions ds_rung_A5B3_n10.
Print Assumptions ds_rung_A3B5_n16.
Print Assumptions ds_rung_A1B1_n286.
Print Assumptions ds_gate_A1B1_n3.
Print Assumptions ds_gate_A1B1_n15.
Print Assumptions ds_gate_A3B1_n7.
Print Assumptions ds_gate_A1B3_n31.
Print Assumptions ds_lb3_flags_shape.
Print Assumptions ds_battery_summary.
