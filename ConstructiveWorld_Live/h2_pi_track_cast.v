(* =================================================================================== *)
(* Mission.        Pi gate-alignment instantiation leaf (H2 slot, E3): the             *)
(*                 digit-gate word face for the pi carrier over certified              *)
(*                 pieces: the gate iff, the residency form, the pn5                   *)
(*                 re-point to pi_hex_digits, the word-count transfer, the             *)
(*                 dual-layer tail bound, the discharged pi-bind                       *)
(*                 premise of h2_pibind_cast, packaged as one inhabited                *)
(*                 precision-slot face; the uniformity half stays with the             *)
(*                 H1 side (open debt, registered, not asserted here).                 *)
(* Source.         zt8 return package, _oj_gates face; rows E3-E4 (sd2-h2-gate),       *)
(*                 NT-8 (cast); Bailey-Borwein-Plouffe 1997, Bailey-Crandall           *)
(*                 2002; statements and proof bodies carried unedited.                 *)
(* Dependencies.   Rocq Stdlib (Bool, PeanoNat, NArith, ZArith, QArith, Qabs,          *)
(*                 Qminmax, Lia, Lqa), C0_SetOrderQ, C0_DigitStream,                   *)
(*                 C0_EquidistNormal, pn0_carrier_toolbox, pn3_atan_series,            *)
(*                 pn3_bbp_formula, pn3_bailey_crandall, pn5_orbit_bridge,             *)
(*                 pn10_dual_layer_face, pn16_assembly_header, h2_pibind_cast.         *)
(* Constructivity. Zero axioms, zero Prop statements or fields, pure Set order         *)
(*                 carriers (QleS/QeqS/NleS/NeqS/BoolEq), proofs end Defined.          *)
(* Custodian.      comment normalization run; identity kept out of the source.         *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes                     *)
(*                 -Q . "" h2_pi_track_cast.v                                          *)
(* =================================================================================== *)

Require Import C0_SetOrderQ C0_DigitStream C0_EquidistNormal
  pn0_carrier_toolbox pn3_atan_series pn3_bbp_formula
  pn3_bailey_crandall pn5_orbit_bridge
  pn10_dual_layer_face pn16_assembly_header h2_pibind_cast.
From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Qminmax Lia Lqa.

Open Scope Q_scope.

(* The certified precision-indexed orbit read of the pi carrier: the        *)
(* displacement of the rational approximation at precision k from the       *)
(* certified scaled floor at position n (the fn face of the certified       *)
(* word-at interval theorem).                                               *)
Definition h2_pi_orbit_read (pi : QReal) (Wpi : NonBadicWitness 16%N pi)
  (n k : N) : Q :=
  Qpow_N (inject_Z (Z.of_N 16%N)) n * qr_approx pi k
    - inject_Z (scaled_floor 16%N pi Wpi n).

(* The dominating precision for position n and word length L.               *)
Definition h2_pi_track_prec (pi : QReal) (Wpi : NonBadicWitness 16%N pi)
  (n L : N) : N :=
  N.max (nbw_prec 16%N n (nbw_gap 16%N pi Wpi n))
        (nbw_prec 16%N (n + L)%N (nbw_gap 16%N pi Wpi (n + L)%N)).

(* The digit-gate word face: the certified word equals w exactly when the   *)
(* gate decides w on the orbit read.  Consumes the certified word-at        *)
(* interval theorem plus the bailey gate definition.                        *)
Theorem h2_pi_track_gate_iff : forall (pi : QReal) (Wpi : NonBadicWitness 16%N pi)
  (n L w k : N), NleS 1%N L -> NltS w (N.pow 16%N L) ->
  NleS (h2_pi_track_prec pi Wpi n L) k ->
  BoolEq (N.eqb (word_at 16%N pi Wpi n L) w)
         (bc_gate 16%N L w (h2_pi_orbit_read pi Wpi n k)).
Proof.
  intros pi Wpi n L w k HL Hw Hk.
  unfold h2_pi_track_prec in Hk.
  unfold bc_gate, h2_pi_orbit_read.
  exact (word_at_iff_orbit_interval 16%N pi Wpi n L w k HL Hw Hk).
Defined.

(* Residency form: the certified word gates true on the orbit read, at      *)
(* any dominating precision.  The word window side condition rides         *)
(* explicitly (the margin-derived word-range face is registered as a        *)
(* downstream debt and is not pretended here).                              *)
Theorem h2_pi_track_residency : forall (pi : QReal) (Wpi : NonBadicWitness 16%N pi)
  (n L k : N), NleS 1%N L ->
  NltS (word_at 16%N pi Wpi n L) (N.pow 16%N L) ->
  NleS (h2_pi_track_prec pi Wpi n L) k ->
  BoolEq (bc_gate 16%N L (word_at 16%N pi Wpi n L)
            (h2_pi_orbit_read pi Wpi n k)) true.
Proof.
  intros pi Wpi n L k HL Hrange Hk.
  pose proof (h2_pi_track_gate_iff pi Wpi n L (word_at 16%N pi Wpi n L) k
                HL Hrange Hk) as G.
  destruct (N.eqb (word_at 16%N pi Wpi n L) (word_at 16%N pi Wpi n L)) eqn:E.
  - exact (BoolEq_sym _ _ G).
  - exfalso. rewrite N.eqb_refl in E. discriminate E.
Defined.


(* The word-digit bridge at length one: the certified word equals the       *)
(* certified digit.                                                         *)
Lemma h2_pi_word_digit1 : forall (b : N) (x : QReal) (W : NonBadicWitness b x)
  (n : N), NeqS (word_at b x W n 1%N) (digit_at b x W n).
Proof.
  intros b x W n.
  assert (Ep : N.pow b 1%N = b).
  { change (N.pow b 1%N) with (b * N.pow b 0%N)%N.
    rewrite N.pow_0_r. apply N.mul_1_r. }
  assert (Ea : (n + 1%N)%N = N.succ n) by (apply N.add_1_r).
  unfold word_at, digit_at. rewrite Ep, Ea.
  apply ctb_neq_intro. reflexivity.
Defined.

(* The pn5 re-point: the certified pi hex stream digit gates true on the    *)
(* orbit read.  Consumes pn5's pi_hex_digits_range for the word window.     *)
Theorem h2_pi_track_digit_gate : forall (pi : QReal) (Wpi : NonBadicWitness 16%N pi)
  (n k : N), NleS (h2_pi_track_prec pi Wpi n 1%N) k ->
  BoolEq (bc_gate 16%N 1%N (pi_hex_digits pi Wpi n)
            (h2_pi_orbit_read pi Wpi n k)) true.
Proof.
  intros pi Wpi n k Hk.
  assert (HLone : NleS 1%N 1%N) by (apply ctb_nles_intro; apply N.le_refl).
  pose proof (pi_hex_digits_range pi Wpi n) as Hrng.
  unfold pi_hex_digits, DigitStream in Hrng.
  pose proof (h2_pi_track_gate_iff pi Wpi n 1%N (digit_at 16%N pi Wpi n) k
                HLone Hrng Hk) as G.
  pose proof (h2_pi_word_digit1 16%N pi Wpi n) as BR.
  exact (BoolEq_trans _ _ _ (BoolEq_sym _ _ G) BR).
Defined.

(* The word-count transfer: the certified word count equals the peano count *)
(* of the gate decisions on the orbit read at the dominating precision.     *)
Theorem h2_pi_track_word_count : forall (pi : QReal) (Wpi : NonBadicWitness 16%N pi)
  (N0 L w : N) (kk : N -> N),
  NleS 1%N L -> NltS w (N.pow 16%N L) ->
  (forall j : N, NltS j N0 -> NleS (h2_pi_track_prec pi Wpi j L) (kk j)) ->
  NeqS (count_word 16%N pi Wpi N0 L w)
       (peano_count (fun j => bc_gate 16%N L w (h2_pi_orbit_read pi Wpi j (kk j)))
          N0).
Proof.
  intros pi Wpi N0 L w kk HL Hw Hkk.
  change (count_word 16%N pi Wpi N0 L w)
    with (peano_count (fun k0 => N.eqb (word_at 16%N pi Wpi k0 L) w) N0).
  apply peano_count_ext. intros k0 Hk0.
  exact (h2_pi_track_gate_iff pi Wpi k0 L w (kk k0) HL Hw (Hkk k0 Hk0)).
Defined.

(* The dual-layer tail bound restated on the pn16 carrier face.             *)
Theorem h2_pi_track_tail_bound : forall (n L : nat), (1 <= n)%nat ->
  QleS (tail_upper n L) (Qinv (natQ 64) / natQ ((n + 1) * (n + 1))).
Proof.
  intros n L Hn. unfold tail_upper. exact (D2_transfer_bound n L Hn).
Defined.

(* The discharged pi-bind premise consumed from the E2 leaf: the core       *)
(* numeric discharge at the explicit cutoff plus the unconditional          *)
(* agreement extension at the lifted eps face.                              *)
Theorem h2_pi_track_bbp_binding :
  prod (QleS (Qabs (bbp_B 25 - pi_part 25)) (h2_pibind_delta 25))
       (forall K1 : nat, (25 <= K1)%nat ->
         QleS (Qabs (bbp_B K1 - pi_part 25))
              (bbp_width 25 + h2_pibind_delta 25)).
Proof.
  split; [exact (h2_pibind_core) | exact (h2_pibind_discharged)].
Defined.

(* The precision-slot face: the gate half of the pending pi slot, packaged  *)
(* with the dominating precision assignment as constructive content.        *)
Definition h2_pi_track_slot (pi : QReal) (Wpi : NonBadicWitness 16%N pi) : Set :=
  { kk : N -> N -> N &
      prod (forall (n L w : N), NleS 1%N L -> NltS w (N.pow 16%N L) ->
              BoolEq (N.eqb (word_at 16%N pi Wpi n L) w)
                     (bc_gate 16%N L w (h2_pi_orbit_read pi Wpi n (kk n L))))
           (forall (n : N),
              BoolEq (bc_gate 16%N 1%N (pi_hex_digits pi Wpi n)
                        (h2_pi_orbit_read pi Wpi n (kk n 1%N))) true) }.

(* The slot is inhabited: the gate half of the H2 pending face is           *)
(* discharged constructively by the dominating precision assignment; the    *)
(* uniformity half stays with the H1 side (open debt, registered).          *)
Theorem h2_pi_track_slot_inhabited :
  forall (pi : QReal) (Wpi : NonBadicWitness 16%N pi), h2_pi_track_slot pi Wpi.
Proof.
  intros pi Wpi.
  refine (existT _ (h2_pi_track_prec pi Wpi) (pair _ _)).
  - intros n L w HL Hw.
    exact (h2_pi_track_gate_iff pi Wpi n L w (h2_pi_track_prec pi Wpi n L)
             HL Hw (ctb_nles_intro _ _ (N.le_refl (h2_pi_track_prec pi Wpi n L)))).
  - intros n.
    exact (h2_pi_track_digit_gate pi Wpi n (h2_pi_track_prec pi Wpi n 1%N)
             (ctb_nles_intro _ _ (N.le_refl (h2_pi_track_prec pi Wpi n 1%N)))).
Defined.

Print Assumptions h2_pi_track_gate_iff.
Print Assumptions h2_pi_track_residency.
Print Assumptions h2_pi_track_digit_gate.
Print Assumptions h2_pi_track_word_count.
Print Assumptions h2_pi_track_tail_bound.
Print Assumptions h2_pi_track_bbp_binding.
Print Assumptions h2_pi_track_slot_inhabited.
