(* b15_window_density.v - B15 survey seat, wave-mu-072, batch SETCI-RSI-MU-072.
   Statement-only criterion shape for the window-density third-form survey.
   Carrier: Q and nat. Zero Reals, zero axioms, zero 承认式, no Require of any
   LIVE-tree module.
   Discipline (prereg-vvsweep section 7 of wave-mu-068, E-a anchor): the mu / Lambda /
   s / S semantic readings never enter this file. Every quantity below is an opaque
   Q/nat 参数面; every theorem is pure algebra over those parameters, or a
   soundness/completeness statement about the criterion decision face itself.
   ASCII only; no em-dash. Mission. b15_window_density: the band_w face of this batch.
 Dependencies. Stdlib QArith.QArith QArith.Qfield QArith.Qring, QMicromega Lqa Lia, RelationClasses; certified upstream closure.
 References. The module's own batch receipts; no external anchor claimed here.
 Constructivity. Zero axiom face; every statement is carried on the Set layer.
 Build. Rocq 9.3.0 (magic 60bc), single Live tree compile.
*)

From Corelib Require Import RelationClasses.
From Stdlib Require Import QArith.QArith QArith.Qfield QArith.Qring.
From Stdlib Require Import QMicromega Lqa Lia.

Open Scope Q_scope.

(* ---------------------------------------------------------------- faces *)

(* window band width of the Lambda window (both endpoints opaque Q parameters) *)
Definition band_w (lam_lo lam_hi : Q) : Q := lam_hi - lam_lo.

(* separation the bounded certificate lives on *)
Definition sepq (gmin_lo lam_hi : Q) : Q := gmin_lo - lam_hi.

(* window-density fragility ratio: band width per unit of separation *)
Definition rho (lam_lo lam_hi gmin_lo : Q) : Q :=
  (lam_hi - lam_lo) / (gmin_lo - lam_hi).

(* push tolerance: the shift of lam_hi that zeroes the improvement margin,
   characterized by the exact identity proved below *)
Definition kill_push (c s_hi gmin_lo lam_hi : Q) : Q :=
  (c * gmin_lo - s_hi) / (c + 1) - lam_hi.

(* corridor supply face s*(m) = tau * (mu - m) / m, Q-carrier statement shape
   (wave-mu-067 verdict.md:115 ticket 8 / lib-A A24); opaque Q parameters only,
   no recorded-face literal enters *)
Definition s_star (mu tau m : Q) : Q := tau * (mu - m) / m.

(* nat injection into Q via the Z-numerator record constructor *)
Definition q_of_nat (n : nat) : Q := Qmake (Z.of_nat n) 1.

(* integer-face window density: total union-bound window exponent over bit width *)
Definition win_density (etot_v bits : nat) : Q :=
  q_of_nat etot_v / q_of_nat (Nat.max 1 bits).

(* boolean criterion face: robustness decision without division *)
Definition rho_le_bool (lam_lo lam_hi gmin_lo theta : Q) : bool :=
  Qle_bool (lam_hi - lam_lo) (theta * (gmin_lo - lam_hi)).

(* ---------------------------------------------------------------- helpers *)

Lemma pos_inv_pos : forall x : Q, 0 < x -> 0 < / x.
Proof.
  intros x Hx.
  assert (Hunit : x * / x == 1) by (apply Qmult_inv_r; lra).
  assert (Hz : 0 <= x) by lra.
  destruct (Qlt_le_dec 0 (/ x)) as [H | H].
  - exact H.
  - exfalso.
    assert (Hle : / x * x <= 0 * x)
      by exact (Qmult_le_compat_r (/ x) 0 x H Hz).
    rewrite Qmult_comm in Hunit.
    rewrite Qmult_0_l in Hle.
    rewrite Hunit in Hle.
    lra.
Qed.

(* the division-threshold equivalence underlying the criterion *)
Lemma div_le_mul : forall x t s : Q,
  0 < s -> (x / s <= t <-> x <= t * s).
Proof.
  intros x t s Hs.
  assert (Hinv1 : / s * s == 1).
  { rewrite Qmult_comm. apply Qmult_inv_r. lra. }
  assert (Hinv2 : s * / s == 1) by (apply Qmult_inv_r; lra).
  assert (Hposinv : 0 < / s) by (apply pos_inv_pos; exact Hs).
  assert (Hz : 0 <= s) by lra.
  unfold Qdiv.
  split.
  - intros H.
    assert (H2 : x * / s * s <= t * s)
      by exact (Qmult_le_compat_r (x * / s) t s H Hz).
    rewrite <- Qmult_assoc in H2.
    rewrite Hinv1 in H2.
    rewrite Qmult_1_r in H2.
    exact H2.
  - intros H.
    assert (Hzinv : 0 <= / s) by lra.
    assert (H2 : x * / s <= t * s * / s)
      by exact (Qmult_le_compat_r x (t * s) (/ s) H Hzinv).
    rewrite <- Qmult_assoc in H2.
    rewrite Hinv2 in H2.
    rewrite Qmult_1_r in H2.
    exact H2.
Qed.

(* Q.le transitivity as a linear-arithmetic step (lra closes it on atoms) *)
Lemma qle_trans_m : forall x y z : Q, x <= y -> y <= z -> x <= z.
Proof.
  intros x y z H1 H2.
  lra.
Qed.

(* inverse antitone on positive rationals *)
Lemma inv_anti_mono : forall s1 s2 : Q,
  0 < s1 -> s1 < s2 -> / s2 < / s1.
Proof.
  intros s1 s2 H1 H2.
  assert (Hp2 : 0 < s2) by lra.
  assert (Hunit2 : s2 * / s2 == 1) by (apply Qmult_inv_r; lra).
  assert (Hinv1p : 0 < / s1) by (apply pos_inv_pos; exact H1).
  assert (Hinv2p : 0 < / s2) by (apply pos_inv_pos; exact Hp2).
  assert (Hlt : s1 * / s2 < s2 * / s2)
    by exact (Qmult_lt_compat_r s1 s2 (/ s2) Hinv2p H2).
  rewrite Hunit2 in Hlt.
  assert (Hstep : s1 * / s2 * / s1 < 1 * / s1)
    by exact (Qmult_lt_compat_r (s1 * / s2) 1 (/ s1) Hinv1p Hlt).
  rewrite <- Qmult_assoc in Hstep.
  rewrite (Qmult_comm (/ s2) (/ s1)) in Hstep.
  rewrite Qmult_assoc in Hstep.
  assert (Hunit1 : s1 * / s1 == 1) by (apply Qmult_inv_r; lra).
  rewrite Hunit1 in Hstep.
  rewrite Qmult_1_l in Hstep.
  lra.
Qed.

(* ---------------------------------------------------------------- algebra section *)

Section B15Algebra.

Variable c s_hi gmin_lo lam_hi : Q.
Hypothesis Hsep0 : ~ (gmin_lo - lam_hi == 0).
Hypothesis Hc0 : ~ (c + 1 == 0).

(* improvement margin of the certificate *)
Definition margin : Q := c - (s_hi + lam_hi) / (gmin_lo - lam_hi).

(* The exact identity: the push tolerance is the margin scaled by the
   separation over (c + 1). This converts "how far lam_hi may shift before the
   certificate dies" into the margin times a per-row scale. *)
Lemma margin_push_identity :
  margin * (gmin_lo - lam_hi) / (c + 1) == kill_push c s_hi gmin_lo lam_hi.
Proof.
  unfold margin, kill_push.
  field.
  split; assumption.
Qed.

Lemma kill_eq_margin_times_scale :
  kill_push c s_hi gmin_lo lam_hi == margin * sepq gmin_lo lam_hi / (c + 1).
Proof.
  unfold kill_push, margin, sepq.
  field.
  split; assumption.
Qed.

(* positivity transfer: with c + 1 > 0 and a positive separation, the certificate
   is alive (margin > 0) exactly when the push tolerance is positive *)
Lemma kill_pos_iff_margin_pos :
  0 < c + 1 -> gmin_lo - lam_hi > 0 ->
  (0 < kill_push c s_hi gmin_lo lam_hi <-> 0 < margin).
Proof.
  intros Hc Hsep.
  rewrite kill_eq_margin_times_scale.
  unfold sepq.
  assert (Hinvpos : 0 < / (c + 1)) by (apply pos_inv_pos; lra).
  assert (Hzinv : 0 <= / (c + 1)) by lra.
  assert (Hzs : 0 <= gmin_lo - lam_hi) by lra.
  assert (Q0b : 0 * / (c + 1) == 0) by lra.
  unfold Qdiv.
  split.
  - intros Hpos.
    destruct (Qlt_le_dec 0 margin) as [Hp | Hn].
    + exact Hp.
    + exfalso.
      assert (Hle1 : margin * (gmin_lo - lam_hi) <= 0 * (gmin_lo - lam_hi))
        by exact (Qmult_le_compat_r margin 0 (gmin_lo - lam_hi) Hn Hzs).
      assert (Q0 : 0 * (gmin_lo - lam_hi) == 0) by lra.
      rewrite Q0 in Hle1.
      assert (Hle2 : margin * (gmin_lo - lam_hi) * / (c + 1) <= 0 * / (c + 1))
        by exact (Qmult_le_compat_r (margin * (gmin_lo - lam_hi)) 0 (/ (c + 1))
                    Hle1 Hzinv).
      rewrite Q0b in Hle2.
      lra.
  - intros Hm.
    assert (Hlt1 : 0 * (gmin_lo - lam_hi) < margin * (gmin_lo - lam_hi))
      by exact (Qmult_lt_compat_r 0 margin (gmin_lo - lam_hi) Hsep Hm).
    assert (Q0 : 0 * (gmin_lo - lam_hi) == 0) by lra.
    rewrite Q0 in Hlt1.
    assert (Hlt2 : 0 * / (c + 1) < margin * (gmin_lo - lam_hi) * / (c + 1))
      by exact (Qmult_lt_compat_r 0 (margin * (gmin_lo - lam_hi)) (/ (c + 1))
                  Hinvpos Hlt1).
    rewrite Q0b in Hlt2.
    lra.
Qed.

End B15Algebra.

(* ---------------------------------------------------------------- threshold face *)

(* decision soundness: the boolean criterion (band within theta * separation)
   implies the fragility test rho <= theta *)
Lemma rho_le_sound : forall lam_lo lam_hi gmin_lo theta,
  0 < gmin_lo - lam_hi ->
  rho_le_bool lam_lo lam_hi gmin_lo theta = true ->
  rho lam_lo lam_hi gmin_lo <= theta.
Proof.
  intros a b g t Hsep Hb.
  unfold rho_le_bool in Hb.
  apply Qle_bool_iff in Hb.
  unfold rho.
  apply div_le_mul.
  - lra.
  - exact Hb.
Qed.

(* completeness: on a positive separation the boolean criterion decides the
   fragility test exactly *)
Lemma rho_le_complete : forall lam_lo lam_hi gmin_lo theta,
  0 < gmin_lo - lam_hi ->
  rho lam_lo lam_hi gmin_lo <= theta <-> lam_hi - lam_lo <= theta * (gmin_lo - lam_hi).
Proof.
  intros a b g t Hsep.
  unfold rho.
  apply div_le_mul.
  lra.
Qed.

(* monotonicity of the criterion in the threshold 参数面 *)
Lemma rho_le_mono_theta : forall lam_lo lam_hi gmin_lo t1 t2,
  0 < gmin_lo - lam_hi ->
  rho lam_lo lam_hi gmin_lo <= t1 -> t1 <= t2 ->
  rho lam_lo lam_hi gmin_lo <= t2.
Proof.
  intros a b g t1 t2 Hsep H1 H2.
  assert (Hs : 0 < g - b) by lra.
  apply (proj1 (rho_le_complete a b g t1 Hs)) in H1.
  apply (proj2 (rho_le_complete a b g t2 Hs)).
  assert (Hz : 0 <= g - b) by lra.
  assert (Hmid : t1 * (g - b) <= t2 * (g - b))
    by exact (Qmult_le_compat_r t1 t2 (g - b) H2 Hz).
  exact (qle_trans_m _ _ _ H1 Hmid).
Qed.

(* ---------------------------------------------------------------- corridor face *)

(* algebraic shape of the corridor supply face *)
Lemma s_star_alt : forall mu tau m,
  ~ (m == 0) -> s_star mu tau m == tau * mu / m - tau.
Proof.
  intros mu tau m Hm.
  unfold s_star.
  field.
  exact Hm.
Qed.

Lemma s_star_pos : forall mu tau m,
  0 < m -> 0 < tau -> 0 < mu - m -> 0 < s_star mu tau m.
Proof.
  unfold s_star.
  intros mu tau m Hm Ht Hmu.
  unfold Qdiv.
  assert (Hlt1 : 0 * (mu - m) < tau * (mu - m))
    by exact (Qmult_lt_compat_r 0 tau (mu - m) Hmu Ht).
  assert (Q0 : 0 * (mu - m) == 0) by lra.
  rewrite Q0 in Hlt1.
  assert (Hinv : 0 < / m) by (apply pos_inv_pos; exact Hm).
  assert (Hlt2 : 0 * / m < tau * (mu - m) * / m)
    by exact (Qmult_lt_compat_r 0 (tau * (mu - m)) (/ m) Hinv Hlt1).
  assert (Q0b : 0 * / m == 0) by lra.
  rewrite Q0b in Hlt2.
  exact Hlt2.
Qed.

Lemma s_star_anti_mono : forall mu tau m1 m2,
  0 < tau -> 0 < m1 -> m1 < m2 -> m2 < mu ->
  s_star mu tau m2 < s_star mu tau m1.
Proof.
  intros mu tau m1 m2 Ht H1 H2 H3.
  assert (Hmu : 0 < mu) by lra.
  assert (Hm2p : 0 < m2) by lra.
  assert (Hm2ne : ~ (m2 == 0)) by lra.
  assert (Hm1ne : ~ (m1 == 0)) by lra.
  assert (Hinv1p : 0 < / m1) by (apply pos_inv_pos; exact H1).
  assert (Hinv2p : 0 < / m2) by (apply pos_inv_pos; exact Hm2p).
  assert (HC : 0 < tau * mu)
    by exact (Qmult_lt_0_compat tau mu Ht Hmu).
  (* /m2 < /m1 *)
  assert (Hinv : / m2 < / m1) by (apply inv_anti_mono; [ lra | lra ]).
  (* scale by tau * mu > 0 *)
  assert (Hcore0 : / m2 * (tau * mu) < / m1 * (tau * mu))
    by exact (Qmult_lt_compat_r (/ m2) (/ m1) (tau * mu) HC Hinv).
  rewrite (Qmult_comm (/ m2)) in Hcore0.
  rewrite (Qmult_comm (/ m1)) in Hcore0.
  assert (Hr : - tau <= - tau) by lra.
  (* rewrite both corridor faces into the closed mu/m form *)
  rewrite (s_star_alt mu tau m2 Hm2ne).
  rewrite (s_star_alt mu tau m1 Hm1ne).
  exact (Qplus_lt_le_compat (tau * mu * / m2) (tau * mu * / m1)
           (- tau) (- tau) Hcore0 Hr).
Qed.

(* ---------------------------------------------------------------- nat face *)

Lemma q_of_nat_nonneg : forall n : nat, 0 <= q_of_nat n.
Proof.
  intros n.
  unfold q_of_nat, Qle.
  cbn [Qnum Qden].
  lia.
Qed.

Lemma q_of_nat_pos_max : forall b : nat, 0 < q_of_nat (Nat.max 1 b).
Proof.
  intros b.
  unfold q_of_nat, Qlt.
  cbn [Qnum Qden].
  lia.
Qed.

Lemma win_density_nonneg : forall e b : nat, 0 <= win_density e b.
Proof.
  intros e b.
  unfold win_density, Qdiv.
  assert (Hnum : 0 <= q_of_nat e) by apply q_of_nat_nonneg.
  assert (Hden : 0 < / q_of_nat (Nat.max 1 b))
    by (apply pos_inv_pos; apply q_of_nat_pos_max).
  assert (Hzden : 0 <= / q_of_nat (Nat.max 1 b)) by lra.
  destruct (Qlt_le_dec (q_of_nat e * / q_of_nat (Nat.max 1 b)) 0) as [Hn | Hp].
  - exfalso.
    assert (Hle : 0 * / q_of_nat (Nat.max 1 b)
                  <= q_of_nat e * / q_of_nat (Nat.max 1 b))
      by exact (Qmult_le_compat_r 0 (q_of_nat e)
                  (/ q_of_nat (Nat.max 1 b)) Hnum Hzden).
    assert (Q0c : 0 * / q_of_nat (Nat.max 1 b) == 0) by lra.
    rewrite Q0c in Hle.
    lra.
  - exact Hp.
Qed.

(* ---------------------------------------------------------------- print assumptions *)

Print Assumptions margin_push_identity.
Print Assumptions kill_eq_margin_times_scale.
Print Assumptions kill_pos_iff_margin_pos.
Print Assumptions rho_le_sound.
Print Assumptions rho_le_complete.
Print Assumptions rho_le_mono_theta.
Print Assumptions s_star_alt.
Print Assumptions s_star_pos.
Print Assumptions s_star_anti_mono.
Print Assumptions q_of_nat_nonneg.
Print Assumptions win_density_nonneg.
