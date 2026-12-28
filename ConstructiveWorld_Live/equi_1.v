(* Mission. equi_1 module (Zeng-side pi-normality batch SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library; local modules: C0_SetOrderQ PArith Qpower.
   References. pi-norm reference packs, batch SETCI-RSI-MINT2-PI-ZENG;
     provenance: Zeng-side source pack folder for the same batch.
   Constructivity. scan-clean: admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Mission.        equi_1 (carries the T1 w2_geotail_qsum statement):        *)
(*                 the general-r Q-layer geometric series closed form and    *)
(*                 tail bound as a division-free self-contained leaf.        *)
(*                 Fills GAP-[PI-EQUI]-[4]: the three neighboring carriers   *)
(*                 are all special shapes (C1_03a_QpowToolbox zgeom_sum is   *)
(*                 Z-layer; pn3_bbp_formula bbp_S_tail is the S_j-only       *)
(*                 bound; pn5_orbit_bridge dwin_tail_le is the digit-window  *)
(*                 shape with the 17/15 constant). No general-r Q closed     *)
(*                 form existed in the tree.                                 *)
(*                 Naming note: the nominal draft name "equi-1" is not a     *)
(*                 legal Rocq identifier (coqc rejects dashes; registered   *)
(*                 in verify.md), so the compilable carrier is equi_1.v.     *)
(* Dependencies.   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Lia, Lqa) + C0_SetOrderQ (.vo read-only).         *)
(*                 No bbp, no orbit, no digit-stream dependency: this leaf   *)
(*                 is self-contained.                                        *)
(* References.     pn5_orbit_bridge.v:371-373 (dwin peano_rect fold shape),  *)
(*                 :478-490 (orbit_window_identity, 17/15 constant face);    *)
(*                 pn3_bbp_formula.v:334-343 (bbp_S_tail S_j-only bound);    *)
(*                 C1_03a_QpowToolbox.v:22-24 (zgeom_sum Z-layer carrier);   *)
(*                 topics.md section T1 statement draft (w2_geotail_qsum).   *)
(* Constructivity. admission-free and postulate-free, all proofs    *)
(*                 transparent (Defined); statements  *)
(*                 Set-carried via QeqS/QleS from C0_SetOrderQ; exact Q      *)
(*                 arithmetic only, zero float.                              *)
(* Honest anchor.  pi normality is unproven (the Bailey-Crandall problem  *)
(*                 remains open). This leaf is an arithmetic step toward     *)
(*                 that result and asserts nothing about the digits of pi.   *)
(*                 Strengthening over the T1 draft: because the closed form  *)
(*                 and the tail bound are stated cross-multiplied (no        *)
(*                 division), no r <> 1 premise is needed anywhere.          *)
(* Build.          coqc -Q <ConstructiveWorld_Live> "" equi_1.v              *)
(*                 (receipt: opam93/default/bin/coqc.exe, Rocq 9.3.0)        *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Lia Lqa.
Require Import C0_SetOrderQ.

Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* 1. Local conversion helpers (mirror of the C0_DigitStream goal_* ltacs:   *)
(*    this leaf depends on C0_SetOrderQ only, so the two needed ltacs and    *)
(*    the two assumption-extraction lemmas are restated here).               *)
(* ------------------------------------------------------------------------- *)

Ltac goal_QeqS_from H :=
  unfold QeqS;
  match goal with
  | |- BoolEq (Qeq_bool ?x ?y) true =>
      destruct (Qeq_bool x y) eqn:Eqg;
      [exact (booleq_refl true)
      | exfalso; apply Qeq_bool_iff in H; rewrite H in Eqg; discriminate Eqg]
  end.

Ltac goal_QleS_from H :=
  unfold QleS;
  match goal with
  | |- BoolEq (Qle_bool ?x ?y) true =>
      destruct (Qle_bool x y) eqn:Eqg;
      [exact (booleq_refl true)
      | exfalso; apply Qle_bool_iff in H; rewrite H in Eqg; discriminate Eqg]
  end.

Lemma qeqS_imp_Q : forall x y : Q, QeqS x y -> (x == y)%Q.
Proof. intros x y H. apply Qeq_bool_iff. destruct H. reflexivity. Defined.

Lemma qleS_imp_Q : forall x y : Q, QleS x y -> (x <= y)%Q.
Proof. intros x y H. apply Qle_bool_iff. destruct H. reflexivity. Defined.

(* ------------------------------------------------------------------------- *)
(* 2. The exponent successor leg: Qpow_N r (succ k) == Qpow_N r k * r        *)
(*    for every r (zero included), via Qpower_plus' whose premise sits on    *)
(*    the exponent sum and is always satisfiable here.                       *)
(* ------------------------------------------------------------------------- *)

Lemma Qpow_N_succ_Q : forall (r : Q) (k : N),
  (Qpow_N r (N.succ k) == Qpow_N r k * r)%Q.
Proof.
  intros r k. destruct k as [|p].
  - unfold Qpow_N. cbn [N.succ Z.of_N].
    rewrite Qpower_1_r, Qpower_0_r. lra.
  - unfold Qpow_N. cbn [N.succ Z.of_N].
    rewrite <- (Pos.add_1_r p).
    assert (Hz1 : Zpos (p + 1)%positive = (Zpos p + Zpos 1)%Z) by reflexivity.
    rewrite Hz1.
    assert (Hz : (Zpos p + Zpos 1 <> 0)%Z) by lia.
    rewrite (Qpower_plus' r (Zpos p) (Zpos 1%positive) Hz).
    rewrite (Qpower_1_r r).
    reflexivity.
Defined.

(* ------------------------------------------------------------------------- *)
(* 3. The geometric sum: qgeo_sum r M = sum_{j=0..M} r^j, folded on N like   *)
(*    dwin (pn5_orbit_bridge.v:371-373).                                     *)
(* ------------------------------------------------------------------------- *)

Definition qgeo_sum (r : Q) (M : N) : Q :=
  N.peano_rect (fun _ => Q) 1%Q
    (fun k acc => acc + Qpow_N r (N.succ k)) M.

Lemma qgeo_sum_succ_Q : forall (r : Q) (M : N),
  (qgeo_sum r (N.succ M) == qgeo_sum r M + Qpow_N r (N.succ M))%Q.
Proof.
  intros r M. unfold qgeo_sum. rewrite N.peano_rect_succ. reflexivity.
Defined.

Lemma qgeo_sum_succ : forall (r : Q) (M : N),
  QeqS (qgeo_sum r (N.succ M)) (qgeo_sum r M + Qpow_N r (N.succ M)).
Proof.
  intros r M.
  assert (Hq := qgeo_sum_succ_Q r M). goal_QeqS_from Hq.
Defined.

Lemma qgeo_sum_0 : forall r : Q, QeqS (qgeo_sum r 0%N) 1.
Proof.
  intro r. assert (Hq : (qgeo_sum r 0%N == 1)%Q) by reflexivity.
  goal_QeqS_from Hq.
Defined.

(* Closed form, cross-multiplied: (1 - r) * sum = 1 - r^(M+1) for all r.    *)
Lemma qgeo_sum_closed_Q : forall (M : N) (r : Q),
  ((1 - r) * qgeo_sum r M == 1 - Qpow_N r (N.succ M))%Q.
Proof.
  intros M r. induction M as [|M IH] using N.peano_rect.
  - assert (E1 : (qgeo_sum r 0%N == 1)%Q) by reflexivity.
    assert (E2 : (Qpow_N r (N.succ 0%N) == r)%Q).
    { unfold Qpow_N. cbn [N.succ Z.of_N]. rewrite Qpower_1_r. reflexivity. }
    nra.
  - pose proof (qgeo_sum_succ_Q r M) as Es1.
    pose proof (Qpow_N_succ_Q r (N.succ M)) as Es2.
    assert (Hd : ((1 - r) * qgeo_sum r (N.succ M)
                  == (1 - r) * qgeo_sum r M
                     + (1 - r) * Qpow_N r (N.succ M))%Q) by nra.
    assert (Hmt : ((1 - r) * Qpow_N r (N.succ M)
                   == Qpow_N r (N.succ M) - Qpow_N r (N.succ M) * r)%Q) by nra.
    nra.
Defined.

(* The equality leg of GAP-[PI-EQUI]-[4], QeqS-carried, premise-free.       *)
Theorem qgeo_closed_form : forall (r : Q) (M : N),
  QeqS ((1 - r) * qgeo_sum r M) (1 - Qpow_N r (N.succ M)).
Proof.
  intros r M. assert (Hq := qgeo_sum_closed_Q M r). goal_QeqS_from Hq.
Defined.

(* ------------------------------------------------------------------------- *)
(* 4. The geometric tail: qgeo_tail r M1 len = sum_{j=M1..M1+len-1} r^j.     *)
(* ------------------------------------------------------------------------- *)

Definition qgeo_tail (r : Q) (M1 len : N) : Q :=
  N.peano_rect (fun _ => Q) 0%Q
    (fun k acc => acc + Qpow_N r (M1 + k)%N) len.

Lemma qgeo_tail_succ_Q : forall (r : Q) (M1 len : N),
  (qgeo_tail r M1 (N.succ len) == qgeo_tail r M1 len + Qpow_N r (M1 + len)%N)%Q.
Proof.
  intros r M1 len. unfold qgeo_tail. rewrite N.peano_rect_succ. reflexivity.
Defined.

Lemma qgeo_tail_succ : forall (r : Q) (M1 len : N),
  QeqS (qgeo_tail r M1 (N.succ len))
       (qgeo_tail r M1 len + Qpow_N r (M1 + len)%N).
Proof.
  intros r M1 len.
  assert (Hq := qgeo_tail_succ_Q r M1 len). goal_QeqS_from Hq.
Defined.

(* Sharp telescoping, cross-multiplied: (1 - r) * tail = r^M1 - r^(M1+len). *)
Lemma qgeo_tail_closed_Q : forall (len M1 : N) (r : Q),
  ((1 - r) * qgeo_tail r M1 len
   == Qpow_N r M1 - Qpow_N r (M1 + len)%N)%Q.
Proof.
  intros len M1 r. induction len as [|len IH] using N.peano_rect.
  - assert (E1 : (qgeo_tail r M1 0%N == 0)%Q) by reflexivity.
    rewrite N.add_0_r. rewrite E1. lra.
  - rewrite N.add_succ_r.
    pose proof (qgeo_tail_succ_Q r M1 len) as Es1.
    pose proof (Qpow_N_succ_Q r (M1 + len)%N) as Es2.
    assert (Hd : ((1 - r) * qgeo_tail r M1 (N.succ len)
                  == (1 - r) * qgeo_tail r M1 len
                     + (1 - r) * Qpow_N r (M1 + len)%N)%Q) by nra.
    assert (Hmt : ((1 - r) * Qpow_N r (M1 + len)%N
                   == Qpow_N r (M1 + len)%N - Qpow_N r (M1 + len)%N * r)%Q) by nra.
    nra.
Defined.

(* The inequality leg: (1 - r) * tail <= r^M1, division-free.               *)
Theorem qgeo_tail_bound : forall (r : Q) (M1 len : N), QleS 0%Q r ->
  QleS ((1 - r) * qgeo_tail r M1 len) (Qpow_N r M1).
Proof.
  intros r M1 len H0.
  assert (He := qgeo_tail_closed_Q len M1 r).
  pose proof (Qpow_N_nonneg r (M1 + len)%N H0) as Pn.
  assert (Hw : (0 <= Qpow_N r (M1 + len)%N)%Q) by (exact (qleS_imp_Q _ _ Pn)).
  assert (Hb : ((1 - r) * qgeo_tail r M1 len <= Qpow_N r M1)%Q) by lra.
  goal_QleS_from Hb.
Defined.

(* ------------------------------------------------------------------------- *)
(* 5. The r = 1/16 tail bounds (qgeo_tail_bite_16_sharp, qgeo_bite_16):      *)
(*    tail <= 16^(-M1) * 16/15 (sharp), with the 17/15 form matching the    *)
(*    orbit_window_identity constant (pn5_orbit_bridge.v:478-490).          *)
(* ------------------------------------------------------------------------- *)

Theorem qgeo_tail_bite_16_sharp : forall (M1 len : N),
  QleS (qgeo_tail (1#16) M1 len) (Qpow_N (1#16) M1 * (16#15)).
Proof.
  intros M1 len.
  assert (Hle0 : QleS 0%Q (1#16))
    by (unfold QleS; vm_compute; exact (booleq_refl true)).
  pose proof (qgeo_tail_bound (1#16) M1 len Hle0) as Hb.
  assert (He : ((1 - (1#16)) * qgeo_tail (1#16) M1 len <= Qpow_N (1#16) M1)%Q)
    by (exact (qleS_imp_Q _ _ Hb)).
  assert (Hs : (qgeo_tail (1#16) M1 len <= Qpow_N (1#16) M1 * (16#15))%Q) by lra.
  goal_QleS_from Hs.
Defined.

Theorem qgeo_bite_16 : forall (M1 len : N),
  QleS (qgeo_tail (1#16) M1 len) (Qpow_N (1#16) M1 * (17#15)).
Proof.
  intros M1 len.
  assert (Hle0 : QleS 0%Q (1#16))
    by (unfold QleS; vm_compute; exact (booleq_refl true)).
  pose proof (qgeo_tail_bite_16_sharp M1 len) as Hs.
  pose proof (Qpow_N_nonneg (1#16) M1 Hle0) as Pn.
  assert (Hsp : (qgeo_tail (1#16) M1 len <= Qpow_N (1#16) M1 * (16#15))%Q)
    by (exact (qleS_imp_Q _ _ Hs)).
  assert (Hp0 : (0 <= Qpow_N (1#16) M1)%Q) by (exact (qleS_imp_Q _ _ Pn)).
  assert (Hf : (qgeo_tail (1#16) M1 len <= Qpow_N (1#16) M1 * (17#15))%Q) by lra.
  goal_QleS_from Hf.
Defined.

(* Numeric example face, exact Q, zero float: the three tail terms          *)
(* r^1 + r^2 + r^3 at r = 1/16 sum to 273/4096, under the 17/15 constant.   *)
Example qgeo_tail_bite16_eval : QeqS (qgeo_tail (1#16) 1%N 3%N) (273#4096).
Proof. vm_compute. exact (booleq_refl true). Defined.

Example qgeo_tail_bite16_bound_eval : QleS (qgeo_tail (1#16) 1%N 3%N) (17#15).
Proof. vm_compute. exact (booleq_refl true). Defined.

(* ------------------------------------------------------------------------- *)
(* 6. Assumption probes: expected machine line on every item is              *)
(*    "Closed under the global context".                                     *)
(* ------------------------------------------------------------------------- *)

Print Assumptions qgeo_sum_succ.
Print Assumptions qgeo_sum_0.
Print Assumptions qgeo_closed_form.
Print Assumptions qgeo_tail_succ.
Print Assumptions qgeo_tail_bound.
Print Assumptions qgeo_tail_bite_16_sharp.
Print Assumptions qgeo_bite_16.
Print Assumptions qgeo_tail_bite16_eval.
Print Assumptions qgeo_tail_bite16_bound_eval.
