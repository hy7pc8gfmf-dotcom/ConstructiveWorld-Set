(* ========================================================================= *)
(* Mission:        The square-decay nail for the BBP tail layer in pure Q.   *)
(*                 The window weight c(k) = 4/(8k+1) - 2/(8k+4)             *)
(*                 - 1/(8k+5) - 1/(8k+6) stays below 121/(512*k*k) on the   *)
(*                 whole positive range (T3_1); the truncated tail          *)
(*                 eps_trunc(n, L) = sum of c(n+l)/16^l for l = 1..L is     *)
(*                 bounded by 121/(7680*n*n) once n >= 152 (T3_2); the      *)
(*                 remainder of the true tail past L is bounded by the      *)
(*                 first dropped term times 16/15 (T3_3, with the constant  *)
(*                 companion T3_3_bd); and the N-truncated sum of           *)
(*                 eps_bd(n) = 121/(7680*n*n) is bounded by 121/7680 * 5/3  *)
(*                 (T3_4) through the elementary telescoping route:         *)
(*                 1/n^2 <= 1/(n*(n-1)) from n = 6 onward, with the split   *)
(*                 constant 5989/3600 = 1 + 1/4 + 1/9 + 1/16 + 1/25 + 1/5.  *)
(* Dependencies:   C0_SetOrderQ; pn0_carrier_toolbox (the QleS/QeqS/QltS    *)
(*                 carrier bridges); pn3_atan_series (natQ toolkit, the     *)
(*                 Set-face intro-elim bridges, qle_mul_cancel_r,           *)
(*                 qle_mult_l_le, qlt_neq0, qpow_nat_mul); pn3_bbp_formula  *)
(*                 (the geometric chain q16, g16, g16_bound, q16_inv_pos,   *)
(*                 reused here by direct registration); Stdlib Bool,        *)
(*                 PeanoNat, Arith, NArith, ZArith, QArith, Lia.            *)
(* References:     Bailey-Borwein-Plouffe, Math. Comp. 66 (1997) 903-913    *)
(*                 (the base-16 spigot series for pi); Section G registers  *)
(*                 the three-way cross-check of the decay constant.         *)
(* Constructivity: Zero assumption imports; every statement face is Set-carried         *)
(*                 (QleS/QeqS/QltS over Q); explicit nat premises are pure  *)
(*                 mathematical implications.  Closures are by lia, ring    *)
(*                 and vm_compute on small indices only; no classical or    *)
(*                 axiomatic machinery is imported anywhere.  All proofs    *)
(*                 end in Defined.                                         *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes          *)
(*                 -Q <sandbox root> "" pn_tail_decay.v                     *)
(* ========================================================================= *)

Require Import C0_SetOrderQ pn0_carrier_toolbox pn3_atan_series pn3_bbp_formula pn_w3_alpha.
From Stdlib Require Import Bool PeanoNat Arith NArith ZArith QArith Lia.
Open Scope Q_scope.

(* ---------------------------------------------------------------- *)
(* Section B.  The BBP window weight c and its monotonicity           *)
(* ---------------------------------------------------------------- *)

Definition c (k : nat) : Q :=
  (4 / natQ (8*k+1) - 2 / natQ (8*k+4) - 1 / natQ (8*k+5) - 1 / natQ (8*k+6))%Q.

Lemma c_pos : forall k : nat, (1 <= k)%nat -> QltS 0 (c k).
Proof.
  intros k Hk.
  assert (H1 : (1 <= 8*k+1)%nat) by lia.
  assert (H2 : (1 <= 8*k+4)%nat) by lia.
  assert (H3 : (1 <= 8*k+5)%nat) by lia.
  assert (H4 : (1 <= 8*k+6)%nat) by lia.
  (* split the leading term at 8k+4: c k = D1 + B1 with D1 > 0 and B1 >= 0 *)
  assert (E0 : c k == (4 / natQ (8*k+1) - 4 / natQ (8*k+4))
                      + (2 / natQ (8*k+4) - 1 / natQ (8*k+5) - 1 / natQ (8*k+6))).
  { unfold c, Qdiv. ring. }
  assert (E4n : natQ 4 == 4) by (vm_compute; reflexivity).
  assert (E1n : natQ 1 == 1) by (vm_compute; reflexivity).
  assert (HD1 : QltS 0 (4 / natQ (8*k+1) - 4 / natQ (8*k+4))).
  { apply tld_qlt_sub.
    apply (tld_frac_lt 4 (8*k+4) 4 (8*k+1)); [exact H2 | exact H1 | lia]. }
  assert (Hu3 : QleS (1 / natQ (8*k+5)) (1 / natQ (8*k+4)))
    by (apply (tld_frac_le 1 (8*k+5) 1 (8*k+4)); [exact H3 | exact H2 | lia]).
  assert (Hu4 : QleS (1 / natQ (8*k+6)) (1 / natQ (8*k+4)))
    by (apply (tld_frac_le 1 (8*k+6) 1 (8*k+4)); [exact H4 | exact H2 | lia]).
  assert (HB1 : QleS 0 (2 / natQ (8*k+4) - 1 / natQ (8*k+5) - 1 / natQ (8*k+6))).
  { assert (Hx : QleS 0 (1 / natQ (8*k+4) - 1 / natQ (8*k+5)))
      by (apply tld_le_sub0; exact Hu3).
    assert (Hy : QleS 0 (1 / natQ (8*k+4) - 1 / natQ (8*k+6)))
      by (apply tld_le_sub0; exact Hu4).
    assert (ET : QeqS ((1 * Qinv (natQ (8*k+4)) - 1 * Qinv (natQ (8*k+5)))
                       + (1 * Qinv (natQ (8*k+4)) - 1 * Qinv (natQ (8*k+6))))
                      (2 * Qinv (natQ (8*k+4)) - 1 * Qinv (natQ (8*k+5))
                       - 1 * Qinv (natQ (8*k+6)))).
    { apply qeqS_intro. ring. }
    apply (qleS_transS 0
             ((1 / natQ (8*k+4) - 1 / natQ (8*k+5))
              + (1 / natQ (8*k+4) - 1 / natQ (8*k+6)))
             (2 / natQ (8*k+4) - 1 / natQ (8*k+5) - 1 / natQ (8*k+6))).
    - apply qleS_intro.
      exact (Qplus_le_compat 0 _ 0 _ (qleS_imp _ _ Hx) (qleS_imp _ _ Hy)).
    - apply qleS_intro. unfold Qdiv.
      rewrite (qeqS_imp _ _ ET). apply Qle_refl. }
  apply (tld_qlt_eq_trans 0
           ((4 / natQ (8*k+1) - 4 / natQ (8*k+4))
            + (2 / natQ (8*k+4) - 1 / natQ (8*k+5) - 1 / natQ (8*k+6)))
           (c k)).
  - exact (qeqS_sym _ _ (qeqS_intro _ _ E0)).
  - exact (tld_qlt_add_le 0
             (2 / natQ (8*k+4) - 1 / natQ (8*k+5) - 1 / natQ (8*k+6))
             (4 / natQ (8*k+1) - 4 / natQ (8*k+4)) HD1 HB1).
Defined.

Lemma c_anti : forall k : nat, (1 <= k)%nat -> QleS (c (S k)) (c k).
Proof.
  intros k Hk.
  assert (H1 : (1 <= 8*k+1)%nat) by lia.
  assert (H2 : (1 <= 8*k+4)%nat) by lia.
  assert (H3 : (1 <= 8*k+5)%nat) by lia.
  assert (H4 : (1 <= 8*k+6)%nat) by lia.
  (* the step difference c k - c (S k) as four paired differences *)
  assert (E0 : c k - c (S k) ==
    (4 / natQ (8*k+1) - 4 / natQ ((8*k+1) + 8))
    - (2 / natQ (8*k+4) - 2 / natQ ((8*k+4) + 8))
    - (1 / natQ (8*k+5) - 1 / natQ ((8*k+5) + 8))
    - (1 / natQ (8*k+6) - 1 / natQ ((8*k+6) + 8))).
  { unfold c, Qdiv. replace (8 * S k + 1)%nat with ((8*k+1) + 8)%nat by lia.
    replace (8 * S k + 4)%nat with ((8*k+4) + 8)%nat by lia.
    replace (8 * S k + 5)%nat with ((8*k+5) + 8)%nat by lia.
    replace (8 * S k + 6)%nat with ((8*k+6) + 8)%nat by lia.
    ring. }
  apply tld_le_add. apply qleS_intro. rewrite E0.
  (* each paired difference becomes natQ 8 over the cross product *)
  assert (E1 : (4 / natQ (8*k+1) - 4 / natQ ((8*k+1) + 8))
               == 4 * (natQ 8 / natQ ((8*k+1) * ((8*k+1) + 8)))).
  { pose proof (qeqS_imp _ _ (tld_inv_diff (8*k+1) 8 H1)) as Hd.
    rewrite <- Hd. unfold Qdiv. ring. }
  assert (E2 : (2 / natQ (8*k+4) - 2 / natQ ((8*k+4) + 8))
               == 2 * (natQ 8 / natQ ((8*k+4) * ((8*k+4) + 8)))).
  { pose proof (qeqS_imp _ _ (tld_inv_diff (8*k+4) 8 H2)) as Hd.
    rewrite <- Hd. unfold Qdiv. ring. }
  assert (E3 : (1 / natQ (8*k+5) - 1 / natQ ((8*k+5) + 8))
               == natQ 8 / natQ ((8*k+5) * ((8*k+5) + 8)))
    by exact (qeqS_imp _ _ (tld_inv_diff (8*k+5) 8 H3)).
  assert (E4 : (1 / natQ (8*k+6) - 1 / natQ ((8*k+6) + 8))
               == natQ 8 / natQ ((8*k+6) * ((8*k+6) + 8)))
    by exact (qeqS_imp _ _ (tld_inv_diff (8*k+6) 8 H4)).
  rewrite E1, E2, E3, E4.
  (* the three smaller cross products are dominated by the first *)
  assert (Hw2 : QleS (natQ 8 / natQ ((8*k+4) * ((8*k+4) + 8)))
                      (natQ 8 / natQ ((8*k+1) * ((8*k+1) + 8))))
    by (apply tld_frac_le; lia).
  assert (Hw3 : QleS (natQ 8 / natQ ((8*k+5) * ((8*k+5) + 8)))
                      (natQ 8 / natQ ((8*k+1) * ((8*k+1) + 8))))
    by (apply tld_frac_le; lia).
  assert (Hw4 : QleS (natQ 8 / natQ ((8*k+6) * ((8*k+6) + 8)))
                      (natQ 8 / natQ ((8*k+1) * ((8*k+1) + 8))))
    by (apply tld_frac_le; lia).
  assert (Er : (4 * (natQ 8 / natQ ((8*k+1) * ((8*k+1) + 8)))
                - 2 * (natQ 8 / natQ ((8*k+4) * ((8*k+4) + 8)))
                - (natQ 8 / natQ ((8*k+5) * ((8*k+5) + 8)))
                - (natQ 8 / natQ ((8*k+6) * ((8*k+6) + 8))))
               ==
               (2 * (natQ 8 / natQ ((8*k+1) * ((8*k+1) + 8)))
                 - 2 * (natQ 8 / natQ ((8*k+4) * ((8*k+4) + 8))))
               + (natQ 8 / natQ ((8*k+1) * ((8*k+1) + 8))
                  - natQ 8 / natQ ((8*k+5) * ((8*k+5) + 8)))
               + (natQ 8 / natQ ((8*k+1) * ((8*k+1) + 8))
                  - natQ 8 / natQ ((8*k+6) * ((8*k+6) + 8))))
    by (unfold Qdiv; ring).
  rewrite Er.
  assert (G2s : (0 <= 2 * (natQ 8 / natQ ((8*k+1) * ((8*k+1) + 8)))
                    - 2 * (natQ 8 / natQ ((8*k+4) * ((8*k+4) + 8))))%Q).
  { assert (Esc : (2 * (natQ 8 / natQ ((8*k+1) * ((8*k+1) + 8)))
                   - 2 * (natQ 8 / natQ ((8*k+4) * ((8*k+4) + 8))))
                  == 2 * (natQ 8 / natQ ((8*k+1) * ((8*k+1) + 8))
                          - natQ 8 / natQ ((8*k+4) * ((8*k+4) + 8))))
    by (unfold Qdiv; ring).
    rewrite Esc. apply Qmult_le_0_compat.
    - unfold Qle. simpl. lia.
    - exact (qleS_imp _ _ (tld_le_sub0 _ _ Hw2)). }
  pose proof (qleS_imp _ _ (tld_le_sub0 _ _ Hw3)) as G3.
  pose proof (qleS_imp _ _ (tld_le_sub0 _ _ Hw4)) as G4.
  exact (Qplus_le_compat _ _ _ _
           (Qplus_le_compat _ _ _ _ G2s G3) G4).
Defined.

Lemma c_anti_le_add : forall a d : nat, (1 <= a)%nat -> QleS (c (a + d)) (c a).
Proof.
  intros a d Ha. induction d as [|d IH].
  - replace (a + 0)%nat with a by lia. apply qleS_intro. apply Qle_refl.
  - replace (a + S d)%nat with (S (a + d))%nat by lia.
    apply (qleS_transS _ (c (a + d))).
    + apply c_anti. lia.
    + exact IH.
Defined.

Lemma c_anti_le : forall a b : nat, (1 <= a)%nat -> (a <= b)%nat ->
  QleS (c b) (c a).
Proof.
  intros a b Ha Hab.
  replace b with (a + (b - a))%nat by lia.
  apply (c_anti_le_add a (b - a)). exact Ha.
Defined.

(* ---------------------------------------------------------------- *)
(* Section C.  The closed form of c and the tail-term bound T3_1      *)
(*                                                                     *)
(* The numerator and denominator are pinned here in the unreduced       *)
(* multiple-of-eight form: the product of the four linear factors over  *)
(* 960k^2 + 1208k + 376; dividing both by eight recovers the tighter    *)
(* (120k^2 + 151k + 47) / (512k^4 + 1024k^3 + 712k^2 + 194k + 15).     *)
(* ---------------------------------------------------------------- *)

Lemma tld_c_num : forall k : nat, (1 <= k)%nat ->
  QeqS (c k * natQ ((8*k+1)*(8*k+4)*(8*k+5)*(8*k+6)))
       (natQ (960*k*k + 1208*k + 376)).
Proof.
  intros k Hk.
  assert (H1 : (1 <= 8*k+1)%nat) by lia.
  assert (H2 : (1 <= 8*k+4)%nat) by lia.
  assert (H3 : (1 <= 8*k+5)%nat) by lia.
  assert (H4 : (1 <= 8*k+6)%nat) by lia.
  apply qeqS_intro. unfold c, Qdiv.
  rewrite (qeqS_imp _ _ (tld_natq_mul ((8*k+1)*(8*k+4)*(8*k+5)) (8*k+6))).
  rewrite (qeqS_imp _ _ (tld_natq_mul ((8*k+1)*(8*k+4)) (8*k+5))).
  rewrite (qeqS_imp _ _ (tld_natq_mul (8*k+1) (8*k+4))).
  (* regroup each term as inverse-times-its-own-factor times the rest *)
  assert (Ez :
    (4 * Qinv (natQ (8*k+1)) - 2 * Qinv (natQ (8*k+4))
     - 1 * Qinv (natQ (8*k+5)) - 1 * Qinv (natQ (8*k+6)))
    * (((natQ (8*k+1) * natQ (8*k+4)) * natQ (8*k+5)) * natQ (8*k+6))
    ==
    (Qinv (natQ (8*k+1)) * natQ (8*k+1))
      * (4 * ((natQ (8*k+4) * natQ (8*k+5)) * natQ (8*k+6)))
    - (Qinv (natQ (8*k+4)) * natQ (8*k+4))
      * (2 * ((natQ (8*k+1) * natQ (8*k+5)) * natQ (8*k+6)))
    - (Qinv (natQ (8*k+5)) * natQ (8*k+5))
      * ((natQ (8*k+1) * natQ (8*k+4)) * natQ (8*k+6))
    - (Qinv (natQ (8*k+6)) * natQ (8*k+6))
      * ((natQ (8*k+1) * natQ (8*k+4)) * natQ (8*k+5)))
    by ring.
  rewrite Ez.
  rewrite (qeqS_imp _ _ (tld_inv_cancel_lS (8*k+1) H1)).
  rewrite (qeqS_imp _ _ (tld_inv_cancel_lS (8*k+4) H2)).
  rewrite (qeqS_imp _ _ (tld_inv_cancel_lS (8*k+5) H3)).
  rewrite (qeqS_imp _ _ (tld_inv_cancel_lS (8*k+6) H4)).
  repeat rewrite Qmult_1_l.
  (* collect each remaining product into natQ of one nat product *)
  rewrite <- (qeqS_imp _ _ (tld_natq_mul (8*k+4) (8*k+5))).
  rewrite <- (qeqS_imp _ _ (tld_natq_mul ((8*k+4)*(8*k+5)) (8*k+6))).
  rewrite <- (qeqS_imp _ _ (tld_natq_mul (8*k+1) (8*k+5))).
  rewrite <- (qeqS_imp _ _ (tld_natq_mul ((8*k+1)*(8*k+5)) (8*k+6))).
  rewrite <- (qeqS_imp _ _ (tld_natq_mul (8*k+1) (8*k+4))).
  rewrite <- (qeqS_imp _ _ (tld_natq_mul ((8*k+1)*(8*k+4)) (8*k+6))).
  rewrite <- (qeqS_imp _ _ (tld_natq_mul ((8*k+1)*(8*k+4)) (8*k+5))).
  (* collected nat forms of the four three-factor products, with the      *)
  (* k-power factors paren-pinned so each later split instance matches    *)
  assert (Ep2 : ((8*k+4)*(8*k+5)*(8*k+6)
                 = 512*(k*k*k) + 960*(k*k) + 592*k + 120)%nat) by ring.
  assert (Ep3 : ((8*k+1)*(8*k+5)*(8*k+6)
                 = 512*(k*k*k) + 768*(k*k) + 328*k + 30)%nat) by ring.
  assert (Ep4 : ((8*k+1)*(8*k+4)*(8*k+6)
                 = 512*(k*k*k) + 704*(k*k) + 272*k + 24)%nat) by ring.
  assert (Ep5 : ((8*k+1)*(8*k+4)*(8*k+5)
                 = 512*(k*k*k) + 640*(k*k) + 232*k + 20)%nat) by ring.
  rewrite Ep2, Ep3, Ep4, Ep5.
  (* scalar folding: 4*... and 2*... back into single natQ arguments *)
  assert (E4n : natQ 4 == 4) by (vm_compute; reflexivity).
  assert (E2n : natQ 2 == 2) by (vm_compute; reflexivity).
  rewrite <- E4n, <- E2n.
  rewrite <- (qeqS_imp _ _
                (tld_natq_mul 4 (512*(k*k*k) + 960*(k*k) + 592*k + 120))).
  rewrite <- (qeqS_imp _ _
                (tld_natq_mul 2 (512*(k*k*k) + 768*(k*k) + 328*k + 30))).
  assert (En2 : (4 * (512*(k*k*k) + 960*(k*k) + 592*k + 120)
                 = 2048*(k*k*k) + 3840*(k*k) + 2368*k + 480)%nat) by ring.
  assert (En3 : (2 * (512*(k*k*k) + 768*(k*k) + 328*k + 30)
                 = 1024*(k*k*k) + 1536*(k*k) + 656*k + 60)%nat) by ring.
  rewrite (qeqS_imp _ _ (tld_natq_congr _ _ En2)).
  rewrite (qeqS_imp _ _ (tld_natq_congr _ _ En3)).
  (* split every sum, then every monomial, down to scalar times a        *)
  (* k-power atom (left-associated split order)                          *)
  rewrite (qeqS_imp _ _
             (tld_natq_add (2048*(k*k*k) + 3840*(k*k) + 2368*k) 480)).
  rewrite (qeqS_imp _ _ (tld_natq_add (2048*(k*k*k) + 3840*(k*k)) (2368*k))).
  rewrite (qeqS_imp _ _ (tld_natq_add (2048*(k*k*k)) (3840*(k*k)))).
  rewrite (qeqS_imp _ _
             (tld_natq_add (1024*(k*k*k) + 1536*(k*k) + 656*k) 60)).
  rewrite (qeqS_imp _ _ (tld_natq_add (1024*(k*k*k) + 1536*(k*k)) (656*k))).
  rewrite (qeqS_imp _ _ (tld_natq_add (1024*(k*k*k)) (1536*(k*k)))).
  rewrite (qeqS_imp _ _
             (tld_natq_add (512*(k*k*k) + 704*(k*k) + 272*k) 24)).
  rewrite (qeqS_imp _ _ (tld_natq_add (512*(k*k*k) + 704*(k*k)) (272*k))).
  rewrite (qeqS_imp _ _ (tld_natq_add (512*(k*k*k)) (704*(k*k)))).
  rewrite (qeqS_imp _ _
             (tld_natq_add (512*(k*k*k) + 640*(k*k) + 232*k) 20)).
  rewrite (qeqS_imp _ _ (tld_natq_add (512*(k*k*k) + 640*(k*k)) (232*k))).
  rewrite (qeqS_imp _ _ (tld_natq_add (512*(k*k*k)) (640*(k*k)))).
  rewrite (qeqS_imp _ _ (tld_natq_mul 2048 (k*k*k))).
  rewrite (qeqS_imp _ _ (tld_natq_mul 1024 (k*k*k))).
  rewrite (qeqS_imp _ _ (tld_natq_mul 512 (k*k*k))).
  rewrite (qeqS_imp _ _ (tld_natq_mul 3840 (k*k))).
  rewrite (qeqS_imp _ _ (tld_natq_mul 1536 (k*k))).
  rewrite (qeqS_imp _ _ (tld_natq_mul 704 (k*k))).
  rewrite (qeqS_imp _ _ (tld_natq_mul 640 (k*k))).
  rewrite (qeqS_imp _ _ (tld_natq_mul 2368 k)).
  rewrite (qeqS_imp _ _ (tld_natq_mul 656 k)).
  rewrite (qeqS_imp _ _ (tld_natq_mul 272 k)).
  rewrite (qeqS_imp _ _ (tld_natq_mul 232 k)).
  assert (E2048 : natQ 2048 == 2048) by (vm_compute; reflexivity).
  assert (E3840 : natQ 3840 == 3840) by (vm_compute; reflexivity).
  assert (E2368 : natQ 2368 == 2368) by (vm_compute; reflexivity).
  assert (E480 : natQ 480 == 480) by (vm_compute; reflexivity).
  assert (E1024 : natQ 1024 == 1024) by (vm_compute; reflexivity).
  assert (E1536 : natQ 1536 == 1536) by (vm_compute; reflexivity).
  assert (E656 : natQ 656 == 656) by (vm_compute; reflexivity).
  assert (E60 : natQ 60 == 60) by (vm_compute; reflexivity).
  assert (E512 : natQ 512 == 512) by (vm_compute; reflexivity).
  assert (E704 : natQ 704 == 704) by (vm_compute; reflexivity).
  assert (E272 : natQ 272 == 272) by (vm_compute; reflexivity).
  assert (E24 : natQ 24 == 24) by (vm_compute; reflexivity).
  assert (E640 : natQ 640 == 640) by (vm_compute; reflexivity).
  assert (E232 : natQ 232 == 232) by (vm_compute; reflexivity).
  assert (E20 : natQ 20 == 20) by (vm_compute; reflexivity).
  rewrite E2048, E3840, E2368, E480, E1024, E1536, E656, E60.
  rewrite E512, E704, E272, E24, E640, E232, E20.
  (* the pinned right-hand side splits left-associated *)
  rewrite (qeqS_imp _ _ (tld_natq_add (960*k*k + 1208*k) 376)).
  rewrite (qeqS_imp _ _ (tld_natq_add (960*k*k) (1208*k))).
  rewrite (qeqS_imp _ _ (tld_natq_mul (960*k) k)).
  rewrite (qeqS_imp _ _ (tld_natq_mul 960 k)).
  rewrite (qeqS_imp _ _ (tld_natq_mul 1208 k)).
  assert (E960 : natQ 960 == 960) by (vm_compute; reflexivity).
  assert (E1208 : natQ 1208 == 1208) by (vm_compute; reflexivity).
  assert (E376 : natQ 376 == 376) by (vm_compute; reflexivity).
  rewrite E960, E1208, E376.
  rewrite (qeqS_imp _ _ (tld_natq_mul k k)).
  ring.
Defined.

Lemma tld_nat_pos_mul : forall a b : nat, (1 <= a)%nat -> (1 <= b)%nat ->
  (1 <= a * b)%nat.
Proof.
  intros a b Ha Hb.
  apply (Nat.le_trans 1 (1 * b) (a * b)).
  - rewrite Nat.mul_1_l. exact Hb.
  - apply (Nat.mul_le_mono_r 1 a b). exact Ha.
Defined.

Lemma tld_c_frac : forall k : nat, (1 <= k)%nat ->
  QeqS (c k) (natQ (960*k*k + 1208*k + 376)
              / natQ ((8*k+1)*(8*k+4)*(8*k+5)*(8*k+6))).
Proof.
  intros k Hk.
  assert (Hprod : (1 <= (8*k+1)*(8*k+4)*(8*k+5)*(8*k+6))%nat).
  { apply tld_nat_pos_mul.
    - apply tld_nat_pos_mul; lia.
    - lia. }
  apply (tld_eq_cancel_r _ _ (natQ ((8*k+1)*(8*k+4)*(8*k+5)*(8*k+6)))).
  - apply qltS_of_lt. exact (qltS_imp _ _ (natQ_pos _ Hprod)).
  - apply qeqS_intro. unfold Qdiv.
    assert (El : (natQ (960*k*k + 1208*k + 376)
                  * Qinv (natQ ((8*k+1)*(8*k+4)*(8*k+5)*(8*k+6))))
                 * natQ ((8*k+1)*(8*k+4)*(8*k+5)*(8*k+6))
                 == (Qinv (natQ ((8*k+1)*(8*k+4)*(8*k+5)*(8*k+6)))
                     * natQ ((8*k+1)*(8*k+4)*(8*k+5)*(8*k+6)))
                    * natQ (960*k*k + 1208*k + 376)) by ring.
    rewrite El.
    rewrite (qeqS_imp _ _ (tld_inv_cancel_lS
                             ((8*k+1)*(8*k+4)*(8*k+5)*(8*k+6)) Hprod)).
    rewrite Qmult_1_l.
    exact (qeqS_imp _ _ (tld_c_num k Hk)).
Defined.
