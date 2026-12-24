(* Mission.  Prove positivity of the Wallis bracket lower endpoint tlR_w_lo.
   Dependencies.  Stdlib (QArith, Qround, Qfield, ZArith, Lia, Lqa),
     cwb_cp89_lnkit, tlS_r3_wallis_def, tlS_r3_wallis_w, tlS_r3_wallis_wpins,
     and tlS_r3_wallis_wfaces.
   References.  J. Wallis (1656), Arithmetica Infinitorum; H. Robbins (1955),
     A remark on Stirling's formula, Amer. Math. Monthly 62(1):26-29.
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc -native-compiler no -q -Q . "" tlS_r3_wallis_wpos.v
     (Rocq 9.3.0), checked with coqchk -bytecode-compiler yes -o, in
     topological dependency order. *)
From Stdlib Require Import QArith.QArith QArith.Qround.
From Stdlib Require Import QArith.Qfield.
From Stdlib Require Import ZArith.
From Stdlib Require Import Lia Lqa.

Require Import cwb_cp89_lnkit.
Require Import tlS_r3_wallis_def.
Require Import tlS_r3_wallis_w.
Require Import tlS_r3_wallis_wpins.
Require Import tlS_r3_wallis_wfaces.

Open Scope Q_scope.

Lemma tlR_w_pos : QltT 0 tlR_w_lo.
Proof.
  apply qlt_imp_qltT. unfold tlR_w_lo, tlS_lb.
  assert (Hx : (1 < tlR_wallis 40)%Q) by (apply qltT_imp_lt, tlR_wallis_one_lt).
  assert (Ht : (0 < tlS_at (tlR_wallis 40))%Q)
    by (apply tlR_at_pos_strict; exact Hx).
  assert (Hs : (0 <= atanhQ_sum 40 (tlS_at (tlR_wallis 40)))%Q)
    by (apply cp89_atanhQ_sum_pos; apply Qlt_le_weak; exact Ht).
  assert (Hl2 : (0 < ln2_lo)%Q).
  { pose proof (tlR_q1m_strict half1 0 40 cp89_half1_pos (Nat.lt_0_succ 39)) as Hs40.
    rewrite Nat.add_0_l in Hs40.
    replace (q1m_partial half1 0)%Q with 0%Q in Hs40 by reflexivity.
    pose proof (qeqT_imp_qeq _ _ cp89_ln2_lo_pin) as Hpin.
    rewrite Hpin. lra. }
  lra.
Qed.

Print Assumptions tlR_w_pos.
