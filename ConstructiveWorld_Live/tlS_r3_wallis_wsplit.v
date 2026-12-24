(* Mission.  Prove the strict ordering tlR_w_lo < tlR_w_hi between the Wallis
     rational bracket endpoints.
   Dependencies.  Stdlib (QArith, Qround, Qfield, ZArith, Lia, Lqa),
     cwb_cp89_lnkit, tlS_r3_wallis_def, tlS_r3_wallis_w, tlS_r3_wallis_wpins,
     tlS_r3_wallis_wfaces, and tlS_r3_wallis_wsand.
   References.  J. Wallis (1656), Arithmetica Infinitorum; H. Robbins (1955),
     A remark on Stirling's formula, Amer. Math. Monthly 62(1):26-29.
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment, and classical imports.
   Build.  coqc -native-compiler no -q -Q . "" tlS_r3_wallis_wsplit.v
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
Require Import tlS_r3_wallis_wsand.

Open Scope Q_scope.

Lemma tlR_w_split : QltT tlR_w_lo tlR_w_hi.
Proof.
  apply qlt_imp_qltT. unfold tlR_w_lo, tlR_w_hi.
  assert (Hgap : (ln2_lo <= ln2_hi)%Q).
  { pose proof (qeqT_imp_qeq _ _ cp89_ln2_lo_pin) as Hlo.
    pose proof (qeqT_imp_qeq _ _ cp89_ln2_hi_pin) as Hhi.
    rewrite Hlo, Hhi.
    assert (Ht : (0 <= q1m_tail half1 40)%Q).
    { apply (qleT_imp_le _ _ (cp89_q1m_tail_pos half1 40
              (le_imp_qleT 0 half1 (Qlt_le_weak 0 half1 cp89_half1_pos))
              (qlt_imp_qltT half1 1 cp89_half1_lt1))). }
    lra. }
  assert (Hsand : (tlS_lb 40 (tlR_wallis 40)
                   < tlS_ub 40 (tlR_wallis 40 * tlR_wclose 40))%Q)
    by (apply qltT_imp_lt, tlR_w_sandwich).
  lra.
Qed.
