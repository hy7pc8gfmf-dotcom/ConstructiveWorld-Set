(* tlw1703_uacm_combo_unconditional.v
   Mission.  Unconditional form of the guarded combo uacm_pi_strong_sep_
     combo (Main :229): the search component becomes the re-based searcher,
     hit supplied unconditionally by tlw1703_rebase_hit_unconditional over
     the kernel-shape witness leibsep_q_kernel; uacm_guard_of_hit lifts it
     and leibsep_pi_sep_alpha_guarded yields 0 < c < |pi_geom - a/b| (b <> 0).
   Dependencies.  Stdlib QArith.QArith, QArith.Qabs; S01_BaseRing (NatLe,
     NatLe_drop, real_lt); S02_CauchyComplete (QltT); S03_QExp (real_metric,
     real_const); S10_KVQuantTrig (real_pi_geom); LW0LeibWindow (leiblw_Id);
     LW0MLicBridge (lw0m_xL, lw0m_e); LW5SepComplexity (lw5n_sep_dec);
     tlw1448_rebase (tlw1448_nsep_rebase); tlw1448_transfer
     (tlw1448_kernel_shape); tlw1459_fold (tlw1459_ckf; import face added);
     tlw1703_nsep_minimal_bexp (tlw1703_rebase_hit_unconditional);
     uacm_pi_strong_sep_combo (uacm_guard_of_hit); Local.LW0LeibSeparation
     (leibsep_q_kernel, leibsep_pi_sep_alpha_guarded).
   References.  uacm_pi_strong_sep_combo.v:229 (guarded combo original);
     tlw1703_nsep_minimal_bexp.v (unconditional hit supply);
     tlw1459_fold.v:42 (closure theorem, root of the hit existence chain).
   Constructivity.  Statement face byte-conserved with the Main source and
     Set-carried (sigT, And := prod, QltT, real_lt); zero axioms/admits/
     classical logic; proof face adapted to the landed Set signatures
     (leibsep_q_kernel witness; tlw1459_ckf argument); closes Defined;
     extraction face Obj.magic = 0.
   Build.  rocq c -native-compiler no -q -Q . "" tlw1703_uacm_combo_unconditional.v
*)

From Stdlib Require Import QArith.QArith QArith.Qabs.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S10_KVQuantTrig.
Require Import LW0LeibWindow.
Require Import LW0MLicBridge.
Require Import LW5SepComplexity.
Require Import tlw1448_rebase.
Require Import tlw1448_transfer.
Require Import tlw1459_fold.
Require Import tlw1703_nsep_minimal_bexp.
Require Import uacm_pi_strong_sep_combo.
Require Import Local.LW0LeibSeparation.

(* Unconditional combo: the hit premise is removed - the search component is
   the re-based searcher and its hit is supplied by the closed theorem chain. *)
Theorem uacm_pi_strong_sep_combo_unconditional :
  forall (a b : Q),
    QltT 0 (Qabs b) ->
    sigT (fun c : Q => And (QltT 0 c)
            (real_lt (real_const c)
               (real_metric real_pi_geom (real_const (a / b))))).
Proof.
  intros a b Hb.
  pose proof (leibsep_q_kernel (a / b)%Q) as Hk.
  pose proof (tlw1703_rebase_hit_unconditional (a / b)%Q Hk) as Hhit.
  destruct (uacm_guard_of_hit (a / b)%Q
              (tlw1448_nsep_rebase (tlw1459_ckf (a / b)%Q Hk)
                 (a / b)%Q) Hhit)
    as [N [c0 [Hc0 [HNle Hg]]]].
  exact (leibsep_pi_sep_alpha_guarded a b N c0 Hb
           (NatLe_drop 1 N HNle) Hc0 Hg).
Defined.

(* ---- Assumption audit (expected: all Closed) ---- *)
Print Assumptions uacm_pi_strong_sep_combo_unconditional.

(* ---- Extraction check (Obj.magic expected 0) ---- *)
From Stdlib Require Import Extraction.
Extraction "tlw1703_uacm_ext.ml" tlw1448_ck tlw1448_nsep_rebase
  uacm_pi_strong_sep_combo_unconditional.
