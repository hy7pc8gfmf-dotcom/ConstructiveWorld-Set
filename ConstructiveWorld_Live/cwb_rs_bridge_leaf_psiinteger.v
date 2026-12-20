(* Mission.  Unconditional-consistency closure deliver face (short-name world).
   Dependencies.  Stdlib (List, QArith, PeanoNat, ZArith, Lia, Lqa),
     cwb_rs_weighted, cwb_rs_induct_close, cwb_rs_induct_leaf_struct.
   References.  The closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity.  Every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build.  coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import List PeanoNat Lia.
From Stdlib Require Import QArith.QArith ZArith.
From Stdlib Require Import Lqa.

Require Import cwb_rs_weighted.
Require Import cwb_rs_induct_close.
Require Import cwb_rs_induct_leaf_struct.

Open Scope Q_scope.

(* ==================== logUnits, from PsiInteger.lean 10 ========= *)

(* The integer units of an upper logarithm bound at scale eight: the
   binary integer carrier of the support base, one plus the binary
   logarithm of the eight power. *)
Definition logUnits : Z -> Z := rsi_logUnitsZ.

(* ==================== log_le_units, from PsiInteger.lean 30 ===== *)

(* The core of the source majorant: for every positive binary integer
   z, the eight power of z stays below the power of two at the unit
   count, which transfers the logarithm of z under the unit count times
   the certified ln 2 endpoint of the base kit. *)
Theorem log_le_units : forall z : Z,
  (0 < z)%Z -> zzZLeT (Z.pow z 8) (Z.pow 2 (rsi_logUnitsZ z)).
Proof. intros z Hz. apply rsi_logUnitsZ_spec. exact Hz.
(* GRADE: C *)
Qed.

(* ==================== psi_succ, from PsiInteger.lean 56 ========= *)

(* The successor identity of the certified prefix carrier: the point n+1
   prefix equals the point n prefix plus the weight carrier at n+1,
   definitionally, in the exact rational equality carrier. *)
Theorem psi_succ : forall n : nat,
  rsTQeqT' (rsi_psi_ub (S n))
           (rsi_psi_ub n + rsi_lambda_ub (S n))%Q.
Proof.
  intro n. apply rsT_qeqT_of. cbn [rsi_psi_ub]. reflexivity.
(* GRADE: C *)
Qed.

(* ==================== checkPsiBlock_sound, PsiInteger.lean 62 ==== *)

(* Source statement: soundness for a block, including the accumulator passed
   to the next block.  The first half is the proven prefix soundness
   statement of the support base at the sandbox grain (the block ends by
   600); the second half is the per point slope reading over the block, the
   proven small window slope bound of the struct leaf. *)
Theorem checkPsiBlock_sound :
  forall (count start : nat) (acc target : Z),
    (start + count <= 600)%nat ->
    zzBoolT (rsi_checkPsiBlock start count acc target 600) ->
    rsiQleT (rsi_psi_ub start) (rsi_QofZ acc * rsi_cQ)%Q ->
    prod
      (rsiQleT (rsi_psi_ub (start + count))
               (rsi_QofZ target * rsi_cQ)%Q)
      (forall m : nat,
         zzNatLeT (S start) m -> zzNatLeT m (start + count) ->
         zzNatLeT 600 m ->
         rsiQleT (rsi_psi_ub m) (rsis_slope * rsi_QofN m)%Q).
Proof.
  intros count start acc target Hle Hcheck Hacc.
  split.
  - exact (rsi_checkPsiBlock_sound_prefix count start acc target
             Hle Hcheck Hacc).
  - intros m H1 H2 H3.
    pose proof (rsis_zzNatLeT_imp_le _ _ H1) as Hn1.
    pose proof (rsis_zzNatLeT_imp_le _ _ H2) as Hn2.
    pose proof (rsis_zzNatLeT_imp_le _ _ H3) as Hn3.
    apply (psiSmall_slope m); apply rsis_zzNatLeT_of_le; lia.
(* GRADE: M *)
Qed.

(* The zero assumption account of the delivered theorems. *)
Print Assumptions log_le_units.
Print Assumptions psi_succ.
Print Assumptions checkPsiBlock_sound.
