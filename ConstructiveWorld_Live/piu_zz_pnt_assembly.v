(* ======================================================================== *)
(* Module   : piu_zz_pnt_assembly                                           *)
(* Mission. PNT-side total assembly over the five born pnt-line pieces      *)
(*     (lcmpow/window/winsum/ipow/phi); both L_n rate slots stay explicit   *)
(*     section arguments. Delivers (1) decomposition face                   *)
(*     zq(zz_L n)*zq(zz_Phi n) <= zq(psi(4n)): lcm-range divisibility vs    *)
(*     psi composed with the zz_L divisibility algebra; (2) Phi lower face  *)
(*     re-exported from the landed phi module at its window-theta slot;     *)
(*     (3) slot-consumption faces: L_n eventual-rate wrappers and           *)
(*     tau/low instantiations of the landed tau enclosure base.             *)
(* Dependencies. S03_QExp, abl_Pr_core_01, abl_Pr_erdos_core,               *)
(*     abl_Pr_erdos_theta, piu_zz_padic_clearing, piu_zz_poincare_engine,   *)
(*     piu_zz_tau_enclosure_base, piu_zz_pnt_window/winsum/ipow/lcmpow/     *)
(*     psi/phi; S02_CauchyComplete qualified (phi re-export carrier);       *)
(*     Stdlib QArith/ZArith/Arith/PArith/List/Bool/Lia/Extraction.          *)
(* References. the five-piece interface table of the pnt consumer line;     *)
(*     ZZ 2020 v2 sections 4-5 for the L_n rate semantics.                  *)
(* Constructivity. every face is Set-carried on the landed family carriers: *)
(*     engine QleT'/QeqT mirror inductives (single constructor holding a    *)
(*     Prop premise; construction only, never eliminated into Set), BidT    *)
(*     boolean identities, sigT/Bdiv division witnesses; zero axioms/       *)
(*     admits, zero classical logic, zero Reals; all faces close Defined.   *)
(* Build.    coqc -native-compiler no -q -Q <Set Live tree> ""              *)
(*     piu_zz_pnt_assembly.v (single lane, thermal-guard wrapped).          *)
(* ======================================================================== *)
From Stdlib Require Import QArith ZArith Arith PArith Lia.
From Stdlib Require Import List Bool.
Require Import S03_QExp.
Require S02_CauchyComplete.
Require Import abl_Pr_core_01.
Require Import abl_Pr_erdos_core.
Require Import abl_Pr_erdos_theta.
Require Import piu_zz_padic_clearing.
Require Import piu_zz_poincare_engine.
Require Import piu_zz_tau_enclosure_base.
Require Import piu_zz_pnt_window.
Require Import piu_zz_pnt_winsum.
Require Import piu_zz_pnt_ipow.
Require Import piu_zz_pnt_lcmpow.
Require Import piu_zz_pnt_psi.
Require Import piu_zz_pnt_phi.

Local Open Scope Q_scope.

Section PntAssembly.

Variable HLn_rate_up : { N0 : nat & forall n : nat, (N0 <= n)%nat ->
  QleT' (zq (zz_L n)) (piu_zz_qpow piu_zz_lam_u n) }.
Variable HLn_rate_lo : { N0 : nat & forall n : nat, (N0 <= n)%nat ->
  QleT' (piu_zz_qpow piu_zz_lam_l n) (zq (zz_L n)) }.

(* ================================================================== *)
(* §1 positivity minis for the two magnitudes                          *)
(* ================================================================== *)

(* A nonempty fold of natural numbers each at least one is at least    *)
(* one; used to keep every psi factor above one.                       *)
Lemma zz_pnt_asm_fold_ge1 : forall l : list nat,
  (forall x : nat, In x l -> (1 <= x)%nat) ->
  (1 <= fold_right Nat.mul 1 l)%nat.
Proof.
  intros l H. induction l as [|x l IH]; cbn [fold_right].
  - lia.
  - assert (Hx : (1 <= x)%nat) by (apply H; left; reflexivity).
    assert (Hl : (1 <= fold_right Nat.mul 1 l)%nat)
      by (apply IH; intros y Hy; apply H; right; exact Hy).
    lia.
Defined.

Lemma zz_pnt_asm_prodf_ge1 : forall n K : nat, BidT (Z.ltb 0 (zz_prodf n K)).
Proof.
  intros n K. induction K as [|K IH].
  - apply BidT_intro. reflexivity.
  - cbn [zz_prodf]. destruct (zz_in_Pn n (S K)).
    + apply BidT_intro.
      apply (proj2 (Z.ltb_lt 0 (zz_prodf n K * Z.of_nat (S K)))).
      apply BidT_elim in IH.
      apply (proj1 (Z.ltb_lt 0 (zz_prodf n K))) in IH.
      assert (Hz1 : (1 <= Z.of_nat (S K))%Z) by lia.
      nia.
    + exact IH.
Defined.

Lemma zz_pnt_asm_psi_ge1 : forall N : nat, (1 <= N)%nat ->
  BidT (Nat.ltb 0 (zz_psi N)).
Proof.
  intros N HN. apply BidT_intro. unfold zz_psi.
  induction (Nat.log2 N) as [|k IH].
  - reflexivity.
  - cbn [zz_psi_prod].
    assert (Hfac : (1 <= zz_psi_fac N (S k))%nat).
    { unfold zz_psi_fac, pec_prim.
      apply zz_pnt_asm_fold_ge1. intros x Hx.
      destruct (pec_win_in 1 (zz_iroot (S k) N - 1) x Hx) as [_ [Hx2 _]].
      lia. }
    assert (Hih : (0 < zz_psi_prod N k)%nat)
      by (apply (proj1 (Nat.ltb_lt 0 (zz_psi_prod N k))); exact IH).
    apply (proj2 (Nat.ltb_lt 0 (zz_psi_prod N k * zz_psi_fac N (S k)))).
    nia.
Defined.

Lemma zz_pnt_asm_zq_le : forall a b : Z, (a <= b)%Z -> QleT' (zq a) (zq b).
Proof.
  intros a b Hab. apply qleT_intro. unfold Qle, zq. cbn. lia.
Defined.

(* ================================================================== *)
(* §2 the multiplicative decomposition: L_n * Phi_n <= psi(4n)         *)
(*    (zz_L n = lcm(1..4n) / Phi_n and lcm(1..4n) divides psi(4n), so  *)
(*    the division fold and the denominator fold split lcm apart)      *)
(* ================================================================== *)

Theorem zz_pnt_asm_Ln_split : forall n : nat, (1 <= n)%nat ->
  QleT' (zq (zz_L n) * zq (zz_Phi n)) (zq (Z.of_nat (zz_psi (4 * n)%nat))).
Proof.
  intros n Hn. unfold zz_L in *.
  assert (HPhi : (1 <= zz_Phi n)%Z).
  { unfold zz_Phi.
    pose proof (zz_pnt_asm_prodf_ge1 n (2 * n)%nat) as HP.
    apply BidT_elim in HP.
    apply (proj1 (Z.ltb_lt 0 (zz_prodf n (2 * n)%nat))) in HP.
    lia. }
  pose proof (Z.div_mod (zz_lcm_range (4 * n)%nat) (zz_Phi n)
              ltac:(lia)) as Hdm.
  assert (Hmod : (0 <= zz_lcm_range (4 * n)%nat mod zz_Phi n)%Z).
  { apply Z.mod_pos_bound. lia. }
  remember (zz_lcm_range (4 * n)%nat / zz_Phi n)%Z as D eqn:ED.
  remember (zz_lcm_range (4 * n)%nat mod zz_Phi n)%Z as M eqn:EM.
  assert (Hmul : (zz_Phi n * D <= zz_lcm_range (4 * n)%nat)%Z) by lia.
  destruct (zz_lcm_range_div_psi (4 * n)%nat ltac:(lia)) as [z Hz].
  apply Bid_elim in Hz.
  assert (Hz1 : (1 <= z)%Z).
  { pose proof (zz_lcm_range_pos (4 * n)%nat) as Hl.
    assert (Hp1 : (1 <= zz_psi (4 * n)%nat)%nat)
      by (apply (proj1 (Nat.ltb_lt 0 (zz_psi (4 * n)%nat)));
          apply BidT_elim; apply zz_pnt_asm_psi_ge1; lia).
    assert (Hpz : (1 <= Z.of_nat (zz_psi (4 * n)%nat))%Z) by lia.
    nia. }
  assert (Hlcmpsi : (zz_lcm_range (4 * n)%nat
                     <= Z.of_nat (zz_psi (4 * n)%nat))%Z) by nia.
  apply qleT_intro. unfold Qle, zq. cbn [Qnum Qden Qmult].
  nia.
Defined.

(* ================================================================== *)
(* §3 the Phi lower face re-exported from the landed phi module        *)
(*    (the window-theta slot stays an explicit section argument; the   *)
(*    phi module's carrier is the boolean-identity QleT' of            *)
(*    S02_CauchyComplete, spelled qualified here to stay distinct      *)
(*    from the mirror-carrier QleT' of the engine module used in §4)   *)
(* ================================================================== *)

Variable h_pnt_win_theta : forall (n k J : nat),
  (zz_pnt_phi_x0 <= n)%nat -> (k < 150)%nat ->
  S02_CauchyComplete.QleT' (exp_partial J (zz_pnt_win_c n k))
        (zq (zz_pnt_wprod n (zz_pnt_ak n k) (zz_pnt_bk n k) (2 * n)%nat)).

Definition zz_pnt_asm_Phi_lower : forall (n J : nat),
  (zz_pnt_phi_x0 <= n)%nat ->
  S02_CauchyComplete.QleT' (zz_pnt_lbprod n J 150) (zq (zz_Phi n)) :=
  zz_pnt_phi_lower h_pnt_win_theta.

(* ================================================================== *)
(* §4 the slot consumption faces                                       *)
(*    (the two rate slots specialized as section arguments, the        *)
(*    eventual wrappers derived, the tau/low faces instantiated)       *)
(* ================================================================== *)

Definition zz_pnt_asm_Ln_up :
  piu_zz_eventual_le piu_zz_lam_u (fun n : nat => zq (zz_L n)).
Proof.
  destruct HLn_rate_up as [N0 H]. exists N0. exact H.
Defined.

Definition zz_pnt_asm_Ln_lo :
  piu_zz_eventual_ge piu_zz_lam_l (fun n : nat => zq (zz_L n)).
Proof.
  destruct HLn_rate_lo as [N0 H]. exists N0. exact H.
Defined.

Definition zz_pnt_asm_tau_face (mag : nat -> Q)
  (Hcage : piu_zz_eventual_le piu_zz_rho_u mag) :
  { N0 : nat & forall n : nat, (N0 <= n)%nat ->
    QleT' (piu_zz_c2fac n * zq (zz_L n) * mag n)%Q
          (piu_zz_qpow (1 # 6)%Q n) } :=
  piu_zz_tau_face HLn_rate_up mag Hcage.

Definition zz_pnt_asm_low_face (mag : nat -> Q)
  (Hcage : piu_zz_eventual_ge piu_zz_rho_l mag) :
  { N0 : nat & forall n : nat, (N0 <= n)%nat ->
    QleT' (piu_zz_qpow (1 # 40)%Q n)
          (piu_zz_c2fac n * zq (zz_L n) * mag n)%Q } :=
  piu_zz_low_face HLn_rate_lo mag Hcage.

End PntAssembly.

(* ================================================================== *)
(* §5 certification face                                               *)
(* ================================================================== *)

Print Assumptions zz_pnt_asm_fold_ge1.
Print Assumptions zz_pnt_asm_prodf_ge1.
Print Assumptions zz_pnt_asm_psi_ge1.
Print Assumptions zz_pnt_asm_zq_le.
Print Assumptions zz_pnt_asm_Ln_split.
Print Assumptions zz_pnt_asm_Phi_lower.
Print Assumptions zz_pnt_asm_Ln_up.
Print Assumptions zz_pnt_asm_Ln_lo.
Print Assumptions zz_pnt_asm_tau_face.
Print Assumptions zz_pnt_asm_low_face.

From Stdlib Require Import Extraction.
Separate Extraction zz_pnt_asm_Ln_split zz_pnt_asm_Phi_lower
  zz_pnt_asm_Ln_up zz_pnt_asm_Ln_lo zz_pnt_asm_tau_face
  zz_pnt_asm_low_face.
