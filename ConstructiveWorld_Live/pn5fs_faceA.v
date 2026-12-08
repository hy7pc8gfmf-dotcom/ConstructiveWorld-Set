(* ========================================================================= *)
(* Mission:        The long-run structure face: a constant word of length L  *)
(*                 at start M pins the orbit to a rational target of         *)
(*                 denominator b^M, so runs of zeros and runs of maximal     *)
(*                 digits b-1 are forbidden by a finite irrationality        *)
(*                 measure, in both the linear first-layer form and the      *)
(*                 sharper end-form bounds.                                  *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia, Setoid), C0_SetOrderQ,         *)
(*                 C0_DigitStream, pn1_runlength, pn1_witness,               *)
(*                 pn5fs_base, pn5fs_unified.                                *)
(* References:     Bugeaud, Distribution Modulo One and Diophantine          *)
(*                 Approximation; the first-layer run-length theorems of     *)
(*                 pn1_runlength and pn1_witness.                            *)
(* Constructivity: Zero assumption imports, zero Prop statements or fields, pure Set     *)
(*                 order carriers (QleS/QltS/QeqS/ZleS/ZeqS/NleS/NltS/       *)
(*                 NeqS), all proofs Defined.  Content is carried over       *)
(*                 unchanged from the former single-file package.            *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes -q        *)
(*                 -Q <sandbox root> "" pn5fs_faceA.v                        *)
(* Comment audit:  comments all English; project slang absent; inflated      *)
(*                 AI-flavored phrasing absent.                              *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Setoid.
Require Import C0_SetOrderQ.
Require Import C0_DigitStream.
Require Import pn1_runlength.
Require Import pn1_witness.
Require Import pn5fs_base.
Require Import pn5fs_unified.

Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* The Long-Run Structure Face (Bridge to the First-Layer Theorems)          *)
(* ------------------------------------------------------------------------- *)

(* A constant word of length L at start M pins x to the rational p/b^M       *)
(* within 1/b^(M+L); this is exactly the hit criterion.                      *)
Theorem faceA_run_struct_hit :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (M L : N) (p : Z) (wq : positive),
    NeqS (N.pos wq) (N.pow b M) ->
    ZleS (Z.of_N (N.pow b L) * p - 1)%Z (scaled_floor b x W (M + L)%N) ->
    ZleS (scaled_floor b x W (M + L)%N) (Z.of_N (N.pow b L) * p)%Z ->
    struct_hit x p wq (nbw_prec b (M + L)%N (nbw_gap b x W (M + L)%N))
              (1 / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N).
Proof.
  intros b x W M L p wq Hq Hlo Hhi.
  pose proof (approx_err_from_floor_bracket b x W M L p wq Hq Hlo Hhi) as HerrS.
  cbv zeta in HerrS.
  hyp_Qlt HerrS Perr.
  unfold struct_hit. goal_QltS_from Perr.
Defined.

(* A run of L zeros at start M is forbidden: the unified theorem applied to  *)
(* the bracket p = scaled_floor M reproduces the first-layer linear bound.   *)
Theorem faceA_zeros_forbidden :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (nu c0 : Q) (M L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    (forall i : N, NltS i L -> NeqS (digit_at b x W (M + i)%N) 0%N) ->
    NleS ((M + L)%N * nu_den nu)%N
         (M * nu_m1_num nu + run_const_N b c0 * nu_den nu)%N.
Proof.
  intros b x W nu c0 M L Hb Hnu Hc0 Hsep Hrun.
  pose proof (nbw_base_ge2 b x W) as Hb2. hyp_Nle Hb2 Pb.
  pose proof (run_of_zeros_floor_eq b x W M L Hrun) as Hfl.
  pn1_hyp_Zeq Hfl Pfl.
  set (p := scaled_floor b x W M) in *.
  destruct (N.pow b M) as [| wq] eqn:Eqbm.
  - exfalso.
    assert (Hnz : (N.pow b M <> 0)%N) by (apply N.pow_nonzero; lia).
    apply Hnz. exact Eqbm.
  - assert (Hqz : N.pos wq = N.pow b M) by (symmetry; exact Eqbm).
    assert (Hq : NeqS (N.pos wq) (N.pow b M)) by (goal_NeqS_from Hqz).
    assert (Hlo : ZleS (Z.of_N (N.pow b L) * p - 1)%Z (scaled_floor b x W (M + L)%N)).
    { assert (H : (Z.of_N (N.pow b L) * p - 1 <= scaled_floor b x W (M + L)%N)%Z)
        by (rewrite Pfl; lia).
      pn1_goal_ZleS H. }
    assert (Hhi : ZleS (scaled_floor b x W (M + L)%N) (Z.of_N (N.pow b L) * p)%Z).
    { assert (H : (scaled_floor b x W (M + L)%N <= Z.of_N (N.pow b L) * p)%Z)
        by (rewrite Pfl; lia).
      pn1_goal_ZleS H. }
    pose proof (faceA_run_struct_hit b x W M L p wq Hq Hlo Hhi) as Hhit.
    assert (HqN : NleS (N.pos wq) (N.pow b M)).
    { rewrite <- Hqz. apply pwle_intro. apply N.le_refl. }
    pn1_hyp_Qeq inject_one_Q Pinj.
    assert (Hrad : QleS (1 / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N)
                        (inject_Z (Z.of_N 1%N) / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N)).
    { assert (Hp : (1 / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N <=
                    inject_Z (Z.of_N 1%N) / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N)%Q).
      { rewrite <- Pinj. apply Qle_refl. }
      goal_QleS_from Hp. }
    assert (Hrc : NleS 1%N (N.pow b 0%N)).
    { assert (H : (1 <= 1)%N) by lia. apply pwle_intro. exact H. }
    pose proof (mu_forbidden_structures b x nu c0 p wq
                  (nbw_prec b (M + L)%N (nbw_gap b x W (M + L)%N))
                  M (M + L)%N 1%N 0%N
                  (1 / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N)
                  Hb Hnu Hc0 Hsep Hhit Hrad Hrc HqN) as Hres.
    rewrite N.add_0_r in Hres.
    exact Hres.
Defined.

(* The dual face: a run of L maximal digits b-1 at start M with the bracket  *)
(* p = scaled_floor M + 1.                                                   *)
Theorem faceA_maxdigits_forbidden :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x) (nu c0 : Q) (M L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    (forall i : N, NltS i L -> NeqS (digit_at b x W (M + i)%N) (b - 1)%N) ->
    NleS ((M + L)%N * nu_den nu)%N
         (M * nu_m1_num nu + run_const_N b c0 * nu_den nu)%N.
Proof.
  intros b x W nu c0 M L Hb Hnu Hc0 Hsep Hrun.
  pose proof (nbw_base_ge2 b x W) as Hb2. hyp_Nle Hb2 Pb.
  pose proof (run_of_maxdigits_floor_eq b x W M L Hrun) as Hfl.
  pn1_hyp_Zeq Hfl Pfl.
  set (p := (scaled_floor b x W M + 1)%Z) in *.
  destruct (N.pow b M) as [| wq] eqn:Eqbm.
  - exfalso.
    assert (Hnz : (N.pow b M <> 0)%N) by (apply N.pow_nonzero; lia).
    apply Hnz. exact Eqbm.
  - assert (Hqz : N.pos wq = N.pow b M) by (symmetry; exact Eqbm).
    assert (Hq : NeqS (N.pos wq) (N.pow b M)) by (goal_NeqS_from Hqz).
    assert (Hlo : ZleS (Z.of_N (N.pow b L) * p - 1)%Z (scaled_floor b x W (M + L)%N)).
    { assert (H : (Z.of_N (N.pow b L) * p - 1 <= scaled_floor b x W (M + L)%N)%Z)
        by (rewrite Pfl; lia).
      pn1_goal_ZleS H. }
    assert (Hhi : ZleS (scaled_floor b x W (M + L)%N) (Z.of_N (N.pow b L) * p)%Z).
    { assert (H : (scaled_floor b x W (M + L)%N <= Z.of_N (N.pow b L) * p)%Z)
        by (rewrite Pfl; lia).
      pn1_goal_ZleS H. }
    pose proof (faceA_run_struct_hit b x W M L p wq Hq Hlo Hhi) as Hhit.
    assert (HqN : NleS (N.pos wq) (N.pow b M)).
    { rewrite <- Hqz. apply pwle_intro. apply N.le_refl. }
    pn1_hyp_Qeq inject_one_Q Pinj.
    assert (Hrad : QleS (1 / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N)
                        (inject_Z (Z.of_N 1%N) / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N)).
    { assert (Hp : (1 / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N <=
                    inject_Z (Z.of_N 1%N) / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N)%Q).
      { rewrite <- Pinj. apply Qle_refl. }
      goal_QleS_from Hp. }
    assert (Hrc : NleS 1%N (N.pow b 0%N)).
    { assert (H : (1 <= 1)%N) by lia. apply pwle_intro. exact H. }
    pose proof (mu_forbidden_structures b x nu c0 p wq
                  (nbw_prec b (M + L)%N (nbw_gap b x W (M + L)%N))
                  M (M + L)%N 1%N 0%N
                  (1 / Qpow_N (inject_Z (Z.of_N b)) (M + L)%N)
                  Hb Hnu Hc0 Hsep Hhit Hrad Hrc HqN) as Hres.
    rewrite N.add_0_r in Hres.
    exact Hres.
Defined.

(* Direct bridges to the the sharper first-layer end-form bounds.            *)
Theorem faceA_zeros_bound :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (N_end L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    NleS L N_end ->
    (forall i : N, NltS i L ->
       NeqS (digit_at b x W (N_end - L + i)%N) 0%N) ->
    QleS (inject_Z (Z.of_N L) * (nu - 1))
         ((nu - 2) * inject_Z (Z.of_N N_end) + run_const_Q b c0).
Proof.
  intros b x W nu c0 N_end L Hb Hnu Hc0 Hsep HL Hrun.
  exact (run_of_zeros_bound b x W nu c0 N_end L Hb Hnu Hc0 Hsep HL Hrun).
Defined.

Theorem faceA_maxdigits_bound :
  forall (b : N) (x : QReal) (W : NonBadicWitness b x)
         (nu c0 : Q) (N_end L : N),
    NleS 2%N b ->
    QltS 2 nu ->
    QltS 0 c0 ->
    DiophSep x nu c0 ->
    NleS L N_end ->
    (forall i : N, NltS i L ->
       NeqS (digit_at b x W (N_end - L + i)%N) (b - 1)%N) ->
    QleS (inject_Z (Z.of_N L) * (nu - 1))
         ((nu - 2) * inject_Z (Z.of_N N_end) + run_const_Q b c0).
Proof.
  intros b x W nu c0 N_end L Hb Hnu Hc0 Hsep HL Hrun.
  exact (run_of_maxdigits_bound b x W nu c0 N_end L Hb Hnu Hc0 Hsep HL Hrun).
Defined.

(* ------------------------------------------------------------------------- *)
(* Axiom-Freedom Verification                                                *)
(* ------------------------------------------------------------------------- *)

Print Assumptions faceA_run_struct_hit.
Print Assumptions faceA_zeros_forbidden.
Print Assumptions faceA_maxdigits_forbidden.
Print Assumptions faceA_zeros_bound.
Print Assumptions faceA_maxdigits_bound.
