(* ================================================================= *)
(* Mission.: per-eps wall budget statement faces in two families.      *)
(*   uabp7we: the two-point sign-mix carrier (coefficients a and -b),  *)
(*   its fold reduction, the |Sum f| <= Sum |f| + eps instance, the    *)
(*   mixed-sign dependent-pair conjunction, the row weighted-sum       *)
(*   inequality in per-eps form over a pointwise nonnegative kernel    *)
(*   (abstract core + rsq-kernel specialization), three slot supplies. *)
(*   ua7c: the single-eps margin tool, scalar distribution over a      *)
(*   per-eps bound, the chain-root row inequality, the step-contrast   *)
(*   bound, the two-step budget composition core, four slot supplies.  *)
(* Dependencies.: Stdlib List; S01_BaseRing; S02_CauchyComplete        *)
(*   (Real/real_eq/real_lt/real_le, Set-valued); S07_RealSetoidExpLog; *)
(*   UpReqAlgebra; UpReqSumD; UpReqDist; UpReqConcSoftmax;             *)
(*   UpReqSampling; ConcMixSelFeed; UpReqConcFin2.                     *)
(* References.: S02_CauchyComplete real_eq/real_lt/real_le (concrete   *)
(*   Set carriers); head-notation binding form of ConcMixSelFeed and   *)
(*   UpReqConcFin2 (req/lt/le re-pointed to the concrete carriers).    *)
(* Constructivity.: every statement face is Set-carried (real_eq /     *)
(*   real_lt / real_le), zero Prop statements; the sigT in             *)
(*   uabp7we_twopt_mixed_sign embeds only Set-valued real_lt          *)
(*   components; the Set-level sum type is consumed at its left        *)
(*   branch only. Definitions transparent; lemma proofs close Qed as   *)
(*   pure eq/lt/le bridge chains with no computational content of      *)
(*   their own (transparent Definitions are the extraction units).     *)
(*   Zero axioms, zero classical logic.                                *)
(* Build.: rocq c -native-compiler no -q -Q <tree root> ""           *)
(*   UpAblP7_WallEpsChain_A.v (single shot, dependency .vo seeded).    *)
(* ================================================================= *)

From Stdlib Require Import List.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S07_RealSetoidExpLog.
Require Import UpReqAlgebra.
Require Import UpReqSumD.
Require Import UpReqDist.
Require Import UpReqConcSoftmax.
Require Import UpReqSampling.
Require Import ConcMixSelFeed.
Require Import UpReqConcFin2.

(* ================= Section 1: the uabp7we family ================= *)
Import RealInterfaceEnhancedMod.

(* Carrier specialization: the statement faces re-point to the concrete
   Set carriers of S02_CauchyComplete (real_eq / real_lt / real_le), so
   this piece's faces match the library constants consumed in the proofs
   (same binding form as ConcMixSelFeed and UpReqConcFin2). *)
Notation req := real_eq.
Notation lt := real_lt.
Notation le := real_le.

(* ============ Per-eps instance faces on the two-point sign-mix carrier ============ *)

(* Sign-mix carrier family: a two-point bool carrier with coefficients a
   and -b (the positivity side proofs sit alongside), one point per sign
   branch -- so the triangle inequality takes its substantial form under
   mixed-sign coefficients. *)
Definition uabp7we_mixed_f (a b : Real) : bool -> Real :=
  fun s : bool => if s then a else opp b.

(* Two-point reduction: the fold over the two-point list reduces
   definitionally to pointwise addition (a two-link req chain:
   the fold's internal self-reduction plus the right-end zero removal). *)
Lemma uabp7we_sumd_twopt : forall g : bool -> Real,
  req (sumd_list_sum bool g (true :: false :: nil))
      (plus (g true) (g false)).
Proof.
  intro g.
  exact (req_trans
           (sumd_list_sum bool g (true :: false :: nil))
           (plus (g true) (plus (g false) zero))
           (plus (g true) (g false))
           (req_refl (plus (g true) (plus (g false) zero)))
           (req_plus_compat (g true) (g true)
              (plus (g false) zero) (g false)
              (req_refl (g true))
              (plus_zero (g false)))).
Qed.

(* Main instance: |Sum f| <= Sum |f| + eps on the two-point sign-mix
   carrier (the per-eps form). Direct instantiation of the library member
   csm_abs_sum_le_eps (UpReqConcSoftmax); the two-point carrier is its
   concrete instance. *)
Lemma uabp7we_csm_eps_twopt : forall a b eps : Real,
  lt zero a -> lt zero b -> lt zero eps ->
  le (abs (csm_sumf bool (true :: false :: nil) (uabp7we_mixed_f a b)))
     (plus (csm_sumf bool (true :: false :: nil)
              (fun s : bool => abs (uabp7we_mixed_f a b s)))
           eps).
Proof.
  intros a b eps Ha Hb Heps.
  exact (csm_abs_sum_le_eps bool (true :: false :: nil)
           (uabp7we_mixed_f a b) eps Heps).
Qed.

(* Sign conjunction: the positive branch is definitionally a at the true
   point, the negative branch is -b at the false point, and -b < 0 follows
   from b > 0 by the order-reflection opp_lt_compat -- the two branch signs
   are fixed pointwise on the sign-mix carrier. The two witnesses ride one
   dependent pair sigT (the Set-valued conjunction does not use a Prop
   connective; pairing goes through the dependent pair). *)
Lemma uabp7we_twopt_mixed_sign : forall a b : Real,
  lt zero a -> lt zero b ->
  sigT (fun _ : lt zero (uabp7we_mixed_f a b true) =>
        lt (uabp7we_mixed_f a b false) zero).
Proof.
  intros a b Ha Hb.
  exact (existT _
           Ha
           (req_lt_id_r_loc (opp b) (opp zero) zero
              (req_trans (opp zero) (plus zero (opp zero)) zero
                 (req_sym (plus zero (opp zero)) (opp zero)
                    (req_plus_zero_l (opp zero)))
                 (plus_opp zero))
              (opp_lt_compat zero b Hb))).
Qed.

(* ============ Per-eps rebuild of the row weighted-sum inequality ============ *)

(* Abstract core: over any pointwise nonnegative kernel K, the row
   inequality (same shape as rsq_u_abs_row) in per-eps form -- the
   summation triangle premise in its Bishop per-eps form (abs_sum_le_eps_h
   replacing the margin-free form abs_sum_le_h), with an eps margin added
   on the right end of the conclusion. *)
Section WallEpsRowAbs.

Variable S : Set.
Variable sumf : (S -> Real) -> Real.

(* Extensional summation premise (same slot as the rsq copy) *)
Hypothesis sum_ext :
  forall f g : S -> Real, (forall s : S, req (f s) (g s)) -> req (sumf f) (sumf g).

(* Per-eps triangle premise: the Bishop per-eps twin of abs_sum_le_h *)
Hypothesis abs_sum_le_eps_h :
  forall (f : S -> Real) (eps : Real), lt zero eps ->
    le (abs (sumf f)) (plus (sumf (fun s : S => abs (f s))) eps).

(* Pointwise nonnegative kernel K (same shape as the rsq kernel nonnegativity slot) *)
Variable K : S -> S -> Real.
Hypothesis K_nonneg : forall s s' : S, le zero (K s s').

(* Absolute-value nonnegativity localization (le zero a implies abs a = a) *)
Hypothesis abs_ge_zero_req : forall a : Real, le zero a -> req (abs a) a.

(* Per-eps rebuild of the row inequality (same shape as rsq_u_abs_row):
   the right end carries an eps margin; the proof chain = product absolute
   value decomposition (abs_mult with the nonnegativity localization)
   through the extensional swap sum_ext with req_plus_compat, closed by
   the per-eps triangle premise. *)
Theorem uabp7we_abs_row_eps_absK : forall (f : S -> Real) (s' : S) (eps : Real),
  lt zero eps ->
  le (abs (sumf (fun s : S => mult (f s) (K s s'))))
     (plus (sumf (fun s : S => mult (abs (f s)) (K s s'))) eps).
Proof.
  intros f s' eps Heps.
  exact (le_id_r
           (abs (sumf (fun s : S => mult (f s) (K s s'))))
           (plus (sumf (fun s : S => abs (mult (f s) (K s s')))) eps)
           (plus (sumf (fun s : S => mult (abs (f s)) (K s s'))) eps)
           (req_plus_compat
              (sumf (fun s : S => abs (mult (f s) (K s s'))))
              (sumf (fun s : S => mult (abs (f s)) (K s s')))
              eps eps
              (sum_ext
                 (fun s : S => abs (mult (f s) (K s s')))
                 (fun s : S => mult (abs (f s)) (K s s'))
                 (fun s : S =>
                    req_trans
                      (abs (mult (f s) (K s s')))
                      (mult (abs (f s)) (abs (K s s')))
                      (mult (abs (f s)) (K s s'))
                      (abs_mult (f s) (K s s'))
                      (req_mult_compat (abs (f s)) (abs (f s))
                         (abs (K s s')) (K s s')
                         (req_refl (abs (f s)))
                         (abs_ge_zero_req (K s s') (K_nonneg s s')))))
              (req_refl eps))
           (abs_sum_le_eps_h (fun s : S => mult (f s) (K s s')) eps Heps)).
Qed.

End WallEpsRowAbs.

(* Kernel specialization section: instantiate the abstract core with the
   library kernel rsq_u_r_kernel at its minimal premise set (the exit
   signature of rsq_u_r_nonneg is exactly the needed premise set). *)
Section WallEpsRowRsq.

Variable S : Set.
Variable u : S -> Real.
Variable delta : Real.
Variable delta_lt_one : lt delta one.
Variable transition : S -> S -> Real.
Variable minorization : forall s s' : S, le (mult delta (u s')) (transition s s').
Variable lpc : forall a b c d : Real,
  lt a b -> le c d -> lt (plus a c) (plus b d).

Variable sumf : (S -> Real) -> Real.
Hypothesis sum_ext :
  forall f g : S -> Real, (forall s : S, req (f s) (g s)) -> req (sumf f) (sumf g).
Hypothesis abs_sum_le_eps_h :
  forall (f : S -> Real) (eps : Real), lt zero eps ->
    le (abs (sumf f)) (plus (sumf (fun s : S => abs (f s))) eps).
Hypothesis abs_ge_zero_req : forall a : Real, le zero a -> req (abs a) a.

(* Library-kernel twin (direct connection, no re-proof) *)
Definition uabp7we_rkern (s s' : S) : Real :=
  rsq_u_r_kernel S u delta delta_lt_one transition lpc s s'.

(* Kernel pointwise nonnegativity: direct application of the library
   exit form (all arguments R-free, fully explicit). *)
Lemma uabp7we_rkern_nonneg : forall s s' : S, le zero (uabp7we_rkern s s').
Proof.
  intros s s'.
  exact (@rsq_u_r_nonneg S u delta delta_lt_one transition
           minorization lpc s s').
Qed.

(* Main theorem: the per-eps rebuild of the row inequality
   (rsq_u_abs_row twin) -- the abstract core fully instantiated at
   K := the rsq kernel; the library prototype of this row inequality in
   the attention mixing time chain is rsq_u_abs_row itself. *)
Theorem uabp7we_abs_row_eps : forall (f : S -> Real) (s' : S) (eps : Real),
  lt zero eps ->
  le (abs (sumf (fun s : S => mult (f s) (uabp7we_rkern s s'))))
     (plus (sumf (fun s : S => mult (abs (f s)) (uabp7we_rkern s s'))) eps).
Proof.
  intros f s' eps Heps.
  exact (@uabp7we_abs_row_eps_absK S sumf sum_ext abs_sum_le_eps_h
           uabp7we_rkern uabp7we_rkern_nonneg abs_ge_zero_req f s' eps Heps).
Qed.

End WallEpsRowRsq.

(* ============ Carrier supply section for the premise slots (slot by slot) ============

   sum_ext (both sections, same slot) and abs_sum_le_eps_h (both sections,
   same slot) are interface obligations of the abstract summation operator
   sumf; this section supplies same-shape statements on the finite-sum
   carrier csm_sumf S0 enum (the enumerated list fold, UpReqConcSoftmax).
   Supply anchors: cms_sum_ext (ConcMixSelFeed) and csm_abs_sum_le_eps
   (UpReqConcSoftmax, already imported here). The minorization slot is an
   abstract kernel lower-bound obligation; this section supplies its
   same-shape statement on the Fin2 carrier (delta := cf2_delta_star,
   u := cf2_Unif, transition := cf2_kernel, UpReqConcFin2), supply anchor
   cf2_minorization. The abstract premise slots keep zero signature
   changes. *)

Section WallEpsSlotsSupply.
Variable S0 : Set.
Variable enum : list S0.

(* Slot sum_ext: extensional summation (cms_sum_ext S0 enum, fully applied) *)
Theorem uabp7we_sum_ext_supply : forall (f g : S0 -> Real),
  (forall s : S0, req (f s) (g s)) ->
  req (csm_sumf S0 enum f) (csm_sumf S0 enum g).
Proof. exact (cms_sum_ext S0 enum). Qed.

(* Slot abs_sum_le_eps_h: per-eps triangle (csm_abs_sum_le_eps S0 enum) *)
Theorem uabp7we_abs_sum_le_eps_supply : forall (f : S0 -> Real) (eps : Real),
  lt zero eps ->
  le (abs (csm_sumf S0 enum f))
     (plus (csm_sumf S0 enum (fun s : S0 => abs (f s))) eps).
Proof. exact (csm_abs_sum_le_eps S0 enum). Qed.

(* Slot minorization: the Fin2 carrier instance of the kernel lower bound
   (cf2_minorization, fully applied) *)
Theorem uabp7we_minorization_supply : forall s s' : bool,
  le (mult cf2_delta_star (cf2_Unif s')) (cf2_kernel s s').
Proof. exact (cf2_minorization). Qed.

End WallEpsSlotsSupply.

(* ================= Section 2: the ua7c_le_plus_eps_r family ================= *)

Section WallEpsChainA.

Variable S : Set.
Variable sumf : (S -> Real) -> Real.

(* ---- Summation interface (the minimal set, same slots as the rsq
   ReqUContraction copy) ---- *)
Hypothesis sum_ext :
  forall f g : S -> Real, (forall s : S, req (f s) (g s)) -> req (sumf f) (sumf g).
Hypothesis sum_linear :
  forall (a : Real) (f : S -> Real),
    req (sumf (fun s : S => mult a (f s))) (mult a (sumf f)).
Hypothesis sum_add :
  forall f g : S -> Real,
    req (sumf (fun s : S => plus (f s) (g s))) (plus (sumf f) (sumf g)).

Let sum_minus := reqd_sum_minus S sumf sum_ext sum_add sum_linear.

(* Per-eps triangle premise: the Bishop per-eps twin of abs_sum_le_h --
   the premise of this piece's chain root, with no margin-free substitute *)
Hypothesis abs_sum_le_eps_h :
  forall (f : S -> Real) (eps : Real), lt zero eps ->
    le (abs (sumf f)) (plus (sumf (fun s : S => abs (f s))) eps).

(* Absolute-value nonnegativity localization (le zero a implies abs a = a) *)
Hypothesis abs_ge_zero_req : forall a : Real, le zero a -> req (abs a) a.

(* Kernel: any pointwise nonnegative kernel (the interface twin of the
   library kernel rsq_u_r_kernel; its nonnegativity and row-normalization
   premises are already carried in-library by uabp7we_rkern_nonneg) *)
Variable K : S -> S -> Real.
Hypothesis K_nonneg : forall s s' : S, le zero (K s s').

(* Contraction data: delta and delta < 1 (same slots as the library copy) *)
Variable delta : Real.
Variable delta_lt_one : lt delta one.

Let omd : Real := req_minus one delta.

(* Step operator: the interfaced twin of the library u_step
   (sumf applied to mult by the transition); the decomposition premise
   step_decomp is same-shaped as the rsq_u_step_decomp slot; the body
   needs no re-proof. *)
Variable u : S -> Real.
Variable step : (S -> Real) -> S -> Real.
Hypothesis step_decomp : forall (mu : S -> Real) (s' : S),
  req (sumf mu) one ->
  req (step mu s')
      (plus (mult delta (u s'))
            (mult omd (sumf (fun s : S => mult (mu s) (K s s'))))).

(* ============ Member 1: the single-eps margin tool ============ *)
(* The per-eps weakening of le a b: an eps margin added on the right end
   (each chain member passes from the margin-free conclusion to its
   per-eps form; the generic tool is the left Or branch of lt_le_iff). *)
Lemma ua7c_le_plus_eps_r : forall (a b eps : Real),
  le a b -> lt zero eps -> le a (plus b eps).
Proof.
  intros a b eps Hab Heps.
  exact (le_trans a b (plus b eps) Hab
           (req_le_plus_nonneg_r b eps (lt_le_iff zero eps (inl Heps)))).
Qed.

(* ============ Member 2: scalar distribution over a per-eps bound ============ *)
(* Multiplication by a nonnegative scalar c distributes the per-eps bound
   a <= b + eps into c*a <= c*b + c*eps: the distribution kernel used by
   members 4 and 5 for the omd scaling.
   Proof path: req_le_mult_compat_r order preservation under scaling plus
   distrib, with le_id_r re-ending the chain. *)
Lemma ua7c_mult_le_plus_distr_r : forall (c a b eps : Real),
  le zero c -> le a (plus b eps) ->
  le (mult c a) (plus (mult c b) (mult c eps)).
Proof.
  intros c a b eps Hc Hab.
  exact (le_id_r (mult c a)
                 (mult c (plus b eps))
                 (plus (mult c b) (mult c eps))
                 (distrib c b eps)
                 (req_le_mult_compat_r c a (plus b eps) Hc Hab)).
Qed.

(* ============ Member 3: the chain-root row inequality in per-eps form
   (direct instantiation of the sibling section) ============ *)
(* The per-eps twin of the rsq_u_abs_row shape: the sibling exit core
   uabp7we_abs_row_eps_absK instantiated with all arguments explicit;
   this section's premises line up slot by slot. *)
Lemma ua7c_abs_row_eps : forall (f : S -> Real) (s' : S) (eps : Real),
  lt zero eps ->
  le (abs (sumf (fun s : S => mult (f s) (K s s'))))
     (plus (sumf (fun s : S => mult (abs (f s)) (K s s'))) eps).
Proof.
  intros f s' eps Heps.
  exact (@uabp7we_abs_row_eps_absK S sumf sum_ext abs_sum_le_eps_h
           K K_nonneg abs_ge_zero_req f s' eps Heps).
Qed.

(* ============ Member 4: the pointwise step-contrast bound, per-eps form
   (the Hpt branch) ============ *)
(* The per-eps twin of the Hpt branch of rsq_u_tv_contraction: the step
   contrast bound closes at the row sum scaled by omd plus the margin
   omd*eps. Proof path: the step-contrast decomposition req chain
   (reqd_minus_compat, req_minus_plus_congr_l, req_minus_factor, the
   reqd_sum_minus inversion, sum_ext, req_minus_factor_pt -- pure req
   algebra, no triangle inequality), then req_abs_compat, abs_mult and
   abs_ge_zero_req swap the absolute values in, and the end closes by
   member 3 through member 2. This is the largest rung reachable at this
   boundary; see the header note for the full summation-level form. *)
Lemma ua7c_hpt_eps : forall (mu nu : S -> Real) (s' : S) (eps : Real),
  req (sumf mu) one -> req (sumf nu) one -> lt zero eps ->
  le (abs (req_minus (step mu s') (step nu s')))
     (plus (mult omd (sumf (fun s : S =>
              mult (abs (req_minus (mu s) (nu s))) (K s s'))))
           (mult omd eps)).
Proof.
  intros mu nu s' eps Hmu Hnu Heps.
  assert (Hge : le zero omd).
  { exact (req_le_minus_nonneg delta one (lt_le_iff _ _ (inl delta_lt_one))). }
  assert (Hd : req (req_minus (step mu s') (step nu s'))
                   (mult omd (sumf (fun s : S =>
                      mult (req_minus (mu s) (nu s)) (K s s'))))).
  { apply (req_trans (req_minus (step mu s') (step nu s'))
             (req_minus (plus (mult delta (u s'))
                              (mult omd (sumf (fun s : S => mult (mu s) (K s s')))))
                        (plus (mult delta (u s'))
                              (mult omd (sumf (fun s : S => mult (nu s) (K s s')))))) _).
    - exact (reqd_minus_compat (step mu s')
                (plus (mult delta (u s'))
                      (mult omd (sumf (fun s : S => mult (mu s) (K s s')))))
                (step nu s')
                (plus (mult delta (u s'))
                      (mult omd (sumf (fun s : S => mult (nu s) (K s s')))))
                (step_decomp mu s' Hmu) (step_decomp nu s' Hnu)).
    - apply (req_trans _ (req_minus (mult omd
                (sumf (fun s : S => mult (mu s) (K s s'))))
                (mult omd (sumf (fun s : S => mult (nu s) (K s s'))))) _).
      + exact (req_minus_plus_congr_l (mult delta (u s'))
                  (mult omd (sumf (fun s : S => mult (mu s) (K s s'))))
                  (mult omd (sumf (fun s : S => mult (nu s) (K s s'))))).
      + apply (req_trans _ (mult omd (req_minus
                  (sumf (fun s : S => mult (mu s) (K s s')))
                  (sumf (fun s : S => mult (nu s) (K s s'))))) _).
        * exact (req_minus_factor omd
                    (sumf (fun s : S => mult (mu s) (K s s')))
                    (sumf (fun s : S => mult (nu s) (K s s')))).
        * apply (req_mult_compat omd omd
                     (req_minus (sumf (fun s : S => mult (mu s) (K s s')))
                                (sumf (fun s : S => mult (nu s) (K s s'))))
                     (sumf (fun s : S =>
                        mult (req_minus (mu s) (nu s)) (K s s')))
                     (req_refl omd)).
          apply (req_trans (req_minus (sumf (fun s : S => mult (mu s) (K s s')))
                                      (sumf (fun s : S => mult (nu s) (K s s'))))
                           (sumf (fun s : S =>
                              req_minus (mult (mu s) (K s s'))
                                        (mult (nu s) (K s s')))) _).
          -- exact (req_sym _ _
                      (sum_minus (fun s : S => mult (mu s) (K s s'))
                                 (fun s : S => mult (nu s) (K s s')))).
          -- exact (sum_ext (fun s : S =>
                   req_minus (mult (mu s) (K s s')) (mult (nu s) (K s s')))
                            (fun s : S => mult (req_minus (mu s) (nu s)) (K s s'))
                            (fun s : S => req_minus_factor_pt (mu s) (nu s) (K s s'))). }
  apply (le_id_l (abs (req_minus (step mu s') (step nu s')))
                 (mult omd (abs (sumf (fun s : S =>
                    mult (req_minus (mu s) (nu s)) (K s s')))))
                 (plus (mult omd (sumf (fun s : S =>
                    mult (abs (req_minus (mu s) (nu s))) (K s s'))))
                       (mult omd eps))).
  - apply (req_trans (abs (req_minus (step mu s') (step nu s')))
                     (abs (mult omd (sumf (fun s : S =>
                        mult (req_minus (mu s) (nu s)) (K s s'))))) _).
    + exact (req_abs_compat (req_minus (step mu s') (step nu s'))
                (mult omd (sumf (fun s : S =>
                   mult (req_minus (mu s) (nu s)) (K s s')))) Hd).
    + exact (req_trans (abs (mult omd (sumf (fun s : S =>
                 mult (req_minus (mu s) (nu s)) (K s s')))))
            (mult (abs omd) (abs (sumf (fun s : S =>
               mult (req_minus (mu s) (nu s)) (K s s'))))) _
            (abs_mult omd (sumf (fun s : S =>
               mult (req_minus (mu s) (nu s)) (K s s'))))
            (req_mult_compat (abs omd) omd
               (abs (sumf (fun s : S => mult (req_minus (mu s) (nu s)) (K s s'))))
               (abs (sumf (fun s : S => mult (req_minus (mu s) (nu s)) (K s s'))))
               (abs_ge_zero_req omd Hge) (req_refl _))).
  - exact (ua7c_mult_le_plus_distr_r omd
             (abs (sumf (fun s : S => mult (req_minus (mu s) (nu s)) (K s s'))))
             (sumf (fun s : S => mult (abs (req_minus (mu s) (nu s))) (K s s')))
             eps Hge
             (ua7c_abs_row_eps (fun s : S => req_minus (mu s) (nu s)) s' eps Heps)).
Qed.

(* ============ Member 5: the two-step budget composition core (the
   recursion-step twin of tv_iter) ============ *)
(* The composition form of the recursion step of rsq_u_tv_iter (one
   contraction step against the rate-scaled budget) under a per-eps
   budget: two step budgets eps1, eps2 compose into
   plus (rate^2 * base) (plus (rate*eps1) eps2).
   Proof path: member 2 (rate-scaled budget distribution), le_plus_compat
   with a shared right addend, plus_assoc and le_id_r re-ending. The full
   n-step close still needs the finite-world route; only the two-step
   composition core is carried here. *)
Let inv_two : Real := inv_pos (plus one one) req_two_pos.
Let tvq (mu nu : S -> Real) : Real :=
  mult inv_two (sumf (fun s : S => abs (req_minus (mu s) (nu s)))).

Lemma ua7c_budget_compose : forall (mu nu : S -> Real) (eps1 eps2 : Real),
  le zero omd ->
  le (tvq (step mu) (step nu)) (plus (mult omd (tvq mu nu)) eps1) ->
  le (tvq (step (step mu)) (step (step nu)))
     (plus (mult omd (tvq (step mu) (step nu))) eps2) ->
  le (tvq (step (step mu)) (step (step nu)))
     (plus (mult (mult omd omd) (tvq mu nu)) (plus (mult omd eps1) eps2)).
Proof.
  intros mu nu eps1 eps2 Hge H1 H2.
  assert (Hsc : le (mult omd (tvq (step mu) (step nu)))
                   (plus (mult (mult omd omd) (tvq mu nu)) (mult omd eps1))).
  { exact (le_id_r (mult omd (tvq (step mu) (step nu)))
                   (plus (mult omd (mult omd (tvq mu nu))) (mult omd eps1))
                   (plus (mult (mult omd omd) (tvq mu nu)) (mult omd eps1))
                   (req_plus_compat (mult omd (mult omd (tvq mu nu)))
                                    (mult (mult omd omd) (tvq mu nu))
                                    (mult omd eps1) (mult omd eps1)
                                    (mult_assoc omd omd (tvq mu nu))
                                    (req_refl (mult omd eps1)))
                   (ua7c_mult_le_plus_distr_r omd (tvq (step mu) (step nu))
                      (mult omd (tvq mu nu)) eps1 Hge H1)). }
  apply (le_trans (tvq (step (step mu)) (step (step nu)))
                  (plus (plus (mult (mult omd omd) (tvq mu nu)) (mult omd eps1)) eps2)
                  (plus (mult (mult omd omd) (tvq mu nu)) (plus (mult omd eps1) eps2))).
  - exact (le_trans (tvq (step (step mu)) (step (step nu)))
                    (plus (mult omd (tvq (step mu) (step nu))) eps2)
                    (plus (plus (mult (mult omd omd) (tvq mu nu)) (mult omd eps1)) eps2)
                    H2
                    (le_plus_compat (mult omd (tvq (step mu) (step nu)))
                                    (plus (mult (mult omd omd) (tvq mu nu)) (mult omd eps1))
                                    eps2 eps2 Hsc (le_refl eps2))).
  - exact (le_id_l (plus (plus (mult (mult omd omd) (tvq mu nu)) (mult omd eps1)) eps2)
                   (plus (mult (mult omd omd) (tvq mu nu)) (plus (mult omd eps1) eps2))
                   (plus (mult (mult omd omd) (tvq mu nu)) (plus (mult omd eps1) eps2))
                   (req_sym (plus (mult (mult omd omd) (tvq mu nu))
                                  (plus (mult omd eps1) eps2))
                            (plus (plus (mult (mult omd omd) (tvq mu nu)) (mult omd eps1)) eps2)
                            (plus_assoc (mult (mult omd omd) (tvq mu nu)) (mult omd eps1) eps2))
                   (le_refl (plus (mult (mult omd omd) (tvq mu nu)) (plus (mult omd eps1) eps2)))).
Qed.

End WallEpsChainA.

(* ============ Carrier supply section for the four premise slots (slot by slot) ============

   sum_ext/sum_linear/sum_add/abs_sum_le_eps_h are interface obligations of
   the abstract summation operator sumf; this section supplies same-shape
   statements slot by slot on the finite-sum carrier csm_sumf S0 enum
   (the enumerated list fold, UpReqConcSoftmax). Supply anchors:
   cms_sum_ext/cms_sum_linear/cms_sum_add (ConcMixSelFeed) and
   csm_abs_sum_le_eps (UpReqConcSoftmax, already imported here).
   The abstract premise slots keep zero signature changes. *)

Section WallEpsChainSupply.
Variable S0 : Set.
Variable enum : list S0.

(* Slot sum_ext: extensional summation (cms_sum_ext S0 enum, fully applied) *)
Theorem ua7c_sum_ext_supply : forall (f g : S0 -> Real),
  (forall s : S0, req (f s) (g s)) ->
  req (csm_sumf S0 enum f) (csm_sumf S0 enum g).
Proof. exact (cms_sum_ext S0 enum). Qed.

(* Slot sum_linear: scalar extraction (cms_sum_linear S0 enum, fully applied) *)
Theorem ua7c_sum_linear_supply : forall (a : Real) (f : S0 -> Real),
  req (csm_sumf S0 enum (fun s : S0 => mult a (f s)))
      (mult a (csm_sumf S0 enum f)).
Proof. exact (cms_sum_linear S0 enum). Qed.

(* Slot sum_add: pointwise addition distribution (cms_sum_add S0 enum) *)
Theorem ua7c_sum_add_supply : forall (f g : S0 -> Real),
  req (csm_sumf S0 enum (fun s : S0 => plus (f s) (g s)))
      (plus (csm_sumf S0 enum f) (csm_sumf S0 enum g)).
Proof. exact (cms_sum_add S0 enum). Qed.

(* Slot abs_sum_le_eps_h: per-eps triangle (csm_abs_sum_le_eps S0 enum) *)
Theorem ua7c_abs_sum_le_eps_supply : forall (f : S0 -> Real) (eps : Real),
  lt zero eps ->
  le (abs (csm_sumf S0 enum f))
     (plus (csm_sumf S0 enum (fun s : S0 => abs (f s))) eps).
Proof. exact (csm_abs_sum_le_eps S0 enum). Qed.

End WallEpsChainSupply.

(* ============ Assumption audit (one Print Assumptions per member) ============ *)
Print Assumptions uabp7we_sumd_twopt.
Print Assumptions uabp7we_csm_eps_twopt.
Print Assumptions uabp7we_twopt_mixed_sign.
Print Assumptions uabp7we_abs_row_eps_absK.
Print Assumptions uabp7we_rkern_nonneg.
Print Assumptions uabp7we_abs_row_eps.
Print Assumptions uabp7we_sum_ext_supply.
Print Assumptions uabp7we_abs_sum_le_eps_supply.
Print Assumptions uabp7we_minorization_supply.
Print Assumptions ua7c_le_plus_eps_r.
Print Assumptions ua7c_mult_le_plus_distr_r.
Print Assumptions ua7c_abs_row_eps.
Print Assumptions ua7c_hpt_eps.
Print Assumptions ua7c_budget_compose.
Print Assumptions ua7c_sum_ext_supply.
Print Assumptions ua7c_sum_linear_supply.
Print Assumptions ua7c_sum_add_supply.
Print Assumptions ua7c_abs_sum_le_eps_supply.
