(* ========================================================================= *)
(* Module   : SupKLMonoCompose                                              *)
(* Mission. Monotonicity and composition arithmetic for simplex-KL       *)
(*            policy iteration on the set-carried Cauchy reals: (1)      *)
(*            positivity left-factor multiplication; (2) simplex KL     *)
(*            bound sum_s kl(p_s||q_s) <= log(1/m) for 0<m<=q_s; (3)     *)
(*            base^t <= 1 for 0<=base<=1; (4) a*c <=_B b*c under        *)
(*            a <=_B b, 0 <=_B c, 0<a, b<=1, c<=L, 0<L; (5)              *)
(*            kappa^{t1}*KL_0 <=_B kappa^t*KL_0, t<=t1, KL_0<=L, 0<L.    *)
(* Dependencies. S01_BaseRing (NatLe, Set-level And/Or),                 *)
(*            S02_CauchyComplete (Real, real_lt/le/eq, ring laws,        *)
(*            real_eq_trans), S03_QExp (real_inv_pos),                   *)
(*            S06_DiffSamplingGibbs (NatLt), S07_RealSetoidExpLog        *)
(*            (Module RealSetoid, mult/log laws), S08_RealMainlineDPO    *)
(*            (real_list_sum, real_kl_term), S09_EntropyReal,            *)
(*            S14_B5BatchBlock (real_log_le_mono), UpRealLeB,            *)
(*            UpRealLeB2, G07_KLWall, UpReqGeomD, UpReqGeomIter;         *)
(*            Stdlib List.                                               *)
(* References. Set order carriers real_lt/real_le (S02:582/586);         *)
(*            Bishop real_le_b (UpRealLeB:55); QltT (S02:150); RealSetoid. *)
(* Constructivity. Every statement face is Set-typed (sigT/sum           *)
(*            order certificates; real_le_b a Set-level forall):         *)
(*            conclusions are Set-carried, so all six proofs close       *)
(*            Defined (transparent, extractable); zero Qed (no           *)
(*            pure-Prop bridge statement here). sigT embeds only as      *)
(*            the Cauchy-certificate mirrors with boolean QltT; zero     *)
(*            Prop in any carrier; zero axioms/admits/classical.         *)
(* Build. rocq c -native-compiler no -q -Q <Set Live world root> ""   *)
(*            SupKLMonoCompose.v (single shot; Print Assumptions audit). *)
(* ========================================================================= *)

From Stdlib Require Import List.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S14_B5BatchBlock.
Require Import UpRealLeB.
Require Import UpRealLeB2.
Require Import G07_KLWall.
Require Import UpReqGeomD.
Require Import UpReqGeomIter.

(* ============================================================ *)
(* Section 1: left-factor strict-positivity multiplication       *)
(* monotonicity (Or-encoded real_le, direct form).               *)
(* 0 < c, a <= b implies c*a <= c*b: the library monotonicity    *)
(* lemma real_le_mult_compat is the right-factor version; two    *)
(* commutativity rewrites move the factor across.                *)
(* ============================================================ *)

Lemma skb_le_mult_compat_l : forall a b c : Real,
  real_lt real_zero c -> real_le a b ->
  real_le (real_mult c a) (real_mult c b).
Proof.
  intros a b c Hc Hab.
  assert (Hrc : real_le (real_mult a c) (real_mult b c)).
  { exact (real_le_mult_compat a b c Hc Hab). }
  apply (real_le_trans (real_mult c a) (real_mult a c) (real_mult c b)).
  - apply (RealSetoid.real_eq_le (real_mult c a) (real_mult a c)).
    exact (real_mult_comm c a).
  - apply (real_le_trans (real_mult a c) (real_mult b c) (real_mult c b)).
    + exact Hrc.
    + apply (RealSetoid.real_eq_le (real_mult b c) (real_mult c b)).
      exact (real_mult_comm b c).
Defined.

(* ============================================================ *)
(* Section 2: the simplex supremum KL bound.                     *)
(* sum_s kl(p_s||q_s) <= log(1/m): m is a pointwise lower bound  *)
(* of q with 0 < m, and p sums to one.                           *)
(* ============================================================ *)

Theorem skb_sup_kl_log_inv_min :
  forall (X : Type) (l : list X) (p q : X -> Real)
    (Hp : forall s : X, real_lt real_zero (p s))
    (Hq : forall s : X, real_lt real_zero (q s))
    (Hp1 : forall s : X, real_le (p s) real_one)
    (Hnormp : real_eq (real_list_sum X p l) real_one)
    (m : Real)
    (Hm : forall s : X, real_le m (q s))
    (Hmpos : real_lt real_zero m),
  real_le
    (real_list_sum X
       (fun s : X => real_kl_term (p s) (q s) (Hp s) (Hq s)) l)
    (real_log_inv m Hmpos).
Proof.
  intros X l p q Hp Hq Hp1 Hnormp m Hm Hmpos.
  (* Pointwise main chain.                                   *)
  assert (Hpt : forall s : X,
    real_le (real_kl_term (p s) (q s) (Hp s) (Hq s))
            (real_mult (p s) (real_log_inv m Hmpos))).
  { intro s.
    (* The proof arguments of real_log are used structurally by   *)
    (* the log construction, so a fresh assert-bound variable      *)
    (* would not be convertible with the inline kl_term term;      *)
    (* pose (let-binding) makes Hqpinv zeta-fold back to the full  *)
    (* real_mult_positive form, matching the delta expansion of    *)
    (* real_kl_term.                                               *)
    pose (Hpinv := real_inv_pos_pos (p s) (Hp s)).
    pose (Hqpinv := real_mult_positive (q s) (real_inv_pos (p s) (Hp s))
               (Hq s) Hpinv).
    (* Step 1: m*(p s) <= m*1 == m <= q s. *)
    assert (Hmp1 : real_le (real_mult m (p s)) (real_mult m real_one)).
    { exact (skb_le_mult_compat_l (p s) real_one m Hmpos (Hp1 s)). }
    assert (Hmp2 : real_le (real_mult m (p s)) m).
    { apply (real_le_trans (real_mult m (p s)) (real_mult m real_one) m).
      - exact Hmp1.
      - apply (RealSetoid.real_eq_le (real_mult m real_one) m).
        exact (real_mult_one m). }
    assert (Hmp3 : real_le (real_mult m (p s)) (q s)).
    { apply (real_le_trans (real_mult m (p s)) m (q s)).
      - exact Hmp2.
      - exact (Hm s). }
    (* Step 2: multiply by inv(p s) > 0; the left side is exactly  *)
    (* m, so m <= q s * inv(p s).                                  *)
    assert (Hdiv : real_le
             (real_mult (real_mult m (p s)) (real_inv_pos (p s) (Hp s)))
             (real_mult (q s) (real_inv_pos (p s) (Hp s)))).
    { exact (real_le_mult_compat (real_mult m (p s)) (q s)
               (real_inv_pos (p s) (Hp s)) Hpinv Hmp3). }
    assert (Hid : real_eq
             (real_mult (real_mult m (p s)) (real_inv_pos (p s) (Hp s))) m).
    { apply (real_eq_trans
               (real_mult (real_mult m (p s)) (real_inv_pos (p s) (Hp s)))
               (real_mult m (real_mult (p s) (real_inv_pos (p s) (Hp s))))
               m).
      - apply (real_eq_sym
                 (real_mult m (real_mult (p s) (real_inv_pos (p s) (Hp s))))
                 (real_mult (real_mult m (p s))
                    (real_inv_pos (p s) (Hp s)))).
        exact (real_mult_assoc m (p s) (real_inv_pos (p s) (Hp s))).
      - apply (real_eq_trans
                 (real_mult m (real_mult (p s) (real_inv_pos (p s) (Hp s))))
                 (real_mult m real_one) m).
        + apply (RealSetoid.real_eq_mult_compat m
                   (real_mult (p s) (real_inv_pos (p s) (Hp s))) m real_one).
          * apply real_eq_refl.
          * exact (real_inv_pos_correct (p s) (Hp s)).
        + exact (real_mult_one m). }
    assert (Hmle : real_le m (real_mult (q s) (real_inv_pos (p s) (Hp s)))).
    { apply (real_le_trans m
               (real_mult (real_mult m (p s)) (real_inv_pos (p s) (Hp s)))
               (real_mult (q s) (real_inv_pos (p s) (Hp s)))).
      - apply (RealSetoid.real_eq_le m
                 (real_mult (real_mult m (p s))
                    (real_inv_pos (p s) (Hp s)))).
        exact (real_eq_sym (real_mult (real_mult m (p s))
                 (real_inv_pos (p s) (Hp s))) m Hid).
      - exact Hdiv. }
    (* Step 3: log monotonicity in the le form, flipped by opp.    *)
    assert (Hlog : real_le (real_log m Hmpos)
                     (real_log (real_mult (q s) (real_inv_pos (p s) (Hp s)))
                               Hqpinv)).
    { exact (real_log_le_mono m
               (real_mult (q s) (real_inv_pos (p s) (Hp s)))
               Hmpos Hqpinv Hmle). }
    assert (Hopplem : real_le
             (real_opp (real_log
                 (real_mult (q s) (real_inv_pos (p s) (Hp s))) Hqpinv))
             (real_opp (real_log m Hmpos))).
    { exact (real_opp_le_compat (real_log m Hmpos)
               (real_log (real_mult (q s) (real_inv_pos (p s) (Hp s)))
                 Hqpinv) Hlog). }
    (* Step 4: multiply by p s > 0 for the pointwise bound; the    *)
    (* delta expansion of real_kl_term is used inline, so the log  *)
    (* proof argument must be the full real_mult_positive form     *)
    (* (no intermediate assert-bound copy).                        *)
    exact (skb_le_mult_compat_l
             (real_opp (real_log
                 (real_mult (q s) (real_inv_pos (p s) (Hp s))) Hqpinv))
             (real_opp (real_log m Hmpos))
             (p s) (Hp s) Hopplem). }
  (* Summation stage. *)
  apply (real_le_trans
           (real_list_sum X
              (fun s : X => real_kl_term (p s) (q s) (Hp s) (Hq s)) l)
           (real_list_sum X
              (fun s : X => real_mult (p s) (real_log_inv m Hmpos)) l)
           (real_log_inv m Hmpos)).
  - apply (real_list_sum_le X
             (fun s : X => real_kl_term (p s) (q s) (Hp s) (Hq s))
             (fun s : X => real_mult (p s) (real_log_inv m Hmpos)) l).
    exact Hpt.
  (* sum(p*L) == L*sum(p) == L*1 == L. *)
  - apply (RealSetoid.real_eq_le
             (real_list_sum X
                (fun s : X => real_mult (p s) (real_log_inv m Hmpos)) l)
             (real_log_inv m Hmpos)).
    apply (real_eq_trans
             (real_list_sum X
                (fun s : X => real_mult (p s) (real_log_inv m Hmpos)) l)
             (real_mult (real_log_inv m Hmpos) (real_list_sum X p l))
             (real_log_inv m Hmpos)).
    + exact (real_list_sum_linear_r X (real_log_inv m Hmpos) p l).
    + apply (real_eq_trans
               (real_mult (real_log_inv m Hmpos) (real_list_sum X p l))
               (real_mult (real_log_inv m Hmpos) real_one)
               (real_log_inv m Hmpos)).
      * apply (RealSetoid.real_eq_mult_compat (real_log_inv m Hmpos)
                 (real_list_sum X p l) (real_log_inv m Hmpos) real_one).
        -- apply real_eq_refl.
        -- exact Hnormp.
      * exact (real_mult_one (real_log_inv m Hmpos)).
Defined.

(* ============================================================ *)
(* Section 3: the Or-form unit power bound (b <= 1 supply face;  *)
(* the power face only carries the B-form <=_B 1 unit bound,     *)
(* while the per-eps composer needs the Or form; by induction,   *)
(* base*base^m <= base*1 == base <= 1).                          *)
(* ============================================================ *)

Lemma skm_powb_le_one_or : forall (base : Real) (t : nat),
  real_le real_zero base -> real_le base real_one ->
  real_le (powb_pow base t) real_one.
Proof.
  intros base t H0 H1. induction t as [| m IH].
  - cbn [powb_pow]. apply real_le_refl.
  - cbn [powb_pow].
    (* real_le_mult_compat_r concludes base*x <= base*1; the      *)
    (* remaining hop to x <= 1 is exactly H1, joined by trans.    *)
    apply (real_le_trans (real_mult base (powb_pow base m)) base real_one).
    + apply (RealSetoid.real_le_id_r (real_mult base (powb_pow base m))
               (real_mult base real_one) base).
      * apply real_mult_one.
      * exact (real_le_mult_compat_r base (powb_pow base m) real_one
                 H0 IH).
    + exact H1.
Defined.

(* ============================================================ *)
(* Section 4: the main composer: pure B-form factors with       *)
(* explicit upper-bound material.                                *)
(* a <=_B b, 0 <=_B c, 0 < a, b <= 1, c <= L, 0 < L imply        *)
(* a*c <=_B b*c.                                                 *)
(* ============================================================ *)

Theorem skm_le_b_mult_r_nonneg_bfree :
  forall a b c L : Real,
  real_le_b a b ->
  real_le_b real_zero c ->
  real_lt real_zero a ->
  real_le b real_one ->
  real_le c L ->
  real_lt real_zero L ->
  real_le_b (real_mult a c) (real_mult b c).
Proof.
  intros a b c L Hab Hc Ha Hb1 HcL HLpos.
  unfold real_le_b. intros eps Heps.
  (* Basic positivity facts and certificates. *)
  assert (H2 : real_lt real_zero (real_plus real_one real_one))
    by exact (real_plus_positive real_one real_one
                real_lt_zero_one real_lt_zero_one).
  assert (H3 : real_lt real_zero
                 (real_plus (real_plus real_one real_one) real_one))
    by exact (real_plus_positive (real_plus real_one real_one)
                real_one H2 real_lt_zero_one).
  assert (H12 : real_lt real_one (real_plus real_one real_one)).
  { apply (RealSetoid.real_lt_id_l real_one
             (real_plus real_one real_zero)
             (real_plus real_one real_one)).
    - apply real_eq_sym. apply real_plus_zero.
    - exact (real_lt_plus_translate real_one real_zero
               real_one real_lt_zero_one). }
  set (M := real_plus (real_plus (real_plus real_one real_one)
                  real_one) eps).
  assert (HMpos : real_lt real_zero M)
    by exact (real_plus_positive (real_plus (real_plus real_one real_one)
                                 real_one) eps H3 Heps).
  assert (HMinv : real_lt real_zero (real_inv_pos M HMpos))
    by exact (real_inv_pos_pos M HMpos).
  assert (H3ltM : real_lt
    (real_plus (real_plus real_one real_one) real_one) M).
  { apply (RealSetoid.real_lt_id_l
             (real_plus (real_plus real_one real_one) real_one)
             (real_plus (real_plus (real_plus real_one real_one)
                real_one) real_zero) M).
    - apply real_eq_sym. apply real_plus_zero.
    - apply (RealSetoid.real_lt_id_r
               (real_plus (real_plus (real_plus real_one real_one)
                  real_one) real_zero)
               (real_plus (real_plus (real_plus real_one real_one)
                  real_one) eps) M).
      + apply real_eq_refl.
      + exact (real_lt_plus_translate
                 (real_plus (real_plus real_one real_one)
                    real_one) real_zero eps Heps). }
  assert (HepsleM : real_le eps M).
  { apply (RealSetoid.real_le_id_l eps (real_plus eps real_zero) M).
    - apply real_eq_sym. apply real_plus_zero.
    - apply (RealSetoid.real_lt_le_iff_req
               (real_plus eps real_zero) M).
      left.
      apply (RealSetoid.real_lt_id_r (real_plus eps real_zero)
                 (real_plus eps (real_plus (real_plus real_one real_one)
                    real_one)) M).
      + apply real_plus_comm.
      + exact (real_lt_plus_translate eps real_zero
                 (real_plus (real_plus real_one real_one) real_one) H3). }
  set (X := real_mult eps (real_inv_pos M HMpos)).
  assert (HXpos : real_lt real_zero X)
    by exact (real_mult_positive eps (real_inv_pos M HMpos) Heps HMinv).
  assert (HXle1 : real_le X real_one).
  { apply (RealSetoid.real_le_id_r X (real_mult M (real_inv_pos M HMpos))
             real_one).
    - exact (real_inv_pos_correct M HMpos).
    - exact (real_le_mult_compat eps M (real_inv_pos M HMpos)
               HMinv HepsleM). }
  assert (HXle : real_le real_zero X)
    by exact (RealSetoid.real_lt_le_iff_req real_zero X (inl HXpos)).
  set (L2 := real_plus L (real_plus real_one real_one)).
  assert (HL2 : real_lt real_zero L2)
    by exact (real_plus_positive L (real_plus real_one real_one)
                HLpos H2).
  assert (HL2inv : real_lt real_zero (real_inv_pos L2 HL2))
    by exact (real_inv_pos_pos L2 HL2).
  assert (Hinvle1 : real_le (real_inv_pos L2 HL2) real_one).
  { apply (RealSetoid.real_le_id_r (real_inv_pos L2 HL2)
             (real_mult L2 (real_inv_pos L2 HL2)) real_one).
    - exact (real_inv_pos_correct L2 HL2).
    - apply (RealSetoid.real_le_id_l (real_inv_pos L2 HL2)
               (real_mult real_one (real_inv_pos L2 HL2))
               (real_mult L2 (real_inv_pos L2 HL2))).
      + exact (real_eq_trans (real_inv_pos L2 HL2)
                 (real_mult (real_inv_pos L2 HL2) real_one)
                 (real_mult real_one (real_inv_pos L2 HL2))
                 (real_eq_sym _ _ (real_mult_one (real_inv_pos L2 HL2)))
                 (real_mult_comm (real_inv_pos L2 HL2) real_one)).
      + apply (real_le_mult_compat real_one L2 (real_inv_pos L2 HL2)
                 HL2inv).
        apply (real_le_trans real_one (real_plus real_one L) L2).
        * exact (RealSetoid.real_le_id_l real_one
                   (real_plus real_one real_zero) (real_plus real_one L)
                   (real_eq_sym _ _ (real_plus_zero real_one))
                   (RealSetoid.real_lt_le_iff_req (real_plus real_one real_zero)
                      (real_plus real_one L)
                      (inl (real_lt_plus_translate real_one real_zero L
                              HLpos)))).
        * exact (RealSetoid.real_lt_le_iff_req (real_plus real_one L) L2
                   (inl (RealSetoid.real_lt_id_l (real_plus real_one L)
                           (real_plus L real_one) L2
                           (real_plus_comm real_one L)
                           (real_lt_plus_translate L real_one
                              (real_plus real_one real_one) H12)))). }
  set (eta := real_mult X (real_inv_pos L2 HL2)).
  assert (Hetapos : real_lt real_zero eta)
    by exact (real_mult_positive X (real_inv_pos L2 HL2) HXpos HL2inv).
  assert (Hetale : real_le real_zero eta)
    by exact (RealSetoid.real_lt_le_iff_req real_zero eta (inl Hetapos)).
  (* Exact equality core: eta*(L+2) == X. *)
  assert (HetaL2 : real_eq (real_mult eta L2) X).
  { apply (real_eq_trans _ (real_mult X (real_mult (real_inv_pos L2 HL2)
                                       L2)) _).
    - exact (real_eq_sym
               (real_mult X (real_mult (real_inv_pos L2 HL2) L2))
               (real_mult (real_mult X (real_inv_pos L2 HL2)) L2)
               (real_mult_assoc X (real_inv_pos L2 HL2) L2)).
    - exact (real_eq_trans
               (real_mult X (real_mult (real_inv_pos L2 HL2) L2))
               (real_mult X real_one) X
               (RealSetoid.real_eq_mult_compat X
                  (real_mult (real_inv_pos L2 HL2) L2) X real_one
                  (real_eq_refl X)
                  (real_eq_trans (real_mult (real_inv_pos L2 HL2) L2)
                     (real_mult L2 (real_inv_pos L2 HL2)) real_one
                     (real_mult_comm (real_inv_pos L2 HL2) L2)
                     (real_inv_pos_correct L2 HL2)))
               (real_mult_one X)). }
  assert (HetaXle : real_le eta X)
    by exact (RealSetoid.real_le_id_r
                (real_mult X (real_inv_pos L2 HL2))
                (real_mult X real_one) X
                (real_mult_one X)
                (real_le_mult_compat_r X (real_inv_pos L2 HL2) real_one
                   HXle Hinvle1)).
  assert (Hinvar : real_le (real_mult eta (real_inv_pos L2 HL2)) eta).
  { apply (RealSetoid.real_le_id_r
             (real_mult eta (real_inv_pos L2 HL2))
             (real_mult eta real_one) eta).
    - apply real_mult_one.
    - exact (real_le_mult_compat_r eta (real_inv_pos L2 HL2) real_one
               Hetale Hinvle1). }
  (* The three share bounds. *)
  (* (i) eta*c <= X. *)
  assert (Hi : real_le (real_mult eta c) X).
  { apply (real_le_trans (real_mult eta c) (real_mult eta L2) X).
    - apply (real_le_trans (real_mult eta c) (real_mult eta L)
               (real_mult eta L2)).
      + exact (real_le_mult_compat_r eta c L Hetale HcL).
      + apply (real_le_mult_compat_r eta L L2 Hetale).
        apply (real_le_trans L (real_plus L real_one) L2).
        * exact (RealSetoid.real_le_id_l L (real_plus L real_zero)
                   (real_plus L real_one)
                   (real_eq_sym _ _ (real_plus_zero L))
                   (RealSetoid.real_lt_le_iff_req (real_plus L real_zero)
                      (real_plus L real_one)
                      (inl (real_lt_plus_translate L real_zero real_one
                              real_lt_zero_one)))).
        * exact (RealSetoid.real_lt_le_iff_req (real_plus L real_one) L2
                   (inl (real_lt_plus_translate L real_one
                           (real_plus real_one real_one) H12))).
    - exact (RealSetoid.real_eq_le _ _ HetaL2). }
  (* (ii) b*eta <= X. *)
  assert (Hii : real_le (real_mult b eta) X).
  { apply (real_le_trans (real_mult b eta) (real_mult real_one eta) X).
    - exact (real_le_mult_compat b real_one eta Hetapos Hb1).
    - apply (real_le_trans (real_mult real_one eta) eta X).
      + apply (RealSetoid.real_le_id_l (real_mult real_one eta)
                 (real_mult eta real_one) eta).
        * apply real_mult_comm.
        * apply (RealSetoid.real_eq_le (real_mult eta real_one) eta).
          apply real_mult_one.
      + exact HetaXle. }
  (* (iii) eta*eta <= X: the cross term is absorbed exactly via *)
  (* inv(L+2), then the square contraction closes.              *)
  assert (Hetaeq : real_eq eta (real_mult X (real_inv_pos L2 HL2))).
  { assert (H1 : real_eq (real_mult eta real_one)
                    (real_mult eta (real_mult L2 (real_inv_pos L2 HL2)))).
    { apply (RealSetoid.real_eq_mult_compat eta real_one eta
               (real_mult L2 (real_inv_pos L2 HL2))).
      - apply real_eq_refl.
      - exact (real_eq_sym _ _ (real_inv_pos_correct L2 HL2)). }
    assert (Hq2 : real_eq (real_mult eta (real_mult L2 (real_inv_pos L2 HL2)))
                   (real_mult (real_mult eta L2) (real_inv_pos L2 HL2))).
    { exact (real_mult_assoc eta L2 (real_inv_pos L2 HL2)). }
    assert (Hq3 : real_eq (real_mult (real_mult eta L2) (real_inv_pos L2 HL2))
                   (real_mult X (real_inv_pos L2 HL2))).
    { apply (RealSetoid.real_eq_mult_compat (real_mult eta L2)
               (real_inv_pos L2 HL2) X (real_inv_pos L2 HL2)).
      - exact HetaL2.
      - apply real_eq_refl. }
    exact (real_eq_trans eta (real_mult eta real_one)
             (real_mult X (real_inv_pos L2 HL2))
             (real_eq_sym _ _ (real_mult_one eta))
             (real_eq_trans (real_mult eta real_one)
                (real_mult eta (real_mult L2 (real_inv_pos L2 HL2)))
                (real_mult X (real_inv_pos L2 HL2)) H1
                (real_eq_trans
                   (real_mult eta (real_mult L2 (real_inv_pos L2 HL2)))
                   (real_mult (real_mult eta L2) (real_inv_pos L2 HL2))
                   (real_mult X (real_inv_pos L2 HL2)) Hq2 Hq3))). }
  assert (Heta1 : real_le eta real_one).
  { apply (real_le_trans eta (real_mult X (real_inv_pos L2 HL2)) real_one).
    - exact (inr Hetaeq).
    - exact (real_le_trans (real_mult X (real_inv_pos L2 HL2))
               (real_mult X real_one) real_one
               (real_le_mult_compat_r X (real_inv_pos L2 HL2) real_one
                  HXle Hinvle1)
               (real_le_trans (real_mult X real_one) X real_one
                  (RealSetoid.real_le_id_l (real_mult X real_one) X X
                     (real_mult_one X) (real_le_refl X))
                  HXle1)). }
  assert (Hiii : real_le (real_mult eta eta) X).
  { apply (real_le_trans (real_mult eta eta) (real_mult eta real_one) X).
    - exact (real_le_mult_compat_r eta eta real_one Hetale Heta1).
    - exact (RealSetoid.real_le_id_l (real_mult eta real_one) eta X
               (real_mult_one eta) HetaXle). }
  (* Three-share sum and the squeeze. *)
  assert (Hsum : real_le
    (real_plus (real_plus (real_mult eta c) (real_mult b eta))
       (real_mult eta eta))
    (real_plus (real_plus X X) X)).
  { apply (real_le_plus_compat
             (real_plus (real_mult eta c) (real_mult b eta))
             (real_plus X X) (real_mult eta eta) X).
    - apply (real_le_plus_compat (real_mult eta c) X
               (real_mult b eta) X Hi Hii).
    - exact Hiii. }
  assert (H3X : real_lt (real_plus (real_plus X X) X) eps).
  { assert (HinvM1 : real_eq (real_mult (real_inv_pos M HMpos) M) real_one).
    { exact (real_eq_trans (real_mult (real_inv_pos M HMpos) M)
               (real_mult M (real_inv_pos M HMpos)) real_one
               (real_mult_comm (real_inv_pos M HMpos) M)
               (real_inv_pos_correct M HMpos)). }
    assert (Hd1 : real_eq (real_mult X (real_plus (real_plus real_one real_one) real_one))
                    (real_plus (real_mult X (real_plus real_one real_one))
                       (real_mult X real_one))).
    { exact (real_distrib X (real_plus real_one real_one) real_one). }
    assert (Hd2 : real_eq (real_mult X (real_plus real_one real_one))
                    (real_plus (real_mult X real_one) (real_mult X real_one))).
    { exact (real_distrib X real_one real_one). }
    assert (Hp1 : real_eq (real_plus (real_mult X (real_plus real_one real_one))
                         (real_mult X real_one))
                    (real_plus (real_plus (real_mult X real_one) (real_mult X real_one))
                       (real_mult X real_one))).
    { apply (RealSetoid.real_eq_plus_compat
               (real_mult X (real_plus real_one real_one)) (real_mult X real_one)
               (real_plus (real_mult X real_one) (real_mult X real_one))
               (real_mult X real_one)).
      - exact Hd2.
      - apply real_eq_refl. }
    assert (Hp2 : real_eq (real_plus (real_plus (real_mult X real_one)
                         (real_mult X real_one)) (real_mult X real_one))
                    (real_plus (real_plus X X) X)).
    { apply (RealSetoid.real_eq_plus_compat
               (real_plus (real_mult X real_one) (real_mult X real_one))
               (real_mult X real_one) (real_plus X X) X).
      - exact (RealSetoid.real_eq_plus_compat (real_mult X real_one)
                 (real_mult X real_one) X X
                 (real_mult_one X) (real_mult_one X)).
      - exact (real_mult_one X). }
    assert (He1 : real_eq (real_plus (real_plus X X) X)
                      (real_mult X (real_plus (real_plus real_one real_one) real_one))).
    { exact (real_eq_sym (real_mult X (real_plus (real_plus real_one real_one) real_one))
               (real_plus (real_plus X X) X)
               (real_eq_trans (real_mult X (real_plus (real_plus real_one real_one) real_one))
                  (real_plus (real_mult X (real_plus real_one real_one))
                     (real_mult X real_one))
                  (real_plus (real_plus X X) X) Hd1
                  (real_eq_trans _ _ _ Hp1 Hp2))). }
    apply (RealSetoid.real_lt_id_r
             (real_plus (real_plus X X) X)
             (real_mult X M) eps).
    - exact (real_eq_trans (real_mult X M)
               (real_mult eps (real_mult (real_inv_pos M HMpos) M)) eps
               (real_eq_sym _ _ (real_mult_assoc eps (real_inv_pos M HMpos) M))
               (real_eq_trans
                  (real_mult eps (real_mult (real_inv_pos M HMpos) M))
                  (real_mult eps real_one) eps
                  (RealSetoid.real_eq_mult_compat eps
                     (real_mult (real_inv_pos M HMpos) M) eps real_one
                     (real_eq_refl eps) HinvM1)
                  (real_mult_one eps))).
    - exact (RealSetoid.real_lt_id_l
               (real_plus (real_plus X X) X)
               (real_mult X (real_plus (real_plus real_one real_one) real_one))
               (real_mult X M)
               He1
               (real_mult_lt_compat_l
                  (real_plus (real_plus real_one real_one) real_one) M X
                  H3ltM HXpos)). }
  (* Main chain closure. *)
  assert (Hdist5 : real_eq
    (real_mult (real_plus b eta) (real_plus c eta))
    (real_plus (real_plus (real_mult b c) (real_mult eta c))
       (real_plus (real_mult b eta) (real_mult eta eta)))).
  { apply (real_eq_trans _
             (real_plus (real_mult (real_plus b eta) c)
                (real_mult (real_plus b eta) eta)) _).
    - apply real_distrib.
    - apply (RealSetoid.real_eq_plus_compat
               (real_mult (real_plus b eta) c)
               (real_mult (real_plus b eta) eta)
               (real_plus (real_mult b c) (real_mult eta c))
               (real_plus (real_mult b eta) (real_mult eta eta))).
      + exact (real_eq_trans (real_mult (real_plus b eta) c)
                   (real_plus (real_mult c b) (real_mult c eta))
                   (real_plus (real_mult b c) (real_mult eta c))
                   (real_eq_trans (real_mult (real_plus b eta) c)
                      (real_mult c (real_plus b eta))
                      (real_plus (real_mult c b) (real_mult c eta))
                      (real_mult_comm (real_plus b eta) c)
                      (real_distrib c b eta))
                   (RealSetoid.real_eq_plus_compat (real_mult c b)
                      (real_mult c eta) (real_mult b c) (real_mult eta c)
                      (real_eq_trans (real_mult c b) (real_mult b c)
                         (real_mult b c)
                         (real_mult_comm c b) (real_eq_refl (real_mult b c)))
                      (real_eq_trans (real_mult c eta) (real_mult eta c)
                         (real_mult eta c)
                         (real_mult_comm c eta)
                         (real_eq_refl (real_mult eta c))))).
      + exact (real_eq_trans (real_mult (real_plus b eta) eta)
                   (real_plus (real_mult eta b) (real_mult eta eta))
                   (real_plus (real_mult b eta) (real_mult eta eta))
                   (real_eq_trans (real_mult (real_plus b eta) eta)
                      (real_mult eta (real_plus b eta))
                      (real_plus (real_mult eta b) (real_mult eta eta))
                      (real_mult_comm (real_plus b eta) eta)
                      (real_distrib eta b eta))
                   (RealSetoid.real_eq_plus_compat (real_mult eta b)
                      (real_mult eta eta) (real_mult b eta)
                      (real_mult eta eta)
                      (real_eq_trans (real_mult eta b) (real_mult b eta)
                         (real_mult b eta)
                         (real_mult_comm eta b) (real_eq_refl (real_mult b eta)))
                      (real_eq_refl (real_mult eta eta)))). }
  assert (Hstep1lt : real_lt (real_mult a c)
    (real_mult a (real_plus c eta))).
  { apply (RealSetoid.real_lt_id_r (real_mult a c)
             (real_plus (real_mult a c) (real_mult a eta))
             (real_mult a (real_plus c eta))).
    - exact (real_eq_sym (real_mult a (real_plus c eta))
               (real_plus (real_mult a c) (real_mult a eta))
               (real_distrib a c eta)).
    - exact (real_lt_plus_r_zero (real_mult a c) (real_mult a eta)
                (real_mult_pos_compat a eta Ha Hetapos)). }
  assert (Hstep4 : real_lt (real_mult a (real_plus c eta))
    (real_mult (real_plus b eta) (real_plus c eta))).
  { exact (real_mult_lt_compat a (real_plus b eta) (real_plus c eta)
             (Hab eta Hetapos) (Hc eta Hetapos)). }
  assert (Hmain : real_lt (real_mult a c)
    (real_plus (real_plus (real_mult b c) (real_mult eta c))
       (real_plus (real_mult b eta) (real_mult eta eta)))).
  { exact (RealSetoid.real_lt_id_r (real_mult a c)
             (real_mult (real_plus b eta) (real_plus c eta))
             (real_plus (real_plus (real_mult b c) (real_mult eta c))
                (real_plus (real_mult b eta) (real_mult eta eta)))
             Hdist5 (real_lt_trans (real_mult a c)
                       (real_mult a (real_plus c eta))
                       (real_mult (real_plus b eta) (real_plus c eta))
                       Hstep1lt Hstep4)). }
  apply (real_lt_trans (real_mult a c)
           (real_plus (real_plus (real_mult b c) (real_mult eta c))
              (real_plus (real_mult b eta) (real_mult eta eta)))
           (real_plus (real_mult b c) eps)).
  - exact Hmain.
  - exact (real_eq_lt_lt
               (real_plus (real_plus (real_mult b c) (real_mult eta c))
                  (real_plus (real_mult b eta) (real_mult eta eta)))
               (real_plus (real_mult b c)
                  (real_plus (real_plus (real_mult eta c)
                     (real_mult b eta)) (real_mult eta eta)))
               (real_plus (real_mult b c) eps)
               (real_eq_trans
                  (real_plus (real_plus (real_mult b c) (real_mult eta c))
                     (real_plus (real_mult b eta) (real_mult eta eta)))
                  (real_plus (real_mult b c)
                     (real_plus (real_mult eta c)
                        (real_plus (real_mult b eta) (real_mult eta eta))))
                  (real_plus (real_mult b c)
                     (real_plus (real_plus (real_mult eta c)
                        (real_mult b eta)) (real_mult eta eta)))
                  (real_eq_sym
                     (real_plus (real_mult b c)
                        (real_plus (real_mult eta c)
                           (real_plus (real_mult b eta) (real_mult eta eta))))
                     (real_plus (real_plus (real_mult b c) (real_mult eta c))
                        (real_plus (real_mult b eta) (real_mult eta eta)))
                     (real_plus_assoc (real_mult b c) (real_mult eta c)
                        (real_plus (real_mult b eta) (real_mult eta eta))))
                  (RealSetoid.real_eq_plus_compat (real_mult b c)
                     (real_plus (real_mult eta c)
                        (real_plus (real_mult b eta) (real_mult eta eta)))
                     (real_mult b c)
                     (real_plus (real_plus (real_mult eta c)
                        (real_mult b eta)) (real_mult eta eta))
                     (real_eq_refl (real_mult b c))
                     (real_plus_assoc (real_mult eta c) (real_mult b eta)
                        (real_mult eta eta))))
                  (real_lt_plus_translate (real_mult b c)
                     (real_plus (real_plus (real_mult eta c)
                        (real_mult b eta)) (real_mult eta eta)) eps
                     (real_le_lt_trans
                        (real_plus (real_plus (real_mult eta c)
                           (real_mult b eta)) (real_mult eta eta))
                        (real_plus (real_plus X X) X) eps Hsum H3X))).
Defined.

(* ============================================================ *)
(* Section 5: KL-scenario instance: kappa^{t1} * KL_0 <=_B       *)
(* kappa^t * KL_0 (composition of Sections 3-4 with the B-form   *)
(* factor and the simplex-KL upper-bound material).              *)
(* ============================================================ *)

Lemma skm_pow_kl_mono_le_b_bfree :
  forall (n : nat) (r p : nat -> Real)
    (Hr : forall i : nat, real_lt real_zero (r i))
    (Hp : forall i : nat, real_lt real_zero (p i))
    (Hnormr : real_eq (geod_lsum n r) real_one)
    (Hnormp : real_eq (geod_lsum n p) real_one)
    (eta : Real) (Heta : real_lt real_zero eta)
    (Hlt1 : real_lt eta real_one)
    (t t1 : nat) (Hle : NatLe t t1)
    (L : Real)
    (Hkl0ub : real_le
                (geod_lsum n
                   (fun i : nat => real_kl_term (r i) (p i) (Hr i) (Hp i)))
                L)
    (HLpos : real_lt real_zero L),
  real_le_b
    (real_mult (powb_pow (real_plus real_one (real_opp eta)) t1)
               (geod_lsum n
                  (fun i : nat => real_kl_term (r i) (p i) (Hr i) (Hp i))))
    (real_mult (powb_pow (real_plus real_one (real_opp eta)) t)
               (geod_lsum n
                  (fun i : nat => real_kl_term (r i) (p i) (Hr i) (Hp i)))).
Proof.
  intros.
  exact (skm_le_b_mult_r_nonneg_bfree
           (powb_pow (real_plus real_one (real_opp eta)) t1)
           (powb_pow (real_plus real_one (real_opp eta)) t)
           (geod_lsum n
              (fun i : nat => real_kl_term (r i) (p i) (Hr i) (Hp i)))
           L
           (powb_one_minus_eta_mono_dec eta t t1 Heta Hlt1 Hle)
           (geodi_kl_nonneg_B n r p Hr Hp Hnormr Hnormp)
           (powb_pos_lt (real_plus real_one (real_opp eta)) t1
              (powb_one_minus_eta_pos eta Heta Hlt1))
           (skm_powb_le_one_or (real_plus real_one (real_opp eta)) t
              (RealSetoid.real_lt_le_iff_req real_zero
                 (real_plus real_one (real_opp eta))
                 (inl (powb_one_minus_eta_pos eta Heta Hlt1)))
              (powb_one_minus_eta_base_le_one eta Heta))
           Hkl0ub HLpos).
Defined.

(* ============================================================ *)
(* Section 6: the main bridge: t <= t1 implies KL_{t1} <=_B      *)
(* kappa^t * KL_0 (the iterated-policy face composed with the    *)
(* Section 5 instance; the target shape closes unconditionally   *)
(* under the B-form factor plus the KL_0 upper-bound material).  *)
(* ============================================================ *)

Lemma skm_policy_iter_kl_pow_mono_B_bfree :
  forall (n : nat) (r : nat -> Real)
    (Hr : forall i : nat, real_lt real_zero (r i))
    (eta : Real) (Heta : real_lt real_zero eta)
    (Hlt1 : real_lt eta real_one)
    (p : nat -> Real) (Hp : forall i : nat, real_lt real_zero (p i))
    (Hnormr : real_eq (geod_lsum n r) real_one)
    (Hnormp : real_eq (geod_lsum n p) real_one)
    (Hn : S06_DiffSamplingGibbs.NatLt 0 n)
    (t t1 : nat) (Hle : NatLe t t1)
    (L : Real)
    (Hkl0ub : real_le
                (geod_lsum n
                   (fun i : nat => real_kl_term (r i) (p i) (Hr i) (Hp i)))
                L)
    (HLpos : real_lt real_zero L),
  real_le_b
    (geod_lsum n
       (fun i : nat => real_kl_term (r i)
                       (geodi_iterate n r Hr eta p Hp Hn t1 i)
                       (Hr i) (geodi_iterate_pos n r Hr eta p Hp Hn t1 i)))
    (real_mult (powb_pow (real_plus real_one (real_opp eta)) t)
               (geod_lsum n
                  (fun i : nat => real_kl_term (r i) (p i) (Hr i) (Hp i)))).
Proof.
  intros.
  apply (real_le_b_trans
           (geod_lsum n
              (fun i : nat => real_kl_term (r i)
                              (geodi_iterate n r Hr eta p Hp Hn t1 i)
                              (Hr i)
                              (geodi_iterate_pos n r Hr eta p Hp Hn t1 i)))
           (real_mult (powb_pow (real_plus real_one (real_opp eta)) t1)
              (geod_lsum n
                 (fun i : nat => real_kl_term (r i) (p i) (Hr i) (Hp i))))
           (real_mult (powb_pow (real_plus real_one (real_opp eta)) t)
              (geod_lsum n
                 (fun i : nat => real_kl_term (r i) (p i) (Hr i) (Hp i))))).
  - exact (geodi_policy_iter_kl_geom_iter_B n r Hr eta Heta Hlt1 p Hp
             Hnormr Hnormp Hn t1).
  - exact (skm_pow_kl_mono_le_b_bfree n r p Hr Hp Hnormr Hnormp eta Heta
             Hlt1 t t1 Hle L Hkl0ub HLpos).
Defined.

(* ============================================================ *)
(* Section 7: remarks (commentary, not proof obligations).       *)
(* -------------------------------------------------------------- *)
(* Compared with the alternative factor law whose nonnegativity  *)
(* and upper bound on c are both Or-encoded, the Section 4 law    *)
(* lowers the nonnegativity of c to the B-form (0 <=_B c known   *)
(* only through the Bishop order) and instead adds a strict       *)
(* positivity of a and an Or-form upper bound b <= 1; the two     *)
(* strengths are mutually incomparable: the alternative covers   *)
(* arbitrary a with c <= M, this one covers the geometric-        *)
(* contraction regime a > 0, b <= 1 with no Or-form               *)
(* nonnegativity premise on c. In the KL scenario the missing    *)
(* certificates are supplied by powb_pos_lt and Section 3.        *)
(*                                                               *)
(* The upper-bound premise Hkl0ub is exactly the conclusion       *)
(* face of skb_sup_kl_log_inv_min nat (seq 0 n) p q Hp Hq Hp1     *)
(* Hnormp m Hm Hmpos (with m a pointwise lower bound of q and     *)
(* 0 < m, taking m < 1 for HLpos); its carrier real_list_sum nat  *)
(* (kl_term ...) (seq 0 n) is definitionally the same fold as     *)
(* geod_lsum n (kl_term ...), so one exact step connects them.    *)
(*                                                               *)
(* Generality boundary: an abstract a without a positivity        *)
(* certificate and an abstract b without upper-bound material     *)
(* cannot be attacked one-sidedly by the bound material (the      *)
(* cross term needs a*eta >= 0 and b*eta <= eta on the two        *)
(* faces); this boundary is recorded honestly.                    *)
(* ============================================================ *)

(* ============================================================ *)
(* Section 8: assumption audit (one line per theorem).           *)
(* ============================================================ *)

Print Assumptions skb_le_mult_compat_l.
Print Assumptions skb_sup_kl_log_inv_min.
Print Assumptions skm_powb_le_one_or.
Print Assumptions skm_le_b_mult_r_nonneg_bfree.
Print Assumptions skm_pow_kl_mono_le_b_bfree.
Print Assumptions skm_policy_iter_kl_pow_mono_B_bfree.
