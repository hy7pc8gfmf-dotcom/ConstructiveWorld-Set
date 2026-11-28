(* ========================================================================= *)
(* Module   : UpReqAttnMassSplit                                             *)
(* Mission.  Attention mass split over a finite vocabulary that carries      *)
(*            tied copies of the maximizer m: the function-form m-switch     *)
(*            [ams_mswitch] (a constant c on the copies of m, g x            *)
(*            elsewhere), the switch sum identity [ams_switch_sum_fun]       *)
(*            (sum switch(c,g) == count(m)*c + sum switch(0,g)), the mass    *)
(*            split [ams_mass_split] (sum w_T == k*w_T(m) + M), the deficit  *)
(*            identity [ams_deficit_eq] (k*(1/k - w_T(m)) == M), the         *)
(*            remainder bound [ams_mass_rest_le] (M <= n*exp(-gamma/T)), and *)
(*            the uniform L1 bound [ams_l1_le] (L1(w_T,u) <= 2*(n*decay)).   *)
(* Dependencies. AttnHardLimit218 (w_T/w_T_pos/w_T_sum_one/decay_T/          *)
(*            core_decay_bound), UpReqAttnUniformLimit (alm_k/alm_invk/      *)
(*            alm_uniform/alm_switch), S01_BaseRing (Id/InT/Not),            *)
(*            S02_CauchyComplete (Real, real_eq/real_lt/real_le: Set faces), *)
(*            the S03..S15 algebra/order library; Stdlib List, Arith,        *)
(*            Extraction.                                                    *)
(* References. The baseline module of the same name whose statement names    *)
(*            are carried over verbatim; this development,                   *)
(*            UpReqAttnUniformLimit.v.                                       *)
(* Constructivity. Every statement face is Set-carried: real_eq/real_lt/     *)
(*            real_le are Set-valued (S02_CauchyComplete), hypotheses live   *)
(*            in the Set layer (InT/Not/Or), and the switch branches on      *)
(*            token_eq_dec : Set; no Prop statement appears.  All proofs     *)
(*            end in Defined (transparent, extraction-clean; Qed would       *)
(*            only be licensed for pure-Prop bridges, of which there are     *)
(*            none here); zero axioms, zero classical steps, no              *)
(*            vm_compute, extraction of the named core yields no magic.      *)
(* Build. coqc -native-compiler no -q -Q . "" UpReqAttnMassSplit.v           *)
(* ========================================================================= *)
Require Import UpReqAttnUniformLimit.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S04_RealExpLogConv.
Require Import S05_AlignmentGRPO.
Require Import S06_DiffSamplingGibbs.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import S09_EntropyReal.
Require Import S10_KVQuantTrig.
Require Import S11_TP3B5.
Require Import S12_B5RecycleSF.
Require Import S13_NLiveAudit.
Require Import S14_B5BatchBlock.
Require Import S15_TailFEPUp.
Require Import AttnHardLimit218.
From Stdlib Require Import List Arith.

(* ============================================================ *)
(* Section AmsMassSplit: local restatement of the AlmUniform variable  *)
(* face (gamma_pos dropped: the theorems and auxiliaries below do not  *)
(* use it; T and Ht are quantified per item).                          *)
(* ============================================================ *)

Section AmsMassSplit.

Variable Token : Set.
Variable vocab : list Token.
Variable vocab_nonempty : Not (Id vocab nil).
Variable token_eq_dec : forall a b : Token, Or (Id a b) (Not (Id a b)).
Variable z : Token -> Real.
Variable m : Token.
Variable m_in_vocab : InT m vocab.
Variable gamma : Real.
Variable gap_le : forall x : Token, Not (Id x m) ->
  real_le (real_plus (z x) gamma) (z m).

(* Hard attention weight: the post-section w_T cited with its five *)
(* explicit arguments; the temperature argument stays transparent. *)
Definition ams_w (T : Real) (Ht : real_lt real_zero T) (x : Token) : Real :=
  w_T Token vocab vocab_nonempty z T Ht x.

(* Function-form m-switch: the copy branch pays the constant c, the  *)
(* non-copy branch pays g x (c : Real constant slot + g : Token -> Real *)
(* function slot: the function form of the two-constant alm_switch). *)
Definition ams_mswitch (c : Real) (g : Token -> Real) (x : Token) : Real :=
  match token_eq_dec x m with
  | inl _ => c
  | inr _ => g x
  end.

(* Non-copy mass M: the vocab sum of switch(0, w_T). *)
Definition ams_M (T : Real) (Ht : real_lt real_zero T) : Real :=
  real_list_sum Token (ams_mswitch real_zero (ams_w T Ht)) vocab.

(* ---------- Function-form m-switch sum identity ---------- *)
(* sum ams_mswitch c g == count(m)*c + sum ams_mswitch 0 g, by      *)
(* induction on the explicit list vl: the empty list folds          *)
(* 0 == 0*c + 0; the copy branch folds of_nat(S) definitionally and *)
(* closes with right distributivity plus the left-unit bridge       *)
(* through commutativity; the non-copy branch swaps a middle        *)
(* summand.  g stays a function (not a constant).                   *)

Lemma ams_switch_sum_fun : forall (c : Real) (g : Token -> Real) (vl : list Token),
  real_eq (real_list_sum Token (ams_mswitch c g) vl)
    (real_plus
       (real_mult (real_of_nat (count_token Token token_eq_dec m vl)) c)
       (real_list_sum Token (ams_mswitch real_zero g) vl)).
Proof.
  intros c g vl. induction vl as [| y rest IH].
  - (* empty list: 0 == 0*c + 0 (real_of_nat O folds to real_zero) *)
    cbn [real_list_sum count_token real_of_nat].
    apply (real_eq_trans _ (real_plus real_zero real_zero) _).
    + apply (real_eq_sym (real_plus real_zero real_zero) real_zero).
      apply (real_plus_zero real_zero).
    + apply (RealSetoid.real_eq_plus_compat real_zero real_zero
               (real_mult real_zero c) real_zero).
      * apply (real_eq_trans _ (real_mult c real_zero) _).
        -- apply (real_eq_sym (real_mult c real_zero) real_zero).
           apply (real_mult_zero c).
        -- apply (real_mult_comm c real_zero).
      * apply real_eq_refl.
  - cbn [real_list_sum count_token]. unfold ams_mswitch.
    destruct (token_eq_dec y m) as [Hym | Hnym].
    + (* copy branch: of_nat(S k) folds to 1 + of_nat k definitionally;
         core: (1+a)*c == c + a*c (right distributivity + left unit
         through the commutativity bridge) *)
      cbn [real_of_nat].
      assert (Hcore : real_eq
                (real_mult (real_plus real_one
                              (real_of_nat
                                 (count_token Token token_eq_dec m rest))) c)
                (real_plus c
                   (real_mult (real_of_nat
                                 (count_token Token token_eq_dec m rest)) c))).
      { apply (real_eq_trans _
            (real_plus (real_mult real_one c)
                       (real_mult
                          (real_of_nat
                             (count_token Token token_eq_dec m rest)) c)) _).
        - apply (real_eq_sym
              (real_plus (real_mult real_one c)
                         (real_mult
                            (real_of_nat
                               (count_token Token token_eq_dec m rest)) c))
              (real_mult (real_plus real_one
                            (real_of_nat
                               (count_token Token token_eq_dec m rest))) c)).
          apply (real_distrib_r real_one
                   (real_of_nat (count_token Token token_eq_dec m rest)) c).
        - apply (RealSetoid.real_eq_plus_compat (real_mult real_one c)
                   (real_mult
                      (real_of_nat
                         (count_token Token token_eq_dec m rest)) c)
                   c
                   (real_mult
                      (real_of_nat
                         (count_token Token token_eq_dec m rest)) c)).
          + apply (real_eq_trans _ (real_mult c real_one) _).
            * apply (real_mult_comm real_one c).
            * apply (real_mult_one c).
          + apply real_eq_refl. }
      apply (real_eq_trans _
        (real_plus c
           (real_plus
              (real_mult
                 (real_of_nat
                    (count_token Token token_eq_dec m rest)) c)
              (real_list_sum Token (ams_mswitch real_zero g) rest))) _).
      * apply (RealSetoid.real_eq_plus_compat c
                 (real_list_sum Token (ams_mswitch c g) rest) c
                 (real_plus
                    (real_mult
                       (real_of_nat
                          (count_token Token token_eq_dec m rest)) c)
                    (real_list_sum Token (ams_mswitch real_zero g) rest))).
        -- apply real_eq_refl.
        -- exact IH.
      * apply (real_eq_trans _
          (real_plus
             (real_plus c
                (real_mult
                   (real_of_nat
                      (count_token Token token_eq_dec m rest)) c))
             (real_list_sum Token (ams_mswitch real_zero g) rest)) _).
        -- apply (real_plus_assoc c
                    (real_mult
                       (real_of_nat
                          (count_token Token token_eq_dec m rest)) c)
                    (real_list_sum Token (ams_mswitch real_zero g) rest)).
        -- apply (real_eq_trans _
             (real_plus
                (real_plus c
                   (real_mult
                      (real_of_nat
                         (count_token Token token_eq_dec m rest)) c))
                (real_plus real_zero
                   (real_list_sum Token (ams_mswitch real_zero g)
                      rest))) _).
           ++ apply (RealSetoid.real_eq_plus_compat
                       (real_plus c
                          (real_mult
                             (real_of_nat
                                (count_token Token token_eq_dec m rest)) c))
                       (real_list_sum Token (ams_mswitch real_zero g)
                          rest)
                       (real_plus c
                          (real_mult
                             (real_of_nat
                                (count_token Token token_eq_dec m rest)) c))
                       (real_plus real_zero
                          (real_list_sum Token (ams_mswitch real_zero g)
                             rest))).
              ** apply real_eq_refl.
              ** apply (real_eq_sym
                         (real_plus real_zero
                            (real_list_sum Token (ams_mswitch real_zero g)
                               rest))
                         (real_list_sum Token (ams_mswitch real_zero g)
                            rest)).
                 apply (real_eq_trans _
                           (real_plus
                              (real_list_sum Token (ams_mswitch real_zero g)
                                 rest) real_zero) _).
                 apply (real_plus_comm real_zero
                          (real_list_sum Token (ams_mswitch real_zero g)
                             rest)).
                 apply (real_plus_zero
                          (real_list_sum Token (ams_mswitch real_zero g)
                             rest)).
           ++ apply (RealSetoid.real_eq_plus_compat
                       (real_plus c
                          (real_mult
                             (real_of_nat
                                (count_token Token token_eq_dec m rest)) c))
                       (real_plus real_zero
                          (real_list_sum Token (ams_mswitch real_zero g)
                             rest))
                       (real_mult
                          (real_plus real_one
                             (real_of_nat
                                (count_token Token token_eq_dec m rest))) c)
                       (real_plus real_zero
                          (real_list_sum Token (ams_mswitch real_zero g)
                             rest))).
              ** apply (real_eq_sym
                          (real_mult
                             (real_plus real_one
                                (real_of_nat
                                   (count_token Token token_eq_dec m rest)))
                             c)
                          (real_plus c
                             (real_mult
                                (real_of_nat
                                   (count_token Token token_eq_dec m rest))
                                c))).
                 exact Hcore.
              ** apply real_eq_refl.
    + (* non-copy branch: IH + associativity + commutativity swap the
         middle summand *)
      apply (real_eq_trans _
        (real_plus (g y)
           (real_plus
              (real_mult
                 (real_of_nat
                    (count_token Token token_eq_dec m rest)) c)
              (real_list_sum Token (ams_mswitch real_zero g) rest))) _).
      * apply (RealSetoid.real_eq_plus_compat (g y)
                 (real_list_sum Token (ams_mswitch c g) rest) (g y)
                 (real_plus
                    (real_mult
                       (real_of_nat
                          (count_token Token token_eq_dec m rest)) c)
                    (real_list_sum Token (ams_mswitch real_zero g) rest))).
        -- apply real_eq_refl.
        -- exact IH.
      * apply (real_eq_trans _
          (real_plus
             (real_plus (g y)
                (real_mult
                   (real_of_nat
                      (count_token Token token_eq_dec m rest)) c))
             (real_list_sum Token (ams_mswitch real_zero g) rest)) _).
        -- apply (real_plus_assoc (g y)
                    (real_mult
                       (real_of_nat
                          (count_token Token token_eq_dec m rest)) c)
                    (real_list_sum Token (ams_mswitch real_zero g) rest)).
        -- apply (real_eq_trans _
             (real_plus
                (real_plus
                   (real_mult
                      (real_of_nat
                         (count_token Token token_eq_dec m rest)) c) (g y))
                (real_list_sum Token (ams_mswitch real_zero g) rest)) _).
           ++ apply (RealSetoid.real_eq_plus_compat
                       (real_plus (g y)
                          (real_mult
                             (real_of_nat
                                (count_token Token token_eq_dec m rest)) c))
                       (real_list_sum Token (ams_mswitch real_zero g)
                          rest)
                       (real_plus
                          (real_mult
                             (real_of_nat
                                (count_token Token token_eq_dec m rest)) c)
                          (g y))
                       (real_list_sum Token (ams_mswitch real_zero g)
                          rest)).
              ** apply (real_plus_comm (g y)
                          (real_mult
                             (real_of_nat
                                (count_token Token token_eq_dec m rest)) c)).
              ** apply real_eq_refl.
           ++ apply (real_eq_sym
                 (real_plus
                    (real_mult
                       (real_of_nat
                          (count_token Token token_eq_dec m rest)) c)
                    (real_plus (g y)
                       (real_list_sum Token (ams_mswitch real_zero g)
                          rest)))
                 (real_plus
                    (real_plus
                       (real_mult
                          (real_of_nat
                             (count_token Token token_eq_dec m rest)) c)
                       (g y))
                    (real_list_sum Token (ams_mswitch real_zero g)
                       rest))).
              ** apply (real_plus_assoc
                          (real_mult
                             (real_of_nat
                                (count_token Token token_eq_dec m rest)) c)
                          (g y)
                          (real_list_sum Token (ams_mswitch real_zero g)
                             rest)).
Defined.

(* ---------- Auxiliary 0: pointwise self-equality of the switch ---------- *)

Lemma ams_switch_self_eq : forall (f : Token -> Real) (x : Token),
  real_eq (ams_mswitch (f m) f x) (f x).
Proof.
  intros f x. unfold ams_mswitch.
  destruct (token_eq_dec x m) as [Hxm | Hnxm].
  - (* Id is not a setoid: bridge through id_cong + id_sym + aid_real_eq *)
    exact (aid_real_eq (f m) (f x) (id_sym (id_cong f Hxm))).
  - apply real_eq_refl.
Defined.

Lemma ams_sum_switch_self : forall f : Token -> Real,
  real_eq (real_list_sum Token (ams_mswitch (f m) f) vocab)
          (real_list_sum Token f vocab).
Proof.
  intro f. apply real_list_sum_ext. intro w.
  exact (ams_switch_self_eq f w).
Defined.

(* ---------- Auxiliary 1: right restore, (a - b) + b == a ---------- *)

Lemma ams_minus_r_plus : forall a b : Real,
  real_eq (real_plus (real_minus_r a b) b) a.
Proof.
  intros a b. unfold real_minus_r.
  apply (real_eq_trans _ (real_plus a (real_plus (real_opp b) b)) _).
  - (* (a + -b) + b == a + (-b + b): the right-nested form is the
       symmetric image of associativity *)
    apply (real_eq_sym (real_plus a (real_plus (real_opp b) b))
                       (real_plus (real_plus a (real_opp b)) b)).
    apply real_plus_assoc.
  - apply (real_eq_trans _ (real_plus a (real_plus b (real_opp b))) _).
    + apply (RealSetoid.real_eq_plus_compat a
               (real_plus (real_opp b) b) a (real_plus b (real_opp b))).
      * apply real_eq_refl.
      * apply real_plus_comm.
    + apply (real_eq_trans _ (real_plus a real_zero) _).
      * apply (RealSetoid.real_eq_plus_compat a
                 (real_plus b (real_opp b)) a real_zero).
        -- apply real_eq_refl.
        -- apply real_plus_opp.
      * apply real_plus_zero.
Defined.

(* ---------- Auxiliary 2: right cancellation of addition on Real ----------
   c + a == c + b implies a == b.  Route: add -c on both sides
   (compatibility), fold (-c + c) to 0 via associativity and
   commutativity, close with 0 + d == d.  Pure equational algebra; no
   order decision anywhere.                                              *)

Lemma ams_plus_reg_r : forall a b c : Real,
  real_eq (real_plus c a) (real_plus c b) -> real_eq a b.
Proof.
  intros a b c H.
  assert (Hshift : forall d : Real,
    real_eq (real_plus (real_opp c) (real_plus c d)) d).
  { intro d.
    apply (real_eq_trans _ (real_plus (real_plus (real_opp c) c) d) _).
    - apply (real_plus_assoc (real_opp c) c d).
    - apply (real_eq_trans _ (real_plus (real_plus c (real_opp c)) d) _).
      + apply (RealSetoid.real_eq_plus_compat
                 (real_plus (real_opp c) c) d
                 (real_plus c (real_opp c)) d).
        * apply real_plus_comm.
        * apply real_eq_refl.
      + apply (real_eq_trans _ (real_plus real_zero d) _).
        * apply (RealSetoid.real_eq_plus_compat
                   (real_plus c (real_opp c)) d real_zero d).
          -- apply real_plus_opp.
          -- apply real_eq_refl.
        * apply (real_eq_trans _ (real_plus d real_zero) _).
          -- apply real_plus_comm.
          -- apply real_plus_zero. }
  apply (real_eq_trans a (real_plus (real_opp c) (real_plus c a)) b).
  - exact (real_eq_sym _ _ (Hshift a)).
  - apply (real_eq_trans (real_plus (real_opp c) (real_plus c a))
             (real_plus (real_opp c) (real_plus c b)) b).
    + apply (RealSetoid.real_eq_plus_compat (real_opp c) (real_plus c a)
               (real_opp c) (real_plus c b)).
      * apply real_eq_refl.
      * exact H.
    + exact (Hshift b).
Defined.

(* ---------- Auxiliary 3: M >= 0 (switch preserves nonnegativity + sum) ---------- *)

Lemma ams_M_nonneg : forall (T : Real) (Ht : real_lt real_zero T),
  real_le real_zero (ams_M T Ht).
Proof.
  intros T Ht. unfold ams_M.
  apply (sum_nonneg_aux Token (ams_mswitch real_zero (ams_w T Ht)) vocab).
  intro y. unfold ams_mswitch.
  destruct (token_eq_dec y m) as [Hym | Hnym].
  - apply real_le_refl.
  - apply real_le_from_lt_aux.
    exact (w_T_pos Token vocab vocab_nonempty z T Ht y).
Defined.

(* ---------- Auxiliary 4: w_T(m) <= 1/k ----------
   Chain: k*w(m) + M == sum w == 1 together with M >= 0 gives
   k*w(m) <= 1 == k*(1/k); right-multiplying by the positive 1/k
   preserves the order, and reordering both sides with
   eq_mult_inv_absorb closes.                                            *)

Lemma ams_wm_le_invk : forall (T : Real) (Ht : real_lt real_zero T),
  real_le (ams_w T Ht m) (alm_invk Token vocab token_eq_dec m m_in_vocab).
Proof.
  intros T Ht.
  assert (Hk1 : real_eq (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                             (alm_invk Token vocab token_eq_dec m m_in_vocab))
                        real_one)
    by exact (real_inv_pos_correct (real_of_nat (alm_k Token vocab token_eq_dec m))
                (alm_k_pos Token vocab token_eq_dec m m_in_vocab)).
  (* step 1: k*w(m) <= 1 *)
  assert (Hle1 : real_le (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                              (ams_w T Ht m))
                         real_one).
  { apply (RealSetoid.real_le_id_r
             (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m)) (ams_w T Ht m))
             (real_plus (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                   (ams_w T Ht m))
                        (ams_M T Ht))
             real_one).
    - apply (real_eq_trans
               (real_plus (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                     (ams_w T Ht m))
                          (ams_M T Ht))
               (real_list_sum Token (ams_w T Ht) vocab) real_one).
      + apply (real_eq_trans
                 (real_plus (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                       (ams_w T Ht m))
                            (ams_M T Ht))
                 (real_list_sum Token
                    (ams_mswitch (ams_w T Ht m) (ams_w T Ht)) vocab) _).
        * exact (real_eq_sym _ _
                   (ams_switch_sum_fun (ams_w T Ht m) (ams_w T Ht) vocab)).
        * exact (ams_sum_switch_self (ams_w T Ht)).
      + exact (w_T_sum_one Token vocab vocab_nonempty z T Ht).
    - apply (real_le_plus_nonneg_r_aux _ _ (ams_M_nonneg T Ht)). }
  (* step 2: k*w(m) <= k*(1/k) (adapt along 1 == k*(1/k) + step 1) *)
  assert (Hle2 : real_le (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                              (ams_w T Ht m))
                         (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                    (alm_invk Token vocab token_eq_dec m m_in_vocab))).
  { apply (RealSetoid.real_le_id_r
             (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m)) (ams_w T Ht m))
             real_one
             (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                        (alm_invk Token vocab token_eq_dec m m_in_vocab))).
    - exact (real_eq_sym _ _ Hk1).
    - exact Hle1. }
  (* step 3: right multiplication by the positive 1/k preserves order *)
  assert (Hle4 : real_le (real_mult (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                                (ams_w T Ht m))
                                     (alm_invk Token vocab token_eq_dec m m_in_vocab))
                         (real_mult (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                                (alm_invk Token vocab token_eq_dec m m_in_vocab))
                                    (alm_invk Token vocab token_eq_dec m m_in_vocab))).
  { apply (real_le_mult_compat _ _
             (alm_invk Token vocab token_eq_dec m m_in_vocab)).
    - exact (real_inv_pos_pos (real_of_nat (alm_k Token vocab token_eq_dec m))
                (alm_k_pos Token vocab token_eq_dec m m_in_vocab)).
    - exact Hle2. }
  (* step 4: reorder both sides with eq_mult_inv_absorb and close *)
  apply (RealSetoid.real_le_id_l (ams_w T Ht m)
           (real_mult (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                 (ams_w T Ht m))
                      (alm_invk Token vocab token_eq_dec m m_in_vocab))
           (alm_invk Token vocab token_eq_dec m m_in_vocab)).
  - apply (real_eq_sym _ _ (eq_mult_inv_absorb
              (real_of_nat (alm_k Token vocab token_eq_dec m))
              (ams_w T Ht m)
              (alm_k_pos Token vocab token_eq_dec m m_in_vocab) Hk1)).
  - apply (RealSetoid.real_le_id_r
             (real_mult (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                    (ams_w T Ht m))
                        (alm_invk Token vocab token_eq_dec m m_in_vocab))
             (real_mult (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                    (alm_invk Token vocab token_eq_dec m m_in_vocab))
                        (alm_invk Token vocab token_eq_dec m m_in_vocab))
             (alm_invk Token vocab token_eq_dec m m_in_vocab)).
    + exact (eq_mult_inv_absorb
               (real_of_nat (alm_k Token vocab token_eq_dec m))
               (alm_invk Token vocab token_eq_dec m m_in_vocab)
               (alm_k_pos Token vocab token_eq_dec m m_in_vocab) Hk1).
    + exact Hle4.
Defined.

(* ============================================================ *)
(* Theorem 1: ams_mass_split -- the vocabulary mass split.            *)
(*   sum_vocab w_T == k*w_T(m) + M; the pointwise self-equality of    *)
(*   the switch and the function-form switch sum identity deliver it  *)
(*   directly.                                                        *)
(* ============================================================ *)

Theorem ams_mass_split : forall (T : Real) (Ht : real_lt real_zero T),
  real_eq (real_list_sum Token (ams_w T Ht) vocab)
          (real_plus (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                (ams_w T Ht m))
                     (ams_M T Ht)).
Proof.
  intros T Ht.
  apply (real_eq_trans
           (real_list_sum Token (ams_w T Ht) vocab)
           (real_list_sum Token
              (ams_mswitch (ams_w T Ht m) (ams_w T Ht)) vocab) _).
  - apply (real_eq_sym _ _ (ams_sum_switch_self (ams_w T Ht))).
  - exact (ams_switch_sum_fun (ams_w T Ht m) (ams_w T Ht) vocab).
Defined.

(* ============================================================ *)
(* Theorem 2: ams_deficit_eq -- the deficit identity.                 *)
(*   k*(1/k - w_T(m)) == M (the deficit equals the overflow).         *)
(*   Chain: D + w(m) == 1/k (right restore) gives k*(D + w(m)) ==     *)
(*   k*(1/k) == 1 == k*w(m) + M (Theorem 1 + sum w == 1); swap and    *)
(*   cancel on the right.                                             *)
(* ============================================================ *)

Theorem ams_deficit_eq : forall (T : Real) (Ht : real_lt real_zero T),
  real_eq (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                     (real_minus_r (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                   (ams_w T Ht m)))
          (ams_M T Ht).
Proof.
  intros T Ht.
  assert (Hk1 : real_eq (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                             (alm_invk Token vocab token_eq_dec m m_in_vocab))
                        real_one)
    by exact (real_inv_pos_correct (real_of_nat (alm_k Token vocab token_eq_dec m))
                (alm_k_pos Token vocab token_eq_dec m m_in_vocab)).
  (* k*w(m) + M == 1 (Theorem 1 + sum w == 1) *)
  assert (Hsum1 : real_eq (real_plus (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                                 (ams_w T Ht m))
                                      (ams_M T Ht))
                          real_one).
  { apply (real_eq_trans
             (real_plus (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                   (ams_w T Ht m))
                        (ams_M T Ht))
             (real_list_sum Token (ams_w T Ht) vocab) _).
    - exact (real_eq_sym _ _ (ams_mass_split T Ht)).
    - exact (w_T_sum_one Token vocab vocab_nonempty z T Ht). }
  (* D + w(m) == 1/k (right restore for D := 1/k - w(m)) *)
  assert (Hcan : real_eq (real_plus (real_minus_r
                                      (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                      (ams_w T Ht m))
                                    (ams_w T Ht m))
                         (alm_invk Token vocab token_eq_dec m m_in_vocab))
    by exact (ams_minus_r_plus _ _).
  (* k*(D + w(m)) == k*D + k*w(m) (distributivity, left factor slot) *)
  assert (Hdist : real_eq (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                              (real_plus (real_minus_r
                                            (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                            (ams_w T Ht m))
                                         (ams_w T Ht m)))
                  (real_plus (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                        (real_minus_r
                                           (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                           (ams_w T Ht m)))
                             (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                        (ams_w T Ht m))))
    by exact (real_distrib _ _ _).
  (* k*D + k*w(m) == k*(D + w(m)) == k*(1/k) == 1 *)
  assert (Hone2 : real_eq (real_plus (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                                 (real_minus_r
                                                    (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                                    (ams_w T Ht m)))
                                      (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                                 (ams_w T Ht m)))
                          real_one).
  { apply (real_eq_trans
             (real_plus (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                   (real_minus_r
                                      (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                      (ams_w T Ht m)))
                        (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                   (ams_w T Ht m)))
             (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                        (real_plus (real_minus_r
                                      (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                      (ams_w T Ht m))
                                   (ams_w T Ht m))) _).
    - exact (real_eq_sym _ _ Hdist).
    - apply (real_eq_trans
               (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                          (real_plus (real_minus_r
                                        (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                        (ams_w T Ht m))
                                     (ams_w T Ht m)))
               (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                          (alm_invk Token vocab token_eq_dec m m_in_vocab)) _).
      + apply (RealSetoid.real_eq_mult_compat
                 (real_of_nat (alm_k Token vocab token_eq_dec m))
                 (real_plus (real_minus_r
                               (alm_invk Token vocab token_eq_dec m m_in_vocab)
                               (ams_w T Ht m))
                            (ams_w T Ht m))
                 (real_of_nat (alm_k Token vocab token_eq_dec m))
                 (alm_invk Token vocab token_eq_dec m m_in_vocab)).
        * apply real_eq_refl.
        * exact Hcan.
      + exact Hk1. }
  (* swap, pass through 1, cancel on the right: k*D == M *)
  assert (Hswap : real_eq (real_plus (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                                 (ams_w T Ht m))
                                      (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                                 (real_minus_r
                                                    (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                                    (ams_w T Ht m))))
                          real_one).
  { apply (real_eq_trans
             (real_plus (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                   (ams_w T Ht m))
                        (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                   (real_minus_r
                                      (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                      (ams_w T Ht m))))
             (real_plus (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                   (real_minus_r
                                      (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                      (ams_w T Ht m)))
                        (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                   (ams_w T Ht m))) _).
    - apply real_plus_comm.
    - exact Hone2. }
  exact (ams_plus_reg_r _ _ _
           (real_eq_trans _ _ _ Hswap (real_eq_sym _ _ Hsum1))).
Defined.

(* ============================================================ *)
(* Theorem 3: ams_mass_rest_le -- the remainder mass upper bound.     *)
(*   M <= n*exp(-gamma/T); pointwise: the copy branch has             *)
(*   0 <= decay (the exponential is positive), the non-copy branch    *)
(*   reuses core_decay_bound; the sum step is sum_nonneg_le_const_aux *)
(*   with n = length vocab.                                           *)
(* ============================================================ *)

Theorem ams_mass_rest_le : forall (T : Real) (Ht : real_lt real_zero T),
  real_le (ams_M T Ht)
          (real_mult (real_of_nat (length vocab)) (decay_T gamma T Ht)).
Proof.
  intros T Ht. unfold ams_M.
  apply (sum_nonneg_le_const_aux Token
           (ams_mswitch real_zero (ams_w T Ht))
           (decay_T gamma T Ht) vocab).
  intros x Hin. unfold ams_mswitch.
  destruct (token_eq_dec x m) as [Hxm | Hnxm].
  - (* copy branch: 0 <= decay_T (the exponential is positive) *)
    apply real_le_from_lt_aux. unfold decay_T. apply cauchy_real_exp_pos.
  - (* non-copy branch: w_T(x) <= decay_T *)
    exact (core_decay_bound Token vocab vocab_nonempty z m m_in_vocab
              gamma gap_le T Ht x Hnxm).
Defined.

(* ---------- Auxiliary 5: pointwise |u - w| == switch(D, w) ----------
   Here u = alm_uniform; on the copies D := 1/k - w(m) >= 0, folded by *)
(*   Auxiliary 4 through the nonnegativity lemma; off the copies        *)
(*   |0 - w(x)| == w(x) since w(x) >= 0.  Both unfolds come before the  *)
(*   branch decision.                                                   *)

Lemma ams_abs_pointwise : forall (T : Real) (Ht : real_lt real_zero T) (x : Token),
  real_eq (real_abs (real_minus_r (alm_uniform Token vocab token_eq_dec m m_in_vocab x)
                                  (ams_w T Ht x)))
          (ams_mswitch (real_minus_r (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                     (ams_w T Ht m))
                       (ams_w T Ht) x).
Proof.
  intros T Ht x.
  assert (Hwmle : real_le (ams_w T Ht m)
                    (alm_invk Token vocab token_eq_dec m m_in_vocab))
    by exact (ams_wm_le_invk T Ht).
  unfold ams_mswitch, alm_uniform.
  destruct (token_eq_dec x m) as [Hxm | Hnxm].
  - (* copy branch: transport along Id x == m, then |D| == D for D >= 0 *)
    assert (HTx : real_eq (real_minus_r
                             (alm_invk Token vocab token_eq_dec m m_in_vocab)
                             (ams_w T Ht x))
                          (real_minus_r
                             (alm_invk Token vocab token_eq_dec m m_in_vocab)
                             (ams_w T Ht m)))
      by exact (aid_real_eq _ _
                  (id_cong (fun t =>
                              real_minus_r
                                (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                t)
                     (id_cong (ams_w T Ht) Hxm))).
    apply (real_eq_trans
             (real_abs (real_minus_r (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                     (ams_w T Ht x)))
             (real_abs (real_minus_r (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                     (ams_w T Ht m))) _).
    + exact (real_abs_eq_compat _ _ HTx).
    + (* |1/k - w(m)| == |-(w(m) - 1/k)| == |w(m) - 1/k| == 1/k - w(m) *)
      apply (real_eq_trans
               (real_abs (real_minus_r (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                       (ams_w T Ht m)))
               (real_abs (real_opp (real_minus_r (ams_w T Ht m)
                                                 (alm_invk Token vocab token_eq_dec m m_in_vocab)))) _).
      * (* 1/k - w(m) == -(w(m) - 1/k): comm + opp_opp + opp_plus flip *)
        apply real_abs_eq_compat.
        apply (real_eq_trans
                 (real_minus_r (alm_invk Token vocab token_eq_dec m m_in_vocab)
                               (ams_w T Ht m))
                 (real_plus (real_opp (ams_w T Ht m))
                            (alm_invk Token vocab token_eq_dec m m_in_vocab)) _).
        -- apply real_plus_comm.
        -- apply (real_eq_trans
                    (real_plus (real_opp (ams_w T Ht m))
                               (alm_invk Token vocab token_eq_dec m m_in_vocab))
                    (real_plus (real_opp (ams_w T Ht m))
                               (real_opp (real_opp
                                            (alm_invk Token vocab token_eq_dec m m_in_vocab)))) _).
           ++ apply (RealSetoid.real_eq_plus_compat
                       (real_opp (ams_w T Ht m))
                       (alm_invk Token vocab token_eq_dec m m_in_vocab)
                       (real_opp (ams_w T Ht m))
                       (real_opp (real_opp
                                    (alm_invk Token vocab token_eq_dec m m_in_vocab)))).
              ** apply real_eq_refl.
              ** apply (real_eq_sym _ _
                       (real_opp_opp
                          (alm_invk Token vocab token_eq_dec m m_in_vocab))).
           ++ apply (real_eq_sym _ _ (real_opp_plus (ams_w T Ht m)
                        (real_opp (alm_invk Token vocab token_eq_dec m m_in_vocab)))).
      * (* |-(w(m) - 1/k)| == |w(m) - 1/k| == 1/k - w(m) (Auxiliary 4) *)
        apply (real_eq_trans
                 (real_abs (real_opp (real_minus_r (ams_w T Ht m)
                                                   (alm_invk Token vocab token_eq_dec m m_in_vocab))))
                 (real_abs (real_minus_r (ams_w T Ht m)
                                         (alm_invk Token vocab token_eq_dec m m_in_vocab))) _).
        -- exact (real_abs_opp (real_minus_r (ams_w T Ht m)
                              (alm_invk Token vocab token_eq_dec m m_in_vocab))).
        -- exact (real_abs_minus_r_nonneg_aux (ams_w T Ht m)
                    (alm_invk Token vocab token_eq_dec m m_in_vocab) Hwmle).
  - (* non-copy branch: |0 - w(x)| == |-w(x)| == w(x) (w >= 0) *)
    apply (real_eq_trans
             (real_abs (real_minus_r real_zero (ams_w T Ht x)))
             (real_abs (real_opp (ams_w T Ht x))) _).
    + apply real_abs_eq_compat.
      apply (real_eq_trans
               (real_minus_r real_zero (ams_w T Ht x))
               (real_plus (real_opp (ams_w T Ht x)) real_zero) _).
      * apply real_plus_comm.
      * apply real_plus_zero.
    + apply (real_eq_trans (real_abs (real_opp (ams_w T Ht x)))
               (real_abs (ams_w T Ht x)) (ams_w T Ht x)).
      * apply real_abs_opp.
      * apply (real_abs_pos_req (ams_w T Ht x)
                  (w_T_pos Token vocab vocab_nonempty z T Ht x)).
Defined.

(* ============================================================ *)
(* Theorem 4: ams_l1_le -- the uniform L1 bound.                      *)
(*   L1(w_T,u) = sum |u - w| == 2M <= 2*(n*decay), with 2*n*decay     *)
(*   written directly as n*decay + n*decay.  Assembly: the pointwise  *)
(*   absolute-value fold (Auxiliary 5), the function-form switch sum  *)
(*   identity, Theorem 2 (k*D == M) and Theorem 3.                    *)
(* ============================================================ *)

Theorem ams_l1_le : forall (T : Real) (Ht : real_lt real_zero T),
  real_le (real_list_sum Token
             (fun x : Token => real_abs (real_minus_r
                            (alm_uniform Token vocab token_eq_dec m m_in_vocab x)
                            (ams_w T Ht x))) vocab)
          (real_plus (real_mult (real_of_nat (length vocab)) (decay_T gamma T Ht))
                     (real_mult (real_of_nat (length vocab)) (decay_T gamma T Ht))).
Proof.
  intros T Ht.
  (* L1 == k*D + M (pointwise fold + function-form switch sum identity) *)
  (* gives == M + M, hence <= n*d + n*d *)
  apply (real_le_trans
           (real_list_sum Token
              (fun x : Token => real_abs (real_minus_r
                             (alm_uniform Token vocab token_eq_dec m m_in_vocab x)
                             (ams_w T Ht x))) vocab)
           (real_plus (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                 (real_minus_r (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                               (ams_w T Ht m)))
                      (ams_M T Ht))
           (real_plus (real_mult (real_of_nat (length vocab)) (decay_T gamma T Ht))
                      (real_mult (real_of_nat (length vocab)) (decay_T gamma T Ht)))).
  - (* L1 <= k*D + M: adapt along the equation, then reflexivity *)
    apply (RealSetoid.real_le_id_l
             (real_list_sum Token
                (fun x : Token => real_abs (real_minus_r
                               (alm_uniform Token vocab token_eq_dec m m_in_vocab x)
                               (ams_w T Ht x))) vocab)
             (real_plus (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                   (real_minus_r (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                                 (ams_w T Ht m)))
                        (ams_M T Ht))
             (real_plus (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                   (real_minus_r (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                                 (ams_w T Ht m)))
                        (ams_M T Ht))).
    + apply (real_eq_trans
               (real_list_sum Token
                  (fun x : Token => real_abs (real_minus_r
                                 (alm_uniform Token vocab token_eq_dec m m_in_vocab x)
                                 (ams_w T Ht x))) vocab)
               (real_list_sum Token
                  (ams_mswitch (real_minus_r (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                             (ams_w T Ht m))
                               (ams_w T Ht)) vocab)
               (real_plus (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                     (real_minus_r (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                                   (ams_w T Ht m)))
                          (ams_M T Ht))).
      * apply real_list_sum_ext. intro w.
        exact (ams_abs_pointwise T Ht w).
      * exact (ams_switch_sum_fun
                 (real_minus_r (alm_invk Token vocab token_eq_dec m m_in_vocab)
                               (ams_w T Ht m))
                 (ams_w T Ht) vocab).
    + apply real_le_refl.
  (* k*D + M == M + M (Theorem 2), then M+M <= n*d + n*d (Theorem 3 twice) *)
  - apply (real_le_trans
             (real_plus (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                   (real_minus_r (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                                 (ams_w T Ht m)))
                        (ams_M T Ht))
             (real_plus (ams_M T Ht) (ams_M T Ht))
             (real_plus (real_mult (real_of_nat (length vocab)) (decay_T gamma T Ht))
                        (real_mult (real_of_nat (length vocab)) (decay_T gamma T Ht)))).
    + apply (RealSetoid.real_le_id_l
               (real_plus (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                                     (real_minus_r (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                                   (ams_w T Ht m)))
                          (ams_M T Ht))
               (real_plus (ams_M T Ht) (ams_M T Ht))
               (real_plus (ams_M T Ht) (ams_M T Ht))).
      * exact (RealSetoid.real_eq_plus_compat
                 (real_mult (real_of_nat (alm_k Token vocab token_eq_dec m))
                            (real_minus_r (alm_invk Token vocab token_eq_dec m m_in_vocab)
                                          (ams_w T Ht m)))
                 (ams_M T Ht) (ams_M T Ht) (ams_M T Ht)
                 (ams_deficit_eq T Ht) (real_eq_refl (ams_M T Ht))).
      * apply real_le_refl.
    + apply (real_le_trans
               (real_plus (ams_M T Ht) (ams_M T Ht))
               (real_plus (ams_M T Ht)
                          (real_mult (real_of_nat (length vocab)) (decay_T gamma T Ht)))
               (real_plus (real_mult (real_of_nat (length vocab)) (decay_T gamma T Ht))
                          (real_mult (real_of_nat (length vocab)) (decay_T gamma T Ht)))).
      * apply real_le_plus_compat.
        -- apply real_le_refl.
        -- exact (ams_mass_rest_le T Ht).
      * apply real_le_plus_compat.
        -- exact (ams_mass_rest_le T Ht).
        -- apply real_le_refl.
Defined.

End AmsMassSplit.

(* ============================================================ *)
(* Extraction port of the computational core (Set-carried terms)      *)
(* ============================================================ *)

From Stdlib Require Import Extraction.
Extraction "attn_masssplit_q18c.ml"
  ams_w ams_M ams_mswitch alm_switch alm_k count_token.

(* ============================================================ *)
(* Assumption audit: one Print Assumptions per proved item.           *)
(* ============================================================ *)

Print Assumptions ams_switch_sum_fun.
Print Assumptions ams_switch_self_eq.
Print Assumptions ams_sum_switch_self.
Print Assumptions ams_minus_r_plus.
Print Assumptions ams_plus_reg_r.
Print Assumptions ams_M_nonneg.
Print Assumptions ams_wm_le_invk.
Print Assumptions ams_mass_split.
Print Assumptions ams_deficit_eq.
Print Assumptions ams_mass_rest_le.
Print Assumptions ams_abs_pointwise.
Print Assumptions ams_l1_le.
