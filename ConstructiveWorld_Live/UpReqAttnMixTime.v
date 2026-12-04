(* ========================================================================= *)
(* Module   : UpReqAttnMixTime                                               *)
(* Mission. Constructive mixing-time theorem for the bounded-logits softmax  *)
(*   attention kernel: for normalized rows mu nu and a positive budget, a    *)
(*   step count k is produced with TV(T^k mu, T^k nu) < budget (and the      *)
(*   non-strict variant), at geometric rate (1 - delta-star)^k with          *)
(*   delta-star = lo*lo, lo = e^(-Delta/T), exact; plus in-place discharge   *)
(*   of the certificate slots (swap, abs, order combiner), the five-field    *)
(*   expf projections, the Fin-2 instance readings, and a list-fold reading  *)
(*   of the enumerated sum. Main statements: amt_attention_mixing_time,      *)
(*   amt_attention_mixing_time_le.                                           *)
(* Dependencies. S01_BaseRing..S15_TailFEPUp (RealInterfaceEnhanced,         *)
(*   StateSpace, SumOver, tv_dist), AttnDoeblin (bs_kernel,                  *)
(*   bounded_softmax_tv_iter, u_titer, real_expf_realizable),                *)
(*   UpReqUMixSelect (ums_k_select, ums_scale), fa53_compat_abs, AbsLeId,    *)
(*   P7BoundedSoftmaxDeep, UpReqConcFin2; Stdlib List.                       *)
(* References. Statement-face baseline module UpReqAttnMixTime of            *)
(*   ConstructiveWorld-Main (names carried over verbatim, Set-carrier        *)
(*   completion); in-world concrete-face surgery precedent UpReqConcFin2.    *)
(* Constructivity. Statement faces carry only Set-sorted forms: interface    *)
(*   order slots lt/le, Set-sorted Id/Or/Not of S01_BaseRing, sigT over nat; *)
(*   the statement face is Prop-free and extracts. Every named result closes *)
(*   Defined (zero Qed); constructive Prop reasoning stays in proof bodies.  *)
(*   Concrete-face tokens of the instance block are re-pointed by three head *)
(*   Notations to real_eq/real_lt/real_le (UpReqConcFin2 surgery); that      *)
(*   module is Required bare and Imported only there, so its lt/le           *)
(*   abbreviations never shadow the abstract slots. Zero axioms, admits,     *)
(*   global Variables, classical logic.                                      *)
(* Build. coqc -native-compiler no -q -Q <tree root> "" UpReqAttnMixTime.v   *)
(* ========================================================================= *)
From Stdlib Require Import List.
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
Require Import AttnDoeblin.
Require Import UpReqUMixSelect.
Require Import fa53_compat_abs.
Require Import AbsLeId.
Require Import P7BoundedSoftmaxDeep.
(* Bare Require: the cf2 concrete-face surgery abbreviations (lt/le/req)
   must not leak over the abstract interface slots of the section below;
   the module is Imported at the concrete reading block. *)
Require UpReqConcFin2.

Section BoundedSoftmaxMixTime.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.
Context {SS : StateSpace RI}.
Context {SO : SumOver RI SS}.

Let zero := @zero RI.
Let one := @one RI.
Let le := @le RI.
Let lt := @lt RI.
Let plus := @plus RI.
Let mult := @mult RI.
Let sum_over_S := @sum_over_S RI SS SO.
Let tv := @tv_dist RI SS SO.

(* ---- BoundedSoftmax interface (mirrors the landed AttnDoeblin section) ---- *)
Variable enum : list S.
Variable enum_nonempty : Not (Id enum nil).
Variable temp : R.
Variable temp_pos : lt zero temp.
Variable Delta : R.
Variable Delta_pos : lt zero Delta.
Variable z : S -> S -> R.
Variable z_lb : forall s s' : S, le (opp Delta) (z s s').
Variable z_ub : forall s s' : S, le (z s s') Delta.
Variable expf : R -> R.
Variable expf_pos : forall x : R, lt zero (expf x).
Variable expf_zero : Id (expf zero) one.
Variable expf_plus : forall a b : R, Id (expf (plus a b)) (mult (expf a) (expf b)).
Variable expf_mono_lt : forall a b : R, lt a b -> lt (expf a) (expf b).
Variable expf_mono_le : forall a b : R, le a b -> le (expf a) (expf b).
Variable bs_swap : forall f : S -> S -> R,
  Id (sum_over_S (fun s : S => sum_over_S (fun s' : S => f s s')))
     (sum_over_S (fun s' : S => sum_over_S (fun s : S => f s s'))).
Variable bs_abs : forall a : R, le zero a -> Id (abs a) a.
Variable bs_lpc : forall a b c d : R, lt a b -> le c d -> lt (plus a c) (plus b d).
Variable sum_eq_list : forall g : S -> R, Id (sum_over_S g) (bs_list_sum g enum).

(* ---- Kernel instance (resolves the 11-argument bs_kernel assembly) ---- *)
Let invT := inv_pos temp temp_pos.
Let lo := expf (mult invT (opp Delta)).
Let delta_star := mult lo lo.
Let omd := minus one delta_star.

Let amt_kernel : S -> S -> R :=
  bs_kernel enum enum_nonempty temp temp_pos Delta z z_lb expf expf_pos
            expf_mono_le sum_eq_list.

(* ================= Block B: resolved-slot bridges ================= *)

(* delta* < 1 (consumes bs_delta_star_lt_one; argument order as landed). *)
Lemma amt_ds_lt_one : lt delta_star one.
Proof.
  exact (bs_delta_star_lt_one temp temp_pos Delta Delta_pos expf expf_pos
           expf_zero expf_plus expf_mono_lt).
Defined.

(* 1 - delta* > 0 (consumes u_omd_pos_next; the combiner slot takes bs_lpc). *)
Lemma amt_omd_pos : lt zero omd.
Proof.
  exact (u_omd_pos_next delta_star amt_ds_lt_one bs_lpc).
Defined.

(* TV0 >= 0 (direct supply from the landed S06 face). *)
Lemma amt_tv_nonneg : forall mu nu : S -> R, le zero (tv mu nu).
Proof.
  intros mu nu. exact (tv_dist_nonneg mu nu).
Defined.

(* ================= Block A: self-contained glue (degenerate endpoint) ================= *)

(* one = (1 - delta-star) + delta-star (five-step identity chain). *)
Lemma amt_one_eq : Id one (plus (minus one delta_star) delta_star).
Proof.
  unfold minus.
  exact (id_sym (id_trans (id_sym (plus_assoc one (opp delta_star) delta_star))
    (id_trans (id_cong (fun w : R => plus one w)
      (id_trans (plus_comm (opp delta_star) delta_star) (plus_opp delta_star)))
    (plus_zero one)))).
Defined.

(* 1 - delta* < one: the delta* > 0 degenerate endpoint. *)
Lemma amt_omd_lt_one : lt omd one.
Proof.
  unfold omd, minus.
  assert (Hds : lt zero delta_star).
  { exact (mult_positive lo lo
             (expf_pos (mult invT (opp Delta)))
             (expf_pos (mult invT (opp Delta)))). }
  assert (Hcore : lt (plus zero (plus one (opp delta_star)))
                     (plus delta_star (plus one (opp delta_star)))).
  { exact (bs_lpc zero delta_star (plus one (opp delta_star))
                  (plus one (opp delta_star))
                  Hds (le_refl (plus one (opp delta_star)))). }
  assert (Hshift : lt (plus one (opp delta_star))
                      (plus (plus one (opp delta_star)) delta_star)).
  { exact (lt_id_r_loc _ _ _ (plus_comm delta_star (plus one (opp delta_star)))
             (lt_id_l _ _ _
               (id_sym (id_trans (plus_comm zero (plus one (opp delta_star)))
                                 (plus_zero (plus one (opp delta_star)))))
               Hcore)). }
  exact (lt_id_r_loc _ _ _ (id_sym amt_one_eq) Hshift).
Defined.

(* ================= Block C: the closing main statements ================= *)

(* Strict form: TV(T^k mu, T^k nu) < budget. *)
Theorem amt_attention_mixing_time :
  forall mu nu : S -> R,
  Id (sum_over_S mu) one -> Id (sum_over_S nu) one ->
  forall budget : R, lt zero budget ->
  (forall x : R, le zero x ->
     sigT (fun N : nat => lt x (ums_scale (Datatypes.S N) one))) ->
  sigT (fun k : nat =>
    lt (tv (@u_titer RI SS SO amt_kernel k mu)
           (@u_titer RI SS SO amt_kernel k nu)) budget).
Proof.
  intros mu nu Hmu Hnu budget Hbudget Harch.
  destruct (@ums_k_select RI bs_lpc omd (tv mu nu) budget
              amt_omd_pos amt_omd_lt_one (amt_tv_nonneg mu nu)
              Hbudget Harch) as [k Hk].
  exists k.
  exact (le_lt_trans _ _ _
           (bounded_softmax_tv_iter enum enum_nonempty temp temp_pos
              Delta Delta_pos z z_lb z_ub expf expf_pos expf_zero
              expf_plus expf_mono_lt expf_mono_le bs_swap bs_abs bs_lpc
              sum_eq_list k mu nu Hmu Hnu)
           Hk).
Defined.

(* Non-strict form: TV(T^k mu, T^k nu) <= budget. *)
Theorem amt_attention_mixing_time_le :
  forall mu nu : S -> R,
  Id (sum_over_S mu) one -> Id (sum_over_S nu) one ->
  forall budget : R, lt zero budget ->
  (forall x : R, le zero x ->
     sigT (fun N : nat => lt x (ums_scale (Datatypes.S N) one))) ->
  sigT (fun k : nat =>
    le (tv (@u_titer RI SS SO amt_kernel k mu)
           (@u_titer RI SS SO amt_kernel k nu)) budget).
Proof.
  intros mu nu Hmu Hnu budget Hbudget Harch.
  destruct (@ums_k_select RI bs_lpc omd (tv mu nu) budget
              amt_omd_pos amt_omd_lt_one (amt_tv_nonneg mu nu)
              Hbudget Harch) as [k Hk].
  exists k.
  apply (le_trans _ (mult (r_pow omd k) (tv mu nu))).
  - exact (bounded_softmax_tv_iter enum enum_nonempty temp temp_pos
             Delta Delta_pos z z_lb z_ub expf expf_pos expf_zero
             expf_plus expf_mono_lt expf_mono_le bs_swap bs_abs bs_lpc
             sum_eq_list k mu nu Hmu Hnu).
  - exact (lt_le_iff _ _ (inl Hk)).
Defined.


(* ================= Certificate-slot in-place discharge (signature-keeping) ================= *)
(* The bs_swap slot: derived outright from the sum_eq_list slot by the list    *)
(* Fubini combinatorics (full-argument supply through                          *)
(* p7d_swap_of_sum_eq_list; the slot is not an independent interface position). *)

Context {DO : DecidableOrder RI}.

Theorem amtr_bs_swap : forall f : S -> S -> R,
  Id (sum_over_S (fun s : S => sum_over_S (fun s' : S => f s s')))
     (sum_over_S (fun s' : S => sum_over_S (fun s : S => f s s'))).
Proof.
  intro f.
  exact (p7d_swap_of_sum_eq_list enum sum_eq_list f).
Defined.

(* The bs_abs slot: abs nonneg identity (supplied by ali_abs_ge_zero_id). *)
Theorem amtr_bs_abs : forall a : R, le zero a -> Id (abs a) a.
Proof.
  intros a Ha.
  exact (ali_abs_ge_zero_id a Ha).
Defined.

(* The bs_lpc slot: mixed strict/non-strict additive order preservation
   (supplied by fa53_lt_plus_compat_lt_le_dec). *)
Theorem amtr_bs_lpc : forall a b c d : R,
  lt a b -> le c d -> lt (plus a c) (plus b d).
Proof.
  intros a b c d Hab Hcd.
  exact (@fa53_lt_plus_compat_lt_le_dec RI DO a b c d Hab Hcd).
Defined.

End BoundedSoftmaxMixTime.

(* ================= Concrete implementation reading block ================= *)

(* The five expf-slot fields: projections of the real_expf_realizable
   packaging. The Id-face slots (expf_zero/plus) take the canonical-carrier
   req form at the req unit-equality. *)
Definition amtr_expf : Real -> Real := projT1 real_expf_realizable.

Theorem amtr_expf_pos : forall x : Real, real_lt real_zero (amtr_expf x).
Proof.
  intro x.
  exact (fst (projT2 real_expf_realizable) x).
Defined.

Theorem amtr_expf_zero : real_eq (amtr_expf real_zero) real_one.
Proof.
  exact (fst (snd (projT2 real_expf_realizable))).
Defined.

Theorem amtr_expf_plus : forall a b : Real,
  real_eq (amtr_expf (real_plus a b)) (real_mult (amtr_expf a) (amtr_expf b)).
Proof.
  exact (fst (snd (snd (projT2 real_expf_realizable)))).
Defined.

Theorem amtr_expf_mono_lt : forall a b : Real,
  real_lt a b -> real_lt (amtr_expf a) (amtr_expf b).
Proof.
  exact (fst (snd (snd (snd (projT2 real_expf_realizable))))).
Defined.

Theorem amtr_expf_mono_le : forall a b : Real,
  real_le a b -> real_le (amtr_expf a) (amtr_expf b).
Proof.
  exact (snd (snd (snd (snd (projT2 real_expf_realizable))))).
Defined.

(* The fold machine agrees elementwise with the landed bs_list_sum,
   by induction on the enumeration. *)
Section AmtResSumEqListIdt.

Context {RI : RealInterfaceEnhanced}.
Local Existing Instance RI_base.
Context {SS : StateSpace RI}.

Fixpoint amtr_idt_list_sum (f : S -> R) (l : list S) : R :=
  match l with
  | nil => @zero RI
  | x :: t => @plus RI (f x) (amtr_idt_list_sum f t)
  end.

Definition amtr_idt_sumf (en : list S) (f : S -> R) : R :=
  amtr_idt_list_sum f en.

Theorem amtr_sum_eq_list : forall (en : list S) (g : S -> R),
  Id (amtr_idt_sumf en g) (AttnDoeblin.bs_list_sum g en).
Proof.
  intros en g.
  unfold amtr_idt_sumf.
  induction en as [| x t IH].
  - exact id_refl.
  - simpl. exact (id_cong2 (@plus RI) id_refl IH).
Defined.

End AmtResSumEqListIdt.

Import RealInterfaceEnhancedMod.
Import UpReqConcFin2.

(* temp/Delta/z/enum slots: Fin-2 non-degenerate instance readings
   (direct reference to the cf2 module). Statement-face surgery, per the
   landed UpReqConcFin2 precedent: the bare slot tokens are re-pointed to
   the concrete informative carriers. *)
Notation req := real_eq.
Notation lt := real_lt.
Notation le := real_le.

Theorem amtr_temp_pos : lt zero cf2_temp.
Proof.
  exact cf2_temp_pos.
Defined.

Theorem amtr_Delta_pos : lt zero cf2_Delta.
Proof.
  exact cf2_Delta_pos.
Defined.

Theorem amtr_z_lb : forall s s' : bool, le (opp cf2_Delta) (cf2_z s s').
Proof.
  exact cf2_z_lb.
Defined.

Theorem amtr_z_ub : forall s s' : bool, le (cf2_z s s') cf2_Delta.
Proof.
  exact cf2_z_ub.
Defined.

(* The enum-slot nonemptiness, restated as a Set-sorted sigT witness
   (InT carrier, witnessing true). *)
Theorem amtr_enum_nonempty : sigT (fun t : bool => InT t cf2_enum2).
Proof.
  exact (existT _ true (InT_here true (false :: nil))).
Defined.

(* ================= Assumption audit of the discharge block (all Closed) ================= *)

Print Assumptions amt_ds_lt_one.
Print Assumptions amt_omd_pos.
Print Assumptions amt_tv_nonneg.
Print Assumptions amt_one_eq.
Print Assumptions amt_omd_lt_one.
Print Assumptions amt_attention_mixing_time.
Print Assumptions amt_attention_mixing_time_le.
Print Assumptions amtr_bs_swap.
Print Assumptions amtr_bs_abs.
Print Assumptions amtr_bs_lpc.
Print Assumptions amtr_expf_pos.
Print Assumptions amtr_expf_zero.
Print Assumptions amtr_expf_plus.
Print Assumptions amtr_expf_mono_lt.
Print Assumptions amtr_expf_mono_le.
Print Assumptions amtr_sum_eq_list.
Print Assumptions amtr_temp_pos.
Print Assumptions amtr_Delta_pos.
Print Assumptions amtr_z_lb.
Print Assumptions amtr_z_ub.
Print Assumptions amtr_enum_nonempty.
