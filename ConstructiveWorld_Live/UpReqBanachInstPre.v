(* ========================================================================= *)
(* Module   : UpReqBanachInstPre                                             *)
(* Mission.  The concrete Banach-algebra pre-class instance over the Real    *)
(*            carrier, in five loads: the exp_neg element face [bxn_*] (the  *)
(*            exponential at the additive inverse, alternating-sign series   *)
(*            shapes at the negative unit, vanishing tail at negative zero); *)
(*            the Real-carrier pre-class assembly [bxip_*] (39-field weak    *)
(*            class, germ equality, field discharges, the concrete instance, *)
(*            the raw-pinning walls); the multiplication laws [bxem_*]; the  *)
(*            canonical recovery faces [bxst_*]; the separation field [spt_*]. *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp, UpReqBanachExp, *)
(*            UpReqBanachExpDef, UpReqBanachExpBasic, UpReqNormConv,         *)
(*            UpReqBanachCauchyD, UpReqBanachInstB, UpReqBanachInst,         *)
(*            UpReqBanachInstReal, UpReqBanachClassExt, UpReqBanachLimUniq;  *)
(*            Stdlib QArith, QArith.Qabs, ZArith, Arith, Lia.                *)
(* References. The Banach-algebra stack of this development (explicit-       *)
(*            carrier [BanachAlg], canonical representatives [bxib_qnorm],   *)
(*            the Real instance [bxra_*], the separation field [bxce_sep]);  *)
(*            rational absolute value with triangle inequality.              *)
(* Constructivity. Every statement face is carried by [Set]: comparisons at  *)
(*            the decidable gates [QltT]/[QleT']/[QeqT], carrier equality    *)
(*            [bae]/[Id], witnesses in [sigT], bounds in [NatLe]; the field  *)
(*            [bxip_bcoef_wd] carries its congruence premise at the          *)
(*            decidable [QeqT] face (the library mirror keeps a Stdlib       *)
(*            [Qeq] premise there) and the raw-pinning absurdity concludes   *)
(*            at the decidable-false [QeqT (0#1) (1#1)]; Stdlib [Qlt]/[Qeq]  *)
(*            reasoning stays inside proof bodies; all items close [Defined].*)
(*            Extraction-clean surgery: the pre-class types every           *)
(*            informative field on the concrete Real-carrier faces (no      *)
(*            value-dependent slots), the smoke tests state the concrete    *)
(*            germ face, and the separation assembly [spt_*] is stated on   *)
(*            the raw Real faces with the completeness premise as an        *)
(*            explicit Set argument [spt_real_pre_complete] and the         *)
(*            concrete bridge [spt_real_alg_of], so no record slot and no   *)
(*            downstream statement needs a class-instance literal at        *)
(*            extraction time.                                              *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                    *)
(*            UpReqBanachInstPre.v (this directory as workdir).               *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import UpReqBanachExp.
Require Import UpReqBanachExpDef.
Require Import UpReqBanachExpBasic.
Require Import UpReqNormConv.
Require Import UpReqBanachCauchyD.
Require Import UpReqBanachInstB.
Require Import UpReqBanachInst.
Require Import UpReqBanachInstReal.
Require Import UpReqBanachClassExt.
Require Import UpReqBanachLimUniq.
From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith Arith.Arith.
From Stdlib Require Import Lia.

(* ============================================================ *)
(* Section A. The exp_neg element face: the exponential at the   *)
(* additive inverse [bxn_*], with convergence specification.     *)
(*                                                               *)
(* Honest note: the inverse law [(e^a)^{-1} = e^{-a}] itself     *)
(* needs the exponential addition law; this section supplies its *)
(* standing reference faces: the element, the convergence        *)
(* specification, and the alternating-sign series shapes.        *)
(* ============================================================ *)

(* The exp_neg element: the exponential at the additive inverse of [a]. *)
Definition bxn_exp_neg (BA : Set) (bae : BA -> BA -> Set)
           (B : BanachAlg BA bae) (a : BA) : BA :=
  bxdef_exp BA bae B (@bopp BA bae B a).

(* Convergence specification: exp_neg is the limit of the partial sums at [bopp a]. *)
Lemma bxn_exp_neg_spec : forall (BA : Set) (bae : BA -> BA -> Set)
                               (B : BanachAlg BA bae) (a : BA),
  blim BA bae B (fun n => exp_series_partial BA bae B (@bopp BA bae B a) n)
       (bxn_exp_neg BA bae B a).
Proof.
  intros BA bae B a. exact (bxdef_exp_spec BA bae B (@bopp BA bae B a)).
Defined.

(* Eps/N-unfolded form of the specification. *)
Lemma bxn_exp_neg_spec_eps : forall (BA : Set) (bae : BA -> BA -> Set)
                                    (B : BanachAlg BA bae) (a : BA) (eps : Q),
  QltT 0 eps ->
  sigT (fun N : nat => forall n : nat,
    NatLe N n ->
    QltT (@bnorm BA bae B (@bplus BA bae B
             (exp_series_partial BA bae B (@bopp BA bae B a) n)
             (@bopp BA bae B (bxn_exp_neg BA bae B a)))) eps).
Proof.
  intros BA bae B a eps Heps.
  exact (bxdef_exp_spec_eps BA bae B (@bopp BA bae B a) eps Heps).
Defined.

(* ---- The alternating-sign series shapes at the negative unit.  *)
(* (The class carries no multiplicative inverse field, so the       *)
(* carrier of [(-1)^k] is [bmult (bopp bone) ...]: even powers are  *)
(* [bae bone], odd powers are [bae (bopp bone)].)                  *)

(* The negative unit squares to the unit. *)
Lemma bxn_mone_sq : forall (BA : Set) (bae : BA -> BA -> Set) (B : BanachAlg BA bae),
  bae (@bmult BA bae B (@bopp BA bae B (@bone BA bae B))
                     (@bopp BA bae B (@bone BA bae B)))
      (@bone BA bae B).
Proof.
  intros BA bae B.
  eapply (@bae_trans BA bae B).
  { apply (@bopp_unique BA bae B
        (@bmult BA bae B (@bopp BA bae B (@bone BA bae B))
                         (@bopp BA bae B (@bone BA bae B)))
        (@bopp BA bae B (@bone BA bae B))).
    (* The product plus the negative unit equals zero. *)
    eapply (@bae_trans BA bae B).
    { exact (@bplus_comm BA bae B
          (@bmult BA bae B (@bopp BA bae B (@bone BA bae B))
                           (@bopp BA bae B (@bone BA bae B)))
          (@bopp BA bae B (@bone BA bae B))). }
    eapply (@bae_trans BA bae B).
    { exact (@bae_sym BA bae B _ _
        (@bae_trans BA bae B _ _ _
          (@bdistrib_l BA bae B (@bopp BA bae B (@bone BA bae B))
                              (@bone BA bae B)
                              (@bopp BA bae B (@bone BA bae B)))
          (@bplus_wd BA bae B
              (@bmult BA bae B (@bopp BA bae B (@bone BA bae B)) (@bone BA bae B))
              (@bmult BA bae B (@bopp BA bae B (@bone BA bae B))
                               (@bopp BA bae B (@bone BA bae B)))
              (@bopp BA bae B (@bone BA bae B))
              (@bmult BA bae B (@bopp BA bae B (@bone BA bae B))
                               (@bopp BA bae B (@bone BA bae B)))
              (@bmult_one_r BA bae B (@bopp BA bae B (@bone BA bae B)))
              (@bae_refl BA bae B (@bmult BA bae B (@bopp BA bae B (@bone BA bae B))
                                                (@bopp BA bae B (@bone BA bae B))))))). }
    eapply (@bae_trans BA bae B).
    { exact (@bmult_wd BA bae B
          (@bopp BA bae B (@bone BA bae B))
          (@bplus BA bae B (@bone BA bae B) (@bopp BA bae B (@bone BA bae B)))
          (@bopp BA bae B (@bone BA bae B)) (@bzero BA bae B)
          (@bae_refl BA bae B (@bopp BA bae B (@bone BA bae B)))
          (@bplus_opp BA bae B (@bone BA bae B))). }
    exact (@bmult_zero BA bae B (@bopp BA bae B (@bone BA bae B))). }
  exact (@bae_sym BA bae B _ _
    (@bopp_unique BA bae B (@bone BA bae B) (@bopp BA bae B (@bone BA bae B))
                  (@bplus_opp BA bae B (@bone BA bae B)))).
Defined.

(* The step-two function on naturals (the even-power carrier; defined *)
(* in-tree to avoid a Stdlib name dependence).                        *)
Fixpoint bxn_double (n : nat) : nat :=
  match n with
  | 0%nat => 0%nat
  | Datatypes.S m => Datatypes.S (Datatypes.S (bxn_double m))
  end.

(* Even powers of the negative unit equal the unit. *)
Lemma bxn_series_mone_even : forall (BA : Set) (bae : BA -> BA -> Set)
                                    (B : BanachAlg BA bae) (k : nat),
  bae (bpow BA bae B (@bopp BA bae B (@bone BA bae B)) (bxn_double k))
      (@bone BA bae B).
Proof.
  intros BA bae B k. induction k as [| j IHj].
  - exact (@bae_refl BA bae B (@bone BA bae B)).
  - change (bxn_double (Datatypes.S j))
      with (Datatypes.S (Datatypes.S (bxn_double j))).
    change (bpow BA bae B (@bopp BA bae B (@bone BA bae B))
                 (Datatypes.S (Datatypes.S (bxn_double j))))
      with (@bmult BA bae B
              (@bmult BA bae B (bpow BA bae B (@bopp BA bae B (@bone BA bae B))
                                                (bxn_double j))
                                (@bopp BA bae B (@bone BA bae B)))
              (@bopp BA bae B (@bone BA bae B))).
    eapply (@bae_trans BA bae B).
    { exact (@bmult_wd BA bae B
          (@bmult BA bae B (bpow BA bae B (@bopp BA bae B (@bone BA bae B))
                                            (bxn_double j))
                           (@bopp BA bae B (@bone BA bae B)))
          (@bopp BA bae B (@bone BA bae B))
          (@bmult BA bae B (@bone BA bae B) (@bopp BA bae B (@bone BA bae B)))
          (@bopp BA bae B (@bone BA bae B))
          (@bmult_wd BA bae B (bpow BA bae B (@bopp BA bae B (@bone BA bae B))
                                               (bxn_double j))
                              (@bopp BA bae B (@bone BA bae B))
                              (@bone BA bae B) (@bopp BA bae B (@bone BA bae B))
                              IHj (@bae_refl BA bae B (@bopp BA bae B (@bone BA bae B))))
          (@bae_refl BA bae B (@bopp BA bae B (@bone BA bae B)))). }
    eapply (@bae_trans BA bae B).
    { exact (@bmult_wd BA bae B
          (@bmult BA bae B (@bone BA bae B) (@bopp BA bae B (@bone BA bae B)))
          (@bopp BA bae B (@bone BA bae B))
          (@bopp BA bae B (@bone BA bae B)) (@bopp BA bae B (@bone BA bae B))
          (@bmult_one_l BA bae B (@bopp BA bae B (@bone BA bae B)))
          (@bae_refl BA bae B (@bopp BA bae B (@bone BA bae B)))). }
    exact (bxn_mone_sq BA bae B).
Defined.

(* Odd powers of the negative unit equal the negative unit. *)
Lemma bxn_series_mone_odd : forall (BA : Set) (bae : BA -> BA -> Set)
                                   (B : BanachAlg BA bae) (k : nat),
  bae (bpow BA bae B (@bopp BA bae B (@bone BA bae B))
                     (Datatypes.S (bxn_double k)))
      (@bopp BA bae B (@bone BA bae B)).
Proof.
  intros BA bae B k.
  change (bpow BA bae B (@bopp BA bae B (@bone BA bae B))
                 (Datatypes.S (bxn_double k)))
    with (@bmult BA bae B (bpow BA bae B (@bopp BA bae B (@bone BA bae B))
                                           (bxn_double k))
                          (@bopp BA bae B (@bone BA bae B))).
  eapply (@bae_trans BA bae B).
  { exact (@bmult_wd BA bae B (bpow BA bae B (@bopp BA bae B (@bone BA bae B))
                                               (bxn_double k))
                              (@bopp BA bae B (@bone BA bae B))
                              (@bone BA bae B) (@bopp BA bae B (@bone BA bae B))
                              (bxn_series_mone_even BA bae B k)
                              (@bae_refl BA bae B (@bopp BA bae B (@bone BA bae B)))). }
  exact (@bmult_one_l BA bae B (@bopp BA bae B (@bone BA bae B))).
Defined.

(* ---- Norm faces and the negative-zero tail (used by the vanishing series). ---- *)

(* Norm of the additive inverse (class-field exit). *)
Lemma bxn_bnorm_opp : forall (BA : Set) (bae : BA -> BA -> Set)
                             (B : BanachAlg BA bae) (a : BA),
  Id (@bnorm BA bae B (@bopp BA bae B a)) (@bnorm BA bae B a).
Proof.
  intros BA bae B a. exact (@bnorm_opp BA bae B a).
Defined.

(* A [QleT'] transport along [Id] on the right argument. *)
Lemma bxn_qleT'_id_r : forall x y z : Q, QleT' x y -> Id y z -> QleT' x z.
Proof.
  intros x y z H1 H2. destruct H2. exact H1.
Defined.

(* Norm of a power of the additive inverse: bounded by the norm of [a] to the same power. *)
Lemma bxn_bnorm_bpow_opp : forall (BA : Set) (bae : BA -> BA -> Set)
                                  (B : BanachAlg BA bae) (a : BA) (k : nat),
  QleT' (@bnorm BA bae B (bpow BA bae B (@bopp BA bae B a) k))
        (q_pow (@bnorm BA bae B a) k).
Proof.
  intros BA bae B a k.
  apply (bxn_qleT'_id_r _ _ _
           (bnorm_bpow BA bae B (@bopp BA bae B a) k)).
  exact (id_cong (fun x => q_pow x k) (@bnorm_opp BA bae B a)).
Defined.

(* The negative zero equals zero. *)
Lemma bxn_opp_bzero : forall (BA : Set) (bae : BA -> BA -> Set) (B : BanachAlg BA bae),
  bae (@bopp BA bae B (@bzero BA bae B)) (@bzero BA bae B).
Proof.
  intros BA bae B.
  eapply (@bae_trans BA bae B).
  { exact (@bae_sym BA bae B _ _ (@bplus_zero BA bae B (@bopp BA bae B (@bzero BA bae B)))). }
  eapply (@bae_trans BA bae B).
  { exact (@bae_sym BA bae B _ _ (@bplus_comm BA bae B (@bzero BA bae B)
                                                 (@bopp BA bae B (@bzero BA bae B)))). }
  exact (@bplus_opp BA bae B (@bzero BA bae B)).
Defined.

(* Tail: positive powers of the negative zero equal zero. *)
Lemma bxn_bpow_opp_zero_tail : forall (BA : Set) (bae : BA -> BA -> Set)
                                      (B : BanachAlg BA bae) (k : nat),
  bae (bpow BA bae B (@bopp BA bae B (@bzero BA bae B)) (Datatypes.S k))
      (@bzero BA bae B).
Proof.
  intros BA bae B k. induction k as [| j IHj].
  - change (bpow BA bae B (@bopp BA bae B (@bzero BA bae B)) (Datatypes.S 0%nat))
      with (@bmult BA bae B (@bone BA bae B) (@bopp BA bae B (@bzero BA bae B))).
    eapply (@bae_trans BA bae B).
    { exact (@bmult_one_l BA bae B (@bopp BA bae B (@bzero BA bae B))). }
    exact (bxn_opp_bzero BA bae B).
  - change (bpow BA bae B (@bopp BA bae B (@bzero BA bae B))
                 (Datatypes.S (Datatypes.S j)))
      with (@bmult BA bae B (bpow BA bae B (@bopp BA bae B (@bzero BA bae B))
                                             (Datatypes.S j))
                            (@bopp BA bae B (@bzero BA bae B))).
    eapply (@bae_trans BA bae B).
    { exact (@bmult_wd BA bae B (bpow BA bae B (@bopp BA bae B (@bzero BA bae B))
                                                 (Datatypes.S j))
                                (@bopp BA bae B (@bzero BA bae B))
                                (@bzero BA bae B) (@bzero BA bae B)
                                IHj (bxn_opp_bzero BA bae B)). }
    exact (@bmult_zero BA bae B (@bzero BA bae B)).
Defined.

(* At the negative zero every series term beyond the head vanishes. *)
Lemma bxn_esp_term_opp_zero : forall (BA : Set) (bae : BA -> BA -> Set)
                                     (B : BanachAlg BA bae) (k : nat) (q : Q),
  bae (@bmult BA bae B (bpow BA bae B (@bopp BA bae B (@bzero BA bae B))
                                        (Datatypes.S k))
                       (@bcoef BA bae B q))
      (@bzero BA bae B).
Proof.
  intros BA bae B k q.
  eapply (@bae_trans BA bae B).
  { exact (@bmult_wd BA bae B (bpow BA bae B (@bopp BA bae B (@bzero BA bae B))
                                               (Datatypes.S k))
                              (@bcoef BA bae B q)
                              (@bzero BA bae B) (@bcoef BA bae B q)
                              (bxn_bpow_opp_zero_tail BA bae B k)
                              (@bae_refl BA bae B (@bcoef BA bae B q))). }
  eapply (@bae_trans BA bae B).
  { exact (@bcoef_comm BA bae B q (@bzero BA bae B)). }
  exact (@bmult_zero BA bae B (@bcoef BA bae B q)).
Defined.

(* The partial sums of the exponential at the negative zero all equal the unit. *)
Lemma bxn_series_opp_zero : forall (BA : Set) (bae : BA -> BA -> Set)
                                   (B : BanachAlg BA bae) (n : nat),
  bae (exp_series_partial BA bae B (@bopp BA bae B (@bzero BA bae B)) n)
      (@bone BA bae B).
Proof.
  intros BA bae B n. induction n as [| m IHm].
  - change (exp_series_partial BA bae B (@bopp BA bae B (@bzero BA bae B)) 0%nat)
      with (@bone BA bae B).
    exact (@bae_refl BA bae B (@bone BA bae B)).
  - change (exp_series_partial BA bae B (@bopp BA bae B (@bzero BA bae B))
                 (Datatypes.S m))
      with (@bplus BA bae B (exp_series_partial BA bae B (@bopp BA bae B (@bzero BA bae B)) m)
              (@bmult BA bae B (bpow BA bae B (@bopp BA bae B (@bzero BA bae B))
                                                (Datatypes.S m))
                                (@bcoef BA bae B (/ q_fact (Datatypes.S m))))).
    eapply (@bae_trans BA bae B).
    { exact (@bplus_wd BA bae B (exp_series_partial BA bae B (@bopp BA bae B (@bzero BA bae B)) m)
                        (@bmult BA bae B (bpow BA bae B (@bopp BA bae B (@bzero BA bae B))
                                                          (Datatypes.S m))
                                          (@bcoef BA bae B (/ q_fact (Datatypes.S m))))
                        (@bone BA bae B) (@bzero BA bae B)
                        IHm
                        (bxn_esp_term_opp_zero BA bae B m (/ q_fact (Datatypes.S m)))). }
    exact (@bplus_zero BA bae B (@bone BA bae B)).
Defined.

(* Limit neighborhood face: the unit and exp_neg at negative zero have *)
(* arbitrarily close norms.  (The full carrier identity exp(0) = 1     *)
(* would need a cancellation field, which the class does not carry;    *)
(* this is the neighborhood form of that unresolved face.)            *)
Lemma bxn_exp_neg_zero_close : forall (BA : Set) (bae : BA -> BA -> Set)
                                      (B : BanachAlg BA bae) (eps : Q),
  QltT 0 eps ->
  QltT (@bnorm BA bae B (@bplus BA bae B (@bone BA bae B)
                          (@bopp BA bae B (bxn_exp_neg BA bae B (@bzero BA bae B))))) eps.
Proof.
  intros BA bae B eps Heps.
  destruct (bxn_exp_neg_spec BA bae B (@bzero BA bae B) eps Heps)
    as [N HN].
  specialize (HN N (NatLe_lift N N (Nat.le_refl N))).
  pose proof (@bnorm_wd BA bae B
      (@bplus BA bae B (exp_series_partial BA bae B (@bopp BA bae B (@bzero BA bae B)) N)
                (@bopp BA bae B (bxn_exp_neg BA bae B (@bzero BA bae B))))
      (@bplus BA bae B (@bone BA bae B)
                (@bopp BA bae B (bxn_exp_neg BA bae B (@bzero BA bae B))))
      (@bplus_wd BA bae B (exp_series_partial BA bae B (@bopp BA bae B (@bzero BA bae B)) N)
                  (@bopp BA bae B (bxn_exp_neg BA bae B (@bzero BA bae B)))
                  (@bone BA bae B) (@bopp BA bae B (bxn_exp_neg BA bae B (@bzero BA bae B)))
                  (bxn_series_opp_zero BA bae B N)
                  (@bae_refl BA bae B (@bopp BA bae B (bxn_exp_neg BA bae B (@bzero BA bae B)))))) as HWn.
  exact (QeqT_Qlt_bool_cong _ _ eps HWn HN).
Defined.

(* ============================================================ *)
(* Section B. The Real-carrier pre-class assembly [bxip_*]:      *)
(* head evaluation, germ equality, the 39-field weak class, the  *)
(* pointwise field discharges, the first concrete instance.      *)
(* ============================================================ *)

(* Head evaluation: [Real -> Q] (definitional). *)
Definition bxip_head (x : Real) : Q := projT1 x 0%nat.

(* Constant-real constructor ([real_const] of S02 is transparent: the head *)
(* reduces definitionally).                                                *)
Definition bxip_cR (q : Q) : Real := real_const q.

Lemma bxip_head_cR : forall q : Q, Id (bxip_head (bxip_cR q)) q.
Proof.
  intro q. unfold bxip_head, bxip_cR.
  cbn [projT1]. apply id_refl.
Defined.

(* Germ equality: canonical germs (Set carrier). *)
Definition bxip_bae_germ (a b : Real) : Set :=
  Id (bxib_qnorm (bxip_head a)) (bxib_qnorm (bxip_head b)).

(* The norm: [Qabs of bxib_qnorm of head]. *)
Definition bxip_bnorm_f (x : Real) : Q := Qabs (bxib_qnorm (bxip_head x)).

(* Operations: rational arithmetic on heads, then renormalization (constants included). *)
Definition bxip_bplus_f (x y : Real) : Real :=
  bxip_cR (bxib_qnorm (bxip_head x + bxip_head y)%Q).
Definition bxip_bmult_f (x y : Real) : Real :=
  bxip_cR (bxib_qnorm (bxip_head x * bxip_head y)%Q).
Definition bxip_bopp_f (x : Real) : Real :=
  bxip_cR (bxib_qnorm (- bxip_head x)%Q).
Definition bxip_bzero_f : Real := bxip_cR 0%Q.
Definition bxip_bone_f : Real := bxip_cR 1%Q.
Definition bxip_bcoef_f (q : Q) : Real := bxip_cR (bxib_qnorm q).

(* Head-face restoration (operation outputs reduce definitionally). *)
Lemma bxip_head_bplus : forall x y : Real,
  Id (bxip_head (bxip_bplus_f x y)) (bxib_qnorm (bxip_head x + bxip_head y)%Q).
Proof.
  intros x y. unfold bxip_head, bxip_bplus_f, bxip_cR.
  cbn [projT1]. apply id_refl.
Defined.

Lemma bxip_head_bmult : forall x y : Real,
  Id (bxip_head (bxip_bmult_f x y)) (bxib_qnorm (bxip_head x * bxip_head y)%Q).
Proof.
  intros x y. unfold bxip_head, bxip_bmult_f, bxip_cR.
  cbn [projT1]. apply id_refl.
Defined.

Lemma bxip_head_bopp : forall x : Real,
  Id (bxip_head (bxip_bopp_f x)) (bxib_qnorm (- bxip_head x)%Q).
Proof.
  intro x. unfold bxip_head, bxip_bopp_f, bxip_cR.
  cbn [projT1]. apply id_refl.
Defined.

(* ---- Q-layer working pieces ---- *)

(* QeqT congruence of multiplication. *)
Lemma bxip_qeqT_cong_mult : forall a b c d : Q,
  QeqT a b -> QeqT c d -> QeqT (a * c)%Q (b * d)%Q.
Proof.
  intros a b c d Hab Hcd.
  apply qeq_imp_qeqT.
  rewrite (qeqT_imp_qeq a b Hab), (qeqT_imp_qeq c d Hcd).
  apply Qeq_refl.
Defined.

(* [Qabs (x*y) = Qabs x * Qabs y] (built here; the Stdlib name is absent). *)
Lemma bxip_qabs_mult : forall x y : Q, QeqT (Qabs (x * y)%Q) (Qabs x * Qabs y%Q).
Proof.
  intros [n d] [m e].
  apply qeq_imp_qeqT. unfold Qabs, Qmult, Qeq; simpl.
  rewrite Z.abs_mul. ring.
Defined.

(* [Qabs] is nonnegative ([QleT'] leaf). *)
Lemma bxip_qleT_zero_abs_qn : forall x : Q, QleT' 0 (Qabs (bxib_qnorm x)).
Proof.
  intros [n d]. destruct n as [|p|p];
    apply Qle_to_QleT'; unfold Qle, Qabs, bxib_qnorm; cbn; lia.
Defined.

(* Equal rationals have [Id]-equal carriers. *)
Lemma bxip_id_of_eq : forall (A : Set) (x y : A), x = y -> Id x y.
Proof.
  intros A x y H. rewrite H. apply id_refl.
Defined.

(* The absolute value of the quotient by a common divisor is unchanged by sign. *)
Lemma bxip_zabs_div_opp : forall p g : Z,
  g <> 0%Z -> Z.divide g p -> Z.divide g (Z.opp p) ->
  Id (Z.abs (Z.div (Z.opp p) g)) (Z.abs (Z.div p g)).
Proof.
  intros p g Hg0 Hp Hn.
  assert (Hdp : (p = Z.mul g (Z.div p g))%Z)
    by (exact (match bxib_div_exact p g Hg0 Hp
               in (@Id _ _ y) return (p = y)
               with id_refl => eq_refl end)).
  assert (Hdn : (Z.opp p = Z.mul g (Z.div (Z.opp p) g))%Z)
    by (exact (match bxib_div_exact (Z.opp p) g Hg0 Hn
               in (@Id _ _ y) return (Z.opp p = y)
               with id_refl => eq_refl end)).
  assert (Hq : (Z.div (Z.opp p) g = Z.opp (Z.div p g))%Z).
  { apply (Z.mul_reg_l (Z.div (Z.opp p) g) (Z.opp (Z.div p g)) g Hg0).
    rewrite <- Hdn. replace p with (Z.mul g (Z.div p g)) at 1
      by (symmetry; exact Hdp).
    ring. }
  rewrite Hq, Z.abs_opp. reflexivity.
Defined.

(* The absolute norm of the additive inverse is unchanged. *)
Lemma bxip_qabs_opp_norm : forall u : Q,
  Id (Qabs (bxib_qnorm (Qopp u))) (Qabs (bxib_qnorm u)).
Proof.
  intro u. apply bxip_id_of_eq.
  destruct u as [n d]. destruct n as [|p|p].
  - reflexivity.
  - change (Qopp (Qmake (Zpos p) d)) with (Qmake (Zneg p) d).
    rewrite bxib_qnorm_neg_shape, bxib_qnorm_pos_shape.
    unfold Qabs. cbn [Qnum Qden].
    change (Zneg p) with (- (Zpos p))%Z.
    rewrite (Z.gcd_opp_l (Zpos p) (Z.pos d)).
    f_equal.
    assert (Hg0 : Z.gcd (Zpos p) (Z.pos d) <> 0%Z).
    { intro H0.
      destruct (Z.gcd_divide_l (Zpos p) (Z.pos d)) as [k Hk].
      rewrite H0, Z.mul_0_r in Hk. discriminate Hk. }
    assert (Hid : Id (Z.abs (Z.div (Z.opp (Zpos p)) (Z.gcd (Zpos p) (Z.pos d))))
                     (Z.abs (Z.div (Zpos p) (Z.gcd (Zpos p) (Z.pos d))))).
    { apply bxip_zabs_div_opp.
      - exact Hg0.
      - exact (Z.gcd_divide_l (Zpos p) (Z.pos d)).
      - destruct (Z.gcd_divide_l (Zpos p) (Z.pos d)) as [k Hk].
        exists (-k)%Z. rewrite Hk at 1. ring. }
    exact (match Hid with id_refl => eq_refl end).
  - change (Qopp (Qmake (Zneg p) d)) with (Qmake (Zpos p) d).
    rewrite bxib_qnorm_pos_shape, bxib_qnorm_neg_shape.
    unfold Qabs. cbn [Qnum Qden].
    change (Zneg p) with (- (Zpos p))%Z.
    rewrite (Z.gcd_opp_l (Zpos p) (Z.pos d)).
    f_equal.
    assert (Hg0 : Z.gcd (Zpos p) (Z.pos d) <> 0%Z).
    { intro H0.
      destruct (Z.gcd_divide_l (Zpos p) (Z.pos d)) as [k Hk].
      rewrite H0, Z.mul_0_r in Hk. discriminate Hk. }
    assert (Hid : Id (Z.abs (Z.div (Z.opp (Zpos p)) (Z.gcd (Zpos p) (Z.pos d))))
                     (Z.abs (Z.div (Zpos p) (Z.gcd (Zpos p) (Z.pos d))))).
    { apply bxip_zabs_div_opp.
      - exact Hg0.
      - exact (Z.gcd_divide_l (Zpos p) (Z.pos d)).
      - destruct (Z.gcd_divide_l (Zpos p) (Z.pos d)) as [k Hk].
        exists (-k)%Z. rewrite Hk at 1. ring. }
    symmetry. exact (match Hid with id_refl => eq_refl end).
Defined.

(* Fixed-point pins of the canonical representative at gcd-normal positive pairs. *)
Lemma bxip_qnorm_pos_pair_fix : forall w t : positive,
  (Z.gcd (Zpos w) (Z.pos t) = Z.pos 1)%Z ->
  Id (bxib_qnorm (Qmake (Zpos w) t)) (Qmake (Zpos w) t).
Proof.
  intros w t Hg1.
  rewrite bxib_qnorm_pos_shape, Hg1.
  repeat rewrite Z.div_1_r.
  reflexivity.
Defined.

(* Absolute-value shell of the same fixed point (application-friendly form). *)
Lemma bxip_qnorm_abs_pair_fix : forall w t : positive,
  (Z.gcd (Zpos w) (Z.pos t) = Z.pos 1)%Z ->
  Id (bxib_qnorm (Qabs (Qmake (Zpos w) t))) (Qabs (Qmake (Zpos w) t)).
Proof.
  intros w t Hg1.
  change (Id (bxib_qnorm (Qmake (Zpos w) t)) (Qmake (Zpos w) t)).
  apply bxip_qnorm_pos_pair_fix. exact Hg1.
Defined.

(* ---- Norm bridges over the germ equality ---- *)

Lemma bxip_norm_wd : forall a b : Real,
  bxip_bae_germ a b -> Id (bxip_bnorm_f a) (bxip_bnorm_f b).
Proof.
  intros a b Hab. unfold bxip_bnorm_f.
  apply (id_cong Qabs). exact Hab.
Defined.

Lemma bxip_norm_wd_qeqt : forall a b : Real,
  bxip_bae_germ a b -> QeqT (bxip_bnorm_f a) (bxip_bnorm_f b).
Proof. intros a b Hab. apply bxib_qeqT_of_id. apply bxip_norm_wd. exact Hab. Defined.

(* The norm pinning reduces to the original rational absolute value. *)
Lemma bxip_norm_coef_qeqt : forall q : Q,
  QeqT (bxip_bnorm_f (bxip_bcoef_f q)) (Qabs q).
Proof.
  intro q.
  apply qeq_imp_qeqT.
  unfold bxip_bnorm_f, bxip_bcoef_f.
  rewrite (bxip_head_cR (bxib_qnorm q)).
  rewrite (bxib_qnorm_fix_id q).
  apply (Qeq_trans _ (Qabs (bxib_qnorm q))).
  - apply Qabs_wd. apply Qeq_refl.
  - apply (Qeq_trans _ (Qabs q)).
    + apply Qabs_wd. apply qeqT_imp_qeq. apply bxib_qnorm_fix.
    + apply Qeq_refl.
Defined.

(* The original raw pinning face, made precise: the [Qabs]-shell pinning *)
(* in [Id] form at a non-normal representative is unsatisfiable.         *)
Lemma bxip_raw_pin_wall :
  Id (bxip_bnorm_f (bxip_bcoef_f (2#4)%Q)) (Qabs (2#4)%Q) ->
  Id (1#2)%Q (2#4)%Q.
Proof.
  intro H.
  change (Id (Qabs (bxib_qnorm (bxib_qnorm (2#4)%Q))) (Qabs (2#4)%Q)) in H.
  rewrite bxib_qnorm_fix_id in H.
  exact H.
Defined.

(* The raw pinning leads to the decidable-false quarter-half identity: *)
(* its conclusion face is carried by the decidable gate [QeqT].        *)
Lemma bxip_raw_pin_absurd : Id (1#2)%Q (2#4)%Q -> QeqT (0#1)%Q (1#1)%Q.
Proof.
  intro H.
  apply (False_rect (QeqT (0#1)%Q (1#1)%Q)).
  apply (id_cong Qnum) in H.
  change (Id (Zpos 1) (Zpos 2)) in H.
  inversion H.
Defined.

(* ---- The 39-field weak pre-class over the germ equality ----
   (a field-by-field mirror of the library pre-class [bxin_BanachAlgPre];
   the congruence field [bxip_bcoef_wd] carries its premise at the
   decidable [QeqT] face.  Every informative field is typed on the
   concrete Real-carrier faces [bxip_bae_germ]/[bxip_b*_f] instead of
   other fields, so no slot is value-dependent and the whole record
   extracts as plain data).                                             *)

Class bxip_BanachAlgPre := {
  bxip_BA : Set;
  bxip_bae : Real -> Real -> Set;
  bxip_bae_refl   : forall a : Real, bxip_bae_germ a a;
  bxip_bae_sym    : forall a b : Real, bxip_bae_germ a b -> bxip_bae_germ b a;
  bxip_bae_trans  : forall a b c : Real,
    bxip_bae_germ a b -> bxip_bae_germ b c -> bxip_bae_germ a c;
  bxip_bzero : Real;
  bxip_bone : Real;
  bxip_bplus : Real -> Real -> Real;
  bxip_bmult : Real -> Real -> Real;
  bxip_bopp : Real -> Real;
  bxip_bcoef : Q -> Real;
  bxip_bnorm : Real -> Q;
  bxip_bplus_assoc : forall a b c : Real,
    bxip_bae_germ (bxip_bplus_f a (bxip_bplus_f b c))
             (bxip_bplus_f (bxip_bplus_f a b) c);
  bxip_bplus_comm  : forall a b : Real,
    bxip_bae_germ (bxip_bplus_f a b) (bxip_bplus_f b a);
  bxip_bplus_zero  : forall a : Real,
    bxip_bae_germ (bxip_bplus_f a bxip_bzero_f) a;
  bxip_bplus_opp   : forall a : Real,
    bxip_bae_germ (bxip_bplus_f a (bxip_bopp_f a)) bxip_bzero_f;
  bxip_bmult_assoc : forall a b c : Real,
    bxip_bae_germ (bxip_bmult_f a (bxip_bmult_f b c))
             (bxip_bmult_f (bxip_bmult_f a b) c);
  bxip_bmult_one_l : forall a : Real, bxip_bae_germ (bxip_bmult_f bxip_bone_f a) a;
  bxip_bmult_one_r : forall a : Real, bxip_bae_germ (bxip_bmult_f a bxip_bone_f) a;
  bxip_bdistrib_l  : forall a b c : Real,
    bxip_bae_germ (bxip_bmult_f a (bxip_bplus_f b c))
             (bxip_bplus_f (bxip_bmult_f a b) (bxip_bmult_f a c));
  bxip_bdistrib_r  : forall a b c : Real,
    bxip_bae_germ (bxip_bmult_f (bxip_bplus_f a b) c)
             (bxip_bplus_f (bxip_bmult_f a c) (bxip_bmult_f b c));
  bxip_bmult_zero  : forall a : Real,
    bxip_bae_germ (bxip_bmult_f a bxip_bzero_f) bxip_bzero_f;
  bxip_bplus_wd : forall a b c d : Real,
    bxip_bae_germ a c -> bxip_bae_germ b d ->
    bxip_bae_germ (bxip_bplus_f a b) (bxip_bplus_f c d);
  bxip_bmult_wd : forall a b c d : Real,
    bxip_bae_germ a c -> bxip_bae_germ b d ->
    bxip_bae_germ (bxip_bmult_f a b) (bxip_bmult_f c d);
  bxip_bopp_wd  : forall a b : Real,
    bxip_bae_germ a b -> bxip_bae_germ (bxip_bopp_f a) (bxip_bopp_f b);
  bxip_bnorm_wd : forall a b : Real,
    bxip_bae_germ a b -> QeqT (bxip_bnorm_f a) (bxip_bnorm_f b);
  bxip_bcoef_zero : bxip_bae_germ (bxip_bcoef_f 0%Q) bxip_bzero_f;
  bxip_bcoef_one  : bxip_bae_germ (bxip_bcoef_f 1%Q) bxip_bone_f;
  bxip_bcoef_mult : forall q r : Q,
    bxip_bae_germ (bxip_bcoef_f (q * r)%Q)
             (bxip_bmult_f (bxip_bcoef_f q) (bxip_bcoef_f r));
  bxip_bcoef_comm : forall (q : Q) (a : Real),
    bxip_bae_germ (bxip_bmult_f a (bxip_bcoef_f q))
             (bxip_bmult_f (bxip_bcoef_f q) a);
  bxip_bcoef_plus : forall q r : Q,
    bxip_bae_germ (bxip_bplus_f (bxip_bcoef_f q) (bxip_bcoef_f r))
             (bxip_bcoef_f (q + r)%Q);
  bxip_bcoef_wd : forall q r : Q,
    QeqT q r -> bxip_bae_germ (bxip_bcoef_f q) (bxip_bcoef_f r);
  bxip_bnorm_zero : Id (bxip_bnorm_f bxip_bzero_f) 0%Q;
  bxip_bnorm_one  : Id (bxip_bnorm_f bxip_bone_f) 1%Q;
  bxip_bnorm_opp  : forall a : Real, Id (bxip_bnorm_f (bxip_bopp_f a)) (bxip_bnorm_f a);
  bxip_bnorm_pos  : forall a : Real, QleT' 0 (bxip_bnorm_f a);
  bxip_bnorm_plus : forall a b : Real,
    QleT' (bxip_bnorm_f (bxip_bplus_f a b)) (bxip_bnorm_f a + bxip_bnorm_f b)%Q;
  bxip_bnorm_mult : forall a b : Real,
    QleT' (bxip_bnorm_f (bxip_bmult_f a b)) (bxip_bnorm_f a * bxip_bnorm_f b)%Q;
  bxip_bnorm_coef : forall q : Q, QeqT (bxip_bnorm_f (bxip_bcoef_f q)) (Qabs q);
}.

(* The completeness statement over the pre-class: the sequence face is   *)
(* carried by the concrete Real carrier, the comparison faces by the     *)
(* class fields [bxip_bnorm]/[bxip_bplus]/[bxip_bopp].                   *)
Definition bxip_pre_complete (p : bxip_BanachAlgPre) : Set :=
  forall (u : nat -> Real),
    (forall eps : Q, QltT 0 eps ->
      sigT (fun N : nat => forall m n : nat,
        NatLe N m -> NatLe N n ->
        QltT (@bxip_bnorm p
          (@bxip_bplus p (u m) (@bxip_bopp p (u n)))) eps)) ->
    sigT (fun l : Real => forall eps : Q, QltT 0 eps ->
      sigT (fun N : nat => forall n : nat,
        NatLe N n ->
        QltT (@bxip_bnorm p
          (@bxip_bplus p (u n) (@bxip_bopp p l))) eps)).

(* ---- Field-by-field discharges ---- *)

(* The three equivalence laws. *)
Lemma bxip_f_refl : forall a : Real, bxip_bae_germ a a.
Proof. intro a. apply id_refl. Defined.

Lemma bxip_f_sym : forall a b : Real, bxip_bae_germ a b -> bxip_bae_germ b a.
Proof. intros a b H. apply id_sym. exact H. Defined.

Lemma bxip_f_trans : forall a b c : Real,
  bxip_bae_germ a b -> bxip_bae_germ b c -> bxip_bae_germ a c.
Proof. intros a b c H1 H2. apply (id_trans H1 H2). Defined.

(* ---- Additive group ---- *)

Lemma bxip_f_plus_assoc : forall a b c : Real,
  bxip_bae_germ (bxip_bplus_f a (bxip_bplus_f b c))
                (bxip_bplus_f (bxip_bplus_f a b) c).
Proof.
  intros a b c. unfold bxip_bae_germ.
  rewrite (bxip_head_bplus a (bxip_bplus_f b c)).
  rewrite (bxip_head_bplus b c).
  rewrite (bxip_head_bplus (bxip_bplus_f a b) c).
  rewrite (bxip_head_bplus a b).
  rewrite (bxib_qnorm_fix_id (bxip_head a + bxib_qnorm (bxip_head b + bxip_head c))%Q).
  rewrite (bxib_qnorm_fix_id (bxib_qnorm (bxip_head a + bxip_head b)%Q + bxip_head c)%Q).
  apply bxib_qnorm_id_of_qeqT.
  apply (bxib_qeqT_trans _ (bxip_head a + (bxip_head b + bxip_head c))%Q).
  - apply bxib_qeqT_cong_plus; [apply bxib_qeqT_refl | apply bxib_qnorm_fix].
  - apply (bxib_qeqT_trans _ (bxip_head a + bxip_head b + bxip_head c)%Q).
    + apply qeq_imp_qeqT. apply Qplus_assoc.
    + apply bxib_qeqT_cong_plus;
        [apply bxib_qeqT_sym; apply bxib_qnorm_fix | apply bxib_qeqT_refl].
Defined.

Lemma bxip_f_plus_comm : forall a b : Real,
  bxip_bae_germ (bxip_bplus_f a b) (bxip_bplus_f b a).
Proof.
  intros a b. unfold bxip_bae_germ.
  rewrite (bxip_head_bplus a b), (bxip_head_bplus b a).
  rewrite (bxib_qnorm_fix_id (bxip_head a + bxip_head b)%Q).
  rewrite (bxib_qnorm_fix_id (bxip_head b + bxip_head a)%Q).
  apply bxib_qnorm_id_of_qeqT.
  apply qeq_imp_qeqT. apply Qplus_comm.
Defined.

Lemma bxip_f_plus_zero : forall a : Real,
  bxip_bae_germ (bxip_bplus_f a bxip_bzero_f) a.
Proof.
  intro a. unfold bxip_bae_germ.
  rewrite (bxip_head_bplus a bxip_bzero_f).
  unfold bxip_bzero_f.
  rewrite (bxip_head_cR 0%Q).
  rewrite (bxib_qnorm_fix_id (bxip_head a + 0%Q)%Q).
  apply bxib_qnorm_id_of_qeqT.
  apply qeq_imp_qeqT.
  apply (Qeq_trans _ (bxip_head a)).
  - apply Qplus_0_r.
  - apply Qeq_refl.
Defined.

Lemma bxip_f_plus_opp : forall a : Real,
  bxip_bae_germ (bxip_bplus_f a (bxip_bopp_f a)) bxip_bzero_f.
Proof.
  intro a. unfold bxip_bae_germ.
  rewrite (bxip_head_bplus a (bxip_bopp_f a)).
  rewrite (bxip_head_bopp a).
  unfold bxip_bzero_f.
  rewrite (bxip_head_cR 0%Q).
  rewrite (bxib_qnorm_fix_id (bxip_head a + bxib_qnorm (- bxip_head a)%Q)%Q).
  apply bxib_qnorm_id_of_qeqT.
  apply (bxib_qeqT_trans _ (bxip_head a + (- bxip_head a))%Q).
  - apply bxib_qeqT_cong_plus;
      [apply bxib_qeqT_refl | apply bxib_qnorm_fix].
  - apply qeq_imp_qeqT. apply Qplus_opp_r.
Defined.

(* ---- Multiplicative group ---- *)

Lemma bxip_f_mult_assoc : forall a b c : Real,
  bxip_bae_germ (bxip_bmult_f a (bxip_bmult_f b c))
                (bxip_bmult_f (bxip_bmult_f a b) c).
Proof.
  intros a b c. unfold bxip_bae_germ.
  rewrite (bxip_head_bmult a (bxip_bmult_f b c)).
  rewrite (bxip_head_bmult b c).
  rewrite (bxip_head_bmult (bxip_bmult_f a b) c).
  rewrite (bxip_head_bmult a b).
  rewrite (bxib_qnorm_fix_id (bxip_head a * bxib_qnorm (bxip_head b * bxip_head c))%Q).
  rewrite (bxib_qnorm_fix_id (bxib_qnorm (bxip_head a * bxip_head b)%Q * bxip_head c)%Q).
  apply bxib_qnorm_id_of_qeqT.
  apply (bxib_qeqT_trans _ (bxip_head a * (bxip_head b * bxip_head c))%Q).
  - apply bxip_qeqT_cong_mult; [apply bxib_qeqT_refl | apply bxib_qnorm_fix].
  - apply (bxib_qeqT_trans _ (bxip_head a * bxip_head b * bxip_head c)%Q).
    + apply qeq_imp_qeqT. apply Qmult_assoc.
    + apply bxip_qeqT_cong_mult;
        [apply bxib_qeqT_sym; apply bxib_qnorm_fix | apply bxib_qeqT_refl].
Defined.

Lemma bxip_f_mult_one_l : forall a : Real,
  bxip_bae_germ (bxip_bmult_f bxip_bone_f a) a.
Proof.
  intro a. unfold bxip_bae_germ.
  rewrite (bxip_head_bmult bxip_bone_f a).
  unfold bxip_bone_f.
  rewrite (bxip_head_cR 1%Q).
  rewrite (bxib_qnorm_fix_id (1%Q * bxip_head a)%Q).
  apply bxib_qnorm_id_of_qeqT.
  apply qeq_imp_qeqT. apply Qmult_1_l.
Defined.

Lemma bxip_f_mult_one_r : forall a : Real,
  bxip_bae_germ (bxip_bmult_f a bxip_bone_f) a.
Proof.
  intro a. unfold bxip_bae_germ.
  rewrite (bxip_head_bmult a bxip_bone_f).
  unfold bxip_bone_f.
  rewrite (bxip_head_cR 1%Q).
  rewrite (bxib_qnorm_fix_id (bxip_head a * 1%Q)%Q).
  apply bxib_qnorm_id_of_qeqT.
  apply qeq_imp_qeqT. apply Qmult_1_r.
Defined.

(* ---- Distributivity ---- *)

Lemma bxip_f_distrib_l : forall a b c : Real,
  bxip_bae_germ (bxip_bmult_f a (bxip_bplus_f b c))
                (bxip_bplus_f (bxip_bmult_f a b) (bxip_bmult_f a c)).
Proof.
  intros a b c. unfold bxip_bae_germ.
  rewrite (bxip_head_bmult a (bxip_bplus_f b c)).
  rewrite (bxip_head_bplus b c).
  rewrite (bxip_head_bplus (bxip_bmult_f a b) (bxip_bmult_f a c)).
  rewrite (bxip_head_bmult a b), (bxip_head_bmult a c).
  rewrite (bxib_qnorm_fix_id (bxip_head a * bxib_qnorm (bxip_head b + bxip_head c))%Q).
  rewrite (bxib_qnorm_fix_id (bxib_qnorm (bxip_head a * bxip_head b)%Q
                              + bxib_qnorm (bxip_head a * bxip_head c))%Q).
  apply bxib_qnorm_id_of_qeqT.
  apply (bxib_qeqT_trans _ (bxip_head a * (bxip_head b + bxip_head c))%Q).
  - apply bxip_qeqT_cong_mult; [apply bxib_qeqT_refl | apply bxib_qnorm_fix].
  - apply (bxib_qeqT_trans _ (bxip_head a * bxip_head b + bxip_head a * bxip_head c)%Q).
    + apply qeq_imp_qeqT. apply Qmult_plus_distr_r.
    + apply bxib_qeqT_cong_plus;
        [apply bxib_qeqT_sym; apply bxib_qnorm_fix |
         apply bxib_qeqT_sym; apply bxib_qnorm_fix].
Defined.

Lemma bxip_f_distrib_r : forall a b c : Real,
  bxip_bae_germ (bxip_bmult_f (bxip_bplus_f a b) c)
                (bxip_bplus_f (bxip_bmult_f a c) (bxip_bmult_f b c)).
Proof.
  intros a b c. unfold bxip_bae_germ.
  rewrite (bxip_head_bmult (bxip_bplus_f a b) c).
  rewrite (bxip_head_bplus a b).
  rewrite (bxip_head_bplus (bxip_bmult_f a c) (bxip_bmult_f b c)).
  rewrite (bxip_head_bmult a c), (bxip_head_bmult b c).
  rewrite (bxib_qnorm_fix_id (bxib_qnorm (bxip_head a + bxip_head b)%Q * bxip_head c)%Q).
  rewrite (bxib_qnorm_fix_id (bxib_qnorm (bxip_head a * bxip_head c)%Q
                              + bxib_qnorm (bxip_head b * bxip_head c))%Q).
  apply bxib_qnorm_id_of_qeqT.
  apply (bxib_qeqT_trans _ ((bxip_head a + bxip_head b) * bxip_head c)%Q).
  - apply bxip_qeqT_cong_mult; [apply bxib_qnorm_fix | apply bxib_qeqT_refl].
  - apply (bxib_qeqT_trans _ (bxip_head a * bxip_head c + bxip_head b * bxip_head c)%Q).
    + apply qeq_imp_qeqT. apply Qmult_plus_distr_l.
    + apply bxib_qeqT_cong_plus;
        [apply bxib_qeqT_sym; apply bxib_qnorm_fix |
         apply bxib_qeqT_sym; apply bxib_qnorm_fix].
Defined.

Lemma bxip_f_mult_zero : forall a : Real,
  bxip_bae_germ (bxip_bmult_f a bxip_bzero_f) bxip_bzero_f.
Proof.
  intro a. unfold bxip_bae_germ.
  rewrite (bxip_head_bmult a bxip_bzero_f).
  unfold bxip_bzero_f.
  rewrite (bxip_head_cR 0%Q).
  rewrite (bxib_qnorm_fix_id (bxip_head a * 0%Q)%Q).
  apply bxib_qnorm_id_of_qeqT.
  apply qeq_imp_qeqT. apply Qmult_0_r.
Defined.

(* ---- Well-definedness trio ---- *)

Lemma bxip_f_plus_wd : forall a b c d : Real,
  bxip_bae_germ a c -> bxip_bae_germ b d ->
  bxip_bae_germ (bxip_bplus_f a b) (bxip_bplus_f c d).
Proof.
  intros a b c d Hac Hbd. unfold bxip_bae_germ.
  rewrite (bxip_head_bplus a b), (bxip_head_bplus c d).
  rewrite (bxib_qnorm_fix_id (bxip_head a + bxip_head b)%Q).
  rewrite (bxib_qnorm_fix_id (bxip_head c + bxip_head d)%Q).
  apply bxib_qnorm_id_of_qeqT.
  apply bxib_qeqT_cong_plus.
  - apply (bxib_qeqT_trans _ (bxib_qnorm (bxip_head a))).
    + apply bxib_qeqT_sym. apply bxib_qnorm_fix.
    + apply (bxib_qeqT_trans _ (bxib_qnorm (bxip_head c))).
      * apply bxib_qeqT_of_id. exact Hac.
      * apply bxib_qnorm_fix.
  - apply (bxib_qeqT_trans _ (bxib_qnorm (bxip_head b))).
    + apply bxib_qeqT_sym. apply bxib_qnorm_fix.
    + apply (bxib_qeqT_trans _ (bxib_qnorm (bxip_head d))).
      * apply bxib_qeqT_of_id. exact Hbd.
      * apply bxib_qnorm_fix.
Defined.

Lemma bxip_f_mult_wd : forall a b c d : Real,
  bxip_bae_germ a c -> bxip_bae_germ b d ->
  bxip_bae_germ (bxip_bmult_f a b) (bxip_bmult_f c d).
Proof.
  intros a b c d Hac Hbd. unfold bxip_bae_germ.
  rewrite (bxip_head_bmult a b), (bxip_head_bmult c d).
  rewrite (bxib_qnorm_fix_id (bxip_head a * bxip_head b)%Q).
  rewrite (bxib_qnorm_fix_id (bxip_head c * bxip_head d)%Q).
  apply bxib_qnorm_id_of_qeqT.
  apply bxip_qeqT_cong_mult.
  - apply (bxib_qeqT_trans _ (bxib_qnorm (bxip_head a))).
    + apply bxib_qeqT_sym. apply bxib_qnorm_fix.
    + apply (bxib_qeqT_trans _ (bxib_qnorm (bxip_head c))).
      * apply bxib_qeqT_of_id. exact Hac.
      * apply bxib_qnorm_fix.
  - apply (bxib_qeqT_trans _ (bxib_qnorm (bxip_head b))).
    + apply bxib_qeqT_sym. apply bxib_qnorm_fix.
    + apply (bxib_qeqT_trans _ (bxib_qnorm (bxip_head d))).
      * apply bxib_qeqT_of_id. exact Hbd.
      * apply bxib_qnorm_fix.
Defined.

Lemma bxip_f_opp_wd : forall a b : Real,
  bxip_bae_germ a b -> bxip_bae_germ (bxip_bopp_f a) (bxip_bopp_f b).
Proof.
  intros a b Hab. unfold bxip_bae_germ.
  rewrite (bxip_head_bopp a), (bxip_head_bopp b).
  rewrite (bxib_qnorm_fix_id (- bxip_head a)%Q).
  rewrite (bxib_qnorm_fix_id (- bxip_head b)%Q).
  apply bxib_qnorm_id_of_qeqT.
  apply bxib_qeqT_cong_opp.
  apply (bxib_qeqT_trans _ (bxib_qnorm (bxip_head a))).
  - apply bxib_qeqT_sym. apply bxib_qnorm_fix.
  - apply (bxib_qeqT_trans _ (bxib_qnorm (bxip_head b))).
    + apply bxib_qeqT_of_id. exact Hab.
    + apply bxib_qnorm_fix.
Defined.

(* ---- Scalar embedding face ---- *)

Lemma bxip_f_coef_zero : bxip_bae_germ (bxip_bcoef_f 0%Q) bxip_bzero_f.
Proof.
  unfold bxip_bae_germ, bxip_bcoef_f, bxip_bzero_f.
  rewrite (bxip_head_cR (bxib_qnorm 0%Q)).
  rewrite (bxip_head_cR 0%Q).
  rewrite (bxib_qnorm_fix_id 0%Q).
  apply id_refl.
Defined.

Lemma bxip_f_coef_one : bxip_bae_germ (bxip_bcoef_f 1%Q) bxip_bone_f.
Proof.
  unfold bxip_bae_germ, bxip_bcoef_f, bxip_bone_f.
  rewrite (bxip_head_cR (bxib_qnorm 1%Q)).
  rewrite (bxip_head_cR 1%Q).
  rewrite (bxib_qnorm_fix_id 1%Q).
  apply id_refl.
Defined.

Lemma bxip_f_coef_mult : forall q r : Q,
  bxip_bae_germ (bxip_bcoef_f (q * r)%Q)
                (bxip_bmult_f (bxip_bcoef_f q) (bxip_bcoef_f r)).
Proof.
  intros q r. unfold bxip_bae_germ.
  rewrite (bxip_head_bmult (bxip_bcoef_f q) (bxip_bcoef_f r)).
  unfold bxip_bcoef_f.
  repeat rewrite bxip_head_cR.
  rewrite (bxib_qnorm_fix_id (q * r)%Q).
  rewrite (bxib_qnorm_fix_id (bxib_qnorm q * bxib_qnorm r)%Q).
  apply bxib_qnorm_id_of_qeqT.
  apply bxib_qeqT_sym.
  apply bxip_qeqT_cong_mult; apply bxib_qnorm_fix.
Defined.

Lemma bxip_f_coef_comm : forall (q : Q) (a : Real),
  bxip_bae_germ (bxip_bmult_f a (bxip_bcoef_f q))
                (bxip_bmult_f (bxip_bcoef_f q) a).
Proof.
  intros q a. unfold bxip_bae_germ.
  rewrite (bxip_head_bmult a (bxip_bcoef_f q)).
  rewrite (bxip_head_bmult (bxip_bcoef_f q) a).
  unfold bxip_bcoef_f.
  repeat rewrite bxip_head_cR.
  rewrite (bxib_qnorm_fix_id (bxip_head a * bxib_qnorm q)%Q).
  rewrite (bxib_qnorm_fix_id (bxib_qnorm q * bxip_head a)%Q).
  apply bxib_qnorm_id_of_qeqT.
  apply qeq_imp_qeqT. apply Qmult_comm.
Defined.

(* Scalar additivity of the embedding. *)
Lemma bxip_f_coef_plus : forall q r : Q,
  bxip_bae_germ (bxip_bplus_f (bxip_bcoef_f q) (bxip_bcoef_f r))
                (bxip_bcoef_f (q + r)%Q).
Proof.
  intros q r. unfold bxip_bae_germ.
  rewrite (bxip_head_bplus (bxip_bcoef_f q) (bxip_bcoef_f r)).
  unfold bxip_bcoef_f.
  repeat rewrite bxip_head_cR.
  rewrite (bxib_qnorm_fix_id (bxib_qnorm q + bxib_qnorm r)%Q).
  rewrite (bxib_qnorm_fix_id (q + r)%Q).
  apply bxib_qnorm_id_of_qeqT.
  apply bxib_qeqT_cong_plus; apply bxib_qnorm_fix.
Defined.

(* Congruence of the embedding, premise at the decidable [QeqT] face. *)
Lemma bxip_f_coef_wd : forall q r : Q,
  QeqT q r -> bxip_bae_germ (bxip_bcoef_f q) (bxip_bcoef_f r).
Proof.
  intros q r Hqr. unfold bxip_bae_germ, bxip_bcoef_f.
  repeat rewrite bxip_head_cR.
  rewrite (bxib_qnorm_fix_id q), (bxib_qnorm_fix_id r).
  apply bxib_qnorm_id_of_qeqT.
  exact Hqr.
Defined.

(* ---- Norm face ---- *)

Lemma bxip_f_norm_zero : Id (bxip_bnorm_f bxip_bzero_f) 0%Q.
Proof.
  unfold bxip_bnorm_f, bxip_bzero_f.
  rewrite (bxip_head_cR 0%Q).
  apply id_refl.
Defined.

Lemma bxip_f_norm_one : Id (bxip_bnorm_f bxip_bone_f) 1%Q.
Proof.
  unfold bxip_bnorm_f, bxip_bone_f.
  rewrite (bxip_head_cR 1%Q).
  apply id_refl.
Defined.

Lemma bxip_f_norm_opp : forall a : Real,
  Id (bxip_bnorm_f (bxip_bopp_f a)) (bxip_bnorm_f a).
Proof.
  intro a.
  change (Id (Qabs (bxib_qnorm (bxib_qnorm (- bxip_head a)%Q)))
             (Qabs (bxib_qnorm (bxip_head a)))).
  rewrite (bxib_qnorm_fix_id (- bxip_head a)%Q).
  apply bxip_qabs_opp_norm.
Defined.

Lemma bxip_f_norm_pos : forall a : Real, QleT' 0 (bxip_bnorm_f a).
Proof.
  intro a. unfold bxip_bnorm_f. apply bxip_qleT_zero_abs_qn.
Defined.

Lemma bxip_f_norm_plus : forall a b : Real,
  QleT' (bxip_bnorm_f (bxip_bplus_f a b))
        (bxip_bnorm_f a + bxip_bnorm_f b)%Q.
Proof.
  intros a b. unfold bxip_bnorm_f.
  rewrite (bxip_head_bplus a b).
  rewrite (bxib_qnorm_fix_id (bxip_head a + bxip_head b)%Q).
  apply Qle_to_QleT'.
  apply (Qle_trans _ (Qabs (bxip_head a + bxip_head b)%Q)).
  - apply QleT'_to_Qle. apply qeq_imp_qle.
    apply qeq_imp_qeqT. apply Qabs_wd. apply qeqT_imp_qeq. apply bxib_qnorm_fix.
  - apply (Qle_trans _ (Qabs (bxip_head a) + Qabs (bxip_head b))%Q).
    + apply Qabs_triangle.
    + apply QleT'_to_Qle. apply qeq_imp_qle.
      apply qeq_imp_qeqT. apply Qplus_comp.
      * apply Qeq_sym. apply Qabs_wd. apply qeqT_imp_qeq. apply bxib_qnorm_fix.
      * apply Qeq_sym. apply Qabs_wd. apply qeqT_imp_qeq. apply bxib_qnorm_fix.
Defined.

Lemma bxip_f_norm_mult : forall a b : Real,
  QleT' (bxip_bnorm_f (bxip_bmult_f a b))
        (bxip_bnorm_f a * bxip_bnorm_f b)%Q.
Proof.
  intros a b. unfold bxip_bnorm_f.
  rewrite (bxip_head_bmult a b).
  rewrite (bxib_qnorm_fix_id (bxip_head a * bxip_head b)%Q).
  apply Qle_to_QleT'.
  apply (Qle_trans _ (Qabs (bxip_head a) * Qabs (bxip_head b))%Q).
  - apply QleT'_to_Qle. apply qeq_imp_qle.
    apply qeq_imp_qeqT. apply (Qeq_trans (Qabs (bxib_qnorm (bxip_head a * bxip_head b)%Q))
                     (Qabs (bxip_head a * bxip_head b)%Q)
                     (Qabs (bxip_head a) * Qabs (bxip_head b))%Q).
    + apply Qabs_wd. apply qeqT_imp_qeq. apply bxib_qnorm_fix.
    + apply qeqT_imp_qeq. apply bxip_qabs_mult.
  - apply QleT'_to_Qle. apply qeq_imp_qle.
    apply qeq_imp_qeqT. apply Qmult_comp.
    * apply Qeq_sym. apply Qabs_wd. apply qeqT_imp_qeq. apply bxib_qnorm_fix.
    * apply Qeq_sym. apply Qabs_wd. apply qeqT_imp_qeq. apply bxib_qnorm_fix.
Defined.

(* ---- The concrete instance: the first Real-carrier pre-class assembly. ---- *)

Instance bxip_real_pre : bxip_BanachAlgPre := {|
  bxip_BA := Real;
  bxip_bae := bxip_bae_germ;
  bxip_bae_refl := bxip_f_refl;
  bxip_bae_sym := bxip_f_sym;
  bxip_bae_trans := bxip_f_trans;
  bxip_bzero := bxip_bzero_f;
  bxip_bone := bxip_bone_f;
  bxip_bplus := bxip_bplus_f;
  bxip_bmult := bxip_bmult_f;
  bxip_bopp := bxip_bopp_f;
  bxip_bcoef := bxip_bcoef_f;
  bxip_bnorm := bxip_bnorm_f;
  bxip_bplus_assoc := bxip_f_plus_assoc;
  bxip_bplus_comm := bxip_f_plus_comm;
  bxip_bplus_zero := bxip_f_plus_zero;
  bxip_bplus_opp := bxip_f_plus_opp;
  bxip_bmult_assoc := bxip_f_mult_assoc;
  bxip_bmult_one_l := bxip_f_mult_one_l;
  bxip_bmult_one_r := bxip_f_mult_one_r;
  bxip_bdistrib_l := bxip_f_distrib_l;
  bxip_bdistrib_r := bxip_f_distrib_r;
  bxip_bmult_zero := bxip_f_mult_zero;
  bxip_bplus_wd := bxip_f_plus_wd;
  bxip_bmult_wd := bxip_f_mult_wd;
  bxip_bopp_wd := bxip_f_opp_wd;
  bxip_bnorm_wd := bxip_norm_wd_qeqt;
  bxip_bcoef_zero := bxip_f_coef_zero;
  bxip_bcoef_one := bxip_f_coef_one;
  bxip_bcoef_mult := bxip_f_coef_mult;
  bxip_bcoef_comm := bxip_f_coef_comm;
  bxip_bcoef_plus := bxip_f_coef_plus;
  bxip_bcoef_wd := bxip_f_coef_wd;
  bxip_bnorm_zero := bxip_f_norm_zero;
  bxip_bnorm_one := bxip_f_norm_one;
  bxip_bnorm_opp := bxip_f_norm_opp;
  bxip_bnorm_pos := bxip_f_norm_pos;
  bxip_bnorm_plus := bxip_f_norm_plus;
  bxip_bnorm_mult := bxip_f_norm_mult;
  bxip_bnorm_coef := bxip_norm_coef_qeqt;
|}.

(* Assembly smoke tests: each statement face is the concrete germ        *)
(* equality, discharged by the matching field discharger lemma.          *)
Lemma bxip_inst_smoke :
  bxip_bae_germ (bxip_bcoef_f 1%Q) bxip_bone_f.
Proof.
  exact bxip_f_coef_one.
Defined.

Lemma bxip_inst_smoke_plus : forall q r : Q,
  bxip_bae_germ (bxip_bplus_f (bxip_bcoef_f q) (bxip_bcoef_f r))
                (bxip_bcoef_f (q + r)%Q).
Proof.
  intros q r.
  exact (bxip_f_coef_plus q r).
Defined.

Lemma bxip_inst_smoke_wd : forall q r : Q,
  QeqT q r ->
  bxip_bae_germ (bxip_bcoef_f q) (bxip_bcoef_f r).
Proof.
  intros q r Hqr.
  exact (bxip_f_coef_wd q r Hqr).
Defined.

(* Projection shape checks: the projected fields of the concrete         *)
(* instance reduce definitionally to the raw faces, exercised at the     *)
(* decidable [Id] gate.                                                  *)
Definition bxip_inst_proj_coef :
  Id (@bxip_bcoef bxip_real_pre 1%Q) (bxip_bcoef_f 1%Q) := id_refl.

Definition bxip_inst_proj_plus (q r : Q) :
  Id (@bxip_bplus bxip_real_pre (@bxip_bcoef bxip_real_pre q)
                                (@bxip_bcoef bxip_real_pre r))
     (bxip_bplus_f (bxip_bcoef_f q) (bxip_bcoef_f r)) := id_refl.

Definition bxip_inst_proj_norm (q : Q) :
  Id (@bxip_bnorm bxip_real_pre (@bxip_bcoef bxip_real_pre q))
     (bxip_bnorm_f (bxip_bcoef_f q)) := id_refl.

(* ============================================================ *)
(* Section C. The multiplication laws [bxem_*] on the            *)
(* rational-expression carrier [bxib_E]: definitions, the QeqT   *)
(* congruence of multiplication, and the algebra laws.           *)
(* ============================================================ *)

Definition bxem_mult (a b : bxib_E) : bxib_E := bxib_emult a b.

Definition bxem_one : bxib_E := bxib_esc 1%Q.

(* QeqT congruence of multiplication (the Stdlib-shaped contract). *)
Lemma bxem_qeqT_cong_mult : forall a b c d : Q,
  QeqT a b -> QeqT c d -> QeqT (Qmult a c) (Qmult b d).
Proof.
  intros a b c d Hab Hcd. apply qeq_imp_qeqT.
  apply qeqT_imp_qeq in Hab. apply qeqT_imp_qeq in Hcd.
  rewrite <- Hab, <- Hcd. apply Qeq_refl.
Defined.

(* General bridge: [bxib_bae x y] implies [QeqT (ev x) (ev y)]. *)
Lemma bxem_qeqT_of_bae : forall a b : bxib_E,
  bxib_bae a b -> QeqT (bxib_ev a) (bxib_ev b).
Proof.
  intros a b H.
  apply (bxib_qeqT_trans _ (bxib_qnorm (bxib_ev a)) _).
  - apply bxib_qeqT_sym. apply bxib_qnorm_fix.
  - apply (bxib_qeqT_trans _ (bxib_qnorm (bxib_ev b)) _).
    + exact (bxib_qeqT_of_id _ _ H).
    + apply bxib_qnorm_fix.
Defined.

(* Well-definedness of multiplication for the carrier equality. *)
Lemma bxem_mult_wd : forall a b c d : bxib_E,
  bxib_bae a c -> bxib_bae b d ->
  bxib_bae (bxem_mult a b) (bxem_mult c d).
Proof.
  intros a b c d Hac Hbd. unfold bxem_mult, bxib_bae.
  change (bxib_ev (bxib_emult a b))
    with (bxib_qnorm (Qmult (bxib_ev a) (bxib_ev b))).
  change (bxib_ev (bxib_emult c d))
    with (bxib_qnorm (Qmult (bxib_ev c) (bxib_ev d))).
  pose proof (bxem_qeqT_cong_mult (bxib_ev a) (bxib_ev c)
                (bxib_ev b) (bxib_ev d)
                (bxem_qeqT_of_bae a c Hac) (bxem_qeqT_of_bae b d Hbd)) as H.
  exact (id_trans
    (id_trans (bxib_qnorm_fix_id (Qmult (bxib_ev a) (bxib_ev b)))
              (bxib_qnorm_id_of_qeqT _ _ H))
    (id_sym (bxib_qnorm_fix_id (Qmult (bxib_ev c) (bxib_ev d))))).
Defined.

(* Associativity. *)
Lemma bxem_mult_assoc : forall a b c : bxib_E,
  bxib_bae (bxem_mult a (bxem_mult b c))
           (bxem_mult (bxem_mult a b) c).
Proof.
  intros a b c. unfold bxem_mult, bxib_bae.
  change (bxib_ev (bxib_emult a (bxib_emult b c)))
    with (bxib_qnorm (Qmult (bxib_ev a)
            (bxib_qnorm (Qmult (bxib_ev b) (bxib_ev c))))).
  change (bxib_ev (bxib_emult (bxib_emult a b) c))
    with (bxib_qnorm (Qmult (bxib_qnorm (Qmult (bxib_ev a) (bxib_ev b)))
                            (bxib_ev c))).
  apply bxib_qnorm_id_of_qeqT.
  apply (bxib_qeqT_trans _
    (Qmult (bxib_ev a) (Qmult (bxib_ev b) (bxib_ev c))) _).
  - apply (bxib_qeqT_trans _
      (Qmult (bxib_ev a)
             (bxib_qnorm (Qmult (bxib_ev b) (bxib_ev c)))) _).
    + apply bxib_qnorm_fix.
    + apply bxem_qeqT_cong_mult.
      * apply bxib_qeqT_refl.
      * apply bxib_qnorm_fix.
  - apply (bxib_qeqT_trans _
      (Qmult (Qmult (bxib_ev a) (bxib_ev b)) (bxib_ev c)) _).
    + apply qeq_imp_qeqT. apply Qmult_assoc.
    + apply (bxib_qeqT_trans _
        (Qmult (bxib_qnorm (Qmult (bxib_ev a) (bxib_ev b)))
               (bxib_ev c)) _).
      * apply bxem_qeqT_cong_mult.
        -- apply bxib_qeqT_sym. apply bxib_qnorm_fix.
        -- apply bxib_qeqT_refl.
      * apply bxib_qeqT_sym. apply bxib_qnorm_fix.
Defined.

(* Unit laws. *)
Lemma bxem_mult_one_l : forall a : bxib_E,
  bxib_bae (bxem_mult bxem_one a) a.
Proof.
  intro a. unfold bxem_mult, bxem_one, bxib_bae.
  change (bxib_ev (bxib_emult (bxib_esc 1%Q) a))
    with (bxib_qnorm (Qmult 1%Q (bxib_ev a))).
  apply (id_trans (bxib_qnorm_fix_id (Qmult 1%Q (bxib_ev a)))).
  apply bxib_qnorm_id_of_qeqT. apply qeq_imp_qeqT. apply Qmult_1_l.
Defined.

Lemma bxem_mult_one_r : forall a : bxib_E,
  bxib_bae (bxem_mult a bxem_one) a.
Proof.
  intro a. unfold bxem_mult, bxem_one, bxib_bae.
  change (bxib_ev (bxib_emult a (bxib_esc 1%Q)))
    with (bxib_qnorm (Qmult (bxib_ev a) 1%Q)).
  apply (id_trans (bxib_qnorm_fix_id (Qmult (bxib_ev a) 1%Q))).
  apply bxib_qnorm_id_of_qeqT. apply qeq_imp_qeqT. apply Qmult_1_r.
Defined.

(* Distributivities. *)
Lemma bxem_distrib_l : forall a b c : bxib_E,
  bxib_bae (bxem_mult a (bxib_eplus b c))
           (bxib_eplus (bxem_mult a b) (bxem_mult a c)).
Proof.
  intros a b c. unfold bxem_mult, bxib_bae.
  change (bxib_ev (bxib_emult a (bxib_eplus b c)))
    with (bxib_qnorm (Qmult (bxib_ev a)
            (bxib_qnorm (Qplus (bxib_ev b) (bxib_ev c))))).
  change (bxib_ev (bxib_eplus (bxib_emult a b) (bxib_emult a c)))
    with (bxib_qnorm (Qplus (bxib_qnorm (Qmult (bxib_ev a) (bxib_ev b)))
                            (bxib_qnorm (Qmult (bxib_ev a) (bxib_ev c))))).
  apply bxib_qnorm_id_of_qeqT.
  apply (bxib_qeqT_trans _
    (Qmult (bxib_ev a) (Qplus (bxib_ev b) (bxib_ev c))) _).
  - apply (bxib_qeqT_trans _
      (Qmult (bxib_ev a)
             (bxib_qnorm (Qplus (bxib_ev b) (bxib_ev c)))) _).
    + apply bxib_qnorm_fix.
    + apply bxem_qeqT_cong_mult.
      * apply bxib_qeqT_refl.
      * apply bxib_qnorm_fix.
  - apply (bxib_qeqT_trans _
      (Qplus (Qmult (bxib_ev a) (bxib_ev b))
             (Qmult (bxib_ev a) (bxib_ev c))) _).
    + apply qeq_imp_qeqT. apply Qmult_plus_distr_r.
    + apply (bxib_qeqT_trans _
        (Qplus (bxib_qnorm (Qmult (bxib_ev a) (bxib_ev b)))
               (bxib_qnorm (Qmult (bxib_ev a) (bxib_ev c)))) _).
      * apply bxib_qeqT_cong_plus.
        -- apply bxib_qeqT_sym. apply bxib_qnorm_fix.
        -- apply bxib_qeqT_sym. apply bxib_qnorm_fix.
      * apply bxib_qeqT_sym. apply bxib_qnorm_fix.
Defined.

Lemma bxem_distrib_r : forall a b c : bxib_E,
  bxib_bae (bxem_mult (bxib_eplus a b) c)
           (bxib_eplus (bxem_mult a c) (bxem_mult b c)).
Proof.
  intros a b c. unfold bxem_mult, bxib_bae.
  change (bxib_ev (bxib_emult (bxib_eplus a b) c))
    with (bxib_qnorm (Qmult (bxib_qnorm (Qplus (bxib_ev a) (bxib_ev b)))
                            (bxib_ev c))).
  change (bxib_ev (bxib_eplus (bxib_emult a c) (bxib_emult b c)))
    with (bxib_qnorm (Qplus (bxib_qnorm (Qmult (bxib_ev a) (bxib_ev c)))
                            (bxib_qnorm (Qmult (bxib_ev b) (bxib_ev c))))).
  apply bxib_qnorm_id_of_qeqT.
  apply (bxib_qeqT_trans _
    (Qmult (Qplus (bxib_ev a) (bxib_ev b)) (bxib_ev c)) _).
  - apply (bxib_qeqT_trans _
      (Qmult (bxib_qnorm (Qplus (bxib_ev a) (bxib_ev b)))
             (bxib_ev c)) _).
    + apply bxib_qnorm_fix.
    + apply bxem_qeqT_cong_mult.
      * apply bxib_qnorm_fix.
      * apply bxib_qeqT_refl.
  - apply (bxib_qeqT_trans _
      (Qplus (Qmult (bxib_ev a) (bxib_ev c))
             (Qmult (bxib_ev b) (bxib_ev c))) _).
    + apply qeq_imp_qeqT. apply Qmult_plus_distr_l.
    + apply (bxib_qeqT_trans _
        (Qplus (bxib_qnorm (Qmult (bxib_ev a) (bxib_ev c)))
               (bxib_qnorm (Qmult (bxib_ev b) (bxib_ev c)))) _).
      * apply bxib_qeqT_cong_plus.
        -- apply bxib_qeqT_sym. apply bxib_qnorm_fix.
        -- apply bxib_qeqT_sym. apply bxib_qnorm_fix.
      * apply bxib_qeqT_sym. apply bxib_qnorm_fix.
Defined.

(* Commutativity of the multiplication. *)
Lemma bxem_mult_comm : forall a b : bxib_E,
  bxib_bae (bxem_mult a b) (bxem_mult b a).
Proof.
  intros a b. unfold bxem_mult, bxib_bae.
  apply bxib_qnorm_id_of_qeqT.
  apply bxib_qnorm_qeqT_of_qeqT. apply qeq_imp_qeqT. apply Qmult_comm.
Defined.

(* Zero absorption. *)
Lemma bxem_mult_zero : forall a : bxib_E,
  bxib_bae (bxem_mult a bxib_ez) bxib_ez.
Proof.
  intro a. unfold bxem_mult, bxib_bae.
  change (bxib_ev (bxib_emult a bxib_ez))
    with (bxib_qnorm (Qmult (bxib_ev a) 0%Q)).
  change (bxib_ev bxib_ez) with (0#1)%Q.
  apply (id_trans (bxib_qnorm_fix_id (Qmult (bxib_ev a) 0%Q))).
  apply bxib_qnorm_id_of_qeqT. apply qeq_imp_qeqT. apply Qmult_0_r.
Defined.

(* Companion supply: well-definedness of the addition and the additive *)
(* inverse for the carrier equality (same degeneration technique).     *)
Lemma bxem_bplus_wd : forall a b c d : bxib_E,
  bxib_bae a c -> bxib_bae b d ->
  bxib_bae (bxib_eplus a b) (bxib_eplus c d).
Proof.
  intros a b c d Hac Hbd. unfold bxib_bae.
  change (bxib_ev (bxib_eplus a b))
    with (bxib_qnorm (Qplus (bxib_ev a) (bxib_ev b))).
  change (bxib_ev (bxib_eplus c d))
    with (bxib_qnorm (Qplus (bxib_ev c) (bxib_ev d))).
  pose proof (bxib_qeqT_cong_plus (bxib_ev a) (bxib_ev c)
                (bxib_ev b) (bxib_ev d)
                (bxem_qeqT_of_bae a c Hac) (bxem_qeqT_of_bae b d Hbd)) as H.
  exact (id_trans
    (id_trans (bxib_qnorm_fix_id (Qplus (bxib_ev a) (bxib_ev b)))
              (bxib_qnorm_id_of_qeqT _ _ H))
    (id_sym (bxib_qnorm_fix_id (Qplus (bxib_ev c) (bxib_ev d))))).
Defined.

Lemma bxem_bopp_wd : forall a b : bxib_E,
  bxib_bae a b -> bxib_bae (bxib_eopp a) (bxib_eopp b).
Proof.
  intros a b H. unfold bxib_bae.
  change (bxib_ev (bxib_eopp a)) with (Qopp (bxib_ev a)).
  change (bxib_ev (bxib_eopp b)) with (Qopp (bxib_ev b)).
  apply bxib_qnorm_id_of_qeqT.
  apply bxib_qeqT_cong_opp. apply bxem_qeqT_of_bae. exact H.
Defined.

(* ============================================================ *)
(* Section D. Canonical-form recovery faces [bxst_*]: the        *)
(* [bxib_qnorm]-carried strong forms of the norm statements.     *)
(* ============================================================ *)

(* The canonical representative of 1 is 1 (definitional fixed point). *)
Lemma bxst_qnorm_one : Id (bxib_qnorm 1%Q) 1%Q.
Proof.
  unfold bxib_qnorm.
  cbv iota zeta.
  replace (Z.gcd (Z.pos 1) (Z.pos 1)) with (Zpos 1) by (symmetry; apply Z.gcd_1_l).
  replace (Z.div (Z.pos 1) (Z.pos 1)) with (Zpos 1) by (symmetry; apply Z.div_1_r).
  apply id_refl.
Defined.

(* The absolute-value shell of the same fixed point. *)
Lemma bxst_qabs_qnorm_one : Id (Qabs (bxib_qnorm 1%Q)) (Qabs 1%Q).
Proof.
  exact (id_cong Qabs bxst_qnorm_one).
Defined.

(* Strong form of the norm well-definedness: [bxib_qnorm]-carried. *)
Lemma bxst_norm_wd_id : forall (BA : Set) (bae : BA -> BA -> Set)
                              (B : BanachAlg BA bae) (a b : BA),
  bae a b -> Id (bxib_qnorm (@bnorm BA bae B a)) (bxib_qnorm (@bnorm BA bae B b)).
Proof.
  intros BA bae B a b H.
  apply bxib_qnorm_id_of_qeq.
  apply qeqT_imp_qeq.
  exact (@bnorm_wd BA bae B a b H).
Defined.

(* Strong form of the scalar norm pinning: [bxib_qnorm]-carried. *)
Lemma bxst_norm_coef_id : forall (BA : Set) (bae : BA -> BA -> Set)
                                (B : BanachAlg BA bae) (q : Q),
  Id (bxib_qnorm (@bnorm BA bae B (@bcoef BA bae B q)))
     (bxib_qnorm (Qabs q)).
Proof.
  intros BA bae B q.
  apply bxib_qnorm_id_of_qeq.
  apply qeqT_imp_qeq.
  exact (@bnorm_coef BA bae B q).
Defined.

(* Companion: the full literal [Id] form at the scalar 1. *)
Lemma bxst_norm_coef_one : forall (BA : Set) (bae : BA -> BA -> Set)
                                 (B : BanachAlg BA bae),
  Id (bxib_qnorm (@bnorm BA bae B (@bcoef BA bae B 1%Q))) 1%Q.
Proof.
  intros BA bae B.
  apply (id_trans (bxib_qnorm_id_of_qeqT _ _ (@bnorm_coef BA bae B 1%Q))).
  unfold bxib_qnorm, Qabs.
  cbv iota zeta.
  replace (Z.gcd (Z.pos 1) (Z.pos 1)) with (Zpos 1) by (symmetry; apply Z.gcd_1_l).
  replace (Z.div (Z.pos 1) (Z.pos 1)) with (Zpos 1) by (symmetry; apply Z.div_1_r).
  apply id_refl.
Defined.

(* Companion: the same-position statement for the rational-expression *)
(* carrier, in the full literal [Id] form.                            *)
Lemma bxst_inst_norm_wd_id : forall (a b : bxib_E),
  bxib_bae a b -> Id (bxib_bnorm a) (bxib_bnorm b).
Proof.
  intros a b H.
  unfold bxib_bae in H.
  unfold bxib_bnorm.
  exact (id_cong Qabs H).
Defined.

(* Strong form one: the vanishing-series norm statement, canonical-form carried. *)
Lemma bxst_bxb_norm_series_zero_strong : forall (BA : Set) (bae : BA -> BA -> Set)
                                                (B : BanachAlg BA bae) (m : nat),
  Id (bxib_qnorm (@bnorm BA bae B (exp_series_partial BA bae B (@bzero BA bae B) m))) 1%Q.
Proof.
  intros BA bae B m.
  pose proof (bxib_qnorm_fix (@bnorm BA bae B (exp_series_partial BA bae B (@bzero BA bae B) m))) as Hf.
  apply (id_trans (id_sym (bxib_qnorm_id_of_qeqT _ _ Hf))).
  apply (id_trans (bxib_qnorm_id_of_qeqT _ _
                     (bxib_qeqT_trans _ _ _ Hf (bxb_norm_series_zero BA bae B m)))).
  exact bxst_qnorm_one.
Defined.

(* Strong form two: the same statement for the exponential definition module. *)
Lemma bxst_bxdef_esp_zero_bnorm_strong : forall (BA : Set) (bae : BA -> BA -> Set)
                                                (B : BanachAlg BA bae) (n : nat),
  Id (bxib_qnorm (@bnorm BA bae B (exp_series_partial BA bae B (@bzero BA bae B) n))) 1%Q.
Proof.
  intros BA bae B n.
  pose proof (bxib_qnorm_fix (@bnorm BA bae B (exp_series_partial BA bae B (@bzero BA bae B) n))) as Hf.
  apply (id_trans (id_sym (bxib_qnorm_id_of_qeqT _ _ Hf))).
  apply (id_trans (bxib_qnorm_id_of_qeqT _ _
                     (bxib_qeqT_trans _ _ _ Hf (bxdef_esp_zero_bnorm BA bae B n)))).
  exact bxst_qnorm_one.
Defined.

(* Strong form three: symmetry of the difference norm, canonical-form carried. *)
Lemma bxst_ncv_norm_diff_sym_strong : forall (BA : Set) (bae : BA -> BA -> Set)
                                             (B : BanachAlg BA bae) (x y : BA),
  Id (bxib_qnorm (@bnorm BA bae B (@bplus BA bae B x (@bopp BA bae B y))))
     (bxib_qnorm (@bnorm BA bae B (@bplus BA bae B y (@bopp BA bae B x)))).
Proof.
  intros BA bae B x y.
  exact (bxib_qnorm_id_of_qeqT _ _ (ncv_norm_diff_sym BA bae B x y)).
Defined.

(* Strong form four: the product pairing face, canonical-form carried. *)
Lemma bxst_bxcd_prod_close_strong : forall (BA : Set) (bae : BA -> BA -> Set)
                                           (B : BanachAlg BA bae) (a : BA) (n : nat)
                                           (U : BA),
  bae (@bmult BA bae B (exp_series_partial BA bae B a n)
                       (exp_series_partial BA bae B (@bopp BA bae B a) n))
      (@bplus BA bae B (@bone BA bae B) U) ->
  Id (bxib_qnorm (@bnorm BA bae B (@bplus BA bae B
                    (@bmult BA bae B (exp_series_partial BA bae B a n)
                                     (exp_series_partial BA bae B (@bopp BA bae B a) n))
                    (@bopp BA bae B (@bone BA bae B)))))
     (bxib_qnorm (@bnorm BA bae B U)).
Proof.
  intros BA bae B a n U H.
  pose proof (bxib_qnorm_fix (@bnorm BA bae B (@bplus BA bae B
                 (@bmult BA bae B (exp_series_partial BA bae B a n)
                                  (exp_series_partial BA bae B (@bopp BA bae B a) n))
                 (@bopp BA bae B (@bone BA bae B))))) as Hf.
  apply (id_trans (id_sym (bxib_qnorm_id_of_qeqT _ _ Hf))).
  apply (bxib_qnorm_id_of_qeqT _ _).
  exact (bxib_qeqT_trans _ _ _ Hf (bxcd_prod_close BA bae B a n U H)).
Defined.

(* ============================================================ *)
(* Section E. The separation-field theoremization [spt_*]: the   *)
(* rational engine, the carrier specialization, the theorem on   *)
(* the Real instance, and the extension assembly with the        *)
(* limit-uniqueness dividend.                                    *)
(* ============================================================ *)

(* Bridge: [Qabs x = 0] forces [x = 0]; premise and conclusion at the *)
(* decidable [QeqT] face (constructor-level case analysis in the body). *)
Lemma spt_qabs_eq0_inv : forall x : Q, QeqT (Qabs x) 0%Q -> QeqT x 0%Q.
Proof.
  intros x H.
  apply qeqT_imp_qeq in H.
  apply qeq_imp_qeqT.
  destruct x as [n d].
  unfold Qeq in H. unfold Qeq.
  destruct n as [|p|p].
  - exact H.
  - exfalso. simpl in H. discriminate H.
  - exfalso. simpl in H. discriminate H.
Defined.

(* Engine: a rational whose absolute value is smaller than every positive *)
(* eps equals zero.  The conclusion face is the decidable [QeqT]; the     *)
(* case analysis on the comparison engine [Qlt_le_dec] stays in the body. *)
Theorem spt_q_abs_arb_small_eq0 : forall x : Q,
  (forall eps : Q, QltT 0 eps -> QltT (Qabs x) eps) -> QeqT x 0%Q.
Proof.
  intros x Hall.
  destruct (Qlt_le_dec 0 (Qabs x)) as [Hpos | Hnonpos].
  - (* Positive arm: 0 < |x|; the premise at eps = half |x| gives the      *)
    (* chain |x| < half|x| <= |x|, a strict-order contradiction.           *)
    apply (False_rect (QeqT x 0%Q)).
    assert (Hhalfpos : Qlt 0 (1#2)%Q) by exact Z.lt_0_1.
    assert (Hhalf_le : Qle (1#2)%Q 1%Q).
    { unfold Qle. simpl. exact (Z.le_succ_diag_r 1). }
    assert (Heps : QltT 0 ((1#2)%Q * Qabs x)%Q).
    { pose proof (proj2 (Qmult_lt_r 0 (1#2)%Q (Qabs x) Hpos) Hhalfpos) as Hp.
      setoid_rewrite (Qmult_0_l (Qabs x)) in Hp.
      apply Qlt_to_QltT. exact Hp. }
    assert (Hle : Qle ((1#2)%Q * Qabs x) (Qabs x)).
    { pose proof (Qmult_le_compat_r (1#2)%Q 1%Q (Qabs x) Hhalf_le
                    (Qabs_nonneg x)) as Hle0.
      setoid_rewrite (Qmult_1_l (Qabs x)) in Hle0.
      exact Hle0. }
    exact (Qlt_irrefl (Qabs x)
             (Qlt_le_trans (Qabs x) ((1#2)%Q * Qabs x) (Qabs x)
                (QltT_to_Qlt _ _ (Hall ((1#2)%Q * Qabs x)%Q Heps)) Hle)).
  - (* Nonpositive arm: |x| <= 0 with nonnegativity forces |x| = 0, and   *)
    (* the cancellation bridge lifts it to the decidable conclusion.      *)
    exact (spt_qabs_eq0_inv x (qeq_imp_qeqT (Qabs x) 0%Q
             (Qle_antisym (Qabs x) 0 Hnonpos (Qabs_nonneg x)))).
Defined.

(* Representative bridge: the absolute norm equals the absolute value of *)
(* the representative.                                                   *)
Lemma spt_qabs_qnorm_head : forall q : Q, QeqT (Qabs (bxib_qnorm q)) (Qabs q).
Proof.
  intro q.
  apply qeq_imp_qeqT.
  apply Qabs_wd.
  apply qeqT_imp_qeq.
  apply bxib_qnorm_fix.
Defined.

(* Carrier specialization: the separation core on a single Real element, *)
(* with the norm read at the head (the extraction exit; the class-        *)
(* projection statements erase their carrier after extraction, so the    *)
(* extraction face goes through this concrete form).                     *)
Definition spt_bxce_sep_core (a : Real)
  (Hall : forall eps : Q,
    QltT 0 eps -> QltT (Qabs (bxib_qnorm (bxra_head a))) eps) :
  Id (bxib_qnorm (bxra_head a)) (bxib_qnorm (bxra_head bxra_bzero_f)) :=
  bxib_qnorm_id_of_qeqT (bxra_head a) 0%Q
    (spt_q_abs_arb_small_eq0 (bxra_head a)
       (fun eps Heps =>
          bxra_qltT_wd (Qabs (bxib_qnorm (bxra_head a)))
                       (Qabs (bxra_head a)) eps
            (spt_qabs_qnorm_head (bxra_head a)) (Hall eps Heps))).

(* The separation-field statement on the Real carrier: arbitrarily       *)
(* small norm implies the germ equality with zero, stated on the raw     *)
(* Real faces (the pre-instance projections reduce to exactly these).    *)
Theorem spt_bxce_sep_real : forall a : Real,
  (forall eps : Q, QltT 0 eps -> QltT (bxra_bnorm_f a) eps) ->
  bxra_bae_germ a bxra_bzero_f.
Proof.
  intros a Hall.
  exact (spt_bxce_sep_core a Hall).
Defined.

(* The concrete completeness face over the Real raw operations: the      *)
(* [bxin_pre_complete] shape with the pre-instance projections reduced   *)
(* away, so no class instance enters the extraction universe.            *)
Definition spt_real_pre_complete : Set :=
  forall (u : nat -> Real),
    (forall eps : Q, QltT 0 eps ->
      sigT (fun N : nat => forall m n : nat,
        NatLe N m -> NatLe N n ->
        QltT (bxra_bnorm_f (bxra_bplus_f (u m) (bxra_bopp_f (u n)))) eps)) ->
    sigT (fun l : Real => forall eps : Q, QltT 0 eps ->
      sigT (fun N : nat => forall n : nat,
        NatLe N n ->
        QltT (bxra_bnorm_f (bxra_bplus_f (u n) (bxra_bopp_f l))) eps)).

(* The concrete assembly bridge: a full [BanachAlg] on the Real carrier  *)
(* built field-by-field from the raw Real faces, with the completeness   *)
(* premise fed into the final field.  Every slot is concrete, so the     *)
(* record extracts as plain data.                                        *)
Definition spt_real_alg_of (Hc : spt_real_pre_complete) :
  BanachAlg Real bxra_bae_germ :=
  {| bae_refl := bxra_f_refl;
     bae_sym := bxra_f_sym;
     bae_trans := bxra_f_trans;
     bzero := bxra_bzero_f;
     bone := bxra_bone_f;
     bplus := bxra_bplus_f;
     bmult := bxra_bmult_f;
     bopp := bxra_bopp_f;
     bcoef := bxra_bcoef_f;
     bnorm := bxra_bnorm_f;
     bplus_assoc := bxra_f_plus_assoc;
     bplus_comm := bxra_f_plus_comm;
     bplus_zero := bxra_f_plus_zero;
     bplus_opp := bxra_f_plus_opp;
     bmult_assoc := bxra_f_mult_assoc;
     bmult_one_l := bxra_f_mult_one_l;
     bmult_one_r := bxra_f_mult_one_r;
     bdistrib_l := bxra_f_distrib_l;
     bdistrib_r := bxra_f_distrib_r;
     bmult_zero := bxra_f_mult_zero;
     bplus_wd := bxra_f_plus_wd;
     bmult_wd := bxra_f_mult_wd;
     bopp_wd := bxra_f_opp_wd;
     bnorm_wd := bxra_norm_wd_qeqt;
     bcoef_zero := bxra_f_coef_zero;
     bcoef_one := bxra_f_coef_one;
     bcoef_mult := bxra_f_coef_mult;
     bcoef_comm := bxra_f_coef_comm;
     bcoef_plus := bxra_f_coef_plus;
     bcoef_wd := fun q r (Hqr : QeqT q r) =>
                   bxra_f_coef_wd q r (qeqT_imp_qeq q r Hqr);
     bnorm_zero := bxra_f_norm_zero;
     bnorm_one := bxra_f_norm_one;
     bnorm_opp := bxra_f_norm_opp;
     bnorm_pos := bxra_f_norm_pos;
     bnorm_plus := bxra_f_norm_plus;
     bnorm_mult := bxra_f_norm_mult;
     bnorm_coef := bxra_norm_coef_qeqt;
     bcauchy_complete := Hc |}.

(* Assembly slot: the separation theorem feeds the [bxce_sep] argument   *)
(* position of the migration constructor over the concrete assembled     *)
(* Real algebra (the completeness premise is the explicit Set argument   *)
(* [Hc]).                                                                *)
Lemma spt_ext_sep_slot_theorem :
  forall (Hc : spt_real_pre_complete) (a : Real),
    (forall eps : Q,
      QltT 0 eps ->
      QltT (@bnorm Real bxra_bae_germ (spt_real_alg_of Hc) a) eps) ->
    bxra_bae_germ a (@bzero Real bxra_bae_germ (spt_real_alg_of Hc)).
Proof.
  intros Hc a Hall.
  exact (spt_bxce_sep_real a Hall).
Defined.

(* Full assembly: the migration constructor over the concrete assembled  *)
(* Real algebra; the scalar additivity and congruence arguments are the  *)
(* raw Real faces, the separation argument is the slot theorem above.    *)
Definition spt_ext_of_real (Hc : spt_real_pre_complete) :
  BanachAlgExt Real bxra_bae_germ :=
  bxce_mk Real bxra_bae_germ (spt_real_alg_of Hc)
          bxra_f_coef_plus
          bxra_f_coef_wd
          (spt_ext_sep_slot_theorem Hc).

(* Dividend: the limit-uniqueness statement, consumed over the assembled *)
(* extension: two limits of one sequence have equal germs.               *)
Lemma spt_uniq_reap :
  forall (Hc : spt_real_pre_complete)
         (u : nat -> Real) (l1 l2 : Real),
    blim Real bxra_bae_germ (spt_real_alg_of Hc) u l1 ->
    blim Real bxra_bae_germ (spt_real_alg_of Hc) u l2 ->
    bxra_bae_germ l1 l2.
Proof.
  intros Hc u l1 l2 H1 H2.
  exact (bxuq_lim_uniq Real bxra_bae_germ (spt_ext_of_real Hc) u l1 l2 H1 H2).
Defined.

(* ============================================================ *)
(* Extraction probes (the extraction exit of this piece).        *)
(* ============================================================ *)
From Stdlib Require Import Extraction.
Set Extraction Output Directory ".".
Separate Extraction bxip_bnorm_f bxip_qeqT_cong_mult bxip_qabs_mult bxip_raw_pin_wall
  bxip_norm_wd_qeqt bxip_norm_coef_qeqt bxip_f_coef_plus bxip_f_coef_wd
  bxem_mult bxem_one bxem_mult_wd spt_q_abs_arb_small_eq0 spt_bxce_sep_core.

(* ============================================================ *)
(* Assumption audit: one line per theorem of this piece.         *)
(* ============================================================ *)

Print Assumptions bxn_exp_neg_spec.
Print Assumptions bxn_exp_neg_spec_eps.
Print Assumptions bxn_mone_sq.
Print Assumptions bxn_series_mone_even.
Print Assumptions bxn_series_mone_odd.
Print Assumptions bxn_bnorm_opp.
Print Assumptions bxn_qleT'_id_r.
Print Assumptions bxn_bnorm_bpow_opp.
Print Assumptions bxn_opp_bzero.
Print Assumptions bxn_bpow_opp_zero_tail.
Print Assumptions bxn_esp_term_opp_zero.
Print Assumptions bxn_series_opp_zero.
Print Assumptions bxn_exp_neg_zero_close.

Print Assumptions bxip_head_cR.
Print Assumptions bxip_head_bplus.
Print Assumptions bxip_head_bmult.
Print Assumptions bxip_head_bopp.
Print Assumptions bxip_qeqT_cong_mult.
Print Assumptions bxip_qabs_mult.
Print Assumptions bxip_qleT_zero_abs_qn.
Print Assumptions bxip_id_of_eq.
Print Assumptions bxip_zabs_div_opp.
Print Assumptions bxip_qabs_opp_norm.
Print Assumptions bxip_qnorm_pos_pair_fix.
Print Assumptions bxip_qnorm_abs_pair_fix.
Print Assumptions bxip_norm_wd.
Print Assumptions bxip_norm_wd_qeqt.
Print Assumptions bxip_norm_coef_qeqt.
Print Assumptions bxip_raw_pin_wall.
Print Assumptions bxip_raw_pin_absurd.
Print Assumptions bxip_f_refl.
Print Assumptions bxip_f_sym.
Print Assumptions bxip_f_trans.
Print Assumptions bxip_f_plus_assoc.
Print Assumptions bxip_f_plus_comm.
Print Assumptions bxip_f_plus_zero.
Print Assumptions bxip_f_plus_opp.
Print Assumptions bxip_f_mult_assoc.
Print Assumptions bxip_f_mult_one_l.
Print Assumptions bxip_f_mult_one_r.
Print Assumptions bxip_f_distrib_l.
Print Assumptions bxip_f_distrib_r.
Print Assumptions bxip_f_mult_zero.
Print Assumptions bxip_f_plus_wd.
Print Assumptions bxip_f_mult_wd.
Print Assumptions bxip_f_opp_wd.
Print Assumptions bxip_f_coef_zero.
Print Assumptions bxip_f_coef_one.
Print Assumptions bxip_f_coef_mult.
Print Assumptions bxip_f_coef_comm.
Print Assumptions bxip_f_coef_plus.
Print Assumptions bxip_f_coef_wd.
Print Assumptions bxip_f_norm_zero.
Print Assumptions bxip_f_norm_one.
Print Assumptions bxip_f_norm_opp.
Print Assumptions bxip_f_norm_pos.
Print Assumptions bxip_f_norm_plus.
Print Assumptions bxip_f_norm_mult.
Print Assumptions bxip_inst_smoke.
Print Assumptions bxip_inst_smoke_plus.
Print Assumptions bxip_inst_smoke_wd.

Print Assumptions bxem_qeqT_cong_mult.
Print Assumptions bxem_qeqT_of_bae.
Print Assumptions bxem_mult_wd.
Print Assumptions bxem_mult_assoc.
Print Assumptions bxem_mult_one_l.
Print Assumptions bxem_mult_one_r.
Print Assumptions bxem_distrib_l.
Print Assumptions bxem_distrib_r.
Print Assumptions bxem_mult_comm.
Print Assumptions bxem_mult_zero.
Print Assumptions bxem_bplus_wd.
Print Assumptions bxem_bopp_wd.

Print Assumptions bxst_qnorm_one.
Print Assumptions bxst_qabs_qnorm_one.
Print Assumptions bxst_norm_wd_id.
Print Assumptions bxst_norm_coef_id.
Print Assumptions bxst_norm_coef_one.
Print Assumptions bxst_inst_norm_wd_id.
Print Assumptions bxst_bxb_norm_series_zero_strong.
Print Assumptions bxst_bxdef_esp_zero_bnorm_strong.
Print Assumptions bxst_ncv_norm_diff_sym_strong.
Print Assumptions bxst_bxcd_prod_close_strong.

Print Assumptions spt_qabs_eq0_inv.
Print Assumptions spt_q_abs_arb_small_eq0.
Print Assumptions spt_qabs_qnorm_head.
Print Assumptions spt_bxce_sep_real.
Print Assumptions spt_ext_sep_slot_theorem.
Print Assumptions spt_uniq_reap.
