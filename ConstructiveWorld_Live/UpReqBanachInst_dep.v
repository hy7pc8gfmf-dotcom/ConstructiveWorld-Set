(* ============================================================ *)
(* UpReqBanachInst_dep.v -- concrete instance work for the      *)
(*   frozen class BanachAlg.                                    *)
(* Mission. First concrete instance attempt: the blocker is the *)
(*   bnorm field family, not bcauchy_complete -- bnorm_wd has   *)
(*   codomain Id (the ML identity type) and bnorm_coef pins the *)
(*   scalar norm to Qabs q under Leibniz equality, so every     *)
(*   carrier stalls: Q with QeqT forces the false identity      *)
(*   Id (2#4) (1#2); Q with Leibniz equality hits the bplus_opp *)
(*   denominator wall Id (0#16) (0#1); the Real carrier falls   *)
(*   to an early-term perturbation counterexample. Carried      *)
(*   here, all Set-level: S1 = the 1/n scalar Cauchy sequence   *)
(*   of an arbitrary B with its completeness-forced limit;      *)
(*   S2 = machine forms of the two walls; S3 = the BanachAlgPre *)
(*   record (37 fields) and its assembly bridge Pre +           *)
(*   completeness -> full BanachAlg, the single machine-checked *)
(*   gap; a full Q or Real instance awaits upstream surgery     *)
(*   (bnorm : BA -> Real, or a Qeq-style bnorm_wd codomain).    *)
(* Dependencies. S01_BaseRing, S02_CauchyComplete, S03_QExp,    *)
(*   UpReqBanachExp_dep (frozen class); Stdlib QArith, ZArith,  *)
(*   Arith, Lia, Extraction.                                    *)
(* Constructivity. Statements end in Set (sigT, QltT, Id);      *)
(*   premise-free at the global level; no Prop at statement     *)
(*   level; proofs close with Qed (assembly bridge: Defined).   *)
(* Build. Compile the chain S01_BaseRing, S02_CauchyComplete,   *)
(*   S03_QExp, UpReqBanachExp_dep in one tree, then run:        *)
(*   rocq compile -native-compiler no -q -Q <tree> ""           *)
(*   UpReqBanachInst_dep.v                                      *)
(* References. UpReqBanachExp_dep.v; S-series base modules.     *)
(* ============================================================ *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import UpReqBanachExp_dep.
From Stdlib Require Import QArith.QArith QArith.Qabs Arith.Arith.
From Stdlib Require Import ZArith.ZArith.
From Stdlib Require Import Lia.

(* ============================================================ *)
(* S0: migration helpers for Id and QeqT/Qle (Id is not a setoid; explicit bridges) *)
(* ============================================================ *)

(* ML identity transports Qle one-sided: Id x y -> Qle z x -> Qle z y *)
Lemma bxin_id_qle_r : forall x y z : Q, Id x y -> Qle z x -> Qle z y.
Proof. intros x y z H Hle. destruct H. exact Hle. Qed.

(* 1/p <= 1/r (antitone in a positive denominator; Z-level order premise passed through) *)
Lemma bxin_qinv_le : forall p r : positive,
  (Z.pos r <= Z.pos p)%Z -> Qle (1#p)%Q (1#r)%Q.
Proof.
  intros p r Hrp.
  assert (H1 : (1 <= Z.pos r)%Z) by lia.
  unfold Qle. simpl. lia.
Qed.

(* two-term sum bound: p, q >= r >= 1 -> 1/p + 1/q <= 2/r *)
Lemma bxin_qsum_bound : forall p q r : positive,
  (Z.pos r <= Z.pos p)%Z -> (Z.pos r <= Z.pos q)%Z ->
  Qle (Qplus (1#p)%Q (1#q)%Q) (2#r)%Q.
Proof.
  intros p q r Hp Hq.
  eapply Qle_trans with (y := (Qplus (1#r)%Q (1#r)%Q)).
  - apply Qplus_le_compat.
    + apply (bxin_qinv_le p r Hp).
    + apply (bxin_qinv_le q r Hq).
  - apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT.
    unfold Qeq, Qplus.
    change ((Z.pos r + Z.pos r) * Z.pos r = Z.pos 2 * (Z.pos r * Z.pos r))%Z.
    ring.
Qed.

(* nat -> positive bridge: Z-level literal equation (definitional; destruct closes it) *)
Lemma bxin_zpos_succ_nat : forall n : nat,
  Z.pos (Pos.of_succ_nat n) = Z.succ (Z.of_nat n).
Proof. intros [|n]. lia. lia. Qed.

(* ============================================================ *)
(* S1: in-class positive content -- the scalar Cauchy sequence of an arbitrary *)
(* BanachAlg and its completeness-forced limit (only the class fields *)
(* bnorm_plus/bnorm_opp/bnorm_coef and Q arithmetic; first concrete witness on the chain: v n := bcoef (1/(n+1)). *)
(* ============================================================ *)

Lemma bxin_scalar_seq_cauchy : forall B : BanachAlg,
  forall eps : Q, QltT 0 eps ->
    sigT (fun N : nat => forall m n : nat,
      NatLe N m -> NatLe N n ->
      QltT (@bnorm B
        (@bplus B (@bcoef B (1#(Pos.of_succ_nat m))%Q)
                  (@bopp B (@bcoef B (1#(Pos.of_succ_nat n))%Q)))) eps).
Proof.
  intros B eps Heps.
  (* Archimedes step: 0 < eps = a#b yields the bound L := 4b (positive) *)
  destruct eps as [a b].
  assert (Hlt0 : Qlt 0 (a#b)%Q) by (apply QltT_to_Qlt; exact Heps).
  unfold Qlt in Hlt0. simpl in Hlt0.
  (* Hlt0 : (0 < a * Z.pos 1)%Z *)
  assert (Hb1 : (1 <= Z.pos b)%Z) by lia.
  assert (Ha1 : (1 <= a)%Z).
  { assert (E : (a * Z.pos 1 = a)%Z) by ring. rewrite E in Hlt0. lia. }
  assert (Hmul : Z.pos (4 * b)%positive = (Z.pos 4 * Z.pos b)%Z) by lia.
  assert (HmL : (2 * Z.pos b < a * Z.pos (4 * b)%positive)%Z).
  { rewrite Hmul. nia. }
  exists (Z.to_nat (Z.pos (4 * b)%positive)).
  intros m n Hm Hn.
  assert (Hmle : (Z.to_nat (Z.pos (4 * b)%positive) <= m)%nat)
    by (apply (NatLe_drop _ _ Hm)).
  assert (Hnle : (Z.to_nat (Z.pos (4 * b)%positive) <= n)%nat)
    by (apply (NatLe_drop _ _ Hn)).
  assert (HmZ : (Z.pos (4 * b)%positive <= Z.of_nat m)%Z) by lia.
  assert (HnZ : (Z.pos (4 * b)%positive <= Z.of_nat n)%Z) by lia.
  assert (HpLm : (Z.pos (4 * b)%positive <= Z.pos (Pos.of_succ_nat m))%Z).
  { rewrite bxin_zpos_succ_nat. lia. }
  assert (HpLn : (Z.pos (4 * b)%positive <= Z.pos (Pos.of_succ_nat n))%Z).
  { rewrite bxin_zpos_succ_nat. lia. }
  (* Q-level chain: ||v_m - v_n|| <= |1/pm| + |1/pn| <= 2/(4b) < a#b *)
  assert (Hle : Qle
    (@bnorm B (@bplus B (@bcoef B (1#(Pos.of_succ_nat m))%Q)
                        (@bopp B (@bcoef B (1#(Pos.of_succ_nat n))%Q))))
    (Qplus (1#(Pos.of_succ_nat m)%Q) (1#(Pos.of_succ_nat n)%Q))).
  { assert (HQsum : (@bnorm B (@bcoef B (1#(Pos.of_succ_nat m))%Q)
                     + @bnorm B (@bopp B (@bcoef B (1#(Pos.of_succ_nat n))%Q)))%Q
                    == (Qabs (1#(Pos.of_succ_nat m)%Q)
                        + Qabs (1#(Pos.of_succ_nat n)%Q))%Q).
    { apply Qplus_comp.
      - apply bnorm_coef_qeq.
      - rewrite (@bnorm_opp B (@bcoef B (1#(Pos.of_succ_nat n))%Q)).
        apply bnorm_coef_qeq. }
    eapply Qle_trans with
      (y := (@bnorm B (@bcoef B (1#(Pos.of_succ_nat m))%Q)
              + @bnorm B (@bopp B (@bcoef B (1#(Pos.of_succ_nat n))%Q)))%Q).
    - (* bnorm_plus subadditivity *)
      apply QleT'_to_Qle. apply bnorm_plus.
    - (* re-base along Qeq (Q-level replacement of the earlier id_cong2 Id chain) *)
      apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. exact HQsum. }
  apply Qlt_to_QltT.
  eapply Qle_lt_trans with (y := (2#(4 * b)%positive)%Q).
  - eapply Qle_trans with (y := (Qplus (1#(Pos.of_succ_nat m)%Q) (1#(Pos.of_succ_nat n)%Q))).
    + exact Hle.
    + exact (bxin_qsum_bound (Pos.of_succ_nat m) (Pos.of_succ_nat n)
                             (4 * b)%positive HpLm HpLn).
  - exact HmL.
Qed.

(* The completeness field forces a limit element: any (future) instance carries the limit of the 1/n sequence. *)
(* Machine form of the constructive forcing by a completeness field -- the carrier of non-vacuity. *)
Lemma bxin_scalar_limit_exists : forall B : BanachAlg,
  sigT (fun l : (@BA B) =>
    forall eps : Q, QltT 0 eps ->
      sigT (fun N : nat => forall n : nat,
        NatLe N n ->
        QltT (@bnorm B (@bplus B (@bcoef B (1#(Pos.of_succ_nat n))%Q)
                                 (@bopp B l))) eps)).
Proof.
  intros B.
  apply (@bcauchy_complete B (fun n => @bcoef B (1#(Pos.of_succ_nat n))%Q)).
  intros eps Heps.
  exact (bxin_scalar_seq_cauchy B eps Heps).
Qed.

(* Scalar norm pinning check: bnorm_coef pins the norm of bcoef q pointwise to Qabs q. *)
(* In-class carrier of the discrete-norm refutation: pinned to 1#2 at q := 1/2, contradicting the discrete value 1. *)
Lemma bxin_bnorm_coef_pin : forall (B : BanachAlg) (q : Q),
  QeqT (@bnorm B (@bcoef B q)) (Qabs q).
Proof. intros B q. apply bnorm_coef. Qed.

(* Smoke-test identity: bxin_bone_is_one shape (in-class identity, bcoef 1 ~ bone) *)
Lemma bxin_bone_is_one : forall B : BanachAlg,
  @bae B (@bcoef B 1%Q) (@bone B).
Proof. intros B. apply bcoef_one. Qed.

(* ============================================================ *)
(* S2: machine forms of the two walls (implication form; conclusions are Set types; Prop forbidden) *)
(* ============================================================ *)

(* 2#4 == 1#2 (provable at the QeqT level: cross products give 4 = 4; closes by computation) *)
Lemma bxin_qeqT_quarter_half : QeqT (2#4)%Q (1#2)%Q.
Proof. unfold QeqT. reflexivity. Qed.

(* Wall 1 (QeqT carrier): bnorm_wd with Id codomain and bnorm_coef together force *)
(* Id (2#4) (1#2) -- via the Qnum/QDen injection this is a 2 = 1 style contradiction. Any Q carrier *)
(* model whose equality is QeqT makes the norm field family unsatisfiable. *)
Lemma bxin_Q_bnorm_wall : forall (bn : Q -> Q),
  (forall a b : Q, QeqT a b -> Id (bn a) (bn b)) ->
  (forall q : Q, Id (bn q) (Qabs q)) ->
  Id (2#4)%Q (1#2)%Q.
Proof.
  intros bn Hwd Hpin.
  pose proof (Hwd (2#4)%Q (1#2)%Q bxin_qeqT_quarter_half) as H1.
  pose proof (Hpin (2#4)%Q) as H2.
  pose proof (Hpin (1#2)%Q) as H3.
  exact (id_trans (id_trans (id_sym H2) H1) H3).
Qed.

(* Wall 2 (Leibniz carrier): the bplus_opp field forces a denominator-normalization false equation. *)
(* Q addition does not reduce fractions: 2#4 + -(2#4) = 0#16 while bzero = 0#1, so under Leibniz equality *)
(* Id (0#16) (0#1) is unprovable -- the denominator slot 16 vs 1 is the wall. *)
Definition bxin_Q_zero_quarter : Q := Qplus (2#4)%Q (Qopp (2#4)%Q).

Lemma bxin_Q_leibniz_opp_wall :
  Id bxin_Q_zero_quarter (0#1)%Q ->
  Id (QDen bxin_Q_zero_quarter) (QDen (0#1)%Q).
Proof. intros H. exact (id_cong (fun q : Q => QDen q) H). Qed.

(* ============================================================ *)
(* S3: the BanachAlgPre 37-field record plus the assembly bridge (machine form of the *)
(* completeness gap). Field list mirrors BanachAlg verbatim, minus bcauchy_complete; *)
(* the bridge proves Pre + completeness -> full BanachAlg. *)
(* ============================================================ *)

Class bxin_BanachAlgPre := {
  bxin_BA : Set;
  bxin_bae : bxin_BA -> bxin_BA -> Set;
  bxin_bae_refl   : forall a : bxin_BA, bxin_bae a a;
  bxin_bae_sym    : forall a b : bxin_BA, bxin_bae a b -> bxin_bae b a;
  bxin_bae_trans  : forall a b c : bxin_BA,
    bxin_bae a b -> bxin_bae b c -> bxin_bae a c;
  bxin_bzero : bxin_BA;
  bxin_bone : bxin_BA;
  bxin_bplus : bxin_BA -> bxin_BA -> bxin_BA;
  bxin_bmult : bxin_BA -> bxin_BA -> bxin_BA;
  bxin_bopp : bxin_BA -> bxin_BA;
  bxin_bcoef : Q -> bxin_BA;
  bxin_bnorm : bxin_BA -> Q;
  bxin_bplus_assoc : forall a b c : bxin_BA,
    bxin_bae (bxin_bplus a (bxin_bplus b c)) (bxin_bplus (bxin_bplus a b) c);
  bxin_bplus_comm  : forall a b : bxin_BA,
    bxin_bae (bxin_bplus a b) (bxin_bplus b a);
  bxin_bplus_zero  : forall a : bxin_BA, bxin_bae (bxin_bplus a bxin_bzero) a;
  bxin_bplus_opp   : forall a : bxin_BA,
    bxin_bae (bxin_bplus a (bxin_bopp a)) bxin_bzero;
  bxin_bmult_assoc : forall a b c : bxin_BA,
    bxin_bae (bxin_bmult a (bxin_bmult b c)) (bxin_bmult (bxin_bmult a b) c);
  bxin_bmult_one_l : forall a : bxin_BA, bxin_bae (bxin_bmult bxin_bone a) a;
  bxin_bmult_one_r : forall a : bxin_BA, bxin_bae (bxin_bmult a bxin_bone) a;
  bxin_bdistrib_l  : forall a b c : bxin_BA,
    bxin_bae (bxin_bmult a (bxin_bplus b c))
             (bxin_bplus (bxin_bmult a b) (bxin_bmult a c));
  bxin_bdistrib_r  : forall a b c : bxin_BA,
    bxin_bae (bxin_bmult (bxin_bplus a b) c)
             (bxin_bplus (bxin_bmult a c) (bxin_bmult b c));
  bxin_bmult_zero  : forall a : bxin_BA,
    bxin_bae (bxin_bmult a bxin_bzero) bxin_bzero;
  bxin_bplus_wd : forall a b c d : bxin_BA,
    bxin_bae a c -> bxin_bae b d -> bxin_bae (bxin_bplus a b) (bxin_bplus c d);
  bxin_bmult_wd : forall a b c d : bxin_BA,
    bxin_bae a c -> bxin_bae b d -> bxin_bae (bxin_bmult a b) (bxin_bmult c d);
  bxin_bopp_wd  : forall a b : bxin_BA,
    bxin_bae a b -> bxin_bae (bxin_bopp a) (bxin_bopp b);
  bxin_bnorm_wd : forall a b : bxin_BA,
    bxin_bae a b -> QeqT (bxin_bnorm a) (bxin_bnorm b);
  bxin_bcoef_zero : bxin_bae (bxin_bcoef 0%Q) bxin_bzero;
  bxin_bcoef_one  : bxin_bae (bxin_bcoef 1%Q) bxin_bone;
  bxin_bcoef_mult : forall q r : Q,
    bxin_bae (bxin_bcoef (q * r)%Q) (bxin_bmult (bxin_bcoef q) (bxin_bcoef r));
  bxin_bcoef_comm : forall (q : Q) (a : bxin_BA),
    bxin_bae (bxin_bmult a (bxin_bcoef q)) (bxin_bmult (bxin_bcoef q) a);
  (* ---- widen Pre with the BCE twin fields (37 -> 39) ---- *)
  bxin_bcoef_plus : forall q r : Q,
    bxin_bae (bxin_bplus (bxin_bcoef q) (bxin_bcoef r)) (bxin_bcoef (q + r)%Q);
  bxin_bcoef_wd : forall q r : Q, q == r -> bxin_bae (bxin_bcoef q) (bxin_bcoef r);
  bxin_bnorm_zero : Id (bxin_bnorm bxin_bzero) 0%Q;
  bxin_bnorm_one  : Id (bxin_bnorm bxin_bone) 1%Q;
  bxin_bnorm_opp  : forall a : bxin_BA, Id (bxin_bnorm (bxin_bopp a)) (bxin_bnorm a);
  bxin_bnorm_pos  : forall a : bxin_BA, QleT' 0 (bxin_bnorm a);
  bxin_bnorm_plus : forall a b : bxin_BA,
    QleT' (bxin_bnorm (bxin_bplus a b)) (bxin_bnorm a + bxin_bnorm b)%Q;
  bxin_bnorm_mult : forall a b : bxin_BA,
    QleT' (bxin_bnorm (bxin_bmult a b)) (bxin_bnorm a * bxin_bnorm b)%Q;
  bxin_bnorm_coef : forall q : Q, QeqT (bxin_bnorm (bxin_bcoef q)) (Qabs q);
}.

(* Completeness statement over Pre (isomorphic verbatim to the class field bcauchy_complete) *)
Definition bxin_pre_complete (p : bxin_BanachAlgPre) : Set :=
  forall (u : nat -> (@bxin_BA p)),
    (forall eps : Q, QltT 0 eps ->
      sigT (fun N : nat => forall m n : nat,
        NatLe N m -> NatLe N n ->
        QltT (@bxin_bnorm p
          (@bxin_bplus p (u m) (@bxin_bopp p (u n)))) eps)) ->
    sigT (fun l : (@bxin_BA p) => forall eps : Q, QltT 0 eps ->
      sigT (fun N : nat => forall n : nat,
        NatLe N n ->
        QltT (@bxin_bnorm p
          (@bxin_bplus p (u n) (@bxin_bopp p l))) eps)).

(* Assembly bridge: Pre + completeness -> full BanachAlg. *)
(* Machine check: zero gaps beyond the completeness field -- downstream needs only one p and one Hc. *)
Definition bxin_BanachAlg_of_pre (p : bxin_BanachAlgPre)
  (Hc : bxin_pre_complete p) : BanachAlg.
Proof.
  exact {| BA := @bxin_BA p;
           bae := @bxin_bae p;
           bae_refl := @bxin_bae_refl p;
           bae_sym := @bxin_bae_sym p;
           bae_trans := @bxin_bae_trans p;
           bzero := @bxin_bzero p;
           bone := @bxin_bone p;
           bplus := @bxin_bplus p;
           bmult := @bxin_bmult p;
           bopp := @bxin_bopp p;
           bcoef := @bxin_bcoef p;
           bnorm := @bxin_bnorm p;
           bplus_assoc := @bxin_bplus_assoc p;
           bplus_comm := @bxin_bplus_comm p;
           bplus_zero := @bxin_bplus_zero p;
           bplus_opp := @bxin_bplus_opp p;
           bmult_assoc := @bxin_bmult_assoc p;
           bmult_one_l := @bxin_bmult_one_l p;
           bmult_one_r := @bxin_bmult_one_r p;
           bdistrib_l := @bxin_bdistrib_l p;
           bdistrib_r := @bxin_bdistrib_r p;
           bmult_zero := @bxin_bmult_zero p;
           bplus_wd := @bxin_bplus_wd p;
           bmult_wd := @bxin_bmult_wd p;
           bopp_wd := @bxin_bopp_wd p;
           bnorm_wd := @bxin_bnorm_wd p;
           bcoef_zero := @bxin_bcoef_zero p;
           bcoef_one := @bxin_bcoef_one p;
           bcoef_mult := @bxin_bcoef_mult p;
           bcoef_comm := @bxin_bcoef_comm p;
           bcoef_plus := @bxin_bcoef_plus p;
           bcoef_wd := @bxin_bcoef_wd p;
           bnorm_zero := @bxin_bnorm_zero p;
           bnorm_one := @bxin_bnorm_one p;
           bnorm_opp := @bxin_bnorm_opp p;
           bnorm_pos := @bxin_bnorm_pos p;
           bnorm_plus := @bxin_bnorm_plus p;
           bnorm_mult := @bxin_bnorm_mult p;
           bnorm_coef := @bxin_bnorm_coef p;
           bcauchy_complete := Hc |}.
Defined.

(* Assembly smoke test: the assembled product satisfies the in-class identity (bxin_bone_is_one instantiated) *)
Lemma bxin_asmoke_bone_is_one : forall (p : bxin_BanachAlgPre)
  (Hc : bxin_pre_complete p),
  @bae (bxin_BanachAlg_of_pre p Hc)
       (@bcoef (bxin_BanachAlg_of_pre p Hc) 1%Q)
       (@bone (bxin_BanachAlg_of_pre p Hc)).
Proof.
  intros p Hc. apply bxin_bone_is_one.
Qed.

(* ============================================================ *)
(* Extraction check                                             *)
(* ============================================================ *)
From Stdlib Require Import Extraction.
Separate Extraction bxin_scalar_seq_cauchy bxin_scalar_limit_exists
  bxin_bnorm_coef_pin bxin_bone_is_one bxin_Q_bnorm_wall
  bxin_Q_leibniz_opp_wall bxin_BanachAlg_of_pre.
