(* ========================================================================= *)
(* Mission:        V-C1-0 C1 order-core: constructive Q density bridge,       *)
(*                 pure Z.pow/N.pow monotone elimination, exact              *)
(*                 ceil_log_b_Z and general Z.log2 cap c1_log2_cap_Z.        *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Lia, Lqa) + C0_SetOrderQ.           *)
(* References:     ConstructiveWorld-Set architecture spec v1.0 (V-C1-*,     *)
(*                 section 2.2 C1_01 carrier signatures).                    *)
(* Constructivity: Zero axioms, zero Prop statements or fields, zero         *)
(*                 unsafe extraction; all definitions and proofs Defined.    *)
(* Build:          coqc C1_01_SetOrderCore.v                                 *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Lia Lqa.
Require Import C0_SetOrderQ.

Open Scope Q_scope.

Ltac hyp_ZleS H P :=
  match type of H with
  | ZleS ?x ?y => assert (P : (x <= y)%Z) by (apply Z.leb_le; destruct H; reflexivity)
  end.
Ltac hyp_ZltS H P :=
  match type of H with
  | ZltS ?x ?y => assert (P : (x < y)%Z) by (apply Z.ltb_lt; destruct H; reflexivity)
  end.
Ltac hyp_QltS H P :=
  match type of H with
  | QltS ?x ?y =>
      assert (P : x < y) by (
        let Hb := fresh "Hb" in
        assert (Hb : negb (Qle_bool y x) = true) by (destruct H; reflexivity);
        destruct (Qle_bool y x) eqn:Eqtmp; [discriminate Hb |];
        destruct (Qlt_le_dec x y) as [Hlt | Hle]; [exact Hlt |];
        apply Qle_bool_iff in Hle; rewrite Hle in Eqtmp; discriminate Eqtmp)
  end.
Ltac hyp_NleS H P :=
  match type of H with
  | NleS ?x ?y => assert (P : (x <= y)%N) by (apply N.leb_le; destruct H; reflexivity)
  end.
Ltac hyp_NltS H P :=
  match type of H with
  | NltS ?x ?y => assert (P : (x < y)%N) by (apply N.ltb_lt; destruct H; reflexivity)
  end.

Ltac face_Zle H P :=
  match type of H with
  | Z.le ?x ?y => assert (P : ZleS x y) by (
      unfold ZleS; destruct (Z.leb x y) eqn:E;
      [exact (booleq_refl true) | exfalso; apply Z.leb_gt in E; lia])
  end.

(* === 1. constructive Q density bridges (no LPO) === *)

Lemma qdens_mid : forall a b : Q, QltS a b ->
  prod (QltS a ((a + b) * (1 # 2))) (QltS ((a + b) * (1 # 2)) b).
Proof.
  intros a b Hab. hyp_QltS Hab Hlt.
  split.
  - unfold QltS. destruct (Qle_bool ((a + b) * (1 # 2)) a) eqn:E;
      [exfalso; apply Qle_bool_iff in E; lra | exact (booleq_refl true)].
  - unfold QltS. destruct (Qle_bool b ((a + b) * (1 # 2))) eqn:E;
      [exfalso; apply Qle_bool_iff in E; lra | exact (booleq_refl true)].
Defined.


(* === 2. pure Z.pow / N.pow monotone elimination === *)

Lemma c1_zpow_lt_elim : forall b p q : Z,
  ZltS 2 b -> ZleS 0 p -> ZleS 0 q -> ZltS (Z.pow b p) (Z.pow b q) -> ZltS p q.
Proof.
  intros b p q Hb Hp Hq Hlt.
  hyp_ZltS Hb Hb2. hyp_ZleS Hp Hp2. hyp_ZleS Hq Hq2. hyp_ZltS Hlt Hlt2.
  assert (Hb1 : (1 < b)%Z) by lia.
  assert (HltZ : (p < q)%Z)
    by (apply (proj2 (Z.pow_lt_mono_r_iff b p q Hb1 Hq2)); exact Hlt2).
  unfold ZltS. destruct (Z.ltb p q) eqn:E.
  { exact (booleq_refl true). }
  exfalso. apply Z.ltb_ge in E. lia.
Defined.

Lemma c1_zpow_le_elim : forall b p q : Z,
  ZltS 2 b -> ZleS 0 p -> ZleS 0 q -> ZleS (Z.pow b p) (Z.pow b q) -> ZleS p q.
Proof.
  intros b p q Hb Hp Hq Hle.
  hyp_ZltS Hb Hb2. hyp_ZleS Hp Hp2. hyp_ZleS Hq Hq2. hyp_ZleS Hle Hle2.
  assert (Hb1 : (1 < b)%Z) by lia.
  assert (HleZ : (p <= q)%Z)
    by (apply (proj2 (Z.pow_le_mono_r_iff b p q Hb1 Hq2)); exact Hle2).
  unfold ZleS. destruct (Z.leb p q) eqn:E.
  { exact (booleq_refl true). }
  exfalso. apply Z.leb_gt in E. lia.
Defined.

Lemma c1_npow_lt_elim : forall b p q : N,
  NleS 2%N b -> NltS (N.pow b p) (N.pow b q) -> NltS p q.
Proof.
  intros b p q Hb Hlt.
  hyp_NleS Hb HbN.
  assert (Hb2 : (1 < Z.of_N b)%Z)
    by (apply (proj1 (N2Z.inj_lt 1%N b)); lia).
  assert (Hq0 : (0 <= Z.of_N q)%Z) by (apply (proj1 (N2Z.inj_le 0%N q)); apply N.le_0_l).
  hyp_NltS Hlt Hlt2.
  assert (Hpow : (Z.of_N (N.pow b p) < Z.of_N (N.pow b q))%Z)
    by (apply (proj1 (N2Z.inj_lt (N.pow b p) (N.pow b q))); exact Hlt2).
  assert (HltZ : (Z.of_N p < Z.of_N q)%Z)
    by (apply (proj2 (Z.pow_lt_mono_r_iff (Z.of_N b) (Z.of_N p) (Z.of_N q) Hb2 Hq0));
        rewrite <- !N2Z.inj_pow; exact Hpow).
  unfold NltS. destruct (N.ltb p q) eqn:E.
  { exact (booleq_refl true). }
  exfalso. apply N.ltb_ge in E.
  assert (Hzle : (Z.of_N q <= Z.of_N p)%Z)
    by (apply (proj1 (N2Z.inj_le q p)); exact E).
  lia.
Defined.

Lemma c1_npow_le_elim : forall b p q : N,
  NleS 2%N b -> NleS (N.pow b p) (N.pow b q) -> NleS p q.
Proof.
  intros b p q Hb Hle.
  hyp_NleS Hb HbN.
  assert (Hb2 : (1 < Z.of_N b)%Z)
    by (apply (proj1 (N2Z.inj_lt 1%N b)); lia).
  assert (Hq0 : (0 <= Z.of_N q)%Z) by (apply (proj1 (N2Z.inj_le 0%N q)); apply N.le_0_l).
  hyp_NleS Hle Hle2.
  assert (Hpow : (Z.of_N (N.pow b p) <= Z.of_N (N.pow b q))%Z)
    by (apply (proj1 (N2Z.inj_le (N.pow b p) (N.pow b q))); exact Hle2).
  assert (HleZ : (Z.of_N p <= Z.of_N q)%Z)
    by (apply (proj2 (Z.pow_le_mono_r_iff (Z.of_N b) (Z.of_N p) (Z.of_N q) Hb2 Hq0));
        rewrite <- !N2Z.inj_pow; exact Hpow).
  unfold NleS. destruct (N.leb p q) eqn:E.
  { exact (booleq_refl true). }
  exfalso. apply N.leb_gt in E.
  assert (Hzlt : (Z.of_N q < Z.of_N p)%Z)
    by (apply (proj1 (N2Z.inj_lt q p)); exact E).
  lia.
Defined.

(* === 3. exact ceil_log_b_Z / c1_log2_cap_Z with soundness === *)

Definition ceil_log_b_Z (b q : Z) : N :=
  Z.to_N (Z.div (Z.log2 (q - 1) + Z.log2 b)%Z (Z.log2 b)).

(* spec v1.0 line 401 verbatim *)
Definition c1_log2_cap_Z (b M_num M_den : Z) : N :=
  let qM := Z.div (M_num + M_den - 1)%Z M_den in
  Z.to_N (Z.div (Z.log2 qM + Z.log2 b)%Z (Z.log2 b)).

Lemma c1_two_pow_le_cap : forall b A : Z,
  ZleS 2 b -> ZleS 0 A ->
  ZleS (Z.pow 2 (Z.succ A)) (Z.pow b (Z.div (A + Z.log2 b)%Z (Z.log2 b))).
Proof.
  intros b A Hb HA. hyp_ZleS Hb Hb2. hyp_ZleS HA HA0.
  assert (Hbpos : (0 < b)%Z) by lia.
  assert (HB : (1 <= Z.log2 b)%Z).
  { pose proof (Z.log2_le_mono 2 b Hb2) as HM. rewrite Z.log2_2 in HM. exact HM. }
  pose proof (Z.log2_spec b Hbpos) as Hls. destruct Hls as [Hl1 Hl2].
  remember (Z.log2 b) as B eqn:HBe.
  assert (HBnz : B <> 0%Z) by lia.
  assert (HC : (0 <= Z.div (A + B) B)%Z) by (apply Z_div_pos; lia).
  pose proof (Z.div_mod (A + B) B HBnz) as Hdm.
  assert (Hmodb : (0 <= (A + B) mod B < B)%Z) by (apply Z.mod_pos_bound; lia).
  remember (Z.div (A + B) B) as C eqn:HCe.
  remember (Z.modulo (A + B) B) as M eqn:HMe.
  assert (HBC : (Z.succ A <= B * C)%Z) by lia.
  assert (Hstep1 : (Z.pow 2 (Z.succ A) <= Z.pow 2 (B * C))%Z)
    by (apply Z.pow_le_mono_r; lia).
  assert (Hstep2 : (Z.pow 2 (B * C) = Z.pow (Z.pow 2 B) C)%Z)
    by (apply Z.pow_mul_r; lia).
  assert (Hstep3 : (Z.pow (Z.pow 2 B) C <= Z.pow b C)%Z).
  { apply Z.pow_le_mono.
    - split.
      + apply Z.pow_pos_nonneg; lia.
      + exact Hl1.
    - lia. }
  unfold ZleS.
  destruct (Z.leb (Z.pow 2 (Z.succ A)) (Z.pow b C)) eqn:E.
  { exact (booleq_refl true). }
  exfalso. apply Z.leb_gt in E. lia.
Defined.

Theorem ceil_log_b_Z_sound : forall b q : Z,
  ZleS 2 b -> ZleS 2 q ->
  ZleS q (Z.pow b (Z.of_N (ceil_log_b_Z b q))).
Proof.
  intros b q Hb Hq. hyp_ZleS Hb Hb2. hyp_ZleS Hq Hq2.
  assert (Hqpos : (0 < q - 1)%Z) by lia.
  assert (HB : (1 <= Z.log2 b)%Z).
  { pose proof (Z.log2_le_mono 2 b Hb2) as HM. rewrite Z.log2_2 in HM. exact HM. }
  assert (HA : (0 <= Z.log2 (q - 1))%Z).
  { rewrite <- Z.log2_1. exact (Z.log2_le_mono 1 (q - 1) ltac:(lia)). }
  pose proof (Z.log2_spec (q - 1) Hqpos) as Hlsq. destruct Hlsq as [Hq1 Hq2s].
  face_Zle HA HAf.
  pose proof (c1_two_pow_le_cap b (Z.log2 (q - 1)) Hb HAf) as Hcap.
  hyp_ZleS Hcap HcapP.
  assert (Hzcap : Z.of_N (ceil_log_b_Z b q)
                  = Z.div (Z.log2 (q - 1) + Z.log2 b)%Z (Z.log2 b)).
  { unfold ceil_log_b_Z. apply Z2N.id. apply Z_div_pos; lia. }
  rewrite Hzcap.
  unfold ZleS.
  destruct (Z.leb q (Z.pow b (Z.div (Z.log2 (q - 1) + Z.log2 b)%Z (Z.log2 b))))
    eqn:E.
  { exact (booleq_refl true). }
  exfalso. apply Z.leb_gt in E. lia.
Defined.

(* spec v1.0 lines 405-408 verbatim *)
Theorem c1_log2_cap_sound :
  forall b M_num M_den : Z,
    ZleS 2 b -> ZleS 1 M_num -> ZleS 1 M_den ->
    ZltS M_num (M_den * Z.pow b (Z.of_N (c1_log2_cap_Z b M_num M_den)))%Z.
Proof.
  intros b M_num M_den Hb Hmn Hmd.
  hyp_ZleS Hb Hb2. hyp_ZleS Hmn Hmn2. hyp_ZleS Hmd Hmd2.
  assert (Hmdnz : M_den <> 0%Z) by lia.
  assert (HB : (1 <= Z.log2 b)%Z).
  { pose proof (Z.log2_le_mono 2 b Hb2) as HM. rewrite Z.log2_2 in HM. exact HM. }
  assert (HqM : (1 <= Z.div (M_num + M_den - 1)%Z M_den)%Z)
    by (apply Zdiv_le_lower_bound; lia).
  remember (Z.div (M_num + M_den - 1)%Z M_den) as qM eqn:HqMe.
  assert (HqMpos : (0 < qM)%Z) by lia.
  pose proof (Z.log2_spec qM HqMpos) as Hlsq. destruct Hlsq as [Hq1 Hq2s].
  assert (HA : (0 <= Z.log2 qM)%Z).
  { rewrite <- Z.log2_1. exact (Z.log2_le_mono 1 qM ltac:(lia)). }
  face_Zle HA HAf.
  pose proof (c1_two_pow_le_cap b (Z.log2 qM) Hb HAf) as Hcap.
  hyp_ZleS Hcap HcapP.
  assert (Hzcap : Z.of_N (c1_log2_cap_Z b M_num M_den)
                  = Z.div (Z.log2 qM + Z.log2 b)%Z (Z.log2 b)).
  { unfold c1_log2_cap_Z. cbv zeta. rewrite <- HqMe.
    apply Z2N.id. apply Z_div_pos; lia. }
  rewrite Hzcap.
  pose proof (Z.div_mod (M_num + M_den - 1)%Z M_den Hmdnz) as Hdmq.
  rewrite <- HqMe in Hdmq.
  assert (Hmodq : (0 <= (M_num + M_den - 1)%Z mod M_den < M_den)%Z)
    by (apply Z.mod_pos_bound; lia).
  assert (HmnU : (M_num <= M_den * qM)%Z) by lia.
  assert (HqMC : (qM + 1
                  <= Z.pow b (Z.div (Z.log2 qM + Z.log2 b)%Z (Z.log2 b)))%Z) by lia.
  assert (Hfin : (M_num
                  < M_den * Z.pow b (Z.div (Z.log2 qM + Z.log2 b)%Z (Z.log2 b)))%Z)
    by nia.
  unfold ZltS.
  destruct (Z.ltb M_num (M_den * Z.pow b (Z.div (Z.log2 qM + Z.log2 b)%Z (Z.log2 b))))
    eqn:E.
  { exact (booleq_refl true). }
  exfalso. apply Z.ltb_ge in E. lia.
Defined.
