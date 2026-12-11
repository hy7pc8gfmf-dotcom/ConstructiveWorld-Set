(* ========================================================================= *)
(* Mission.        Rational face and crown of the Champernowne development:  *)
(*                 the N-sandwich for every digit, the explicit error term   *)
(*                 cn_err and modulus cn_modulus, the frequency bound        *)
(*                 cn_freq_bound, the unconditional normality theorem with   *)
(*                 modulus champernowne_normal_with_modulus, the modulus     *)
(*                 convergence theorem with explicit threshold, and the      *)
(*                 certified b=2 / b=10 instances.                           *)
(* Dependencies.   pn2ch_base + pn2ch_len + pn2ch_count + Rocq Stdlib        *)
(*                 (Bool, PArith, NArith, ZArith, QArith, Qpower, Qabs,      *)
(*                 Qround, Qfield, Lia, Lqa) + C0_SetOrderQ +                *)
(*                 C0_EquidistNormal (inj_div_le_S, Nle_le_NleS).            *)
(* References.     Champernowne 1933 (C_b normal); constructive concat       *)
(*                 argument; ConstructiveWorld-Set specification.            *)
(* Constructivity. Zero assumption imports, zero Prop statements or fields, zero         *)
(*                 Obj.magic, zero Postulated; all proofs Defined.             *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes           *)
(*                   -Q <sandbox> "" pn2ch_main.v                            *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Qfield Lia Lqa.
Require Import C0_SetOrderQ C0_EquidistNormal.
Require Import pn2ch_base pn2ch_len pn2ch_count.

Open Scope Q_scope.
Open Scope N_scope.

Lemma cn_sandwich_upper : forall (b a T : N), NleS 2 b -> NltS a b -> NleS 1 T ->
  NleS (b * digit_count (cn_stream b) T a)
       ((T + 20 * (b * b) * N.pow b (N.pred (cn_len b (cn_owner b (N.pred T)))))%N).
Proof.
  intros b a T Hb Hab HT1. hypNle2 Hb Pb. hypNlt2 Hab Pab. hypNle2 HT1 Pt1.
  assert (Hb0 : b <> 0%N) by lia.
  assert (Hmpos : NleS 1%N (cn_owner b (N.pred T))) by apply cn_owner_pos.
  pose proof (cn_owner_props b (N.pred T) Hb) as Hown.
  destruct Hown as [Hgt Hmin].
  assert (HsT : N.succ (N.pred T) = T) by lia.
  assert (HTle : NleS T (cn_total b (cn_owner b (N.pred T)))).
  { hypNlt2 Hgt Pgt. rewrite <- HsT at 1. goalNle2. }
  hypNle2 Hmpos Hmpos2.
  assert (Hmin0 : NleS (cn_total b (N.pred (cn_owner b (N.pred T)))) (N.pred T)).
  { destruct (N.eq_dec (cn_owner b (N.pred T)) 1%N) as [Em1 | Ene].
    - rewrite Em1.
      assert (Hp1 : N.pred 1%N = 0%N) by reflexivity.
      rewrite Hp1.
      assert (Hz : cn_total b 0%N = 0%N) by reflexivity.
      rewrite Hz. goalNle2.
    - assert (Hpm1 : NleS 1%N (N.pred (cn_owner b (N.pred T)))) by goalNle2.
      assert (Hpmlt : NltS (N.pred (cn_owner b (N.pred T))) (cn_owner b (N.pred T))) by goalNlt2.
      apply (Hmin (N.pred (cn_owner b (N.pred T))) Hpm1 Hpmlt). }
  pose proof (digit_count_mono (cn_stream b) T (cn_total b (cn_owner b (N.pred T))) a HTle) as Hmono.
  pose proof (digit_count_bridge b (cn_owner b (N.pred T)) a Hb) as Hbr.
  hypNeq2 Hbr Ebr.
  assert (Hdc1 : (b * digit_count (cn_stream b) T a)%N
              <= (b * cn_cnt_le b (cn_owner b (N.pred T)) a)%N).
  { apply N.mul_le_mono_nonneg_l; [apply N.le_0_l |].
    rewrite <- Ebr. apply N.leb_le; destruct Hmono; reflexivity. }
  assert (Hd1 : NleS 1%N (cn_len b (cn_owner b (N.pred T)))) by apply cn_len_pos.
  remember (N.pow b (N.pred (cn_len b (cn_owner b (N.pred T))))) as X eqn:HXdef.
  assert (Hcl1 : N.succ (N.pred (cn_len b (cn_owner b (N.pred T)))) = cn_len b (cn_owner b (N.pred T))).
  { destruct (cn_len b (cn_owner b (N.pred T))) eqn:Ec0.
    - hypNle2 Hd1 Hd1b. lia.
    - hypNle2 Hd1 Hd1b. apply N.succ_pred_pos. lia. }
  assert (HXD : (N.pow b (cn_len b (cn_owner b (N.pred T))))%N = (b * X)%N).
  { rewrite <- Hcl1. rewrite HXdef.
    rewrite (N.pow_succ_r b (N.pred (cn_len b (cn_owner b (N.pred T))))
      (N.le_0_l (N.pred (cn_len b (cn_owner b (N.pred T)))))). reflexivity. }
  assert (Hmlt0 : NltS (cn_owner b (N.pred T)) (N.pow b (cn_len b (cn_owner b (N.pred T)))))
    by (apply cn_len_lt; exact Hb).
  pose proof Hmlt0 as Hmltpow.
  rewrite HXD in Hmlt0.
  remember (cn_owner b (N.pred T) + 1 - X) as s1 eqn:Es1.
  assert (Hmd : NleS X (cn_owner b (N.pred T))).
  { destruct (N.eq_dec (cn_len b (cn_owner b (N.pred T))) 1%N) as [Ed1 | Ene].
    - rewrite Ed1 in HXdef.
      assert (Hp1 : N.pred 1%N = 0%N) by reflexivity.
      rewrite Hp1, N.pow_0_r in HXdef.
      rewrite HXdef. goalNle2.
    - destruct (N.leb X (cn_owner b (N.pred T))) eqn:Ec.
      + unfold NleS. rewrite Ec. exact (booleq_refl true).
      + exfalso.
        apply N.leb_gt in Ec.
        assert (Ec2 : NltS (cn_owner b (N.pred T))
                          (N.pow b (N.pred (cn_len b (cn_owner b (N.pred T)))))) by goalNlt2.
        hypNle2 Hd1 Hd1b.
        assert (He1 : NleS 1%N (N.pred (cn_len b (cn_owner b (N.pred T))))) by goalNle2.
        pose proof (cn_len_anti b (cn_owner b (N.pred T))
          (N.pred (cn_len b (cn_owner b (N.pred T)))) Hb He1 Ec2) as Hanti.
        hypNle2 Hanti Hantib. lia. }
  assert (Hs1ge : NleS 1%N s1) by (hypNle2 Hmd Hmdb; goalNle2).
  assert (Hmeq : cn_owner b (N.pred T) = ((X - 1) + s1)%N) by (hypNle2 Hmd Hmdb; lia).
  assert (Hm1 : (1 <= cn_owner b (N.pred T))%N) by lia.
  pose proof (cn_cnt_le_grid b (N.pred (cn_len b (cn_owner b (N.pred T)))) a Hb Hab) as Hgrid0.
  rewrite <- HXdef in Hgrid0. hypNle2 Hgrid0 Hgrid2.
  pose proof (cn_cnt_le_split b (X - 1) s1 a) as Hsp. hypNeq2 Hsp Hspe.
  assert (Hdistr : (b * cn_cnt_le b (cn_owner b (N.pred T)) a)%N
                = (b * cn_cnt_le b (X - 1) a
                 + b * Nsum (X - 1) s1 (fun k => rep_cnt b (N.succ k) a))%N).
  { rewrite Hmeq, Hspe, N.mul_add_distr_l. reflexivity. }
  assert (HX1p : NleS 1%N X).
  { rewrite HXdef.
    pose proof (N.pow_nonzero b (N.pred (cn_len b (cn_owner b (N.pred T)))) Hb0) as Hpnz1.
    goalNle2. }
  pose proof (cn_tail_tsum_bound b (cn_owner b (N.pred T)) s1
    (cn_len b (cn_owner b (N.pred T))) X a Hb Hd1 HX1p Hs1ge
    (eq_refl : (cn_len b (cn_owner b (N.pred T))) = cn_len b (cn_owner b (N.pred T)))
    HXdef Hmeq Hmltpow Hab) as Htb. hypNle2 Htb Htb2.
  assert (HctT : (cn_total b (X - 1) <= T)%N).
  { hypNle2 Hmd Hmdb. hypNle2 Hmin0 Hmin0b.
    assert (Hmono2 : NleS (cn_total b (X - 1)) (cn_total b (N.pred (cn_owner b (N.pred T)))))
      by (apply cn_total_mono; goalNle2).
    hypNle2 Hmono2 Hmono2b. lia. }
  (* Linear closure: the tail digit-mass d*s1 is absorbed by T through the *)
  (* band-growth equality; only subtraction-free monomials reach lia.      *)
  hypNlt2 Hmlt0 Hmlt0b.
  assert (HltbX : ((X - 1) + s1 < b * X)%N) by (rewrite <- Hmeq; exact Hmlt0b).
  assert (Hs1b : (s1 + X <= b * X)%N) by lia.
  pose proof (cn_total_band_eq b (cn_len b (cn_owner b (N.pred T))) X s1
    Hb Hd1 HX1p Hs1ge HXdef HltbX) as Hgrow. hypNeq2 Hgrow Hgrow2.
  assert (HdX : NleS (cn_len b (cn_owner b (N.pred T))) X).
  { assert (H2pd : NleS (N.succ (N.pred (cn_len b (cn_owner b (N.pred T)))))
                         (N.pow 2 (N.pred (cn_len b (cn_owner b (N.pred T))))))
      by (apply Npow_ge_succ; goalNle2).
    rewrite Hcl1 in H2pd.
    pose proof (N.pow_le_mono_l 2%N b (N.pred (cn_len b (cn_owner b (N.pred T)))) Pb)
      as Hmono2.
    hypNle2 H2pd H2pd2.
    rewrite HXdef. goalNle2. }
  hypNle2 HdX HdXb.
  assert (HV2 : (2 * X <= b * X)%N)
    by (apply N.mul_le_mono_nonneg_r; [apply N.le_0_l | exact Pb]).
  assert (HV4 : (2 * (2 * X) <= b * (b * X))%N)
    by (apply N.mul_le_mono; [exact Pb | exact HV2]).
  assert (Hbs1 : (b * (s1 + X) <= b * (b * X))%N)
    by (apply N.mul_le_mono_nonneg_l; [apply N.le_0_l | exact Hs1b]).
  hypNle2 Hs1ge Hs1geb.
  hypNle2 HX1p HX1pb.
  hypNle2 Hmin0 Hmin0b.
  assert (HpredT : (N.pred T = T - 1)%N) by (symmetry; apply N.sub_1_r).
  rewrite Hmeq, HpredT in Hmin0b.
  goalNle2.
Defined.

Lemma Qdiv_inj_S : forall (x y d : Q), (0 < d)%Q -> QeqS (x / d) (y / d) -> QeqS x y.
Proof.
  intros x y d Hd Heq.
  assert (HdneQ : ~ d == 0).
  { intros E0. unfold Qlt in Hd. unfold Qeq in E0.
    cbn [Qnum Qden] in Hd, E0. lia. }
  assert (Hm1 : (x / d)%Q * d == x).
  { rewrite Qmult_comm. apply Qmult_div_r. exact HdneQ. }
  assert (Hm2 : (y / d)%Q * d == y).
  { rewrite Qmult_comm. apply Qmult_div_r. exact HdneQ. }
  rewrite Qmult_comm in Hm1. rewrite Qmult_comm in Hm2.
  assert (Hprop : x / d == y / d).
  { apply Qeq_bool_iff. destruct Heq. reflexivity. }
  assert (Hmulprop : d * (x / d) == d * (y / d)).
  { setoid_rewrite Hprop. reflexivity. }
  rewrite Hm1 in Hmulprop. rewrite Hm2 in Hmulprop.
  unfold QeqS. destruct (Qeq_bool x y) eqn:Eb.
  - exact (booleq_refl true).
  - exfalso. apply Qeq_eq_bool in Hmulprop. congruence.
Defined.

Definition cn_err (b T : N) : N :=
  20 * (b * b) * N.pow b (N.pred (cn_len b (cn_owner b (N.pred T)))).

Definition cn_modulus (b T : N) : Q :=
  inject_Z (Z.of_N (N.pred b * cn_err b T))
  / (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)).

Lemma cn_freq_identity : forall (b T cnt : N), NleS 1 T -> NleS 1 b ->
  QeqS (inject_Z (Z.of_N cnt) / inject_Z (Z.of_N T)
        - (1 # 1) / inject_Z (Z.of_N b))
       ((inject_Z (Z.of_N b) * inject_Z (Z.of_N cnt) - inject_Z (Z.of_N T))
        / (inject_Z (Z.of_N b) * inject_Z (Z.of_N T))).
Proof.
  intros b T cnt HT1 Hb1. hypNle2 HT1 Pt1. hypNle2 Hb1 Pb1.
  assert (HT0 : ~ inject_Z (Z.of_N T) == 0).
  { assert (Hpos : (0 < inject_Z (Z.of_N T))%Q)
      by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
    exact (Qnot_eq_sym 0%Q (inject_Z (Z.of_N T))
             (Qlt_not_eq 0%Q (inject_Z (Z.of_N T)) Hpos)). }
  assert (HB0 : ~ inject_Z (Z.of_N b) == 0).
  { assert (Hpos : (0 < inject_Z (Z.of_N b))%Q)
      by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
    exact (Qnot_eq_sym 0%Q (inject_Z (Z.of_N b))
             (Qlt_not_eq 0%Q (inject_Z (Z.of_N b)) Hpos)). }
  assert (HBT0 : ~ (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)) == 0).
  { intro H0.
    exact (HT0 (Qmult_integral_l (inject_Z (Z.of_N b)) (inject_Z (Z.of_N T)) HB0 H0)). }
  assert (Hid : (inject_Z (Z.of_N cnt) / inject_Z (Z.of_N T)
              - (1 # 1) / inject_Z (Z.of_N b))
  == (inject_Z (Z.of_N b) * inject_Z (Z.of_N cnt) - inject_Z (Z.of_N T))
     / (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)))
    by (field; repeat split; try assumption).
  unfold QeqS. destruct (Qeq_bool
    (inject_Z (Z.of_N cnt) / inject_Z (Z.of_N T) - (1 # 1) / inject_Z (Z.of_N b))
    ((inject_Z (Z.of_N b) * inject_Z (Z.of_N cnt) - inject_Z (Z.of_N T))
     / (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)))) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply Qeq_eq_bool in Hid. rewrite Hid in E. discriminate E.
Defined.

Lemma cn_sandwich_Z : forall (b a T : N), NleS 2 b -> NltS a b -> NleS 1 T ->
  prod (ZleS ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a)))
              ((Z.of_N T) + (Z.of_N (cn_err b T))))
       (ZleS ((Z.of_N T) - (Z.of_N (N.pred b)) * (Z.of_N (cn_err b T)))
             ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a)))).
Proof.
  intros b a T Hb Hab HT1. hypNle2 Hb Pb. hypNlt2 Hab Pab. hypNle2 HT1 Pt1.
  assert (Hb0 : b <> 0%N) by lia.
  pose proof (cn_sandwich_upper b a T Hb Hab HT1) as Hu. hypNle2 Hu Hu2.
  assert (HZU : ZleS ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a)))
                     ((Z.of_N T) + (Z.of_N (cn_err b T)))).
  { pose proof (proj1 (N2Z.inj_le (b * digit_count (cn_stream b) T a)
                                  (T + cn_err b T)) Hu2) as Hz.
    rewrite N2Z.inj_mul, (N2Z.inj_add T (cn_err b T)) in Hz. goalZle2. }
  pose proof (digit_count_sum (cn_stream b) b T
    (fun p Hp => cn_stream_lt b p Hb)) as Hcons. hypNeq2 Hcons Econ.
  assert (Hpt : forall a' : N, NltS a' b ->
    NleS (b * digit_count (cn_stream b) T a') (T + cn_err b T)).
  { intros a' Ha'. apply (cn_sandwich_upper b a' T Hb Ha' HT1). }
  assert (Hltab : NltS a b) by exact Hab.
  assert (Hsplit : Nsum 0%N b (fun a' => digit_count (cn_stream b) T a')
      = (Nsum 0%N a (fun a' => digit_count (cn_stream b) T a')
       + (digit_count (cn_stream b) T a
       + Nsum (N.succ a) (b - N.succ a) (fun a' => digit_count (cn_stream b) T a')))%N).
  { assert (Hb1 : b = (a + (b - a))%N) by lia.
    assert (Hb2 : (b - a)%N = (1 + (b - a - 1))%N) by lia.
    assert (Hb3 : (b - a - 1)%N = (b - N.succ a)%N) by lia.
    rewrite Hb1 at 1.
    pose proof (Nsum_split 0%N a (b - a) (fun a' => digit_count (cn_stream b) T a')) as H1.
    hypNeq2 H1 E1. rewrite E1, N.add_0_l.
    rewrite Hb2.
    pose proof (Nsum_split a 1 (b - a - 1) (fun a' => digit_count (cn_stream b) T a')) as H2.
    hypNeq2 H2 E2. rewrite E2.
    change (Nsum a 1%N (fun a' => digit_count (cn_stream b) T a'))
      with (digit_count (cn_stream b) T (a + 0%N)).
    rewrite N.add_0_r, N.add_1_r, Hb3. reflexivity. }
  assert (Hsideeq : (a * (T + cn_err b T) + (b - N.succ a) * (T + cn_err b T))%N
                  = ((N.pred b) * (T + cn_err b T))%N).
  { assert (Hcnt : (a + (b - N.succ a))%N = (N.pred b)%N) by lia.
    rewrite <- Hcnt. rewrite N.mul_add_distr_r. reflexivity. }
  assert (Hmul : (b * T)%N
   = (b * digit_count (cn_stream b) T a
    + (b * Nsum 0%N a (fun a' => digit_count (cn_stream b) T a')
     + b * Nsum (N.succ a) (b - N.succ a) (fun a' => digit_count (cn_stream b) T a')))%N).
  { rewrite <- Econ at 1.
    rewrite Hsplit.
    rewrite N.mul_add_distr_l, N.mul_add_distr_l. lia. }
  assert (Hpre : (b * Nsum 0%N a (fun a' => digit_count (cn_stream b) T a'))%N
              <= (a * (T + cn_err b T))%N).
  { pose proof (Nsum_mul_l b a 0%N (fun a' => digit_count (cn_stream b) T a')) as Hmp.
    hypNeq2 Hmp Emp. rewrite Emp.
    pose proof (Nsum_const 0%N a (T + cn_err b T)) as Hc1. hypNeq2 Hc1 Ec1.
    rewrite <- Ec1.
    assert (Hprem : forall k : N, NltS k a ->
      NleS (b * digit_count (cn_stream b) T (0 + k)) (T + cn_err b T)).
    { intros k Hk. hypNlt2 Hk Hka.
      assert (Hkb : NltS k b) by goalNlt2.
      exact (Hpt k Hkb). }
    pose proof (Nsum_le a 0%N (fun a' => b * digit_count (cn_stream b) T a')
      (fun _ => T + cn_err b T) Hprem) as Hle.
    hypNle2 Hle Hle2. exact Hle2. }
  assert (Hsuf : (b * Nsum (N.succ a) (b - N.succ a) (fun a' => digit_count (cn_stream b) T a'))%N
              <= ((b - N.succ a) * (T + cn_err b T))%N).
  { pose proof (Nsum_mul_l b (b - N.succ a) (N.succ a) (fun a' => digit_count (cn_stream b) T a')) as Hms.
    hypNeq2 Hms Ems. rewrite Ems.
    pose proof (Nsum_const 0%N (b - N.succ a) (T + cn_err b T)) as Hc2. hypNeq2 Hc2 Ec2.
    rewrite <- Ec2.
    assert (Hsufm : forall k : N, NltS k (b - N.succ a) ->
      NleS (b * digit_count (cn_stream b) T (N.succ a + k)) (T + cn_err b T)).
    { intros k Hk. hypNlt2 Hk Pk.
      assert (Hkb : NltS (N.succ a + k) b) by goalNlt2.
      exact (Hpt (N.succ a + k) Hkb). }
    pose proof (Nsum_le (b - N.succ a) (N.succ a) (fun a' => b * digit_count (cn_stream b) T a')
      (fun _ => T + cn_err b T) Hsufm) as Hle.
    hypNle2 Hle Hle2. exact Hle2. }
  assert (Hmulle : NleS (b * T)
    (b * digit_count (cn_stream b) T a
     + (N.pred b) * (T + cn_err b T))).
  { rewrite Hmul, <- Hsideeq.
    goalNle2. }
  hypNle2 Hmulle Hmulleb.
  pose proof (proj1 (N2Z.inj_le (b * T)
    (b * digit_count (cn_stream b) T a + (N.pred b) * (T + cn_err b T))) Hmulleb) as Hzl.
  rewrite (N2Z.inj_mul b T) in Hzl.
  rewrite (N2Z.inj_add (b * digit_count (cn_stream b) T a)
    ((N.pred b) * (T + cn_err b T))) in Hzl.
  rewrite (N2Z.inj_mul b (digit_count (cn_stream b) T a)) in Hzl.
  rewrite (N2Z.inj_mul (N.pred b) (T + cn_err b T)) in Hzl.
  rewrite (N2Z.inj_add T (cn_err b T)) in Hzl.
  assert (Hpb1 : NleS 1%N (N.pred b)) by goalNle2.
  hypNle2 Hpb1 Hpb1b.
  assert (HZl : ZleS ((Z.of_N T) - (Z.of_N (N.pred b)) * (Z.of_N (cn_err b T)))
                     ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a)))).
  { goalZle2N. }
  split; [exact HZU | exact HZl].
Defined.

Ltac hypZle2 H P :=
  match type of H with
  | ZleS ?x ?y => assert (P : (x <= y)%Z) by (apply Z.leb_le; destruct H; reflexivity)
  end.

(* inject_Z distributes over Z multiplication and subtraction at the       *)
(* rational level (sign case resolved by constructor reduction); used to   *)
(* cast the Q-level sandwich forms onto inj_div_le_S's Z-inject shapes.    *)
Lemma inject_Z_mul_eq : forall x y : Z, Qeq (inject_Z (x * y)) (inject_Z x * inject_Z y).
Proof.
  intros x y. unfold Qeq, inject_Z, Qmult. cbn [Qnum Qden]. lia.
Defined.

Lemma inject_Z_sub_eq : forall x y : Z, Qeq (inject_Z x - inject_Z y) (inject_Z (x - y)).
Proof.
  intros x y. destruct y as [| p | p];
    unfold Qminus, Qplus, Qopp, Qeq, inject_Z; cbn [Qnum Qden]; lia.
Defined.

Lemma qfrac_cast : forall x1 x2 y : Z,
  Qeq ((inject_Z x1 * inject_Z x2 - inject_Z y) / (inject_Z x1 * inject_Z x2))
      (inject_Z (x1 * x2 - y) / inject_Z (x1 * x2)).
Proof.
  intros x1 x2 y.
  rewrite <- (inject_Z_mul_eq x1 x2).
  setoid_rewrite (inject_Z_sub_eq (x1 * x2) y).
  apply Qeq_refl.
Defined.

Lemma cn_freq_bound : forall (b a T : N), NleS 2 b -> NltS a b -> NleS 1 T ->

  QleS (Qabs (inject_Z (Z.of_N (digit_count (cn_stream b) T a)) / inject_Z (Z.of_N T)
             - (1 # 1) / inject_Z (Z.of_N b)))
       (inject_Z (Z.of_N (N.pred b * cn_err b T))
        / (inject_Z (Z.of_N b) * inject_Z (Z.of_N T))).
Proof.
  intros b a T Hb Hab HT1. hypNle2 Hb Pb. hypNlt2 Hab Pab. hypNle2 HT1 Pt1.
  pose proof (cn_sandwich_Z b a T Hb Hab HT1) as H2. destruct H2 as [HZU HZL].
  hypZle2 HZU HZU2. hypZle2 HZL HZL2.
  assert (Hpb1 : NleS 1%N (N.pred b)) by goalNle2.
  hypNle2 Hpb1 Hpb1b.
  assert (HTpos : (0 < inject_Z (Z.of_N T))%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (Hbpos : (0 < inject_Z (Z.of_N b))%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (HDpos : (0 < inject_Z (Z.of_N b) * inject_Z (Z.of_N T))%Q)
    by (apply Qmult_lt_0_compat; assumption).
  assert (Hbne : inject_Z (Z.of_N b) <> 0%Q).
  { intro E0. unfold inject_Z in E0. injection E0 as E1. lia. }
  assert (Hd1 : NleS 1%N (cn_len b (cn_owner b (N.pred T)))) by apply cn_len_pos.
  assert (Hb1 : NleS 1%N b) by goalNle2.
  pose proof (cn_freq_identity b T (digit_count (cn_stream b) T a) HT1 Hb1) as Hid.
  assert (Hidp : (inject_Z (Z.of_N (digit_count (cn_stream b) T a)) / inject_Z (Z.of_N T)
                - (1 # 1) / inject_Z (Z.of_N b))
  == (inject_Z (Z.of_N b) * inject_Z (Z.of_N (digit_count (cn_stream b) T a)) - inject_Z (Z.of_N T))
     / (inject_Z (Z.of_N b) * inject_Z (Z.of_N T))).
  { apply Qeq_bool_iff. destruct Hid. reflexivity. }
  assert (Hn1 : (cn_err b T <= N.pred b * cn_err b T)%N) by nia.
  assert (Hcerr : (Z.of_N (cn_err b T) <= Z.of_N (N.pred b * cn_err b T))%Z).
  { apply (proj1 (N2Z.inj_le (cn_err b T) (N.pred b * cn_err b T))). exact Hn1. }
  pose proof (N2Z.inj_mul (N.pred b) (cn_err b T)) as Hinjmul.
  assert (Hzpb0 : (0 <= Z.of_N (N.pred b))%Z)
    by (apply (proj1 (N2Z.inj_le 0%N (N.pred b))); lia).
  assert (Hzerr0 : (0 <= Z.of_N (cn_err b T))%Z)
    by (apply (proj1 (N2Z.inj_le 0%N (cn_err b T))); nia).
  assert (HmidupA : QleS (inject_Z ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a))
                          - (Z.of_N T)) / inject_Z ((Z.of_N b) * (Z.of_N T)))
                       (inject_Z (Z.of_N (N.pred b * cn_err b T))
                        / inject_Z ((Z.of_N b) * (Z.of_N T))))
    by (apply (inj_div_le_S ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a)) - (Z.of_N T))
                            (Z.of_N (N.pred b * cn_err b T))
                            ((Z.of_N b) * (Z.of_N T))); [nia | goalZle2]).
  assert (Hmidlo : QleS (inject_Z (- (Z.of_N (N.pred b * cn_err b T)))
                          / inject_Z ((Z.of_N b) * (Z.of_N T)))
                       (inject_Z ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a))
                        - (Z.of_N T)) / inject_Z ((Z.of_N b) * (Z.of_N T))))
    by (apply (inj_div_le_S (- (Z.of_N (N.pred b * cn_err b T)))
                            ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a)) - (Z.of_N T))
                            ((Z.of_N b) * (Z.of_N T))); [nia | goalZle2]).
  assert (Hnmu : QleS (inject_Z (- (Z.of_N (N.pred b * cn_err b T)))
                         / inject_Z ((Z.of_N b) * (Z.of_N T)))
                       (inject_Z (Z.of_N (N.pred b * cn_err b T))
                        / inject_Z ((Z.of_N b) * (Z.of_N T))))
    by (apply (inj_div_le_S (- (Z.of_N (N.pred b * cn_err b T)))
                            (Z.of_N (N.pred b * cn_err b T))
                            ((Z.of_N b) * (Z.of_N T))); [nia | goalZle2]).
  assert (Hchain : QleS (inject_Z (- (Z.of_N (N.pred b * cn_err b T)))
                            / inject_Z ((Z.of_N b) * (Z.of_N T)))
                       (inject_Z ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a))
                        - (Z.of_N T)) / inject_Z ((Z.of_N b) * (Z.of_N T))))
    by exact Hmidlo.
  assert (Hchainp : ((inject_Z (- (Z.of_N (N.pred b * cn_err b T)))
                       / inject_Z ((Z.of_N b) * (Z.of_N T)))
                  <= (inject_Z ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a))
                    - (Z.of_N T)) / inject_Z ((Z.of_N b) * (Z.of_N T))))%Q)
    by (apply Qle_bool_iff; destruct Hchain; reflexivity).
  assert (Hmidup : ((inject_Z ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a))
                   - (Z.of_N T)) / inject_Z ((Z.of_N b) * (Z.of_N T)))
                  <= (inject_Z (Z.of_N (N.pred b * cn_err b T))
                   / inject_Z ((Z.of_N b) * (Z.of_N T))))%Q)
    by (apply Qle_bool_iff; destruct HmidupA; reflexivity).
  assert (HzneD : ~ inject_Z (Z.of_N b * Z.of_N T) == 0).
  { apply Qnot_eq_sym. apply Qlt_not_eq. unfold Qlt, inject_Z. cbn [Qnum Qden]. nia. }
  assert (Hmunegeq : (- (inject_Z (Z.of_N (N.pred b * cn_err b T))
                          / inject_Z (Z.of_N b * Z.of_N T)))
                    == (inject_Z (- (Z.of_N (N.pred b * cn_err b T)))
                       / inject_Z (Z.of_N b * Z.of_N T))).
  { setoid_rewrite (inject_Z_opp (Z.of_N (N.pred b * cn_err b T))).
    field. repeat split; try assumption. }
  assert (Hle : ((Qabs (inject_Z (Z.of_N (digit_count (cn_stream b) T a)) / inject_Z (Z.of_N T)
                   - (1 # 1) / inject_Z (Z.of_N b)))
              <= (inject_Z (Z.of_N (N.pred b * cn_err b T))
                / (inject_Z (Z.of_N b) * inject_Z (Z.of_N T))))%Q).
  { destruct (Qlt_le_dec 0 (inject_Z (Z.of_N (digit_count (cn_stream b) T a)) / inject_Z (Z.of_N T)
                        - (1 # 1) / inject_Z (Z.of_N b))) as [Hpf | Hnf].
    - setoid_rewrite (Qabs_pos _ (Qlt_le_weak _ _ Hpf)).
      setoid_rewrite Hidp.
      setoid_rewrite <- (inject_Z_mul_eq (Z.of_N b)
                          (Z.of_N (digit_count (cn_stream b) T a))).
      setoid_rewrite (inject_Z_sub_eq (Z.of_N b * Z.of_N (digit_count (cn_stream b) T a))
                       (Z.of_N T)).
      setoid_rewrite <- (inject_Z_mul_eq (Z.of_N b) (Z.of_N T)).
      exact Hmidup.
    - setoid_rewrite (Qabs_neg _ Hnf).
      setoid_rewrite Hidp.
      setoid_rewrite <- (inject_Z_mul_eq (Z.of_N b)
                          (Z.of_N (digit_count (cn_stream b) T a))).
      setoid_rewrite (inject_Z_sub_eq (Z.of_N b * Z.of_N (digit_count (cn_stream b) T a))
                       (Z.of_N T)).
      setoid_rewrite <- (inject_Z_mul_eq (Z.of_N b) (Z.of_N T)).
      setoid_rewrite <- (Qopp_involutive (inject_Z (Z.of_N (N.pred b * cn_err b T))
                                        / inject_Z (Z.of_N b * Z.of_N T))).
      assert (Hchainp2 : ((- (inject_Z (Z.of_N (N.pred b * cn_err b T))
                               / inject_Z (Z.of_N b * Z.of_N T)))
                          <= (inject_Z ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a))
                            - (Z.of_N T)) / inject_Z (Z.of_N b * Z.of_N T)))%Q).
      { setoid_rewrite <- Hmunegeq in Hchainp. exact Hchainp. }
      apply (Qopp_le_compat (- (inject_Z (Z.of_N (N.pred b * cn_err b T))
        / inject_Z (Z.of_N b * Z.of_N T)))
        (inject_Z ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a))
        - (Z.of_N T)) / inject_Z (Z.of_N b * Z.of_N T)) Hchainp2). }
  unfold QleS. destruct (Qle_bool (Qabs
    (inject_Z (Z.of_N (digit_count (cn_stream b) T a)) / inject_Z (Z.of_N T) - (1 # 1) / inject_Z (Z.of_N b)))
    (inject_Z (Z.of_N (N.pred b * cn_err b T)) / (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)))) eqn:E.
  - exact (booleq_refl true).
  - exfalso. assert (Hbt : Qle_bool (Qabs
      (inject_Z (Z.of_N (digit_count (cn_stream b) T a)) / inject_Z (Z.of_N T)
      - (1 # 1) / inject_Z (Z.of_N b)))
      (inject_Z (Z.of_N (N.pred b * cn_err b T))
       / (inject_Z (Z.of_N b) * inject_Z (Z.of_N T))) = true)
      by (apply Qle_bool_iff; exact Hle).
    rewrite Hbt in E. discriminate E.
Defined.

Lemma cn_modulus_pos : forall b T : N, NleS 2 b -> NleS 1 T -> (0 < cn_modulus b T)%Q.
Proof.
  intros b T Hb HT1. hypNle2 Hb Pb. hypNle2 HT1 Pt1.
  unfold cn_modulus.
  assert (Hb0 : b <> 0%N) by lia.
  assert (HTpos : (0 < inject_Z (Z.of_N T))%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (Hbpos : (0 < inject_Z (Z.of_N b))%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (Hbne : inject_Z (Z.of_N b) <> 0%Q).
  { intro E0. unfold inject_Z in E0. injection E0 as E1. lia. }
  assert (HDpos : (0 < inject_Z (Z.of_N b) * inject_Z (Z.of_N T))%Q)
    by (apply Qmult_lt_0_compat; assumption).
  assert (Hdne2 : ((inject_Z (Z.of_N b) * inject_Z (Z.of_N T))%Q) <> 0%Q).
  { intro E0. unfold inject_Z, Qmult in E0. cbn [Qnum Qden] in E0.
    injection E0 as E1. lia. }
  assert (Hpbn : NleS 1%N (N.pred b)) by goalNle2. hypNle2 Hpbn Hpbn2.
  assert (Hpowge1 : (1 <= N.pow b (N.pred (cn_len b (cn_owner b (N.pred T)))))%N)
    by (pose proof (N.pow_nonzero b (N.pred (cn_len b (cn_owner b (N.pred T)))) Hb0)
        as Hpnz; lia).
  assert (Hp1n : (1 <= N.pred b * cn_err b T)%N) by (unfold cn_err; nia).
  assert (HZp : (1 <= Z.of_N (N.pred b * cn_err b T))%Z)
    by exact (proj1 (N2Z.inj_le 1 (N.pred b * cn_err b T)) Hp1n).
  assert (Hposn : (0 < inject_Z (Z.of_N (N.pred b * cn_err b T)))%Q).
  { unfold Qlt, inject_Z. cbn [Qnum Qden].
    pose proof (proj1 (N2Z.inj_le 1 (N.pred b * cn_err b T)) Hp1n) as Hzp.
    cbn [Qnum Qden] in Hzp. lia. }
  assert (Hdne : inject_Z (Z.of_N (N.pred b * cn_err b T)) <> 0%Q).
  { intro E0. unfold inject_Z in E0. injection E0 as E1.
    pose proof (proj1 (N2Z.inj_le 1 (N.pred b * cn_err b T)) Hp1n) as Hzp2. lia. }
  assert (Hone : (Qinv (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)))
              * (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)) == 1).
  { rewrite Qmult_comm. apply Qmult_inv_r.
    apply Qnot_eq_sym. apply Qlt_not_eq. exact HDpos. }
  assert (Hqi : (0 < Qinv (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)))%Q).
  { destruct (Qlt_le_dec 0 (Qinv (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)))) as [Hy | Hn].
    - exact Hy.
    - exfalso.
      assert (Hmul0 : ((Qinv (inject_Z (Z.of_N b) * inject_Z (Z.of_N T))
                     * (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)))
                  <= (0)%Q * (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)))%Q).
      { apply Qmult_le_compat_r.
        - exact Hn.
        - exact (Qlt_le_weak 0 (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)) HDpos). }
      rewrite Hone in Hmul0. rewrite Qmult_0_l in Hmul0.
      unfold Qle in Hmul0. cbn [Qnum Qden] in Hmul0. lia. }
  apply (Qmult_lt_0_compat (inject_Z (Z.of_N (N.pred b * cn_err b T)))
    (Qinv (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)))).
  - exact Hposn.
  - exact Hqi.
Defined.

(* -- *)
(* 8. Local Minimal Modulus-Normality Record                                 *)
(* -- *)

(* The record is stated locally in a minimal Set form because the            *)
(* dedicated modulus-normality leaf is not on disk yet; the QleS carrier     *)
(* discipline matches C0_EquidistNormal, so a later unification needs no     *)
(* statement change.                                                         *)

Module CbINM.
Record IsNormalWithModulus (b : N) (digits : N -> N) : Set := mkIsNormalWithModulus {
  inm_mod : N -> Q;
  inm_mod_pos : forall T : N, NleS 1 T -> (0 < inm_mod T)%Q;
  inm_digit : forall (a T : N), NltS a b -> NleS 1 T ->
    QleS (Qabs (inject_Z (Z.of_N (digit_count digits T a)) / inject_Z (Z.of_N T)
              - (1 # 1) / inject_Z (Z.of_N b)))
          (inm_mod T)}.
End CbINM.

Theorem champernowne_normal_with_modulus : forall b : N, NleS 2 b ->
  CbINM.IsNormalWithModulus b (cn_stream b).
Proof.
  intros b Hb.
  apply (CbINM.mkIsNormalWithModulus b (cn_stream b) (cn_modulus b)).
  - intros T HT1. apply cn_modulus_pos; assumption.
  - intros a T Ha HT1. apply cn_freq_bound; assumption.
Defined.



(* [Z.pos p # Z.pos q] is the same rational as the inj-div form; pure     *)
(* constructor reduction, no field reasoning.                             *)
Lemma qmake_pos_div_eq : forall (p q : positive),
  Qeq (Z.pos p # q) (inject_Z (Z.pos p) / inject_Z (Z.pos q)).
Proof.
  intros p q. unfold Qeq, inject_Z, Qdiv, Qmult, Qinv.
  cbn [Qnum Qden]. lia.
Defined.

Definition cn_conv_d0 (b q : N) : N := (20 * q * b * b * b + 1)%N.

Definition cn_conv_threshold (b q : N) : N :=
  cn_total b (N.pow b (N.pred (cn_conv_d0 b q)) - 1)%N + 1%N.

Lemma cn_modulus_converges : forall (b : N) (p q : positive), NleS 2 b ->
  forall T : N, NleS (cn_conv_threshold b (N.pos q)) T ->
  QleS (cn_modulus b T) ((Z.pos p) # q).
Proof.
  intros b p q Hb T HTth. hypNle2 Hb Pb. hypNle2 HTth HTth2.
  unfold cn_conv_threshold in HTth2.
  assert (HT1 : NleS 1%N T).
  { pose proof (cn_total_ge b (N.pow b (N.pred (cn_conv_d0 b (N.pos q))) - 1)) as Hg.
    hypNle2 Hg Hg2. goalNle2. }
  hypNle2 HT1 HT1b.
  pose proof (cn_owner_props b (N.pred T) Hb) as Hown.
  destruct Hown as [Hgt Hmin].
  assert (HsT : N.succ (N.pred T) = T) by lia.
  assert (Hmpos : NleS 1%N (cn_owner b (N.pred T))) by apply cn_owner_pos.
  assert (Hb0 : b <> 0%N) by lia.
  assert (Hd1 : NleS 1%N (cn_len b (cn_owner b (N.pred T)))) by apply cn_len_pos.
  assert (Hdge : NleS (cn_conv_d0 b (N.pos q)) (cn_len b (cn_owner b (N.pred T)))).
  { apply cn_len_ge.
    - exact Hb.
    - unfold cn_conv_d0. goalNle2.
    - assert (HX01 : NleS 1%N (N.pow b (N.pred (cn_conv_d0 b (N.pos q)))))
        by (pose proof (N.pow_nonzero b (N.pred (cn_conv_d0 b (N.pos q))) Hb0); goalNle2).
      assert (Hthr : NleS (N.pow b (N.pred (cn_conv_d0 b (N.pos q))) - 1) (N.pred T)).
      { pose proof (cn_total_ge b (N.pow b (N.pred (cn_conv_d0 b (N.pos q))) - 1)) as Htg.
        hypNle2 Htg Htgb. goalNle2. }
      destruct (N.leb (cn_owner b (N.pred T)) (N.pow b (N.pred (cn_conv_d0 b (N.pos q))) - 1)) eqn:Ec.
      + exfalso.
        assert (Ecle : NleS (cn_owner b (N.pred T))
                          (N.pow b (N.pred (cn_conv_d0 b (N.pos q))) - 1)).
        { unfold NleS. rewrite Ec. exact (booleq_refl true). }
        hypNlt2 Hgt Pgt.
        pose proof (cn_total_mono b (cn_owner b (N.pred T))
          (N.pow b (N.pred (cn_conv_d0 b (N.pos q))) - 1) Ecle) as Hmono.
        hypNle2 Hmono Hmono2.
        remember (N.pow b (N.pred (cn_conv_d0 b (N.pos q))) - 1)%N as pm eqn:Epm.
        pose proof (cn_total_ge b (cn_owner b (N.pred T))) as Htg2.
        hypNle2 Htg2 Htg2b.
        clear - HTth2 HsT Hmono2 Pgt.
        rewrite <- HsT, N.add_1_r in HTth2.
        assert (Hbnd : (cn_total b pm <= N.pred T)%N)
          by exact (proj2 (N.succ_le_mono (cn_total b pm) (N.pred T)) HTth2).
        assert (HA : (cn_total b (cn_owner b (N.pred T)) <= N.pred T)%N)
          by exact (N.le_trans _ _ _ Hmono2 Hbnd).
        exact (N.lt_irrefl _ (N.le_lt_trans _ _ _ HA Pgt)).
      + apply N.leb_gt in Ec. goalNle2. }
  assert (Hm1 : (1 <= cn_owner b (N.pred T))%N) by (hypNle2 Hmpos Hmposb; exact Hmposb).
  assert (Hmin0 : NleS (cn_total b (N.pred (cn_owner b (N.pred T)))) (N.pred T)).
  { destruct (N.eq_dec (cn_owner b (N.pred T)) 1%N) as [Em1 | Ene].
    - rewrite Em1.
      assert (Hp1 : N.pred 1%N = 0%N) by reflexivity.
      rewrite Hp1.
      assert (Hz : cn_total b 0%N = 0%N) by reflexivity.
      rewrite Hz. goalNle2.
    - assert (Hpm1 : NleS 1%N (N.pred (cn_owner b (N.pred T)))) by goalNle2.
      assert (Hpmlt : NltS (N.pred (cn_owner b (N.pred T))) (cn_owner b (N.pred T))) by goalNlt2.
      apply (Hmin (N.pred (cn_owner b (N.pred T))) Hpm1 Hpmlt). }
  assert (Hs1pd : (N.succ (N.pred (cn_len b (cn_owner b (N.pred T))))) = (cn_len b (cn_owner b (N.pred T)))).
  { destruct (cn_len b (cn_owner b (N.pred T))) eqn:Ed.
    - hypNle2 Hd1 Hd1b. lia.
    - hypNle2 Hd1 Hd1b. apply N.succ_pred_pos. lia. }
  assert (Hq1t : NleS 1%N (N.pos q)) by goalNle2.
  hypNle2 Hq1t Hq1tb.
  assert (Hcl2 : NleS 2%N (cn_len b (cn_owner b (N.pred T)))).
  { assert (Hd02 : NleS 2%N (cn_conv_d0 b (N.pos q))).
    { unfold cn_conv_d0. goalNle2N. }
    hypNle2 Hd02 Hd02b. hypNle2 Hdge Hdgeb. goalNle2. }
  assert (Hclppd : (N.succ (N.pred (N.pred (cn_len b (cn_owner b (N.pred T)))))) = (N.pred (cn_len b (cn_owner b (N.pred T))))).
  { destruct (cn_len b (cn_owner b (N.pred T))) as [| n0] eqn:Ed.
    - hypNle2 Hd1 Hd1b. lia.
    - assert (Hpos : (0 < N.pred (N.pos n0))%N).
      { destruct n0 as [q1 | q2 | ].
        - reflexivity.
        - reflexivity.
        - exfalso. hypNle2 Hcl2 Hcl2b. lia. }
      apply N.succ_pred_pos. exact Hpos. }
  assert (HX : (N.pow b (N.pred (cn_len b (cn_owner b (N.pred T)))))%N
            = (b * N.pow b (N.pred (N.pred (cn_len b (cn_owner b (N.pred T))))))%N).
  { rewrite <- Hclppd at 1.
    rewrite (N.pow_succ_r b (N.pred (N.pred (cn_len b (cn_owner b (N.pred T)))))
      (N.le_0_l (N.pred (N.pred (cn_len b (cn_owner b (N.pred T))))))). reflexivity. }
  assert (Hpdeq : (N.pred (cn_conv_d0 b (N.pos q)))%N = (20 * (N.pos q) * b * b * b)%N).
  { unfold cn_conv_d0. rewrite N.add_1_r. apply N.pred_succ. }
  assert (Hd3 : NleS 3%N (cn_conv_d0 b (N.pos q))).
  { unfold cn_conv_d0. goalNle2N. }
  assert (Hpdge : NleS (20 * (N.pos q) * b * b * b) (N.pred (cn_conv_d0 b (N.pos q))))
    by (rewrite Hpdeq; goalNle2).
  assert (Hpdmono : NleS (N.pred (cn_conv_d0 b (N.pos q))) (N.pred (cn_len b (cn_owner b (N.pred T))))).
  { rewrite Hpdeq. hypNle2 Hdge Hdgeb.
    pose proof Hdgeb as Hb2. unfold cn_conv_d0 in Hb2. rewrite N.add_1_r in Hb2.
    rewrite <- Hs1pd in Hb2. apply N.succ_le_mono in Hb2. goalNle2. }
  assert (Hpdged : NleS (20 * (N.pos q) * b * b * b) (N.pred (cn_len b (cn_owner b (N.pred T)))))
    by (exact (NleS_trans _ _ _ Hpdge Hpdmono)).
  assert (Hmd : NleS (N.pow b (N.pred (cn_len b (cn_owner b (N.pred T))))) (cn_owner b (N.pred T))).
  { destruct (N.leb (N.pow b (N.pred (cn_len b (cn_owner b (N.pred T))))) (cn_owner b (N.pred T))) eqn:Ec.
    - unfold NleS. rewrite Ec. exact (booleq_refl true).
    - exfalso. apply N.leb_gt in Ec.
      hypNle2 Hd1 Hd1b. hypNle2 Hcl2 Hcl2b.
      assert (Ec2 : NltS (cn_owner b (N.pred T))
                          (N.pow b (N.pred (cn_len b (cn_owner b (N.pred T)))))) by goalNlt2.
      assert (Hpm1 : NleS 1%N (N.pred (cn_len b (cn_owner b (N.pred T))))) by goalNle2.
      pose proof (cn_len_anti b (cn_owner b (N.pred T))
        (N.pred (cn_len b (cn_owner b (N.pred T)))) Hb Hpm1 Ec2) as Ha.
      hypNle2 Ha Ha2. lia. }
  assert (HctT2 : (cn_total b (N.pow b (N.pred (cn_len b (cn_owner b (N.pred T)))) - 1) <= T)%N).
  { hypNle2 Hmd Hmdb2. hypNle2 Hmin0 Hmin0b2.
    assert (Hmono3 : NleS (cn_total b (N.pow b (N.pred (cn_len b (cn_owner b (N.pred T)))) - 1))
                           (cn_total b (N.pred (cn_owner b (N.pred T)))))
      by (apply cn_total_mono; goalNle2).
    hypNle2 Hmono3 Hmono3b. lia. }
  assert (Htblower : NleS ((N.pred (cn_len b (cn_owner b (N.pred T))))
                           * ((b - 1) * N.pow b (N.pred (N.pred (cn_len b (cn_owner b (N.pred T))))))) T).
  { assert (Hpm1 : NleS 1%N (N.pred (cn_len b (cn_owner b (N.pred T))))) by goalNle2.
    pose proof (cn_total_lower_tier b (N.pred (cn_len b (cn_owner b (N.pred T)))) Hb Hpm1) as Hlow.
    unfold tier_len in Hlow.
    hypNle2 Hlow Hlowb. goalNle2. }
  remember (b ^ N.pred (N.pred (cn_len b (cn_owner b (N.pred T))))) as Bq eqn:EBq.
  assert (HchN : NleS ((N.pred b) * cn_err b T * (N.pos q)) ((N.pos p) * (b * T))).
  { unfold cn_err. rewrite HX.
    assert (Hpb2 : NleS (N.pred b) b) by goalNle2.
    assert (Hb1p : NleS 1%N (b - 1)) by goalNle2.
    assert (Hp1p : NleS 1%N (N.pos p)) by goalNle2.
    assert (Hpdg : NleS (20 * (N.pos q) * b * b * b) (N.pred (cn_len b (cn_owner b (N.pred T)))))
      by exact Hpdged.
    hypNle2 Hpb2 Pb2b. hypNle2 Hb1p Hb1pb. hypNle2 Hp1p Hp1pb. hypNle2 Hpdg Hpdgb.
    remember (N.pred (cn_len b (cn_owner b (N.pred T)))) as Lv eqn:ELv.
    hypNle2 Htblower Htblb.
    assert (Hq1 : (1 <= N.pos q)%N) by exact Hq1tb.
    assert (Hb11 : (1 <= b - 1)%N) by exact Hb1pb.
    (* 目标 NleS 是 BoolEq 界面，goalNle2 的 lia 见证搜不出这条非线性链；
       改走 plain-≤ 面 nia 闭合，再经 N.leb_le 上桥回 NleS。
       数链：pred_b·20b³Bq·q ≤ b·20b³Bq·q，而右端
       p·b·T ≥ b·T ≥ b·Lv(b−1)Bq ≥ 20qb⁴(b−1)Bq ≥ 20qb⁴Bq，
       (b−1)≥1 恰好吃掉左端的 q，pred_b≤b 收尾。 *)
    assert (Hbp1 : (1 <= (b - 1) * N.pos p)%N) by nia.
    (* nia 单跳证书超深度，拆三个 ≤2 事实乘积的中间跳：
       Ht1 吃 pred_b≤b 与 1≤b−1；Ht2 吃 Hpdgb；Ht3 吃 Htblb×b 与 1≤p *)
    assert (Ht1 : (N.pred b * (20 * (b * b) * (b * Bq)) * N.pos q
                    <= b * (20 * N.pos q * b * b * b) * ((b - 1) * Bq))%N) by nia.
    assert (Ht2 : (b * (20 * N.pos q * b * b * b) * ((b - 1) * Bq)
                    <= b * (Lv * ((b - 1) * Bq)))%N) by nia.
    assert (Ht3 : (b * (Lv * ((b - 1) * Bq)) <= N.pos p * (b * T))%N) by nia.
    assert (Hfin : (N.pred b * (20 * (b * b) * (b * Bq)) * N.pos q
                     <= N.pos p * (b * T))%N)
      by exact (N.le_trans _ _ _ Ht1 (N.le_trans _ _ _ Ht2 Ht3)).
    assert (Hleb : (N.leb (N.pred b * (20 * (b * b) * (b * Bq)) * N.pos q)
                          (N.pos p * (b * T))) = true).
    { apply (proj2 (N.leb_le _ _)). exact Hfin. }
    unfold NleS. rewrite Hleb. exact (booleq_refl true). }

  assert (HZc : ZleS (Z.of_N ((N.pred b) * cn_err b T * (N.pos q)))
                     (Z.of_N ((N.pos p) * (b * T)))).
  { hypNle2 HchN HchNb. goalZle2. }
  assert (HbTne : ~ inject_Z (Z.of_N (b * T)) == 0).
  { apply Qnot_eq_sym; apply Qlt_not_eq. unfold Qlt, inject_Z. cbn. nia. }
  assert (Hqne : ~ inject_Z (Z.of_N (N.pos q)) == 0).
  { apply Qnot_eq_sym; apply Qlt_not_eq. unfold Qlt, inject_Z. cbn. lia. }
  assert (HDne2 : ~ (inject_Z (Z.of_N (b * T)) * inject_Z (Z.of_N (N.pos q))) == 0).
  { intro Hc. apply Hqne.
    exact (Qmult_integral_l (inject_Z (Z.of_N (b * T))) (inject_Z (Z.of_N (N.pos q))) HbTne Hc). }
  assert (HBD0 : ~ (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)) == 0).
  { apply Qnot_eq_sym; apply Qlt_not_eq. unfold Qlt, inject_Z. cbn. nia. }
  assert (HWQ0 : ~ inject_Z (Z.of_N ((b * T) * (N.pos q))) == 0).
  { apply Qnot_eq_sym; apply Qlt_not_eq. unfold Qlt, inject_Z. cbn. nia. }
  assert (Hzq : ~ inject_Z (Z.pos q) == 0).
  { apply Qnot_eq_sym; apply Qlt_not_eq. unfold Qlt, inject_Z. cbn [Qnum Qden]. lia. }
  assert (Hzwq : ~ (inject_Z (Z.of_N (b * T)) * inject_Z (Z.pos q)) == 0).
  { apply Qnot_eq_sym; apply Qlt_not_eq. unfold Qlt, inject_Z. cbn. nia. }
  assert (Hmuf : cn_modulus b T
              == (inject_Z (Z.of_N ((N.pred b * cn_err b T) * (N.pos q))))
               / (inject_Z (Z.of_N ((b * T) * (N.pos q))))).
  { (* field 的非平凡分式目标在本地不可用；改走 N2Z.inj_mul 桥 +
       Qdiv 展开 + Qinv_mult_distr + Qmult_inv_r 的确定性重写 *)
    unfold cn_modulus.
    setoid_rewrite <- (inject_Z_mul_eq (Z.of_N b) (Z.of_N T)).
    rewrite (N2Z.inj_mul (N.pred b * cn_err b T) (N.pos q)).
    rewrite (N2Z.inj_mul (b * T) (N.pos q)).
    setoid_rewrite (inject_Z_mul_eq (Z.of_N (N.pred b * cn_err b T)) (Z.of_N (N.pos q))).
    setoid_rewrite (inject_Z_mul_eq (Z.of_N (b * T)) (Z.of_N (N.pos q))).
    unfold Qdiv.
    rewrite (Qinv_mult_distr (inject_Z (Z.of_N (b * T))) (inject_Z (Z.of_N (N.pos q)))).
    rewrite <- (Qmult_assoc (inject_Z (Z.of_N (N.pred b * cn_err b T)))
               (inject_Z (Z.of_N (N.pos q)))
               (Qinv (inject_Z (Z.of_N (b * T))) * Qinv (inject_Z (Z.of_N (N.pos q))))).
    rewrite (Qmult_assoc (inject_Z (Z.of_N (N.pos q)))
               (Qinv (inject_Z (Z.of_N (b * T))))
               (Qinv (inject_Z (Z.of_N (N.pos q))))).
    rewrite (Qmult_comm (inject_Z (Z.of_N (N.pos q)))
               (Qinv (inject_Z (Z.of_N (b * T))))).
    rewrite <- (Qmult_assoc (Qinv (inject_Z (Z.of_N (b * T))))
               (inject_Z (Z.of_N (N.pos q)))
               (Qinv (inject_Z (Z.of_N (N.pos q))))).
    rewrite (Qmult_inv_r (inject_Z (Z.of_N (N.pos q))) Hqne).
    rewrite Qmult_1_r.
    (* 两侧 Qinv 参数的 Z 层归一：Z.of_N b * Z.of_N T 压回 Z.of_N (b*T) *)
    rewrite <- (N2Z.inj_mul b T).
    apply Qeq_refl. }
  assert (Htgtf : ((Z.pos p) # q)
              == (inject_Z (Z.of_N ((N.pos p) * (b * T))))
               / (inject_Z (Z.of_N ((b * T) * (N.pos q))))).
  { rewrite (qmake_pos_div_eq p q).
    rewrite (N2Z.inj_mul (N.pos p) (b * T)).
    rewrite (N2Z.inj_mul (b * T) (N.pos q)).
    cbn [Z.of_N].
    (* field 的非平凡分式目标本地不可用；同 Hmuf 的确定性重写 *)
    unfold Qdiv.
    rewrite (Qinv_mult_distr (inject_Z (Z.of_N (b * T))) (inject_Z (Z.pos q))).
    rewrite <- (Qmult_assoc (inject_Z (Z.pos p)) (inject_Z (Z.of_N (b * T)))
               (Qinv (inject_Z (Z.of_N (b * T))) * Qinv (inject_Z (Z.pos q)))).
    rewrite (Qmult_assoc (inject_Z (Z.of_N (b * T))) (Qinv (inject_Z (Z.of_N (b * T))))
               (Qinv (inject_Z (Z.pos q)))).
    rewrite (Qmult_inv_r (inject_Z (Z.of_N (b * T))) HbTne).
    rewrite Qmult_1_l.
    apply Qeq_refl. }
  assert (HbTpos : (0 < inject_Z (Z.of_N (b * T)))%Q).
  { unfold Qlt, inject_Z. cbn [Qnum Qden].
    assert (Hbp1 : (1 <= b * T)%N) by nia.
    pose proof (proj1 (N2Z.inj_le 1 (b * T)) Hbp1) as Hz1.
    cbn [Qnum Qden] in Hz1. lia. }
  assert (Hqpos : (0 < inject_Z (Z.of_N (N.pos q)))%Q).
  { unfold Qlt, inject_Z. cbn [Qnum Qden].
    assert (Hq1 : (1 <= N.pos q)%N) by lia.
    pose proof (proj1 (N2Z.inj_le 1 (N.pos q)) Hq1) as Hz1.
    cbn [Qnum Qden] in Hz1. lia. }
  assert (Hle : (cn_modulus b T <= ((Z.pos p) # q))%Q).
  { unfold cn_modulus.
    assert (Hd : (0 < inject_Z (Z.of_N ((b * T) * (N.pos q))))%Q)
      by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
    assert (Hnz : ~ inject_Z (Z.of_N ((b * T) * (N.pos q))) == 0)
      by (apply Qnot_eq_sym; apply Qlt_not_eq; exact Hd).
    hyp_Zle HZc HZcb.
    unfold Qle, inject_Z in HZcb. cbn [Qnum Qden] in HZcb.
    (* 目标在 772 行被 unfold 成裸分式，与 Hmuf/Htgtf 的折叠形态失配；
       把 Hmuf 同步 unfold 后 setoid_rewrite 两侧，凑成 apply 所需的公分母形 *)
    unfold cn_modulus in Hmuf. setoid_rewrite Hmuf. setoid_rewrite Htgtf.
    apply (Qmult_lt_0_le_reg_r (inject_Z (Z.of_N ((N.pred b * cn_err b T) * (N.pos q))) / inject_Z (Z.of_N ((b * T) * (N.pos q))))
             (inject_Z (Z.of_N (N.pos p * (b * T))) / inject_Z (Z.of_N ((b * T) * (N.pos q))))
             (inject_Z (Z.of_N ((b * T) * (N.pos q)))) Hd).
    rewrite (Qmult_comm (inject_Z (Z.of_N ((N.pred b * cn_err b T) * (N.pos q))) / inject_Z (Z.of_N ((b * T) * (N.pos q)))) (inject_Z (Z.of_N ((b * T) * (N.pos q))))).
    rewrite (Qmult_div_r (inject_Z (Z.of_N ((N.pred b * cn_err b T) * (N.pos q)))) (inject_Z (Z.of_N ((b * T) * (N.pos q)))) Hnz).
    rewrite (Qmult_comm (inject_Z (Z.of_N (N.pos p * (b * T))) / inject_Z (Z.of_N ((b * T) * (N.pos q)))) (inject_Z (Z.of_N ((b * T) * (N.pos q))))).
    rewrite (Qmult_div_r (inject_Z (Z.of_N (N.pos p * (b * T)))) (inject_Z (Z.of_N ((b * T) * (N.pos q)))) Hnz).
    unfold Qle, inject_Z. cbn [Qnum Qden].
    rewrite (Z.mul_1_r (Z.of_N (N.pred b * cn_err b T * N.pos q))).
    rewrite (Z.mul_1_r (Z.of_N (N.pos p * (b * T)))).
    exact HZcb. }
  unfold QleS.
  destruct (Qle_bool (cn_modulus b T) ((Z.pos p) # q)) eqn:Eqg.
  - exact (booleq_refl true).
  - exfalso. apply Qle_bool_iff in Hle. rewrite Hle in Eqg. discriminate Eqg.
Defined.

(* -- *)
(* 9. Base Instances (b = 2, b = 10) and Assumption Certification            *)
(* -- *)

Example cn_stream_b2_p0 : NeqS (cn_stream 2%N 0%N) 1%N.
Proof. vm_compute. reflexivity. Defined.

Example cn_stream_b2_p3 : NeqS (cn_stream 2%N 3%N) 1%N.
Proof. vm_compute. reflexivity. Defined.

Example cn_stream_b10_p0 : NeqS (cn_stream 10%N 0%N) 1%N.
Proof. vm_compute. reflexivity. Defined.

Example cn_stream_b10_p9 : NeqS (cn_stream 10%N 9%N) 1%N.
Proof. vm_compute. reflexivity. Defined.

Example cn_stream_b10_p10 : NeqS (cn_stream 10%N 10%N) 0%N.
Proof. vm_compute. reflexivity. Defined.

Example champernowne_b2 : CbINM.IsNormalWithModulus 2%N (cn_stream 2%N).
Proof. exact (champernowne_normal_with_modulus 2%N (NleS_refl 2%N)). Defined.

Example champernowne_b10 : CbINM.IsNormalWithModulus 10%N (cn_stream 10%N).
Proof.
  exact (champernowne_normal_with_modulus 10%N ltac:(apply Nle_le_NleS; lia)).
Defined.

Print Assumptions champernowne_normal_with_modulus.
Print Assumptions cn_modulus_converges.
Print Assumptions cn_freq_bound.
Print Assumptions cn_sandwich_upper.
Print Assumptions cn_sandwich_Z.
