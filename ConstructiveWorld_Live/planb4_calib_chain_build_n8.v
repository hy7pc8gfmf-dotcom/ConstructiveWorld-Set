(* ===================================================================== *)
(* Module   : planb4_calib_chain_build_n8                                *)
(* Mission.   Assemble the 25-entry poleA/poleB Laurent-series tails and *)
(*   the rational channel values abqA/abqB at n = 8 (blocks 8, 8, 8, 1)  *)
(*   from the per-block certificates of planb4_calib_chain_step_n8 via   *)
(*   the split law pb4cwin_laur_go_split, three 8-step remainder-state   *)
(*   boundary certificates and one residual assembly computation per     *)
(*   channel; plus boolean plq_eqb / Qeq_bool faces and per-window pins. *)
(* Dependencies. zzm1_gauss (zzId, zzIdR, mkz, gz_im_neg_frac);          *)
(*   zzm2_qpoly (plq_eqb); zzm1b_linform_bridge (zz_sumf, zz_linform_r,  *)
(*   zz_linform_s); planb4_g1_laur_extract; planb4_g1_rs_channel;        *)
(*   planb4_g1_ab_def; planb4_calib_chain_glue_laur (pb4cwin_rem,        *)
(*   pb4cwin_laur_go_split); planb4_calib_chain_step_n8; Stdlib          *)
(*   QArith.QArith, QArith.Qcanon, ZArith.ZArith, List.                  *)
(* References. planb4_calib_chain_step_n8.v (block certificates);        *)
(*   planb4_calib_chain_glue_laur.v (split law); planb4_g1_ab_def.v and  *)
(*   planb4_g1_rs_channel.v (channel faces); planb3_g1_calib.v (the      *)
(*   frozen A/B table rows the point literals transcribe).               *)
(* Constructivity. All statements and helpers live strictly in Set on    *)
(*   the zzId carrier: zero Prop statements/premises/components; the     *)
(*   step module pins its per-block certificates on the plq_eqb boolean  *)
(*   face (boolean Q equality does not reflect to syntactic list         *)
(*   equality), so this build re-bites the identical per-block           *)
(*   computations at the list-Q face while consuming the block states    *)
(*   and segment literals verbatim; generic identity is consumed only    *)
(*   via the monomorphic list Q / Q / bool combinators below; all closes *)
(*   are transparent Defined (no Qed anywhere, no exemption); vm_compute *)
(*   confined to concrete pins; zero axioms; tail-audited theorems.      *)
(* Build. rocq c -native-compiler no -q -Q <library root> "" <this>.v.   *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith QArith.Qcanon ZArith.ZArith List.
Import ListNotations.
Require Import zzm1_gauss.
Require Import zzm2_qpoly.
Require Import zzm1b_linform_bridge.
Require Import planb4_g1_laur_extract.
Require Import planb4_g1_rs_channel.
Require Import planb4_g1_ab_def.
Require Import planb4_calib_chain_glue_laur.
Require Import planb4_calib_chain_step_n8.

Open Scope Q_scope.

(* Concrete-carrier specializations of Set-level identity: every proof
   term consumes zzId only through these monomorphic list Q / Q / bool
   combinators, with no Prop equalities and no bare generic lemmas. *)
Definition pb4cwin_idR_LQ (x : list Q) : zzId x x := @zzIdR (list Q) x.
Definition pb4cwin_idR_Q (x : Q) : zzId x x := @zzIdR Q x.
Definition pb4cwin_idR_bool (b : bool) : zzId b b := @zzIdR bool b.

Definition pb4cwin_trans_LQ (x y z : list Q)
  (p : zzId x y) (q : zzId y z) : zzId x z :=
  match q in zzId _ w return zzId x w with
  | zzIdR => p
  end.

Definition pb4cwin_trans_Q (x y z : Q)
  (p : zzId x y) (q : zzId y z) : zzId x z :=
  match q in zzId _ w return zzId x w with
  | zzIdR => p
  end.

Definition pb4cwin_trans_bool (x y z : bool)
  (p : zzId x y) (q : zzId y z) : zzId x z :=
  match q in zzId _ w return zzId x w with
  | zzIdR => p
  end.

Definition pb4cwin_cong_LQ_LQ (f : list Q -> list Q) (x y : list Q)
  (h : zzId x y) : zzId (f x) (f y) :=
  match h in zzId _ y' return zzId (f x) (f y') with
  | zzIdR => pb4cwin_idR_LQ (f x)
  end.

Definition pb4cwin_cong_LQ_bool (f : list Q -> bool) (x y : list Q)
  (h : zzId x y) : zzId (f x) (f y) :=
  match h in zzId _ y' return zzId (f x) (f y') with
  | zzIdR => pb4cwin_idR_bool (f x)
  end.

Definition pb4cwin_cong_Q_bool (f : Q -> bool) (x y : Q)
  (h : zzId x y) : zzId (f x) (f y) :=
  match h in zzId _ y' return zzId (f x) (f y') with
  | zzIdR => pb4cwin_idR_bool (f x)
  end.

Definition pb4cwin_app_cong_LQ (a1 a2 b1 b2 : list Q)
  (ha : zzId a1 a2) (hb : zzId b1 b2) : zzId (a1 ++ b1) (a2 ++ b2) :=
  match ha in zzId _ a' return zzId (a1 ++ b1) (a' ++ b2) with
  | zzIdR =>
      match hb in zzId _ b' return zzId (a1 ++ b1) (a1 ++ b') with
      | zzIdR => pb4cwin_idR_LQ (a1 ++ b1)
      end
  end.

Definition pb4cwin_cong2_LQ_Q (f : list Q -> list Q -> Q)
  (a1 a2 b1 b2 : list Q) (ha : zzId a1 a2) (hb : zzId b1 b2)
  : zzId (f a1 b1) (f a2 b2) :=
  match ha in zzId _ a' return zzId (f a1 b1) (f a' b2) with
  | zzIdR =>
      match hb in zzId _ b' return zzId (f a1 b1) (f a1 b') with
      | zzIdR => pb4cwin_idR_Q (f a1 b1)
      end
  end.

(* Concrete-carrier list-face restatements of the four per-block
   certificates per channel: the step module pins its certificates on the
   plq_eqb boolean face, and boolean Q equality does not reflect to
   syntactic list equality in general (2#4 vs 1#2), so each identical
   per-block computation is re-bitten once at the list-Q carrier face;
   the block states and segment literals below are consumed verbatim
   from planb4_calib_chain_step_n8. *)
Example pb4cwin_segA_id_n8_i0 :
  zzId (planb4_g1_laur_go (planb4_g1_denw 8)
              (hd 0%Q (planb4_g1_denw 8)) 8%nat
              (planb4_g1_shp 8))
       pb4cwin_lit_segA_n8_i0.
Proof. vm_compute. exact (pb4cwin_idR_LQ pb4cwin_lit_segA_n8_i0). Defined.

Example pb4cwin_segA_id_n8_i1 :
  zzId (planb4_g1_laur_go (planb4_g1_denw 8)
              (hd 0%Q (planb4_g1_denw 8)) 8%nat
              pb4cwin_state_n8_i1)
       pb4cwin_lit_segA_n8_i1.
Proof. vm_compute. exact (pb4cwin_idR_LQ pb4cwin_lit_segA_n8_i1). Defined.

Example pb4cwin_segA_id_n8_i2 :
  zzId (planb4_g1_laur_go (planb4_g1_denw 8)
              (hd 0%Q (planb4_g1_denw 8)) 8%nat
              pb4cwin_state_n8_i2)
       pb4cwin_lit_segA_n8_i2.
Proof. vm_compute. exact (pb4cwin_idR_LQ pb4cwin_lit_segA_n8_i2). Defined.

Example pb4cwin_segA_id_n8_i3 :
  zzId (planb4_g1_laur_go (planb4_g1_denw 8)
              (hd 0%Q (planb4_g1_denw 8)) 1%nat
              pb4cwin_state_n8_i3)
       pb4cwin_lit_segA_n8_i3.
Proof. vm_compute. exact (pb4cwin_idR_LQ pb4cwin_lit_segA_n8_i3). Defined.

Example pb4cwin_segB_id_n8_i0 :
  zzId (planb4_g1_laur_go (planb4_g1_denw 8)
              (hd 0%Q (planb4_g1_denw 8)) 8%nat
              (planb4_g1_shm 8))
       pb4cwin_lit_segB_n8_i0.
Proof. vm_compute. exact (pb4cwin_idR_LQ pb4cwin_lit_segB_n8_i0). Defined.

Example pb4cwin_segB_id_n8_i1 :
  zzId (planb4_g1_laur_go (planb4_g1_denw 8)
              (hd 0%Q (planb4_g1_denw 8)) 8%nat
              pb4cwin_stateB_n8_i1)
       pb4cwin_lit_segB_n8_i1.
Proof. vm_compute. exact (pb4cwin_idR_LQ pb4cwin_lit_segB_n8_i1). Defined.

Example pb4cwin_segB_id_n8_i2 :
  zzId (planb4_g1_laur_go (planb4_g1_denw 8)
              (hd 0%Q (planb4_g1_denw 8)) 8%nat
              pb4cwin_stateB_n8_i2)
       pb4cwin_lit_segB_n8_i2.
Proof. vm_compute. exact (pb4cwin_idR_LQ pb4cwin_lit_segB_n8_i2). Defined.

Example pb4cwin_segB_id_n8_i3 :
  zzId (planb4_g1_laur_go (planb4_g1_denw 8)
              (hd 0%Q (planb4_g1_denw 8)) 1%nat
              pb4cwin_stateB_n8_i3)
       pb4cwin_lit_segB_n8_i3.
Proof. vm_compute. exact (pb4cwin_idR_LQ pb4cwin_lit_segB_n8_i3). Defined.

(* Chain-tail literals: the full pole lists and target A/B integer values at n = 8. *)
Definition pb4cwin_lit_poleA_n8 : list Q :=
  [(2046283012133312604327022962933760#1)%Q; (-6363800697698561499548941643939840#1)%Q; (18494512380903943930656534927769600#1)%Q; (-50172986806077662072864688308224000#1)%Q; (126889871978094446006994374492160000#1)%Q; (-298701524927294022027896160256000000#1)%Q; (653291957630005266384473292800000000#1)%Q; (-1324676358764277504717461913600000000#1)%Q; (2484084651755841477010259968000000000#1)%Q; (-4295591585019756914021498880000000000#1)%Q; (6826830968087243310864793600000000000#1)%Q; (-9932276831277622316184371200000000000#1)%Q; (13167665655405618825003008000000000000#1)%Q; (-15820874870062525102161920000000000000#1)%Q; (17115419708533529955532800000000000000#1)%Q; (-16541228267448534302720000000000000000#1)%Q; (14144597671621888573440000000000000000#1)%Q; (-10573974375597971865600000000000000000#1)%Q; (6805215076652417024000000000000000000#1)%Q; (-3694969964000706560000000000000000000#1)%Q; (1646150369148928000000000000000000000#1)%Q; (-577885702193152000000000000000000000#1)%Q; (149915833466880000000000000000000000#1)%Q; (-25555055411200000000000000000000000#1)%Q; (2147483648000000000000000000000000#1)%Q].
Definition pb4cwin_lit_poleB_n8 : list Q :=
  [(2046283012133312604327022962933760#1)%Q; (-6363800697698561499548941643939840#1)%Q; (18494512380903943930656534927769600#1)%Q; (-50172986806077662072864688308224000#1)%Q; (126889871978094446006994374492160000#1)%Q; (-298701524927294022027896160256000000#1)%Q; (653291957630005266384473292800000000#1)%Q; (-1324676358764277504717461913600000000#1)%Q; (2484084651755841477010259968000000000#1)%Q; (-4295591585019756914021498880000000000#1)%Q; (6826830968087243310864793600000000000#1)%Q; (-9932276831277622316184371200000000000#1)%Q; (13167665655405618825003008000000000000#1)%Q; (-15820874870062525102161920000000000000#1)%Q; (17115419708533529955532800000000000000#1)%Q; (-16541228267448534302720000000000000000#1)%Q; (14144597671621888573440000000000000000#1)%Q; (-10573974375597971865600000000000000000#1)%Q; (6805215076652417024000000000000000000#1)%Q; (-3694969964000706560000000000000000000#1)%Q; (1646150369148928000000000000000000000#1)%Q; (-577885702193152000000000000000000000#1)%Q; (149915833466880000000000000000000000#1)%Q; (-25555055411200000000000000000000000#1)%Q; (2147483648000000000000000000000000#1)%Q].
Definition pb4cwin_litA_n8 : Z := (68100481825849942917038479960850196070400)%Z.
Definition pb4cwin_litB_n8 : Z := (-21677056619047600469847519849617811672000)%Z.

(* A-channel remainder-state certificates: each bridges one block boundary
   with a single 8-step pb4cwin_rem computation against the next block
   state literal. *)
Example pb4cwin_remcertA_n8_i1 :
  zzId (pb4cwin_rem (planb4_g1_denw 8)
              (hd 0%Q (planb4_g1_denw 8)) 8%nat
              (planb4_g1_shp 8))
       pb4cwin_state_n8_i1.
Proof. vm_compute. exact (pb4cwin_idR_LQ pb4cwin_state_n8_i1). Defined.

Example pb4cwin_remcertA_n8_i2 :
  zzId (pb4cwin_rem (planb4_g1_denw 8)
              (hd 0%Q (planb4_g1_denw 8)) 8%nat
              pb4cwin_state_n8_i1)
       pb4cwin_state_n8_i2.
Proof. vm_compute. exact (pb4cwin_idR_LQ pb4cwin_state_n8_i2). Defined.

Example pb4cwin_remcertA_n8_i3 :
  zzId (pb4cwin_rem (planb4_g1_denw 8)
              (hd 0%Q (planb4_g1_denw 8)) 8%nat
              pb4cwin_state_n8_i2)
       pb4cwin_state_n8_i3.
Proof. vm_compute. exact (pb4cwin_idR_LQ pb4cwin_state_n8_i3). Defined.

(* poleA channel: assemble the 25-entry pole list from the 4 block certificates. *)
Lemma pb4cwin_poleAeq_n8 :
  zzId (planb4_g1_poleA 8) pb4cwin_lit_poleA_n8.
Proof.
  set (den := planb4_g1_denw 8).
  set (d0 := hd 0%Q den).
  set (readout := fun l : list Q =>
    map (fun j => nth ((3 * 8 - j)%nat) l 0%Q) (seq 0 ((3 * 8 + 1)%nat))).
  assert (Htail23 :
    zzId (planb4_g1_laur_go den d0 9%nat pb4cwin_state_n8_i2)
         (pb4cwin_lit_segA_n8_i2 ++ pb4cwin_lit_segA_n8_i3)).
  { change 9%nat with (8 + 1)%nat.
    refine (pb4cwin_trans_LQ _ _ _
      (pb4cwin_laur_go_split 8%nat 1%nat den d0 pb4cwin_state_n8_i2)
      (pb4cwin_app_cong_LQ _ _ _ _
        pb4cwin_segA_id_n8_i2
        (pb4cwin_trans_LQ _ _ _
          (pb4cwin_cong_LQ_LQ (planb4_g1_laur_go den d0 1%nat) _ _ pb4cwin_remcertA_n8_i3)
          pb4cwin_segA_id_n8_i3))). }
  assert (Htail123 :
    zzId (planb4_g1_laur_go den d0 17%nat pb4cwin_state_n8_i1)
         (pb4cwin_lit_segA_n8_i1 ++ (pb4cwin_lit_segA_n8_i2 ++ pb4cwin_lit_segA_n8_i3))).
  { change 17%nat with (8 + 9)%nat.
    refine (pb4cwin_trans_LQ _ _ _
      (pb4cwin_laur_go_split 8%nat 9%nat den d0 pb4cwin_state_n8_i1)
      (pb4cwin_app_cong_LQ _ _ _ _
        pb4cwin_segA_id_n8_i1
        (pb4cwin_trans_LQ _ _ _
          (pb4cwin_cong_LQ_LQ (planb4_g1_laur_go den d0 9%nat) _ _ pb4cwin_remcertA_n8_i2)
          Htail23))). }
  assert (Hfull :
    zzId (planb4_g1_laur_go den d0 ((3 * 8 + 1)%nat) (planb4_g1_shp 8))
         (pb4cwin_lit_segA_n8_i0 ++ (pb4cwin_lit_segA_n8_i1 ++ (pb4cwin_lit_segA_n8_i2 ++ pb4cwin_lit_segA_n8_i3)))).
  { change ((3 * 8 + 1)%nat) with (8 + 17)%nat.
    refine (pb4cwin_trans_LQ _ _ _
      (pb4cwin_laur_go_split 8%nat 17%nat den d0 (planb4_g1_shp 8))
      (pb4cwin_app_cong_LQ _ _ _ _
        pb4cwin_segA_id_n8_i0
        (pb4cwin_trans_LQ _ _ _
          (pb4cwin_cong_LQ_LQ (planb4_g1_laur_go den d0 17%nat) _ _ pb4cwin_remcertA_n8_i1)
          Htail123))). }
  assert (Hread :
    zzId (readout (pb4cwin_lit_segA_n8_i0 ++ (pb4cwin_lit_segA_n8_i1 ++ (pb4cwin_lit_segA_n8_i2 ++ pb4cwin_lit_segA_n8_i3))))
         pb4cwin_lit_poleA_n8).
  { vm_compute. exact (pb4cwin_idR_LQ pb4cwin_lit_poleA_n8). }
  unfold planb4_g1_poleA, planb4_g1_laur.
  exact (pb4cwin_trans_LQ _ _ _
    (pb4cwin_cong_LQ_LQ readout _ _ Hfull)
    Hread).
Defined.

Lemma pb4cwin_build_poleA_n8 :
  zzId (plq_eqb (planb4_g1_poleA 8) pb4cwin_lit_poleA_n8) true.
Proof.
  assert (Hrefl : zzId (plq_eqb pb4cwin_lit_poleA_n8 pb4cwin_lit_poleA_n8) true).
  { vm_compute. exact (pb4cwin_idR_bool true). }
  exact (pb4cwin_trans_bool _ _ _
    (pb4cwin_cong_LQ_bool (fun l => plq_eqb l pb4cwin_lit_poleA_n8) _ _ pb4cwin_poleAeq_n8)
    Hrefl).
Defined.

(* B-channel remainder-state certificates: each bridges one block boundary
   with a single 8-step pb4cwin_rem computation against the next block
   state literal. *)
Example pb4cwin_remcertB_n8_i1 :
  zzId (pb4cwin_rem (planb4_g1_denw 8)
              (hd 0%Q (planb4_g1_denw 8)) 8%nat
              (planb4_g1_shm 8))
       pb4cwin_stateB_n8_i1.
Proof. vm_compute. exact (pb4cwin_idR_LQ pb4cwin_stateB_n8_i1). Defined.

Example pb4cwin_remcertB_n8_i2 :
  zzId (pb4cwin_rem (planb4_g1_denw 8)
              (hd 0%Q (planb4_g1_denw 8)) 8%nat
              pb4cwin_stateB_n8_i1)
       pb4cwin_stateB_n8_i2.
Proof. vm_compute. exact (pb4cwin_idR_LQ pb4cwin_stateB_n8_i2). Defined.

Example pb4cwin_remcertB_n8_i3 :
  zzId (pb4cwin_rem (planb4_g1_denw 8)
              (hd 0%Q (planb4_g1_denw 8)) 8%nat
              pb4cwin_stateB_n8_i2)
       pb4cwin_stateB_n8_i3.
Proof. vm_compute. exact (pb4cwin_idR_LQ pb4cwin_stateB_n8_i3). Defined.

(* poleB channel: assemble the 25-entry pole list from the 4 block certificates. *)
Lemma pb4cwin_poleBeq_n8 :
  zzId (planb4_g1_poleB 8) pb4cwin_lit_poleB_n8.
Proof.
  set (den := planb4_g1_denw 8).
  set (d0 := hd 0%Q den).
  set (readout := fun l : list Q =>
    map (fun j => nth ((3 * 8 - j)%nat) l 0%Q) (seq 0 ((3 * 8 + 1)%nat))).
  assert (Htail23 :
    zzId (planb4_g1_laur_go den d0 9%nat pb4cwin_stateB_n8_i2)
         (pb4cwin_lit_segB_n8_i2 ++ pb4cwin_lit_segB_n8_i3)).
  { change 9%nat with (8 + 1)%nat.
    refine (pb4cwin_trans_LQ _ _ _
      (pb4cwin_laur_go_split 8%nat 1%nat den d0 pb4cwin_stateB_n8_i2)
      (pb4cwin_app_cong_LQ _ _ _ _
        pb4cwin_segB_id_n8_i2
        (pb4cwin_trans_LQ _ _ _
          (pb4cwin_cong_LQ_LQ (planb4_g1_laur_go den d0 1%nat) _ _ pb4cwin_remcertB_n8_i3)
          pb4cwin_segB_id_n8_i3))). }
  assert (Htail123 :
    zzId (planb4_g1_laur_go den d0 17%nat pb4cwin_stateB_n8_i1)
         (pb4cwin_lit_segB_n8_i1 ++ (pb4cwin_lit_segB_n8_i2 ++ pb4cwin_lit_segB_n8_i3))).
  { change 17%nat with (8 + 9)%nat.
    refine (pb4cwin_trans_LQ _ _ _
      (pb4cwin_laur_go_split 8%nat 9%nat den d0 pb4cwin_stateB_n8_i1)
      (pb4cwin_app_cong_LQ _ _ _ _
        pb4cwin_segB_id_n8_i1
        (pb4cwin_trans_LQ _ _ _
          (pb4cwin_cong_LQ_LQ (planb4_g1_laur_go den d0 9%nat) _ _ pb4cwin_remcertB_n8_i2)
          Htail23))). }
  assert (Hfull :
    zzId (planb4_g1_laur_go den d0 ((3 * 8 + 1)%nat) (planb4_g1_shm 8))
         (pb4cwin_lit_segB_n8_i0 ++ (pb4cwin_lit_segB_n8_i1 ++ (pb4cwin_lit_segB_n8_i2 ++ pb4cwin_lit_segB_n8_i3)))).
  { change ((3 * 8 + 1)%nat) with (8 + 17)%nat.
    refine (pb4cwin_trans_LQ _ _ _
      (pb4cwin_laur_go_split 8%nat 17%nat den d0 (planb4_g1_shm 8))
      (pb4cwin_app_cong_LQ _ _ _ _
        pb4cwin_segB_id_n8_i0
        (pb4cwin_trans_LQ _ _ _
          (pb4cwin_cong_LQ_LQ (planb4_g1_laur_go den d0 17%nat) _ _ pb4cwin_remcertB_n8_i1)
          Htail123))). }
  assert (Hread :
    zzId (readout (pb4cwin_lit_segB_n8_i0 ++ (pb4cwin_lit_segB_n8_i1 ++ (pb4cwin_lit_segB_n8_i2 ++ pb4cwin_lit_segB_n8_i3))))
         pb4cwin_lit_poleB_n8).
  { vm_compute. exact (pb4cwin_idR_LQ pb4cwin_lit_poleB_n8). }
  unfold planb4_g1_poleB, planb4_g1_laur.
  exact (pb4cwin_trans_LQ _ _ _
    (pb4cwin_cong_LQ_LQ readout _ _ Hfull)
    Hread).
Defined.

Lemma pb4cwin_build_poleB_n8 :
  zzId (plq_eqb (planb4_g1_poleB 8) pb4cwin_lit_poleB_n8) true.
Proof.
  assert (Hrefl : zzId (plq_eqb pb4cwin_lit_poleB_n8 pb4cwin_lit_poleB_n8) true).
  { vm_compute. exact (pb4cwin_idR_bool true). }
  exact (pb4cwin_trans_bool _ _ _
    (pb4cwin_cong_LQ_bool (fun l => plq_eqb l pb4cwin_lit_poleB_n8) _ _ pb4cwin_poleBeq_n8)
    Hrefl).
Defined.

(* r-channel assembly: replace both pole arguments of planb4_rs by their
   literals and compute the residual assembly. *)
Lemma pb4cwin_abqAeq_n8 :
  zzId (planb4_abqA 8) (inject_Z pb4cwin_litA_n8).
Proof.
  set (asmA := fun pA pB : list Q =>
    Qred (planb4_ab_exp 8 * inject_Z (planb4_ab_L 8)
          * inject_Z (planb4_ab_sign 8)
          * zz_linform_r (planb4_g1_pq 8) pA pB (3 * 8)%nat)).
  assert (Heval :
    zzId (asmA pb4cwin_lit_poleA_n8 pb4cwin_lit_poleB_n8)
         (inject_Z pb4cwin_litA_n8)).
  { vm_compute. exact (pb4cwin_idR_Q (inject_Z pb4cwin_litA_n8)). }
  unfold planb4_abqA, planb4_rs.
  exact (pb4cwin_trans_Q _ _ _
    (pb4cwin_cong2_LQ_Q asmA _ _ _ _ pb4cwin_poleAeq_n8 pb4cwin_poleBeq_n8)
    Heval).
Defined.

Lemma pb4cwin_build_abqA_n8 :
  zzId (Qeq_bool (planb4_abqA 8) (inject_Z pb4cwin_litA_n8)) true.
Proof.
  assert (Hrefl :
    zzId (Qeq_bool (inject_Z pb4cwin_litA_n8) (inject_Z pb4cwin_litA_n8)) true).
  { vm_compute. exact (pb4cwin_idR_bool true). }
  exact (pb4cwin_trans_bool _ _ _
    (pb4cwin_cong_Q_bool (fun q => Qeq_bool q (inject_Z pb4cwin_litA_n8)) _ _ pb4cwin_abqAeq_n8)
    Hrefl).
Defined.

(* s-channel assembly: replace both pole arguments of planb4_ss by their
   literals and compute the residual assembly. *)
Lemma pb4cwin_abqBeq_n8 :
  zzId (planb4_abqB 8) (inject_Z pb4cwin_litB_n8).
Proof.
  set (asmB := fun pA pB : list Q =>
    Qred (planb4_ab_exp 8 * inject_Z (planb4_ab_L 8)
          * inject_Z (planb4_ab_sign 8)
          * zz_linform_s pA pB)).
  assert (Heval :
    zzId (asmB pb4cwin_lit_poleA_n8 pb4cwin_lit_poleB_n8)
         (inject_Z pb4cwin_litB_n8)).
  { vm_compute. exact (pb4cwin_idR_Q (inject_Z pb4cwin_litB_n8)). }
  unfold planb4_abqB, planb4_ss.
  exact (pb4cwin_trans_Q _ _ _
    (pb4cwin_cong2_LQ_Q asmB _ _ _ _ pb4cwin_poleAeq_n8 pb4cwin_poleBeq_n8)
    Heval).
Defined.

Lemma pb4cwin_build_abqB_n8 :
  zzId (Qeq_bool (planb4_abqB 8) (inject_Z pb4cwin_litB_n8)) true.
Proof.
  assert (Hrefl :
    zzId (Qeq_bool (inject_Z pb4cwin_litB_n8) (inject_Z pb4cwin_litB_n8)) true).
  { vm_compute. exact (pb4cwin_idR_bool true). }
  exact (pb4cwin_trans_bool _ _ _
    (pb4cwin_cong_Q_bool (fun q => Qeq_bool q (inject_Z pb4cwin_litB_n8)) _ _ pb4cwin_abqBeq_n8)
    Hrefl).
Defined.

(* A-channel principal part: per-window Qred certificates over the pole literal. *)
Definition pb4cwin_fA_n8 : nat -> Q :=
  fun jj => match jj with
           | O => 0%Q
           | S j => (nth (S j) pb4cwin_lit_poleA_n8 0%Q
                     * (((Z.opp (fst (gz_im_neg_frac (mkz 4 2) (S j)))) # 1)
                        / ((snd (gz_im_neg_frac (mkz 4 2) (S j))) # 1))%Q
                     / (Z.of_nat (S j) # 1)%Q)%Q
           end.

Definition pb4cwin_winA_n8_i0 : Q := (-2754342080819947646239090348654592#7)%Q.
Example pb4cwin_foldsegA_n8_i0 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n8 ((0 + t)%nat))
                   8%nat))
       pb4cwin_winA_n8_i0) true.
Proof. vm_compute. exact (pb4cwin_idR_bool true). Defined.

Definition pb4cwin_winA_n8_i1 : Q := (-20971679200767845604676000022528#33)%Q.
Example pb4cwin_foldsegA_n8_i1 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n8 ((8 + t)%nat))
                   8%nat))
       pb4cwin_winA_n8_i1) true.
Proof. vm_compute. exact (pb4cwin_idR_bool true). Defined.

Definition pb4cwin_winA_n8_i2 : Q := (7175137831986515544637876207616#270963)%Q.
Example pb4cwin_foldsegA_n8_i2 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n8 ((16 + t)%nat))
                   8%nat))
       pb4cwin_winA_n8_i2) true.
Proof. vm_compute. exact (pb4cwin_idR_bool true). Defined.

Definition pb4cwin_winA_n8_i3 : Q := (-21655384020221952#1)%Q.
Example pb4cwin_foldsegA_n8_i3 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n8 ((24 + t)%nat))
                   1%nat))
       pb4cwin_winA_n8_i3) true.
Proof. vm_compute. exact (pb4cwin_idR_bool true). Defined.

(* B-channel principal part: per-window Qred certificates over the pole literal. *)
Definition pb4cwin_fB_n8 : nat -> Q :=
  fun jj => match jj with
           | O => 0%Q
           | S j => (nth (S j) pb4cwin_lit_poleB_n8 0%Q
                     * (((Z.opp (fst (gz_im_neg_frac (mkz 6 2) (S j)))) # 1)
                        / ((snd (gz_im_neg_frac (mkz 6 2) (S j))) # 1))%Q
                     / (Z.of_nat (S j) # 1)%Q)%Q
           end.

Definition pb4cwin_winB_n8_i0 : Q := (-4608908629370933886133168450306048#21)%Q.
Example pb4cwin_foldsegB_n8_i0 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n8 ((0 + t)%nat))
                   8%nat))
       pb4cwin_winB_n8_i0) true.
Proof. vm_compute. exact (pb4cwin_idR_bool true). Defined.

Definition pb4cwin_winB_n8_i1 : Q := (1911527343352192478244883136512#33)%Q.
Example pb4cwin_foldsegB_n8_i1 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n8 ((8 + t)%nat))
                   8%nat))
       pb4cwin_winB_n8_i1) true.
Proof. vm_compute. exact (pb4cwin_idR_bool true). Defined.

Definition pb4cwin_winB_n8_i2 : Q := (-10120571672160604089320734720#90321)%Q.
Example pb4cwin_foldsegB_n8_i2 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n8 ((16 + t)%nat))
                   8%nat))
       pb4cwin_winB_n8_i2) true.
Proof. vm_compute. exact (pb4cwin_idR_bool true). Defined.

Definition pb4cwin_winB_n8_i3 : Q := (5286958989312#1)%Q.
Example pb4cwin_foldsegB_n8_i3 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n8 ((24 + t)%nat))
                   1%nat))
       pb4cwin_winB_n8_i3) true.
Proof. vm_compute. exact (pb4cwin_idR_bool true). Defined.

(* ===================================================================== *)
(* Assumption audit: one line per theorem of this module.                *)
(* ===================================================================== *)

Print Assumptions pb4cwin_segA_id_n8_i0.
Print Assumptions pb4cwin_segA_id_n8_i1.
Print Assumptions pb4cwin_segA_id_n8_i2.
Print Assumptions pb4cwin_segA_id_n8_i3.
Print Assumptions pb4cwin_segB_id_n8_i0.
Print Assumptions pb4cwin_segB_id_n8_i1.
Print Assumptions pb4cwin_segB_id_n8_i2.
Print Assumptions pb4cwin_segB_id_n8_i3.
Print Assumptions pb4cwin_remcertA_n8_i1.
Print Assumptions pb4cwin_remcertA_n8_i2.
Print Assumptions pb4cwin_remcertA_n8_i3.
Print Assumptions pb4cwin_poleAeq_n8.
Print Assumptions pb4cwin_build_poleA_n8.
Print Assumptions pb4cwin_remcertB_n8_i1.
Print Assumptions pb4cwin_remcertB_n8_i2.
Print Assumptions pb4cwin_remcertB_n8_i3.
Print Assumptions pb4cwin_poleBeq_n8.
Print Assumptions pb4cwin_build_poleB_n8.
Print Assumptions pb4cwin_abqAeq_n8.
Print Assumptions pb4cwin_build_abqA_n8.
Print Assumptions pb4cwin_abqBeq_n8.
Print Assumptions pb4cwin_build_abqB_n8.
Print Assumptions pb4cwin_foldsegA_n8_i0.
Print Assumptions pb4cwin_foldsegA_n8_i1.
Print Assumptions pb4cwin_foldsegA_n8_i2.
Print Assumptions pb4cwin_foldsegA_n8_i3.
Print Assumptions pb4cwin_foldsegB_n8_i0.
Print Assumptions pb4cwin_foldsegB_n8_i1.
Print Assumptions pb4cwin_foldsegB_n8_i2.
Print Assumptions pb4cwin_foldsegB_n8_i3.
