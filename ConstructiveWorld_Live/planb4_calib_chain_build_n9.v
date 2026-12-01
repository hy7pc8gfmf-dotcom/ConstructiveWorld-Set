(* ===================================================================== *)
(* Module   : planb4_calib_chain_build_n9                                *)
(* Mission.   Assemble the 28-entry poleA and poleB Laurent-series tails *)
(*   and the resulting rational-to-integer channel values abqA and abqB  *)
(*   at n = 9 from the four per-block certificates of                    *)
(*   planb4_calib_chain_step_n9 via the split law pb4cwin_laur_go_split, *)
(*   three 8-step remainder-state boundary certificates per channel, and *)
(*   one residual assembly computation per channel; derive boolean       *)
(*   plq_eqb and Qeq_bool equality certificates and per-window Qred      *)
(*   principal-sum certificates.                                         *)
(* Dependencies. zzm1_gauss (zzId, zzIdR, mkz, gz_im_neg_frac);          *)
(*   zzm2_qpoly (plq_eqb); zzm1b_linform_bridge (zz_sumf, zz_linform_r,  *)
(*   zz_linform_s); planb4_g1_laur_extract; planb4_g1_rs_channel;        *)
(*   planb4_g1_ab_def; planb4_calib_chain_glue_laur (pb4cwin_rem,        *)
(*   pb4cwin_laur_go_split); planb4_calib_chain_step_n9; Stdlib          *)
(*   QArith.QArith, QArith.Qcanon, ZArith.ZArith, List.                  *)
(* References. planb4_calib_chain_step_n9.v (block certificates);        *)
(*   planb4_calib_chain_glue_laur.v (split law); planb4_g1_ab_def.v and  *)
(*   planb4_g1_rs_channel.v (channel definitions).                       *)
(* Constructivity. All statements and helpers live strictly in Set on    *)
(*   the zzId carrier: zero Prop statements, zero Prop premises, zero    *)
(*   Prop components; generic identity constructors are used only inside *)
(*   concrete-carrier specializations on list Q, Q, and bool; every      *)
(*   definition and theorem closes transparently with Defined;           *)
(*   vm_compute is confined to concrete numeric pins; zero axioms, zero  *)
(*   admits, and every theorem is audited with Print Assumptions below.  *)
(* Build. rocq c -native-compiler no -q -Q <library root> ""             *)
(*   planb4_calib_chain_build_n9.v (Rocq 9.3.0).                         *)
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
Require Import planb4_calib_chain_step_n9.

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

(* Chain-tail literals: the full pole lists and target A/B integer values at n = 9. *)
Definition pb4cwin_lit_poleA_n9 : list Q :=
  [(-42168444724147139007577695871389663232#1)%Q; (131304295024613577063820791475213434880#1)%Q; (-384966506241111834107879268692472627200#1)%Q; (1061825607911792278634692767517769728000#1)%Q; (-2752559400089564881773525602863677440000#1)%Q; (6698357318613390824047216273496473600000#1)%Q; (-15281422796758849480940248056725504000000#1)%Q; (32632574131574540027483515110031360000000#1)%Q; (-65112018082663746478912883916800000000000#1)%Q; (121147020330271473832234540072960000000000#1)%Q; (-209700298371903046036191654707200000000000#1)%Q; (336796043894573743636724527923200000000000#1)%Q; (-500371789989507336572552347648000000000000#1)%Q; (685253351167208454110283038720000000000000#1)%Q; (-861539431002833513465302220800000000000000#1)%Q; (989702361508809957856772096000000000000000#1)%Q; (-1033040646021621630537564160000000000000000#1)%Q; (973277858968450160289382400000000000000000#1)%Q; (-821113624301998509654016000000000000000000#1)%Q; (614315361260321059635200000000000000000000#1)%Q; (-402662358438409299558400000000000000000000#1)%Q; (227689648853998370816000000000000000000000#1)%Q; (-108835264303401533440000000000000000000000#1)%Q; (42766928114509414400000000000000000000000#1)%Q; (-13266260624146432000000000000000000000000#1)%Q; (3046334403706880000000000000000000000000#1)%Q; (-460420494131200000000000000000000000000#1)%Q; (34359738368000000000000000000000000000#1)%Q].
Definition pb4cwin_lit_poleB_n9 : list Q :=
  [(-42168444724147139007577695871389663232#1)%Q; (131304295024613577063820791475213434880#1)%Q; (-384966506241111834107879268692472627200#1)%Q; (1061825607911792278634692767517769728000#1)%Q; (-2752559400089564881773525602863677440000#1)%Q; (6698357318613390824047216273496473600000#1)%Q; (-15281422796758849480940248056725504000000#1)%Q; (32632574131574540027483515110031360000000#1)%Q; (-65112018082663746478912883916800000000000#1)%Q; (121147020330271473832234540072960000000000#1)%Q; (-209700298371903046036191654707200000000000#1)%Q; (336796043894573743636724527923200000000000#1)%Q; (-500371789989507336572552347648000000000000#1)%Q; (685253351167208454110283038720000000000000#1)%Q; (-861539431002833513465302220800000000000000#1)%Q; (989702361508809957856772096000000000000000#1)%Q; (-1033040646021621630537564160000000000000000#1)%Q; (973277858968450160289382400000000000000000#1)%Q; (-821113624301998509654016000000000000000000#1)%Q; (614315361260321059635200000000000000000000#1)%Q; (-402662358438409299558400000000000000000000#1)%Q; (227689648853998370816000000000000000000000#1)%Q; (-108835264303401533440000000000000000000000#1)%Q; (42766928114509414400000000000000000000000#1)%Q; (-13266260624146432000000000000000000000000#1)%Q; (3046334403706880000000000000000000000000#1)%Q; (-460420494131200000000000000000000000000#1)%Q; (34359738368000000000000000000000000000#1)%Q].
Definition pb4cwin_litA_n9 : Z := (268291249986503741300139391472573324642484224)%Z.
Definition pb4cwin_litB_n9 : Z := (-85399757247310936434547446993881556250886400)%Z.

(* A-channel remainder-state certificates: each bridges one block boundary
   with a single 8-step pb4cwin_rem computation against the next block
   state literal. *)
Example pb4cwin_remcertA_n9_i1 :
  zzId (pb4cwin_rem (planb4_g1_denw 9)
              (hd 0%Q (planb4_g1_denw 9)) 8%nat
              (planb4_g1_shp 9))
       pb4cwin_state_n9_i1.
Proof. vm_compute. exact (pb4cwin_idR_LQ pb4cwin_state_n9_i1). Defined.

Example pb4cwin_remcertA_n9_i2 :
  zzId (pb4cwin_rem (planb4_g1_denw 9)
              (hd 0%Q (planb4_g1_denw 9)) 8%nat
              pb4cwin_state_n9_i1)
       pb4cwin_state_n9_i2.
Proof. vm_compute. exact (pb4cwin_idR_LQ pb4cwin_state_n9_i2). Defined.

Example pb4cwin_remcertA_n9_i3 :
  zzId (pb4cwin_rem (planb4_g1_denw 9)
              (hd 0%Q (planb4_g1_denw 9)) 8%nat
              pb4cwin_state_n9_i2)
       pb4cwin_state_n9_i3.
Proof. vm_compute. exact (pb4cwin_idR_LQ pb4cwin_state_n9_i3). Defined.

(* poleA channel: assemble the 28-entry pole list from the 4 block certificates. *)
Lemma pb4cwin_poleAeq_n9 :
  zzId (planb4_g1_poleA 9) pb4cwin_lit_poleA_n9.
Proof.
  set (den := planb4_g1_denw 9).
  set (d0 := hd 0%Q den).
  set (readout := fun l : list Q =>
    map (fun j => nth ((3 * 9 - j)%nat) l 0%Q) (seq 0 ((3 * 9 + 1)%nat))).
  assert (Htail23 :
    zzId (planb4_g1_laur_go den d0 12%nat pb4cwin_state_n9_i2)
         (pb4cwin_lit_segA_n9_i2 ++ pb4cwin_lit_segA_n9_i3)).
  { change 12%nat with (8 + 4)%nat.
    refine (pb4cwin_trans_LQ _ _ _
      (pb4cwin_laur_go_split 8%nat 4%nat den d0 pb4cwin_state_n9_i2)
      (pb4cwin_app_cong_LQ _ _ _ _
        pb4cwin_segA_n9_i2
        (pb4cwin_trans_LQ _ _ _
          (pb4cwin_cong_LQ_LQ (planb4_g1_laur_go den d0 4%nat) _ _ pb4cwin_remcertA_n9_i3)
          pb4cwin_segA_n9_i3))). }
  assert (Htail123 :
    zzId (planb4_g1_laur_go den d0 20%nat pb4cwin_state_n9_i1)
         (pb4cwin_lit_segA_n9_i1 ++ (pb4cwin_lit_segA_n9_i2 ++ pb4cwin_lit_segA_n9_i3))).
  { change 20%nat with (8 + 12)%nat.
    refine (pb4cwin_trans_LQ _ _ _
      (pb4cwin_laur_go_split 8%nat 12%nat den d0 pb4cwin_state_n9_i1)
      (pb4cwin_app_cong_LQ _ _ _ _
        pb4cwin_segA_n9_i1
        (pb4cwin_trans_LQ _ _ _
          (pb4cwin_cong_LQ_LQ (planb4_g1_laur_go den d0 12%nat) _ _ pb4cwin_remcertA_n9_i2)
          Htail23))). }
  assert (Hfull :
    zzId (planb4_g1_laur_go den d0 ((3 * 9 + 1)%nat) (planb4_g1_shp 9))
         (pb4cwin_lit_segA_n9_i0 ++ (pb4cwin_lit_segA_n9_i1 ++ (pb4cwin_lit_segA_n9_i2 ++ pb4cwin_lit_segA_n9_i3)))).
  { change ((3 * 9 + 1)%nat) with (8 + 20)%nat.
    refine (pb4cwin_trans_LQ _ _ _
      (pb4cwin_laur_go_split 8%nat 20%nat den d0 (planb4_g1_shp 9))
      (pb4cwin_app_cong_LQ _ _ _ _
        pb4cwin_segA_n9_i0
        (pb4cwin_trans_LQ _ _ _
          (pb4cwin_cong_LQ_LQ (planb4_g1_laur_go den d0 20%nat) _ _ pb4cwin_remcertA_n9_i1)
          Htail123))). }
  assert (Hread :
    zzId (readout (pb4cwin_lit_segA_n9_i0 ++ (pb4cwin_lit_segA_n9_i1 ++ (pb4cwin_lit_segA_n9_i2 ++ pb4cwin_lit_segA_n9_i3))))
         pb4cwin_lit_poleA_n9).
  { vm_compute. exact (pb4cwin_idR_LQ pb4cwin_lit_poleA_n9). }
  unfold planb4_g1_poleA, planb4_g1_laur.
  exact (pb4cwin_trans_LQ _ _ _
    (pb4cwin_cong_LQ_LQ readout _ _ Hfull)
    Hread).
Defined.

Lemma pb4cwin_build_poleA_n9 :
  zzId (plq_eqb (planb4_g1_poleA 9) pb4cwin_lit_poleA_n9) true.
Proof.
  assert (Hrefl : zzId (plq_eqb pb4cwin_lit_poleA_n9 pb4cwin_lit_poleA_n9) true).
  { vm_compute. exact (pb4cwin_idR_bool true). }
  exact (pb4cwin_trans_bool _ _ _
    (pb4cwin_cong_LQ_bool (fun l => plq_eqb l pb4cwin_lit_poleA_n9) _ _ pb4cwin_poleAeq_n9)
    Hrefl).
Defined.

(* B-channel remainder-state certificates: each bridges one block boundary
   with a single 8-step pb4cwin_rem computation against the next block
   state literal. *)
Example pb4cwin_remcertB_n9_i1 :
  zzId (pb4cwin_rem (planb4_g1_denw 9)
              (hd 0%Q (planb4_g1_denw 9)) 8%nat
              (planb4_g1_shm 9))
       pb4cwin_stateB_n9_i1.
Proof. vm_compute. exact (pb4cwin_idR_LQ pb4cwin_stateB_n9_i1). Defined.

Example pb4cwin_remcertB_n9_i2 :
  zzId (pb4cwin_rem (planb4_g1_denw 9)
              (hd 0%Q (planb4_g1_denw 9)) 8%nat
              pb4cwin_stateB_n9_i1)
       pb4cwin_stateB_n9_i2.
Proof. vm_compute. exact (pb4cwin_idR_LQ pb4cwin_stateB_n9_i2). Defined.

Example pb4cwin_remcertB_n9_i3 :
  zzId (pb4cwin_rem (planb4_g1_denw 9)
              (hd 0%Q (planb4_g1_denw 9)) 8%nat
              pb4cwin_stateB_n9_i2)
       pb4cwin_stateB_n9_i3.
Proof. vm_compute. exact (pb4cwin_idR_LQ pb4cwin_stateB_n9_i3). Defined.

(* poleB channel: assemble the 28-entry pole list from the 4 block certificates. *)
Lemma pb4cwin_poleBeq_n9 :
  zzId (planb4_g1_poleB 9) pb4cwin_lit_poleB_n9.
Proof.
  set (den := planb4_g1_denw 9).
  set (d0 := hd 0%Q den).
  set (readout := fun l : list Q =>
    map (fun j => nth ((3 * 9 - j)%nat) l 0%Q) (seq 0 ((3 * 9 + 1)%nat))).
  assert (Htail23 :
    zzId (planb4_g1_laur_go den d0 12%nat pb4cwin_stateB_n9_i2)
         (pb4cwin_lit_segB_n9_i2 ++ pb4cwin_lit_segB_n9_i3)).
  { change 12%nat with (8 + 4)%nat.
    refine (pb4cwin_trans_LQ _ _ _
      (pb4cwin_laur_go_split 8%nat 4%nat den d0 pb4cwin_stateB_n9_i2)
      (pb4cwin_app_cong_LQ _ _ _ _
        pb4cwin_segB_n9_i2
        (pb4cwin_trans_LQ _ _ _
          (pb4cwin_cong_LQ_LQ (planb4_g1_laur_go den d0 4%nat) _ _ pb4cwin_remcertB_n9_i3)
          pb4cwin_segB_n9_i3))). }
  assert (Htail123 :
    zzId (planb4_g1_laur_go den d0 20%nat pb4cwin_stateB_n9_i1)
         (pb4cwin_lit_segB_n9_i1 ++ (pb4cwin_lit_segB_n9_i2 ++ pb4cwin_lit_segB_n9_i3))).
  { change 20%nat with (8 + 12)%nat.
    refine (pb4cwin_trans_LQ _ _ _
      (pb4cwin_laur_go_split 8%nat 12%nat den d0 pb4cwin_stateB_n9_i1)
      (pb4cwin_app_cong_LQ _ _ _ _
        pb4cwin_segB_n9_i1
        (pb4cwin_trans_LQ _ _ _
          (pb4cwin_cong_LQ_LQ (planb4_g1_laur_go den d0 12%nat) _ _ pb4cwin_remcertB_n9_i2)
          Htail23))). }
  assert (Hfull :
    zzId (planb4_g1_laur_go den d0 ((3 * 9 + 1)%nat) (planb4_g1_shm 9))
         (pb4cwin_lit_segB_n9_i0 ++ (pb4cwin_lit_segB_n9_i1 ++ (pb4cwin_lit_segB_n9_i2 ++ pb4cwin_lit_segB_n9_i3)))).
  { change ((3 * 9 + 1)%nat) with (8 + 20)%nat.
    refine (pb4cwin_trans_LQ _ _ _
      (pb4cwin_laur_go_split 8%nat 20%nat den d0 (planb4_g1_shm 9))
      (pb4cwin_app_cong_LQ _ _ _ _
        pb4cwin_segB_n9_i0
        (pb4cwin_trans_LQ _ _ _
          (pb4cwin_cong_LQ_LQ (planb4_g1_laur_go den d0 20%nat) _ _ pb4cwin_remcertB_n9_i1)
          Htail123))). }
  assert (Hread :
    zzId (readout (pb4cwin_lit_segB_n9_i0 ++ (pb4cwin_lit_segB_n9_i1 ++ (pb4cwin_lit_segB_n9_i2 ++ pb4cwin_lit_segB_n9_i3))))
         pb4cwin_lit_poleB_n9).
  { vm_compute. exact (pb4cwin_idR_LQ pb4cwin_lit_poleB_n9). }
  unfold planb4_g1_poleB, planb4_g1_laur.
  exact (pb4cwin_trans_LQ _ _ _
    (pb4cwin_cong_LQ_LQ readout _ _ Hfull)
    Hread).
Defined.

Lemma pb4cwin_build_poleB_n9 :
  zzId (plq_eqb (planb4_g1_poleB 9) pb4cwin_lit_poleB_n9) true.
Proof.
  assert (Hrefl : zzId (plq_eqb pb4cwin_lit_poleB_n9 pb4cwin_lit_poleB_n9) true).
  { vm_compute. exact (pb4cwin_idR_bool true). }
  exact (pb4cwin_trans_bool _ _ _
    (pb4cwin_cong_LQ_bool (fun l => plq_eqb l pb4cwin_lit_poleB_n9) _ _ pb4cwin_poleBeq_n9)
    Hrefl).
Defined.

(* r-channel assembly: replace both pole arguments of planb4_rs by their
   literals and compute the residual assembly. *)
Lemma pb4cwin_abqAeq_n9 :
  zzId (planb4_abqA 9) (inject_Z pb4cwin_litA_n9).
Proof.
  set (asmA := fun pA pB : list Q =>
    Qred (planb4_ab_exp 9 * inject_Z (planb4_ab_L 9)
          * inject_Z (planb4_ab_sign 9)
          * zz_linform_r (planb4_g1_pq 9) pA pB (3 * 9)%nat)).
  assert (Heval :
    zzId (asmA pb4cwin_lit_poleA_n9 pb4cwin_lit_poleB_n9)
         (inject_Z pb4cwin_litA_n9)).
  { vm_compute. exact (pb4cwin_idR_Q (inject_Z pb4cwin_litA_n9)). }
  unfold planb4_abqA, planb4_rs.
  exact (pb4cwin_trans_Q _ _ _
    (pb4cwin_cong2_LQ_Q asmA _ _ _ _ pb4cwin_poleAeq_n9 pb4cwin_poleBeq_n9)
    Heval).
Defined.

Lemma pb4cwin_build_abqA_n9 :
  zzId (Qeq_bool (planb4_abqA 9) (inject_Z pb4cwin_litA_n9)) true.
Proof.
  assert (Hrefl :
    zzId (Qeq_bool (inject_Z pb4cwin_litA_n9) (inject_Z pb4cwin_litA_n9)) true).
  { vm_compute. exact (pb4cwin_idR_bool true). }
  exact (pb4cwin_trans_bool _ _ _
    (pb4cwin_cong_Q_bool (fun q => Qeq_bool q (inject_Z pb4cwin_litA_n9)) _ _ pb4cwin_abqAeq_n9)
    Hrefl).
Defined.

(* s-channel assembly: replace both pole arguments of planb4_ss by their
   literals and compute the residual assembly. *)
Lemma pb4cwin_abqBeq_n9 :
  zzId (planb4_abqB 9) (inject_Z pb4cwin_litB_n9).
Proof.
  set (asmB := fun pA pB : list Q =>
    Qred (planb4_ab_exp 9 * inject_Z (planb4_ab_L 9)
          * inject_Z (planb4_ab_sign 9)
          * zz_linform_s pA pB)).
  assert (Heval :
    zzId (asmB pb4cwin_lit_poleA_n9 pb4cwin_lit_poleB_n9)
         (inject_Z pb4cwin_litB_n9)).
  { vm_compute. exact (pb4cwin_idR_Q (inject_Z pb4cwin_litB_n9)). }
  unfold planb4_abqB, planb4_ss.
  exact (pb4cwin_trans_Q _ _ _
    (pb4cwin_cong2_LQ_Q asmB _ _ _ _ pb4cwin_poleAeq_n9 pb4cwin_poleBeq_n9)
    Heval).
Defined.

Lemma pb4cwin_build_abqB_n9 :
  zzId (Qeq_bool (planb4_abqB 9) (inject_Z pb4cwin_litB_n9)) true.
Proof.
  assert (Hrefl :
    zzId (Qeq_bool (inject_Z pb4cwin_litB_n9) (inject_Z pb4cwin_litB_n9)) true).
  { vm_compute. exact (pb4cwin_idR_bool true). }
  exact (pb4cwin_trans_bool _ _ _
    (pb4cwin_cong_Q_bool (fun q => Qeq_bool q (inject_Z pb4cwin_litB_n9)) _ _ pb4cwin_abqBeq_n9)
    Hrefl).
Defined.

(* A-channel principal part: per-window Qred certificates over the pole literal. *)
Definition pb4cwin_fA_n9 : nat -> Q :=
  fun jj => match jj with
           | O => 0%Q
           | S j => (nth (S j) pb4cwin_lit_poleA_n9 0%Q
                     * (((Z.opp (fst (gz_im_neg_frac (mkz 4 2) (S j)))) # 1)
                        / ((snd (gz_im_neg_frac (mkz 4 2) (S j))) # 1))%Q
                     / (Z.of_nat (S j) # 1)%Q)%Q
           end.

Definition pb4cwin_winA_n9_i0 : Q := (283381231825846211889907818984439283712#35)%Q.
Example pb4cwin_foldsegA_n9_i0 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n9 ((0 + t)%nat))
                   8%nat))
       pb4cwin_winA_n9_i0) true.
Proof. vm_compute. exact (pb4cwin_idR_bool true). Defined.

Definition pb4cwin_winA_n9_i1 : Q := (727077774154153602987079648045787250688#45045)%Q.
Example pb4cwin_foldsegA_n9_i1 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n9 ((8 + t)%nat))
                   8%nat))
       pb4cwin_winA_n9_i1) true.
Proof. vm_compute. exact (pb4cwin_idR_bool true). Defined.

Definition pb4cwin_winA_n9_i2 : Q := (-21146511277909637234762105768378368#11385)%Q.
Example pb4cwin_foldsegA_n9_i2 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n9 ((16 + t)%nat))
                   8%nat))
       pb4cwin_winA_n9_i2) true.
Proof. vm_compute. exact (pb4cwin_idR_bool true). Defined.

Definition pb4cwin_winA_n9_i3 : Q := (1126507534808984675845931008#8775)%Q.
Example pb4cwin_foldsegA_n9_i3 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n9 ((24 + t)%nat))
                   4%nat))
       pb4cwin_winA_n9_i3) true.
Proof. vm_compute. exact (pb4cwin_idR_bool true). Defined.

(* B-channel principal part: per-window Qred certificates over the pole literal. *)
Definition pb4cwin_fB_n9 : nat -> Q :=
  fun jj => match jj with
           | O => 0%Q
           | S j => (nth (S j) pb4cwin_lit_poleB_n9 0%Q
                     * (((Z.opp (fst (gz_im_neg_frac (mkz 6 2) (S j)))) # 1)
                        / ((snd (gz_im_neg_frac (mkz 6 2) (S j))) # 1))%Q
                     / (Z.of_nat (S j) # 1)%Q)%Q
           end.

Definition pb4cwin_winB_n9_i0 : Q := (474535113179554865944373285138997444608#105)%Q.
Example pb4cwin_foldsegB_n9_i0 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n9 ((0 + t)%nat))
                   8%nat))
       pb4cwin_winB_n9_i0) true.
Proof. vm_compute. exact (pb4cwin_idR_bool true). Defined.

Definition pb4cwin_winB_n9_i1 : Q := (-67764767272146151100598314521354829824#45045)%Q.
Example pb4cwin_foldsegB_n9_i1 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n9 ((8 + t)%nat))
                   8%nat))
       pb4cwin_winB_n9_i1) true.
Proof. vm_compute. exact (pb4cwin_idR_bool true). Defined.

Definition pb4cwin_winB_n9_i2 : Q := (30385452973679959013403693940736#3795)%Q.
Example pb4cwin_foldsegB_n9_i2 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n9 ((16 + t)%nat))
                   8%nat))
       pb4cwin_winB_n9_i2) true.
Proof. vm_compute. exact (pb4cwin_idR_bool true). Defined.

Definition pb4cwin_winB_n9_i3 : Q := (-276901048283056052371456#8775)%Q.
Example pb4cwin_foldsegB_n9_i3 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n9 ((24 + t)%nat))
                   4%nat))
       pb4cwin_winB_n9_i3) true.
Proof. vm_compute. exact (pb4cwin_idR_bool true). Defined.

(* ===================================================================== *)
(* Assumption audit: one line per theorem of this module.                *)
(* ===================================================================== *)

Print Assumptions pb4cwin_remcertA_n9_i1.
Print Assumptions pb4cwin_remcertA_n9_i2.
Print Assumptions pb4cwin_remcertA_n9_i3.
Print Assumptions pb4cwin_poleAeq_n9.
Print Assumptions pb4cwin_build_poleA_n9.
Print Assumptions pb4cwin_remcertB_n9_i1.
Print Assumptions pb4cwin_remcertB_n9_i2.
Print Assumptions pb4cwin_remcertB_n9_i3.
Print Assumptions pb4cwin_poleBeq_n9.
Print Assumptions pb4cwin_build_poleB_n9.
Print Assumptions pb4cwin_abqAeq_n9.
Print Assumptions pb4cwin_build_abqA_n9.
Print Assumptions pb4cwin_abqBeq_n9.
Print Assumptions pb4cwin_build_abqB_n9.
Print Assumptions pb4cwin_foldsegA_n9_i0.
Print Assumptions pb4cwin_foldsegA_n9_i1.
Print Assumptions pb4cwin_foldsegA_n9_i2.
Print Assumptions pb4cwin_foldsegA_n9_i3.
Print Assumptions pb4cwin_foldsegB_n9_i0.
Print Assumptions pb4cwin_foldsegB_n9_i1.
Print Assumptions pb4cwin_foldsegB_n9_i2.
Print Assumptions pb4cwin_foldsegB_n9_i3.
