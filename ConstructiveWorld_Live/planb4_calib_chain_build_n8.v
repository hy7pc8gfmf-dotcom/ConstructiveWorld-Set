(* ========================================================================= *)
(* Module   : planb4_calib_chain_build_n8                                    *)
(* Mission. Assemble the Laurent pole lists (poleA, poleB) and the           *)
(*   canonicalized rational values (planb4_abqA 8, planb4_abqB 8) at n = 8   *)
(*   from the four block certificates of planb4_calib_chain_step_n8 via      *)
(*   pb4cwin_laur_go_split, remainder-state transition certificates, and     *)
(*   per-window canonicalized principal-part partial sums.                   *)
(* Dependencies. zzm1_gauss; zzm2_qpoly; zzm1b_linform_bridge;               *)
(*   planb4_g1_laur_extract; planb4_g1_rs_channel; planb4_g1_ab_def;         *)
(*   planb4_calib_chain_glue_qred; planb4_calib_chain_glue_laur;             *)
(*   planb4_calib_chain_step_n8; Stdlib QArith, Qcanon, ZArith, List.        *)
(* References. ZZ2020 Lemma 1 and Prop 1; planb4_g1_ab_def;                  *)
(*   planb4_g1_rs_channel; planb3_g1_calib frozen calibration tables.        *)
(* Constructivity. All conclusions live in Set; proofs are constructive,     *)
(*   transparent, and complete, ending Defined, assumption-free, with no     *)
(*   classical extensions.                                                   *)
(* Build. rocq c -native-compiler no -q -Q ConstructiveWorld_Live ""         *)
(*   planb4_calib_chain_build_n8.v                                           *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qcanon ZArith.ZArith List.
Import ListNotations.
Require Import zzm1_gauss.
Require Import zzm2_qpoly.
Require Import zzm1b_linform_bridge.
Require Import planb4_g1_laur_extract.
Require Import planb4_g1_rs_channel.
Require Import planb4_g1_ab_def.
Require Import planb4_calib_chain_glue_qred.
Require Import planb4_calib_chain_glue_laur.
Require Import planb4_calib_chain_step_n8.

Open Scope Q_scope.

(* ========================================================================= *)
(* Section 0. Set-level zzId combinators and Qred list-equality reflection   *)
(* ========================================================================= *)

Definition pb4cwin_zzId_trans {A : Set} {x y z : A}
  (p : zzId x y) (q : zzId y z) : zzId x z :=
  match q in zzId _ z' return zzId x z' with
  | zzIdR => p
  end.

Definition pb4cwin_zzId_cong {A B : Set} (f : A -> B) {x y : A}
  (p : zzId x y) : zzId (f x) (f y) :=
  match p in zzId _ y' return zzId (f x) (f y') with
  | zzIdR => zzIdR
  end.

Definition pb4cwin_zzId_cong2 {A B C : Set} (f : A -> B -> C)
  {x1 y1 : A} {x2 y2 : B} (p1 : zzId x1 y1) (p2 : zzId x2 y2)
  : zzId (f x1 x2) (f y1 y2) :=
  match p1 in zzId _ y1' return zzId (f x1 x2) (f y1' y2) with
  | zzIdR =>
      match p2 in zzId _ y2' return zzId (f x1 x2) (f x1 y2') with
      | zzIdR => zzIdR
      end
  end.

(* Every coefficient emitted by planb4_g1_laur_go is already Qred-canonical. *)
Lemma pb4cwin_laur_go_qred :
  forall (den : list Q) (d0 : Q) (k : nat) (rem : list Q),
    zzId (map Qred (planb4_g1_laur_go den d0 k rem))
         (planb4_g1_laur_go den d0 k rem).
Proof.
  intros den d0 k.
  induction k as [| k' IH]; intros rem; cbn [planb4_g1_laur_go map].
  - exact zzIdR.
  - exact (pb4cwin_zzId_cong2 (@cons Q)
             (pb4cwin_qred_canon_eq
                (Qred (hd 0%Q rem / d0))
                (hd 0%Q rem / d0)
                (pb4cwin_qred_correct_b (hd 0%Q rem / d0)))
             (IH (planb4_g1_laur_sub (Qred (hd 0%Q rem / d0))
                    (tl rem) (tl den)))).
Defined.

(* Pointwise boolean equality on Qred-canonical lists lifts to zzId equality. *)
Lemma pb4cwin_plq_qred_zzId :
  forall l t : list Q,
    zzId (map Qred l) l ->
    zzId (map Qred t) t ->
    zzId (plq_eqb l t) true ->
    zzId l t.
Proof.
  intros l t Hl Ht Hplq.
  apply zzId_from_eq.
  assert (Hl0 : map Qred l = l).
  { exact (match Hl in zzId _ u return map Qred l = u with
           | zzIdR => eq_refl
           end). }
  assert (Ht0 : map Qred t = t).
  { exact (match Ht in zzId _ u return map Qred t = u with
           | zzIdR => eq_refl
           end). }
  assert (Hp0 : plq_eqb l t = true).
  { exact (match Hplq in zzId _ b return plq_eqb l t = b with
           | zzIdR => eq_refl
           end). }
  clear Hl Ht Hplq.
  revert t Hl0 Ht0 Hp0.
  induction l as [| x l' IH]; intros [| y t'] Hl0 Ht0 Hp0;
    cbn [plq_eqb map] in *.
  - reflexivity.
  - discriminate Hp0.
  - discriminate Hp0.
  - destruct (Qeq_bool x y) eqn:Hxy; [| discriminate Hp0].
    injection Hl0 as Hx Hl'.
    injection Ht0 as Hy Ht'.
    f_equal.
    + rewrite <- Hx, <- Hy.
      exact (Qred_complete x y (Qeq_bool_eq x y Hxy)).
    + exact (IH t' Hl' Ht' Hp0).
Defined.

(* ========================================================================= *)
(* Section 1. Chain-tail literals for n = 8                                  *)
(* ========================================================================= *)

Definition pb4cwin_lit_poleA_n8 : list Q :=
  [(2046283012133312604327022962933760#1)%Q; (-6363800697698561499548941643939840#1)%Q; (18494512380903943930656534927769600#1)%Q; (-50172986806077662072864688308224000#1)%Q; (126889871978094446006994374492160000#1)%Q; (-298701524927294022027896160256000000#1)%Q; (653291957630005266384473292800000000#1)%Q; (-1324676358764277504717461913600000000#1)%Q; (2484084651755841477010259968000000000#1)%Q; (-4295591585019756914021498880000000000#1)%Q; (6826830968087243310864793600000000000#1)%Q; (-9932276831277622316184371200000000000#1)%Q; (13167665655405618825003008000000000000#1)%Q; (-15820874870062525102161920000000000000#1)%Q; (17115419708533529955532800000000000000#1)%Q; (-16541228267448534302720000000000000000#1)%Q; (14144597671621888573440000000000000000#1)%Q; (-10573974375597971865600000000000000000#1)%Q; (6805215076652417024000000000000000000#1)%Q; (-3694969964000706560000000000000000000#1)%Q; (1646150369148928000000000000000000000#1)%Q; (-577885702193152000000000000000000000#1)%Q; (149915833466880000000000000000000000#1)%Q; (-25555055411200000000000000000000000#1)%Q; (2147483648000000000000000000000000#1)%Q].

Definition pb4cwin_lit_poleB_n8 : list Q :=
  [(2046283012133312604327022962933760#1)%Q; (-6363800697698561499548941643939840#1)%Q; (18494512380903943930656534927769600#1)%Q; (-50172986806077662072864688308224000#1)%Q; (126889871978094446006994374492160000#1)%Q; (-298701524927294022027896160256000000#1)%Q; (653291957630005266384473292800000000#1)%Q; (-1324676358764277504717461913600000000#1)%Q; (2484084651755841477010259968000000000#1)%Q; (-4295591585019756914021498880000000000#1)%Q; (6826830968087243310864793600000000000#1)%Q; (-9932276831277622316184371200000000000#1)%Q; (13167665655405618825003008000000000000#1)%Q; (-15820874870062525102161920000000000000#1)%Q; (17115419708533529955532800000000000000#1)%Q; (-16541228267448534302720000000000000000#1)%Q; (14144597671621888573440000000000000000#1)%Q; (-10573974375597971865600000000000000000#1)%Q; (6805215076652417024000000000000000000#1)%Q; (-3694969964000706560000000000000000000#1)%Q; (1646150369148928000000000000000000000#1)%Q; (-577885702193152000000000000000000000#1)%Q; (149915833466880000000000000000000000#1)%Q; (-25555055411200000000000000000000000#1)%Q; (2147483648000000000000000000000000#1)%Q].

Definition pb4cwin_litA_n8 : Z := (68100481825849942917038479960850196070400)%Z.
Definition pb4cwin_litB_n8 : Z := (-21677056619047600469847519849617811672000)%Z.

(* ========================================================================= *)
(* Section 2. Channel A remainder transitions and poleA assembly             *)
(* ========================================================================= *)

(* Remainder-state certificates bridge consecutive block boundaries via
   eight-step pb4cwin_rem evaluations. *)
Example pb4cwin_remcertA_n8_i1 :
  zzId (pb4cwin_rem (planb4_g1_denw 8)
              (hd 0%Q (planb4_g1_denw 8)) 8%nat
              (planb4_g1_shp 8))
       pb4cwin_state_n8_i1.
Proof. vm_compute. exact zzIdR. Defined.

Example pb4cwin_remcertA_n8_i2 :
  zzId (pb4cwin_rem (planb4_g1_denw 8)
              (hd 0%Q (planb4_g1_denw 8)) 8%nat
              pb4cwin_state_n8_i1)
       pb4cwin_state_n8_i2.
Proof. vm_compute. exact zzIdR. Defined.

Example pb4cwin_remcertA_n8_i3 :
  zzId (pb4cwin_rem (planb4_g1_denw 8)
              (hd 0%Q (planb4_g1_denw 8)) 8%nat
              pb4cwin_state_n8_i2)
       pb4cwin_state_n8_i3.
Proof. vm_compute. exact zzIdR. Defined.

(* Assemble poleA at n = 8 from the four block certificates of step_n8. *)
Lemma pb4cwin_poleAeq_n8 :
  zzId (planb4_g1_poleA 8) pb4cwin_lit_poleA_n8.
Proof.
  unfold planb4_g1_poleA, planb4_g1_laur.
  set (den := planb4_g1_denw 8).
  set (d0 := hd 0%Q den).
  set (s0 := planb4_g1_shp 8).
  assert (Hlit0 : zzId (map Qred pb4cwin_lit_segA_n8_i0) pb4cwin_lit_segA_n8_i0).
  { vm_compute. exact zzIdR. }
  assert (Hlit1 : zzId (map Qred pb4cwin_lit_segA_n8_i1) pb4cwin_lit_segA_n8_i1).
  { vm_compute. exact zzIdR. }
  assert (Hlit2 : zzId (map Qred pb4cwin_lit_segA_n8_i2) pb4cwin_lit_segA_n8_i2).
  { vm_compute. exact zzIdR. }
  assert (Hlit3 : zzId (map Qred pb4cwin_lit_segA_n8_i3) pb4cwin_lit_segA_n8_i3).
  { vm_compute. exact zzIdR. }
  set (Hseg0 := pb4cwin_plq_qred_zzId
                  (planb4_g1_laur_go den d0 8%nat s0)
                  pb4cwin_lit_segA_n8_i0
                  (pb4cwin_laur_go_qred den d0 8%nat s0)
                  Hlit0 pb4cwin_segA_n8_i0).
  set (Hseg1 := pb4cwin_plq_qred_zzId
                  (planb4_g1_laur_go den d0 8%nat pb4cwin_state_n8_i1)
                  pb4cwin_lit_segA_n8_i1
                  (pb4cwin_laur_go_qred den d0 8%nat pb4cwin_state_n8_i1)
                  Hlit1 pb4cwin_segA_n8_i1).
  set (Hseg2 := pb4cwin_plq_qred_zzId
                  (planb4_g1_laur_go den d0 8%nat pb4cwin_state_n8_i2)
                  pb4cwin_lit_segA_n8_i2
                  (pb4cwin_laur_go_qred den d0 8%nat pb4cwin_state_n8_i2)
                  Hlit2 pb4cwin_segA_n8_i2).
  set (Hseg3 := pb4cwin_plq_qred_zzId
                  (planb4_g1_laur_go den d0 1%nat pb4cwin_state_n8_i3)
                  pb4cwin_lit_segA_n8_i3
                  (pb4cwin_laur_go_qred den d0 1%nat pb4cwin_state_n8_i3)
                  Hlit3 pb4cwin_segA_n8_i3).
  set (Htail3 := pb4cwin_zzId_trans
                   (pb4cwin_zzId_cong (planb4_g1_laur_go den d0 1%nat)
                      pb4cwin_remcertA_n8_i3)
                   Hseg3).
  set (Htail2_s2 := pb4cwin_zzId_trans
                      (pb4cwin_laur_go_split 8%nat 1%nat den d0 pb4cwin_state_n8_i2)
                      (pb4cwin_zzId_cong2 (@app Q) Hseg2 Htail3)).
  set (Htail2 := pb4cwin_zzId_trans
                   (pb4cwin_zzId_cong (planb4_g1_laur_go den d0 9%nat)
                      pb4cwin_remcertA_n8_i2)
                   Htail2_s2).
  set (Htail1_s1 := pb4cwin_zzId_trans
                      (pb4cwin_laur_go_split 8%nat 9%nat den d0 pb4cwin_state_n8_i1)
                      (pb4cwin_zzId_cong2 (@app Q) Hseg1 Htail2)).
  set (Htail1 := pb4cwin_zzId_trans
                   (pb4cwin_zzId_cong (planb4_g1_laur_go den d0 17%nat)
                      pb4cwin_remcertA_n8_i1)
                   Htail1_s1).
  set (Hall := pb4cwin_zzId_trans
                 (pb4cwin_laur_go_split 8%nat 17%nat den d0 s0)
                 (pb4cwin_zzId_cong2 (@app Q) Hseg0 Htail1)).
  eapply pb4cwin_zzId_trans.
  - exact (pb4cwin_zzId_cong
             (fun L => map (fun j => nth ((3 * 8 - j)%nat) L 0%Q)
                         (seq 0 ((3 * 8 + 1)%nat)))
             Hall).
  - vm_compute. exact zzIdR.
Defined.

Lemma pb4cwin_build_poleA_n8 :
  zzId (plq_eqb (planb4_g1_poleA 8) pb4cwin_lit_poleA_n8) true.
Proof.
  eapply pb4cwin_zzId_trans.
  - exact (pb4cwin_zzId_cong
             (fun L => plq_eqb L pb4cwin_lit_poleA_n8)
             pb4cwin_poleAeq_n8).
  - vm_compute. exact zzIdR.
Defined.

(* ========================================================================= *)
(* Section 3. Channel B remainder transitions and poleB assembly             *)
(* ========================================================================= *)

Example pb4cwin_remcertB_n8_i1 :
  zzId (pb4cwin_rem (planb4_g1_denw 8)
              (hd 0%Q (planb4_g1_denw 8)) 8%nat
              (planb4_g1_shm 8))
       pb4cwin_stateB_n8_i1.
Proof. vm_compute. exact zzIdR. Defined.

Example pb4cwin_remcertB_n8_i2 :
  zzId (pb4cwin_rem (planb4_g1_denw 8)
              (hd 0%Q (planb4_g1_denw 8)) 8%nat
              pb4cwin_stateB_n8_i1)
       pb4cwin_stateB_n8_i2.
Proof. vm_compute. exact zzIdR. Defined.

Example pb4cwin_remcertB_n8_i3 :
  zzId (pb4cwin_rem (planb4_g1_denw 8)
              (hd 0%Q (planb4_g1_denw 8)) 8%nat
              pb4cwin_stateB_n8_i2)
       pb4cwin_stateB_n8_i3.
Proof. vm_compute. exact zzIdR. Defined.

(* Assemble poleB at n = 8 from the four block certificates of step_n8. *)
Lemma pb4cwin_poleBeq_n8 :
  zzId (planb4_g1_poleB 8) pb4cwin_lit_poleB_n8.
Proof.
  unfold planb4_g1_poleB, planb4_g1_laur.
  set (den := planb4_g1_denw 8).
  set (d0 := hd 0%Q den).
  set (s0 := planb4_g1_shm 8).
  assert (Hlit0 : zzId (map Qred pb4cwin_lit_segB_n8_i0) pb4cwin_lit_segB_n8_i0).
  { vm_compute. exact zzIdR. }
  assert (Hlit1 : zzId (map Qred pb4cwin_lit_segB_n8_i1) pb4cwin_lit_segB_n8_i1).
  { vm_compute. exact zzIdR. }
  assert (Hlit2 : zzId (map Qred pb4cwin_lit_segB_n8_i2) pb4cwin_lit_segB_n8_i2).
  { vm_compute. exact zzIdR. }
  assert (Hlit3 : zzId (map Qred pb4cwin_lit_segB_n8_i3) pb4cwin_lit_segB_n8_i3).
  { vm_compute. exact zzIdR. }
  set (Hseg0 := pb4cwin_plq_qred_zzId
                  (planb4_g1_laur_go den d0 8%nat s0)
                  pb4cwin_lit_segB_n8_i0
                  (pb4cwin_laur_go_qred den d0 8%nat s0)
                  Hlit0 pb4cwin_segB_n8_i0).
  set (Hseg1 := pb4cwin_plq_qred_zzId
                  (planb4_g1_laur_go den d0 8%nat pb4cwin_stateB_n8_i1)
                  pb4cwin_lit_segB_n8_i1
                  (pb4cwin_laur_go_qred den d0 8%nat pb4cwin_stateB_n8_i1)
                  Hlit1 pb4cwin_segB_n8_i1).
  set (Hseg2 := pb4cwin_plq_qred_zzId
                  (planb4_g1_laur_go den d0 8%nat pb4cwin_stateB_n8_i2)
                  pb4cwin_lit_segB_n8_i2
                  (pb4cwin_laur_go_qred den d0 8%nat pb4cwin_stateB_n8_i2)
                  Hlit2 pb4cwin_segB_n8_i2).
  set (Hseg3 := pb4cwin_plq_qred_zzId
                  (planb4_g1_laur_go den d0 1%nat pb4cwin_stateB_n8_i3)
                  pb4cwin_lit_segB_n8_i3
                  (pb4cwin_laur_go_qred den d0 1%nat pb4cwin_stateB_n8_i3)
                  Hlit3 pb4cwin_segB_n8_i3).
  set (Htail3 := pb4cwin_zzId_trans
                   (pb4cwin_zzId_cong (planb4_g1_laur_go den d0 1%nat)
                      pb4cwin_remcertB_n8_i3)
                   Hseg3).
  set (Htail2_s2 := pb4cwin_zzId_trans
                      (pb4cwin_laur_go_split 8%nat 1%nat den d0 pb4cwin_stateB_n8_i2)
                      (pb4cwin_zzId_cong2 (@app Q) Hseg2 Htail3)).
  set (Htail2 := pb4cwin_zzId_trans
                   (pb4cwin_zzId_cong (planb4_g1_laur_go den d0 9%nat)
                      pb4cwin_remcertB_n8_i2)
                   Htail2_s2).
  set (Htail1_s1 := pb4cwin_zzId_trans
                      (pb4cwin_laur_go_split 8%nat 9%nat den d0 pb4cwin_stateB_n8_i1)
                      (pb4cwin_zzId_cong2 (@app Q) Hseg1 Htail2)).
  set (Htail1 := pb4cwin_zzId_trans
                   (pb4cwin_zzId_cong (planb4_g1_laur_go den d0 17%nat)
                      pb4cwin_remcertB_n8_i1)
                   Htail1_s1).
  set (Hall := pb4cwin_zzId_trans
                 (pb4cwin_laur_go_split 8%nat 17%nat den d0 s0)
                 (pb4cwin_zzId_cong2 (@app Q) Hseg0 Htail1)).
  eapply pb4cwin_zzId_trans.
  - exact (pb4cwin_zzId_cong
             (fun L => map (fun j => nth ((3 * 8 - j)%nat) L 0%Q)
                         (seq 0 ((3 * 8 + 1)%nat)))
             Hall).
  - vm_compute. exact zzIdR.
Defined.

Lemma pb4cwin_build_poleB_n8 :
  zzId (plq_eqb (planb4_g1_poleB 8) pb4cwin_lit_poleB_n8) true.
Proof.
  eapply pb4cwin_zzId_trans.
  - exact (pb4cwin_zzId_cong
             (fun L => plq_eqb L pb4cwin_lit_poleB_n8)
             pb4cwin_poleBeq_n8).
  - vm_compute. exact zzIdR.
Defined.

(* ========================================================================= *)
(* Section 4. Assembled abqA and abqB channel certificates for n = 8         *)
(* ========================================================================= *)

Lemma pb4cwin_abqAeq_n8 :
  zzId (planb4_abqA 8) (inject_Z pb4cwin_litA_n8).
Proof.
  unfold planb4_abqA, planb4_rs.
  eapply pb4cwin_zzId_trans.
  - exact (pb4cwin_zzId_cong2
             (fun pA pB =>
                Qred (planb4_ab_exp 8 * inject_Z (planb4_ab_L 8)
                      * inject_Z (planb4_ab_sign 8)
                      * zz_linform_r (planb4_g1_pq 8) pA pB (3 * 8)%nat))
             pb4cwin_poleAeq_n8 pb4cwin_poleBeq_n8).
  - vm_compute. exact zzIdR.
Defined.

Lemma pb4cwin_build_abqA_n8 :
  zzId (Qeq_bool (planb4_abqA 8) (inject_Z pb4cwin_litA_n8)) true.
Proof.
  eapply pb4cwin_zzId_trans.
  - exact (pb4cwin_zzId_cong
             (fun q => Qeq_bool q (inject_Z pb4cwin_litA_n8))
             pb4cwin_abqAeq_n8).
  - vm_compute. exact zzIdR.
Defined.

Lemma pb4cwin_abqBeq_n8 :
  zzId (planb4_abqB 8) (inject_Z pb4cwin_litB_n8).
Proof.
  unfold planb4_abqB, planb4_ss.
  eapply pb4cwin_zzId_trans.
  - exact (pb4cwin_zzId_cong2
             (fun pA pB =>
                Qred (planb4_ab_exp 8 * inject_Z (planb4_ab_L 8)
                      * inject_Z (planb4_ab_sign 8)
                      * zz_linform_s pA pB))
             pb4cwin_poleAeq_n8 pb4cwin_poleBeq_n8).
  - vm_compute. exact zzIdR.
Defined.

Lemma pb4cwin_build_abqB_n8 :
  zzId (Qeq_bool (planb4_abqB 8) (inject_Z pb4cwin_litB_n8)) true.
Proof.
  eapply pb4cwin_zzId_trans.
  - exact (pb4cwin_zzId_cong
             (fun q => Qeq_bool q (inject_Z pb4cwin_litB_n8))
             pb4cwin_abqBeq_n8).
  - vm_compute. exact zzIdR.
Defined.

(* ========================================================================= *)
(* Section 5. Per-window canonicalized principal-part sums for n = 8         *)
(* ========================================================================= *)

(* Channel A principal-part summand over the literal pole list. *)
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
Proof. vm_compute. exact zzIdR. Defined.

Definition pb4cwin_winA_n8_i1 : Q := (-20971679200767845604676000022528#33)%Q.
Example pb4cwin_foldsegA_n8_i1 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n8 ((8 + t)%nat))
                   8%nat))
       pb4cwin_winA_n8_i1) true.
Proof. vm_compute. exact zzIdR. Defined.

Definition pb4cwin_winA_n8_i2 : Q := (7175137831986515544637876207616#270963)%Q.
Example pb4cwin_foldsegA_n8_i2 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n8 ((16 + t)%nat))
                   8%nat))
       pb4cwin_winA_n8_i2) true.
Proof. vm_compute. exact zzIdR. Defined.

Definition pb4cwin_winA_n8_i3 : Q := (-21655384020221952#1)%Q.
Example pb4cwin_foldsegA_n8_i3 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fA_n8 ((24 + t)%nat))
                   1%nat))
       pb4cwin_winA_n8_i3) true.
Proof. vm_compute. exact zzIdR. Defined.

(* Channel B principal-part summand over the literal pole list. *)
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
Proof. vm_compute. exact zzIdR. Defined.

Definition pb4cwin_winB_n8_i1 : Q := (1911527343352192478244883136512#33)%Q.
Example pb4cwin_foldsegB_n8_i1 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n8 ((8 + t)%nat))
                   8%nat))
       pb4cwin_winB_n8_i1) true.
Proof. vm_compute. exact zzIdR. Defined.

Definition pb4cwin_winB_n8_i2 : Q := (-10120571672160604089320734720#90321)%Q.
Example pb4cwin_foldsegB_n8_i2 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n8 ((16 + t)%nat))
                   8%nat))
       pb4cwin_winB_n8_i2) true.
Proof. vm_compute. exact zzIdR. Defined.

Definition pb4cwin_winB_n8_i3 : Q := (5286958989312#1)%Q.
Example pb4cwin_foldsegB_n8_i3 :
  zzId (Qeq_bool (Qred (zz_sumf
                   (fun t => pb4cwin_fB_n8 ((24 + t)%nat))
                   1%nat))
       pb4cwin_winB_n8_i3) true.
Proof. vm_compute. exact zzIdR. Defined.

(* ========================================================================= *)
(* Section 6. Assumption audit                                               *)
(* ========================================================================= *)

Print Assumptions pb4cwin_laur_go_qred.
Print Assumptions pb4cwin_plq_qred_zzId.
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
Print Assumptions pb4cwin_fA_n8.
Print Assumptions pb4cwin_foldsegA_n8_i0.
Print Assumptions pb4cwin_foldsegA_n8_i1.
Print Assumptions pb4cwin_foldsegA_n8_i2.
Print Assumptions pb4cwin_foldsegA_n8_i3.
Print Assumptions pb4cwin_fB_n8.
Print Assumptions pb4cwin_foldsegB_n8_i0.
Print Assumptions pb4cwin_foldsegB_n8_i1.
Print Assumptions pb4cwin_foldsegB_n8_i2.
Print Assumptions pb4cwin_foldsegB_n8_i3.
