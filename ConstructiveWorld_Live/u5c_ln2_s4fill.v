(* ========================================================================= *)
(* Module   : u5c_ln2_s4fill                                                *)
(* Mission. Seam-4 content filling of the ln2 line: the residual s4f_rho (true-family partial *)
(*  sum minus pointwise line reading) pins the Hid slot by a definitional witness (s4f_hid);  *)
(*  the Cb carrier slot is filled with lns_bsum + lnb2_cauchy; the content instance enters    *)
(*  the assembly slot via u5c_ln2_seam4_fills_slot4 / u5c_ln2_seam4_to_weld; two              *)
(*  nonnegativity limbs; exact numeric anchors at n = 2/3; the eps/N squeeze on s4f_rho       *)
(*  stays an honest explicit premise throughout.                                              *)
(* Dependencies. S01_BaseRing; S02_CauchyComplete (QeqT/QltT/QleT', real_eq/real_le);         *)
(*  S03_QExp (q_pow, real_abs_proj); UpReqBanachNormOpp; UpReqIrrationalCriterion;            *)
(*  UpReqLn2Irrational (ln2i_x); u5c_ln2_gap2_bridge; u5c_ln2_gap1_convbinom;                 *)
(*  u5c_ln2_assembly; u5c_ln2_seam4; RealIdentity; PsQReindex; HansonLcm;                     *)
(*  BeukersLists (bk_Qn_qtilde); BeukersVariant (bv_p); PolyIntegral; PadeErrorIntegral;      *)
(*  PintMono; abl_ln2_{tail_bound,sharp_weight,ireal,reorder,reorder_assembly,bsum_cauchy};   *)
(*  Stdlib QArith/Qabs/ZArith/Arith/Lia.                                                      *)
(* References. u5c_ln2_seam4.v:109/:146/:161; u5c_ln2_assembly.v:59/:115; u5c_ln2_gap2_bridge.v:45; *)
(*  abl_ln2_bsum_cauchy.v:486; abl_ln2_reorder_assembly.v:54/:67/:97 (pin precedent).              *)
(* Constructivity. All statement faces are Set-carried (QeqT/QltT/QleT', NatLe, real_eq/real_le);  *)
(*  the sigT eps/N carriers embed QltT legs mirroring the landed forms u5c_ln2_seam4 :109 and      *)
(*  u5c_ln2_assembly :115 (library-mirror declaration); proof bodies use constructive Q-layer      *)
(*  Prop reasoning only; every face is a transparent Defined (no Qed anywhere in this piece);       *)
(*  the three numeric anchors are concrete-value pins decided by vm_compute; zero axioms, zero      *)
(*  admits, zero classical logic; every premise explicit in its statement.                          *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld_Live root> "" u5c_ln2_s4fill.v        *)
(*  (single shot, this directory as workdir).                                                       *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import UpReqBanachNormOpp.
Require Import UpReqIrrationalCriterion.
Require Import u5c_ln2_gap2_bridge.
Require Import u5c_ln2_gap1_convbinom.
Require Import u5c_ln2_assembly.
Require Import u5c_ln2_seam4.
Require Import RealIdentity PsQReindex HansonLcm BeukersLists BeukersVariant.
Require Import PolyIntegral PadeErrorIntegral PintMono.
Require Import UpReqLn2Irrational.
Require Import abl_ln2_tail_bound.
Require Import abl_ln2_sharp_weight.
Require Import abl_ln2_ireal.
Require Import abl_ln2_reorder.
Require Import abl_ln2_reorder_assembly.
Require Import abl_ln2_bsum_cauchy.
From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith
  Arith.Arith.
From Stdlib Require Import Lia.

Open Scope nat_scope.

(* ============================================================ *)
(* Section 1: the canonical residual and the Hid slot pin.       *)
(* ============================================================ *)

(* Canonical residual: true-family partial sum minus the seam-4 pointwise *)
(* line reading (the difference form matching the Hid slot of             *)
(* u5c_ln2_seam4_content; the line reading face is the Qabs closed form   *)
(* given by u5c_ln2_seam4_sline_form).                                    *)
Definition s4f_rho (X : Real) (Aface Bmod : nat -> Z) (n k : nat) : Q :=
  (lns_bsum n k - projT1 (u5c_ln2b_line X Aface Bmod n) k)%Q.

(* Hid slot pin: the partial-sum reading difference equals s4f_rho        *)
(* pointwise; the free slot of the seam content face becomes a theorem   *)
(* theorem (definitional witness), leaving the squeeze slot as the only   *)
(* remaining premise.                                                     *)
Theorem s4f_hid : forall (X : Real) (Aface Bmod : nat -> Z) (n k : nat),
  QeqT ((lns_bsum n k - projT1 (u5c_ln2b_line X Aface Bmod n) k)%Q)
       (s4f_rho X Aface Bmod n k).
Proof.
  intros X Aface Bmod n k. unfold s4f_rho.
  apply qeq_imp_qeqT. reflexivity.
Defined.

(* ============================================================ *)
(* Section 2: seam-4 content instantiation (Cb carrier slot filled with *)
(* lns_bsum together with lnb2_cauchy).                          *)
(* ============================================================ *)

Theorem s4f_content : forall (X : Real) (Aface Bmod : nat -> Z) (n : nat),
  (forall eps : Q, QltT 0 eps ->
     sigT (fun N : nat => forall k : nat, NatLe N k ->
             QltT (Qabs (s4f_rho X Aface Bmod n k)) eps)) ->
  real_eq (u5c_lns_Ibreal lns_bsum lnb2_cauchy n)
          (u5c_ln2b_line X Aface Bmod n).
Proof.
  intros X Aface Bmod n Hrho.
  exact (u5c_ln2_seam4_content X Aface Bmod lns_bsum lnb2_cauchy
           (fun p k => s4f_rho X Aface Bmod p k) n
           (fun k => s4f_hid X Aface Bmod n k) Hrho).
Defined.

(* ============================================================ *)
(* Section 3: acceptance chain. Both premise families accepted give the *)
(* assembly slot; the slot instance is extracted through                    *)
(* u5c_ln2_seam4_fills_slot4 and welded to the canonical Amod line via      *)
(* u5c_ln2_seam4_to_weld.                                                   *)
(* ============================================================ *)

Theorem s4f_slot4_fills :
  forall (X : Real) (Aface Amod Bmod : nat -> Z) (clo : nat -> Q),
    (forall n : nat, QltT 0 (Qabs ((Aface n) # 1)%Q)) ->
    (forall n : nat, QeqT ((Aface n) # 1)%Q ((Amod n) # 1)%Q) ->
    (forall n : nat, QltT 0 (clo n)) ->
    (forall n : nat, forall eps : Q, QltT 0 eps ->
       sigT (fun N : nat => forall k : nat, NatLe N k ->
               QltT (Qabs (s4f_rho X Aface Bmod n k)) eps)) ->
    (forall n : nat,
       real_eq (u5c_ln2b_line X Aface Bmod n)
               (u5c_ln2b_line X Amod Bmod n)) ->
    (forall n : nat,
       real_le (real_const (clo n)) (u5c_lns_Ibreal lns_bsum lnb2_cauchy n)) ->
    (forall n : nat,
       real_le (u5c_lns_Ibreal lns_bsum lnb2_cauchy n)
               (real_const (q_pow (4 # 5)%Q n))) ->
    u5c_ln2_assembly_slot X Aface Amod Bmod clo
      (u5c_lns_Ibreal lns_bsum lnb2_cauchy).
Proof.
  intros X Aface Amod Bmod clo Haf2 HeqAM Hclo Hrho Hdock Hlo Hup.
  unfold u5c_ln2_assembly_slot.
  split.
  - exact Haf2.
  - split.
    + exact HeqAM.
    + split.
      * exact Hclo.
      * split.
        -- intro n. exact (s4f_content X Aface Bmod n (Hrho n)).
        -- split.
           ++ exact Hdock.
           ++ split.
              ** exact Hlo.
              ** exact Hup.
Defined.

(* Slot-filling direction: the assembled slot instance yields the seam    *)
(* content limb through u5c_ln2_seam4_fills_slot4 (verbatim term match).  *)
Theorem s4f_fills_slot4_of :
  forall (X : Real) (Aface Amod Bmod : nat -> Z) (clo : nat -> Q),
    (forall n : nat, QltT 0 (Qabs ((Aface n) # 1)%Q)) ->
    (forall n : nat, QeqT ((Aface n) # 1)%Q ((Amod n) # 1)%Q) ->
    (forall n : nat, QltT 0 (clo n)) ->
    (forall n : nat, forall eps : Q, QltT 0 eps ->
       sigT (fun N : nat => forall k : nat, NatLe N k ->
               QltT (Qabs (s4f_rho X Aface Bmod n k)) eps)) ->
    (forall n : nat,
       real_eq (u5c_ln2b_line X Aface Bmod n)
               (u5c_ln2b_line X Amod Bmod n)) ->
    (forall n : nat,
       real_le (real_const (clo n)) (u5c_lns_Ibreal lns_bsum lnb2_cauchy n)) ->
    (forall n : nat,
       real_le (u5c_lns_Ibreal lns_bsum lnb2_cauchy n)
               (real_const (q_pow (4 # 5)%Q n))) ->
    forall n : nat,
      real_eq (u5c_lns_Ibreal lns_bsum lnb2_cauchy n)
              (u5c_ln2b_line X Aface Bmod n).
Proof.
  intros X Aface Amod Bmod clo Haf2 HeqAM Hclo Hrho Hdock Hlo Hup n.
  exact (u5c_ln2_seam4_fills_slot4 X Aface Amod Bmod clo
           (u5c_lns_Ibreal lns_bsum lnb2_cauchy)
           (s4f_slot4_fills X Aface Amod Bmod clo
              Haf2 HeqAM Hclo Hrho Hdock Hlo Hup) n).
Defined.

(* Weld direction: the seam content limb plus the Aface/Amod dock seam    *)
(* reach the canonical Amod line through u5c_ln2_seam4_to_weld.           *)
Theorem s4f_to_weld :
  forall (X : Real) (Aface Amod Bmod : nat -> Z),
    (forall n : nat, forall eps : Q, QltT 0 eps ->
       sigT (fun N : nat => forall k : nat, NatLe N k ->
               QltT (Qabs (s4f_rho X Aface Bmod n k)) eps)) ->
    (forall n : nat,
       real_eq (u5c_ln2b_line X Aface Bmod n)
               (u5c_ln2b_line X Amod Bmod n)) ->
    forall n : nat,
      real_eq (u5c_lns_Ibreal lns_bsum lnb2_cauchy n)
              (u5c_ln2b_line X Amod Bmod n).
Proof.
  intros X Aface Amod Bmod Hrho Hdock n.
  exact (u5c_ln2_seam4_to_weld X Aface Amod Bmod
           (u5c_lns_Ibreal lns_bsum lnb2_cauchy)
           (fun n0 : nat => s4f_content X Aface Bmod n0 (Hrho n0))
           Hdock n).
Defined.

(* ============================================================ *)
(* Section 4: two nonnegativity limbs (carrier face strictly positive; *)
(* line reading is a Qabs face, hence nonnegative).              *)
(* ============================================================ *)

(* Strict positivity of the true-family partial sums: the head term anchor *)
(* is transported along the head reading and partial-sum monotonicity.     *)
Theorem s4f_bsum_pos : forall (n k : nat), QltT 0 (lns_bsum n k).
Proof.
  intros n k.
  assert (Eq0 : Qeq (lnf_bterm n 0) (lns_bsum n 0)).
  { apply Qeq_sym. apply qeqT_imp_qeq. apply lns_bsum_head. }
  apply Qlt_to_QltT.
  apply (Qlt_le_trans _ (lns_bsum n 0)%Q).
  - apply (lnr_qlt_transfer_r 0 (lnf_bterm n 0) (lns_bsum n 0)).
    + apply QltT_to_Qlt. exact (lnf_bterm_pos n 0).
    + exact Eq0.
  - apply QleT'_to_Qle. apply lns_bsum_mono. apply NatLe_lift. lia.
Defined.

(* The line reading is a Qabs face: 0 <= k-th reading of the line object. *)
Theorem s4f_line_readout_nonneg :
  forall (X : Real) (Aface Bmod : nat -> Z) (n k : nat),
  QleT' 0 (projT1 (u5c_ln2b_line X Aface Bmod n) k).
Proof.
  intros X Aface Bmod n k.
  unfold u5c_ln2b_line.
  apply (lnt_leT'_eq_r 0
          (Qabs (projT1
             (real_plus (real_mult (real_const ((Aface n) # 1)%Q) X)
                        (real_opp (real_const ((Bmod n) # 1)%Q))) k))
          (projT1 (real_abs
             (real_plus (real_mult (real_const ((Aface n) # 1)%Q) X)
                        (real_opp (real_const ((Bmod n) # 1)%Q)))) k)).
  - apply qeq_imp_qeqT. apply Qeq_sym. apply qeqT_imp_qeq.
    apply real_abs_proj.
  - apply qabs_nonnegT.
Defined.

(* ============================================================ *)
(* Section 5: exact numeric anchors at n = 2/3 (closed Q forms; each *)
(* pin decided by vm_compute on the concrete value).             *)
(* ============================================================ *)

Theorem s4f_runalive_n2 :
  QltT (Qabs ((lns_bsum 2 15
        - (q_pow (2 # 1)%Q 3
            * ((Z.of_nat (bk_Qn_qtilde 2) # 1)%Q * ln2i_x 15
               - bv_p 2)%Q))%Q))
       ((1 # 1000)%Q).
Proof. vm_compute. exact id_refl. Defined.

Theorem s4f_runalive_n2_tight :
  QltT (Qabs ((lns_bsum 2 20
        - (q_pow (2 # 1)%Q 3
            * ((Z.of_nat (bk_Qn_qtilde 2) # 1)%Q * ln2i_x 20
               - bv_p 2)%Q))%Q))
       ((1 # 100000)%Q).
Proof. vm_compute. exact id_refl. Defined.

Theorem s4f_runalive_n3 :
  QltT (Qabs ((lns_bsum 3 20
        - (q_pow (2 # 1)%Q 4
            * ((Z.of_nat (bk_Qn_qtilde 3) # 1)%Q * ln2i_x 20
               - bv_p 3)%Q))%Q))
       ((1 # 1000)%Q).
Proof. vm_compute. exact id_refl. Defined.

(* ============================================================ *)
(* Section 6: extraction face and assumption audit.              *)
(* ============================================================ *)

Separate Extraction s4f_rho.

Print Assumptions s4f_hid.
Print Assumptions s4f_content.
Print Assumptions s4f_slot4_fills.
Print Assumptions s4f_fills_slot4_of.
Print Assumptions s4f_to_weld.
Print Assumptions s4f_bsum_pos.
Print Assumptions s4f_line_readout_nonneg.
Print Assumptions s4f_runalive_n2.
Print Assumptions s4f_runalive_n2_tight.
Print Assumptions s4f_runalive_n3.
