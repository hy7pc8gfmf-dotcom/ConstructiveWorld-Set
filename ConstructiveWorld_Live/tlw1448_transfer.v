(* ========================================================================= *)
(* Module   : tlw1448_transfer                                              *)
(* Mission.   Statement-face transfer for the separation kernel of the       *)
(*            Leibniz projection column xL n = lp_four * lp_odd n of pi:     *)
(*            given, for every rational q, an explicit witness carrying a    *)
(*            positive margin c and a tail index N with c < |xL k - q| for   *)
(*            all k >= N, repackage the same witness as the pointwise        *)
(*            distance certificate, extract the margin by first projection   *)
(*            (ck), and form the explicit budget base                        *)
(*            Bexp q := S (pie_modulus (ck q / 2)).  No mathematics added.   *)
(* Dependencies. Stdlib QArith.QArith/Arith/Bool; S01_BaseRing ([And],       *)
(*            [NatLe]), S02_CauchyComplete ([QltT]), PiEnvelope ([QltT'],    *)
(*            [pie_modulus]), LW0MLicBridge ([lw0m_xL]).                     *)
(* References. Statement faces mirrored from the source tree:                *)
(*            LW0LeibSeparation [leibsep_q_kernel], LW1PiMeasure             *)
(*            [lw1m_dist_pt].  Those host modules are not landed in this     *)
(*            tree, so the kernel face enters each statement here as an      *)
(*            explicit Set-carried argument (the pattern of the landed       *)
(*            sibling tlw1448_rebase); [QltT]/[QltT'] share the body         *)
(*            Id (Qlt_bool x y) true in S02_CauchyComplete/PiEnvelope.       *)
(* Constructivity. Every statement is Set-carried: existence by [sigT],      *)
(*            conjunction by [And], predicates only in decidable Set form    *)
(*            ([QltT]/[QltT']/[NatLe]); no Prop statement, no Prop           *)
(*            component in any Set carrier, no Qlt-in-sigT form.  All        *)
(*            proofs close with Defined so witnesses stay extractable; the   *)
(*            extraction units are [tlw1448_ck] : Q and [tlw1448_Bexp] :     *)
(*            nat, both transparent Definitions; no Qed anywhere.  Zero      *)
(*            axioms, zero admits, zero classical logic; the tail audits     *)
(*            every exported item with Print Assumptions.                    *)
(* Build.     rocq c -native-compiler no -q -Q <this directory> ""           *)
(*            tlw1448_transfer.v                                             *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs Arith.Arith Bool.Bool.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import PiEnvelope.
Require Import LW0MLicBridge.

(* ============================================================ *)
(* Section 1: mirrored carrier faces.  The kernel face is the    *)
(* statement of the separation kernel; the distance face is the  *)
(* pointwise tail certificate on the same column.                *)
(* ============================================================ *)

Definition tlw1448_kernel_shape (q : Q) : Set :=
  sigT (fun c : Q => And (QltT 0 c)
    (sigT (fun N : nat => forall m : nat, NatLe N m ->
      QltT c (Qabs ((lw0m_xL m - q)%Q))))).

Definition tlw1448_dist_pt (q : Q) (d : Q) : Set :=
  sigT (fun N : nat => forall k : nat, NatLe N k ->
    QltT' d (Qabs ((lw0m_xL k - q)%Q))).

(* ============================================================ *)
(* Section 2: order-carrier bridge.  QltT and QltT' share the    *)
(* body Id (Qlt_bool x y) true, so the transfer is a conversion. *)
(* ============================================================ *)

Theorem tlw1448_qltT_to_qltT' : forall x y : Q, QltT x y -> QltT' x y.
Proof. intros x y H. exact H. Defined.

(* ============================================================ *)
(* Section 3: margin transfer, definition-level extraction of    *)
(* the kernel margin, and the explicit budget base.              *)
(* ============================================================ *)

Theorem tlw1448_margin_transfer : forall q : Q,
  tlw1448_kernel_shape q ->
  sigT (fun c : Q => And (QltT 0 c) (tlw1448_dist_pt q c)).
Proof.
  intros q kc. destruct kc as [c [Hc [N HN]]].
  exists c. split.
  - exact Hc.
  - exists N. intros k Hk. exact (tlw1448_qltT_to_qltT' _ _ (HN k Hk)).
Defined.

(* Definition-level extraction of the kernel margin: the first *)
(* projection of the supplied kernel witness.                   *)
Definition tlw1448_ck (q : Q) (kc : tlw1448_kernel_shape q) : Q :=
  projT1 kc.

(* Explicit budget base for the closed-form theorem:            *)
(* Bexp q := S (pie_modulus (ck q / 2)).                        *)
Definition tlw1448_Bexp (q : Q) (kc : tlw1448_kernel_shape q) : nat :=
  Datatypes.S (pie_modulus ((tlw1448_ck q kc) / 2)%Q).

(* The extracted margin still carries positivity and the        *)
(* pointwise tail certificate.                                  *)
Theorem tlw1448_kernel_dist_ck : forall (q : Q) (kc : tlw1448_kernel_shape q),
  And (QltT 0 (tlw1448_ck q kc))
      (tlw1448_dist_pt q (tlw1448_ck q kc)).
Proof.
  intros q kc. destruct kc as [c [Hc [N HN]]].
  split.
  - exact Hc.
  - exists N. intros k Hk. exact (tlw1448_qltT_to_qltT' _ _ (HN k Hk)).
Defined.

(* ============================================================ *)
(* Section 4: assumption audit (every exported item)             *)
(* ============================================================ *)

Print Assumptions tlw1448_qltT_to_qltT'.
Print Assumptions tlw1448_margin_transfer.
Print Assumptions tlw1448_ck.
Print Assumptions tlw1448_Bexp.
Print Assumptions tlw1448_kernel_dist_ck.
