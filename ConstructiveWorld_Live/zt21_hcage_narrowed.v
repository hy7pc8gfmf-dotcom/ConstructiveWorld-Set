(* ===================================================================== *)
(* zt21_hcage_narrowed.v - ZT21 gate-B: the Hcage ticket, narrowed face. *)
(* Mission.  Rewrite the Hcage ticket from the refuted forall face to    *)
(*   the concrete coefficient-list consumer form over the ZZ2020 frozen  *)
(*   channels planb4_g1_A / planb4_g1_B (born window n = 1..6), with the *)
(*   carrier stated explicitly and the carrier-swap link machine-marked. *)
(*   Born zero-premise: no Axiom, no Parameter, no Admitted, no Abort;   *)
(*   every gap rides as an explicitly named premise slot of a statement. *)
(* Source routing.  Stdlib Require only (QArith.QArith, QArith.Qabs,     *)
(*   QArith.Qreduction, ZArith, List, Lia, Extraction); source domain =  *)
(*   the ZZ2020 frozen-channel anchor set detailed in the Source and     *)
(*   Dependencies paragraphs below.                                      *)
(* Compile. coqc -Q <LiveTree> "" -Q <TierA> "" zt21_hcage_narrowed.v    *)
(* Linked registrations. GAP-[ZT21]-[1] (doorB-route1 founding file      *)
(*   absent on this machine), GAP-[ZT21]-[3] (verbatim same-shape        *)
(*   assertion against sub2.v:127); FUSE-001 judgment volume chain row   *)
(*   17, TierC-canonical fused-inventory-20261220.md:158 (the mu_hcage   *)
(*   four-slot route-1 narrowed face).                                   *)
(* Source.  Canonical anchors read this session in the md5-matched tree  *)
(*   ConstructiveWorld-Main/ConstructiveWorld_Live (fourslots file md5   *)
(*   464781d306e0403017e38af485349758, mine-map row D anchor):           *)
(*   - consumption shape verbatim: the Hcage premise of                  *)
(*     piu1932_uncond_zz (piu1932_uncond_zz.v:83, carrier dv generic),   *)
(*     and the slot face planb4_l4_hcage_slot,                           *)
(*     planb4_l4_fourslots.v:117-120 (dv pinned to l2_dv at the twin).   *)
(*   - carriers: planb3_dv = |a + b| (planb3_g1_g2_design.v:45) via      *)
(*     l2_dv (planb4_l2_dv_cast.v:51); the anchor-parametric carrier     *)
(*     |a + b * xpi| (planb3_g1_g2_design.v:118-120); the x=1 pointwise  *)
(*     coincidence planb3_g2_anchor_one (planb3_g1_g2_design.v:155-161). *)
(*   - frozen columns: planb3_g1_calib.v rows 1..6 of the A table (:36+) *)
(*     and the B table (:83+), domain fallback (:259-261); the assembly  *)
(*     faces planb4_g1_ab_def.v:72/:74.                                  *)
(*   - founding evidence (ask-given + SHARED:11 transcription layer):    *)
(*     route-1 counterexample const 1 / const 0 at n=1, Qle_bool 1       *)
(*     (13/400) = false, the Id-carrier face empty at that instance      *)
(*     (doorB-route1-bite qwall_doorB_hcage_sub2.v:59/:96-103, PA Closed) *)
(*     - that file is absent on this machine (GAP-[ZT21]-[1]); the       *)
(*     founding instance is re-certified first-hand below by vm_compute. *)
(*   - the ask-named statement file qwall_doorB_hcage_supply_face        *)
(*     (sub2.v:127) is absent here (grep and full-tree find both zero);  *)
(*     the ticket below is the registered stand-in built from the        *)
(*     canonical on-disk anchors above; the verbatim same-shape          *)
(*     assertion against sub2.v:127 is GAP-[ZT21]-[3].                   *)
(* Dependencies.  Stdlib only (QArith, QArith.Qabs, QArith.Qreduction,   *)
(*   ZArith, List, Lia, Extraction); absent modules are mirrored as      *)
(*   local Definitions with a provenance pointer at each mirror site.    *)
(* Gate status.  coqc rc=0 (Rocq 9.3.0, opam path), Print Assumptions    *)
(*   Closed on the audit tail, .vo leading 8 bytes 436f7121 000160bc,    *)
(*   .vo mtime fresher than .v, extraction .ml witness symbols with a    *)
(*   real consumer and a remove-and-redden check.                        *)
(* Custodian.  ZT21 narrow-Hcage seat, 20261212.                         *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qreduction.
From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Extraction.

(* ================================================================== *)
(* Section 1. Set-layer mirrors of the absent modules (provenance).   *)
(* ================================================================== *)

Inductive zt21_Id {A : Set} (x : A) : A -> Set :=
| zt21_id_refl : zt21_Id x x.
Arguments zt21_id_refl {A} {x}.
(* provenance: S01_BaseRing.v:41-42 (Id / id_refl), shape mirror with
   renamed names; the Set-sorted identity keeps the comparator carrier
   informative (the extraction face stays free of a Prop-sorted Id in
   Set position). *)

Definition zt21_Qle_bool (x y : Q) : bool :=
  match Qcompare x y with
  | Gt => false
  | _ => true
  end.
(* provenance: S02_CauchyComplete.v:91-93 verbatim modulo rename. *)

Definition zt21_Qlt_bool (x y : Q) : bool :=
  match Qcompare x y with
  | Lt => true
  | _ => false
  end.
(* provenance: the Qcompare reflect form, the Lt twin of the Qle_bool
   mirror at S02_CauchyComplete.v:91-93, same family modulo rename. *)

Definition zt21_QleT' (x y : Q) : Set := zt21_Id (zt21_Qle_bool x y) true.
(* provenance: S02_CauchyComplete.v:99 verbatim modulo rename. *)

Definition zt21_l2_dv (a b : Z) : Q := Qabs (inject_Z a + inject_Z b)%Q.
(* provenance: planb3_g1_g2_design.v:45 (planb3_dv) via
   planb4_l2_dv_cast.v:51 (l2_dv), verbatim modulo rename.  This is the
   dual-pairing residual at the x = 1 anchor: the carrier the four-slot
   twin pins (planb4_l4_fourslots.v:117-120). *)

Definition zt21_dv_anchor (xpi : Q) (a b : Z) : Q :=
  Qabs (inject_Z a + inject_Z b * xpi)%Q.
(* provenance: planb3_dv_anchor (planb3_g1_g2_design.v:118-120),
   verbatim modulo rename.  The anchor-parametric carrier: the general
   x != 1 form of the dual-pairing residual, xpi the explicit anchor
   slot.  The anchor choice and the decay estimate are the open SL2
   supply (planb3_g1_g2_design.v:124-129, design obligation 1, "NOT
   claimed here"). *)

(* ================================================================== *)
(* Section 2. The ZZ2020 frozen concrete columns (born window         *)
(*            n = 1..6): the coefficient-list consumer form.          *)
(* ================================================================== *)

Definition zt21_g1_A : nat -> Z :=
  fun n =>
    match n with
    | 1%nat => 22544%Z
    | 2%nat => 3078046528%Z
    | 3%nat => 454517862426880%Z
    | 4%nat => 3999790894987706368%Z
    | 5%nat => 44230049385590737731772416%Z
    | 6%nat => 230743449614622617907786072064%Z
    | _ => 0%Z
    end.
(* provenance: planb3_g1_A rows 1..6 (planb3_g1_calib.v:36-56) verbatim,
   fallback 0 (planb3_g1_calib.v:259-261 domain honesty); the assembly
   face is planb4_g1_A (planb4_g1_ab_def.v:72).  The born window
   n = 1..6 is where the assembly carries integer-valued rationals
   (planb4_g1_ab_def.v:69-71), so the frozen calibration integers are
   the Qnum projections there.  Out-of-window entries compute 0 and no
   claim is made beyond the window. *)

Definition zt21_g1_B : nat -> Z :=
  fun n =>
    match n with
    | 1%nat => (-7176)%Z
    | 2%nat => (-979772640)%Z
    | 3%nat => (-144677529057600)%Z
    | 4%nat => (-1273172984542499040)%Z
    | 5%nat => (-14078861985830828248782720)%Z
    | 6%nat => (-73447921184485762996861459680)%Z
    | _ => 0%Z
    end.
(* provenance: planb3_g1_B rows 1..6 (planb3_g1_calib.v:83-90) verbatim,
   fallback 0 (planb3_g1_calib.v:259-261); the assembly face is
   planb4_g1_B (planb4_g1_ab_def.v:74). *)

Definition zt21_frozen_channel_A : list Z :=
  22544%Z :: 3078046528%Z :: 454517862426880%Z :: 3999790894987706368%Z
  :: 44230049385590737731772416%Z :: 230743449614622617907786072064%Z :: nil.
(* the concrete coefficient-list consumer form: consumers index the list
   instead of quantifying over an abstract A : nat -> Z (the family
   convention of zt21_hexit_narrowed.v:134-135). *)

Definition zt21_frozen_channel_B : list Z :=
  (-7176)%Z :: (-979772640)%Z :: (-144677529057600)%Z :: (-1273172984542499040)%Z
  :: (-14078861985830828248782720)%Z :: (-73447921184485762996861459680)%Z :: nil.

Example zt21_column_bite_A1 : zt21_g1_A 1%nat = 22544%Z.
Proof. reflexivity. Qed.
(* provenance bite: planb3_g1_calib.v:236-237 (planb3_g1_A1). *)

Example zt21_column_bite_B1 : zt21_g1_B 1%nat = (-7176)%Z.
Proof. reflexivity. Qed.
(* provenance bite: planb3_g1_calib.v:239-240 (planb3_g1_B1). *)

Example zt21_column_bite_A2 : zt21_g1_A 2%nat = 3078046528%Z.
Proof. reflexivity. Qed.
(* provenance bite: planb3_g1_calib.v:242-243 (planb3_g1_A2). *)

Example zt21_column_bite_B2 : zt21_g1_B 2%nat = (-979772640)%Z.
Proof. reflexivity. Qed.

(* ================================================================== *)
(* Section 3. The narrowed ticket: the concrete coefficient-list      *)
(*            consumer form, carrier stated explicitly.               *)
(* ================================================================== *)

Definition zt21_hcage_narrowed (dv : Z -> Z -> Q) : Set :=
  forall n : nat,
    zt21_QleT' (dv (zt21_g1_A n) (zt21_g1_B n))
      ((13 # 400) ^ Z.of_nat n).
(* THE narrowed ticket.  Consumption shape verbatim: the Hcage premise
   of piu1932_uncond_zz (piu1932_uncond_zz.v:83, carrier dv generic)
   instantiated at the frozen columns A := zt21_g1_A, B := zt21_g1_B,
   which is exactly the slot body of planb4_l4_hcage_slot
   (planb4_l4_fourslots.v:117-120) at those columns.  The ask-named
   qwall_doorB_hcage_supply_face (sub2.v:127) is absent on this machine
   (grep and full-tree find both zero, GAP-[ZT21]-[1] family); this
   face is the registered stand-in from the canonical on-disk anchors,
   and the verbatim same-shape assertion against sub2.v:127 is
   GAP-[ZT21]-[3].  The carrier dv is an explicit parameter: the
   carrier-swap link below machine-marks that the twin's x = 1 pin and
   every single rational anchor are empty on the born window, so the
   supply ride moves off Q (the real-layer carrier) - the swap is the
   SL2-L6 rebinding, migration ledger = ticket-3 seat deliverable, the
   dual-pairing candidate = ticket-2 seat survey
   (planb3_g1_g2_design.v:132-140). *)

Definition zt21_hcage_x1_face : Set := zt21_hcage_narrowed zt21_l2_dv.
(* the twin's cast-carrier instance: dv pinned to l2_dv exactly as the
   four-slot twin pins it (planb4_l4_fourslots.v:119).  Machine-marked
   empty on the born window below. *)

Definition zt21_hcage_qanchor_face (xpi : Q) : Set :=
  zt21_hcage_narrowed (zt21_dv_anchor xpi).
(* the anchor-carrier instance: the design-obligation shape of
   planb3_g1_g2_design.v:118-129 at the frozen columns.  The anchor
   choice rides xpi; machine-marked empty for every single rational
   anchor on the born window below. *)

(* ================================================================== *)
(* Section 4. The sigma=17 reconciliation pin.                        *)
(* ================================================================== *)

Definition zt21_ec_sigma17 : nat := 17%nat.
(* provenance: SHARED-ZT21-20261212.md S2 - sigma=12 died on both sides
   (2^12 < |calib_A1| = 22544), the supply line is rekeyed to sigma=17;
   the canonical piu_zz_ec_sigma = 12 (piu_zz_e_carrier.v:62) stays
   untouched in the main tree.  Reconciliation note: the narrowed Hcage
   face above carries no sigma-dependent constant at all (its only
   constants are the consumption-verbatim 13/400 bound and the frozen
   columns), so the sigma=17 rekey touches this ticket only through the
   supply-line book, not through the face. *)

(* ================================================================== *)
(* Section 5. The founding-test mark and the carrier-swap marks       *)
(*            (machine certificates, vm_compute exact).               *)
(* ================================================================== *)

Example zt21_hcage_founding_refute :
  zt21_Qle_bool (zt21_l2_dv 1 0) ((13 # 400) ^ Z.of_nat 1%nat) = false.
Proof. vm_compute. reflexivity. Qed.
(* the route-1 founding instance, re-certified first-hand on this
   machine: the counterexample columns const 1 / const 0 at n = 1 give
   |1 + 0| = 1 against the bound 13/400, so the Id-carrier face is
   empty at that instance (qwall_doorB_hcage_sub2.v:59/:96-103, ask
   founding evidence + SHARED:11; the sub2 file itself is absent here,
   GAP-[ZT21]-[1] family).  This is the mark that kills the forall
   face: no narrowed ticket may quantify over abstract columns. *)

Example zt21_hcage_x1_empty_1 :
  zt21_Qle_bool (zt21_l2_dv (zt21_g1_A 1) (zt21_g1_B 1))
    ((13 # 400) ^ Z.of_nat 1%nat) = false.
Proof. vm_compute. reflexivity. Qed.
(* |22544 - 7176| = 15368 against 13/400: the twin's x = 1 carrier
   instance of the narrowed ticket is empty at the first frozen column. *)

Example zt21_hcage_x1_empty_2 :
  zt21_Qle_bool (zt21_l2_dv (zt21_g1_A 2) (zt21_g1_B 2))
    ((13 # 400) ^ Z.of_nat 2%nat) = false.
Proof. vm_compute. reflexivity. Qed.

Example zt21_hcage_x1_empty_3 :
  zt21_Qle_bool (zt21_l2_dv (zt21_g1_A 3) (zt21_g1_B 3))
    ((13 # 400) ^ Z.of_nat 3%nat) = false.
Proof. vm_compute. reflexivity. Qed.

Example zt21_hcage_x1_empty_4 :
  zt21_Qle_bool (zt21_l2_dv (zt21_g1_A 4) (zt21_g1_B 4))
    ((13 # 400) ^ Z.of_nat 4%nat) = false.
Proof. vm_compute. reflexivity. Qed.

Example zt21_hcage_x1_empty_5 :
  zt21_Qle_bool (zt21_l2_dv (zt21_g1_A 5) (zt21_g1_B 5))
    ((13 # 400) ^ Z.of_nat 5%nat) = false.
Proof. vm_compute. reflexivity. Qed.

Example zt21_hcage_x1_empty_6 :
  zt21_Qle_bool (zt21_l2_dv (zt21_g1_A 6) (zt21_g1_B 6))
    ((13 # 400) ^ Z.of_nat 6%nat) = false.
Proof. vm_compute. reflexivity. Qed.
(* the six born-window instances together: the twin's cast-carrier pin
   (l2_dv, the x = 1 anchor) is machine-empty on the whole born window
   of the frozen columns.  The cage face is x = 1-carrier-bound, so the
   carrier-swap link is forced, not optional. *)

(* the anchor windows: instance n of zt21_hcage_qanchor_face asks
   |A n + B n * xpi| <= (13/400)^n; with B n < 0 the solution interval
   is [ (b - A n) / B n , (-b - A n) / B n ].  The two window endpoints
   below are the n = 1 upper endpoint and the n = 2 lower endpoint; the
   machine mark proves the strict inequality hi(1) < lo(2), so the n = 1
   and n = 2 windows are disjoint and NO single rational anchor
   satisfies even the first two instances. *)

Definition zt21_hcage_win1_hi : Q :=
  ((- (13 # 400) - inject_Z (zt21_g1_A 1)) / inject_Z (zt21_g1_B 1))%Q.

Definition zt21_hcage_win2_lo : Q :=
  (((169 # 160000) - inject_Z (zt21_g1_A 2)) / inject_Z (zt21_g1_B 2))%Q.
(* 169/160000 = (13/400)^2 exactly. *)

Example zt21_hcage_qanchor_disjoint :
  zt21_Qlt_bool zt21_hcage_win1_hi zt21_hcage_win2_lo = true.
Proof. vm_compute. reflexivity. Qed.
(* machine mark: the Q-anchor supply face zt21_hcage_qanchor_face is
   machine-refuted on the born window (windows of instance 1 and 2
   disjoint).  Together with the x = 1 marks this forces the carrier
   swap off Q onto the real-layer carrier - exactly the SL2-L6
   rebinding (migration ledger = ticket-3 seat; dual-pairing candidate
   = ticket-2 seat survey, planb3_g1_g2_design.v:132-140). *)

Lemma zt21_dv_anchor_one : forall a b : Z,
  zt21_dv_anchor 1 a b == zt21_l2_dv a b.
Proof.
  intros a b. unfold zt21_dv_anchor, zt21_l2_dv.
  rewrite Qmult_1_r. apply Qeq_refl.
Qed.
(* provenance: planb3_g2_anchor_one (planb3_g1_g2_design.v:155-161),
   verbatim modulo rename: at the anchor xpi = 1 the anchor carrier
   coincides pointwise with the cast carrier - the x = 1-carrier-bound
   coincidence the ask asks the narrowed face to state. *)

(* ================================================================== *)
(* Section 6. The named-premise bridge (the real consumer).           *)
(* ================================================================== *)

Theorem zt21_fourslots_bridge :
  zt21_hcage_x1_face ->
  forall n : nat,
    zt21_QleT' (zt21_l2_dv (zt21_g1_A n) (zt21_g1_B n))
      ((13 # 400) ^ Z.of_nat n).
Proof.
  intros H n. exact (H n).
Qed.
(* the twin landing shape: the conclusion is the Hcage slot of
   planb4_l4_fourslots.v:117-120 verbatim at the frozen columns
   (A := zt21_g1_A, B := zt21_g1_B, dv := l2_dv), fed from the narrowed
   ticket as an explicitly named premise - the named-premise carrier
   form of the open SL2 supply (born zero-premise: this is a premise
   slot, not an axiom; the PA audit line counts it as the progress
   ledger).  The body is a single application with no new mathematics,
   the canonical twin discipline.  The narrowed face is the real
   consumer: removing zt21_hcage_narrowed, or any mirror in its
   definition chain (zt21_QleT', zt21_l2_dv, zt21_g1_A/B), reddens this
   bridge (the remove-and-redden check rides the receipt). *)

(* ================================================================== *)
(* Section 7. Extraction face (the witness symbols).                  *)
(* ================================================================== *)

Definition zt21_hcage_x1_bite : bool :=
  zt21_Qle_bool (zt21_l2_dv (zt21_g1_A 1) (zt21_g1_B 1)) (13 # 400)%Q.
(* witness constant: the founding-style bite at the first frozen column,
   computes false. *)

Definition zt21_qanchor_disjoint_witness : bool :=
  zt21_Qlt_bool zt21_hcage_win1_hi zt21_hcage_win2_lo.
(* witness constant: the window-disjointness mark, computes true. *)

Example zt21_hcage_x1_bite_false : zt21_hcage_x1_bite = false.
Proof. vm_compute. reflexivity. Qed.

Example zt21_qanchor_disjoint_true :
  zt21_qanchor_disjoint_witness = true.
Proof. vm_compute. reflexivity. Qed.

(* extraction, one command carrying every witness computing symbol. *)
Extraction "zt21_hcage_narrowed_extract"
  zt21_Qle_bool zt21_Qlt_bool zt21_l2_dv zt21_dv_anchor
  zt21_g1_A zt21_g1_B zt21_frozen_channel_A zt21_frozen_channel_B
  zt21_hcage_x1_bite zt21_qanchor_disjoint_witness.

(* ================================================================== *)
(* Section 8. Assumption audit (per-statement, tail).                 *)
(* ================================================================== *)

Print Assumptions zt21_hcage_narrowed.
Print Assumptions zt21_hcage_x1_face.
Print Assumptions zt21_hcage_qanchor_face.
Print Assumptions zt21_hcage_founding_refute.
Print Assumptions zt21_hcage_x1_empty_1.
Print Assumptions zt21_hcage_x1_empty_2.
Print Assumptions zt21_hcage_x1_empty_3.
Print Assumptions zt21_hcage_x1_empty_4.
Print Assumptions zt21_hcage_x1_empty_5.
Print Assumptions zt21_hcage_x1_empty_6.
Print Assumptions zt21_hcage_qanchor_disjoint.
Print Assumptions zt21_dv_anchor_one.
Print Assumptions zt21_fourslots_bridge.
Print Assumptions zt21_hcage_x1_bite_false.
Print Assumptions zt21_qanchor_disjoint_true.
