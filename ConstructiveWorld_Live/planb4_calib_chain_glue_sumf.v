(* ===================================================================== *)
(** * planb4_calib_chain_glue_sumf: index-shift additivity for the finite
    rational-sum fold zz_sumf, carried on the zzId Set-level equality carrier.

    Mission.  the fold over [0, n1+n2) equals, up to rational equality, the
    n1-prefix sum plus the shifted fold over [n1, n1+n2); since Qplus
    reassociation changes the Q representation, the equality is carried on
    canonical forms: the face zzId (Qred ...) (Qred ...) and the boolean face
    zzId (Qeq_bool ...) true; windowed fold consumers split principal parts by it.

    Dependencies.  zzm1_gauss (zzId carrier, zzIdR, zzId_from_eq);
    zzm1b_linform_bridge (zz_sumf); stdlib QArith.QArith, QArith.Qcanon
    (Qred_correct, Qred_complete, Qeq_eq_bool, Qeq_refl, Qplus_assoc,
    Qplus_0_r), ZArith.ZArith, Arith.PeanoNat.

    References.  zzm1b_linform_bridge.v (the fold definition); zzm1_gauss.v
    (the zzId carrier); planb4_calib_chain_glue_qred.v (companion bridges on
    the same carrier; its Qred transfer runs the opposite direction, so the
    Leibniz projection of zzId is assembled at use sites below, via zzIdR).

    Constructivity.  both statement faces are Set-borne on the zzId carrier;
    the predicate positions are the decidable Set faces Qeq_bool and Qred;
    Qeq derivations (Qred_correct / Qred_complete / Qeq_eq_bool cores) live
    only inside proof bodies; every proof ends in Defined because every
    conclusion face is Set-carried and extractable; no axioms, no admits;
    Print Assumptions: Closed expected.

    Build.  coqc -native-compiler no -q -Q <sandbox> "" -Q <ConstructiveWorld_Live> "" planb4_calib_chain_glue_sumf.v
    (Rocq 9.3.0; products stay in this sandbox, the module tree is read-only). *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith QArith.Qcanon ZArith.ZArith.
From Stdlib Require Import Arith.PeanoNat.
Require Import zzm1_gauss.
Require Import zzm1b_linform_bridge.

Open Scope Q_scope.

(* Leibniz projection of the zzId carrier, specialized to the Q carrier:
   the single constructor zzIdR closes every instance, so the projection
   is read off by matching the index. *)
Definition pb4sumf_carrier_eq (x y : Q) (p : zzId x y) : x = y :=
  match p in zzId _ y' return x = y' with
  | zzIdR => eq_refl
  end.

(* Fold additivity with an index shift, on canonical forms: the Qred
   image of the window [0, n1+n2) fold equals the Qred image of the
   split sum.  The nat additions carry the %nat mark: Q_scope is open
   here, so a bare + would parse as Qplus. *)
Lemma pb4cwin_sumf_shift_split :
  forall (f : nat -> Q) (n1 n2 : nat),
    zzId (Qred (zz_sumf f (n1 + n2)%nat))
         (Qred (zz_sumf f n1
                + zz_sumf (fun k => f ((n1 + k)%nat)) n2)).
Proof.
  intros f n1 n2; revert f n1.
  induction n2 as [| k IH]; intros f n1.
  - rewrite Nat.add_0_r. cbn [zz_sumf].
    apply zzId_from_eq. apply Qred_complete.
    symmetry. apply Qplus_0_r.
  - rewrite Nat.add_succ_r. cbn [zz_sumf].
    apply zzId_from_eq. apply Qred_complete.
    assert (Hceq : zz_sumf f (n1 + k)%nat ==
                   zz_sumf f n1
                   + zz_sumf (fun t => f ((n1 + t)%nat)) k).
    { pose proof (Qred_correct (zz_sumf f (n1 + k)%nat)) as Ha.
      pose proof (Qred_correct (zz_sumf f n1
                    + zz_sumf (fun t => f ((n1 + t)%nat)) k)) as Hb.
      pose proof (pb4sumf_carrier_eq
                    (Qred (zz_sumf f (n1 + k)%nat))
                    (Qred (zz_sumf f n1
                           + zz_sumf (fun t => f ((n1 + t)%nat)) k))
                    (IH f n1)) as Hq.
      rewrite <- Hb. rewrite <- Ha. rewrite Hq. apply Qeq_refl. }
    rewrite Hceq. symmetry. apply Qplus_assoc.
Defined.

(* Boolean face of the same equation over the bare sums. *)
Lemma pb4cwin_sumf_shift_split_b :
  forall (f : nat -> Q) (n1 n2 : nat),
    zzId (Qeq_bool (zz_sumf f (n1 + n2)%nat)
                   (zz_sumf f n1
                    + zz_sumf (fun k => f ((n1 + k)%nat)) n2)) true.
Proof.
  intros f n1 n2. apply zzId_from_eq. apply Qeq_eq_bool.
  rewrite <- (Qred_correct (zz_sumf f (n1 + n2)%nat)).
  rewrite <- (Qred_correct (zz_sumf f n1
                + zz_sumf (fun k => f ((n1 + k)%nat)) n2)).
  rewrite (pb4sumf_carrier_eq
             (Qred (zz_sumf f (n1 + n2)%nat))
             (Qred (zz_sumf f n1
                    + zz_sumf (fun k => f ((n1 + k)%nat)) n2))
             (pb4cwin_sumf_shift_split f n1 n2)).
  apply Qeq_refl.
Defined.

(* Concrete carrier pin: the additive law evaluated on f k = k+1 at
   (n1, n2) = (1, 2); both sums land on 6, so the boolean equality is
   true and the carrier closes by the single constructor. *)
Definition pb4sumf_pin_f (k : nat) : Q := ((Z.of_nat k + 1)%Z # 1)%Q.

Lemma pb4sumf_pin :
  zzId (Qeq_bool (zz_sumf pb4sumf_pin_f 3%nat)
                 (zz_sumf pb4sumf_pin_f 1%nat
                  + zz_sumf (fun k => pb4sumf_pin_f (1 + k)%nat) 2%nat))
       true.
Proof. vm_compute. exact zzIdR. Defined.

(* Assumption audit: one line per theorem of this piece. *)
Print Assumptions pb4sumf_carrier_eq.
Print Assumptions pb4cwin_sumf_shift_split.
Print Assumptions pb4cwin_sumf_shift_split_b.
Print Assumptions pb4sumf_pin.
