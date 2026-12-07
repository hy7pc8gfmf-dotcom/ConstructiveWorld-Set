(* ========================================================================= *)
(* Mission. Closed forms coupling the Niven selection level n_sel(q) to the rational height   *)
(*            h(q) := lw1m_height q: raw denominator d := Qden q, threshold d0 :=             *)
(*            lw0_pi_d0_of (d # 1), n_sel(q) = 20 * S (Pos.to_nat d) + 23; via reduced height *)
(*            h(q) = S (Pos.to_nat (Qden (Qred q))) also the bridge n_sel(Qred q) = 20 * h(q) *)
(*            + 23 and 2 * n_sel + 2 = 40*h+48; monotone face in the raw denominator; exact   *)
(*            tables at h = 2..12 and spot 6/4 (raw 123, reduced 83, height 3).               *)
(* Dependencies. LW0PiIrrational (lw0_n_select :5594, lw0_pi_d0_of :9686),   *)
(*            LW1PiMeasure (lw1m_height :52), LW0LeibWindow (leiblw_Id :66), *)
(*            S01_BaseRing (NatLe :88, NatLe_lift :106),                     *)
(*            S02_CauchyComplete (QeqT :227, qeq_imp_qeqT :233); Stdlib QArith/ZArith/Arith/Lia. *)
(* References. Statement names carried from the upstream same-named module;  *)
(*            carrier faces re-anchored to the Set carriers leiblw_Id /      *)
(*            QeqT / NatLe of this tree (Niven 1947 selection level).        *)
(* Constructivity. Every conclusion face is Set-carried: equalities on leiblw_Id, the Q       *)
(*            equality on QeqT, the order face on NatLe; Prop appears only in decidable       *)
(*            arithmetic premises and proof bodies, consumed via monomorphic bridges          *)
(*            NatLe_lift/qeq_imp_qeqT and the two local nat specializations                   *)
(*            piu1864_nat_eq_id/piu1864_nat_id_eq, no generic lemma on an extraction face.    *)
(*            Axiom-free, no classical logic; theorems close with Defined (witnesses          *)
(*            transparent, no Qed); vm_compute confined to the two concrete tables.           *)
(* Build.     rocq c -native-compiler no -q -Q <ConstructiveWorld_Live> ""  *)
(*            leibsep_nsel_h_coupling.v (single shot).                       *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround.
From Stdlib Require Import ZArith.ZArith Arith.Arith Lia.
Require Import LW0LeibWindow.
Require Import S01_BaseRing.
Require Import LW0PiIrrational.
Require Import LW1PiMeasure.
Require Import S02_CauchyComplete.

(* ------------------------------------------------------------------ *)
(* Section 1. The n_sel expression and its kernel face.                *)
(* ------------------------------------------------------------------ *)

Definition piu1864_nsel (q : Q) : nat :=
  (lw0_n_select (10 * lw0_pi_d0_of ((Z.pos (Qden q) # 1)%Q)) 0 + 1)%nat.

(* The kernel face: the raw expression equals the named function, at the   *)
(* Set-level identity carrier.                                             *)
Lemma piu1864_nsel_kernel_face : forall q : Q,
  leiblw_Id ((lw0_n_select (10 * lw0_pi_d0_of ((Z.pos (Qden q) # 1)%Q)) 0 + 1)%nat)
            (piu1864_nsel q).
Proof. intros q. unfold piu1864_nsel. apply leiblw_id_intro. Defined.

(* ------------------------------------------------------------------ *)
(* Section 2. Monomorphic carrier bridges for the nat closed-form faces. *)
(*   Local nat specializations of the Set identity family, built so     *)
(*   that no generic lemma is consumed on an extraction face.           *)
(* ------------------------------------------------------------------ *)

Definition piu1864_nat_eq_id (x y : nat) (H : x = y) : leiblw_Id x y :=
  match H with eq_refl => leiblw_id_intro x end.

Definition piu1864_nat_id_eq (x y : nat) (H : leiblw_Id x y) : x = y :=
  match H in leiblw_Id _ b return x = b with leiblw_id_intro _ => eq_refl end.

(* ------------------------------------------------------------------ *)
(* Section 3. Qabs/Qceiling closed forms on positive integers: the d0   *)
(*   absorption kernel.                                                 *)
(* ------------------------------------------------------------------ *)

Lemma piu1864_qabs_pos_int : forall d : positive,
  QeqT (Qabs ((Z.pos d # 1)%Q)) ((Z.pos d # 1)%Q).
Proof. intros d. apply qeq_imp_qeqT. reflexivity. Defined.

Lemma piu1864_qceiling_pos_int : forall d : positive,
  leiblw_Id (Qceiling ((Z.pos d # 1)%Q)) (Z.pos d).
Proof.
  intros d. unfold Qceiling, Qfloor.
  change (Qopp ((Z.pos d # 1)%Q)) with ((Z.neg d # 1)%Q).
  cbv beta iota.
  rewrite Z.div_1_r.
  apply leiblw_id_intro.
Defined.

(* The d0 absorption kernel: the threshold of the positive integer       *)
(* d # 1 is the successor of the denominator digit, d0 = S (Pos.to_nat d). *)
Lemma piu1864_d0_of_pos_int : forall d : positive,
  leiblw_Id (lw0_pi_d0_of ((Z.pos d # 1)%Q)) (Datatypes.S (Pos.to_nat d)).
Proof.
  intros d.
  assert (Hraw : lw0_pi_d0_of ((Z.pos d # 1)%Q) = Datatypes.S (Pos.to_nat d)).
  { unfold lw0_pi_d0_of.
    assert (Habs : Qabs ((Z.pos d # 1)%Q) = (Z.pos d # 1)%Q) by reflexivity.
    assert (Hceil : Qceiling ((Z.pos d # 1)%Q) = Z.pos d)
      by (unfold Qceiling, Qfloor;
          change (Qopp ((Z.pos d # 1)%Q)) with ((Z.neg d # 1)%Q);
          cbv beta iota; rewrite Z.div_1_r; reflexivity).
    rewrite Habs, Hceil.
    assert (Hz : (0 <= Z.pos d)%Z) by (apply Z.lt_le_incl; apply Pos2Z.is_pos).
    rewrite (Z2Nat.inj_succ (Z.pos d) Hz).
    rewrite Z2Nat.inj_pos.
    reflexivity. }
  exact (piu1864_nat_eq_id _ _ Hraw).
Defined.

(* ------------------------------------------------------------------ *)
(* Section 4. The closed form of n_sel and the height bridge.           *)
(* ------------------------------------------------------------------ *)

Lemma piu1864_nsel_of_d0 : forall d0 : nat,
  (1 <= d0)%nat ->
  leiblw_Id ((lw0_n_select (10 * d0) 0 + 1)%nat) ((20 * d0 + 23)%nat).
Proof.
  intros d0 Hd. apply piu1864_nat_eq_id.
  unfold lw0_n_select. lia.
Defined.

Lemma piu1864_nsel_qden : forall q : Q,
  leiblw_Id (piu1864_nsel q)
            ((20 * Datatypes.S (Pos.to_nat (Qden q)) + 23)%nat).
Proof.
  intros q. unfold piu1864_nsel.
  rewrite (piu1864_nat_id_eq _ _ (piu1864_d0_of_pos_int (Qden q))).
  apply piu1864_nat_eq_id.
  unfold lw0_n_select.
  pose proof (Pos2Nat.is_pos (Qden q)).
  lia.
Defined.

(* The height bridge: no Qred idempotence is needed; the raw denominator  *)
(* of Qred q is the reduced denominator of q.                             *)
Lemma piu1864_nsel_height : forall q : Q,
  leiblw_Id (piu1864_nsel (Qred q)) ((20 * lw1m_height q + 23)%nat).
Proof. intros q. unfold lw1m_height. exact (piu1864_nsel_qden (Qred q)). Defined.

(* ------------------------------------------------------------------ *)
(* Section 5. The monotone face and the doubled face.                   *)
(* ------------------------------------------------------------------ *)

Lemma piu1864_nsel_mono_qden : forall p q : Q,
  (Qden p <= Qden q)%positive -> NatLe (piu1864_nsel p) (piu1864_nsel q).
Proof.
  intros p q Hpq.
  pose proof (piu1864_nat_id_eq _ _ (piu1864_nsel_qden p)) as Hp.
  pose proof (piu1864_nat_id_eq _ _ (piu1864_nsel_qden q)) as Hq.
  pose proof (proj1 (Pos2Nat.inj_le _ _) Hpq) as Hle.
  apply NatLe_lift.
  rewrite Hp, Hq.
  lia.
Defined.

Lemma piu1864_two_nsel_qden : forall q : Q,
  leiblw_Id ((2 * piu1864_nsel q + 2)%nat)
            ((40 * Datatypes.S (Pos.to_nat (Qden q)) + 48)%nat).
Proof.
  intros q. apply piu1864_nat_eq_id.
  pose proof (piu1864_nat_id_eq _ _ (piu1864_nsel_qden q)) as H.
  rewrite H. lia.
Defined.

Lemma piu1864_two_nsel_height : forall q : Q,
  leiblw_Id ((2 * piu1864_nsel (Qred q) + 2)%nat)
            ((40 * lw1m_height q + 48)%nat).
Proof.
  intros q. apply piu1864_nat_eq_id.
  rewrite (piu1864_nat_id_eq _ _ (piu1864_nsel_height q)). lia.
Defined.

(* ------------------------------------------------------------------ *)
(* Section 6. Exact comparison tables: h = 2..12 and the Qred spot 6/4. *)
(* ------------------------------------------------------------------ *)

Lemma piu1864_nsel_table :
  And (leiblw_Id (piu1864_nsel ((1 # 1)%Q)) 63%nat)
  (And (leiblw_Id (piu1864_nsel ((1 # 2)%Q)) 83%nat)
  (And (leiblw_Id (piu1864_nsel ((1 # 3)%Q)) 103%nat)
  (And (leiblw_Id (piu1864_nsel ((1 # 4)%Q)) 123%nat)
  (And (leiblw_Id (piu1864_nsel ((1 # 5)%Q)) 143%nat)
  (And (leiblw_Id (piu1864_nsel ((1 # 6)%Q)) 163%nat)
  (And (leiblw_Id (piu1864_nsel ((1 # 7)%Q)) 183%nat)
  (And (leiblw_Id (piu1864_nsel ((1 # 8)%Q)) 203%nat)
  (And (leiblw_Id (piu1864_nsel ((1 # 9)%Q)) 223%nat)
  (And (leiblw_Id (piu1864_nsel ((1 # 10)%Q)) 243%nat)
       (leiblw_Id (piu1864_nsel ((1 # 11)%Q)) 263%nat)))))))))).
Proof. repeat split; vm_compute; apply leiblw_id_intro. Defined.

(* Non-reduced spot 6/4: the raw face and the height bridge diverge       *)
(* (raw denominator 4 gives 123; the reduced denominator 2 gives 83).     *)
Lemma piu1864_nsel_qred_spot :
  And (leiblw_Id (piu1864_nsel ((6 # 4)%Q)) 123%nat)
  (And (leiblw_Id (piu1864_nsel (Qred ((6 # 4)%Q))) 83%nat)
       (leiblw_Id (piu1864_nsel (Qred ((6 # 4)%Q)))
                  (20 * lw1m_height ((6 # 4)%Q) + 23)%nat)).
Proof. repeat split; vm_compute; apply leiblw_id_intro. Defined.

(* ------------------------------------------------------------------ *)
(* Section 7. Assumption audit: one line per statement face.            *)
(* ------------------------------------------------------------------ *)

Print Assumptions piu1864_nsel.
Print Assumptions piu1864_nsel_kernel_face.
Print Assumptions piu1864_nat_eq_id.
Print Assumptions piu1864_nat_id_eq.
Print Assumptions piu1864_qabs_pos_int.
Print Assumptions piu1864_qceiling_pos_int.
Print Assumptions piu1864_d0_of_pos_int.
Print Assumptions piu1864_nsel_of_d0.
Print Assumptions piu1864_nsel_qden.
Print Assumptions piu1864_nsel_height.
Print Assumptions piu1864_nsel_mono_qden.
Print Assumptions piu1864_two_nsel_qden.
Print Assumptions piu1864_two_nsel_height.
Print Assumptions piu1864_nsel_table.
Print Assumptions piu1864_nsel_qred_spot.
