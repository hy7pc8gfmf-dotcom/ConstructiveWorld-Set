(* zt96__..._s03_sb_coq_probe_input.v - return-package statement face, repair43 batch. *)
(* Mission. Probe-input mirror of the cast faces: eleven tau-window band and witness
   statements for the canonical statement-face probe; every statement text is kept
   verbatim from the prior batch and each is closed with a constructive proof. *)
(* Dependencies. Stdlib ZArith, List, QArith and Lia; the dep-sb sibling modules
   Require this stem for sb_chain33_compose, sb_tau_transcription and sb_tau_shape. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted. *)
(* Build. coqc -Q ConstructiveWorld_Live "" <this-file>.v *)
(* References. repair-triage.json row, nested-proof class; the sibling face set
   work/zt96/s03-sb-coq_sb_enumerate_faces.v in the return package. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import QArith.
From Stdlib Require Import Lia.

(* Helper: the witness rational sits inside the decimal-33 window (closed check). *)
Lemma sb_witness_in_band33 :
  ((7103205334137001727505773422810327 # (10 ^ 33)%positive)%Q
   <= (202657443708768877 # 28530421714662509)%Q)%Q
  /\ ((202657443708768877 # 28530421714662509)%Q
      < ((7103205334137001727505773422810327 + 1)
         # (10 ^ 33)%positive)%Q)%Q.
Proof.
  assert (Hw1 : (7103205334137001727505773422810327 * Z.pos 28530421714662509
                 <= 202657443708768877 * 1000000000000000000000000000000000)%Z) by lia.
  assert (Hw2 : (202657443708768877 * 1000000000000000000000000000000000
                 < (7103205334137001727505773422810327 + 1) * Z.pos 28530421714662509)%Z) by lia.
  split; [exact Hw1 | exact Hw2].
Qed.

(* Helper: constructive Bezout pair for the witness numerator and denominator. *)
Lemma sb_bezout_band33_witness :
  exists u v : Z,
    (u * 202657443708768877 + v * 28530421714662509)%Z = 1%Z.
Proof.
  exists (-9900749558932363)%Z. exists 70327057078962928%Z.
  vm_compute. reflexivity.
Qed.
Theorem sb_chain33_compose :
  (7103205334137001727505773422810327
   = 71032053341370017275057734228103 * 100 + 27)%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem sb_band31_prefix :
  ((71032053341370017275057734228103 # (10 ^ 31)%positive)%Q
   <= (7103205334137001727505773422810327 # (10 ^ 33)%positive)%Q)%Q
  /\ ((7103205334137001727505773422810327 # (10 ^ 33)%positive)%Q
      < ((71032053341370017275057734228103 + 1)
         # (10 ^ 31)%positive)%Q)%Q.
Proof.
  assert (Hb : (71032053341370017275057734228103
                * 1000000000000000000000000000000000
                <= 7103205334137001727505773422810327
                * 10000000000000000000000000000000)%Z) by lia.
  assert (Hc : (7103205334137001727505773422810327
                * 10000000000000000000000000000000
                < (71032053341370017275057734228103 + 1)
                * 1000000000000000000000000000000000)%Z) by lia.
  split; [exact Hb | exact Hc].
Qed.

Theorem sb_tau_transcription :
  (28530421714662509 = 28530421714662509)%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem sb_tau_shape :
  (Z.odd 28530421714662509 = true)
  /\ (28530421714662509 mod 5 = 4)%Z.
Proof. split; vm_compute; reflexivity. Qed.

Theorem sb_witness_face :
  (Qred (202657443708768877 # 28530421714662509)%Q
   = (202657443708768877 # 28530421714662509)%Q)%Q
  /\ (((7103205334137001727505773422810327 # (10 ^ 33)%positive)%Q
       <= (202657443708768877 # 28530421714662509)%Q)%Q
      /\ ((202657443708768877 # 28530421714662509)%Q
          < ((7103205334137001727505773422810327 + 1)
             # (10 ^ 33)%positive)%Q)%Q)
  /\ (28530421714662509 = 28530421714662509)%Z
  /\ (Z.pos 28530421714662509 = 28530421714662509)%Z.
Proof.
  split.
  - vm_compute. reflexivity.
  - split.
    + split.
      * assert (Hw1 : (7103205334137001727505773422810327 * Z.pos 28530421714662509
                       <= 202657443708768877 * 1000000000000000000000000000000000)%Z) by lia.
        exact Hw1.
      * assert (Hw2 : (202657443708768877 * 1000000000000000000000000000000000
                       < (7103205334137001727505773422810327 + 1) * Z.pos 28530421714662509)%Z) by lia.
        exact Hw2.
    + split.
      * vm_compute. reflexivity.
      * vm_compute. reflexivity.
Qed.

Theorem sb_witness_46dp_band :
  ((71032053341370017275057734228103277434585821130 # (10 ^ 46)%positive)%Q
   <= (202657443708768877 # 28530421714662509)%Q)%Q
  /\ ((202657443708768877 # 28530421714662509)%Q
      < ((71032053341370017275057734228103277434585821130 + 1)
         # (10 ^ 46)%positive)%Q)%Q.
Proof.
  assert (Hb : (71032053341370017275057734228103277434585821130
                * Z.pos 28530421714662509
                <= 202657443708768877 * 10000000000000000000000000000000000000000000000)%Z) by lia.
  assert (Hc : (202657443708768877 * 10000000000000000000000000000000000000000000000
                < (71032053341370017275057734228103277434585821130 + 1)
                * Z.pos 28530421714662509)%Z) by lia.
  split; [exact Hb | exact Hc].
Qed.
Theorem sb_farey_window_unique :
  forall q r : Q,
    ((7103205334137001727505773422810327 # (10 ^ 33)%positive)%Q <= q)%Q ->
    (q < ((7103205334137001727505773422810327 + 1)
          # (10 ^ 33)%positive)%Q)%Q ->
    ((7103205334137001727505773422810327 # (10 ^ 33)%positive)%Q <= r)%Q ->
    (r < ((7103205334137001727505773422810327 + 1)
          # (10 ^ 33)%positive)%Q)%Q ->
    (Z.pos (Qden q) <= 28530421714662509)%Z ->
    (Z.pos (Qden r) <= 28530421714662509)%Z ->
    q == r.
Proof.
  intros q r H1 H2 H3 H4 H5 H6.
  destruct q as [nq dq]. destruct r as [nr dr].
  change ((7103205334137001727505773422810327 * Z.pos dq
           <= nq * 1000000000000000000000000000000000)%Z) in H1.
  change ((nq * 1000000000000000000000000000000000
           < (7103205334137001727505773422810327 + 1) * Z.pos dq)%Z) in H2.
  change ((7103205334137001727505773422810327 * Z.pos dr
           <= nr * 1000000000000000000000000000000000)%Z) in H3.
  change ((nr * 1000000000000000000000000000000000
           < (7103205334137001727505773422810327 + 1) * Z.pos dr)%Z) in H4.
  change ((nq * Z.pos dr)%Z = (nr * Z.pos dq)%Z).
  destruct (Z.eq_dec (nq * Z.pos dr) (nr * Z.pos dq)) as [Heq | Hne].
  - exact Heq.
  - exfalso.
    assert (HPdq : (0 < Z.pos dq)%Z) by (destruct dq; simpl; lia).
    assert (HPdr : (0 < Z.pos dr)%Z) by (destruct dr; simpl; lia).
    assert (HT : (28530421714662509 * 28530421714662509
                  < 1000000000000000000000000000000000)%Z) by lia.
    destruct (Z_lt_le_dec (nr * Z.pos dq) (nq * Z.pos dr)) as [Hlt | Hge].
    + assert (K1 : (nq * 1000000000000000000000000000000000 * Z.pos dr
                    < (7103205334137001727505773422810327 + 1) * Z.pos dq * Z.pos dr)%Z)
        by (apply Z.mul_lt_mono_pos_r; [exact HPdr | exact H2]).
      assert (K2 : (7103205334137001727505773422810327 * Z.pos dr * Z.pos dq
                    <= nr * 1000000000000000000000000000000000 * Z.pos dq)%Z)
        by (apply Z.mul_le_mono_pos_r; [exact HPdq | exact H3]).
      assert (K3 : (nq * 1000000000000000000000000000000000 * Z.pos dr
                    < nr * 1000000000000000000000000000000000 * Z.pos dq
                    + Z.pos dq * Z.pos dr)%Z) by lia.
      assert (KS1 : (Z.pos dq * Z.pos dr
                     <= 28530421714662509 * Z.pos dr)%Z)
        by (apply Z.mul_le_mono_pos_r; [exact HPdr | exact H5]).
      assert (KS2 : (Z.pos dr * 28530421714662509
                     <= 28530421714662509 * 28530421714662509)%Z)
        by (apply Z.mul_le_mono_pos_r; [lia | exact H6]).
      assert (K6 : (Z.pos dq * Z.pos dr
                    <= 28530421714662509 * 28530421714662509)%Z) by lia.
      assert (K7 : (1 * 1000000000000000000000000000000000
                    <= (nq * Z.pos dr - nr * Z.pos dq)
                       * 1000000000000000000000000000000000)%Z)
        by (apply Z.mul_le_mono_pos_r; [lia | lia]).
      lia.
    + assert (K1 : (nr * 1000000000000000000000000000000000 * Z.pos dq
                    < (7103205334137001727505773422810327 + 1) * Z.pos dr * Z.pos dq)%Z)
        by (apply Z.mul_lt_mono_pos_r; [exact HPdq | exact H4]).
      assert (K2 : (7103205334137001727505773422810327 * Z.pos dq * Z.pos dr
                    <= nq * 1000000000000000000000000000000000 * Z.pos dr)%Z)
        by (apply Z.mul_le_mono_pos_r; [exact HPdr | exact H1]).
      assert (K3 : (nr * 1000000000000000000000000000000000 * Z.pos dq
                    < nq * 1000000000000000000000000000000000 * Z.pos dr
                    + Z.pos dq * Z.pos dr)%Z) by lia.
      assert (KS1 : (Z.pos dq * Z.pos dr
                     <= 28530421714662509 * Z.pos dr)%Z)
        by (apply Z.mul_le_mono_pos_r; [exact HPdr | exact H5]).
      assert (KS2 : (Z.pos dr * 28530421714662509
                     <= 28530421714662509 * 28530421714662509)%Z)
        by (apply Z.mul_le_mono_pos_r; [lia | exact H6]).
      assert (K6 : (Z.pos dq * Z.pos dr
                    <= 28530421714662509 * 28530421714662509)%Z) by lia.
      assert (K7 : (1 * 1000000000000000000000000000000000
                    <= (nr * Z.pos dq - nq * Z.pos dr)
                       * 1000000000000000000000000000000000)%Z)
        by (apply Z.mul_le_mono_pos_r; [lia | lia]).
      lia.
Qed.
Theorem sb_tau_hard_bound :
  forall q : Q,
    ((7103205334137001727505773422810327 # (10 ^ 33)%positive)%Q <= q)%Q ->
    (q < ((7103205334137001727505773422810327 + 1)
          # (10 ^ 33)%positive)%Q)%Q ->
    (Z.pos (Qden q) >= 28530421714662509)%Z.
Proof.
  intros q H1 H2.
  destruct (Z_le_gt_dec (Z.pos (Qden q)) 28530421714662509) as [Hle | Hgt].
  - destruct (sb_witness_in_band33) as [W1 W2].
    pose proof (sb_farey_window_unique q
                  (202657443708768877 # 28530421714662509)%Q
                  H1 H2 W1 W2 Hle (Z.le_refl _)) as Hq.
    destruct q as [nq dq].
    change (Z.pos dq >= 28530421714662509)%Z.
    change ((nq * Z.pos 28530421714662509)%Z
            = (202657443708768877 * Z.pos dq)%Z) in Hq.
    destruct (sb_bezout_band33_witness) as [u [v HB]].
    change ((7103205334137001727505773422810327 * Z.pos dq
             <= nq * 1000000000000000000000000000000000)%Z) in H1.
    assert (HPdq : (0 < Z.pos dq)%Z) by (destruct dq; simpl; lia).
    assert (HPD : (0 < 28530421714662509)%Z) by lia.
    assert (HQpos : (0 < nq * Z.pos 28530421714662509)%Z) by (rewrite Hq; lia).
    assert (HPnq : (0 < nq)%Z)
      by (apply (proj2 (Z.mul_lt_mono_pos_l 28530421714662509 0 nq HPD)); lia).
    assert (Hv : (v * (nq * Z.pos 28530421714662509)
                  = v * (202657443708768877 * Z.pos dq))%Z)
      by (rewrite Hq; reflexivity).
    assert (Hs : (nq = 202657443708768877 * (u * nq + v * Z.pos dq))%Z).
    { rewrite <- (Z.mul_1_r nq) at 1. rewrite <- HB. ring_simplify. lia. }
    assert (Ht0 : (0 < u * nq + v * Z.pos dq)%Z).
    { apply (proj2 (Z.mul_lt_mono_pos_l 202657443708768877 0 (u * nq + v * Z.pos dq) HPD)).
      rewrite <- Hs. lia. }
    assert (Ht1 : (1 <= u * nq + v * Z.pos dq)%Z) by lia.
    rewrite Hs in Hq.
    assert (Hdq2 : (Z.pos dq = (u * nq + v * Z.pos dq)
                   * Z.pos 28530421714662509)%Z) by lia.
    rewrite Hdq2. lia.
  - lia.
Qed.

Theorem sb_direct_scan_empty :
  forall q : Q,
    ((7103205334137001727505773422810327 # (10 ^ 33)%positive)%Q <= q)%Q ->
    (q < ((7103205334137001727505773422810327 + 1)
          # (10 ^ 33)%positive)%Q)%Q ->
    (Z.pos (Qden q) > 10000000)%Z.
Proof.
  intros q H1 H2.
  pose proof (sb_tau_hard_bound q H1 H2) as HB.
  assert (HT : (10000000 < 28530421714662509)%Z) by lia.
  lia.
Qed.

Theorem sb_witness_min_unique :
  forall sigma : Z,
    ((7103205334137001727505773422810327 # (10 ^ 33)%positive)%Q
     <= (sigma # 28530421714662509)%Q)%Q ->
    ((sigma # 28530421714662509)%Q
     < ((7103205334137001727505773422810327 + 1)
        # (10 ^ 33)%positive)%Q)%Q ->
    sigma = (202657443708768877)%Z.
Proof.
  intros sigma H1 H2.
  destruct (sb_witness_in_band33) as [W1 W2].
  pose proof (sb_farey_window_unique (sigma # 28530421714662509)%Q
                (202657443708768877 # 28530421714662509)%Q
                H1 H2 W1 W2 (Z.le_refl _) (Z.le_refl _)) as Hq.
  change ((sigma * Z.pos 28530421714662509)%Z
          = (202657443708768877 * Z.pos 28530421714662509)%Z) in Hq.
  lia.
Qed.

Theorem sb_witness_not_in_shifted_band :
  ~ ((((7103205334137001727505773422810327 + 1) # (10 ^ 33)%positive)%Q
      <= (202657443708768877 # 28530421714662509)%Q)%Q
     /\ ((202657443708768877 # 28530421714662509)%Q
         < ((7103205334137001727505773422810327 + 2)
            # (10 ^ 33)%positive)%Q)%Q).
Proof.
  intro H. destruct H as [H1 H2]. exfalso.
  change (((7103205334137001727505773422810327 + 1) * Z.pos 28530421714662509
           <= 202657443708768877 * 1000000000000000000000000000000000)%Z) in H1.
  lia.
Qed.
