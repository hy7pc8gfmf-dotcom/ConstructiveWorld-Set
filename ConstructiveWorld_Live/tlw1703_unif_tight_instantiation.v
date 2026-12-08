(* ===============================================================================================*)
(* Mission. Uniform tight upper bound for a rebased bounded search: for a power-law distance      *)
(* certificate family crt with constants C0 > 0, exponent alpha, lower bound C0 / h(q)^alpha <=   *)
(* crt q (h := lw1m_height), the search stop point of any kernel family ck at q stays below both  *)
(* the certificate window level S (pie_modulus (crt q / 2)) and the uniform conversion bound S    *)
(* (Z.to_nat (Qceiling ((8 / C0) * h^alpha))).                                                    *)
(* Dependencies. Stdlib QArith/Qabs/Qround/Bool/Arith/Lia/List/Qring; S01_BaseRing                *)
(* (Id/NatLe/NatLe_lift/NatLe_drop); S02_CauchyComplete (QleT'_to_Qle); S03_QExp (q_pow);         *)
(* PiEnvelope (pie_modulus :603, QltT' :52, Qlt_to_QltT' :57); LW0LeibWindow (leiblw_Id/id_intro);*)
(* LW5SepComplexity (lw5n_modulus_antitone :754, lw5n_qltT'_qlt :61); LW1PiMeasure (lw1m_height   *)
(* :52, lw1m_dist_pt :187, lw1m_snq_pos :210); tlw1448_rebase (bexp :40, nsep_rebase :44, _bound  *)
(* :52, _least :74); tlw1448_transfer; tlw1448_l2escape (l2_escape :52); pdt_tan_table (tanU :144,*)
(* tanU_anchor_3 :522, pdt_decay_premise :650-661).                                               *)
(* References. LW5SepComplexity :754/:61; PiEnvelope :603/:52/:57; LW1PiMeasure :52/:187/:210;    *)
(* tlw1448_rebase :40-74; l2escape :52; pdt_tan_table :522/:650-661.                              *)
(* Constructivity. All statement faces Set-carried (conclusions NatLe/bid; premises in decidable  *)
(* Set form QltT'/QleT'/lw1m_dist_pt). The kernel family is an explicit Set-carried argument      *)
(* (landed tlw1448 pattern); section premises discharge at close, zero open assumptions. Prop     *)
(* reasoning stays in proof bodies; Definitions transparent; Qed only on the pure-Prop bridge     *)
(* qpow_pos; Set lemmas Defined; zero axioms; the tail audits every lemma with Print Assumptions. *)
(* Build. rocq c -native-compiler no -q -Q <this directory> "" tlw1703_unif_tight_instantiation.v *)
(* ===============================================================================================*)

From Stdlib Require Import QArith.QArith QArith.Qabs QArith.Qround Bool.Bool Arith.Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.
From Stdlib Require Import Qring.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import PiEnvelope.
Require Import LW0LeibWindow.
Require Import LW5SepComplexity.
Require Import LW1PiMeasure.
Require Import tlw1448_rebase.
Require Import tlw1448_transfer.
Require Import tlw1448_l2escape.
Require Import pdt_tan_table.

Section UnifTightInstantiation.

Variable ck : Q -> Q.     (* kernel family (explicit Set-carried argument) *)
Variable C0 : Q.          (* uniform constant *)
Variable alpha : nat.     (* power-law exponent *)
Variable crt : Q -> Q.    (* power-law distance certificate family q |-> crt q *)

(* Certificate premise interface, four branches, all Set-carried: *)
Hypothesis HC0_pos : QltT' 0 C0.
Hypothesis Hcrt_pos : forall q : Q, QltT' 0 (crt q).
Hypothesis Hcrt_dist : forall q : Q, lw1m_dist_pt q (crt q).
(* Uniform power-law lower bound: C0 / h(q)^alpha <= crt q. *)
Hypothesis Hcert_pow : forall q : Q,
  QleT' ((C0 / q_pow ((Z.of_nat (lw1m_height q) # 1)%Q) alpha)%Q) (crt q).

(* Uniform conversion bound: U(C0, alpha, h) := S (Z.to_nat (Qceiling ((8 / C0) * h^alpha))). *)
Definition tlw1703_unif_bpow_c (C0 : Q) (alpha : nat) (h : nat) : nat :=
  Datatypes.S (Z.to_nat
    (Qceiling ((8 / C0 * q_pow ((Z.of_nat h # 1)%Q) alpha)%Q))).

(* Prop proof bridge: strict positivity of q_pow (Qlt face,Qed-eligible). *)
Lemma tlw1703_unif_qpow_pos : forall (x : Q) (n : nat),
  Qlt 0 x -> Qlt 0 (q_pow x n).
Proof.
  intros x n Hx.
  induction n as [|n IH].
  - unfold Qlt. cbn [q_pow Qnum Qden]. lia.
  - cbn [q_pow]. apply (Qmult_lt_0_compat x (q_pow x n)).
    + exact Hx.
    + exact IH.
Qed.

(* Id-to-leiblw one-line bridge: l2_escape conclusion face feeds rebase_least. *)
Lemma tlw1703_unif_id_bridge : forall (b : bool),
  Id b true -> leiblw_Id b true.
Proof.
  intros b H. destruct H. apply leiblw_id_intro.
Defined.

(* Conversion branch: the certificate window order is dominated by the
   uniform conversion bound; the radius point C0 / (2 * h^alpha) is read
   off the antitone modulus brick. *)
Lemma tlw1703_unif_modulus_le : forall q : Q,
  NatLe (pie_modulus (crt q / 2)%Q)
        (tlw1703_unif_bpow_c C0 alpha (lw1m_height q)).
Proof.
  intros q.
  assert (HC0Q : Qlt 0 C0) by (apply lw5n_qltT'_qlt; exact HC0_pos).
  assert (Hc : Qlt 0 (crt q)) by (apply lw5n_qltT'_qlt; exact (Hcrt_pos q)).
  assert (Hh1T : QltT' 0 ((Z.of_nat (lw1m_height q) # 1)%Q)).
  { unfold lw1m_height. apply lw1m_snq_pos. }
  assert (Hh1 : Qlt 0 ((Z.of_nat (lw1m_height q) # 1)%Q))
    by (apply lw5n_qltT'_qlt; exact Hh1T).
  assert (HhpQ : Qlt 0 (q_pow ((Z.of_nat (lw1m_height q) # 1)%Q) alpha)).
  { apply tlw1703_unif_qpow_pos. exact Hh1. }
  assert (Hhp : QltT' 0 (q_pow ((Z.of_nat (lw1m_height q) # 1)%Q) alpha))
    by (apply Qlt_to_QltT'; exact HhpQ).
  pose proof (Hcert_pow q) as Hpow.
  apply QleT'_to_Qle in Hpow.
  (* Radius point c' := C0 / (2 * h^alpha); positivity on both sides. *)
  assert (Hc'pos : QltT' 0 (C0 / (2 * q_pow ((Z.of_nat (lw1m_height q) # 1)%Q) alpha)%Q)).
  { apply Qlt_to_QltT'. unfold Qdiv.
    apply (Qmult_lt_0_compat C0
             (Qinv (2 * q_pow ((Z.of_nat (lw1m_height q) # 1)%Q) alpha)%Q)).
    - exact HC0Q.
    - apply Qinv_lt_0_compat.
      apply (Qmult_lt_0_compat 2
               (q_pow ((Z.of_nat (lw1m_height q) # 1)%Q) alpha)).
      + unfold Qlt. cbn [Qnum Qden]. lia.
      + exact HhpQ. }
  assert (Hhalfpos : QltT' 0 (crt q / 2)%Q).
  { apply Qlt_to_QltT'. unfold Qdiv.
    apply (Qmult_lt_0_compat (crt q) (Qinv 2)).
    - exact Hc.
    - apply Qinv_lt_0_compat. unfold Qlt. cbn [Qnum Qden]. lia. }
  (* c' <= crt q / 2: scale C0 / h^alpha <= crt q by 1/2 on the right. *)
  assert (Hle : Qle (C0 / (2 * q_pow ((Z.of_nat (lw1m_height q) # 1)%Q) alpha)%Q)
                    (crt q / 2)%Q).
  { assert (HhalfQ : Qlt 0 (1 # 2)%Q) by (unfold Qlt; cbn [Qnum Qden]; lia).
    assert (Hr1 : ((C0 / q_pow ((Z.of_nat (lw1m_height q) # 1)%Q) alpha) * (1 # 2))%Q
                  == (C0 / (2 * q_pow ((Z.of_nat (lw1m_height q) # 1)%Q) alpha))%Q).
    { unfold Qdiv. field.
      intro Hzz. apply (Qlt_not_eq 0 (q_pow ((Z.of_nat (lw1m_height q) # 1)%Q) alpha) HhpQ).
      exact (Qeq_sym _ _ Hzz). }
    assert (Hr2 : (crt q * (1 # 2))%Q == (crt q / 2)%Q)
      by (unfold Qdiv; field).
    assert (Hm : Qle ((C0 / q_pow ((Z.of_nat (lw1m_height q) # 1)%Q) alpha)%Q * (1 # 2))
                     (crt q * (1 # 2))).
    { apply (Qmult_le_compat_r
               (C0 / q_pow ((Z.of_nat (lw1m_height q) # 1)%Q) alpha)%Q
               (crt q) (1 # 2)).
      - exact Hpow.
      - apply Qlt_le_weak. exact HhalfQ. }
    rewrite Hr1, Hr2 in Hm.
    exact Hm. }
  (* Antitone main chain. *)
  pose proof (lw5n_modulus_antitone (crt q / 2)%Q
               (C0 / (2 * q_pow ((Z.of_nat (lw1m_height q) # 1)%Q) alpha)%Q)
               Hhalfpos Hc'pos (Qle_to_QleT' _ _ Hle)) as Hanti.
  unfold tlw1703_unif_bpow_c.
  unfold pie_modulus in Hanti.
  assert (Heq : (4 / (C0 / (2 * q_pow ((Z.of_nat (lw1m_height q) # 1)%Q) alpha)%Q))%Q
                == ((8 / C0) * q_pow ((Z.of_nat (lw1m_height q) # 1)%Q) alpha)%Q).
  { unfold Qdiv. field.
    split.
    - intro Hzz. apply (Qlt_not_eq 0 C0 HC0Q). exact (Qeq_sym _ _ Hzz).
    - intro Hzz. apply (Qlt_not_eq 0 (q_pow ((Z.of_nat (lw1m_height q) # 1)%Q) alpha) HhpQ).
      exact (Qeq_sym _ _ Hzz). }
  (* Ceiling transport: 4 / c' and (8 / C0) * h^alpha are Qeq-equal, and
     Qceiling respects Qeq by monotonicity applied on both sides. *)
  pose proof (Qeq_sym _ _ Heq) as Heqsym.
  assert (Hceil : (Qceiling (4 / (C0 / (2 * q_pow ((Z.of_nat (lw1m_height q) # 1)%Q) alpha)%Q)%Q)
                 = Qceiling ((8 / C0) * q_pow ((Z.of_nat (lw1m_height q) # 1)%Q) alpha)%Q)%Z).
  { apply Z.le_antisymm.
    - apply Qceiling_resp_le. unfold Qle. unfold Qeq in Heq. lia.
    - apply Qceiling_resp_le. unfold Qle. unfold Qeq in Heqsym. lia. }
  rewrite Hceil in Hanti.
  exact Hanti.
Defined.

(* Main theorem: the search stop point stays at or below the certificate
   window level S (pie_modulus (crt q / 2)). *)
Theorem tlw1703_unif_tight_instantiation : forall q : Q,
  NatLe (tlw1448_nsep_rebase ck q)
        (Datatypes.S (pie_modulus (crt q / 2)%Q)).
Proof.
  intros q.
  pose proof (tlw1448_l2_escape q (crt q) (Hcrt_pos q) (Hcrt_dist q)) as Hhit.
  destruct (Nat.leb (Datatypes.S (pie_modulus (crt q / 2)%Q))
                    (tlw1448_bexp ck q)) eqn:Eleb.
  - apply Nat.leb_le in Eleb.
    exact (tlw1448_nsep_rebase_least ck q
             (Datatypes.S (pie_modulus (crt q / 2)%Q))
             (NatLe_lift _ _ Eleb)
             (tlw1703_unif_id_bridge _ Hhit)).
  - apply Nat.leb_gt in Eleb.
    pose proof (tlw1448_nsep_rebase_bound ck q) as Hb.
    apply NatLe_drop in Hb.
    exact (NatLe_lift _ _
             (Nat.le_trans (tlw1448_nsep_rebase ck q) (tlw1448_bexp ck q)
                (Datatypes.S (pie_modulus (crt q / 2)%Q))
                Hb (Nat.lt_le_incl _ _ Eleb))).
Defined.

(* Corollary: the stop point also stays below the successor of the uniform
   conversion bound, composed by successor monotonicity. *)
Corollary tlw1703_unif_rebase_le_Sbpowc : forall q : Q,
  NatLe (tlw1448_nsep_rebase ck q)
        (Datatypes.S (tlw1703_unif_bpow_c C0 alpha (lw1m_height q))).
Proof.
  intros q.
  pose proof (tlw1703_unif_tight_instantiation q) as Hmain.
  pose proof (tlw1703_unif_modulus_le q) as Hle.
  apply NatLe_drop in Hmain.
  apply NatLe_drop in Hle.
  exact (NatLe_lift _ _
           (Nat.le_trans (tlw1448_nsep_rebase ck q)
              (Datatypes.S (pie_modulus (crt q / 2)%Q))
              (Datatypes.S (tlw1703_unif_bpow_c C0 alpha (lw1m_height q)))
              Hmain (le_n_S _ _ Hle))).
Defined.

End UnifTightInstantiation.

(* Supply anchors on the tan continued-fraction table (direct references). *)
Lemma tlw1703_unif_pdt_table_anchor :
  bid (vleeq (tanU 3) (((15 # 1) :: ((-1) # 1) :: nil)%Q)) true.
Proof. exact tanU_anchor_3. Defined.

Lemma tlw1703_unif_pdt_decay_anchor :
  pdt_decay_premise 3 1 9 pdt_tan34_anchor.
Proof. exact pdt_decay_instance. Defined.

(* ---- Assumption audit (every lemma and theorem) ---- *)
Print Assumptions tlw1703_unif_qpow_pos.
Print Assumptions tlw1703_unif_id_bridge.
Print Assumptions tlw1703_unif_modulus_le.
Print Assumptions tlw1703_unif_tight_instantiation.
Print Assumptions tlw1703_unif_rebase_le_Sbpowc.
Print Assumptions tlw1703_unif_pdt_table_anchor.
Print Assumptions tlw1703_unif_pdt_decay_anchor.
