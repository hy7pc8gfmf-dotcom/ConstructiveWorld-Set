(* zt96__zt96_tautau_coqcast_20261219__work__zt96__s03_sb_coq_sb_enumerate_faces.v - return-package statement face, repair43 batch. *)
(* Mission. Carry the Stern-Brocot band enumeration transcription as      *)
(*   landed; recast wave SETCI-RSI-RECAST-001: every Prop Definition     *)
(*   recast onto a Set-carried bool twin (with iff content keeper), a    *)
(*   ground _ok bool face (with vm_compute theorem), or a certified      *)
(*   Theorem; every statement preserved. stmt_sb_enum_complete is        *)
(*   machine-refuted as quantified (Section F note); GAP-[RECAST]-[1].   *)
(* Dependencies. Imports ZArith, List, QArith, Lia; Open Scope Z_scope after QArith (Q scope opens last in that export chain); no sibling Requires. *)
(* Constructivity. Set-carried statements only; zero axioms, zero admitted. *)
(* Build. coqc -Q ConstructiveWorld_Live "" <this-file>.v, cpu_guard wrapped. *)
(* References. repair-triage.json row (import-Q); born-results.json record;   *)
(*   GAP-[ZT-96]-[1] legacy ticket below; certified proof source = the       *)
(*   sibling probe-input face (farey window / tau hard bound / direct scan / *)
(*   witness min unique / not-in-shifted band), ported verbatim over the     *)
(*   recast carriers.                                                        *)
(* ===================================================================== *)
(* Legacy provenance (prior batch, seat s03-sb-coq), compressed;         *)
(* paths-not-contents: full transcription at work/zt96/findings/         *)
(* s03-sb-coq.md. SB exhaustive-enumeration leg: exact half-open band    *)
(* [x, x + 1/10^33), x = 33dp chain truncation; witness                  *)
(* 202657443708768877/28530421714662509; pinned: zt96 shared brief line  *)
(* 18 (tau hard bound, ZB82); ZZ2020 31dp + 33dp chain tail 27 (zt78     *)
(* s08, pins P5/P6/P7); machine legs: pins 10/10, witness 10/10, sbwalk  *)
(* 9/9 PASS. Compile-wave obligations, updated by the recast: the        *)
(* quantified faces close from the Farey-window uniqueness argument of   *)
(* the certified sibling probe-input face, NOT by computation;           *)
(* stmt_sb_enum_complete as quantified is refuted (Section F). Remaining *)
(* literal faces close by vm_compute/reflexivity.                        *)
(* ===================================================================== *)

From Coq Require Import ZArith.
From Coq Require Import List.
From Coq Require Import QArith.
From Coq Require Import Lia.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Section A. Pinned exact data (Set-carried: Z, positive, Q).         *)
(* ------------------------------------------------------------------ *)

(* ZZ2020 published 31 fractional digits, carried as "7" + digits. *)
Definition zz31_n : Z := 71032053341370017275057734228103.

(* 33dp chain truncation numerator: the band edge x = chain33/den33. *)
Definition chain33_num : Z := 7103205334137001727505773422810327.
Definition den31 : positive := (10 ^ 31)%positive.
Definition den33 : positive := (10 ^ 33)%positive.
Definition den46 : positive := (10 ^ 46)%positive.

Definition x_band : Q := (chain33_num # den33)%Q.
Definition x_band_hi : Q := ((chain33_num + 1) # den33)%Q.

(* tau hard bound (zt96 shared brief, prior batch, line 18; SB enumeration leg). *)
Definition tau_hard_bound : Z := 28530421714662509.

(* The witness produced by the SB enumeration: minimal-denominator *)
(* reduced fraction inside the band.  Q denominators are positive, *)
(* so the Z mirror and the positive mirror are both pinned and the *)
(* witness face ties them. *)
Definition sigma_w : Z := 202657443708768877.
Definition tau_w : Z := 28530421714662509.
Definition tau_w_pos : positive := 28530421714662509.
Definition witness : Q := (sigma_w # tau_w_pos)%Q.

(* 46dp truncation numerator of the witness (digits 34-46 are       *)
(* 7434585821130; corroborated exactly by witness leg W4).          *)
Definition ext46_num : Z := 71032053341370017275057734228103277434585821130.

(* Integer denominator mirror for the Z-level membership predicate. *)
Definition den33_z : Z := 1000000000000000000000000000000000.

(* Integer mirror of the positive 33dp denominator (definitional). *)
Lemma den33_mirror : den33_z = Z.pos den33.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Section B. Band membership: Set-carried decidable twins.            *)
(* Recast (wave SETCI-RSI-RECAST-001): the parameterized Prop          *)
(* predicates in_band / band_pair / shifted_band are carried by their  *)
(* decidable bool twins; the mathematical content of each predicate    *)
(* survives verbatim in the iff content-keeper theorem.  No Prop       *)
(* leakage: every decision procedure returns bool.                     *)
(* ------------------------------------------------------------------ *)

(* Spec helpers for the Q comparison bool twins. *)
Lemma Qle_bool_true : forall x y : Q, Qle_bool x y = true -> (x <= y)%Q.
Proof. intros x y H. unfold Qle_bool in H. apply Z.leb_le in H. exact H. Qed.

Lemma Qle_bool_false : forall x y : Q, Qle_bool x y = false -> (y < x)%Q.
Proof. intros x y H. unfold Qle_bool in H. apply Z.leb_gt in H. unfold Qlt. exact H. Qed.

(* Membership in the exact half-open band [x_band, x_band_hi). *)
Definition in_band_dec (q : Q) : bool :=
  andb (Qle_bool x_band q) (negb (Qle_bool x_band_hi q)).

(* Content keeper for in_band. *)
Lemma in_band_dec_iff : forall q : Q,
  in_band_dec q = true <-> (x_band <= q)%Q /\ (q < x_band_hi)%Q.
Proof.
  intros q. split.
  - intro H. unfold in_band_dec in H. apply andb_true_iff in H as [H1 H2].
    apply negb_true_iff in H2.
    split.
    + exact (Qle_bool_true _ _ H1).
    + exact (Qle_bool_false _ _ H2).
  - intros [H1 H2]. unfold in_band_dec. apply andb_true_iff. split.
    + unfold Qle_bool. apply Z.leb_le. exact H1.
    + apply negb_true_iff. unfold Qle_bool. apply Z.leb_gt. exact H2.
Qed.

(* Z-rank form of the decidable band twin: the two cross-product band  *)
(* inequalities consumed by the Farey-window arguments. *)
Lemma in_band_dec_Z : forall q : Q,
  in_band_dec q = true ->
  (chain33_num * Z.pos (Qden q) <= Qnum q * den33_z)%Z /\
  (Qnum q * den33_z < (chain33_num + 1) * Z.pos (Qden q))%Z.
Proof.
  intros q H. apply in_band_dec_iff in H as [H1 H2].
  split.
  - exact H1.
  - exact H2.
Qed.

(* Z-level membership on the numerator/denominator pair; this is the  *)
(* predicate the enumeration walk decides, at integer rank. *)
Definition band_pair_dec (s t : Z) : bool :=
  andb (Z.ltb 0 t)
       (andb (Z.leb (chain33_num * t) (s * den33_z))
             (Z.ltb (s * den33_z) ((chain33_num + 1) * t))).

(* Content keeper for band_pair. *)
Lemma band_pair_dec_iff : forall s t : Z,
  band_pair_dec s t = true <->
  (0 < t)%Z /\ (chain33_num * t <= s * den33_z)%Z /\
  (s * den33_z < (chain33_num + 1) * t)%Z.
Proof.
  intros s t. split.
  - intro H. unfold band_pair_dec in H.
    apply andb_true_iff in H as [H1 Hand].
    apply andb_true_iff in Hand as [H2 H3].
    apply Z.ltb_lt in H1. apply Z.leb_le in H2. apply Z.ltb_lt in H3.
    split; [exact H1 | split; [exact H2 | exact H3]].
  - intros [H1 [H2 H3]]. unfold band_pair_dec.
    apply andb_true_iff. split.
    + apply Z.ltb_lt. exact H1.
    + apply andb_true_iff. split.
      * apply Z.leb_le. exact H2.
      * apply Z.ltb_lt. exact H3.
Qed.

(* ------------------------------------------------------------------ *)
(* Section C. Transcription and composition faces (literal-grade;      *)
(* machine legs P1-P8 certify the digits against package bytes).       *)
(* Recast: each ground face is a bool _ok carrier; the theorem keeps   *)
(* the original face name and closes by vm_compute/reflexivity.        *)
(* ------------------------------------------------------------------ *)

(* The 33dp edge composes from the ZZ2020 published 31dp plus the    *)
(* two-digit chain tail 27 (P5/P6; cross-wave decimal identity P7).  *)
Definition stmt_chain33_compose_ok : bool :=
  Z.eqb chain33_num (zz31_n * 100 + 27).

Theorem stmt_chain33_compose : stmt_chain33_compose_ok = true.
Proof. vm_compute. reflexivity. Qed.

(* The band edge keeps the published 31dp as its prefix:             *)
(* zz31_point <= x_band < zz31_point + 1/10^31.                      *)
Definition stmt_band31_prefix_ok : bool :=
  andb (Qle_bool ((zz31_n # den31)%Q) x_band)
       (negb (Qle_bool ((zz31_n + 1) # den31)%Q x_band)).

Theorem stmt_band31_prefix : stmt_band31_prefix_ok = true.
Proof. vm_compute. reflexivity. Qed.

(* The pinned tau literal equals the SHARED anchor-table digits.     *)
Definition stmt_tau_transcription_ok : bool :=
  Z.eqb tau_hard_bound 28530421714662509.

Theorem stmt_tau_transcription : stmt_tau_transcription_ok = true.
Proof. vm_compute. reflexivity. Qed.

(* tau shape face (zt93 s08 R3-form anchor): 17-digit odd literal,   *)
(* coprime to 10, hence the witness expansion never terminates.      *)
Definition stmt_tau_shape_ok : bool :=
  andb (Z.odd tau_hard_bound) (Z.eqb (tau_hard_bound mod 5) 4).

Theorem stmt_tau_shape : stmt_tau_shape_ok = true.
Proof. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Section D. Witness faces (machine legs W1-W7 certify each).         *)
(* ------------------------------------------------------------------ *)

(* Witness is reduced, inside the band, and is the pinned bound; the *)
(* positive mirror and the Z mirror of the denominator agree.        *)
Definition stmt_witness_face_ok : bool :=
  andb (Qeq_bool (Qred witness) witness)
       (andb (in_band_dec witness)
             (andb (Z.eqb tau_w tau_hard_bound)
                   (Z.eqb (Z.pos tau_w_pos) tau_w))).

Theorem stmt_witness_face : stmt_witness_face_ok = true.
Proof. vm_compute. reflexivity. Qed.

(* 46dp truncation band: the witness starts with the pinned 46       *)
(* fractional digits (extension face of the zt78 best-fit probe,     *)
(* re-certified exactly by W4).                                      *)
Definition stmt_witness_46dp_band_ok : bool :=
  andb (Qle_bool ((ext46_num # den46)%Q) witness)
       (negb (Qle_bool ((ext46_num + 1) # den46)%Q witness)).

Theorem stmt_witness_46dp_band : stmt_witness_46dp_band_ok = true.
Proof. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Section E. The carrying claims of the SB exhaustive enumeration.    *)
(* Recast: the quantified faces are certified Theorems; the Farey      *)
(* window, hard bound, direct scan and witness-minimum uniqueness      *)
(* proofs are ported verbatim from the certified sibling probe-input   *)
(* face, over the decidable band twin.                                 *)
(* ------------------------------------------------------------------ *)

(* The witness sits in the band (closed check; machine leg W2/W3). *)
Lemma witness_in_band_dec : in_band_dec witness = true.
Proof. vm_compute. reflexivity. Qed.

(* Constructive Bezout pair for the witness numerator and denominator *)
(* (coefficients certified by computation, from the sibling           *)
(* probe-input face).                                                 *)
Lemma bezout_band33_witness :
  exists u v : Z,
    (u * 202657443708768877 + v * 28530421714662509)%Z = 1%Z.
Proof.
  exists (-9900749558932363)%Z. exists 70327057078962928%Z.
  vm_compute. reflexivity.
Qed.

(* Uniqueness window at the minimum (Farey distance bound): two       *)
(* in-band fractions with denominators at most tau_w coincide.        *)
(* tau_w^2 = 814016894249874695060781544081 < 10^33 pins the window   *)
(* exactly (machine legs W8, S5, S9).                                 *)
Theorem stmt_sb_farey_window_unique :
  forall q r : Q,
    in_band_dec q = true -> in_band_dec r = true ->
    (Z.pos (Qden q) <= tau_w)%Z -> (Z.pos (Qden r) <= tau_w)%Z ->
    q == r.
Proof.
  intros q r Hq Hr H5 H6.
  apply in_band_dec_Z in Hq as [H1 H2].
  apply in_band_dec_Z in Hr as [H3 H4].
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

(* The carrying claim of the SB enumeration: every in-band fraction   *)
(* has denominator at least the pinned hard bound. Closes from the    *)
(* Farey-window uniqueness above plus the constructive Bezout pair    *)
(* (the certified sibling probe-input argument, ported).              *)
Theorem stmt_sb_tau_hard_bound :
  forall q : Q, in_band_dec q = true -> (Z.pos (Qden q) >= tau_hard_bound)%Z.
Proof.
  intros q Hd.
  destruct (Z_le_gt_dec (Z.pos (Qden q)) 28530421714662509) as [Hle | Hgt].
  - pose proof (stmt_sb_farey_window_unique q witness Hd witness_in_band_dec
                  Hle (Z.le_refl _)) as Hq.
    destruct q as [nq dq].
    change (Z.pos dq >= 28530421714662509)%Z.
    change ((nq * Z.pos 28530421714662509)%Z
            = (202657443708768877 * Z.pos dq)%Z) in Hq.
    destruct (bezout_band33_witness) as [u [v HB]].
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
  - change (Z.pos (Qden q) >= 28530421714662509)%Z. lia.
Qed.

(* First-leg consequence face carried by the tau <= 10^7 direct scan  *)
(* (machine leg S6; derivable from the hard bound).                   *)
Theorem stmt_sb_direct_scan_empty :
  forall q : Q, in_band_dec q = true -> (Z.pos (Qden q) > 10000000)%Z.
Proof.
  intros q Hd.
  pose proof (stmt_sb_tau_hard_bound q Hd) as HB.
  change (Z.pos (Qden q) >= 28530421714662509)%Z in HB.
  assert (HT : (10000000 < 28530421714662509)%Z) by lia.
  lia.
Qed.

(* Uniqueness at the minimum, spelled on the witness pair: the band   *)
(* admits exactly one fraction with denominator tau_w.                *)
Theorem stmt_sb_witness_min_unique :
  forall sigma : Z,
    in_band_dec ((sigma # tau_w_pos)%Q) = true -> sigma = sigma_w.
Proof.
  intros sigma Hd.
  pose proof (stmt_sb_farey_window_unique ((sigma # tau_w_pos)%Q) witness
                Hd witness_in_band_dec (Z.le_refl _) (Z.le_refl _)) as Hq.
  change ((sigma * Z.pos 28530421714662509)%Z
          = (202657443708768877 * Z.pos 28530421714662509)%Z) in Hq.
  change (sigma = 202657443708768877)%Z.
  lia.
Qed.

(* Bridge face between the Z-rank walk and the Q-level band: every    *)
(* in-band pair builds a positive denominator witness and the Q       *)
(* membership transfers (constructive direction used by soundness).   *)
Theorem stmt_band_pair_band_agree :
  forall s t : Z,
    band_pair_dec s t = true ->
    exists p : positive, t = Z.pos p /\ in_band_dec ((s # p)%Q) = true.
Proof.
  intros s t Hd. apply band_pair_dec_iff in Hd as [H0 [H1 H2]].
  destruct t as [ | p | p].
  - exfalso. lia.
  - exists p. split.
    + reflexivity.
    + apply (proj2 (in_band_dec_iff ((s # p)%Q))). split.
      * exact H1.
      * exact H2.
  - exfalso. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Section F. The enumeration machinery itself, Set-carried.           *)
(* Stern-Brocot bracket walk over integer quadruples (a/c < band <    *)
(* b/d); every node is the mediant; a bracket with c + d > tau_cap    *)
(* is exhausted because all descendant denominators are >= c + d.     *)
(* Total by the depth bound; zero axioms by construction.             *)
(* ------------------------------------------------------------------ *)

Fixpoint sb_enum (depth : nat) (tau_cap : Z)
    (a b c d : Z) {struct depth} : list (Z * Z) :=
  match depth with
  | O => nil
  | S n =>
      let ma := a + b in
      let mc := c + d in
      if Z.ltb tau_cap mc then nil
      else
        if Z.ltb (ma * den33_z) (mc * chain33_num) then
          sb_enum n tau_cap ma b mc d
        else if Z.leb (mc * (chain33_num + 1)) (ma * den33_z) then
          sb_enum n tau_cap a ma c mc
        else
          (ma, mc) :: (sb_enum n tau_cap ma b mc d)
                   ++ (sb_enum n tau_cap a ma c mc)
  end.

(* Root invocation of the enumeration over the full positive band. *)
Definition sb_enum_root (depth : nat) (tau_cap : Z) : list (Z * Z) :=
  sb_enum depth tau_cap 0 1 1 0.

(* Soundness face: every enumerated pair is an in-band pair with      *)
(* denominator within the cap. Certified by the bracket invariant     *)
(* (denominator half c >= 1, d >= 0 along the walk) plus the two      *)
(* negated step tests at emission.                                    *)
Lemma sb_enum_sound_gen : forall depth tau_cap a b c d s t,
  (1 <= c)%Z -> (0 <= d)%Z ->
  In (s, t) (sb_enum depth tau_cap a b c d) ->
  band_pair_dec s t = true /\ (t <= tau_cap)%Z.
Proof.
  induction depth as [|n IH]; intros tau_cap a b c d s t Hc Hd Hin.
  - destruct Hin.
  - cbn [sb_enum] in Hin.
    destruct (Z.ltb tau_cap (c + d)) eqn:Hcap; cbn [sb_enum] in Hin.
    + destruct Hin.
    + destruct (Z.ltb ((a + b) * den33_z) ((c + d) * chain33_num)) eqn:H1;
        cbn [sb_enum] in Hin.
      * apply (IH tau_cap (a + b) b (c + d) d s t); [lia | exact Hd | exact Hin].
      * destruct (Z.leb ((c + d) * (chain33_num + 1)) ((a + b) * den33_z)) eqn:H2;
          cbn [sb_enum] in Hin.
        -- apply (IH tau_cap a (a + b) c (c + d) s t); [exact Hc | lia | exact Hin].
        -- apply Z.ltb_ge in Hcap. apply Z.ltb_ge in H1. apply Z.leb_gt in H2.
           destruct Hin as [Heq | Hin].
           ++ injection Heq as Hs Ht. subst s t. split.
           ** unfold band_pair_dec. apply andb_true_iff. split.
              *** apply Z.ltb_lt. lia.
              *** apply andb_true_iff. split.
                  **** apply Z.leb_le. lia.
                  **** apply Z.ltb_lt. lia.
           ** lia.
           ++ apply in_app_or in Hin as [Hin | Hin].
              ** apply (IH tau_cap (a + b) b (c + d) d s t);
                   [lia | exact Hd | exact Hin].
              ** apply (IH tau_cap a (a + b) c (c + d) s t);
                   [exact Hc | lia | exact Hin].
Qed.

Theorem stmt_sb_enum_sound :
  forall depth tau_cap s t,
    In (s, t) (sb_enum_root depth tau_cap) ->
    band_pair_dec s t = true /\ (t <= tau_cap)%Z.
Proof.
  intros depth tau_cap s t Hin. unfold sb_enum_root in Hin.
  apply (sb_enum_sound_gen depth tau_cap 0 1 1 0 s t); [lia | lia | exact Hin].
Qed.

(* ------------------------------------------------------------------ *)
(* Section F note (recast wave SETCI-RSI-RECAST-001). The former       *)
(* completeness face stmt_sb_enum_complete, quantified as "every      *)
(* band_pair within the cap is IN the enumeration output", is FALSE   *)
(* as stated: each emitted mediant (a+b, c+d) of a bracket with       *)
(* a*d - b*c = -1 satisfies d*(a+b) - b*(c+d) = -1, so sb_enum only   *)
(* emits Bezout pairs, while the doubled witness pair (2*sigma_w,     *)
(* 2*tau_w) is a band_pair within the cap with even cross form and    *)
(* is never emitted. The face is carried as its machine-certified     *)
(* refutation below; GAP-[RECAST]-[1] records the upstream            *)
(* adjudication owed (restrict the quantifier to reduced pairs, or    *)
(* quantify over the rational value instead of the pair).             *)
(* ------------------------------------------------------------------ *)

Lemma sb_enum_bezout_shape : forall depth tau_cap a b c d s t,
  (a * d - b * c = -1)%Z ->
  In (s, t) (sb_enum depth tau_cap a b c d) ->
  exists bb dd : Z, (dd * s - bb * t = -1)%Z.
Proof.
  induction depth as [|n IH]; intros tau_cap a b c d s t Hdet Hin.
  - destruct Hin.
  - cbn [sb_enum] in Hin.
    destruct (Z.ltb tau_cap (c + d)) eqn:Hcap; cbn [sb_enum] in Hin.
    + destruct Hin.
    + destruct (Z.ltb ((a + b) * den33_z) ((c + d) * chain33_num)) eqn:H1;
        cbn [sb_enum] in Hin.
      * apply (IH tau_cap (a + b) b (c + d) d s t); [lia | exact Hin].
      * destruct (Z.leb ((c + d) * (chain33_num + 1)) ((a + b) * den33_z)) eqn:H2;
          cbn [sb_enum] in Hin.
        -- apply (IH tau_cap a (a + b) c (c + d) s t); [lia | exact Hin].
        -- destruct Hin as [Heq | Hin].
           ++ injection Heq as Hs Ht. subst s t.
              exists b. exists d. lia.
           ++ apply in_app_or in Hin as [Hin | Hin].
              ** apply (IH tau_cap (a + b) b (c + d) d s t); [lia | exact Hin].
              ** apply (IH tau_cap a (a + b) c (c + d) s t); [lia | exact Hin].
Qed.

Lemma cexample_band_pair : band_pair_dec (2 * sigma_w) (2 * tau_w) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma cexample_cap : (2 * tau_w <= den33_z)%Z.
Proof. change (57060843429325018 <= 1000000000000000000000000000000000)%Z. lia. Qed.

Lemma stmt_sb_enum_complete_refuted :
  ~ (forall tau_cap s t,
       band_pair_dec s t = true -> (t <= tau_cap)%Z ->
       exists depth : nat, In (s, t) (sb_enum_root depth tau_cap)).
Proof.
  intro Hc.
  destruct (Hc den33_z (2 * sigma_w) (2 * tau_w)
              cexample_band_pair cexample_cap) as [depth Hin].
  unfold sb_enum_root in Hin.
  assert (Hdet : (0 * 0 - 1 * 1 = -1)%Z) by reflexivity.
  pose proof (sb_enum_bezout_shape depth den33_z 0 1 1 0
                (2 * sigma_w) (2 * tau_w) Hdet Hin) as [bb [dd Heq]].
  assert (H2 : (dd * (2 * sigma_w) - bb * (2 * tau_w))%Z
             = 2 * (dd * sigma_w - bb * tau_w)) by ring.
  rewrite H2 in Heq. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Section G. Anti-coincidence companion face (falsified claim at      *)
(* equal standing, machine-certified): the half-open band shifted      *)
(* one ulp up does NOT contain the witness (machine legs W9, S8).      *)
(* ------------------------------------------------------------------ *)

(* Decidable twin of the shifted band (recast). *)
Definition shifted_band_dec (q : Q) : bool :=
  andb (Qle_bool (((chain33_num + 1) # den33)%Q) q)
       (negb (Qle_bool (((chain33_num + 2) # den33)%Q) q)).

(* Content keeper for shifted_band. *)
Lemma shifted_band_dec_iff : forall q : Q,
  shifted_band_dec q = true <->
  (((chain33_num + 1) # den33)%Q <= q)%Q /\
  (q < ((chain33_num + 2) # den33)%Q)%Q.
Proof.
  intros q. split.
  - intro H. unfold shifted_band_dec in H.
    apply andb_true_iff in H as [H1 H2]. apply negb_true_iff in H2.
    split.
    + exact (Qle_bool_true _ _ H1).
    + exact (Qle_bool_false _ _ H2).
  - intros [H1 H2]. unfold shifted_band_dec. apply andb_true_iff. split.
    + unfold Qle_bool. apply Z.leb_le. exact H1.
    + apply negb_true_iff. unfold Qle_bool. apply Z.leb_gt. exact H2.
Qed.

Definition stmt_witness_not_in_shifted_band_ok : bool :=
  negb (shifted_band_dec witness).

Theorem stmt_witness_not_in_shifted_band : stmt_witness_not_in_shifted_band_ok = true.
Proof. vm_compute. reflexivity. Qed.
