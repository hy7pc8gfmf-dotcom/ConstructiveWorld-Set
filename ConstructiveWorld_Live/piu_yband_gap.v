(* ConstructiveWorld-Set -- y-star band contradiction faces (wave-mu-072). References. The module's own batch receipts; no external anchor claimed here.
*)

(** * piu_yband_gap: the Q-face arithmetic of the skeleton-band / recorded
      mu-band contradiction, plus the two-channel split identity.

    Mission.  The MU-068 axis scan pinned the skeleton-face ray-ownership
      flip bracket at y-star in (3542/2500, 3543/2500) = (1.4168, 1.4172),
      while the recorded mu-face band (LIBRE3-VERDICTS-落岸批.md VSZB
      section 5.2, lines 3167/3197) sits at [1.47, 1.50].  This module
      carries the y-band seat's machine result into tree, at pure rational
      arithmetic only:
      - the gap between the skeleton bracket right edge and the recorded
        band left edge is exactly 33/625 and is strictly positive, so the
        two bands have ZERO intersection on the Q face (the contradiction
        face, unconditional about the two recorded bands);
      - the three-scale bracket nesting chain is a strict total order in Q
        (coarse a1=50, mirror a1=1250, fine a1=2500), with the identity
        1771/1250 == 3542/2500 at the mirror/fine left edges;
      - the band-width bookkeeping in the errata-amended shape: the mu band
        width equals 75 skeleton band widths, and the left-edge identity
        147/100 - 3542/2500 == 33/625 + 1/2500 (both sides 133/2500) holds;
      - the two-channel split identity: with P, Q, dS, ds, dL rational
        variables and Q and (Q + ds - dL) nonzero,
        (P + dS + dL)/(Q + ds - dL) - P/Q equals
        ((Q*dS - P*ds) + (P + Q)*dL) / (Q*(Q + ds - dL)).
        This is the Q-variable carrier of the survey face that decomposes
        the mu-difference numerator into the skeleton-channel term
        (P + Q)*dL and the S/s-channel term Q*dS - P*ds.

    Scope honesty (E-a anchor).  Every theorem here is a statement about
      recorded rational bands or about pure Q-variable algebra; NOTHING
      about the measure mu itself is stated, proved, or implied.  The S/s
      channel semantics live in this comment ONLY, 未证主张-labeled as in
      MU-068 verdict section 7.1 (mechanism candidate, quantity not
      located): no zero-float pipeline can strictly adjudicate the S/s
      channel term, since it contains products of logarithms.  The recorded
      mu-face band [147/100, 3/2] is a reading-level transcription of
      LIBRE3 VSZB lines 3167/3197, not a derivation.  The pre-registration
      chain: work/prereg-yband.md final md5 f1c0ca164458c447588dc6f6f14ba65e
      (with errata blocks 1 and 2; ERR-1 amended the T4 shape from a false
      width-difference identity to the left-edge identity proven here;
      ERR-2 scoped NC-B to AXIS/RAY rows; ERR-2 block also fixed the ratio
      string form; errata block 3 amended this module's T5 to the numerator
      ring shape), battery s4/yband_survey.py, three byte-identical shots
      md5 a5d3abb2f3a13469e0faa4d6d97d5091, raw face s4/yband_raw.json
      md5 05cf57ed952074b9438aae43627d6a79 (final-state face; the
      intermediate 726c3114c3fd9e9fcfd6fdce84904bc0 was the superseded
      shots-2-4 generation, honest double bookkeeping).

    Dependencies.  Stdlib [ZArith], [QArith.QArith], [QArith.Qfield],
      [Lia], [Lqa]; the tree module [piu_zz_constants] (boolean identity
      carriers [zzId], [zz_bT], [zzQltT], [zzQeqT], [zzQband], [zz_id_refl]).
      Read-only consumption; nothing in the LIVE tree is modified.

    Constructivity.  Pure rational arithmetic on the Set carrier [Q]; the
      boolean identity faces carry every statement; the numeric theorems
      are [vm_compute] decisions of closed rational comparisons; T5 is a
      [ring] proof of a variable identity in numerator shape.  No Reals, no classical logic,
      no axiom, no 承认式, no Hypothesis, no Section variable.

    Build.  coqc -q -Q <ConstructiveWorld_Live> "" piu_yband_gap.v
      (exit 0; the artifact starts with the 9.3 fingerprint
      436f7121 000160bc; coqchk reports Axioms: none; every Print
      Assumptions below reads Closed under the global context). *)
From Stdlib Require Import ZArith QArith.QArith QArith.Qfield Lia Lqa.
Require Import piu_zz_constants.
Open Scope Q_scope.

(* ============================================================ *)
(*  Section 0.  Recorded band faces (pure Q literals).             *)
(*  Skeleton-face flip bracket (MU-068 vaxis-scan.md line 210,     *)
(*  re-measured by s4/yband_survey.py, three identical shots).     *)
(* ============================================================ *)

Definition sk_lo : Q := (3542 # 2500).        (* 1.4168, last AXIS row *)
Definition sk_hi : Q := (3543 # 2500).        (* 1.4172, first RAY row *)
Definition sk_lo_mir : Q := (1771 # 1250).    (* mirror a1=1250, same edge *)
Definition sk_hi_mir : Q := (1772 # 1250).    (* 1.4176, mirror right edge *)
Definition sk_lo_coarse : Q := (70 # 50).     (* a1=50 coarse bracket *)
Definition sk_hi_coarse : Q := (71 # 50).     (* 1.42 *)

(* Recorded mu-face band (LIBRE3 VSZB :3167/:3197 transcription, ask-pinned
   shape [1.47, 1.50]; reading level, E-a). *)
Definition mu_lo : Q := (147 # 100).          (* 1.47 *)
Definition mu_hi : Q := (3 # 2).              (* 1.50 *)

(* The gap and the amended bookkeeping identity of errata block 1. *)
Definition gap_fine : Q := mu_lo - sk_hi.     (* 33/625 *)

(* ============================================================ *)
(*  Section 1.  Contradiction faces.                               *)
(* ============================================================ *)

(* [unconditional about the recorded faces]  the gap is exactly 33/625 and
   strictly positive: the skeleton flip bracket ends strictly below the
   recorded mu-face band, so the two bands are disjoint in Q. *)
Theorem yband_gap_positive :
  @zzId bool true (andb (Qeq_bool gap_fine (33 # 625)) (zzQlt_bool 0 gap_fine)).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about the recorded faces]  zero intersection, carried by
   the strict inequality between the bracket right edge and the band left
   edge, together with the nonemptiness of the bracket. *)
Theorem yband_bands_disjoint :
  @zzId bool true (andb (zzQlt_bool sk_hi mu_lo) (zzQlt_bool sk_lo sk_hi)).
Proof. vm_compute. exact zz_id_refl. Qed.

(* ============================================================ *)
(*  Section 2.  Three-scale nesting chain (strict total order).    *)
(* ============================================================ *)

(* [unconditional about the recorded faces]  coarse < mirror = fine-left <
   fine-right < mirror-right < band-left < band-right, all strict in Q
   except the mirror/fine-left edge identity 1771/1250 == 3542/2500. *)
Theorem yband_triple_bracket_chain :
  @zzId bool true (andb
    (zzQlt_bool sk_lo_coarse sk_lo_mir)
    (andb (Qeq_bool sk_lo_mir sk_lo)
    (andb (zzQlt_bool sk_lo sk_hi)
    (andb (zzQlt_bool sk_hi sk_hi_mir)
    (andb (zzQlt_bool sk_hi_mir mu_lo)
          (zzQlt_bool mu_lo mu_hi)))))).
Proof. vm_compute. exact zz_id_refl. Qed.

(* ============================================================ *)
(*  Section 3.  Band-width bookkeeping (errata block 1, ERR-1).    *)
(* ============================================================ *)

(* [unconditional about the recorded faces]  the mu band width is 75
   skeleton band widths, and the left-edge identity holds: both sides of
   mu_lo - sk_lo and gap_fine + (sk_hi - sk_lo) equal 133/2500. *)
Theorem yband_width_bookkeeping :
  @zzId bool true (andb (Qeq_bool (mu_hi - mu_lo) (75 * (sk_hi - sk_lo)))
               (Qeq_bool (mu_lo - sk_lo) (gap_fine + (sk_hi - sk_lo)))).
Proof. vm_compute. exact zz_id_refl. Qed.

(* ============================================================ *)
(*  Section 4.  Two-channel split identity (Q-variable algebra).   *)
(*  Conjecture-carrier face: the mu-difference numerator splits    *)
(*  into the skeleton-channel term (P + Q)*dL and the S/s-channel  *)
(*  term Q*dS - P*ds.  Pure algebra; the variables carry NO mu     *)
(*  semantics in the statement (E-a: semantics stay in comments).  *)
(* ============================================================ *)

(* Numerator-shape carrier of the split: this is EXACTLY the identity the
   battery machine-checks (s4/yband_survey.py criterion C2, numerator
   difference zero under Fraction substitution); for Q and Q+ds-dL nonzero
   it is the numerator of the fraction-shape split, whose fraction form and
   the mu-difference reading stay in comments (未证主张-labeled, E-a). *)
Theorem yband_channel_split_numerator_identity :
  forall (P Q dS ds dL : Q),
    ((P + dS + dL) * Q - P * (Q + ds - dL)) ==
    ((Q * dS - P * ds) + (P + Q) * dL).
Proof.
  intros P Q dS ds dL.
  ring.
Qed.

(* ============================================================ *)
(*  Section 5.  Assumption audit.                                  *)
(* ============================================================ *)

Print Assumptions yband_gap_positive.
Print Assumptions yband_bands_disjoint.
Print Assumptions yband_triple_bracket_chain.
Print Assumptions yband_width_bookkeeping.
Print Assumptions yband_channel_split_numerator_identity.
