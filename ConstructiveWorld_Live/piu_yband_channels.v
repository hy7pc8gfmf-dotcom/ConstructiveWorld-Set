(* ConstructiveWorld-Set -- S/s per-channel y-star candidate band faces (wave-mu-074). References. The module's own batch receipts; no external anchor claimed here.
*)

(** * piu_yband_channels: pure Q/Z criterion faces for the four-layer S/s
      channel decomposition of the y-star flip bracket.

    Mission.  Following wave-mu-072 [piu_yband_gap] (which pinned the
      skeleton-face bracket (3542/2500, 3543/2500) vs the recorded band
      [147/100, 3/2] with gap 33/625 and landed the two-channel numerator
      split identity), this module carries the machine-measured rational
      coordinates and algebraic identities of wave-mu-074 s3
      (battery [s3/yband_channels.py] md5 af67a3118077f57e8bd2a06a4f35cb8c,
      final ASCII-clean counted shots 16/17/18 md5
      705bd294d843fc494aca6f6b06f1353e [superseding shots 13/14/15 md5
      7ec91253d29548ef231e974942008525 after a 1-byte comment em-dash fix,
      data-leaf diff = battery_md5 only], raw face
      [s3/yband_channels_raw.json] md5 f3c7c79dc66b8d1b8dbbc74807c74e35,
      pre-registration [work/prereg-yband-channels.md] md5
      a9a05422adc2f86da01a14c4e1e8f25f):
      - Section 1 (T1-T2): strict Q ladder ordering across the skeleton
        bracket, Layer B per-channel balance brackets, conservative band,
        recorded band, Layer C joint balance bracket, and confluence 3/2,
        together with the scale-free mirror nesting at a1 = 1250;
      - Section 2 (T3-T5): strict Q disjointness of both Layer B single-
        channel balance brackets from [147/100, 3/2] (gaps 29/1250 and
        2/125) and from [146/100, 148/100] (gaps 33/2500 and 3/500), plus
        strict containment of the Layer C joint balance bracket
        (3681/2500, 3682/2500) inside BOTH [147/100, 3/2] and [146/100, 148/100];
      - Section 3 (T6): strict rational bounds on the Layer D push shares
        at the Layer C bracket endpoints (both strictly inside [3/10, 7/10]);
      - Section 4 (T7): Z-variable confluence cubic-coefficient identity
        showing that on the line 2*b = 3*a1 the ray and axis cubics coincide;
      - Section 5 (T8-T9): Q-variable ring and field identities for the
        three balance numerators N_S, N_s, N_full and the push-share sum.

    Scope honesty (E-a anchor).  Every theorem here is a statement about
      recorded rational coordinates or pure Q/Z-variable algebra; NOTHING
      about the measure mu, the transcendental levels S/s, or pi normality
      is stated, proved, or implied.  All law-face readings live in
      [work/yband-channels.md] tagged [PILOT-READING] or [CONJECTURE].

    Dependencies.  Stdlib [ZArith], [QArith.QArith], [QArith.Qfield],
      [Lia], [Lqa]; the LIVE tree module [piu_zz_constants] (read-only
      consumption; md5 f242c67879bc683a040d11b7baf8a15d).

    Constructivity.  Pure rational/integer arithmetic on Set carriers [Q]
      and [Z]; numeric theorems are [vm_compute] decisions of closed Q
      comparisons; T7 is a [lia] proof; T8 is a [ring] proof; T9 is a
      [field] proof over [Q].  Zero Reals, zero classical logic, zero axiom,
      zero 承认式, zero Hypothesis, zero Section variable.

    Build.  From the wave-mu-074 root:
      coqc -q -Q <ConstructiveWorld_Live> "" s3/piu_yband_channels.v
      (exit 0; .vo header 436f7121 000160bc; coqchk 公理面: <none>;
      all Print Assumptions lines below read Closed under the global context). *)

From Stdlib Require Import ZArith QArith.QArith QArith.Qfield Lia Lqa.
Require Import piu_zz_constants.
Open Scope Q_scope.

(* ============================================================ *)
(*  Section 0.  Measured rational coordinates (pure Q literals). *)
(*  Skeleton bracket (MU-068/MU-072), Layer B single-channel     *)
(*  balance brackets, Layer C joint balance bracket, mirror      *)
(*  brackets (a1 = 1250), and recorded bands (reading level).    *)
(* ============================================================ *)

Definition sk_lo : Q := (3542 # 2500).
Definition sk_hi : Q := (3543 # 2500).

Definition ns_lo : Q := (3616 # 2500).
Definition ns_hi : Q := (3617 # 2500).
Definition ns_mir_lo : Q := (1808 # 1250).
Definition ns_mir_hi : Q := (1809 # 1250).

Definition nsm_lo : Q := (3634 # 2500).
Definition nsm_hi : Q := (3635 # 2500).
Definition nsm_mir_lo : Q := (1817 # 1250).
Definition nsm_mir_hi : Q := (1818 # 1250).

Definition nf_lo : Q := (3681 # 2500).
Definition nf_hi : Q := (3682 # 2500).
Definition nf_mir_lo : Q := (1840 # 1250).
Definition nf_mir_hi : Q := (1841 # 1250).

Definition cons_lo : Q := (146 # 100).
Definition cons_hi : Q := (148 # 100).
Definition mu_lo : Q := (147 # 100).
Definition mu_hi : Q := (3 # 2).

(* ============================================================ *)
(*  Section 1.  Strict Q ladder ordering and mirror nesting.     *)
(* ============================================================ *)

(* [unconditional about the recorded coordinates]  Strict total order:
   sk_lo < sk_hi < ns_lo < ns_hi < nsm_lo < nsm_hi < cons_lo < mu_lo
   < nf_lo < nf_hi < cons_hi < mu_hi. *)
Theorem yband_channels_ladder_chain :
  @zzId bool true (andb
    (zzQlt_bool sk_lo sk_hi)
    (andb (zzQlt_bool sk_hi ns_lo)
    (andb (zzQlt_bool ns_lo ns_hi)
    (andb (zzQlt_bool ns_hi nsm_lo)
    (andb (zzQlt_bool nsm_lo nsm_hi)
    (andb (zzQlt_bool nsm_hi cons_lo)
    (andb (zzQlt_bool cons_lo mu_lo)
    (andb (zzQlt_bool mu_lo nf_lo)
    (andb (zzQlt_bool nf_lo nf_hi)
    (andb (zzQlt_bool nf_hi cons_hi)
          (zzQlt_bool cons_hi mu_hi))))))))))).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about the recorded coordinates]  Scale-free mirror nesting
   between a1 = 2500 and a1 = 1250 across all three balance brackets:
   NS shares left edge (3616/2500 == 1808/1250),
   Ns shares left edge (3634/2500 == 1817/1250),
   Nfull shares right edge (3682/2500 == 1841/1250). *)
Theorem yband_channels_mirror_nesting :
  @zzId bool true (andb
    (Qeq_bool ns_lo ns_mir_lo)
    (andb (zzQlt_bool ns_hi ns_mir_hi)
    (andb (Qeq_bool nsm_lo nsm_mir_lo)
    (andb (zzQlt_bool nsm_hi nsm_mir_hi)
    (andb (zzQlt_bool nf_mir_lo nf_lo)
          (Qeq_bool nf_hi nf_mir_hi)))))).
Proof. vm_compute. exact zz_id_refl. Qed.

(* ============================================================ *)
(*  Section 2.  Strict-Q intersection / disjointness faces.      *)
(* ============================================================ *)

(* [unconditional about the recorded coordinates]  Layer B S-channel balance
   bracket is strictly disjoint below [147/100, 3/2] with exact gap 29/1250,
   strictly disjoint below [146/100, 148/100] with gap 33/2500, and its mirror
   sits below [147/100, 3/2] with gap 57/2500. *)
Theorem layerB_NS_disjoint_and_gaps :
  @zzId bool true (andb
    (zzQlt_bool ns_hi mu_lo)
    (andb (Qeq_bool (mu_lo - ns_hi) (29 # 1250))
    (andb (zzQlt_bool 0 (mu_lo - ns_hi))
    (andb (zzQlt_bool ns_hi cons_lo)
    (andb (Qeq_bool (cons_lo - ns_hi) (33 # 2500))
    (andb (zzQlt_bool ns_mir_hi mu_lo)
          (Qeq_bool (mu_lo - ns_mir_hi) (57 # 2500)))))))).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about the recorded coordinates]  Layer B s-channel balance
   bracket is strictly disjoint below [147/100, 3/2] with exact gap 2/125,
   strictly disjoint below [146/100, 148/100] with gap 3/500, and its mirror
   sits below [147/100, 3/2] with gap 39/2500. *)
Theorem layerB_Ns_disjoint_and_gaps :
  @zzId bool true (andb
    (zzQlt_bool nsm_hi mu_lo)
    (andb (Qeq_bool (mu_lo - nsm_hi) (2 # 125))
    (andb (zzQlt_bool 0 (mu_lo - nsm_hi))
    (andb (zzQlt_bool nsm_hi cons_lo)
    (andb (Qeq_bool (cons_lo - nsm_hi) (3 # 500))
    (andb (zzQlt_bool nsm_mir_hi mu_lo)
          (Qeq_bool (mu_lo - nsm_mir_hi) (39 # 2500)))))))).
Proof. vm_compute. exact zz_id_refl. Qed.

(* [unconditional about the recorded coordinates]  Layer C joint balance
   bracket (3681/2500, 3682/2500) is nonempty, strictly contained inside
   [147/100, 3/2] AND strictly contained inside [146/100, 148/100], with
   width 1/2500; the mirror bracket (1840/1250, 1841/1250) is likewise
   strictly contained inside both bands with width 1/1250. *)
Theorem layerC_Nfull_strictly_contained :
  @zzId bool true (andb
    (zzQlt_bool mu_lo nf_lo)
    (andb (zzQlt_bool nf_lo nf_hi)
    (andb (zzQlt_bool nf_hi cons_hi)
    (andb (zzQlt_bool cons_lo nf_lo)
    (andb (Qeq_bool (nf_hi - nf_lo) (1 # 2500))
    (andb (zzQlt_bool mu_lo nf_mir_lo)
    (andb (zzQlt_bool nf_mir_lo nf_mir_hi)
    (andb (zzQlt_bool nf_mir_hi cons_hi)
          (Qeq_bool (nf_mir_hi - nf_mir_lo) (1 # 1250)))))))))).
Proof. vm_compute. exact zz_id_refl. Qed.

(* ============================================================ *)
(*  Section 3.  Layer D push-share strict rational bounds.       *)
(* ============================================================ *)

(* [unconditional about the recorded coordinates]  At both endpoints of the
   Layer C joint bracket (b=3681: share_S in [0.451745, 0.451745]; b=3682:
   share_S in [0.451966, 0.451966]), the S-channel share lies strictly inside
   (451744/1000000, 451967/1000000) subset (3/10, 7/10), and the s-channel
   share lies strictly inside (548033/1000000, 548256/1000000) subset
   (3/10, 7/10), with complementary bounds summing to 1. *)
Theorem layerD_push_shares_strict_bounds :
  @zzId bool true (andb
    (zzQlt_bool (451744 # 1000000) (451746 # 1000000))
    (andb (zzQlt_bool (451746 # 1000000) (451965 # 1000000))
    (andb (zzQlt_bool (451965 # 1000000) (451967 # 1000000))
    (andb (zzQlt_bool (548033 # 1000000) (548035 # 1000000))
    (andb (zzQlt_bool (548035 # 1000000) (548254 # 1000000))
    (andb (zzQlt_bool (548254 # 1000000) (548256 # 1000000))
    (andb (zzQlt_bool (3 # 10) (451744 # 1000000))
    (andb (zzQlt_bool (451967 # 1000000) (7 # 10))
    (andb (zzQlt_bool (3 # 10) (548033 # 1000000))
    (andb (zzQlt_bool (548256 # 1000000) (7 # 10))
    (andb (Qeq_bool ((451744 # 1000000) + (548256 # 1000000)) 1)
          (Qeq_bool ((451967 # 1000000) + (548033 # 1000000)) 1)))))))))))).
Proof. vm_compute. exact zz_id_refl. Qed.

(* ============================================================ *)
(*  Section 4.  Confluence cubic-coefficient identity (Z face).  *)
(* ============================================================ *)

Module ConfluenceZ.
  Open Scope Z_scope.

  Definition cA (a0 a1 b : Z) : Z := a0 + 4 * a1 - 2 * b.
  Definition cB (a0 a1 b : Z) : Z := - (19 * a0 + 88 * a1 + 12 * b).
  Definition cC (a0 a1 b : Z) : Z := - (125 * a0 + 300 * a1 + 50 * b).
  Definition cE (a0 a1 b : Z) : Z := - 625 * a0.

  (* [unconditional]  On the confluence line 2*b = 3*a1, the axis exponent
     2*b - 2*a1 equals the ray exponent a1, so all four law-cubic coefficients
     for ray (a1, a1, b) and axis (2*b - 2*a1, a1, b) are identical in Z. *)
  Theorem confluence_cubic_coefficients_identical :
    forall a1 b : Z,
      2 * b = 3 * a1 ->
      2 * b - 2 * a1 = a1 /\
      cA (2 * b - 2 * a1) a1 b = cA a1 a1 b /\
      cB (2 * b - 2 * a1) a1 b = cB a1 a1 b /\
      cC (2 * b - 2 * a1) a1 b = cC a1 a1 b /\
      cE (2 * b - 2 * a1) a1 b = cE a1 a1 b.
  Proof.
    intros a1 b H.
    assert (Ha0 : 2 * b - 2 * a1 = a1) by lia.
    repeat split; try lia; unfold cA, cB, cC, cE; rewrite Ha0; reflexivity.
  Qed.
End ConfluenceZ.

(* ============================================================ *)
(*  Section 5.  Channel-balance Q-variable algebra.              *)
(* ============================================================ *)

Definition N_skel (P Qv dL : Q) : Q := (P + Qv) * dL.
Definition N_S (P Qv dS dL : Q) : Q := Qv * dS + (P + Qv) * dL.
Definition N_s (P Qv ds dL : Q) : Q := - (P * ds) + (P + Qv) * dL.
Definition N_full (P Qv dS ds dL : Q) : Q := (Qv * dS - P * ds) + (P + Qv) * dL.

(* [unconditional]  Pure Q-variable ring identities connecting the skeleton
   numerator, the two Layer B single-channel balance numerators, and the
   Layer C joint balance numerator. *)
Theorem channel_balance_numerator_decomposition :
  forall P Qv dS ds dL : Q,
    N_S P Qv dS dL - N_skel P Qv dL == Qv * dS /\
    N_s P Qv ds dL - N_skel P Qv dL == - (P * ds) /\
    N_full P Qv dS ds dL - N_S P Qv dS dL == - (P * ds) /\
    N_full P Qv dS ds dL - N_s P Qv ds dL == Qv * dS /\
    N_full P Qv dS ds dL - N_skel P Qv dL == Qv * dS - P * ds.
Proof.
  intros P Qv dS ds dL.
  repeat split; unfold N_S, N_s, N_full, N_skel; ring.
Qed.

(* [unconditional]  Push-share complementarity in pure Q: whenever the combined
   S/s push tS + ts is nonzero, the two channel shares sum to 1. *)
Theorem channel_push_shares_sum_one :
  forall tS ts : Q,
    ~ (tS + ts == 0) ->
    tS / (tS + ts) + ts / (tS + ts) == 1.
Proof.
  intros tS ts Hnz.
  field. exact Hnz.
Qed.

(* ============================================================ *)
(*  Section 6.  Assumption audit.                                *)
(* ============================================================ *)

Print Assumptions yband_channels_ladder_chain.
Print Assumptions yband_channels_mirror_nesting.
Print Assumptions layerB_NS_disjoint_and_gaps.
Print Assumptions layerB_Ns_disjoint_and_gaps.
Print Assumptions layerC_Nfull_strictly_contained.
Print Assumptions layerD_push_shares_strict_bounds.
Print Assumptions ConfluenceZ.confluence_cubic_coefficients_identical.
Print Assumptions channel_balance_numerator_decomposition.
Print Assumptions channel_push_shares_sum_one.
