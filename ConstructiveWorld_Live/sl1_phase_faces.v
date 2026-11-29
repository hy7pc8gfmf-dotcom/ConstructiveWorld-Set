(* ========================================================================= *)
(* Module  : sl1_phase_faces                                               *)
(* Mission. Rational power-bound statement faces for three integer         *)
(*           sequences: |LZn n| <= b^n with LZn n := L_n / Phi_n,          *)
(*           L_n := lcm(1..4n); |L_n| <= b^n; c^n <= Phi_n; each a         *)
(*           decidable Set comparison (QleT') over the rational base,      *)
(*           plus offset variants claiming only n >= N (gate = Set-level   *)
(*           NatLe; pinned offset N = 15 for c = 34/25), boolean segment   *)
(*           checks with transfer lemmas to the QleT' face, and the        *)
(*           falsification pin: the unrestricted lower face is false at    *)
(*           c = 34/25, n = 5 (Phi 5 = 1 < (34/25)^5), which forces the    *)
(*           offset form. No full-range band certificate is proved here.   *)
(* Dependencies. S01_BaseRing (Id, NatLe), S02_CauchyComplete (QleT',      *)
(*           QltT, Qle_bool), planb4_g1_witness (planb4_L, planb4_LZn,     *)
(*           planb4_Phi); Stdlib QArith, ZArith, Qpower, List, Lia.        *)
(* References. The statement sheet these faces restate (verbatim modulo    *)
(*           naming); survey volume section 4.1, budget line               *)
(*           ln b <= 3.871322 with b = 48 the tight integer instance;      *)
(*           the computed violation table (offset N = 15; lower-face       *)
(*           violations exactly at n in {1,2,3,5,13,14} for c = 34/25).    *)
(* Constructivity. All statement faces Set-carried, zero Prop components:  *)
(*           QleT'/QltT are Id over the decidable Qle_bool/Qlt_bool, the   *)
(*           offset gate NatLe N n is Id over Nat.leb. Lemma hypotheses    *)
(*           are boolean witnesses on the proof side only; every proof     *)
(*           item closes by Defined so its Set conclusion stays            *)
(*           extractable, so no Qed occurs here and the Qed exemption is   *)
(*           vacuous; vm_compute is confined to the concrete n = 5 pin.    *)
(* Build. coqc -native-compiler no -q -Q <dependency world root> ""        *)
(*           sl1_phase_faces.v (single shot; workdir = this directory).    *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith ZArith.ZArith.
From Stdlib Require Import Qpower List Lia.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import planb4_g1_witness.

(* ============================================================ *)
(* Section 1: the three statement faces, over QleT'.              *)
(* ============================================================ *)

(* |LZn n| <= b^n for all n, b an explicit rational base. Budget line:
   ln b <= 3.871322, so b = 48 is the tight integer instance. *)
Definition sl1_lzn_pow_bound_face (b : Q) : Set :=
  forall n : nat,
    S02_CauchyComplete.QleT'
      (inject_Z (Z.abs (planb4_LZn n)))
      (Qpower b (Z.of_nat n)).

(* |lcm(1..4n)| <= b^n for all n: the psi(4n) Chebyshev band in integer
   idiom. *)
Definition sl1_lcm_pow_bound_face (b : Q) : Set :=
  forall n : nat,
    S02_CauchyComplete.QleT'
      (inject_Z (Z.abs (planb4_L n)))
      (Qpower b (Z.of_nat n)).

(* Lower face (unrestricted form): c^n <= Phi n for all n. This face is
   false for every c > 1: the prime window behind Phi is empty at
   n = 1, 2, 3, 5 (Phi = 1 there), and Section 5 pins the n = 5
   counterexample at the budget-compatible instance c = 34/25. The
   workable form is the offset face of Section 2. *)
Definition sl1_phi_pow_lower_face (c : Q) : Set :=
  forall n : nat,
    S02_CauchyComplete.QleT'
      (Qpower c (Z.of_nat n))
      (inject_Z (planb4_Phi n)).

(* ============================================================ *)
(* Section 2: offset faces. Only the range n >= N is claimed; the head   *)
(*    range is discharged by the boolean checks of Section 3. The gate   *)
(*    (N <= n) is carried by NatLe (Id over Nat.leb), keeping the face   *)
(*    free of Prop components. For c = 34/25 the tight offset is N = 15, *)
(*    with violations exactly at n in {1, 2, 3, 5, 13, 14}.              *)
(* ============================================================ *)

Definition sl1_phi_pow_lower_from (N : nat) (c : Q) : Set :=
  forall n : nat, NatLe N n ->
    S02_CauchyComplete.QleT'
      (Qpower c (Z.of_nat n))
      (inject_Z (planb4_Phi n)).

Definition sl1_lzn_pow_bound_from (N : nat) (b : Q) : Set :=
  forall n : nat, NatLe N n ->
    S02_CauchyComplete.QleT'
      (inject_Z (Z.abs (planb4_LZn n)))
      (Qpower b (Z.of_nat n)).

(* The pinned head offset for c = 34/25. *)
Definition sl1_N0 : nat := 15.

(* ============================================================ *)
(* Section 3: boolean head-check faces over an initial segment.          *)
(* ============================================================ *)

(* The segment [0, K) of the lcm face. *)
Definition sl1_lcm_head_ok (b : Q) (K : nat) : bool :=
  forallb (fun n => S02_CauchyComplete.Qle_bool
                     (inject_Z (Z.abs (planb4_L n)))
                     (Qpower b (Z.of_nat n))) (seq 0 K).

(* The segment [0, K) of the LZn face. *)
Definition sl1_lzn_head_ok (b : Q) (K : nat) : bool :=
  forallb (fun n => S02_CauchyComplete.Qle_bool
                     (inject_Z (Z.abs (planb4_LZn n)))
                     (Qpower b (Z.of_nat n))) (seq 0 K).

(* The band window [N, N + len) of the lower face. *)
Definition sl1_phi_band_head_ok (c : Q) (N len : nat) : bool :=
  forallb (fun n => S02_CauchyComplete.Qle_bool
                     (Qpower c (Z.of_nat n))
                     (inject_Z (planb4_Phi n))) (seq N len).

(* ============================================================ *)
(* Section 4: transfer lemmas (checked boolean segment -> QleT' face).   *)
(*    Conclusions are Set-carried, so each closes by Defined.            *)
(* ============================================================ *)

Lemma sl1_lcm_head_transfer :
  forall (b : Q) (K n : nat),
    sl1_lcm_head_ok b K = true -> (n < K)%nat ->
    S02_CauchyComplete.QleT'
      (inject_Z (Z.abs (planb4_L n))) (Qpower b (Z.of_nat n)).
Proof.
  intros b K n HK Hn.
  assert (Hfn : S02_CauchyComplete.Qle_bool
                  (inject_Z (Z.abs (planb4_L n)))
                  (Qpower b (Z.of_nat n)) = true).
  { apply (proj1 (forallb_forall (fun m => S02_CauchyComplete.Qle_bool
                     (inject_Z (Z.abs (planb4_L m)))
                     (Qpower b (Z.of_nat m))) (seq 0 K))).
    exact HK.
    apply in_seq. lia. }
  unfold S02_CauchyComplete.QleT'.
  rewrite Hfn. constructor.
Defined.

Lemma sl1_lzn_head_transfer :
  forall (b : Q) (K n : nat),
    sl1_lzn_head_ok b K = true -> (n < K)%nat ->
    S02_CauchyComplete.QleT'
      (inject_Z (Z.abs (planb4_LZn n))) (Qpower b (Z.of_nat n)).
Proof.
  intros b K n HK Hn.
  assert (Hfn : S02_CauchyComplete.Qle_bool
                  (inject_Z (Z.abs (planb4_LZn n)))
                  (Qpower b (Z.of_nat n)) = true).
  { apply (proj1 (forallb_forall (fun m => S02_CauchyComplete.Qle_bool
                     (inject_Z (Z.abs (planb4_LZn m)))
                     (Qpower b (Z.of_nat m))) (seq 0 K))).
    exact HK.
    apply in_seq. lia. }
  unfold S02_CauchyComplete.QleT'.
  rewrite Hfn. constructor.
Defined.

Lemma sl1_phi_band_head_transfer :
  forall (c : Q) (N len n : nat),
    sl1_phi_band_head_ok c N len = true -> (N <= n < N + len)%nat ->
    S02_CauchyComplete.QleT'
      (Qpower c (Z.of_nat n)) (inject_Z (planb4_Phi n)).
Proof.
  intros c N len n HK Hn.
  assert (Hfn : S02_CauchyComplete.Qle_bool
                  (Qpower c (Z.of_nat n))
                  (inject_Z (planb4_Phi n)) = true).
  { apply (proj1 (forallb_forall (fun m => S02_CauchyComplete.Qle_bool
                     (Qpower c (Z.of_nat m))
                     (inject_Z (planb4_Phi m))) (seq N len))).
    exact HK.
    apply in_seq. lia. }
  unfold S02_CauchyComplete.QleT'.
  rewrite Hfn. constructor.
Defined.

(* ============================================================ *)
(* Section 5: the falsification pin (unrestricted lower face).           *)
(*    At c = 34/25, n = 5: planb4_Phi 5 = 1 < (34/25)^5. This fixes the  *)
(*    boundary of the unrestricted face and justifies the offset form.   *)
(*    The conclusion is Set-carried, so the pin closes by Defined.       *)
(* ============================================================ *)

Example sl1_phi_face_falsified_n5 :
  S02_CauchyComplete.QltT (inject_Z (planb4_Phi 5))
    (Qpower ((34 # 25)%Q) 5).
Proof. vm_compute. reflexivity. Defined.

(* Assumption audit: one line per proof item. *)
Print Assumptions sl1_lcm_head_transfer.
Print Assumptions sl1_lzn_head_transfer.
Print Assumptions sl1_phi_band_head_transfer.
Print Assumptions sl1_phi_face_falsified_n5.
