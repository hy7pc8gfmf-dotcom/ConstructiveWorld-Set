(* ======================================================================== *)
(* hya_pstretch_chain.v - prime-power stretch chain extension, RED32-046.   *)
(* Mission. Four conditional-face moves, zero normality claims: (1) the     *)
(* chain extension pchain_from a len with the telescoping tooth pchain_from *)
(* a len * L a = L (a + len), the split identity, lattice monotonicity,     *)
(* window readings; (2) the prime-power layer family: computable trial-     *)
(* division primality and pk_layer k n (primes p with p^k <= n); the        *)
(* Chebyshev decomposition becomes the machine face pstretch_layer_eq_face  *)
(* (gap1_pstretch n = layer_prod n), at instance readings n = 5, 8, 12, 16, *)
(* 24, 27 plus a named Set-carried face, never claimed as a theorem; (3)    *)
(* the attempt ledger: the naive all-j family machine-dead at n = 16, the   *)
(* tier family floor-dead at q = 1; (4) premise-explicit arrows into the    *)
(* registered lattice and BBP window faces. E-a: L_n <= 2^(2n) is NOT       *)
(* proven here; GAP-1 analytic remainder, tag-qualified, never claimed.     *)
(* Dependencies. Rocq Stdlib (NArith, PeanoNat, Lia); C0_SetOrderQ (Set-    *)
(* level boolean-reflection carriers); the LIVE hya_sigma17_face (p2, s17_L, *)
(* s17_D, s17_wfac, s17_lattice2_face, s17_bbpwin_face, nleS/nltS pairs,    *)
(* p2 faces, hya_sigma17_bbp_cap); the LIVE hya_gap1_supply (gap1_stepq,    *)
(* gap1_pstretch and its L/div/mod/lat2/bbpwin supply faces), via .vo.      *)
(* Constructivity. Zero axioms, zero admits, zero classical imports, zero   *)
(* Sections, zero Coq.Reals; conditional faces ride explicit premise arrows *)
(* (assumptions into types); N and nat arithmetic only, zero float.         *)
(* Build. coqc -q -native-compiler no -bytecode-compiler yes -Q             *)
(* D:/ComplexAnalysis/ConstructiveWorld-Set/ConstructiveWorld_Live ""       *)
(* hya_pstretch_chain.v.                                                    *)
(* References. SHARED-BRIEF-PI-NORM (absent on disk at cleaning time, no    *)
(* md5 pin), sections 3-4; RED32-044 verdict 4.1-4.2 (S3-A2 single minimal  *)
(* supply action; mask 1 hlat2); RED32-044 s2 hya_gap1_supply.v:176-386;    *)
(* Chebyshev psi-theta layer decomposition (literature layer, tagged).      *)
(* ======================================================================== *)

From Stdlib Require Import NArith PeanoNat Lia.
Require Import C0_SetOrderQ hya_sigma17_face hya_gap1_supply.

(* -- *)
(* 1. The chain extension: interval stretch products                        *)
(* -- *)

(* [unconditional definition] the interval stretch product: the product    *)
(* of the exact per-step growth factors gap1_stepq over the step window    *)
(* [a, a + len).  The one-window case pchain_from 0 n IS the 044 carrier   *)
(* gap1_pstretch n (proven at pchain_to_pstretch below).                   *)
Fixpoint pchain_from (a len : nat) : N :=
  match len with
  | O => 1%N
  | S l => (pchain_from a l * gap1_stepq (a + l))%N
  end.

(* [unconditional] the chain-to-carrier tie: the one-window chain is the   *)
(* 044 stretch product verbatim                                            *)
Lemma pchain_to_pstretch : forall n : nat, pchain_from 0 n = gap1_pstretch n.
Proof.
  induction n as [|m IH].
  - reflexivity.
  - cbn [pchain_from gap1_pstretch]. rewrite IH. rewrite Nat.add_0_l.
    reflexivity.
Defined.

(* [unconditional] THE CHAIN TELESCOPING TOOTH: the interval stretch       *)
(* product times the left lattice value equals the right lattice value.    *)
(* This extends the 044 identity tooth gap1_pstretch_L (the a = 0 case)    *)
(* to every window: L_b / L_a is exact and equals the stretch over [a, b). *)
Lemma pchain_interval : forall a len : nat,
  (pchain_from a len * s17_L a = s17_L (a + len))%N.
Proof.
  intros a len. induction len as [|l' IH].
  - rewrite Nat.add_0_r. cbn [pchain_from]. rewrite N.mul_1_l. reflexivity.
  - cbn [pchain_from]. replace (a + S l')%nat with (S (a + l'))%nat by lia.
    transitivity (s17_L (a + l') * gap1_stepq (a + l'))%N.
    + assert (H1 : ((pchain_from a l' * gap1_stepq (a + l')) * s17_L a
                    = (pchain_from a l' * s17_L a) * gap1_stepq (a + l'))%N).
      { rewrite <- N.mul_assoc.
        rewrite (N.mul_comm (gap1_stepq (a + l')) (s17_L a)).
        rewrite N.mul_assoc. reflexivity. }
      rewrite H1. rewrite IH. reflexivity.
    + symmetry. apply gap1_L_step_exact.
Defined.

(* [unconditional] the chain split identity: a long window factors into    *)
(* two adjacent windows (the exact-division telescoping, cut form)         *)
Lemma pchain_split : forall a len1 len2 : nat,
  pchain_from a (len1 + len2)%nat
  = (pchain_from a len1 * pchain_from (a + len1) len2)%N.
Proof.
  intros a len1 len2. revert a. induction len2 as [|c' IH]; intros a.
  - rewrite Nat.add_0_r. rewrite N.mul_1_r. reflexivity.
  - replace (len1 + S c')%nat with (S (len1 + c'))%nat by lia.
    cbn [pchain_from]. rewrite IH. rewrite N.mul_assoc.
    rewrite Nat.add_assoc. reflexivity.
Defined.

(* [unconditional] the one-step lattice growth is nondecreasing:           *)
(* s17_L m <= s17_L (S m) (exact division through the 044 step tooth)      *)
Lemma chain_step_ge : forall m : nat, (s17_L m <= s17_L (S m))%N.
Proof.
  intro m.
  pose proof (s17_L_ge1 m) as H1.
  pose proof (gap1_lcm_step_mod m) as H2.
  assert (Hn0 : (s17_L m <> 0)%N) by lia.
  pose proof (gap1_div_exact (s17_L m) (s17_L (S m)) Hn0 H2) as Hexact.
  assert (Hq : (1 <= s17_L (S m) / s17_L m)%N).
  { destruct (N.eq_dec (s17_L (S m) / s17_L m) 0%N) as [E|NE]; [ | lia].
    rewrite E in Hexact. rewrite N.mul_0_r in Hexact.
    pose proof (s17_L_ge1 (S m)). lia. }
  assert (H : (s17_L m * 1 <= s17_L m * (s17_L (S m) / s17_L m))%N)
    by (apply N.mul_le_mono_l; lia).
  rewrite Hexact. rewrite N.mul_1_r in H. exact H.
Defined.

(* [unconditional] the lattice is monotone under additive shift:           *)
(* s17_L n <= s17_L (n + c) (the Chebyshev-route carrier monotonicity)     *)
Lemma chain_L_mono_add : forall n c : nat, (s17_L n <= s17_L (n + c))%N.
Proof.
  intros n c. induction c as [|c' IH].
  - rewrite Nat.add_0_r. apply N.le_refl.
  - replace (n + S c')%nat with (S (n + c'))%nat by lia.
    apply N.le_trans with (s17_L (n + c'))%N. exact IH. apply chain_step_ge.
Defined.

(* -- *)
(* 2. Chain readings (instances only; readings level, no universal claim)   *)
(* -- *)

(* [unconditional readings] the one-window chain at n = 12 is the lattice: *)
(* 27720                                                                   *)
Lemma pchain_read12 : pchain_from 0 12 = 27720%N.
Proof. vm_compute. reflexivity. Defined.

(* [unconditional readings] the window [6, 12) stretch times L_6 is L_12:  *)
(* the interval telescoping instance (462 = 7*2*3*1*11*1)                  *)
Lemma pchain_interval_read6 : (pchain_from 6 6 * s17_L 6 = s17_L 12)%N.
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* 3. Prime-power step family readings: the k = 1..4 chain teeth            *)
(* -- *)

(* Classically gap1_stepq m = p exactly when m + 1 is a prime power p^k.   *)
(* The k-family readings below pin the square teeth (k = 2: positions 4,   *)
(* 25), the cubic tooth (k = 3: position 27) and the fourth-power tooth    *)
(* (k = 4: position 16), plus the flat neighbour at 26.  Readings only:    *)
(* the general characterization needs prime-power machinery that is not    *)
(* on this tree (registered absent, D2 shape).                              *)

(* [unconditional readings] k = 2, p = 2: the step into 4 doubles          *)
Lemma chain_stepq_read3 : gap1_stepq 3 = 2%N.
Proof. vm_compute. reflexivity. Defined.

(* [unconditional readings] k = 2, p = 5: the step into 25 multiplies by 5 *)
Lemma chain_stepq_read24 : gap1_stepq 24 = 5%N.
Proof. vm_compute. reflexivity. Defined.

(* [unconditional readings] k = 3, p = 3: the step into 27 multiplies by 3 *)
Lemma chain_stepq_read26 : gap1_stepq 26 = 3%N.
Proof. vm_compute. reflexivity. Defined.

(* [unconditional readings] k = 4, p = 2: the step into 16 doubles         *)
Lemma chain_stepq_read15 : gap1_stepq 15 = 2%N.
Proof. vm_compute. reflexivity. Defined.

(* [unconditional readings] the flat neighbour: the step into 26 is unity  *)
(* (26 = 2 * 13 adds no new prime power)                                   *)
Lemma chain_stepq_read25flat : gap1_stepq 25 = 1%N.
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* 4. The prime-power layer family (computable primality, k-layer products) *)
(* -- *)

(* [unconditional definition] computable trial-division primality over N: *)
(* isprimeN p checks every d in [2, p-1] for exact division.  Zero axioms, *)
(* zero classical logic, purely computational.  NO theorem is claimed      *)
(* about this test beyond the two machine readings below: it is consumed   *)
(* only as a computable filter inside layer products.                      *)
Fixpoint trial_from (i : nat) (p : N) : bool :=
  match i with
  | O => true
  | S i' =>
      andb
        (if andb (N.leb 2%N (N.of_nat (S i'))) (N.ltb (N.of_nat (S i')) p)
         then negb (N.eqb (p mod N.of_nat (S i')) 0%N)
         else true)
        (trial_from i' p)
  end.

Definition isprimeN (p : N) : bool := andb (N.leb 2%N p) (trial_from (N.to_nat p) p).

(* [unconditional readings] the primality face readings: 23 is prime,      *)
(* 25 = 5^2 is not                                                         *)
Lemma chain_isprime_read23 : isprimeN 23%N = true.
Proof. vm_compute. reflexivity. Defined.

Lemma chain_isprime_read25 : isprimeN 25%N = false.
Proof. vm_compute. reflexivity. Defined.

(* [unconditional definition] the k-th prime layer: pk_layer k n is the    *)
(* product of the primes p <= n with p^k <= n.  Classical content: the     *)
(* Chebyshev theta layer at k.  This is a Definition, not a claim.         *)
Fixpoint pl_from (i : nat) (k n : nat) : N :=
  match i with
  | O => 1%N
  | S i' =>
      let p := N.of_nat (S i') in
      if andb (isprimeN p) (N.leb (N.pow p (N.of_nat k)) (N.of_nat n))
      then (p * pl_from i' k n)%N
      else pl_from i' k n
  end.

Definition pk_layer (k n : nat) : N := pl_from n k n.

(* [unconditional definition] the layer sum face carrier: layer_prod n is  *)
(* the product of the layers k = 1..n.  For k above log2 n the layer is    *)
(* the empty product 1, so the range [1, n] covers the classical finite    *)
(* decomposition psi = theta + theta + ... over all exponents.             *)
Fixpoint layer_from (k n : nat) : N :=
  match k with
  | O => 1%N
  | S k' => (layer_from k' n * pk_layer (S k') n)%N
  end.

Definition layer_prod (n : nat) : N := layer_from n n.

(* -- *)
(* 5. The layer face: named, Set-carried, conjecture-tagged, readings only  *)
(* -- *)

(* [unconditional definition·face statement] the prime-power layer         *)
(* decomposition face: the stretch product equals the prime layer product. *)
(* Classical content (literature layer): psi(x) = theta(x) +               *)
(* theta(sqrt x) + theta(cuberoot x) + ... is the identity behind the      *)
(* prime-power form of the lcm.  Machine status: instance readings only    *)
(* (section 6); the general statement needs prime factorization machinery  *)
(* (p-adic valuations of the lcm), registered absent on this tree.          *)
(* NEVER claimed as a theorem anywhere in this module.                     *)
Definition pstretch_layer_eq_face : Set :=
  forall n : nat, NeqS (gap1_pstretch n) (layer_prod n).

(* -- *)
(* 6. Layer readings: the identity holds at the six machine anchors         *)
(* -- *)

(* [unconditional readings] the prime layer product equals the stretch     *)
(* product at n = 5 (60), 8 (840), 12 (27720), 16 (720720), 24            *)
(* (5354228880), 27 (80313433200).  Instance-level machine checks: zero    *)
(* universal claim.                                                        *)
Lemma chain_layer_read5 : NeqS (gap1_pstretch 5) (layer_prod 5).
Proof. vm_compute. reflexivity. Defined.

Lemma chain_layer_read8 : NeqS (gap1_pstretch 8) (layer_prod 8).
Proof. vm_compute. reflexivity. Defined.

Lemma chain_layer_read12 : NeqS (gap1_pstretch 12) (layer_prod 12).
Proof. vm_compute. reflexivity. Defined.

Lemma chain_layer_read16 : NeqS (gap1_pstretch 16) (layer_prod 16).
Proof. vm_compute. reflexivity. Defined.

Lemma chain_layer_read24 : NeqS (gap1_pstretch 24) (layer_prod 24).
Proof. vm_compute. reflexivity. Defined.

Lemma chain_layer_read27 : NeqS (gap1_pstretch 27) (layer_prod 27).
Proof. vm_compute. reflexivity. Defined.

(* [unconditional readings] the layer product is monotone at the 8/12      *)
(* anchor pair (readings-level monotonicity pin; the general lemma is      *)
(* deferred with the layer face)                                           *)
Lemma chain_layer_mono_read8_12 : NleS (layer_prod 8) (layer_prod 12).
Proof. vm_compute. reflexivity. Defined.

(* -- *)
(* 7. The honest attempt ledger: the naive all-j layer family is DEAD       *)
(* -- *)

(* [unconditional definition] the naive layer family: powers of every j,  *)
(* composite j included.  At a position with several representations       *)
(* (16 = 2^4 = 4^2) this counts the step tooth twice, so the naive         *)
(* product OVERCOUNTS the stretch.  Cast as definitions only so the dead   *)
(* control below is a machine reading.                                      *)
Definition naive_fac (j k n : nat) : N :=
  let pj := (N.pow (N.of_nat j) (N.of_nat k))%N in
  if N.leb pj (N.of_nat n) then gap1_stepq (N.to_nat (N.pred pj)) else 1%N.

Fixpoint naive_from (j k n : nat) : N :=
  match j with
  | O => 1%N
  | S j' => (naive_from j' k n * naive_fac (S j') k n)%N
  end.

Definition naive_layer_k (k n : nat) : N := naive_from n k n.

Fixpoint naive_layers (k n : nat) : N :=
  match k with
  | O => 1%N
  | S k' => (naive_layers k' n * naive_layer_k (S k') n)%N
  end.

Definition naive_layer_prod (n : nat) : N := naive_layers n n.

(* -- *)
(* 8. Negative controls (designed red; machine-zero-float)                  *)
(* -- *)

(* [unconditional·negative control] nc1 refutes the claim: the naive       *)
(* all-j layer family telescopes to the stretch product.  At n = 16 the    *)
(* position 16 = 2^4 = 4^2 is counted in layer 4 (j = 2) AND in layer 2    *)
(* (j = 4), so the factor 2 enters twice beyond the genuine k = 1 layer.   *)
(* The machine verdict: naive_layer_prod 16 = 34594560 is NOT 720720.      *)
Theorem chain_nc1_naive_overcount_refuted :
  N.eqb (naive_layer_prod 16) (gap1_pstretch 16) = false.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·negative control] nc2 refutes the claim: one single      *)
(* layer carries the whole stretch.  P_2 at n = 24 is 2 * 3 = 6, the       *)
(* stretch is 5354228880.                                                  *)
Theorem chain_nc2_single_layer_refuted :
  N.eqb (pk_layer 2 24) (gap1_pstretch 24) = false.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·negative control] nc3 refutes the claim: the position    *)
(* 16 is flat in the chain.  16 = 2^4 is a prime power, the step tooth is  *)
(* 2.                                                                      *)
Theorem chain_nc3_position16_flat_refuted : N.eqb (gap1_stepq 15) 1%N = false.
Proof. vm_compute. reflexivity. Qed.

(* [unconditional·negative control] nc4 refutes the claim: the theta       *)
(* layer alone is the lattice.  P_1 at n = 5 is 2 * 3 * 5 = 30, the        *)
(* stretch is 60 (the square layer 2 is needed).                           *)
Theorem chain_nc4_theta_alone_refuted :
  N.eqb (pk_layer 1 5) (gap1_pstretch 5) = false.
Proof. vm_compute. reflexivity. Qed.

(* -- *)
(* 9. The layer-bound tier family and its integer floor                     *)
(* -- *)

(* [unconditional definition] the layer-bound tier family at integer       *)
(* slope q: the layer product is bounded by 2^(q*n)                        *)
Definition layer_bound_tier (q : nat) : Set :=
  forall n : nat, NleS (layer_prod n) (p2 (q * n)).

(* [unconditional] the layer-bound witness: layer_prod 5 = 60 > 2^5 = 32  *)
Lemma chain_layer_witness_n5 : NltS (p2 5) (layer_prod 5).
Proof. vm_compute. reflexivity. Defined.

(* [unconditional] the integer floor: layer_bound_tier 1 is machine-dead   *)
(* at the n = 5 witness, so the alive integer window starts at q = 2 (the  *)
(* same floor shape as the 044 stretch-tier family, at the layer carrier)  *)
Theorem chain_layer_tier1_dead : layer_bound_tier 1 -> False.
Proof.
  intro h.
  pose proof (s17_nleS_elim _ _ (h 5)) as Hb.
  replace (1 * 5)%nat with 5%nat in Hb by lia.
  pose proof (s17_nltS_elim _ _ chain_layer_witness_n5) as Hw.
  lia.
Defined.

(* -- *)
(* 10. The chain-bound face and the premise-explicit arrows into the        *)
(*     registered faces (zero Sections; assumptions into types)            *)
(* -- *)

(* [unconditional definition·face statement] the chain-bound face: the    *)
(* one-window stretch chain is bounded by 2^(2n).  Whether it holds is    *)
(* the GAP-1 analytic remainder (equivalent to the registered lattice     *)
(* face by the two arrows below): conjecture-layer, tagged, never claimed *)
Definition pchain_bound_face : Set :=
  forall n : nat, NleS (pchain_from 0 n) (p2 (2 * n)).

(* [CONDITIONAL·premise-explicit arrow] the chain bound supplies the       *)
(* registered lattice face (the hlat2 domain supply tooth, forward)        *)
Theorem chain_bound_to_lat2 : pchain_bound_face -> s17_lattice2_face.
Proof.
  intro h. unfold s17_lattice2_face. intro n. apply s17_nleS_intro.
  rewrite <- (gap1_pstretch_L n). rewrite <- (pchain_to_pstretch n).
  apply s17_nleS_elim. apply h.
Defined.

(* [CONDITIONAL·premise-explicit arrow] the registered lattice face        *)
(* supplies the chain bound (reverse direction: the two faces are          *)
(* machine-equivalent, the chain face is the windowed shape of the same    *)
(* demand)                                                                 *)
Theorem chain_lat2_to_bound : s17_lattice2_face -> pchain_bound_face.
Proof.
  intro h. intro n. apply s17_nleS_intro.
  rewrite (pchain_to_pstretch n). rewrite (gap1_pstretch_L n).
  apply s17_nleS_elim. apply h.
Defined.

(* [CONDITIONAL·premise-explicit arrow] the layer face plus a layer bound  *)
(* supply the registered lattice face: the Chebyshev-route supply shape    *)
(* S3-A2 as a premise-explicit arrow.  Both premises are conjecture-layer  *)
(* faces; nothing here claims either.                                      *)
Theorem chain_layer_eq_bound_to_lat2 :
  pstretch_layer_eq_face -> layer_bound_tier 2 -> s17_lattice2_face.
Proof.
  intros He Hb n. apply s17_nleS_intro.
  rewrite <- (gap1_pstretch_L n).
  assert (Heq : (gap1_pstretch n = layer_prod n)%N)
    by (apply N.eqb_eq; destruct (He n); reflexivity).
  rewrite Heq. apply s17_nleS_elim. apply Hb.
Defined.

(* -- *)
(* 11. Four-factor cap consumption wiring (the 4,2,1,1 weight structure)    *)
(* -- *)

(* [CONDITIONAL·premise-explicit arrow] the per-term four-factor amplitude *)
(* majorant is supplied from the chain bound: wfac K k D_K <=              *)
(* 2^(3 + 2*(8K+6)) (consumes s17_wfac_le_8D pointwise, the absolute       *)
(* weights 4+2+1+1 = 8, and the chain bound at the 8K+6 window)            *)
Theorem chain_wfac_supplied : pchain_bound_face -> forall K k : nat,
  NleS (s17_wfac K k (s17_D K)) (p2 (3 + 2 * (8 * K + 6))).
Proof.
  intros h K k. apply s17_nleS_intro.
  apply N.le_trans with (8 * s17_D K)%N.
  - apply s17_nleS_elim. apply s17_wfac_le_8D.
  - apply N.le_trans with (8 * p2 (2 * (8 * K + 6)))%N.
    + apply N.mul_le_mono_l.
      assert (HP : (pchain_from 0 (8 * K + 6) <= p2 (2 * (8 * K + 6)))%N)
        by (apply s17_nleS_elim; apply h).
      unfold s17_D. rewrite <- (gap1_pstretch_L (8 * K + 6)).
      rewrite <- (pchain_to_pstretch (8 * K + 6)). exact HP.
    + rewrite <- gap1_p2_3. rewrite (s17_p2_add 3 (2 * (8 * K + 6))).
      apply N.le_refl.
Defined.

(* [CONDITIONAL·premise-explicit arrow] the chain bound lands the          *)
(* registered BBP window face 2^(20K+16): the proof consumes the           *)
(* four-factor cap hya_sigma17_bbp_cap (BBP_M K < 16 * D_K * 16^K, the     *)
(* 4,2,1,1 weight structure) and supplies D_K at the 8K+6 window through   *)
(* the chain telescoping tooth (mirror of face.v:626-647 with the chain    *)
(* premise instead of the Section premise)                                  *)
Theorem chain_bbpwin : pchain_bound_face -> s17_bbpwin_face.
Proof.
  intro h. unfold s17_bbpwin_face. intro K. apply s17_nltS_intro.
  pose proof (s17_nltS_elim _ _ (hya_sigma17_bbp_cap K)) as Hcap.
  assert (HD : (s17_D K <= p2 (2 * (8 * K + 6)))%N).
  { assert (HP : (pchain_from 0 (8 * K + 6) <= p2 (2 * (8 * K + 6)))%N)
      by (apply s17_nleS_elim; apply h).
    unfold s17_D. rewrite <- (gap1_pstretch_L (8 * K + 6)).
    rewrite <- (pchain_to_pstretch (8 * K + 6)). exact HP. }
  assert (Hp16 : (p16 K = p2 (4 * K)%nat)%N) by apply s17_p16_eq_p2.
  rewrite Hp16 in Hcap.
  assert (H16 : (16 * s17_D K * p2 (4 * K)
                 <= p2 4 * s17_D K * p2 (4 * K))%N).
  { rewrite <- s17_p2_4. apply N.le_refl. }
  assert (Hmul : (p2 4 * s17_D K * p2 (4 * K)
                  <= p2 4 * p2 (2 * (8 * K + 6)) * p2 (4 * K))%N).
  { apply N.mul_le_mono_r. apply N.mul_le_mono_l. exact HD. }
  assert (Hjoin : (p2 4 * p2 (2 * (8 * K + 6)) * p2 (4 * K)
                   = p2 (4 + (2 * (8 * K + 6) + 4 * K)))%N).
  { rewrite (s17_p2_add 4 (2 * (8 * K + 6) + 4 * K)).
    rewrite (s17_p2_add (2 * (8 * K + 6)) (4 * K)).
    rewrite N.mul_assoc. reflexivity. }
  assert (Hfin : (p2 (4 + (2 * (8 * K + 6) + 4 * K)) = p2 (20 * K + 16))%N)
    by (f_equal; lia).
  lia.
Defined.

(* [CONDITIONAL·premise-explicit arrow] the composed wire: the chain       *)
(* bound reaches the BBP window through the 044 supply module's own        *)
(* arrows (gap1_lat2_supply then gap1_supply_bbpwin), i.e. the whole       *)
(* four-factor consumption of the 044 module is reused verbatim behind the  *)
(* chain equivalence                                                       *)
Theorem chain_bbpwin_composed : pchain_bound_face -> s17_bbpwin_face.
Proof.
  intro h. apply gap1_supply_bbpwin. apply gap1_lat2_supply.
  apply chain_bound_to_lat2. exact h.
Defined.

(* -- *)
(* 12. Reading ledger and conjecture layer (comments only, never theorems)  *)
(* -- *)

(* READING (machine, this session): the chain teeth at prime-power         *)
(* positions fire exactly as the classical prime-power characterization    *)
(* predicts: stepq 3 = 2 (4 = 2^2), stepq 24 = 5 (25 = 5^2), stepq 26 = 3  *)
(* (27 = 3^3), stepq 15 = 2 (16 = 2^4), stepq 25 = 1 (26 flat).  The       *)
(* one-window chain equals the lattice at n = 12 (27720) and the window    *)
(* [6,12) telescoping closes 462 * 60 = 27720.                             *)
(*                                                                         *)
(* [CONJECTURE·Chebyshev-route·literature layer] the layer decomposition   *)
(* psi = theta + theta(sqrt) + theta(cuberoot) + ... at x = n gives        *)
(* gap1_pstretch n = layer_prod n for every n; this module machine-checks  *)
(* the six instance anchors (5, 8, 12, 16, 24, 27) and carries the face    *)
(* pstretch_layer_eq_face as a Set statement.  The general statement       *)
(* needs the p-adic valuation account of the lcm (prime factorization      *)
(* machinery), registered absent on this tree (D2 shape, 044 verdict        *)
(* section 2.4 item 2).  Zero universal theorem cast.                      *)
(*                                                                         *)
(* [ATTEMPT LEDGER·machine-adjudicated] the naive all-j layer family       *)
(* (composite powers included) is machine-DEAD at n = 16 (nc1): position   *)
(* 16 = 2^4 = 4^2 is counted twice, so the naive product overcounts        *)
(* (34594560 vs 720720).  Single-layer completeness is dead (nc2, nc4).    *)
(* The prime-only layer family survives every machine anchor but carries   *)
(* no general proof on this tree.                                           *)
(*                                                                         *)
(* [CONJECTURE·GAP-1 remainder] pchain_bound_face and                     *)
(* pstretch_layer_eq_face are the same analytic remainder as the           *)
(* registered lattice face hlat2 (the arrows of section 10 are two-way     *)
(* at the chain face): supplying either closes GAP-1 by construction.      *)
(* Both are conjecture-layer; neither is claimed.  The layer-bound tier    *)
(* family is floor-dead at q = 1 (chain_layer_tier1_dead), so the alive    *)
(* integer window starts at q = 2, matching the 044 stretch-tier floor.    *)
(*                                                                         *)
(* E-a anchor: nothing here proves normality of pi and nothing here        *)
(* proves L_n <= 2^(2n); every conditional route rides an explicit         *)
(* premise arrow; the sigma = 3 composite stays conditional-face           *)
(* engineering on the ln2 family; zero Coq.Reals, zero classical logic.    *)
(* -- *)

(* -- *)
(* 13. Assumption census (the abl9 pattern; zero Section, all Closed)       *)
(* -- *)

Print Assumptions pchain_from.
Print Assumptions pchain_to_pstretch.
Print Assumptions pchain_interval.
Print Assumptions pchain_split.
Print Assumptions chain_step_ge.
Print Assumptions chain_L_mono_add.
Print Assumptions pchain_read12.
Print Assumptions pchain_interval_read6.
Print Assumptions chain_stepq_read3.
Print Assumptions chain_stepq_read24.
Print Assumptions chain_stepq_read26.
Print Assumptions chain_stepq_read15.
Print Assumptions chain_stepq_read25flat.
Print Assumptions trial_from.
Print Assumptions isprimeN.
Print Assumptions chain_isprime_read23.
Print Assumptions chain_isprime_read25.
Print Assumptions pl_from.
Print Assumptions pk_layer.
Print Assumptions layer_from.
Print Assumptions layer_prod.
Print Assumptions pstretch_layer_eq_face.
Print Assumptions chain_layer_read5.
Print Assumptions chain_layer_read8.
Print Assumptions chain_layer_read12.
Print Assumptions chain_layer_read16.
Print Assumptions chain_layer_read24.
Print Assumptions chain_layer_read27.
Print Assumptions chain_layer_mono_read8_12.
Print Assumptions naive_fac.
Print Assumptions naive_from.
Print Assumptions naive_layer_k.
Print Assumptions naive_layers.
Print Assumptions naive_layer_prod.
Print Assumptions chain_nc1_naive_overcount_refuted.
Print Assumptions chain_nc2_single_layer_refuted.
Print Assumptions chain_nc3_position16_flat_refuted.
Print Assumptions chain_nc4_theta_alone_refuted.
Print Assumptions layer_bound_tier.
Print Assumptions chain_layer_witness_n5.
Print Assumptions chain_layer_tier1_dead.
Print Assumptions pchain_bound_face.
Print Assumptions chain_bound_to_lat2.
Print Assumptions chain_lat2_to_bound.
Print Assumptions chain_layer_eq_bound_to_lat2.
Print Assumptions chain_wfac_supplied.
Print Assumptions chain_bbpwin.
Print Assumptions chain_bbpwin_composed.
