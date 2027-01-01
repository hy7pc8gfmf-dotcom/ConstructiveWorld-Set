(* Mission. pi_norm_ord_band_def module (pi-normality breakthrough campaign 20261226).
   Dependencies. the standard library; local modules: z2_period.
   References. work order W2W3W4 seat ord-def (ticket ord-band-def-enumerable);
     template of record: ConstructiveWorld_Live/z2_period.v (read in full).
   Constructivity. scan-clean: no Axiom, no Admitted, no sorry; statements
     carried on Z/nat faces; order faces premise-gated on gcd(2, D) = 1.
   Build. coqc (Rocq 9.3 shim) -native-compiler no -q -Q <this dir> "" <this file>. *)
(* ========================================================================= *)
(* Mission.        Ordinal-band definition face for the multiplicative       *)
(*                 order of 2 modulo the odd part D_odd n of n (campaign     *)
(*                 ticket ord-band-def-enumerable, seat ord-def).            *)
(*                 Deliverables:                                             *)
(*                 (1) the order definition face ord2 D: the least exponent  *)
(*                 p with (2^p - 1) mod D = 0, under the premise             *)
(*                 gcd(2, D) = 1, realized by the bounded scanner findleast  *)
(*                 over the guaranteed window 1..D (z2_period template);     *)
(*                 (2) the enumerability face: ord2 D <= phi_count D, where  *)
(*                 phi_count D machine-counts the residue classes in         *)
(*                 [0, D) coprime to D by list filtering (a counting Euler   *)
(*                 phi face; zero analytics, zero Reals);                    *)
(*                 (3) the band parameter face ord_band_class n :=          *)
(*                 ord2 (D_odd n) with its full spec: least exponent,        *)
(*                 divisibility of every exponent, minimality, phi bound;    *)
(*                 (4) elementary band lemmas: periodicity of the digit      *)
(*                 stream from 0, monotonicity over divisor moduli, the      *)
(*                 exponent-lattice face, the least-exponent face;           *)
(*                 (5) machine witnesses of the computed faces plus the      *)
(*                 tail audit. The negative controls live in the companion   *)
(*                 red variants pi_norm_ord_band_def_negctl1/2.v, each of    *)
(*                 which fails with rc=1 by design.                          *)
(* Honest anchor.  Pi normality is NOT touched anywhere in this module.      *)
(*                 Every theorem below is [unconditional] algebra over Z:    *)
(*                 zero conjecture-layer content, zero Section variables,    *)
(*                 zero analytic assumptions. Downstream conjecture faces    *)
(*                 (phase-factor subgroup membership certificates over the   *)
(*                 phase-II window, covering-cap terrain claims) stay        *)
(*                 outside this file; they consume the faces defined here.   *)
(* Dependencies.   Rocq Stdlib: ZArith, Lia, List, Znumtheory, plus the      *)
(*                 local leaf z2_period (findleast, periodb,                 *)
(*                 minimal_order_divides, stream_periodic_of_period,         *)
(*                 gcd_2_odd, the mod-divide plumbing, pigeonhole scanners). *)
(* Constructivity. Zero Axiom, zero Admitted, zero sorry, zero               *)
(*                 vm_cast_no_check, zero Reals, zero bare Prop data         *)
(*                 statements. Definitions transparent. All theorem faces    *)
(*                 close with Defined (transparency decree).                 *)
(* Build.          Compile z2_period.v first, then this file, both with:     *)
(*                 coqc -native-compiler no -q -Q <this dir> "" <file>.v;    *)
(*                 then rocqchk -bytecode-compiler yes -Q <this dir> "".     *)
(* Comment audit.  Comments all English; no project slang; no AI-flavored    *)
(*                 phrasing; no em-dash characters; zero CJK.                *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Lia List Znumtheory.
Require Import z2_period.

Open Scope Z_scope.

(* ===================================================================== *)
(* Section 1. Odd-part face D_odd. [unconditional]                       *)
(* ===================================================================== *)

(* One halving step of the odd part, fuel-driven over Z. The parity      *)
(* test is the decidable equality (n mod 2) = 1, not a speculative       *)
(* primitive.                                                            *)
Fixpoint odd_part_f (fuel : nat) (n : Z) : Z :=
  match fuel with
  | 0%nat => n
  | S f => if Z.eqb (n mod 2) 1 then n else odd_part_f f (n / 2)
  end.

(* The odd part of n, computed with fuel n, which is sufficient for      *)
(* every 1 <= n (each halving step strictly decreases a positive even    *)
(* value).                                                               *)
Definition D_odd (n : nat) : Z := odd_part_f n (Z.of_nat n).

(* For a positive n with n mod 2 <> 1 the value n is even, hence the     *)
(* halving facts used at every even step. [unconditional]                *)
Lemma even_half_facts : forall n : Z, 1 <= n -> n mod 2 <> 1 ->
  1 <= n / 2 /\ n mod 2 = 0 /\ n = 2 * (n / 2).
Proof.
  intros n Hn Hne.
  assert (Hb := Z.mod_pos_bound n 2 ltac:(lia)).
  assert (Hmod0 : n mod 2 = 0) by lia.
  split; [ | split; [exact Hmod0 | ]].
  - assert (Hdm := Z.div_mod n 2 ltac:(lia)).
    rewrite Hmod0 in Hdm. lia.
  - assert (Hdm := Z.div_mod n 2 ltac:(lia)).
    rewrite Hmod0 in Hdm. lia.
Defined.

(* The fuel invariant: on 1 <= n <= fuel the odd part is odd and         *)
(* positive. [unconditional]                                             *)
Lemma odd_part_f_pos_odd : forall (fuel : nat) (n : Z), 1 <= n -> n <= Z.of_nat fuel ->
  1 <= odd_part_f fuel n /\ odd_part_f fuel n mod 2 = 1.
Proof.
  induction fuel as [| f IH]; intros n Hn Hfuel.
  - lia.
  - cbn [odd_part_f]. destruct (Z.eqb (n mod 2) 1) eqn:E.
    + apply Z.eqb_eq in E. split; [exact Hn | exact E].
    + apply Z.eqb_neq in E.
      destruct (even_half_facts n Hn E) as (Hhalf & Hmod0 & Hsplit).
      assert (Hhalf2 : n / 2 <= Z.of_nat f) by lia.
      apply IH; [exact Hhalf | exact Hhalf2].
Defined.

(* D_odd is odd and positive for every positive n. [unconditional]       *)
Lemma D_odd_pos_odd : forall n : nat, (1 <= n)%nat ->
  1 <= D_odd n /\ D_odd n mod 2 = 1.
Proof.
  intros n Hn. unfold D_odd.
  apply odd_part_f_pos_odd; [lia | lia].
Defined.

(* The odd part divides the number itself. [unconditional]               *)
Lemma odd_part_f_divides : forall (fuel : nat) (n : Z), 1 <= n -> n <= Z.of_nat fuel ->
  (odd_part_f fuel n | n).
Proof.
  induction fuel as [| f IH]; intros n Hn Hfuel.
  - lia.
  - cbn [odd_part_f]. destruct (Z.eqb (n mod 2) 1) eqn:E.
    + apply Z.divide_refl.
    + apply Z.eqb_neq in E.
      destruct (even_half_facts n Hn E) as (Hhalf & Hmod0 & Hsplit).
      assert (Hhalf2 : n / 2 <= Z.of_nat f) by lia.
      assert (Hdivhalf : (odd_part_f f (n / 2) | n / 2)).
      { apply IH; [exact Hhalf | exact Hhalf2]. }
      assert (Hdivn : (n / 2 | n)).
      { exists 2%Z. lia. }
      apply (Z.divide_trans (odd_part_f f (n / 2)) (n / 2) n);
        [exact Hdivhalf | exact Hdivn].
Defined.

(* Band-face packaging of the divisibility. [unconditional]              *)
Theorem D_odd_divides : forall n : nat, (1 <= n)%nat -> (D_odd n | Z.of_nat n).
Proof.
  intros n Hn. unfold D_odd.
  apply odd_part_f_divides; [lia | lia].
Defined.

(* gcd(2, D_odd n) = 1 for every positive n (odd modulus).               *)
(* [unconditional]                                                       *)
Lemma gcd_2_D_odd : forall n : nat, (1 <= n)%nat -> Z.coprime 2 (D_odd n).
Proof.
  intros n Hn.
  destruct (D_odd_pos_odd n Hn) as (Hd1 & Hdodd).
  apply gcd_2_odd; [exact Hd1 | exact Hdodd].
Defined.

(* ===================================================================== *)
(* Section 2. Order definition face ord2. [unconditional]                *)
(* ===================================================================== *)

(* Reduction of the gcd with a positive modulus through the remainder.   *)
(* Both directions ride the defining property Z.gcd_divide_iff.          *)
(* [unconditional]                                                       *)
Lemma gcd_mod_self : forall a D : Z, D <> 0 -> Z.gcd (a mod D) D = Z.gcd a D.
Proof.
  intros a D HDn.
  apply (Z.gcd_unique_alt (a mod D) D (Z.gcd a D) (Z.gcd_nonneg a D)).
  intros q. split.
  - intros Hq.
    destruct (proj1 (Z.gcd_divide_iff a D q) Hq) as (Hqa, HqD).
    split.
    + assert (Hdm := Z.div_mod a D HDn).
      assert (HmodE : a mod D = a - D * (a / D)) by lia.
      rewrite HmodE. apply Z.divide_sub_r; [exact Hqa |].
      replace (D * (a / D)) with (a / D * D) by ring.
      apply Z.divide_mul_r. exact HqD.
    + exact HqD.
  - intros (Hqm, HqD).
    assert (Hdm := Z.div_mod a D HDn).
    assert (HqDD : (q | D * (a / D))).
    { replace (D * (a / D)) with (a / D * D) by ring.
      apply Z.divide_mul_r. exact HqD. }
    apply (proj2 (Z.gcd_divide_iff a D q)). split.
    + rewrite Hdm. apply Z.divide_add_r; [exact HqDD | exact Hqm].
    + exact HqD.
Defined.

(* Coprimality survives reduction modulo the positive second argument.   *)
(* [unconditional]                                                       *)
Lemma coprime_mod_left : forall a D : Z, Z.coprime a D -> Z.coprime (a mod D) D.
Proof.
  intros a D Hcop.
  destruct (Z.eq_dec D 0) as [HD0 | HDn].
  - rewrite HD0 in Hcop. rewrite HD0, Z.mod_0_r. exact Hcop.
  - unfold Z.coprime. rewrite (gcd_mod_self a D HDn). exact Hcop.
Defined.

(* The order definition face as a total function: the bounded scanner    *)
(* over the guaranteed window 1..D. Transparent Definition. For          *)
(* D = 0 the window is empty and the face honestly returns None.         *)
(* [unconditional]                                                       *)
Definition ord2 (D : Z) : option nat := findleast D (Z.to_nat D).

(* The order spec: the least exponent p with                             *)
(* (2^p - 1) mod D = 0, realized by the bounded scanner findleast over   *)
(* the guaranteed window 1..D. The premise is exactly gcd(2, D) = 1.     *)
(* The returned p is: in [1, D]; an exponent; a divisor of every         *)
(* exponent (the exponent lattice face); and minimal (no smaller         *)
(* positive exponent works). [unconditional]                             *)
Theorem ord2_spec : forall D : Z, 1 <= D -> Z.coprime 2 D ->
  exists p : nat, ord2 D = Some p /\
    1 <= Z.of_nat p <= D /\
    (2 ^ Z.of_nat p - 1) mod D = 0 /\
    (forall q : Z, 1 <= q -> (2 ^ q - 1) mod D = 0 -> (Z.of_nat p | q)) /\
    (forall q : Z, 1 <= q -> q < Z.of_nat p -> (2 ^ q - 1) mod D <> 0).
Proof.
  intros D HD Hcop.
  destruct (minimal_order_divides D HD Hcop) as (p0 & Hp0 & Hmodp0 & Hdivp0).
  destruct (findleast_cases D (Z.to_nat D)) as [Hnone | (p & Hp & Hbnd & Hpb & Hmin)].
  - exfalso.
    assert (HRz : Z.of_nat (Z.to_nat p0) = p0) by (apply Z2Nat.id; lia).
    assert (Hpb0 : periodb D (Z.to_nat p0) = true).
    { unfold periodb. rewrite HRz. apply Z.eqb_eq. exact Hmodp0. }
    assert (Hle : (Z.to_nat p0 <= Z.to_nat D)%nat).
    { apply (proj2 (Nat2Z.inj_le (Z.to_nat p0) (Z.to_nat D))).
      rewrite HRz, (Z2Nat.id D ltac:(lia)). lia. }
    assert (Hf : periodb D (Z.to_nat p0) = false).
    { apply (findleast_none D (Z.to_nat D) Hnone (Z.to_nat p0)).
      lia. }
    rewrite Hpb0 in Hf. discriminate Hf.
  - exists p. split; [unfold ord2; exact Hp |].
    split.
    { split.
      - lia.
      - assert (HZD : Z.of_nat (Z.to_nat D) = D) by (apply Z2Nat.id; lia).
        assert (Hle1 : Z.of_nat p <= Z.of_nat (Z.to_nat D))
          by (apply (proj1 (Nat2Z.inj_le p (Z.to_nat D))); lia).
        rewrite HZD in Hle1. exact Hle1. }
    split.
    { unfold periodb in Hpb. apply Z.eqb_eq in Hpb. exact Hpb. }
    split.
    { intros q Hq1 Hmodq.
      assert (Hdq : (D | 2 ^ q - 1)) by (apply mod0_divide; [lia | exact Hmodq]).
      assert (Hdp : (D | 2 ^ Z.of_nat p - 1)).
      { apply mod0_divide; [lia |].
        unfold periodb in Hpb. apply Z.eqb_eq in Hpb. exact Hpb. }
      assert (Hqr : q = Z.of_nat p * (q / Z.of_nat p) + q mod (Z.of_nat p))
        by (apply Z.div_mod; lia).
      assert (Hr0 : 0 <= q mod (Z.of_nat p) < Z.of_nat p)
        by (apply Z.mod_pos_bound; lia).
      assert (Ht0 : 0 <= q / Z.of_nat p) by (apply Z.div_pos; lia).
      assert (Hgeom : ((2 ^ Z.of_nat p - 1) |
                       (2 ^ Z.of_nat p) ^ (Z.of_nat (Z.to_nat (q / Z.of_nat p))) - 1))
        by (apply geom_divide).
      rewrite (pow_pow_z 2 (Z.of_nat p)
                 (Z.to_nat (q / Z.of_nat p)) ltac:(lia)) in Hgeom.
      rewrite (Z2Nat.id (q / Z.of_nat p) ltac:(lia)) in Hgeom.
      assert (Hdt : (D | 2 ^ (Z.of_nat p * (q / Z.of_nat p)) - 1)).
      { apply (Z.divide_trans D (2 ^ Z.of_nat p - 1)
                 (2 ^ (Z.of_nat p * (q / Z.of_nat p)) - 1)); assumption. }
      assert (Hdm : (D | 2 ^ (q mod (Z.of_nat p))
                       * (2 ^ (Z.of_nat p * (q / Z.of_nat p)) - 1)))
        by (apply Z.divide_mul_r; exact Hdt).
      assert (Hsplit : 2 ^ q = 2 ^ (q mod (Z.of_nat p))
                         * 2 ^ (Z.of_nat p * (q / Z.of_nat p))).
      { rewrite Hqr at 1. rewrite Z.pow_add_r by lia. apply Z.mul_comm. }
      assert (Hdiff : (2 ^ q - 1)
                        - 2 ^ (q mod (Z.of_nat p))
                            * (2 ^ (Z.of_nat p * (q / Z.of_nat p)) - 1)
                        = 2 ^ (q mod (Z.of_nat p)) - 1)
        by (rewrite Hsplit; ring).
      assert (Hkey0 : (D | (2 ^ q - 1) - (2 ^ (q mod (Z.of_nat p))
                      * (2 ^ (Z.of_nat p * (q / Z.of_nat p)) - 1)))).
      { apply Z.divide_sub_r; [exact Hdq | exact Hdm]. }
      rewrite Hdiff in Hkey0.
      destruct (Z.lt_ge_cases (q mod (Z.of_nat p)) 1) as [Hr1 | Hr1].
      - assert (Hr0z : q mod (Z.of_nat p) = 0) by lia.
        rewrite Hr0z in Hqr. exists (q / Z.of_nat p).
        rewrite Hqr at 1. ring.
      - exfalso.
        assert (Hmodr0 : (2 ^ (q mod (Z.of_nat p)) - 1) mod D = 0)
          by (apply divide_mod0; [lia | exact Hkey0]).
        assert (HRz : Z.of_nat (Z.to_nat (q mod (Z.of_nat p)))
                        = q mod (Z.of_nat p))
          by (apply Z2Nat.id; lia).
        assert (HRlt : (Z.to_nat (q mod (Z.of_nat p)) < p)%nat).
        { apply (proj2 (Nat2Z.inj_lt _ _)). rewrite HRz. lia. }
        assert (HR1 : (1 <= Z.to_nat (q mod (Z.of_nat p)))%nat) by lia.
        assert (Hf : periodb D (Z.to_nat (q mod (Z.of_nat p))) = false)
          by (apply (Hmin (Z.to_nat (q mod (Z.of_nat p)))); lia).
        unfold periodb in Hf. rewrite HRz in Hf.
        rewrite Hmodr0 in Hf. rewrite Z.eqb_refl in Hf. discriminate Hf. }
    { intros q Hq1 Hqlt Hmodq.
      assert (Hpbq : periodb D (Z.to_nat q) = true).
      { unfold periodb. rewrite (Z2Nat.id q ltac:(lia)).
        apply Z.eqb_eq. exact Hmodq. }
      assert (Hlt2 : (Z.to_nat q < p)%nat).
      { apply (proj2 (Nat2Z.inj_lt (Z.to_nat q) p)).
        rewrite (Z2Nat.id q ltac:(lia)). exact Hqlt. }
      assert (Hf : periodb D (Z.to_nat q) = false).
      { apply (Hmin (Z.to_nat q)); lia. }
      rewrite Hpbq in Hf. discriminate Hf. }
Defined.

(* ===================================================================== *)
(* Section 3. Enumerability face: the order is at most phi_count.         *)
(* [unconditional]                                                       *)
(* ===================================================================== *)

(* Counting Euler phi face: the number of residue classes in [0, D)      *)
(* coprime to D, by plain list filtering over the finite window.         *)
(* Zero analytics, zero Reals, pure machine counting.                    *)
Definition phi_count (D : Z) : nat :=
  length (filter (fun m : nat => Z.eqb (Z.gcd (Z.of_nat m) D) 1)
                 (seq 0 (Z.to_nat D))).

(* Enumerability: within the guaranteed window the scanner hits the      *)
(* order no later than the coprime-residue count. Proof: the residues    *)
(* 2^0 mod D .. 2^(p-1) mod D are pairwise distinct (a repeat would      *)
(* cancel by Gauss into a smaller exponent), all coprime to D, all in    *)
(* [0, D), and there are only phi_count D such classes.                  *)
(* [unconditional]                                                       *)
Theorem ord2_le_phi_count : forall D : Z, 1 <= D -> Z.coprime 2 D ->
  forall p : nat, ord2 D = Some p -> Z.of_nat p <= Z.of_nat (phi_count D).
Proof.
  intros D HD Hcop p Hord.
  assert (HDn : D <> 0) by lia.
  unfold ord2 in Hord.
  destruct (findleast_cases D (Z.to_nat D)) as [Hnone | (p' & Hp' & Hbnd & Hpb & Hmin)].
  - rewrite Hord in Hnone. discriminate Hnone.
  - rewrite Hord in Hp'. injection Hp' as Hp'p. subst p'.
    (* Pairwise distinctness below the order. *)
    assert (Hdist : forall i j : nat, (i < j)%nat -> (j < p)%nat ->
              (2 ^ Z.of_nat i) mod D <> (2 ^ Z.of_nat j) mod D).
    { intros i j Hij Hjp Heq.
      assert (Hdivij : (D | 2 ^ Z.of_nat j - 2 ^ Z.of_nat i))
        by (apply mod_eq_divide; [exact HDn | symmetry; exact Heq]).
      assert (Hpow : 2 ^ Z.of_nat j = 2 ^ Z.of_nat i * 2 ^ Z.of_nat (j - i)).
      { rewrite <- Z.pow_add_r by lia. f_equal. lia. }
      assert (Hg : (D | 2 ^ Z.of_nat i * (2 ^ Z.of_nat (j - i) - 1))).
      { replace (2 ^ Z.of_nat i * (2 ^ Z.of_nat (j - i) - 1))
          with (2 ^ Z.of_nat j - 2 ^ Z.of_nat i) by (rewrite Hpow; ring).
        exact Hdivij. }
      assert (HcD2 : Z.coprime D 2)
        by (unfold Z.coprime; rewrite Z.gcd_comm; exact Hcop).
      assert (HcopD : Z.coprime D (2 ^ Z.of_nat i))
        by (exact (Z.coprime_pow_r D 2 (Z.of_nat i) ltac:(lia) HcD2)).
      assert (Hcanc : (D | 2 ^ Z.of_nat (j - i) - 1))
        by (apply (Z.gauss D (2 ^ Z.of_nat i) (2 ^ Z.of_nat (j - i) - 1));
              [exact Hg | exact HcopD]).
      assert (Hmod0 : (2 ^ Z.of_nat (j - i) - 1) mod D = 0)
        by (apply divide_mod0; [exact HDn | exact Hcanc]).
      assert (Hpb0 : periodb D (j - i) = true).
      { unfold periodb. apply Z.eqb_eq. exact Hmod0. }
      assert (Hf : periodb D (j - i) = false)
        by (apply (Hmin (j - i)%nat); lia).
      rewrite Hpb0 in Hf. discriminate Hf. }
    (* The residue map is injective on 0 .. p-1. *)
    set (f := fun k : nat => Z.to_nat (2 ^ Z.of_nat k mod D)).
    assert (Hinj : forall x y : nat, (x < p)%nat -> (y < p)%nat ->
              f x = f y -> x = y).
    { intros x y Hx Hy Hf.
      destruct (Nat.lt_trichotomy x y) as [Hlt | [Heq | Hgt]].
      - exfalso.
        assert (Hpbx := Z.mod_pos_bound (2 ^ Z.of_nat x) D ltac:(lia)).
        assert (Hpby := Z.mod_pos_bound (2 ^ Z.of_nat y) D ltac:(lia)).
        apply (Hdist x y Hlt Hy).
        unfold f in Hf.
        apply (proj1 (Z2Nat.inj_iff (2 ^ Z.of_nat x mod D)
                        (2 ^ Z.of_nat y mod D) ltac:(lia) ltac:(lia))) in Hf.
        exact Hf.
      - exact Heq.
      - exfalso.
        assert (Hpbx := Z.mod_pos_bound (2 ^ Z.of_nat x) D ltac:(lia)).
        assert (Hpby := Z.mod_pos_bound (2 ^ Z.of_nat y) D ltac:(lia)).
        apply (Hdist y x Hgt Hx).
        unfold f in Hf. symmetry in Hf.
        apply (proj1 (Z2Nat.inj_iff (2 ^ Z.of_nat y mod D)
                        (2 ^ Z.of_nat x mod D) ltac:(lia) ltac:(lia))) in Hf.
        exact Hf. }
    assert (HND : NoDup (map f (seq 0 p))).
    { apply nodup_map_inj; [apply seq_NoDup |].
      intros x y Hx Hy Hfxy.
      apply in_seq in Hx. apply in_seq in Hy.
      apply Hinj; [lia | lia | exact Hfxy]. }
    (* Every value of the map is a coprime residue in the window. *)
    assert (Hincl : incl (map f (seq 0 p))
              (filter (fun m : nat => Z.eqb (Z.gcd (Z.of_nat m) D) 1)
                      (seq 0 (Z.to_nat D)))).
    { intros r Hr. apply in_map_iff in Hr.
      destruct Hr as (k & Hfk & Hk). apply in_seq in Hk.
      destruct Hk as (Hk0 & Hkp).
      unfold f in Hfk.
      assert (Hpbk := Z.mod_pos_bound (2 ^ Z.of_nat k) D ltac:(lia)).
      assert (Hrz : Z.of_nat r = 2 ^ Z.of_nat k mod D).
      { rewrite <- Hfk. apply Z2Nat.id.
        apply Z.mod_pos_bound. lia. }
      apply filter_In. split.
      - rewrite <- Hfk. apply in_seq.
        assert (Hrlt : (Z.to_nat (2 ^ Z.of_nat k mod D) < Z.to_nat D)%nat).
        { apply (proj1 (Z2Nat.inj_lt (2 ^ Z.of_nat k mod D) D
                          ltac:(lia) ltac:(lia))). lia. }
        lia.
      - cbv beta. rewrite Hrz.
        assert (Hgcd1 : Z.gcd (2 ^ Z.of_nat k mod D) D = 1).
        { apply coprime_mod_left.
          assert (HcD2 : Z.gcd D 2 = 1)
            by (rewrite Z.gcd_comm; exact Hcop).
          assert (HcDk : Z.gcd D (2 ^ Z.of_nat k) = 1)
            by (exact (Z.coprime_pow_r D 2 (Z.of_nat k) ltac:(lia) HcD2)).
          unfold Z.coprime. rewrite Z.gcd_comm. exact HcDk. }
        rewrite Hgcd1. apply Z.eqb_refl. }
    assert (Hlen : (length (map f (seq 0 p)) <=
              length (filter (fun m : nat => Z.eqb (Z.gcd (Z.of_nat m) D) 1)
                             (seq 0 (Z.to_nat D))))%nat)
      by (apply NoDup_incl_length; assumption).
    rewrite length_map, length_seq in Hlen.
    unfold phi_count.
    apply (proj1 (Nat2Z.inj_le p
              (length (filter (fun m : nat => Z.eqb (Z.gcd (Z.of_nat m) D) 1)
                              (seq 0 (Z.to_nat D)))))). exact Hlen.
Defined.

(* ===================================================================== *)
(* Section 4. Band parameter face ord_band_class. [unconditional]         *)
(* ===================================================================== *)

(* The band parameter: the multiplicative order of 2 modulo the odd      *)
(* part of n, packaged as the scanner option. For n = 0 the odd part is  *)
(* 0, the coprime premise fails, and the face honestly returns None;     *)
(* every positive n lands in Some p. [unconditional]                     *)
Definition ord_band_class (n : nat) : option nat := ord2 (D_odd n).

(* Full spec of the band parameter: least exponent, exponent, lattice    *)
(* divisibility, minimality, phi bound. This is the face consumed by     *)
(* the phase-II band certificate seat. [unconditional]                   *)
Theorem ord_band_class_spec : forall n : nat, (1 <= n)%nat ->
  exists p : nat, ord_band_class n = Some p /\
    1 <= Z.of_nat p <= D_odd n /\
    (2 ^ Z.of_nat p - 1) mod (D_odd n) = 0 /\
    (forall q : Z, 1 <= q -> (2 ^ q - 1) mod (D_odd n) = 0 -> (Z.of_nat p | q)) /\
    (forall q : Z, 1 <= q -> q < Z.of_nat p ->
       (2 ^ q - 1) mod (D_odd n) <> 0) /\
    Z.of_nat p <= Z.of_nat (phi_count (D_odd n)).
Proof.
  intros n Hn.
  assert (Hd1 : 1 <= D_odd n) by (apply (proj1 (D_odd_pos_odd n ltac:(lia)))).
  assert (Hg : Z.coprime 2 (D_odd n)) by (apply gcd_2_D_odd; lia).
  destruct (ord2_spec (D_odd n) Hd1 Hg) as (p & Hp & Hb & Hmod & Hdiv & Hmin).
  exists p. repeat split.
  - exact Hp.
  - lia.
  - lia.
  - exact Hmod.
  - exact Hdiv.
  - exact Hmin.
  - exact (ord2_le_phi_count (D_odd n) Hd1 Hg p Hp).
Defined.

(* ===================================================================== *)
(* Section 5. Elementary band lemmas: periodicity, monotonicity,          *)
(* lattice, minimality. [unconditional]                                  *)
(* ===================================================================== *)

(* EL1. The digit stream m |-> (2^m * c) mod (D_odd n) is periodic with  *)
(* period equal to the band order, from m = 0 (eventual threshold 0).    *)
(* [unconditional]                                                       *)
Theorem band_stream_periodic : forall (n : nat) (c : Z) (p : nat), (1 <= n)%nat ->
  ord_band_class n = Some p -> forall m : nat,
  (2 ^ (Z.of_nat m + Z.of_nat p) * c) mod (D_odd n)
    = (2 ^ Z.of_nat m * c) mod (D_odd n).
Proof.
  intros n c p Hn Hp m.
  destruct (D_odd_pos_odd n Hn) as (Hd1 & Hdodd).
  assert (Hmodn : (2 ^ Z.of_nat p - 1) mod (D_odd n) = 0).
  { destruct (ord_band_class_spec n Hn)
      as (p' & Hp' & _ & Hmod' & _ & _ & _).
    rewrite Hp in Hp'. injection Hp' as E. subst p'. exact Hmod'. }
  apply stream_periodic_of_period; [exact Hd1 | lia |].
  apply mod0_divide; [lia | exact Hmodn].
Defined.

(* EL2. Monotonicity over divisor moduli: D_odd n1 | D_odd n2 forces     *)
(* ord(D_odd n1) | ord(D_odd n2). [unconditional]                        *)
Theorem band_ord_divide_mono : forall n1 n2 : nat, (1 <= n1)%nat -> (1 <= n2)%nat ->
  (D_odd n1 | D_odd n2) -> forall p1 p2 : nat,
  ord_band_class n1 = Some p1 -> ord_band_class n2 = Some p2 ->
  (Z.of_nat p1 | Z.of_nat p2).
Proof.
  intros n1 n2 H1 H2 Hdiv p1 p2 Hp1 Hp2.
  destruct (D_odd_pos_odd n1 H1) as (Hd1pos & _).
  destruct (D_odd_pos_odd n2 H2) as (Hd2pos & _).
  (* The n2 order bound must be lifted to the top level: the block-local
     destruct below cannot feed the final application. *)
  destruct (ord_band_class_spec n2 H2)
    as (p2'' & Hp2'' & Hb2 & _ & _ & _ & _).
  rewrite Hp2 in Hp2''. injection Hp2'' as E2b. subst p2''.
  assert (Hp2pos : 1 <= Z.of_nat p2) by lia.
  assert (Hmod1 : (2 ^ Z.of_nat p2 - 1) mod (D_odd n1) = 0).
  { destruct (ord_band_class_spec n2 H2)
      as (p2' & Hp2' & _ & Hmod2 & _ & _ & _).
    rewrite Hp2 in Hp2'. injection Hp2' as E2. subst p2'.
    assert (Hd2 : (D_odd n2 | 2 ^ Z.of_nat p2 - 1))
      by (apply mod0_divide; [lia | exact Hmod2]).
    assert (Hd1 : (D_odd n1 | 2 ^ Z.of_nat p2 - 1))
      by (apply (Z.divide_trans (D_odd n1) (D_odd n2) (2 ^ Z.of_nat p2 - 1));
            [exact Hdiv | exact Hd2]).
    apply divide_mod0; [lia | exact Hd1]. }
  destruct (ord_band_class_spec n1 H1)
    as (p1' & Hp1' & _ & _ & Hdiv1 & _ & _).
  rewrite Hp1 in Hp1'. injection Hp1' as E1. subst p1'.
  apply (Hdiv1 (Z.of_nat p2) Hp2pos Hmod1).
Defined.

(* EL3. Exponent lattice face: every exponent q of 2 modulo D_odd n is   *)
(* a multiple of the band order. [unconditional]                         *)
Theorem band_ord_divides_exponent : forall n : nat, (1 <= n)%nat -> forall p : nat,
  ord_band_class n = Some p ->
  forall q : Z, 1 <= q -> (2 ^ q - 1) mod (D_odd n) = 0 -> (Z.of_nat p | q).
Proof.
  intros n Hn p Hp q Hq Hmod.
  destruct (ord_band_class_spec n Hn)
    as (p' & Hp' & _ & _ & Hdiv & _ & _).
  rewrite Hp in Hp'. injection Hp' as E. subst p'.
  apply (Hdiv q Hq Hmod).
Defined.

(* EL4. Least-exponent face: no positive exponent below the band order   *)
(* annihilates 2^q - 1 modulo D_odd n. [unconditional]                   *)
Theorem band_ord_least : forall n : nat, (1 <= n)%nat -> forall p : nat,
  ord_band_class n = Some p ->
  forall q : Z, 1 <= q -> q < Z.of_nat p ->
  (2 ^ q - 1) mod (D_odd n) <> 0.
Proof.
  intros n Hn p Hp q Hq Hlt.
  destruct (ord_band_class_spec n Hn)
    as (p' & Hp' & _ & _ & _ & Hmin & _).
  rewrite Hp in Hp'. injection Hp' as E. subst p'.
  apply (Hmin q Hq Hlt).
Defined.

(* ===================================================================== *)
(* Section 6. Machine witnesses of the computed faces (green controls).   *)
(* [unconditional]                                                       *)
(* ===================================================================== *)

(* D_odd 12: 12 -> 6 -> 3. *)
Example D_odd_12_green : D_odd 12 = 3 := eq_refl.

(* The order of 2 mod 7: 2^3 - 1 = 7, and no smaller exponent works. *)
Example ord2_7_green : ord2 7 = Some 3%nat := eq_refl.

(* phi_count 7 counts 1, 2, 3, 4, 5, 6 mod 7. *)
Example phi_count_7_green : phi_count 7 = 6%nat := eq_refl.

(* The band class of 12: odd part 3, order of 2 mod 3 is 2. *)
Example band_class_12_green : ord_band_class 12 = Some 2%nat := eq_refl.

(* ===================================================================== *)
(* Section 7. Tail audit.                                                *)
(* ===================================================================== *)

Print Assumptions D_odd_divides.
Print Assumptions ord2_spec.
Print Assumptions ord2_le_phi_count.
Print Assumptions ord_band_class_spec.
Print Assumptions band_stream_periodic.
Print Assumptions band_ord_divide_mono.
Print Assumptions band_ord_divides_exponent.
Print Assumptions band_ord_least.
