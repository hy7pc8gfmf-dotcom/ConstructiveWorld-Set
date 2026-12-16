(* ========================================================================= *)
(* Mission.        E3 window-period transport piece with landed proof        *)
(* bodies: integer window-sum carriers, the period, convention,              *)
(* Q-domain orbit-sum, and seven-clock certificate composition faces;        *)
(* every transport premise is an explicit named slot, never an               *)
(* asserted theorem.                                                         *)
(* Dependencies.   Rocq Stdlib only (Bool, ZArith, QArith, List, Lia);       *)
(* no Coq.Reals, no Classical, no donors, no external solver imports         *)
(* (lia is the blessed closed arithmetic).                                   *)
(* References.     R1 exemplar draft lines 165 to 258 (lines 206 to 213      *)
(* name worldline edge E3) and lines 39 to 43 (comparator canon);            *)
(* press-division canonical draft lines 126 to 168 (PO-1 to PO-8;            *)
(* PO-4 at 141); judge volume section 6 ruling 2 (supplement agent           *)
(* or co-ticket); the sc5 line 22 form is ABSENT here (see the               *)
(* reconciliation block below).                                              *)
(* Constructivity. Zero axioms, zero postulated steps, zero skips; Set       *)
(* carriers on every named face; explicit forall on every lemma;             *)
(* proof bodies discharged at this agent by lia plus explicit Stdlib         *)
(* rewrite chains and vm_compute on closed boolean faces; every proof        *)
(* body consumes the section 2 and 3 Definitions.                            *)
(* Build.          coqc E3_window_transport_draft.v (Rocq 9.3.0; Dec 2026);  *)
(* PA Closed checked per theorem; rocqchk rc0; receipts beside this          *)
(* file in the clean12 staged area.                                          *)
(* ========================================================================= *)

From Stdlib Require Import Bool ZArith QArith List Lia.

Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1. Boolean reflection carrier (comparator canon of the R1 exemplar;      *)
(*    dedupe at admission by importing the landed comparator face and       *)
(*    dropping this local block)                                            *)
(* ------------------------------------------------------------------------- *)

Inductive BoolEq (x : bool) : bool -> Set :=
| booleq_refl : BoolEq x x.

Definition ZeqS (x y : Z) : Set := BoolEq (Z.eqb x y) true.
Definition ZleS (x y : Z) : Set := BoolEq (Z.leb x y) true.
Definition ZltS (x y : Z) : Set := BoolEq (Z.ltb x y) true.
Definition QeqS (x y : Q) : Set := BoolEq (Qeq_bool x y) true.
Definition SetImpl (X Y : Set) : Set := X -> Y.

(* ------------------------------------------------------------------------- *)
(* 2. Clock arithmetic over Z (R1 exemplar faces restated for leaf          *)
(*    self-containment; Z binary because clock magnitudes reach about       *)
(*    9.76e10; dedupe at admission)                                         *)
(* ------------------------------------------------------------------------- *)

Definition Ppoly (k : Z) : Z := 120 * k * k + 151 * k + 47.
Definition Df1 (k : Z) : Z := 8 * k + 1.
Definition Df2 (k : Z) : Z := 2 * k + 1.
Definition Df3 (k : Z) : Z := 8 * k + 5.
Definition Df4 (k : Z) : Z := 4 * k + 3.
Definition Dpoly (k : Z) : Z := Df1 k * Df2 k * Df3 k * Df4 k.
Definition gclock (k : Z) : Z := Z.gcd (Ppoly k) (Dpoly k).
Definition Mclock (k : Z) : Z := Dpoly k / gclock k.

Definition pow16mod (e m : Z) : Z := Z.pow 16 (Z.max e 0) mod m.

Fixpoint ord16_search (fuel : nat) (m t : Z) : option Z :=
  match fuel with
  | O => None
  | S f =>
      if Z.eqb (pow16mod t m) 1
      then Some t
      else ord16_search f m (Z.succ t)
  end.

(* ord_M(16): minimal t >= 1 with 16^t = 1 mod M; fuel M suffices because  *)
(* the order divides lambda(M) < M for M > 1; M <= 1 maps to 0 and every   *)
(* consumer face below carries the explicit premise 0 < Tclock k.          *)
Definition ord16 (m : Z) : Z :=
  match ord16_search (Z.to_nat (Z.max m 0)) m 1 with
  | Some t => t
  | None => 0
  end.

Definition Tclock (k : Z) : Z := ord16 (Mclock k).

(* 16^(-e) mod m and 16^e mod m, both written through the period, so the   *)
(* faces are total and computable for any e.                               *)
Definition negpow16 (e m : Z) : Z :=
  pow16mod ((ord16 m - e mod ord16 m) mod (ord16 m)) m.
Definition pospow16 (e m : Z) : Z := pow16mod (e mod ord16 m) m.

(* Canonical folded numerator (press form) and the raw witness numerator   *)
(* (both restated from the R1 exemplar; dedupe at admission).              *)
Definition n_proper (k : Z) : Z :=
  (Ppoly k / gclock k * negpow16 k (Mclock k)) mod Mclock k.
Definition witness_num (k m : Z) : Z :=
  (Ppoly k * pow16mod m (Dpoly k)) mod (Dpoly k) / gclock k.

Fixpoint memZb (x : Z) (l : list Z) : bool :=
  match l with
  | nil => false
  | y :: r => Z.eqb x y || memZb x r
  end.

Definition cert_clocks : list Z := 1 :: 3 :: 41 :: 69 :: 83 :: 85 :: 117 :: nil.

(* ------------------------------------------------------------------------- *)
(* 3. Phase faces and window-sum carriers (E3-local transport faces)        *)
(* ------------------------------------------------------------------------- *)

(* Peeled phases: proper phase walks the negative exponent, witness phase  *)
(* walks the positive exponent; both are the reduced coefficient P/g over  *)
(* the reduced modulus M.                                                  *)
Definition proper_phase (k m : Z) : Z :=
  (Ppoly k / gclock k) * negpow16 m (Mclock k) mod Mclock k.
Definition witness_phase (k m : Z) : Z :=
  (Ppoly k / gclock k) * pospow16 m (Mclock k) mod Mclock k.

Fixpoint seqZ (t : Z) (cnt : nat) : list Z :=
  match cnt with
  | O => nil
  | S c => t :: seqZ (Z.succ t) c
  end.

Definition sumZ (l : list Z) : Z := fold_right Zplus 0 l.

(* Window sum of a phase over [t, t + T): the T consecutive values from    *)
(* start t.  win_sum fixes the proper phase; win_sum_at is the general     *)
(* carrier used for the convention-transport face.                         *)
Definition win_sum_at (f : Z -> Z) (t T : Z) : Z :=
  sumZ (map f (seqZ t (Z.to_nat T))).
Definition win_sum (k t : Z) : Z := win_sum_at (proper_phase k) t (Tclock k).

(* Q-domain orbit faces (R1 exemplar shapes; the worldline edge E3 face    *)
(* rides these).                                                           *)
Definition QofZ (z : Z) : Q := inject_Z z.
Definition witness_pt (k m : Z) : Q :=
  QofZ (witness_num k m) / QofZ (Mclock k).
Definition proper_pt (k m : Z) : Q :=
  QofZ (n_proper k * pow16mod m (Mclock k) mod Mclock k) / QofZ (Mclock k).

Fixpoint walk_pts (f : Z -> Q) (t : nat) (m : Z) : list Q :=
  match t with
  | O => nil
  | S t' => f m :: walk_pts f t' (Z.succ m)
  end.

Definition witness_orbit_q (k : Z) : list Q :=
  walk_pts (fun m => witness_pt k m) (Z.to_nat (Tclock k)) 0.
Definition proper_orbit_q (k : Z) : list Q :=
  walk_pts (fun m => proper_pt k m) (Z.to_nat (Tclock k)) 0.

Definition sumQ (l : list Q) : Q := fold_right Qplus 0%Q l.

(* ------------------------------------------------------------------------- *)
(* 4. Premise slot faces (Set-valued slot definitions; each slot is a       *)
(*    premise carried by the lemmas of section 5 and is dischargeable at    *)
(*    admission from a landed face named in its proof-slot note; no slot    *)
(*    is asserted as a theorem here)                                        *)
(* ------------------------------------------------------------------------- *)

(* SLOT-E3-A (period slot): the phase is T-periodic as a pointwise         *)
(* boolean face.  Discharge at admission: the period family (the PO-4 form *)
(* of the press-division draft, line 141, at the admission dedupe).        *)
Definition SlotPeriodic (f : Z -> Z) (T : Z) : Set :=
  forall m : Z, BoolEq (Z.eqb (f (m + T)) (f m)) true.

(* SLOT-E3-E (peel-agreement slot): the raw witness numerator equals the   *)
(* peeled residue in the window (the peel identity in slot form).          *)
(* Discharge at admission: the peel family (the R1-T2 form), and for the   *)
(* Z-sum face additionally the order face (the PO-2 form of the            *)
(* press-division draft, line 129, at the admission dedupe).               *)
Definition SlotPhaseAgree (k : Z) : Set :=
  forall m : Z, ZleS 0 m -> ZltS m (Tclock k) ->
    BoolEq (Z.eqb (witness_num k m)
                  (((Ppoly k / gclock k) * pow16mod m (Mclock k))
                     mod Mclock k)) true.

(* SLOT-E3-D (sc5 line-22 form slot): NOT minted.  The authoritative sc5   *)
(* statement bytes are absent from this package, so no Coq surface is      *)
(* cast for it; the admission ticket must reconcile this draft against     *)
(* the sc5 line-22 form byte-verbatim, or cast a dated erratum row.        *)
(* Nothing in this draft claims to be that form.                           *)

(* ------------------------------------------------------------------------- *)
(* 4.5. Proof-body auxiliary faces (Set-carried bridges and window-sum      *)
(*      mechanics consumed by the section 5 proof bodies; every named       *)
(*      statement below is Set-valued, no Prop-faced lemma is minted;      *)
(*      list-shape facts stay inside proof bodies as internal asserts).     *)
(* ------------------------------------------------------------------------- *)

(* Bridges between the boolean carriers and boolean equalities. *)
Definition booleq_elim (x y : bool) (h : BoolEq x y) : x = y :=
  match h with booleq_refl _ => eq_refl end.

Definition booleq_intro (x y : bool) (e : x = y) : BoolEq x y :=
  match e with eq_refl => booleq_refl x end.

Definition zleb_elim (x y : Z) (h : ZleS x y) : Z.leb x y = true :=
  booleq_elim _ _ h.
Definition zleb_intro (x y : Z) (e : Z.leb x y = true) : ZleS x y :=
  booleq_intro _ _ e.
Definition zltb_elim (x y : Z) (h : ZltS x y) : Z.ltb x y = true :=
  booleq_elim _ _ h.
Definition zltb_intro (x y : Z) (e : Z.ltb x y = true) : ZltS x y :=
  booleq_intro _ _ e.
Definition zeqb_elim (x y : Z) (h : ZeqS x y) : Z.eqb x y = true :=
  booleq_elim _ _ h.
Definition zeqb_intro (x y : Z) (e : Z.eqb x y = true) : ZeqS x y :=
  booleq_intro _ _ e.
Definition qeqb_elim (x y : Q) (h : QeqS x y) : Qeq_bool x y = true :=
  booleq_elim _ _ h.
Definition qeqb_intro (x y : Q) (e : Qeq_bool x y = true) : QeqS x y :=
  booleq_intro _ _ e.

(* The Q-carrier equality is symmetric and transitive (Set faces). *)
Lemma qeqb_sym : forall x y : Q, QeqS x y -> QeqS y x.
Proof.
  intros x y h. apply qeqb_intro.
  pose proof (booleq_elim _ _ h) as He. unfold Qeq_bool in *.
  apply Z.eqb_eq. symmetry. apply (proj1 (Z.eqb_eq _ _) He).
Qed.

Lemma qeqb_trans : forall x y z : Q, QeqS x y -> QeqS y z -> QeqS x z.
Proof.
  intros x y z h1 h2. apply qeqb_intro.
  pose proof (booleq_elim _ _ h1) as E1. pose proof (booleq_elim _ _ h2) as E2.
  unfold Qeq_bool in *.
  apply Z.eqb_eq in E1. apply Z.eqb_eq in E2.
  apply Z.eqb_eq.
  assert (Hdy : Zpos (Qden y) <> 0) by (intro C; discriminate C).
  apply (proj1 (Z.mul_cancel_r _ _ _ Hdy)).
  assert (Hg : Qnum x * Zpos (Qden z) * Zpos (Qden y)
             = Qnum z * Zpos (Qden x) * Zpos (Qden y)).
  { rewrite <- (Z.mul_assoc (Qnum x) (Zpos (Qden z)) (Zpos (Qden y))).
    rewrite (Z.mul_comm (Zpos (Qden z)) (Zpos (Qden y))).
    rewrite (Z.mul_assoc (Qnum x) (Zpos (Qden y)) (Zpos (Qden z))).
    rewrite E1.
    rewrite <- (Z.mul_assoc (Qnum y) (Zpos (Qden x)) (Zpos (Qden z))).
    rewrite (Z.mul_comm (Zpos (Qden x)) (Zpos (Qden z))).
    rewrite (Z.mul_assoc (Qnum y) (Zpos (Qden z)) (Zpos (Qden x))).
    rewrite E2.
    rewrite <- (Z.mul_assoc (Qnum z) (Zpos (Qden x)) (Zpos (Qden y))).
    rewrite (Z.mul_comm (Zpos (Qden x)) (Zpos (Qden y))).
    rewrite (Z.mul_assoc (Qnum z) (Zpos (Qden y)) (Zpos (Qden x))).
    reflexivity. }
  exact Hg.
Qed.

(* A search hit attains 1 (the first-found t satisfies the test). *)
Lemma ord16_hit : forall m : Z,
  ZltS 0 (ord16 m) -> ZeqS (pow16mod (ord16 m) m) 1.
Proof.
  intros m h.
  assert (Hs : forall (F : nat) (m0 t0 t' : Z),
    ord16_search F m0 t0 = Some t' -> pow16mod t' m0 = 1).
  { intros F. induction F as [| F IH]; intros m0 t0 t' E.
    - cbn [ord16_search] in E. discriminate E.
    - cbn [ord16_search] in E.
      destruct (Z.eqb (pow16mod t0 m0) 1) eqn:Eb.
      + injection E as E. subst t'. apply Z.eqb_eq. exact Eb.
      + exact (IH m0 (Z.succ t0) t' E). }
  unfold ord16 in *.
  destruct (ord16_search (Z.to_nat (Z.max m 0)) m 1) as [t|] eqn:E.
  - change (pow16mod (match Some t with Some x => x | None => 0 end) m)
      with (pow16mod t m).
    apply zeqb_intro. apply Z.eqb_eq.
    exact (Hs (Z.to_nat (Z.max m 0)) m 1 t E).
  - vm_compute in h. inversion h.
Qed.

(* A positive hit forces a positive modulus (empty fuel never hits). *)
Lemma ord16_pos : forall m : Z, ZltS 0 (ord16 m) -> ZleS 1 m.
Proof.
  intros m h. unfold ord16 in *.
  destruct (ord16_search (Z.to_nat (Z.max m 0)) m 1) as [t|] eqn:E.
  - apply zleb_intro. apply Z.leb_le.
    destruct (Z.to_nat (Z.max m 0)) as [| f] eqn:F.
    + cbn [ord16_search] in E. discriminate E.
    + assert (Hz1 : 0 <= Z.max m 0) by lia.
      pose proof (Z2Nat.id (Z.max m 0) Hz1) as Hz2.
      rewrite F in Hz2. lia.
  - vm_compute in h. inversion h.
Qed.

Lemma mclock_pos_of_tclock_pos : forall k : Z,
  ZltS 0 (Tclock k) -> ZleS 1 (Mclock k).
Proof.
  intros k h. unfold Tclock in *. apply ord16_pos. exact h.
Qed.

(* The period face: once the search hits, powers walk by multiples of T. *)
Lemma pow16_pow_period : forall (q : nat) (m T : Z),
  ZltS 1 m -> ZleS 1 T -> ZeqS (pow16mod T m) 1 ->
  ZeqS (pow16mod (Z.of_nat q * T) m) 1.
Proof.
  intros q m T h1 h2 h3.
  pose proof (zltb_elim _ _ h1) as H1; apply Z.ltb_lt in H1.
  pose proof (zleb_elim _ _ h2) as H2; apply Z.leb_le in H2.
  pose proof (zeqb_elim _ _ h3) as H3; apply Z.eqb_eq in H3.
  induction q as [| q IH].
  - apply zeqb_intro. apply Z.eqb_eq.
    change (Z.of_nat 0 * T) with 0.
    unfold pow16mod.
    change (Z.max 0 0) with 0.
    change (Z.pow 16 0) with 1.
    apply Z.mod_small. lia.
  - apply zeqb_intro. apply Z.eqb_eq.
    replace (Z.of_nat (S q) * T) with (Z.of_nat q * T + T) by lia.
    assert (HqT : 0 <= Z.of_nat q * T).
    { assert (Hq0 : 0 <= Z.of_nat q) by (apply Nat2Z.is_nonneg).
      apply Z.mul_nonneg_nonneg; lia. }
    unfold pow16mod.
    rewrite ?Z.max_l by lia.
    rewrite Z.pow_add_r by lia.
    rewrite <- Z.mul_mod_idemp_l by lia.
    rewrite <- Z.mul_mod_idemp_r by lia.
    unfold pow16mod in H3. rewrite Z.max_l in H3 by lia. rewrite H3.
    rewrite Z.mul_1_r. rewrite Z.mod_mod by lia.
    pose proof (zeqb_elim _ _ IH) as IHz; apply Z.eqb_eq in IHz.
    unfold pow16mod in IHz. rewrite Z.max_l in IHz by lia.
    rewrite IHz. reflexivity.
Qed.

(* Index reduction along the period for nonnegative exponents. *)
Lemma pow16_period_reduce : forall (m T i : Z),
  ZltS 0 T -> ZleS 1 m -> ZleS 0 i -> ZeqS (pow16mod T m) 1 ->
  ZeqS (pow16mod i m) (pow16mod (i mod T) m).
Proof.
  intros m T i hT hm hi hhit.
  pose proof (zltb_elim _ _ hT) as HT; apply Z.ltb_lt in HT.
  pose proof (zleb_elim _ _ hm) as Hm1; apply Z.leb_le in Hm1.
  pose proof (zleb_elim _ _ hi) as Hi0; apply Z.leb_le in Hi0.
  pose proof (zeqb_elim _ _ hhit) as Hhit; apply Z.eqb_eq in Hhit.
  assert (Hm0 : m <> 0) by lia.
  assert (Hm2 : 1 < m).
  { destruct (Z.eq_dec m 1) as [E|N].
    - rewrite E in Hhit. unfold pow16mod in Hhit.
      rewrite Z.mod_1_r in Hhit. discriminate Hhit.
    - lia. }
  pose proof (Z.mod_pos_bound i T HT) as Hir.
  assert (Hq : 0 <= i / T) by (apply Z.div_pos; lia).
  pose proof (Z2Nat.id (i / T) Hq) as Hqz.
  assert (Hsp : i = Z.of_nat (Z.to_nat (i / T)) * T + i mod T).
  { assert (HTn : T <> 0) by lia.
    pose proof (Z.div_mod i T HTn) as Hdm.
    rewrite (Z.mul_comm T (i / T)) in Hdm.
    rewrite <- Hqz in Hdm. lia. }
  assert (Hlt1 : ZltS 1 m) by (apply zltb_intro; apply Z.ltb_lt; lia).
  assert (Hle1T : ZleS 1 T) by (apply zleb_intro; apply Z.leb_le; lia).
  assert (HhitS : ZeqS (pow16mod T m) 1)
    by (apply zeqb_intro; apply Z.eqb_eq; exact Hhit).
  pose proof (pow16_pow_period (Z.to_nat (i / T)) m T Hlt1 Hle1T HhitS) as IPP.
  pose proof (zeqb_elim _ _ IPP) as IHz; apply Z.eqb_eq in IHz.
  unfold pow16mod in IHz. rewrite Z.max_l in IHz by lia.
  apply zeqb_intro. apply Z.eqb_eq.
  unfold pow16mod.
  rewrite ?Z.max_l by lia.
  replace (Z.pow 16 i)
    with (Z.pow 16 (Z.of_nat (Z.to_nat (i / T)) * T + i mod T))
    by (f_equal; lia).
  assert (HP0 : 0 <= Z.of_nat (Z.to_nat (i / T)) * T).
  { assert (Hq0 : 0 <= Z.of_nat (Z.to_nat (i / T))) by (apply Nat2Z.is_nonneg).
    apply Z.mul_nonneg_nonneg; lia. }
  rewrite Z.pow_add_r by lia.
  rewrite <- Z.mul_mod_idemp_l by lia.
  rewrite <- Z.mul_mod_idemp_r by lia.
  rewrite IHz. rewrite Z.mul_1_l. rewrite Z.mod_mod by lia.
  reflexivity.
Qed.

(* Every phase value is a nonnegative canonical residue. *)
Lemma proper_phase_nonneg : forall k m : Z,
  ZltS 0 (Tclock k) -> ZleS 0 (proper_phase k m).
Proof.
  intros k m h. unfold proper_phase.
  apply zleb_intro. apply Z.leb_le.
  pose proof (mclock_pos_of_tclock_pos k h) as HM.
  pose proof (zleb_elim _ _ HM) as HMz; apply Z.leb_le in HMz.
  assert (HMlt : 0 < Mclock k) by lia.
  pose proof (Z.mod_pos_bound
    ((Ppoly k / gclock k) * negpow16 m (Mclock k)) (Mclock k) HMlt) as HB.
  lia.
Qed.

(* Folding Zplus over nonnegative values stays nonnegative. *)
Lemma sumZ_map_nonneg : forall (g : Z -> Z) (l : list Z),
  (forall m, ZleS 0 (g m)) -> ZleS 0 (sumZ (map g l)).
Proof.
  intros g l. induction l as [| a r IH]; intros hg.
  - vm_compute. exact (booleq_refl true).
  - simpl. apply zleb_intro. apply Z.leb_le.
    pose proof (hg a) as Ha.
    pose proof (zleb_elim _ _ Ha) as Haz; apply Z.leb_le in Haz.
    pose proof (zleb_elim _ _ (IH hg)) as Hr; apply Z.leb_le in Hr.
    lia.
Qed.

(* Folding a map over a concatenated window splits additively. *)
Lemma sumZ_map_app : forall (f : Z -> Z) (l1 l2 : list Z),
  ZeqS (sumZ (map f (l1 ++ l2))) (sumZ (map f l1) + sumZ (map f l2)).
Proof.
  intros f l1. induction l1 as [| x r IH]; intros l2.
  - apply zeqb_intro. apply Z.eqb_eq. reflexivity.
  - simpl. pose proof (zeqb_elim _ _ (IH l2)) as IHz; apply Z.eqb_eq in IHz.
    apply zeqb_intro. apply Z.eqb_eq. lia.
Qed.

(* Peeling the first element of a window. *)
Lemma sumZ_head : forall (f : Z -> Z) (c : nat) (t : Z),
  ZeqS (sumZ (map f (seqZ t (S c))))
       (f t + sumZ (map f (seqZ (Z.succ t) c))).
Proof. intros f c t. apply zeqb_intro. apply Z.eqb_eq. reflexivity. Qed.

(* Peeling the last element of a window. *)
Lemma sumZ_snoc : forall (f : Z -> Z) (c : nat) (t : Z),
  ZeqS (sumZ (map f (seqZ t (S c))))
       (sumZ (map f (seqZ t c)) + f (t + Z.of_nat c)).
Proof.
  intros f c. induction c as [| c IH]; intros t.
  - apply zeqb_intro. apply Z.eqb_eq.
    change (sumZ (map f (seqZ t 1))) with (Zplus (f t) 0).
    change (sumZ (map f (seqZ t 0)) + f (t + Z.of_nat 0))
      with (f (t + Z.of_nat 0)).
    change (Z.of_nat 0) with 0.
    rewrite !Z.add_0_r. reflexivity.
  - apply zeqb_intro. apply Z.eqb_eq.
    assert (SNL : forall (c0 : nat) (t0 : Z),
      seqZ t0 (S c0) = seqZ t0 c0 ++ (t0 + Z.of_nat c0) :: nil).
    { induction c0 as [| c0 IH0]; intros t0.
      - change (seqZ t0 1) with (t0 :: nil).
        change (seqZ t0 0 ++ (t0 + Z.of_nat 0) :: nil)
          with ((t0 + Z.of_nat 0) :: nil).
        change (Z.of_nat 0) with 0.
        rewrite Z.add_0_r. reflexivity.
      - change (seqZ t0 (S (S c0))) with (t0 :: seqZ (Z.succ t0) (S c0)).
        change (seqZ t0 (S c0)) with (t0 :: seqZ (Z.succ t0) c0).
        rewrite IH0.
        change ((t0 :: seqZ (Z.succ t0) c0) ++ (t0 + Z.of_nat (S c0)) :: nil)
          with (t0 :: (seqZ (Z.succ t0) c0 ++ (t0 + Z.of_nat (S c0)) :: nil)).
        replace (Z.succ t0 + Z.of_nat c0) with (t0 + Z.of_nat (S c0)) by lia.
        reflexivity. }
    rewrite (SNL (S c) t).
    pose proof (zeqb_elim _ _ (sumZ_map_app f (seqZ t (S c))
      ((t + Z.of_nat (S c)) :: nil))) as HA; apply Z.eqb_eq in HA.
    rewrite HA.
    change (sumZ (map f ((t + Z.of_nat (S c)) :: nil)))
      with (Zplus (f (t + Z.of_nat (S c))) 0).
    pose proof (zeqb_elim _ _ (IH t)) as IHz; apply Z.eqb_eq in IHz.
    rewrite IHz. lia.
Qed.

(* Relabeling a window by its start shift. *)
Lemma sumZ_shift : forall (f : Z -> Z) (c : nat) (t : Z),
  ZeqS (sumZ (map f (seqZ (Z.succ t) (S c))))
       (sumZ (map (fun x => f (Z.succ x)) (seqZ t (S c)))).
Proof.
  intros f c. induction c as [| c IH]; intros t.
  - apply zeqb_intro. apply Z.eqb_eq.
    change (sumZ (map f (seqZ (Z.succ t) 1))) with (Zplus (f (Z.succ t)) 0).
    change (sumZ (map (fun x => f (Z.succ x)) (seqZ t 1)))
      with (Zplus ((fun x => f (Z.succ x)) t) 0).
    reflexivity.
  - apply zeqb_intro. apply Z.eqb_eq.
    change (sumZ (map f (seqZ (Z.succ t) (S (S c)))))
      with (Zplus (f (Z.succ t))
             (sumZ (map f (seqZ (Z.succ (Z.succ t)) (S c))))).
    change (sumZ (map (fun x => f (Z.succ x)) (seqZ t (S (S c)))))
      with (Zplus ((fun x => f (Z.succ x)) t)
             (sumZ (map (fun x => f (Z.succ x)) (seqZ (Z.succ t) (S c))))).
    change ((fun x => f (Z.succ x)) t) with (f (Z.succ t)).
    pose proof (zeqb_elim _ _ (IH (Z.succ t))) as IHz; apply Z.eqb_eq in IHz.
    rewrite IHz. reflexivity.
Qed.

(* Pointwise agreement transports window sums. *)
Lemma sumZ_pointw : forall (f g0 : Z -> Z) (c : nat) (t : Z),
  (forall x, ZleS t x -> ZltS x (t + Z.of_nat (S c)) -> ZeqS (f x) (g0 x)) ->
  ZeqS (sumZ (map f (seqZ t (S c)))) (sumZ (map g0 (seqZ t (S c)))).
Proof.
  intros f g0 c. induction c as [| c IH]; intros t Hp.
  - apply zeqb_intro. apply Z.eqb_eq.
    change (sumZ (map f (seqZ t 1))) with (Zplus (f t) 0).
    change (sumZ (map g0 (seqZ t 1))) with (Zplus (g0 t) 0).
    assert (Ha : ZleS t t) by (apply zleb_intro; apply Z.leb_le; lia).
    assert (Hb : ZltS t (t + Z.of_nat 1))
      by (apply zltb_intro; apply Z.ltb_lt; lia).
    pose proof (zeqb_elim _ _ (Hp t Ha Hb)) as Hx; apply Z.eqb_eq in Hx.
    rewrite Hx. reflexivity.
  - apply zeqb_intro. apply Z.eqb_eq.
    change (sumZ (map f (seqZ t (S (S c)))))
      with (Zplus (f t) (sumZ (map f (seqZ (Z.succ t) (S c))))).
    change (sumZ (map g0 (seqZ t (S (S c)))))
      with (Zplus (g0 t) (sumZ (map g0 (seqZ (Z.succ t) (S c))))).
    assert (Ha : ZleS t t) by (apply zleb_intro; apply Z.leb_le; lia).
    assert (Hb : ZltS t (t + Z.of_nat (S (S c))))
      by (apply zltb_intro; apply Z.ltb_lt; lia).
    pose proof (zeqb_elim _ _ (Hp t Ha Hb)) as Hx; apply Z.eqb_eq in Hx.
    rewrite Hx.
    assert (Hpre : forall x, ZleS (Z.succ t) x ->
      ZltS x (Z.succ t + Z.of_nat (S c)) -> ZeqS (f x) (g0 x)).
    { intros x Hc Hd.
      pose proof (zleb_elim _ _ Hc) as Hc1; apply Z.leb_le in Hc1.
      pose proof (zltb_elim _ _ Hd) as Hd1; apply Z.ltb_lt in Hd1.
      assert (Ha1 : ZleS t x) by (apply zleb_intro; apply Z.leb_le; lia).
      assert (Hb1 : ZltS x (t + Z.of_nat (S (S c))))
        by (apply zltb_intro; apply Z.ltb_lt; lia).
      exact (Hp x Ha1 Hb1). }
    pose proof (zeqb_elim _ _ (IH (Z.succ t) Hpre)) as IHz; apply Z.eqb_eq in IHz.
    rewrite IHz. reflexivity.
Qed.

(* Window sums are invariant under the reflection about the window center. *)
Lemma sumZ_reflect : forall (c : nat) (g : Z -> Z) (lo : Z),
  ZeqS (sumZ (map (fun m => g (lo + (lo + Z.of_nat c) - m)) (seqZ lo (S c))))
       (sumZ (map g (seqZ lo (S c)))).
Proof.
  induction c as [| c IH]; intros g lo.
  - apply zeqb_intro. apply Z.eqb_eq.
    change (sumZ (map (fun m => g (lo + (lo + Z.of_nat 0) - m)) (seqZ lo 1)))
      with (Zplus (g (lo + (lo + Z.of_nat 0) - lo)) 0).
    change (sumZ (map g (seqZ lo 1))) with (Zplus (g lo) 0).
    change (Z.of_nat 0) with 0.
    replace (lo + (lo + 0) - lo) with lo by lia.
    reflexivity.
  - apply zeqb_intro. apply Z.eqb_eq.
    change (sumZ (map (fun m => g (lo + (lo + Z.of_nat (S c)) - m))
                      (seqZ lo (S (S c)))))
      with (Zplus (g (lo + (lo + Z.of_nat (S c)) - lo))
             (sumZ (map (fun m => g (lo + (lo + Z.of_nat (S c)) - m))
                        (seqZ (Z.succ lo) (S c))))).
    replace (lo + (lo + Z.of_nat (S c)) - lo) with (lo + Z.of_nat (S c)) by lia.
    pose proof (sumZ_shift (fun m => g (lo + (lo + Z.of_nat (S c)) - m)) c lo)
      as HSH.
    pose proof (zeqb_elim _ _ HSH) as HSHz; apply Z.eqb_eq in HSHz.
    rewrite HSHz.
    assert (HP : forall x, ZleS lo x -> ZltS x (lo + Z.of_nat (S c)) ->
      ZeqS ((fun x0 => (fun m => g (lo + (lo + Z.of_nat (S c)) - m))
              (Z.succ x0)) x)
            ((fun m => g (lo + (lo + Z.of_nat c) - m)) x)).
    { intros x H3 H4. apply zeqb_intro. apply Z.eqb_eq. f_equal. lia. }
    pose proof (sumZ_pointw _ _ c lo HP) as HPz.
    pose proof (zeqb_elim _ _ HPz) as HPz'; apply Z.eqb_eq in HPz'.
    rewrite HPz'.
    pose proof (zeqb_elim _ _ (IH g lo)) as IHz; apply Z.eqb_eq in IHz.
    rewrite IHz.
    pose proof (zeqb_elim _ _ (sumZ_head g c lo)) as HH1;
      apply Z.eqb_eq in HH1.
    rewrite HH1.
    pose proof (zeqb_elim _ _ (sumZ_head g (S c) lo)) as HH2;
      apply Z.eqb_eq in HH2.
    rewrite HH2.
    pose proof (zeqb_elim _ _ (sumZ_snoc g c (Z.succ lo))) as HSN;
      apply Z.eqb_eq in HSN.
    rewrite HSN.
    replace (Z.succ lo + Z.of_nat c) with (lo + Z.of_nat (S c)) by lia.
    lia.
Qed.
(* Window sums are invariant under cyclic rotation of the index window. *)
Lemma sumZ_rotwindow : forall (n : nat) (a : Z -> Z) (u : Z),
  ZltS 0 (Z.of_nat n) ->
  ZeqS (sumZ (map (fun m => a ((m + u) mod (Z.of_nat n))) (seqZ 0 n)))
       (sumZ (map a (seqZ 0 n))).
Proof.
  intros n a u Hn0.
  pose proof (zltb_elim _ _ Hn0) as Hn0z; apply Z.ltb_lt in Hn0z.
  destruct n as [| c]. lia.
  assert (HSS : forall cnt : nat, Z.of_nat (S cnt) = Z.of_nat cnt + 1) by
    (intros; lia).
  assert (HTp0 : 0 < Z.of_nat (S c)) by (pose proof (HSS c); lia).
  assert (Hne : Z.of_nat (S c) <> 0) by lia.
  assert (BND : forall (cnt : nat) (t0 x : Z),
    In x (seqZ t0 cnt) -> t0 <= x /\ x < t0 + Z.of_nat cnt).
  { induction cnt as [| cnt IH]; intros t0 x HI.
    - destruct HI.
    - simpl in HI. destruct HI as [E | HI'].
      + subst x. pose proof (HSS cnt). lia.
      + destruct (IH (Z.succ t0) x HI') as [Ha Hb]. pose proof (HSS cnt). lia. }
  assert (HTp : 0 <= u mod Z.of_nat (S c)
    /\ u mod Z.of_nat (S c) < Z.of_nat (S c)).
  { pose proof (Z.mod_pos_bound u (Z.of_nat (S c)) HTp0) as H. split; lia. }
  assert (ST1 : ZeqS (sumZ (map (fun m => a ((m + u) mod Z.of_nat (S c)))
                          (seqZ 0 (S c))))
                 (sumZ (map (fun m => a ((m + u mod Z.of_nat (S c))
                    mod Z.of_nat (S c))) (seqZ 0 (S c))))).
  { apply (sumZ_pointw _ _ c 0). intros x Hb1 Hb2.
    apply zeqb_intro. apply Z.eqb_eq. f_equal.
    pose proof (Z.div_mod u (Z.of_nat (S c)) Hne) as Hdm.
    rewrite (Z.mul_comm (Z.of_nat (S c)) (u / Z.of_nat (S c))) in Hdm.
    replace (x + u) with (x + u mod Z.of_nat (S c)
      + (u / Z.of_nat (S c)) * Z.of_nat (S c)) by lia.
    rewrite Z_mod_plus by lia. reflexivity. }
  pose proof (zeqb_elim _ _ ST1) as ST1z; apply Z.eqb_eq in ST1z.
  assert (HR : forall j : nat,
    ZeqS (sumZ (map (fun m => a ((m + Z.of_nat j) mod Z.of_nat (S c)))
                  (seqZ 0 (S c))))
         (sumZ (map a (seqZ 0 (S c))))).
  { induction j as [| j IHj].
    - apply (sumZ_pointw _ _ c 0). intros x Hb1 Hb2.
      apply zeqb_intro. apply Z.eqb_eq. f_equal.
      change (Z.of_nat 0) with 0. rewrite Z.add_0_r.
      pose proof (zleb_elim _ _ Hb1) as H1; apply Z.leb_le in H1.
      pose proof (zltb_elim _ _ Hb2) as H2; apply Z.ltb_lt in H2.
      apply Z.mod_small. lia.
    - pose proof (zeqb_elim _ _ IHj) as IHjz; apply Z.eqb_eq in IHjz.
      apply zeqb_intro. apply Z.eqb_eq.
      assert (HPA : forall x, ZleS 0 x -> ZltS x (0 + Z.of_nat (S c)) ->
        ZeqS ((fun m => a ((m + Z.of_nat (S j)) mod Z.of_nat (S c))) x)
             ((fun x0 => a ((Z.succ x0 - 1 + Z.of_nat (S j))
                mod Z.of_nat (S c))) x)).
      { intros x H3 H4. apply zeqb_intro. apply Z.eqb_eq. f_equal.
        assert (Hxa : x + Z.of_nat (S j)
          = Z.succ x - 1 + Z.of_nat (S j)) by lia.
        cbv beta. rewrite Hxa. reflexivity. }
      pose proof (sumZ_pointw _ _ c 0 HPA) as SA.
      pose proof (zeqb_elim _ _ SA) as SAz; apply Z.eqb_eq in SAz.
      rewrite SAz.
      pose proof (sumZ_shift (fun y => a ((y - 1 + Z.of_nat (S j))
        mod Z.of_nat (S c))) c 0) as SH.
      pose proof (zeqb_elim _ _ SH) as SHz; apply Z.eqb_eq in SHz.
      cbv beta in SHz. rewrite <- SHz.
      change (Z.succ 0) with 1.
      assert (HPB : forall x, ZleS 1 x -> ZltS x (1 + Z.of_nat (S c)) ->
        ZeqS ((fun x0 => a ((x0 - 1 + Z.of_nat (S j))
                mod Z.of_nat (S c))) x)
             ((fun y => a ((y + Z.of_nat j) mod Z.of_nat (S c))) x)).
      { intros x H3 H4. apply zeqb_intro. apply Z.eqb_eq.
        pose proof (Nat2Z.inj_succ j) as HjS.
        rewrite HjS.
        change (Z.succ (Z.of_nat j)) with (Z.of_nat j + 1).
        f_equal. f_equal. lia. }
      pose proof (sumZ_pointw _ _ c 1 HPB) as SB.
      pose proof (zeqb_elim _ _ SB) as SBz; apply Z.eqb_eq in SBz.
      rewrite SBz.
      rewrite <- IHjz.
      destruct c as [| c'].
      + cbv beta. change (Z.of_nat (S 0)) with 1.
        cbn [seqZ map sumZ fold_right].
        rewrite !Z.mod_1_r.
        lia.
      + pose proof (zeqb_elim _ _ (sumZ_head
          (fun y => a ((y + Z.of_nat j) mod Z.of_nat (S (S c')))) (S c') 1))
          as HH1; apply Z.eqb_eq in HH1.
        rewrite HH1. change (seqZ (Z.succ 1) (S c')) with (seqZ 2 (S c')).
        pose proof (zeqb_elim _ _ (sumZ_snoc
          (fun y => a ((y + Z.of_nat j) mod Z.of_nat (S (S c')))) c' 2))
          as HSN; apply Z.eqb_eq in HSN.
        rewrite HSN.
        pose proof (zeqb_elim _ _ (sumZ_head
          (fun y => a ((y + Z.of_nat j) mod Z.of_nat (S (S c')))) (S c') 0))
          as HH2; apply Z.eqb_eq in HH2.
        rewrite HH2. change (seqZ (Z.succ 0) (S c')) with (seqZ 1 (S c')).
        pose proof (zeqb_elim _ _ (sumZ_head
          (fun y => a ((y + Z.of_nat j) mod Z.of_nat (S (S c')))) c' 1))
          as HH3; apply Z.eqb_eq in HH3.
        rewrite HH3. change (seqZ (Z.succ 1) c') with (seqZ 2 c').
        replace (2 + Z.of_nat c') with (Z.of_nat (S (S c'))) by lia.
        replace (Z.of_nat (S (S c')) + Z.of_nat j)
          with (Z.of_nat j + 1 * Z.of_nat (S (S c'))) by lia.
        rewrite Z_mod_plus by lia.
        replace (0 + Z.of_nat j) with (Z.of_nat j) by lia.
        lia. }
  pose proof (HR (Z.to_nat (u mod Z.of_nat (S c)))) as HRi.
  pose proof (Z2Nat.id (u mod Z.of_nat (S c)) (proj1 HTp)) as Hz.
  pose proof (zeqb_elim _ _ HRi) as HRiz; apply Z.eqb_eq in HRiz.
  rewrite Hz in HRiz.
  apply zeqb_intro. apply Z.eqb_eq.
  rewrite ST1z. rewrite HRiz. reflexivity.
Qed.

(* Pointwise shift face: the proper-point numerator at index m equals the  *)
(* raw witness numerator at the cyclically shifted index (the R1-T3 shape  *)
(* with the peel agreement supplied by SLOT-E3-E and the order face from   *)
(* ord16_hit plus pow16_period_reduce).                                    *)
Lemma proper_pt_num_shift : forall (k m : Z),
  ZleS 0 k -> ZltS 0 (Tclock k) -> ZleS 0 m -> ZltS m (Tclock k) ->
  SlotPhaseAgree k ->
  ZeqS (n_proper k * pow16mod m (Mclock k) mod Mclock k)
       (witness_num k ((m + Tclock k - k mod Tclock k) mod Tclock k)).
Proof.
  intros k m h1 h2 h3 h4 hag.
  pose proof (mclock_pos_of_tclock_pos k h2) as HM.
  pose proof (zleb_elim _ _ HM) as HMz; apply Z.leb_le in HMz.
  pose proof (zltb_elim _ _ h2) as H2z; apply Z.ltb_lt in H2z.
  pose proof (zleb_elim _ _ h3) as H3z; apply Z.leb_le in H3z.
  pose proof (zltb_elim _ _ h4) as H4z; apply Z.ltb_lt in H4z.
  assert (HTcd : Tclock k = ord16 (Mclock k)) by reflexivity.
  assert (HM0 : Mclock k <> 0) by lia.
  assert (HMo : 0 < Mclock k) by lia.
  assert (Hord : pow16mod (Tclock k) (Mclock k) = 1).
  { unfold Tclock. pose proof (ord16_hit (Mclock k) h2) as HH.
    pose proof (zeqb_elim _ _ HH) as HH2; apply Z.eqb_eq in HH2. exact HH2. }
  assert (Hred : forall i : Z, 0 <= i ->
    pow16mod i (Mclock k) = pow16mod (i mod Tclock k) (Mclock k)).
  { intros i Hi.
    assert (HiS : ZleS 0 i) by (apply zleb_intro; apply Z.leb_le; lia).
    assert (HhS : ZeqS (pow16mod (Tclock k) (Mclock k)) 1)
      by (apply zeqb_intro; apply Z.eqb_eq; exact Hord).
    pose proof (pow16_period_reduce (Mclock k) (Tclock k) i h2 HM HiS HhS)
      as HR.
    pose proof (zeqb_elim _ _ HR) as HRz; apply Z.eqb_eq in HRz. exact HRz. }
  assert (Hs0 : 0 <= (m + Tclock k - k mod Tclock k) mod Tclock k)
    by (pose proof (Z.mod_pos_bound (m + Tclock k - k mod Tclock k)
          (Tclock k) H2z) as H; exact (proj1 H)).
  assert (Hs1 : (m + Tclock k - k mod Tclock k) mod Tclock k < Tclock k)
    by (pose proof (Z.mod_pos_bound (m + Tclock k - k mod Tclock k)
          (Tclock k) H2z) as H; exact (proj2 H)).
  pose proof (hag ((m + Tclock k - k mod Tclock k) mod Tclock k)
    (zleb_intro _ _ (proj2 (Z.leb_le _ _) Hs0))
    (zltb_intro _ _ (proj2 (Z.ltb_lt _ _) Hs1))) as HSLOT.
  pose proof (zeqb_elim _ _ HSLOT) as HS; apply Z.eqb_eq in HS.
  assert (Hnp : n_proper k
    = (Ppoly k / gclock k
         * pow16mod ((Tclock k - k mod Tclock k) mod Tclock k) (Mclock k))
      mod Mclock k).
  { unfold n_proper, negpow16. rewrite <- HTcd. reflexivity. }
  assert (He0 : 0 <= ((Tclock k - k mod Tclock k) mod Tclock k + m))
    by (pose proof (Z.mod_pos_bound (Tclock k - k mod Tclock k) (Tclock k)
          H2z) as H; lia).
  assert (HiS2 : ZleS 0 (((Tclock k - k mod Tclock k) mod Tclock k) + m)).
  { apply zleb_intro. apply Z.leb_le. lia. }
  assert (HhitS2 : ZeqS (pow16mod (Tclock k) (Mclock k)) 1)
    by (apply zeqb_intro; apply Z.eqb_eq; exact Hord).
  pose proof (pow16_period_reduce (Mclock k) (Tclock k)
    (((Tclock k - k mod Tclock k) mod Tclock k) + m) h2 HM HiS2 HhitS2) as HPR.
  pose proof (zeqb_elim _ _ HPR) as HPRz; apply Z.eqb_eq in HPRz.
  assert (HIDX0 : (((Tclock k - k mod Tclock k) mod Tclock k + m)
    mod Tclock k) = ((m + Tclock k - k mod Tclock k) mod Tclock k)).
  { rewrite Z.add_mod_idemp_l by lia.
    replace ((Tclock k - k mod Tclock k) + m)
      with ((m + Tclock k) - k mod Tclock k) by lia.
    reflexivity. }
  rewrite HIDX0 in HPRz.
  assert (P1 : forall A B U : Z,
    (A - B) mod Mclock k = 0 -> (A * U - B * U) mod Mclock k = 0).
  { intros A B U H.
    apply (Zmod_divides (A - B) (Mclock k) HM0) in H. destruct H as [q Hq].
    apply (proj2 (Zmod_divides (A * U - B * U) (Mclock k) HM0)).
    exists (q * U). rewrite <- Z.mul_sub_distr_r. rewrite Hq.
    rewrite <- Z.mul_assoc. reflexivity. }
  assert (P4 : forall A B : Z,
    A mod Mclock k = B mod Mclock k -> (A - B) mod Mclock k = 0).
  { intros A B H.
    pose proof (Z.div_mod A (Mclock k) HM0) as HA.
    pose proof (Z.div_mod B (Mclock k) HM0) as HB.
    replace (A - B) with (Mclock k * (A / Mclock k) - Mclock k * (B / Mclock k))
      by lia.
    rewrite <- Z.mul_sub_distr_l. rewrite Z.mul_comm.
    apply (proj2 (Zmod_divides ((A / Mclock k - B / Mclock k) * Mclock k)
      (Mclock k) HM0)).
    exists (A / Mclock k - B / Mclock k).
    symmetry. apply Z.mul_comm. }
  assert (P5 : forall A B : Z,
    (A - B) mod Mclock k = 0 -> A mod Mclock k = B mod Mclock k).
  { intros A B H.
    apply (Zmod_divides (A - B) (Mclock k) HM0) in H. destruct H as [q Hq].
    assert (HA : A = Mclock k * q + B) by lia.
    rewrite HA. rewrite Z.add_comm.
    rewrite (Z.mul_comm (Mclock k) q).
    rewrite Z_mod_plus by lia. reflexivity. }
  assert (PP : forall j1 j2 : Z, 0 <= j1 -> 0 <= j2 ->
    (pow16mod j1 (Mclock k) * pow16mod j2 (Mclock k)
       - pow16mod (j1 + j2) (Mclock k)) mod Mclock k = 0).
  { intros j1 j2 Hj1 Hj2.
    assert (E1 : pow16mod j1 (Mclock k) = Z.pow 16 j1 mod Mclock k)
      by (unfold pow16mod; rewrite Z.max_l by lia; reflexivity).
    assert (E2 : pow16mod j2 (Mclock k) = Z.pow 16 j2 mod Mclock k)
      by (unfold pow16mod; rewrite Z.max_l by lia; reflexivity).
    assert (E3 : pow16mod (j1 + j2) (Mclock k)
      = Z.pow 16 (j1 + j2) mod Mclock k)
      by (unfold pow16mod; rewrite Z.max_l by lia; reflexivity).
    rewrite E1, E2, E3.
    apply P4.
    rewrite Z.mul_mod_idemp_l by lia.
    rewrite Z.mul_mod_idemp_r by lia.
    rewrite Z.mod_mod by lia.
    rewrite <- Z.pow_add_r by lia.
    reflexivity. }
  assert (Hstep1 : (n_proper k * pow16mod m (Mclock k)
    - (Ppoly k / gclock k
         * pow16mod ((Tclock k - k mod Tclock k) mod Tclock k) (Mclock k))
      * pow16mod m (Mclock k)) mod Mclock k = 0).
  { apply P1. apply P4.
    rewrite Hnp. rewrite Z.mod_mod by lia. reflexivity. }
  assert (Hstep2 : ((Ppoly k / gclock k
      * pow16mod ((Tclock k - k mod Tclock k) mod Tclock k) (Mclock k))
    * pow16mod m (Mclock k)
    - (Ppoly k / gclock k)
      * pow16mod (((Tclock k - k mod Tclock k) mod Tclock k) + m) (Mclock k))
    mod Mclock k = 0).
  { rewrite <- (Z.mul_assoc (Ppoly k / gclock k)
      (pow16mod ((Tclock k - k mod Tclock k) mod Tclock k) (Mclock k))
      (pow16mod m (Mclock k))).
    rewrite (Z.mul_comm (Ppoly k / gclock k)
      (pow16mod ((Tclock k - k mod Tclock k) mod Tclock k) (Mclock k)
         * pow16mod m (Mclock k))).
    rewrite (Z.mul_comm (Ppoly k / gclock k)
      (pow16mod (((Tclock k - k mod Tclock k) mod Tclock k) + m) (Mclock k))).
    apply P1. apply PP.
    + pose proof (Z.mod_pos_bound (Tclock k - k mod Tclock k) (Tclock k) H2z)
        as H; lia.
    + lia. }
  rewrite HPRz in Hstep2.
  apply zeqb_intro. apply Z.eqb_eq.
  rewrite HS.
  pose proof (P5 _ _ Hstep1) as E1; apply Z.eqb_eq in E1.
  pose proof (P5 _ _ Hstep2) as E2; apply Z.eqb_eq in E2.
  assert (E3 : n_proper k * pow16mod m (Mclock k) mod Mclock k
    = (Ppoly k / gclock k
         * pow16mod ((m + Tclock k - k mod Tclock k) mod Tclock k)
         (Mclock k)) mod Mclock k) by lia.
  rewrite E3. reflexivity.
Qed.


(* ------------------------------------------------------------------------- *)
(* 5. Statement faces (proof bodies landed at this agent; every face is a    *)
(*    Set-carried statement, discharged from the section 2 to 4.5 faces)    *)
(* ------------------------------------------------------------------------- *)

(* E3-F0 face: the window sum is a nonnegative integer.                    *)
(* Discharged (E3-T1): every proper_phase value is a canonical residue in  *)
(* [0, Mclock k) via proper_phase_nonneg, and fold_right Zplus over        *)
(* nonnegative values stays nonnegative via sumZ_map_nonneg.               *)
Lemma E3_win_sum_nonneg : forall (k t : Z),
  ZleS 0 k -> ZltS 0 (Tclock k) -> ZleS 0 t ->
  ZleS 0 (win_sum k t).
Proof.
  intros k t h1 h2 h3.
  unfold win_sum, win_sum_at.
  apply (sumZ_map_nonneg (proper_phase k) (seqZ t (Z.to_nat (Tclock k)))).
  intros m. apply (proper_phase_nonneg k m h2).
Qed.

(* E3-F1 headline period-transport face: the window sum does not move      *)
(* when the window start shifts by any t (numeric anchor: 21 of 21         *)
(* windows green in the work-stream leg; re-verified 70 of 70 rows at this agent). *)
(* Discharged (E3-T2): a one-step rotation of the start index preserves    *)
(* the window sum under SLOT-E3-A, and walking the start up by             *)
(* Z.to_nat t steps lands at 0.                                            *)
Lemma E3_period_transport : forall (k t : Z),
  ZleS 0 k -> ZltS 0 (Tclock k) -> ZleS 0 t ->
  SlotPeriodic (proper_phase k) (Tclock k) ->
  BoolEq (Z.eqb (win_sum k t) (win_sum k 0)) true.
Proof.
  intros k t h1 h2 h3 hper.
  pose proof (zltb_elim _ _ h2) as H2z; apply Z.ltb_lt in H2z.
  assert (HT0 : 0 <= Tclock k) by lia.
  assert (HTe : 0 <= Tclock k - 1) by lia.
  pose proof (Z2Nat.id (Tclock k - 1) HTe) as HTe2.
  assert (HnS : Z.to_nat (Tclock k) = S (Z.to_nat (Tclock k - 1))) by lia.
  assert (HTs : Tclock k = Z.of_nat (S (Z.to_nat (Tclock k - 1)))) by lia.
  rewrite HTs in hper.
  unfold win_sum, win_sum_at.
  rewrite HnS.
  apply zeqb_intro. apply Z.eqb_eq.
  assert (HU : forall (i : nat) (s : Z),
    sumZ (map (proper_phase k)
            (seqZ (s + Z.of_nat i) (S (Z.to_nat (Tclock k - 1))))) =
    sumZ (map (proper_phase k)
            (seqZ s (S (Z.to_nat (Tclock k - 1)))))).
  { induction i as [| i IH]; intros s.
    - change (Z.of_nat 0) with 0. rewrite Z.add_0_r. reflexivity.
    - replace (s + Z.of_nat (S i)) with (Z.succ (s + Z.of_nat i)) by lia.
      assert (HR1 : sumZ (map (proper_phase k)
                  (seqZ (Z.succ (s + Z.of_nat i))
                    (S (Z.to_nat (Tclock k - 1))))) =
        sumZ (map (proper_phase k)
                (seqZ (s + Z.of_nat i) (S (Z.to_nat (Tclock k - 1)))))).
      { assert (ROT1 : forall (c0 : nat) (f : Z -> Z) (s0 : Z),
          SlotPeriodic f (Z.of_nat (S c0)) ->
          ZeqS (sumZ (map f (seqZ (Z.succ s0) (S c0))))
               (sumZ (map f (seqZ s0 (S c0))))).
        { intros c0 f. induction c0 as [| c0 IHc]; intros s0 hp.
          - apply zeqb_intro. apply Z.eqb_eq.
            change (sumZ (map f (seqZ (Z.succ s0) 1)))
              with (Zplus (f (Z.succ s0)) 0).
            change (sumZ (map f (seqZ s0 1))) with (Zplus (f s0) 0).
            pose proof (hp s0) as Hhp.
            change (Z.of_nat (S 0)) with 1 in Hhp.
            pose proof (booleq_elim _ _ Hhp) as Hhpe.
            apply Z.eqb_eq in Hhpe.
            change (Z.succ s0) with (s0 + 1).
            rewrite Hhpe. reflexivity.
          - apply zeqb_intro. apply Z.eqb_eq.
            pose proof (zeqb_elim _ _ (sumZ_snoc f (S c0) (Z.succ s0))) as H1;
              apply Z.eqb_eq in H1.
            rewrite H1.
            change (sumZ (map f (seqZ s0 (S (S c0)))))
              with (Zplus (f s0) (sumZ (map f (seqZ (Z.succ s0) (S c0))))).
            assert (Hpp : f (Z.succ s0 + Z.of_nat (S c0)) = f s0).
            { pose proof (hp s0) as Hh.
              replace (Z.succ s0 + Z.of_nat (S c0))
                with (s0 + Z.of_nat (S (S c0))) by lia.
              pose proof (booleq_elim _ _ Hh) as Hh1.
              apply Z.eqb_eq in Hh1. exact Hh1. }
            rewrite Hpp. lia. }
        pose proof (ROT1 (Z.to_nat (Tclock k - 1)) (proper_phase k)
          (s + Z.of_nat i) hper) as RI.
        pose proof (zeqb_elim _ _ RI) as RIz; apply Z.eqb_eq in RIz.
        exact RIz. }
      rewrite HR1. rewrite (IH s). reflexivity. }
  pose proof (HU (Z.to_nat t) 0) as HU0.
  pose proof (zleb_elim _ _ h3) as H3z; apply Z.leb_le in H3z.
  pose proof (Z2Nat.id t H3z) as Htz.
  rewrite Z.add_0_l in HU0.
  rewrite Htz in HU0.
  exact HU0.
Qed.

(* E3-F2 convention-transport face over integer window sums: the           *)
(* witness-convention window sum equals the proper-convention window sum   *)
(* (numeric anchor: 7 of 7 window sums green in the work-stream leg; re-verified  *)
(* 7 of 7 rows at this agent).                                              *)
(* Discharged (E3-T3): the two phases are dual under the window reflection *)
(* (proper at m equals witness at T minus m pointwise, no slot needed),    *)
(* and sumZ_reflect folds the reflection into the identity window.         *)
Lemma E3_convention_transport : forall (k : Z),
  ZleS 0 k -> ZltS 0 (Tclock k) ->
  SlotPhaseAgree k ->
  BoolEq (Z.eqb (win_sum_at (witness_phase k) 0 (Tclock k))
                (win_sum k 0)) true.
Proof.
  intros k h1 h2 hag.
  pose proof (zltb_elim _ _ h2) as H2z; apply Z.ltb_lt in H2z.
  assert (HT0 : 0 <= Tclock k) by lia.
  assert (HTe : 0 <= Tclock k - 1) by lia.
  pose proof (Z2Nat.id (Tclock k - 1) HTe) as HTe2.
  assert (HnS : Z.to_nat (Tclock k) = S (Z.to_nat (Tclock k - 1))) by lia.
  assert (HOc : Z.of_nat (Z.to_nat (Tclock k - 1)) = Tclock k - 1)
    by exact HTe2.
  assert (HTcd : Tclock k = ord16 (Mclock k)) by reflexivity.
  apply zeqb_intro. apply Z.eqb_eq.
  unfold win_sum. unfold win_sum_at.
  rewrite HnS.
  change (sumZ (map (witness_phase k) (seqZ 0 (S (Z.to_nat (Tclock k - 1))))))
    with (Zplus (witness_phase k 0)
           (sumZ (map (witness_phase k) (seqZ 1 (Z.to_nat (Tclock k - 1)))))).
  change (sumZ (map (proper_phase k) (seqZ 0 (S (Z.to_nat (Tclock k - 1))))))
    with (Zplus (proper_phase k 0)
           (sumZ (map (proper_phase k) (seqZ 1 (Z.to_nat (Tclock k - 1)))))).
  assert (Hhd : witness_phase k 0 = proper_phase k 0).
  { unfold witness_phase, proper_phase, pospow16, negpow16.
    assert (Hord0 : ord16 (Mclock k) <> 0) by (unfold Tclock in H2z; lia).
    rewrite Z.mod_0_l by exact Hord0.
    rewrite Z.sub_0_r.
    rewrite Z.mod_same by exact Hord0.
    reflexivity. }
  rewrite Hhd.
  assert (HTl : sumZ (map (witness_phase k) (seqZ 1 (Z.to_nat (Tclock k - 1))))
    = sumZ (map (proper_phase k) (seqZ 1 (Z.to_nat (Tclock k - 1))))).
  { destruct (Z.to_nat (Tclock k - 1)) as [| c] eqn:HW.
    - reflexivity.
    - assert (HOc1 : Z.of_nat (S c) = Tclock k - 1) by exact HOc.
      assert (HPW : forall x, ZleS 1 x -> ZltS x (1 + Z.of_nat (S c)) ->
        ZeqS (proper_phase k x)
             ((fun m => witness_phase k (1 + (1 + Z.of_nat c) - m)) x)).
      { intros x H3 H4. apply zeqb_intro. apply Z.eqb_eq.
        pose proof (zleb_elim _ _ H3) as H3z; apply Z.leb_le in H3z.
        pose proof (zltb_elim _ _ H4) as H4z; apply Z.ltb_lt in H4z.
        unfold proper_phase, witness_phase, negpow16, pospow16.
        replace ((1 + (1 + Z.of_nat c)) - x)
          with (ord16 (Mclock k) - x) by lia.
        assert (Hms1 : x mod ord16 (Mclock k) = x)
          by (apply Z.mod_small; unfold Tclock in H2z; lia).
        assert (Hms2 : (ord16 (Mclock k) - x) mod ord16 (Mclock k)
          = ord16 (Mclock k) - x)
          by (apply Z.mod_small; unfold Tclock in H2z; lia).
        rewrite Hms1. rewrite Hms2. reflexivity. }
      pose proof (sumZ_pointw (proper_phase k)
        (fun m => witness_phase k (1 + (1 + Z.of_nat c) - m)) c 1 HPW) as SPW.
      pose proof (zeqb_elim _ _ SPW) as SPWz; apply Z.eqb_eq in SPWz.
      rewrite SPWz.
      pose proof (sumZ_reflect c (witness_phase k) 1) as HRF.
      pose proof (zeqb_elim _ _ HRF) as HRFz; apply Z.eqb_eq in HRFz.
      rewrite HRFz. reflexivity. }
  rewrite HTl. lia.
Qed.

(* The orbit bridge: each walk entry carries the same positive denominator, *)
(* so a walk sum is Qeq to one Qmake over the integer window sum.  The      *)
(* entry reduction is pointwise; the denominator bookkeeping is exact.      *)
Lemma entryQeq : forall (z : Z) (d : positive),
  QeqS ((QofZ z / QofZ (Z.pos d))%Q) (Qmake z d).
Proof.
  intros z d. apply qeqb_intro. unfold Qeq_bool. apply Z.eqb_eq.
  change (Qnum ((QofZ z / QofZ (Z.pos d))%Q)) with (Z.mul z 1).
  change (Qden ((QofZ z / QofZ (Z.pos d))%Q)) with (Pos.mul 1 d).
  rewrite Z.mul_1_r. rewrite Pos.mul_1_l. reflexivity.
Qed.

Lemma qeqb_to_qeq : forall x y : Q, QeqS x y -> Qeq x y.
Proof.
  intros x y h. pose proof (qeqb_elim _ _ h) as hb.
  exact (Qeq_bool_eq x y hb).
Qed.

Lemma qeq_from_qeqS : forall x y : Q, Qeq x y -> QeqS x y.
Proof.
  intros x y h. apply qeqb_intro. unfold Qeq_bool. apply Z.eqb_eq. exact h.
Qed.

Lemma qmake_plus : forall (d : positive) (a b : Z),
  QeqS (Qplus (Qmake a d) (Qmake b d)) (Qmake (Z.add a b) d).
Proof.
  intros d a b. apply qeqb_intro. unfold Qeq_bool. apply Z.eqb_eq.
  change (Qnum (Qplus (Qmake a d) (Qmake b d)))
    with (Qnum (Qmake a d) * Z.pos (Qden (Qmake b d))
            + Qnum (Qmake b d) * Z.pos (Qden (Qmake a d))).
  change (Qden (Qplus (Qmake a d) (Qmake b d))) with (Pos.mul d d).
  change (Qnum (Qmake a d)) with a.
  change (Qden (Qmake a d)) with d.
  change (Qnum (Qmake b d)) with b.
  change (Qden (Qmake b d)) with d.
  change (Qnum (Qmake (Z.add a b) d)) with (Z.add a b).
  change (Qden (Qmake (Z.add a b) d)) with d.
  rewrite (Pos2Z.inj_mul d d).
  ring.
Qed.

Lemma sumQ_pointw_qeq : forall (nb : nat) (st : Z) (f g : Z -> Q),
  (forall i : Z, QeqS (f i) (g i)) ->
  QeqS (sumQ (walk_pts f nb st)) (sumQ (walk_pts g nb st)).
Proof.
  intros nb. induction nb as [| t' IH]; intros st f g Hpt.
  - apply qeqb_intro. unfold Qeq_bool. apply Z.eqb_eq. reflexivity.
  - change (sumQ (walk_pts f (S t') st))
      with (Qplus (f st) (sumQ (walk_pts f t' (Z.succ st)))).
    change (sumQ (walk_pts g (S t') st))
      with (Qplus (g st) (sumQ (walk_pts g t' (Z.succ st)))).
    pose proof (qeqb_to_qeq _ _ (Hpt st)) as H1e.
    apply qeq_from_qeqS.
    apply (Qplus_comp (f st) (g st) H1e).
    apply qeqb_to_qeq. exact (IH (Z.succ st) f g Hpt).
Qed.

Lemma qsum_qmake_bridge : forall (d : positive) (nb : nat) (st : Z)
  (g : Z -> Z),
  QeqS (sumQ (walk_pts (fun i => Qmake (g i) d) nb st))
       (Qmake (sumZ (map g (seqZ st nb))) d).
Proof.
  intros d nb. induction nb as [| t' IH]; intros st g.
  - apply qeqb_intro. unfold Qeq_bool. apply Z.eqb_eq. reflexivity.
  - change (sumQ (walk_pts (fun i => Qmake (g i) d) (S t') st))
      with (Qplus (Qmake (g st) d)
              (sumQ (walk_pts (fun i => Qmake (g i) d) t' (Z.succ st)))).
    change (sumZ (map g (seqZ st (S t'))))
      with (Zplus (g st) (sumZ (map g (seqZ (Z.succ st) t')))).
    apply qeqb_trans with (Qplus (Qmake (g st) d)
      (Qmake (sumZ (map g (seqZ (Z.succ st) t'))) d)).
    + apply qeq_from_qeqS.
      apply (Qplus_comp (Qmake (g st) d) (Qmake (g st) d)
               (Qeq_refl (Qmake (g st) d))).
      apply qeqb_to_qeq. apply IH.
    + apply qmake_plus.
Qed.


(* E3-F3 Q-domain orbit-sum face (the worldline edge E3 shape; the R1-T6   *)
(* congruent face with the agreement premise explicit).                    *)
(* Discharged (E3-T4): a numerator-walk bridge folds each Q orbit to its   *)
(* Z sum over one denominator (denominator and numerator invariants by    *)
(* walk induction), proper_pt_num_shift gives pointwise agreement with the *)
(* cyclically shifted witness numerators, and sumZ_rotwindow folds the     *)
(* index rotation back to the identity window.                             *)
Lemma E3_orbit_sum_qface : forall (k : Z),
  ZleS 0 k -> ZltS 0 (Tclock k) -> SlotPhaseAgree k ->
  QeqS (sumQ (witness_orbit_q k)) (sumQ (proper_orbit_q k)).
Proof.
  intros k h1 h2 hag.
  pose proof (mclock_pos_of_tclock_pos k h2) as HM.
  pose proof (zleb_elim _ _ HM) as HMz; apply Z.leb_le in HMz.
  assert (HMne : Mclock k <> 0) by lia.
  assert (HMpos : 0 < Mclock k) by lia.
  pose proof (zltb_elim _ _ h2) as H2z; apply Z.ltb_lt in H2z.
  unfold witness_orbit_q, proper_orbit_q, witness_pt, proper_pt.
  destruct (Mclock k) as [|pM|pM] eqn:HMcE.
  - exfalso. lia.
  - assert (HnS : Z.to_nat (Tclock k) = S (Z.to_nat (Tclock k - 1))) by lia.
    assert (HTe : Tclock k = Z.of_nat (S (Z.to_nat (Tclock k - 1)))) by lia.
    assert (Hw : QeqS
      (sumQ (walk_pts (fun m => (QofZ (witness_num k m)
             / QofZ (Z.pos pM))%Q) (Z.to_nat (Tclock k)) 0))
      (Qmake (sumZ (map (fun m => witness_num k m)
             (seqZ 0 (Z.to_nat (Tclock k))))) pM)).
    { pose proof (sumQ_pointw_qeq (Z.to_nat (Tclock k)) 0
        (fun m => (QofZ (witness_num k m) / QofZ (Z.pos pM))%Q)
        (fun m => Qmake (witness_num k m) pM)
        (fun i => entryQeq (witness_num k i) pM)) as S1.
      pose proof (qsum_qmake_bridge pM (Z.to_nat (Tclock k)) 0
        (fun m => witness_num k m)) as S2.
      apply qeqb_trans with
        (sumQ (walk_pts (fun m => Qmake (witness_num k m) pM)
          (Z.to_nat (Tclock k)) 0)).
      + exact S1.
      + exact S2. }
    assert (Hp : QeqS
      (sumQ (walk_pts (fun m => (QofZ (n_proper k
             * pow16mod m (Z.pos pM) mod Z.pos pM)
             / QofZ (Z.pos pM))%Q) (Z.to_nat (Tclock k)) 0))
      (Qmake (sumZ (map (fun m => n_proper k
             * pow16mod m (Z.pos pM) mod Z.pos pM)
             (seqZ 0 (Z.to_nat (Tclock k))))) pM)).
    { pose proof (sumQ_pointw_qeq (Z.to_nat (Tclock k)) 0
        (fun m => (QofZ (n_proper k * pow16mod m (Z.pos pM) mod Z.pos pM)
             / QofZ (Z.pos pM))%Q)
        (fun m => Qmake (n_proper k * pow16mod m (Z.pos pM) mod Z.pos pM)
           pM)
        (fun i => entryQeq (n_proper k * pow16mod i (Z.pos pM)
             mod Z.pos pM) pM)) as S1.
      pose proof (qsum_qmake_bridge pM (Z.to_nat (Tclock k)) 0
        (fun m => n_proper k * pow16mod m (Z.pos pM) mod Z.pos pM)) as S2.
      apply qeqb_trans with
        (sumQ (walk_pts (fun m => Qmake (n_proper k
             * pow16mod m (Z.pos pM) mod Z.pos pM) pM)
          (Z.to_nat (Tclock k)) 0)).
      + exact S1.
      + exact S2. }
    assert (Hzeq : sumZ (map (fun m => witness_num k m)
                   (seqZ 0 (Z.to_nat (Tclock k)))) =
      sumZ (map (fun m => n_proper k * pow16mod m (Z.pos pM) mod Z.pos pM)
              (seqZ 0 (Z.to_nat (Tclock k))))).
    { rewrite HnS.
      assert (HP1 : forall x, ZleS 0 x ->
        ZltS x (0 + Z.of_nat (S (Z.to_nat (Tclock k - 1)))) ->
        ZeqS ((fun m => n_proper k * pow16mod m (Z.pos pM) mod Z.pos pM) x)
             ((fun m => witness_num k ((m + (Tclock k - k mod Tclock k))
                mod (Z.of_nat (S (Z.to_nat (Tclock k - 1)))))) x)).
      { intros x Hb1 Hb2. apply zeqb_intro. apply Z.eqb_eq.
        replace (x + (Tclock k - k mod Tclock k))
          with ((x + Tclock k) - k mod Tclock k) by lia.
        assert (Hmd : ((x + Tclock k) - k mod Tclock k) mod Tclock k
          = ((x + Tclock k) - k mod Tclock k)
            mod (Z.of_nat (S (Z.to_nat (Tclock k - 1)))))
          by (rewrite <- HTe; reflexivity).
        rewrite <- Hmd.
        assert (Hb2S : ZltS x (Tclock k)).
        { apply zltb_intro. apply Z.ltb_lt.
          pose proof (zltb_elim _ _ Hb2) as H2b; apply Z.ltb_lt in H2b.
          lia. }
        pose proof (proper_pt_num_shift k x h1 h2 Hb1 Hb2S hag) as ZZ.
        pose proof (zeqb_elim _ _ ZZ) as ZZz; apply Z.eqb_eq in ZZz.
        rewrite HMcE in ZZz. rewrite <- ZZz. reflexivity. }
      pose proof (sumZ_pointw _ _ (Z.to_nat (Tclock k - 1)) 0 HP1) as SPW.
      pose proof (zeqb_elim _ _ SPW) as SPWz; apply Z.eqb_eq in SPWz.
      rewrite SPWz.
      assert (HRW : ZeqS (sumZ (map (fun m => witness_num k
          ((m + (Tclock k - k mod Tclock k)) mod
             (Z.of_nat (S (Z.to_nat (Tclock k - 1)))))) (seqZ 0
             (S (Z.to_nat (Tclock k - 1)))))) (sumZ (map (witness_num k)
          (seqZ 0 (S (Z.to_nat (Tclock k - 1))))))).
      { apply (sumZ_rotwindow (S (Z.to_nat (Tclock k - 1))) (witness_num k)
          ((Tclock k - k mod Tclock k))).
        apply zltb_intro. apply Z.ltb_lt. lia. }
      pose proof (zeqb_elim _ _ HRW) as HRWz; apply Z.eqb_eq in HRWz.
      rewrite HRWz.
      reflexivity. }
    assert (Hmk : forall (u v : Z), u = v ->
      QeqS (Qmake u pM) (Qmake v pM)).
    { intros u v Huv. apply qeqb_intro. unfold Qeq_bool. apply Z.eqb_eq.
      change (Qnum (Qmake u pM)) with u.
      change (Qden (Qmake u pM)) with pM.
      change (Qnum (Qmake v pM)) with v.
      change (Qden (Qmake v pM)) with pM.
      rewrite Huv. reflexivity. }
    apply qeqb_trans with (Qmake (sumZ (map (fun m => witness_num k m)
      (seqZ 0 (Z.to_nat (Tclock k))))) pM).
    + exact Hw.
    + apply qeqb_trans with (Qmake (sumZ (map (fun m => n_proper k
          * pow16mod m (Z.pos pM) mod Z.pos pM)
          (seqZ 0 (Z.to_nat (Tclock k))))) pM).
      * apply (Hmk _ _ Hzeq).
      * apply qeqb_sym. exact Hp.
  - exfalso.
    exact (Z.lt_irrefl 0
      (Z.lt_trans 0 (Z.neg pM) 0 HMpos (Pos2Z.neg_is_neg pM))).
Qed.



(* E3-F4 seven-clock certificate composition face (numeric anchor: the     *)
(* work-stream leg composition rows 7 of 7 green; the probe receipt rows 79 of    *)
(* 79 green; no stamp carried here).                                       *)
(* Discharged (E3-T5): composes E3-T2 and E3-T3 as a two-component prod    *)
(* face; the cert membership premise is carried, no new content.           *)
Lemma E3_cert_window_face : forall (k t : Z),
  BoolEq (memZb k cert_clocks) true ->
  ZleS 0 k -> ZltS 0 (Tclock k) -> ZleS 0 t ->
  SlotPeriodic (proper_phase k) (Tclock k) ->
  SlotPhaseAgree k ->
  prod (BoolEq (Z.eqb (win_sum k t) (win_sum k 0)) true)
       (BoolEq (Z.eqb (win_sum_at (witness_phase k) 0 (Tclock k))
                     (win_sum k 0)) true).
Proof.
  intros k t hmem h1 h2 h3 hper hag.
  exact (pair (E3_period_transport k t h1 h2 h3 hper)
              (E3_convention_transport k h1 h2 hag)).
Qed.

(* Boundary note: the complex-mean corollary (mean_k = S(M, n_proper k),   *)
(* consumed downstream by the D4-A zero criterion and the census rows)     *)
(* stays OUTSIDE this leaf, mirroring the R1 exemplar downstream note at   *)
(* its lines 254 to 258; no complex face is stated here.                   *)

(* Conjecture-grade annotation (equal value with falsification): the       *)
(* cross-clock line, that is any constancy or transport statement about    *)
(* the cyclic means ACROSS the seven certified clocks, is open-claim       *)
(* grade only.  The work-stream leg registers the exact per-clock window sums     *)
(* (see the anchor output) and asserts no cross-clock invariance; no       *)
(* lemma above states one.                                                 *)

(* ------------------------------------------------------------------------- *)
(* 6. sc5 line-22 reconciliation block (fail-loud registration, not a       *)
(*    claim)                                                                *)
(* ------------------------------------------------------------------------- *)
(* The sc5 proof core volume is a lane-side face and is not carried in     *)
(* this package, so the authoritative line-22 form of the E3 piece cannot  *)
(* be byte-checked at this agent.  This draft is the in-package             *)
(* reconstruction: its carrier set (clock arithmetic, phases, window       *)
(* sums) rides the R1 exemplar and the press-division draft, and its       *)
(* statement set covers the window-period transport content named by the   *)
(* pins precondition row and the judge volume ruling.  Admission duty:     *)
(* reconcile against sc5 line 22 byte-verbatim, or cast a dated erratum    *)
(* row; until then the piece stays draft-level and GAP resolution stays    *)
(* open at the admission gate.                                             *)

(* ------------------------------------------------------------------------- *)
(* 7. Landing self-check block (proof bodies landed and compiled at this    *)
(*    agent; receipts live beside this file in the clean12                   *)
(*    work area).                                                            *)
(* ------------------------------------------------------------------------- *)
(* RUN proof_bodies -> landed at this agent (tickets E3-T1 to E3-T5)         *)
(* RUN pa_closed -> Print Assumptions per theorem at this agent              *)
(* RUN coqc -> coqc 9.3.0 at this agent under the thermal guard              *)
(* NOT-RUN sc5_line22_reconciliation -> source volume absent from package   *)
(* Admission duty: reconcile against sc5 line 22 byte-verbatim, or cast a   *)
(* dated erratum row; the piece stays admission-gated on that row.          *)
