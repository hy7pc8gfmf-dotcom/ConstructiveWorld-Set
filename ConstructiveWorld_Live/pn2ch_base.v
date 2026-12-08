(* ========================================================================= *)
(* Mission:        Foundation leaf for the Champernowne development: the     *)
(*                 Set-order Boolean-reflection tactic kit and the generic   *)
(*                 finite sum / counting engine over N (Nsum, Ncnt) with     *)
(*                 its algebraic and order lemmas. Every other pn2ch leaf    *)
(*                 builds on this leaf; no Champernowne-specific content.    *)
(* Dependencies:   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,        *)
(*                 Qpower, Qabs, Qround, Qfield, Lia, Lqa) + C0_SetOrderQ    *)
(*                 (BoolEq, NleS/NltS/NeqS carriers) + C0_EquidistNormal     *)
(*                 (NltS_succ_diag, NltS_leS_succ, Nle_le_NleS).             *)
(* References:     Peano-recursion finite sums; constructive counting over   *)
(*                 N; ConstructiveWorld-Set specification.                   *)
(* Constructivity: Zero assumption imports, zero Prop statements or fields, zero         *)
(*                 Obj.magic, zero Admitted; all proofs Defined.             *)
(* Build:          coqc -native-compiler no -bytecode-compiler yes           *)
(*                   -Q <sandbox> "" pn2ch_base.v                            *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Qfield Lia Lqa.
Require Import C0_SetOrderQ C0_EquidistNormal.

Open Scope Q_scope.
Open Scope N_scope.

(* ------------------------------------------------------------------------- *)
(* 0. Local Boolean-Reflection Conversion Helpers (suffix 2, no shadowing)   *)
(* ------------------------------------------------------------------------- *)

Ltac hypNle2 H P :=
  match type of H with
  | NleS ?x ?y => assert (P : (x <= y)%N) by (apply N.leb_le; destruct H; reflexivity)
  end.

Ltac hypNlt2 H P :=
  match type of H with
  | NltS ?x ?y => assert (P : (x < y)%N) by (apply N.ltb_lt; destruct H; reflexivity)
  end.

Ltac hypNle2a H :=
  match type of H with
  | NleS ?x ?y => assert (x <= y)%N by (apply N.leb_le; destruct H; reflexivity)
  end.

Ltac hypNlt2a H :=
  match type of H with
  | NltS ?x ?y => assert (x < y)%N by (apply N.ltb_lt; destruct H; reflexivity)
  end.

Ltac hypNeq2 H E :=
  match type of H with
  | NeqS ?x ?y => assert (E : x = y) by (apply N.eqb_eq; destruct H; reflexivity)
  end.

Ltac goalNle2 :=
  unfold NleS;
  match goal with
  | |- BoolEq (N.leb ?x ?y) true =>
      (destruct (N.leb x y) eqn:Egl;
       [exact (booleq_refl true) | exfalso;
        assert (Plr : (x <= y)%N) by lia;
        apply N.leb_le in Plr; rewrite Plr in Egl; discriminate Egl])
  end.

Ltac goalNlt2 :=
  unfold NltS;
  match goal with
  | |- BoolEq (N.ltb ?x ?y) true =>
      (destruct (N.ltb x y) eqn:Egl;
       [exact (booleq_refl true) | exfalso;
        assert (Plt : (x < y)%N) by lia;
        apply N.ltb_lt in Plt; rewrite Plt in Egl; discriminate Egl])
  end.

Ltac goalNle2N :=
  unfold NleS;
  match goal with
  | |- BoolEq (N.leb ?x ?y) true =>
      (destruct (N.leb x y) eqn:Egl;
       [exact (booleq_refl true) | exfalso;
        assert (Plr : (x <= y)%N) by nia;
        apply N.leb_le in Plr; rewrite Plr in Egl; discriminate Egl])
  end.

Ltac goalZle2 :=
  unfold ZleS;
  match goal with
  | |- BoolEq (Z.leb ?x ?y) true =>
      (destruct (Z.leb x y) eqn:Egl;
       [exact (booleq_refl true) | exfalso;
        assert (Plr : (x <= y)%Z) by lia;
        apply Z.leb_le in Plr; rewrite Plr in Egl; discriminate Egl])
  end.

Ltac goalZle2N :=
  unfold ZleS;
  match goal with
  | |- BoolEq (Z.leb ?x ?y) true =>
      (destruct (Z.leb x y) eqn:Egl;
       [exact (booleq_refl true) | exfalso;
        assert (Plr : (x <= y)%Z) by nia;
        apply Z.leb_le in Plr; rewrite Plr in Egl; discriminate Egl])
  end.

Ltac goalNeq2_eq H :=
  match type of H with
  | (?x = ?y)%N =>
      (unfold NeqS;
       destruct (N.eqb x y) eqn:Feq;
       [exact (booleq_refl true)
       | exfalso; exact (proj1 (N.eqb_neq x y) Feq H)])
  end.

Ltac goalNeq2lia :=
  unfold NeqS;
  match goal with
  | |- BoolEq (N.eqb ?x ?y) true =>
      (destruct (N.eqb x y) eqn:Fq;
       [exact (booleq_refl true) | exfalso;
        assert (Pq : (x = y)%N) by lia;
        apply N.eqb_eq in Pq; rewrite Pq in Fq; discriminate Fq])
  end.

(* ------------------------------------------------------------------------- *)
(* 1. Generic Finite Sums over N (peano_rect based) and Counting Function    *)
(* ------------------------------------------------------------------------- *)

Definition Nsum (lo len : N) (f : N -> N) : N :=
  N.peano_rect (fun _ => N) 0%N (fun k acc => (acc + f (lo + k))%N) len.

Definition Ncnt (lo len : N) (P : N -> bool) : N :=
  Nsum lo len (fun x => if P x then 1%N else 0%N).

Lemma Nsum_succ : forall (lo len : N) (f : N -> N),
  NeqS (Nsum lo (N.succ len) f) ((Nsum lo len f + f (lo + len))%N).
Proof.
  intros lo len f.
  assert (P : Nsum lo (N.succ len) f = (Nsum lo len f + f (lo + len))%N).
  { unfold Nsum. rewrite N.peano_rect_succ. reflexivity. }
  goalNeq2_eq P.
Defined.

Lemma Nsum_ext : forall (len lo : N) (f g : N -> N),
  (forall k : N, NltS k len -> f (lo + k) = g (lo + k)) ->
  NeqS (Nsum lo len f) (Nsum lo len g).
Proof.
  intros len lo f g.
  induction len as [| n IH] using N.peano_rect; intros Hpt.
  - assert (Pz : Nsum lo 0%N f = Nsum lo 0%N g) by reflexivity.
    goalNeq2_eq Pz.
  - pose proof (Nsum_succ lo n f) as Sf. hypNeq2 Sf Ef.
    pose proof (Nsum_succ lo n g) as Sg. hypNeq2 Sg Eg.
    pose proof (IH (fun k Hk => Hpt k (NltS_leS_succ k n Hk))) as HI.
    hypNeq2 HI Ei.
    assert (P : Nsum lo (N.succ n) f = Nsum lo (N.succ n) g).
    { rewrite Ef, Eg. rewrite (Hpt n (NltS_succ_diag n)). rewrite Ei. reflexivity. }
    goalNeq2_eq P.
Defined.

Lemma Nsum_split : forall (lo m1 m2 : N) (f : N -> N),
  NeqS (Nsum lo (m1 + m2)%N f)
       ((Nsum lo m1 f + Nsum (lo + m1) m2 f)%N).
Proof.
  intros lo m1 m2 f.
  induction m2 as [| n IH] using N.peano_rect.
  - assert (Pz : Nsum lo (m1 + 0)%N f = (Nsum lo m1 f + Nsum (lo + m1) 0%N f)%N).
    { rewrite N.add_0_r.
      change (Nsum (lo + m1) 0%N f) with 0%N.
      rewrite N.add_0_r.
      reflexivity. }
    goalNeq2_eq Pz.
  - pose proof (Nsum_succ lo (m1 + n)%N f) as S1. hypNeq2 S1 E1.
    pose proof (Nsum_succ (lo + m1) n f) as S2. hypNeq2 S2 E2.
    hypNeq2 IH Ei.
    assert (Hidx : (m1 + N.succ n)%N = N.succ (m1 + n)) by lia.
    rewrite <- Hidx in E1.
    assert (P : Nsum lo (m1 + N.succ n)%N f
             = (Nsum lo m1 f + Nsum (lo + m1) (N.succ n) f)%N).
    { rewrite E1, E2, Ei, N.add_assoc. lia. }
    goalNeq2_eq P.
Defined.

Lemma Nsum_add_distr : forall (lo len : N) (f g : N -> N),
  NeqS (Nsum lo len (fun k => (f k + g k)%N)) ((Nsum lo len f + Nsum lo len g)%N).
Proof.
  intros lo len f g.
  induction len as [| n IH] using N.peano_rect.
  - assert (Pz : Nsum lo 0%N (fun k => (f k + g k)%N)
              = (Nsum lo 0%N f + Nsum lo 0%N g)%N) by reflexivity.
    goalNeq2_eq Pz.
  - pose proof (Nsum_succ lo n (fun k => (f k + g k)%N)) as S. hypNeq2 S Es.
    pose proof (Nsum_succ lo n f) as Sf. hypNeq2 Sf Ef.
    pose proof (Nsum_succ lo n g) as Sg. hypNeq2 Sg Eg.
    hypNeq2 IH Ei.
    assert (P : Nsum lo (N.succ n) (fun k => (f k + g k)%N)
             = (Nsum lo (N.succ n) f + Nsum lo (N.succ n) g)%N).
    { rewrite Es, Ef, Eg, Ei. lia. }
    goalNeq2_eq P.
Defined.

Lemma Nsum_zero : forall (lo len : N), NeqS (Nsum lo len (fun _ => 0%N)) 0%N.
Proof.
  intros lo len.
  induction len as [| n IH] using N.peano_rect.
  - assert (Pz : Nsum lo 0%N (fun _ => 0%N) = 0%N) by reflexivity.
    goalNeq2_eq Pz.
  - pose proof (Nsum_succ lo n (fun _ => 0%N)) as S. hypNeq2 S E.
    hypNeq2 IH Ei.
    assert (P : Nsum lo (N.succ n) (fun _ => 0%N) = 0%N).
    { rewrite E, Ei. reflexivity. }
    goalNeq2_eq P.
Defined.

Lemma Nsum_const : forall (lo len c : N), NeqS (Nsum lo len (fun _ => c)) (len * c)%N.
Proof.
  intros lo len c.
  induction len as [| n IH] using N.peano_rect.
  - assert (Pz : Nsum lo 0%N (fun _ => c) = (0 * c)%N) by reflexivity.
    goalNeq2_eq Pz.
  - pose proof (Nsum_succ lo n (fun _ => c)) as S. hypNeq2 S E.
    hypNeq2 IH Ei.
    assert (Hm : (N.succ n * c)%N = (n * c + c)%N) by (rewrite N.mul_succ_l; lia).
    assert (P : Nsum lo (N.succ n) (fun _ => c) = (N.succ n * c)%N).
    { rewrite E, Ei, Hm. reflexivity. }
    goalNeq2_eq P.
Defined.

Lemma Nsum_mul_l : forall (c len lo : N) (f : N -> N),
  NeqS (c * Nsum lo len f)%N (Nsum lo len (fun k => (c * f k)%N)).
Proof.
  intros c len lo f.
  induction len as [| n IH] using N.peano_rect.
  - assert (Pz : (c * Nsum lo 0%N f)%N = Nsum lo 0%N (fun k => (c * f k)%N))
      by (change (Nsum lo 0%N f) with 0%N;
          change (Nsum lo 0%N (fun k => (c * f k)%N)) with 0%N;
          apply N.mul_0_r).
    goalNeq2_eq Pz.
  - pose proof (Nsum_succ lo n f) as S. hypNeq2 S Ef.
    pose proof (Nsum_succ lo n (fun k => (c * f k)%N)) as S2. hypNeq2 S2 Eg.
    hypNeq2 IH Ei.
    assert (Hd : (c * (Nsum lo n f + f (lo + n)))%N
              = (c * Nsum lo n f + c * f (lo + n))%N)
      by (rewrite N.mul_add_distr_l; reflexivity).
    assert (P : (c * Nsum lo (N.succ n) f)%N
             = Nsum lo (N.succ n) (fun k => (c * f k)%N)).
    { rewrite Ef, Eg, Hd, Ei. reflexivity. }
    goalNeq2_eq P.
Defined.

Lemma Nsum_le : forall (len lo : N) (f g : N -> N),
  (forall k : N, NltS k len -> NleS (f (lo + k)) (g (lo + k))) ->
  NleS (Nsum lo len f) (Nsum lo len g).
Proof.
  intros len lo f g.
  induction len as [| n IH] using N.peano_rect; intros Hpt.
  - assert (Hz1 : Nsum lo 0%N f = 0%N) by reflexivity.
    assert (Hz2 : Nsum lo 0%N g = 0%N) by reflexivity.
    goalNle2.
  - pose proof (Nsum_succ lo n f) as Sf. hypNeq2 Sf Ef.
    pose proof (Nsum_succ lo n g) as Sg. hypNeq2 Sg Eg.
    pose proof (IH (fun k Hk => Hpt k (NltS_leS_succ k n Hk))) as HI. hypNle2a HI.
    pose proof (Hpt n (NltS_succ_diag n)) as Hn. hypNle2a Hn.
    goalNle2.
Defined.

Lemma Nsum_add_lo : forall (lo len : N) (f : N -> N),
  NeqS (Nsum lo len f) (Nsum 0%N len (fun k => f (lo + k))).
Proof.
  intros lo len f.
  induction len as [| n IH] using N.peano_rect.
  - assert (Pz : Nsum lo 0%N f = Nsum 0%N 0%N (fun k => f (lo + k))) by reflexivity.
    goalNeq2_eq Pz.
  - pose proof (Nsum_succ lo n f) as S1. hypNeq2 S1 E1.
    pose proof (Nsum_succ 0%N n (fun k => f (lo + k))) as S2. hypNeq2 S2 E2.
    hypNeq2 IH Ei.
    assert (P : Nsum lo (N.succ n) f = Nsum 0%N (N.succ n) (fun k => f (lo + k))).
    { rewrite E1, E2, Ei. rewrite N.add_0_l. cbn beta. lia. }
    goalNeq2_eq P.
Defined.

Lemma Nsum_swap : forall (len1 lo1 len2 lo2 : N) (f : N -> N -> N),
  NeqS (Nsum lo1 len1 (fun x => Nsum lo2 len2 (fun y => f x y)))
       (Nsum lo2 len2 (fun y => Nsum lo1 len1 (fun x => f x y))).
Proof.
  intros len1 lo1 len2 lo2 f.
  induction len1 as [| n IH] using N.peano_rect.
  - assert (Hpt : forall k : N, NltS k len2 ->
      (fun y => Nsum lo1 0%N (fun x => f x y)) (lo2 + k)
   = ((fun _ => 0%N) (lo2 + k)))
      by (intros k Hk; reflexivity).
    pose proof (Nsum_ext len2 lo2 (fun y => Nsum lo1 0%N (fun x => f x y))
                                (fun _ => 0%N) Hpt) as Hc1.
    hypNeq2 Hc1 Ec1.
    pose proof (Nsum_zero lo2 len2) as Hc2. hypNeq2 Hc2 Ec2.
    assert (HL : Nsum lo1 0%N (fun x => Nsum lo2 len2 (fun y => f x y)) = 0%N)
      by reflexivity.
    assert (P : Nsum lo1 0%N (fun x => Nsum lo2 len2 (fun y => f x y))
             = Nsum lo2 len2 (fun y => Nsum lo1 0%N (fun x => f x y))).
    { lia. }
    goalNeq2_eq P.
  - pose proof (Nsum_succ lo1 n (fun x => Nsum lo2 len2 (fun y => f x y))) as S1.
    hypNeq2 S1 E1.
    assert (Hpt : forall k : N, NltS k len2 ->
      (fun y => Nsum lo1 (N.succ n) (fun x => f x y)) (lo2 + k)
   = (fun y => (Nsum lo1 n (fun x => f x y) + f (lo1 + n) y)%N) (lo2 + k)).
    { intros k Hk.
      pose proof (Nsum_succ lo1 n (fun x => f x (lo2 + k))) as Sk. hypNeq2 Sk Ek.
      lia. }
    pose proof (Nsum_ext len2 lo2 (fun y => Nsum lo1 (N.succ n) (fun x => f x y))
                                (fun y => (Nsum lo1 n (fun x => f x y)
                                          + f (lo1 + n) y)%N) Hpt) as Hz.
    hypNeq2 Hz Ez.
    hypNeq2 IH Ei.
    pose proof (Nsum_add_distr lo2 len2 (fun y => Nsum lo1 n (fun x => f x y))
                                        (fun y => f (lo1 + n) y)) as Hd.
    hypNeq2 Hd Ed.
    assert (P : Nsum lo1 (N.succ n) (fun x => Nsum lo2 len2 (fun y => f x y))
             = Nsum lo2 len2 (fun y => Nsum lo1 (N.succ n) (fun x => f x y))).
    { rewrite E1, Ez, Ed, <- Ei. reflexivity. }
    goalNeq2_eq P.
Defined.

Lemma Ncnt_len_bound : forall (lo len : N) (P : N -> bool), NleS (Ncnt lo len P) len.
Proof.
  intros lo len P. unfold Ncnt.
  assert (Hstep : NleS (Nsum lo len (fun x => if P x then 1%N else 0%N))
                       (Nsum lo len (fun _ => 1%N))).
  { apply (Nsum_le len lo (fun x => if P x then 1%N else 0%N) (fun _ => 1%N)).
    intros k Hk. destruct (P (lo + k)); cbn beta.
    - apply NleS_refl.
    - apply Nle_le_NleS. lia. }
  pose proof (Nsum_const lo len 1%N) as Hc. hypNeq2 Hc Ec.
  rewrite Ec in Hstep. rewrite N.mul_1_r in Hstep.
  exact Hstep.
Defined.

Lemma Ncnt_all : forall (lo len : N) (P : N -> bool),
  (forall x : N, NltS x len -> BoolEq (P (lo + x)) true) -> NeqS (Ncnt lo len P) len.
Proof.
  intros lo len P Hall.
  assert (Hpt : forall k : N, NltS k len -> (if P (lo + k) then 1%N else 0%N) = 1%N).
  { intros k Hk. destruct (P (lo + k)) eqn:Ep; [reflexivity |].
    pose proof (Hall k Hk) as Hb. rewrite Hb in Ep. discriminate Ep. }
  pose proof (Nsum_ext len lo (fun x => if P x then 1%N else 0%N) (fun _ => 1%N) Hpt) as Hc1.
  hypNeq2 Hc1 Ec1.
  pose proof (Nsum_const lo len 1%N) as Hc2. hypNeq2 Hc2 Ec2.
  assert (Hm : (len * 1)%N = len) by (rewrite N.mul_1_r; reflexivity).
  assert (Pr : Ncnt lo len P = len).
  { unfold Ncnt. rewrite Ec1, Ec2, Hm. reflexivity. }
  goalNeq2_eq Pr.
Defined.

Lemma Ncnt_zero : forall (lo len : N) (P : N -> bool),
  (forall x : N, NltS x len -> BoolEq (P (lo + x)) false) -> NeqS (Ncnt lo len P) 0%N.
Proof.
  intros lo len P Hall.
  assert (Hpt : forall k : N, NltS k len -> (if P (lo + k) then 1%N else 0%N) = 0%N).
  { intros k Hk. destruct (P (lo + k)) eqn:Ep; [| reflexivity].
    pose proof (Hall k Hk) as Hb. rewrite Hb in Ep. discriminate Ep. }
  pose proof (Nsum_ext len lo (fun x => if P x then 1%N else 0%N) (fun _ => 0%N) Hpt) as Hc1.
  hypNeq2 Hc1 Ec1.
  pose proof (Nsum_zero lo len) as Hc2. hypNeq2 Hc2 Ec2.
  assert (Pr : Ncnt lo len P = 0%N).
  { unfold Ncnt. rewrite Ec1, Ec2. reflexivity. }
  goalNeq2_eq Pr.
Defined.

Lemma Ncnt_ext : forall (len lo : N) (P Q : N -> bool),
  (forall k : N, NltS k len -> P (lo + k) = Q (lo + k)) ->
  NeqS (Ncnt lo len P) (Ncnt lo len Q).
Proof.
  intros len lo P Q Hpt.
  assert (Hind : forall k : N, NltS k len ->
    (if P (lo + k) then 1%N else 0%N) = (if Q (lo + k) then 1%N else 0%N)).
  { intros k Hk. destruct (P (lo + k)) eqn:Ep; destruct (Q (lo + k)) eqn:Eq;
      simpl; try reflexivity;
      pose proof (Hpt k Hk) as Hp; rewrite Ep in Hp; rewrite Eq in Hp;
      discriminate Hp. }
  pose proof (Nsum_ext len lo (fun x => if P x then 1%N else 0%N)
                         (fun x => if Q x then 1%N else 0%N) Hind) as Hc.
  assert (Pr : Ncnt lo len P = Ncnt lo len Q).
  { unfold Ncnt. hypNeq2 Hc Ec. rewrite Ec. reflexivity. }
  goalNeq2_eq Pr.
Defined.

Lemma Ncnt_subint_mono : forall (lo2 len2 lo len : N) (P : N -> bool),
  NleS lo2 lo -> NleS (lo + len) (lo2 + len2) ->
  NleS (Ncnt lo len P) (Ncnt lo2 len2 P).
Proof.
  intros lo2 len2 lo len P H1 H2. hypNle2a H1. hypNle2a H2.
  assert (Hpre : ((lo2 + (lo - lo2))%N = lo)) by lia.
  assert (Hlen : (len2 = ((lo - lo2) + (len + ((lo2 + len2) - (lo + len))))%N)) by lia.
  assert (Hstep1 : Ncnt lo2 len2 P =
    (Ncnt lo2 (lo - lo2)%N P + Ncnt (lo2 + (lo - lo2)) (len + ((lo2 + len2) - (lo + len))) P)%N).
  { unfold Ncnt.
    pose proof (Nsum_split lo2 (lo - lo2)%N (len + ((lo2 + len2) - (lo + len)))%N
      (fun x => if P x then 1%N else 0%N)) as Hs. hypNeq2 Hs Es.
    rewrite <- Es, <- Hlen. reflexivity. }
  assert (Hstep2 : Ncnt (lo2 + (lo - lo2)) (len + ((lo2 + len2) - (lo + len))) P =
    (Ncnt lo len P + Ncnt (lo + len) ((lo2 + len2) - (lo + len)) P)%N).
  { unfold Ncnt. rewrite Hpre.
    pose proof (Nsum_split lo len ((lo2 + len2) - (lo + len))%N
      (fun x => if P x then 1%N else 0%N)) as Hs. hypNeq2 Hs Es.
    rewrite Es. reflexivity. }
  goalNle2.
Defined.
