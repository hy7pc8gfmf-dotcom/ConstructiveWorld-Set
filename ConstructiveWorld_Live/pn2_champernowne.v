(* ========================================================================= *)
(* Mission.        Champernowne constant C_b in base b: constructive concat  *)
(*                 stream (base-b representations of 1,2,3,... in order),   *)
(*                 explicit segment-wise digit counting with upper/lower    *)
(*                 sandwich, explicit convergence modulus Q(b,T), and the   *)
(*                 unconditional normality theorem with modulus, plus the   *)
(*                 simple-normal face and a modulus-to-zero convergence     *)
(*                 theorem. Parameterized in b; b=2 and b=10 instances are  *)
(*                 certified by closed instances and vm_compute fragments.  *)
(* Dependencies.   Rocq Stdlib (Bool, PArith, NArith, ZArith, QArith,       *)
(*                 Qpower, Qabs, Qround, Lia, Lqa) + C0_SetOrderQ +         *)
(*                 C0_DigitStream + C0_EquidistNormal.                      *)
(* References.     Champernowne 1933 (C_b normal); constructive concat       *)
(*                 argument; ConstructiveWorld-Set specification.           *)
(* Constructivity. Zero axioms, zero Prop statements or fields, zero        *)
(*                 Obj.magic, zero Postulated; all proofs Defined.            *)
(* Registration:   The modulus-normality record IsNormalWithModulus is      *)
(*                 stated here in a local minimal Set form inside module    *)
(*                 CbINM, because pn2_normal_modulus.v is not on disk yet;  *)
(*                 registered for unification with that leaf once it lands  *)
(*                 (same QleS carrier discipline as C0_EquidistNormal).     *)
(* Build.          coqc -native-compiler no -bytecode-compiler yes          *)
(*                   -Q <sandbox> "" pn2_champernowne.v                     *)
(* ========================================================================= *)

From Stdlib Require Import Bool PArith NArith ZArith QArith Qpower Qabs Qround Qfield Lia Lqa Lra.
Require Import C0_SetOrderQ C0_DigitStream C0_EquidistNormal.

Open Scope Q_scope.
Open Scope N_scope.

(* -- *)
(* 0. Local Boolean-Reflection Conversion Helpers (suffix 2, no shadowing)   *)
(* -- *)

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

(* -- *)
(* 1. Generic Finite Sums over N (peano_rect based) and Counting Function    *)
(* -- *)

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

(* -- *)
(* 2. Base-b Representation Length                                           *)
(* -- *)

Definition cn_len_aux (b n fuel : N) : N :=
  N.peano_rect (fun _ => N) 1%N
    (fun f acc => if N.ltb n (N.pow b f) then acc else N.succ f)
    fuel.

Definition cn_len (b n : N) : N := cn_len_aux b n (N.succ n).

Lemma Npow_ge_succ : forall (b f : N), NleS 2 b -> NleS (N.succ f) (N.pow b f).
Proof.
  intros b f Hb. hypNle2a Hb.
  induction f as [| k IH] using N.peano_rect.
  - rewrite N.pow_0_r. goalNle2.
  - hypNle2 IH Hi.
    rewrite (N.pow_succ_r b k (N.le_0_l k)).
    assert (Hm : (2 * N.pow b k <= b * N.pow b k)%N)
      by (apply N.mul_le_mono_nonneg_r; [apply N.le_0_l | exact H]).
    goalNle2.
Defined.

Lemma Nlt_pow_succ : forall (b n : N), NleS 2 b -> NltS n (N.pow b (N.succ n)).
Proof.
  intros b n Hb. hypNle2a Hb.
  induction n as [| k IH] using N.peano_rect.
  - rewrite (N.pow_succ_r b 0%N (N.le_0_l 0%N)). rewrite N.pow_0_r, N.mul_1_r. goalNlt2.
  - hypNlt2 IH Hi.
    rewrite (N.pow_succ_r b (N.succ k) (N.le_0_l (N.succ k))).
    pose proof (Npow_ge_succ b (N.succ k) Hb) as Hg. hypNle2a Hg.
    assert (Hm : (2 * N.pow b (N.succ k) <= b * N.pow b (N.succ k))%N)
      by (apply N.mul_le_mono_nonneg_r; [apply N.le_0_l | exact H]).
    goalNlt2.
Defined.

Lemma cn_len_aux_le : forall (fuel b n : N), NleS (cn_len_aux b n fuel) (N.succ fuel).
Proof.
  intros fuel b n.
  induction fuel as [| k IH] using N.peano_rect.
  - assert (H0 : cn_len_aux b n 0%N = 1%N) by reflexivity.
    rewrite H0. goalNle2.
  - assert (Hred : cn_len_aux b n (N.succ k)
                 = if N.ltb n (N.pow b k) then cn_len_aux b n k else N.succ k).
    { unfold cn_len_aux. rewrite N.peano_rect_succ. reflexivity. }
    rewrite Hred.
    destruct (N.ltb n (N.pow b k)).
    + hypNle2 IH Hi. goalNle2.
    + goalNle2.
Defined.

Lemma cn_len_aux_spec : forall (fuel b n e : N),
  NleS 2 b -> NleS 1 e -> NltS n (N.pow b e) ->
  (forall e' : N, NleS 1 e' -> NltS e' e -> NleS (N.pow b e') n) ->
  NleS e fuel ->
  NeqS (cn_len_aux b n fuel) e.
Proof.
  intros fuel b n e.
  induction fuel as [| k IH] using N.peano_rect; intros Hb He1 Hlt Hmin Hle.
  - exfalso. hypNle2a Hle. hypNle2a He1. lia.
  - hypNle2 Hb Pb. hypNle2 He1 Pe1. hypNlt2 Hlt PltMain. hypNle2 Hle Ple.
    destruct (N.leb e k) eqn:Ek.
    + assert (HleS : NleS e k).
      { unfold NleS. rewrite Ek. exact (booleq_refl true). }
      apply N.leb_le in Ek.
      assert (Hmono : (N.pow b e <= N.pow b k)%N) by (apply N.pow_le_mono_r; lia).
      assert (Hlt_kS : NltS n (N.pow b k)) by goalNlt2.
      pose proof (IH Hb He1 Hlt Hmin HleS) as Hspec. hypNeq2 Hspec Hsp.
      assert (Hred : cn_len_aux b n (N.succ k)
                   = if N.ltb n (N.pow b k) then cn_len_aux b n k else N.succ k).
      { unfold cn_len_aux. rewrite N.peano_rect_succ. reflexivity. }
      rewrite Hred.
      destruct (N.ltb n (N.pow b k)) eqn:Ebr.
      * change (if true then cn_len_aux b n k else N.succ k) with (cn_len_aux b n k).
        goalNeq2_eq Hsp.
      * exfalso. apply (proj1 (N.ltb_ge n (N.pow b k))) in Ebr. lia.
    + apply N.leb_gt in Ek.
      assert (Ees : e = N.succ k) by lia.
      assert (Hred : cn_len_aux b n (N.succ k)
                   = if N.ltb n (N.pow b k) then cn_len_aux b n k else N.succ k).
      { unfold cn_len_aux. rewrite N.peano_rect_succ. reflexivity. }
      rewrite Hred.
      destruct (N.ltb n (N.pow b k)) eqn:Ebr.
      * destruct k as [| k'].
        -- change (cn_len_aux b n 0%N) with (N.succ 0%N).
           rewrite Ees.
           assert (Hrr : (N.succ 0%N = N.succ 0%N)%N) by reflexivity.
           goalNeq2_eq Hrr.
        -- exfalso.
           assert (H1k : NleS 1%N (N.pos k')).
           { destruct k' as [p | q | r].
             - change (N.leb 1%N (N.pos (xI p))) with true.
               exact (booleq_refl true).
             - change (N.leb 1%N (N.pos (xO q))) with true.
               exact (booleq_refl true).
             - change (N.leb 1%N (N.pos xH)) with true.
               exact (booleq_refl true). }
           assert (Hks : NltS (N.pos k') e).
           { rewrite Ees. goalNlt2. }
           pose proof (Hmin (N.pos k') H1k Hks) as Hmn. hypNle2a Hmn.
           pose proof (proj1 (N.ltb_lt n (N.pow b (N.pos k'))) Ebr) as Hlt2. lia.
      * change (if false then cn_len_aux b n k else N.succ k) with (N.succ k).
        rewrite Ees.
        assert (Hrk : (N.succ k = N.succ k)%N) by reflexivity.
        goalNeq2_eq Hrk.
Defined.

Lemma Nlt_self_pow : forall (b n : N), NleS 2 b -> NltS n (N.pow b n).
Proof.
  intros b n Hb. hypNle2a Hb.
  induction n as [| k IH] using N.peano_rect.
  - rewrite N.pow_0_r. goalNlt2.
  - hypNlt2 IH Hi.
    rewrite (N.pow_succ_r b k (N.le_0_l k)).
    assert (Hm : (2 * N.pow b k <= b * N.pow b k)%N)
      by (apply N.mul_le_mono_nonneg_r; [apply N.le_0_l | exact H]).
    goalNlt2.
Defined.

Lemma cn_len_aux_props_pow : forall (fuel b n : N), NleS 2 b ->
  NltS n (N.pow b fuel) ->
  prod (NleS 1%N (cn_len_aux b n fuel)) (NltS n (N.pow b (cn_len_aux b n fuel))).
Proof.
  intros fuel b n.
  induction fuel as [| k IH] using N.peano_rect; intros Hb Hlt; hypNle2a Hb.
  - assert (Haux : cn_len_aux b n 0%N = 1%N) by reflexivity.
    rewrite Haux. split; [goalNle2 |].
    rewrite N.pow_1_r. rewrite N.pow_0_r in Hlt. hypNlt2a Hlt. goalNlt2.
  - assert (Hred : cn_len_aux b n (N.succ k)
                 = if N.ltb n (N.pow b k) then cn_len_aux b n k else N.succ k)
      by (unfold cn_len_aux; rewrite N.peano_rect_succ; reflexivity).
    rewrite Hred.
    destruct (N.ltb n (N.pow b k)) eqn:Ebr.
    + apply IH.
      * exact Hb.
      * unfold NltS. rewrite Ebr. exact (booleq_refl true).
    + split; [goalNle2 | exact Hlt].
Defined.

Lemma cn_len_aux_props : forall (fuel b n : N), NleS 2 b -> NleS n fuel ->
  prod (NleS 1%N (cn_len_aux b n fuel)) (NltS n (N.pow b (cn_len_aux b n fuel))).
Proof.
  intros fuel b n Hb Hn. hypNle2a Hb. hypNle2a Hn.
  pose proof (Nlt_self_pow b n Hb) as Hsp. hypNlt2a Hsp.
  assert (Hmono : (N.pow b n <= N.pow b fuel)%N) by (apply N.pow_le_mono_r; lia).
  assert (Hlt2 : (n < N.pow b fuel)%N) by lia.
  apply (cn_len_aux_props_pow fuel b n Hb). goalNlt2.
Defined.

Lemma cn_len_pos : forall (b n : N), NleS 1%N (cn_len b n).
Proof.
  intros b n.
  assert (Hgen : forall f : N, NleS 1%N (cn_len_aux b n f)).
  { induction f as [| k IH] using N.peano_rect.
    - assert (Haux : cn_len_aux b n 0%N = 1%N) by reflexivity.
      rewrite Haux. goalNle2.
    - assert (Hred : cn_len_aux b n (N.succ k)
                 = if N.ltb n (N.pow b k) then cn_len_aux b n k else N.succ k)
        by (unfold cn_len_aux; rewrite N.peano_rect_succ; reflexivity).
      rewrite Hred.
      destruct (N.ltb n (N.pow b k)).
      + exact IH.
      + goalNle2. }
  exact (Hgen (N.succ n)).
Defined.

Lemma cn_len_lt : forall (b n : N), NleS 2 b -> NltS n (N.pow b (cn_len b n)).
Proof.
  intros b n Hb.
  pose proof (NltS_leS n (N.succ n) (NltS_succ_diag n)) as Hn.
  pose proof (cn_len_aux_props (N.succ n) b n Hb Hn) as Hp.
  exact (snd Hp).
Defined.

Lemma cn_len_aux_min_pow : forall (fuel b n e' : N), NleS 2 b ->
  NltS n (N.pow b fuel) -> NleS 1%N e' -> NltS e' (cn_len_aux b n fuel) ->
  NleS (N.pow b e') n.
Proof.
  intros fuel b n e'.
  induction fuel as [| k IH] using N.peano_rect; intros Hb Hlt He1 He'lt.
  - exfalso. hypNle2a He1.
    assert (Haux : cn_len_aux b n 0%N = 1%N) by reflexivity.
    rewrite Haux in He'lt. hypNlt2a He'lt. lia.
  - hypNle2a Hb.
    assert (Hred : cn_len_aux b n (N.succ k)
                 = if N.ltb n (N.pow b k) then cn_len_aux b n k else N.succ k)
      by (unfold cn_len_aux; rewrite N.peano_rect_succ; reflexivity).
    destruct (N.ltb n (N.pow b k)) eqn:Ebr.
    + rewrite Hred in He'lt.
      apply IH.
      * exact Hb.
      * unfold NltS. rewrite Ebr. exact (booleq_refl true).
      * exact He1.
      * exact He'lt.
    + rewrite Hred in He'lt.
      hypNlt2a He'lt.
      pose proof (proj1 (N.ltb_ge n (N.pow b k)) Ebr) as Hge.
      assert (Hmono : (N.pow b e' <= N.pow b k)%N) by (apply N.pow_le_mono_r; lia).
      goalNle2.
Defined.

Lemma cn_len_aux_min : forall (fuel b n : N), NleS 2 b -> NleS n fuel ->
  forall e' : N, NleS 1 e' -> NltS e' (cn_len_aux b n fuel) -> NleS (N.pow b e') n.
Proof.
  intros fuel b n.
  induction fuel as [| k IH] using N.peano_rect; intros Hb Hn e' He'1 He'lt.
  - exfalso. hypNle2 He'1 Pe1.
    assert (Haux : cn_len_aux b n 0%N = 1%N) by reflexivity.
    rewrite Haux in He'lt. hypNlt2 He'lt Plt. lia.
  - hypNle2 Hb Pb. hypNle2 Hn Pn.
    assert (Hred : cn_len_aux b n (N.succ k)
                 = if N.ltb n (N.pow b k) then cn_len_aux b n k else N.succ k)
      by (unfold cn_len_aux; rewrite N.peano_rect_succ; reflexivity).
    destruct (N.ltb n (N.pow b k)) eqn:Ebr.
    + rewrite Hred in He'lt.
      apply (cn_len_aux_min_pow k b n e' Hb).
      * unfold NltS. rewrite Ebr. exact (booleq_refl true).
      * exact He'1.
      * exact He'lt.
    + rewrite Hred in He'lt.
      hypNle2 He'1 Pe1. hypNlt2 He'lt Plt.
      pose proof (proj1 (N.ltb_ge n (N.pow b k)) Ebr) as Hge.
      assert (Hmono : (N.pow b e' <= N.pow b k)%N) by (apply N.pow_le_mono_r; lia).
      goalNle2.
Defined.

Lemma cn_len_anti : forall (b n e : N), NleS 2 b -> NleS 1 e -> NltS n (N.pow b e) ->
  NleS (cn_len b n) e.
Proof.
  intros b n e Hb He1 Hlt.
  destruct (NleS_dec (cn_len b n) e) as [Hle | Hgt].
  - exact Hle.
  - exfalso.
    pose proof (NltS_leS n (N.succ n) (NltS_succ_diag n)) as Hn.
    pose proof (cn_len_aux_min (N.succ n) b n Hb Hn e He1 Hgt) as Hmn.
    hypNle2a Hmn. hypNlt2a Hlt. lia.
Defined.

Lemma cn_len_spec : forall (b n e : N), NleS 2 b -> NleS 1 e ->
  NleS (N.pow b (N.pred e)) n -> NltS n (N.pow b e) -> NeqS (cn_len b n) e.
Proof.
  intros b n e Hb He1 Hlo Hhi.
  pose proof (cn_len_anti b n e Hb He1 Hhi) as Hle. hypNle2 Hle Hle2.
  destruct (NleS_dec e (cn_len b n)) as [Hge | Hgt].
  - hypNle2 Hge Hge2.
    assert (P : cn_len b n = e) by lia.
    goalNeq2_eq P.
  - exfalso.
    pose proof (cn_len_lt b n Hb) as Hlt. hypNlt2 Hlt Hlt2.
    hypNle2 Hlo Hlo2.
    hypNle2a Hb.
    hypNlt2a Hgt.
    assert (Hmono : (N.pow b (cn_len b n) <= N.pow b (N.pred e))%N)
      by (apply N.pow_le_mono_r; lia).
    lia.
Defined.

Lemma cn_len_ge : forall (b n e : N), NleS 2 b -> NleS 1 e ->
  NleS (N.pow b (N.pred e)) n -> NleS e (cn_len b n).
Proof.
  intros b n e Hb He1 Hlo.
  destruct (NleS_dec e (cn_len b n)) as [H | Hgt].
  - exact H.
  - exfalso.
    pose proof (cn_len_lt b n Hb) as Hlt. hypNlt2 Hlt Hlt2.
    hypNle2 Hlo Hlo2.
    hypNle2a Hb.
    hypNlt2a Hgt.
    assert (Hmono : (N.pow b (cn_len b n) <= N.pow b (N.pred e))%N)
      by (apply N.pow_le_mono_r; lia).
    lia.
Defined.

(* -- *)
(* 3. Total Length of the Concatenation of 1..m and Tier Accounting          *)
(* -- *)

Definition cn_total (b m : N) : N := Nsum 0%N m (fun k => cn_len b (N.succ k)).

Lemma cn_total_succ : forall (b m : N),
  NeqS (cn_total b (N.succ m)) ((cn_total b m + cn_len b (N.succ m))%N).
Proof.
  intros b m. unfold cn_total.
  pose proof (Nsum_succ 0%N m (fun k => cn_len b (N.succ k))) as S. hypNeq2 S Es.
  cbn beta in Es. rewrite N.add_0_l in Es.
  goalNeq2_eq Es.
Defined.

Lemma cn_total_split : forall (b x y : N),
  NeqS (cn_total b (x + y)%N)
       ((cn_total b x + Nsum x y (fun k => cn_len b (N.succ k)))%N).
Proof.
  intros b x y. unfold cn_total.
  pose proof (Nsum_split 0%N x y (fun k => cn_len b (N.succ k))) as S. hypNeq2 S Es.
  assert (Hidx : (Nsum (0 + x) y (fun k => cn_len b (N.succ k)))%N
              = Nsum x y (fun k => cn_len b (N.succ k))) by reflexivity.
  rewrite Hidx in Es. goalNeq2_eq Es.
Defined.

Lemma cn_total_mono : forall (b n m : N), NleS n m -> NleS (cn_total b n) (cn_total b m).
Proof.
  intros b n m H. hypNle2 H Hle.
  assert (Hsplit : m = (n + (m - n))%N) by lia.
  rewrite Hsplit.
  pose proof (cn_total_split b n (m - n)) as Hs. hypNeq2 Hs Es. rewrite Es. goalNle2.
Defined.

Lemma cn_total_ge : forall (b m : N), NleS m (cn_total b m).
Proof.
  intros b m.
  assert (Hle : NleS (Nsum 0%N m (fun _ => 1%N)) (cn_total b m)).
  { unfold cn_total. apply (Nsum_le m 0%N (fun _ => 1%N) (fun k => cn_len b (N.succ k))).
    intros k Hk. exact (cn_len_pos b (N.succ k)). }
  pose proof (Nsum_const 0%N m 1%N) as Hc. hypNeq2 Hc Ec.
  assert (Hm1 : (m * 1)%N = m) by (rewrite N.mul_1_r; reflexivity).
  rewrite Hm1 in Ec.
  hypNle2 Hle Hle2.
  goalNle2.
Defined.

Definition tier_len (b e : N) : N := ((b - 1)%N * N.pow b (N.pred e))%N.
Definition tier_digits (b e : N) : N := (e * tier_len b e)%N.

Lemma cn_total_tier : forall (b e : N), NleS 2 b -> NleS 1 e ->
  NeqS (cn_total b (N.pow b e - 1)%N)
       ((cn_total b (N.pow b (N.pred e) - 1) + tier_digits b e)%N).
Proof.
  intros b e Hb He1. hypNle2 Hb Pb. hypNle2 He1 Pe1.
  assert (Hps : (N.succ (N.pred e))%N = e) by (apply N.succ_pred_pos; lia).
  assert (HX : (N.pow b e)%N = (b * N.pow b (N.pred e))%N).
  { rewrite <- Hps at 1.
    rewrite (N.pow_succ_r b (N.pred e) (N.le_0_l (N.pred e))). reflexivity. }
  assert (Hb0 : b <> 0%N) by lia.
  pose proof (N.pow_nonzero b (N.pred e) Hb0) as Hnz.
  assert (HX1 : (1 <= N.pow b (N.pred e))%N) by lia.
  assert (Hsplit : ((N.pow b (N.pred e) - 1) + tier_len b e)%N = (N.pow b e - 1)%N).
  { unfold tier_len. rewrite HX. lia. }
  rewrite <- Hsplit.
  pose proof (cn_total_split b (N.pow b (N.pred e) - 1) (tier_len b e)) as Hs.
  hypNeq2 Hs Es. rewrite Es.
  assert (Hsum : Nsum (N.pow b (N.pred e) - 1) (tier_len b e)
                   (fun k => cn_len b (N.succ k)) = tier_digits b e).
  { pose proof (Nsum_add_lo (N.pow b (N.pred e) - 1) (tier_len b e)
      (fun k => cn_len b (N.succ k))) as Ha. hypNeq2 Ha Ea.
    assert (Hpt : forall k : N, NltS k (tier_len b e) ->
      cn_len b (N.succ ((N.pow b (N.pred e) - 1) + k)) = e).
    { intros k Hk. hypNlt2 Hk Pk. unfold tier_len in Pk.
      assert (Hidx : (N.succ ((N.pow b (N.pred e) - 1) + k))%N
                  = (N.pow b (N.pred e) + k)%N) by lia.
      rewrite Hidx.
      assert (Hlo : NleS (N.pow b (N.pred e)) (N.pow b (N.pred e) + k)) by goalNle2.
      assert (Hhi : NltS (N.pow b (N.pred e) + k) (N.pow b e)) by goalNlt2.
      pose proof (cn_len_spec b (N.pow b (N.pred e) + k) e Hb He1 Hlo Hhi) as Hsp.
      hypNeq2 Hsp Esp. exact Esp. }
    pose proof (Nsum_ext (tier_len b e) 0%N
      (fun k => cn_len b (N.succ ((N.pow b (N.pred e) - 1) + k)))
      (fun _ => e) Hpt) as Hb2. hypNeq2 Hb2 Eb2.
    pose proof (Nsum_const 0%N (tier_len b e) e) as Hb3. hypNeq2 Hb3 Eb3.
    assert (Hcomm : (tier_len b e * e)%N = (e * tier_len b e)%N) by (apply N.mul_comm).
    rewrite Ea, Eb2, Eb3, Hcomm. reflexivity. }
  assert (P : (cn_total b (N.pow b (N.pred e) - 1) + Nsum (N.pow b (N.pred e) - 1)
                 (tier_len b e) (fun k => cn_len b (N.succ k)))%N
            = (cn_total b (N.pow b (N.pred e) - 1) + tier_digits b e)%N).
  { rewrite Hsum. reflexivity. }
  goalNeq2_eq P.
Defined.


(* -- *)
(* 4. Geometric Sum Helpers                                                  *)
(* -- *)

Definition geo_sum (b k : N) : N := Nsum 0%N k (fun j => (b - 1)%N * N.pow b j).

Lemma geo_sum_pow : forall (b k : N), NleS 2 b -> NeqS ((1 + geo_sum b k)%N) (N.pow b k).
Proof.
  intros b k Hb. hypNle2 Hb Pb.
  induction k as [| n IH] using N.peano_rect.
  - assert (P0 : (1 + geo_sum b 0%N)%N = N.pow b 0%N) by reflexivity.
    goalNeq2_eq P0.
  - pose proof (Nsum_succ 0%N n (fun j => (b - 1)%N * N.pow b j)) as S. hypNeq2 S Es.
    cbn beta in Es. rewrite N.add_0_l in Es.
    hypNeq2 IH Ei.
    assert (P : (1 + geo_sum b (N.succ n))%N = N.pow b (N.succ n)).
    { unfold geo_sum. rewrite Es. rewrite N.add_assoc.
      assert (Heq : (1 + Nsum 0 n (fun j => (b - 1)%N * N.pow b j))%N
                  = (1 + geo_sum b n)%N) by reflexivity.
      rewrite Heq. rewrite Ei.
      rewrite (N.pow_succ_r b n (N.le_0_l n)).
      assert (Hs2 : (N.pow b n + (b - 1)%N * N.pow b n)%N = (b * N.pow b n)%N) by nia.
      rewrite Hs2. reflexivity. }
    goalNeq2_eq P.
Defined.

Lemma geo_sum_le_pow : forall (b k : N), NleS 2 b -> NleS (geo_sum b k) (N.pow b k).
Proof.
  intros b k Hb. hypNle2 Hb Pb.
  induction k as [| n IH] using N.peano_rect.
  - assert (Hz : geo_sum b 0%N = 0%N) by reflexivity.
    assert (Hz2 : N.pow b 0%N = 1%N) by reflexivity.
    goalNle2.
  - pose proof (geo_sum_pow b (N.succ n) Hb) as Sp. hypNeq2 Sp Esp.
    rewrite (N.pow_succ_r b n (N.le_0_l n)).
    rewrite (N.pow_succ_r b n (N.le_0_l n)) in Esp.
    goalNle2.
Defined.

Lemma pow_rev_geo : forall (b K : N), NleS 2 b ->
  NeqS (Nsum 1%N K (fun t => ((b - 1)%N * N.pow b (K - t)%N))) (geo_sum b K).
Proof.
  intros b K Hb. hypNle2 Hb Pb.
  induction K as [| n IH] using N.peano_rect.
  - assert (P0 : Nsum 1%N 0%N (fun t => ((b - 1)%N * N.pow b (0 - t)%N))
              = geo_sum b 0%N) by reflexivity.
    goalNeq2_eq P0.
  - pose proof (Nsum_succ 1%N n (fun t => ((b - 1)%N * N.pow b (N.succ n - t)%N))) as S1.
    assert (E1 : Nsum 1%N (N.succ n) (fun t => ((b - 1)%N * N.pow b (N.succ n - t)%N))
              = (Nsum 1%N n (fun t => ((b - 1)%N * N.pow b (N.succ n - t)%N))
                + (b - 1)%N * 1%N)%N).
    { hypNeq2 S1 E1r. rewrite E1r.
      assert (Hz : (N.succ n - (1 + n))%N = 0%N) by lia.
      cbn beta. rewrite Hz, N.pow_0_r. reflexivity. }
    pose proof (Nsum_add_lo 1%N n (fun t => ((b - 1)%N * N.pow b (N.succ n - t)%N))) as H2.
    hypNeq2 H2 E2.
    assert (Hpt : forall k : N, NltS k n ->
      ((b - 1)%N * N.pow b (N.succ n - (1 + k)))%N
   = (b * ((b - 1)%N * N.pow b (n - (1 + k))%N))%N).
    { intros k Hk. hypNlt2 Hk Pk.
      assert (Hexp : (N.succ n - (1 + k))%N = N.succ ((n - (1 + k))%N)) by lia.
      rewrite Hexp, (N.pow_succ_r b (n - (1 + k)) (N.le_0_l (n - (1 + k)))). nia. }
    pose proof (Nsum_ext n 0%N (fun k => ((b - 1)%N * N.pow b (N.succ n - (1 + k))%N))
                            (fun k => (b * ((b - 1)%N * N.pow b (n - (1 + k))%N))%N)
      Hpt) as H3. hypNeq2 H3 E3.
    assert (E4 : Nsum 0%N n (fun k => (b * ((b - 1)%N * N.pow b (n - (1 + k))%N))%N)
              = (b * Nsum 0%N n (fun k => ((b - 1)%N * N.pow b (n - (1 + k))%N)))%N).
    { pose proof (Nsum_mul_l b n 0%N (fun k => ((b - 1)%N * N.pow b (n - (1 + k))%N))) as Hm.
      hypNeq2 Hm Em. symmetry. exact Em. }
    pose proof (Nsum_add_lo 1%N n (fun t => ((b - 1)%N * N.pow b (n - t)%N))) as H5.
    hypNeq2 H5 E5.
    hypNeq2 IH Ei.
    pose proof (Nsum_succ 0%N n (fun j => ((b - 1)%N * N.pow b j))) as H6. hypNeq2 H6 E6.
    assert (Hidx : ((fun j => ((b - 1)%N * N.pow b j)) (0 + n))%N
                = ((b - 1)%N * N.pow b n)%N) by reflexivity.
    cbn beta in E6. rewrite N.add_0_l in E6.
    pose proof (geo_sum_pow b n Hb) as Hg. hypNeq2 Hg Eg.
    assert (P : Nsum 1%N (N.succ n) (fun t => ((b - 1)%N * N.pow b (N.succ n - t)%N))
             = geo_sum b (N.succ n)).
    { rewrite E1, E2, E3, E4, <- E5, Ei.
      pose proof (geo_sum_pow b (N.succ n) Hb) as Hgs. hypNeq2 Hgs Egs.
      rewrite (N.pow_succ_r b n (N.le_0_l n)) in Egs.
      nia. }
    goalNeq2_eq P.
Defined.

Lemma sum2_le : forall (b d : N), NleS 2 b ->
  NleS (Nsum 1%N (N.pred d) (fun t => (2 * ((b - 1)%N) * N.pow b ((d - 1 - t)%N))))
       ((2 * N.pow b (N.pred d))%N).
Proof.
  intros b d Hb. hypNle2 Hb Pb.
  induction d as [| n IHd] using N.peano_rect.
  - assert (Hz : Nsum 1%N 0%N (fun t => (2 * ((b - 1)%N) * N.pow b ((0 - 1 - t)%N))) = 0%N)
      by reflexivity.
    assert (Hz3 : N.pred 0%N = 0%N) by reflexivity.
    assert (Hz2 : N.pow b 0%N = 1%N) by reflexivity.
    rewrite Hz3, Hz2, Hz. goalNle2.
  - assert (Hpd : (N.pred (N.succ n))%N = n) by (apply N.pred_succ).
    assert (Hs1 : (N.succ n - 1)%N = n) by lia.
    rewrite Hpd, Hs1.
    assert (Ebody : Nsum 1%N n (fun t => (2 * ((b - 1)%N) * N.pow b (n - t)%N))
              = Nsum 1%N n (fun k => 2 * ((b - 1)%N * N.pow b (n - k)%N))).
    { pose proof (Nsum_ext n 1%N
        (fun t => (2 * ((b - 1)%N) * N.pow b (n - t)%N))
        (fun k => 2 * ((b - 1)%N * N.pow b (n - k)%N))) as Hx.
      assert (Hpt : forall k : N, NltS k n ->
        (2 * ((b - 1)%N) * N.pow b (n - (1 + k))%N)
        = (2 * ((b - 1)%N * N.pow b (n - (1 + k))%N))).
      { intros k0 Hk0. rewrite <- N.mul_assoc. reflexivity. }
      hypNeq2 (Hx Hpt) Ex. exact Ex. }
    assert (Eml : Nsum 1%N n (fun k => 2 * ((b - 1)%N * N.pow b (n - k)%N))
               = (2 * Nsum 1%N n (fun t => ((b - 1)%N * N.pow b (n - t)%N)))%N).
    { pose proof (Nsum_mul_l 2%N n 1%N (fun t => ((b - 1)%N * N.pow b (n - t)%N))) as Hm.
      hypNeq2 Hm Em. symmetry. exact Em. }
    rewrite Ebody, Eml.
    pose proof (pow_rev_geo b n Hb) as Hg. hypNeq2 Hg Eg. rewrite Eg.
    pose proof (geo_sum_le_pow b n Hb) as Hl. hypNle2 Hl Hl2.
    goalNle2.
Defined.

(* -- *)
(* 5. Owner, Offset, and the Champernowne Stream                             *)
(* -- *)

Definition cn_owner_aux (b p fuel : N) : N :=
  N.peano_rect (fun _ => N) 1%N
    (fun f acc => if N.ltb p (cn_total b f) then acc else N.succ f)
    fuel.

Definition cn_owner (b p : N) : N := cn_owner_aux b p (N.succ p).

Definition cn_offset (b p : N) : N := (p - cn_total b (N.pred (cn_owner b p)))%N.

Definition cn_digit_left (b n t : N) : N :=
  N.modulo (n / N.pow b ((cn_len b n - 1 - t)%N)) b.

Definition cn_stream (b p : N) : N := cn_digit_left b (cn_owner b p) (cn_offset b p).

Definition rep_cnt (b n a : N) : N :=
  Nsum 0%N (cn_len b n) (fun t => if N.eqb (cn_digit_left b n t) a then 1%N else 0%N).

Definition cn_cnt_le (b m a : N) : N :=
  Nsum 0%N m (fun k => rep_cnt b (N.succ k) a).

Definition digit_count (digits : N -> N) (T a : N) : N :=
  Nsum 0%N T (fun p => if N.eqb (digits p) a then 1%N else 0%N).

Lemma cn_owner_aux_spec : forall (fuel b p m : N),
  NleS 2 b -> NltS p (cn_total b m) ->
  (forall k : N, NleS 1 k -> NltS k m -> NleS (cn_total b k) p) ->
  NleS m fuel ->
  NeqS (cn_owner_aux b p fuel) m.
Proof.
  intros fuel b p m.
  induction fuel as [| k IH] using N.peano_rect; intros Hb Hgt Hmin Hle.
  - exfalso. hypNle2 Hle Hle2.
    assert (Hm0 : m = 0%N) by lia.
    rewrite Hm0 in Hgt.
    assert (Hz : cn_total b 0%N = 0%N) by reflexivity.
    rewrite Hz in Hgt. hypNlt2 Hgt Pgt. lia.
  - hypNle2 Hb Pb. hypNlt2 Hgt Pgt. hypNle2 Hle Ple.
    assert (Hred : cn_owner_aux b p (N.succ k)
                 = if N.ltb p (cn_total b k) then cn_owner_aux b p k else N.succ k)
      by (unfold cn_owner_aux; rewrite N.peano_rect_succ; reflexivity).
    destruct (N.leb m k) eqn:Emk.
    + apply N.leb_le in Emk.
      assert (Hmono : NleS (cn_total b m) (cn_total b k)) by (apply cn_total_mono; goalNle2).
      hypNle2a Hmono.
      assert (Hgtk : NltS p (cn_total b k)) by goalNlt2.
      assert (Hmk : NleS m k) by goalNle2.
      pose proof (IH Hb Hgt Hmin Hmk) as Hsp. hypNeq2 Hsp Hsp2.
      destruct (N.ltb p (cn_total b k)) eqn:Ebr.
      * assert (P : cn_owner_aux b p (N.succ k) = m).
        { rewrite Hred, Hsp2. reflexivity. }
        goalNeq2_eq P.
      * exfalso. apply (proj1 (N.ltb_ge p (cn_total b k))) in Ebr. lia.
    + apply N.leb_gt in Emk.
      assert (Ees : m = N.succ k) by lia.
      destruct (N.ltb p (cn_total b k)) eqn:Ebr.
      * exfalso.
        destruct k as [| k'].
        -- assert (Hz : cn_total b 0%N = 0%N) by reflexivity.
           rewrite Hz in Ebr.
           pose proof (proj1 (N.ltb_lt p 0%N) Ebr) as Hlt2. lia.
        -- assert (H1k : NleS 1%N (N.pos k')) by goalNle2.
           assert (Hks : NltS (N.pos k') m).
           { rewrite Ees. goalNlt2. }
           pose proof (Hmin (N.pos k') H1k Hks) as Hmn. hypNle2 Hmn Hmn2.
           pose proof (proj1 (N.ltb_lt p (cn_total b (N.pos k'))) Ebr) as Hlt2. lia.
      * assert (P : cn_owner_aux b p (N.succ k) = m).
        { rewrite Hred, Ees. reflexivity. }
        goalNeq2_eq P.
Defined.

Lemma cn_owner_aux_props : forall (fuel b p : N), NleS 2 b -> NltS p (cn_total b fuel) ->
  prod (NleS 1%N (cn_owner_aux b p fuel))
       (prod (NltS p (cn_total b (cn_owner_aux b p fuel)))
             (forall k : N, NleS 1 k -> NltS k (cn_owner_aux b p fuel)
                -> NleS (cn_total b k) p)).
Proof.
  intros fuel b p.
  induction fuel as [| k IH] using N.peano_rect; intros Hb Hgt.
  - exfalso. hypNlt2 Hgt Pgt.
    assert (Hz : cn_total b 0%N = 0%N) by reflexivity.
    rewrite Hz in Pgt. lia.
  - hypNle2 Hb Pb. hypNlt2 Hgt Pgt.
    assert (Hred : cn_owner_aux b p (N.succ k)
                 = if N.ltb p (cn_total b k) then cn_owner_aux b p k else N.succ k)
      by (unfold cn_owner_aux; rewrite N.peano_rect_succ; reflexivity).
    destruct (N.ltb p (cn_total b k)) eqn:Ebr.
    + assert (Hgtk : NltS p (cn_total b k)).
      { pose proof (proj1 (N.ltb_lt p (cn_total b k)) Ebr) as Hlt2. goalNlt2. }
      pose proof (IH Hb Hgtk) as Hp. destruct Hp as [H1 [H2 H3]].
      rewrite Hred. exact (pair H1 (pair H2 H3)).
    + apply (proj1 (N.ltb_ge p (cn_total b k))) in Ebr.
      rewrite Hred.
      assert (Hs : NeqS (cn_total b (N.succ k))
                ((cn_total b k + cn_len b (N.succ k))%N)) by apply cn_total_succ.
      hypNeq2 Hs Hs2.
      split; [goalNle2 |].
      split.
      * goalNlt2.
      * intros k' Hk1 Hk2. hypNle2 Hk1 P1. hypNlt2 Hk2 P2.
        assert (Hmono : NleS (cn_total b k') (cn_total b k))
          by (apply cn_total_mono; goalNle2).
        hypNle2 Hmono Hm2. goalNle2.
Defined.

Lemma cn_owner_props : forall (b p : N), NleS 2 b ->
  prod (NltS p (cn_total b (cn_owner b p)))
       (forall k : N, NleS 1 k -> NltS k (cn_owner b p) -> NleS (cn_total b k) p).
Proof.
  intros b p Hb.
  pose proof (cn_total_ge b (N.succ p)) as Hg.
  assert (Hadeq : NltS p (cn_total b (N.succ p))) by (hypNle2 Hg Hg2; goalNlt2).
  pose proof (cn_owner_aux_props (N.succ p) b p Hb Hadeq) as Hp.
  destruct Hp as [H1 [H2 H3]]. exact (pair H2 H3).
Defined.

Lemma cn_stream_owner_offset : forall (b m t : N), NleS 2 b ->
  NltS t (cn_len b (N.succ m)) ->
  NeqS (cn_stream b (cn_total b m + t)) (cn_digit_left b (N.succ m) t).
Proof.
  intros b m t Hb Ht. hypNle2 Hb Pb. hypNlt2 Ht Pt.
  unfold cn_stream.
  assert (Hgt : NltS (cn_total b m + t) (cn_total b (N.succ m))).
  { pose proof (cn_total_succ b m) as Hs. hypNeq2 Hs Es. rewrite Es. goalNlt2. }
  assert (Hmin : forall k : N, NleS 1 k -> NltS k (N.succ m) ->
    NleS (cn_total b k) (cn_total b m + t)).
  { intros k Hk1 Hk2. hypNle2 Hk1 P1. hypNlt2 Hk2 P2.
    assert (Hmono : NleS (cn_total b k) (cn_total b m)) by (apply cn_total_mono; goalNle2).
    hypNle2 Hmono Hm2. goalNle2. }
  pose proof (cn_total_ge b m) as Hg2. hypNle2 Hg2 Hg3.
  assert (Hfuel : NleS (N.succ m) (N.succ (cn_total b m + t))) by goalNle2.
  pose proof (cn_owner_aux_spec (N.succ (cn_total b m + t)) b (cn_total b m + t)
    (N.succ m) Hb Hgt Hmin Hfuel) as Hsp. hypNeq2 Hsp Eo.
  unfold cn_owner. rewrite Eo.
  assert (Hoff : cn_offset b (cn_total b m + t) = t).
  { unfold cn_offset, cn_owner. rewrite Eo, N.pred_succ. lia. }
  rewrite Hoff. unfold NeqS. rewrite N.eqb_refl. exact (booleq_refl true).
Defined.

Lemma cn_digit_left_lt : forall (b n t : N), NleS 2 b -> NltS (cn_digit_left b n t) b.
Proof.
  intros b n t Hb. hypNle2 Hb Pb.
  unfold cn_digit_left.
  assert (Hb0 : b <> 0%N) by lia.
  pose proof (N.mod_lt (n / N.pow b ((cn_len b n - 1 - t)%N)) b Hb0) as Hlt.
  goalNlt2.
Defined.

Lemma cn_stream_lt : forall (b p : N), NleS 2 b -> NltS (cn_stream b p) b.
Proof.
  intros b p Hb. unfold cn_stream. apply cn_digit_left_lt. exact Hb.
Defined.

Lemma digit_ind_sum : forall (x b : N), NltS x b ->
  NeqS (Nsum 0%N b (fun a => if N.eqb x a then 1%N else 0%N)) 1%N.
Proof.
  intros x b.
  induction b as [| n IH] using N.peano_rect; intros Hx.
  - exfalso. hypNlt2 Hx Px. lia.
  - hypNlt2 Hx Px.
    pose proof (Nsum_succ 0%N n (fun a => if N.eqb x a then 1%N else 0%N)) as S.
    hypNeq2 S Es.
    destruct (N.eq_dec x n) as [Ex | Ene].
    + rewrite Ex in Es. rewrite Ex.
      assert (Hz : Nsum 0%N n (fun a => if N.eqb n a then 1%N else 0%N) = 0%N).
      { assert (Hpt0 : forall x0 : N, NltS x0 n -> BoolEq (N.eqb n (0 + x0)) false).
        { intros x0 Hx0. rewrite N.add_0_l.
          destruct (N.eqb n x0) eqn:E; [| exact (booleq_refl false)].
          exfalso. apply N.eqb_eq in E. hypNlt2 Hx0 Px0. lia. }
        pose proof (Ncnt_zero 0%N n (fun a => N.eqb n a) Hpt0) as H0b.
        unfold Ncnt in H0b. cbn beta in H0b. hypNeq2 H0b Ez0. exact Ez0. }
      assert (P2 : Nsum 0%N (N.succ n) (fun a => if N.eqb n a then 1%N else 0%N) = 1%N).
      { rewrite Es, Hz. cbn. rewrite N.eqb_refl. reflexivity. }
      goalNeq2_eq P2.
    + assert (Hxn : (x < n)%N) by lia.
      assert (Hxnn : NltS x n) by goalNlt2.
      pose proof (IH Hxnn) as Hi. hypNeq2 Hi Ei.
      assert (Hb0 : N.eqb x n = false).
      { destruct (N.eqb x n) eqn:E; [| reflexivity].
        exfalso. apply N.eqb_eq in E. lia. }
      assert (P2 : Nsum 0%N (N.succ n) (fun a => if N.eqb x a then 1%N else 0%N) = 1%N).
      { rewrite Es, Ei. cbn beta. rewrite N.add_0_l, Hb0. reflexivity. }
      goalNeq2_eq P2.
Defined.

Lemma digit_count_sum : forall (digits : N -> N) (b T : N),
  (forall p : N, NltS p T -> NltS (digits p) b) ->
  NeqS (Nsum 0%N b (fun a => digit_count digits T a)) T.
Proof.
  intros digits b T Hd.
  pose proof (Nsum_swap T 0%N b 0%N
    (fun p a => if N.eqb (digits p) a then 1%N else 0%N)) as Hsw. hypNeq2 Hsw Esw.
  pose proof (Nsum_ext b 0%N (fun a => digit_count digits T a)
      (fun a => Nsum 0%N T (fun p => if N.eqb (digits p) a then 1%N else 0%N))
      (fun k _ => eq_refl)) as Hx. hypNeq2 Hx Ex.
  assert (Hpt : forall k : N, NltS k T ->
    (fun p => Nsum 0%N b (fun a => if N.eqb (digits p) a then 1%N else 0%N)) (0 + k)
 = ((fun _ => 1%N) (0 + k))).
  { intros k Hk.
    pose proof (Hd k Hk) as Hdb.
    pose proof (digit_ind_sum (digits (0 + k)) b Hdb) as Hdi. hypNeq2 Hdi Edi.
    rewrite Edi. reflexivity. }
  pose proof (Nsum_ext T 0%N
    (fun p => Nsum 0%N b (fun a => if N.eqb (digits p) a then 1%N else 0%N))
    (fun _ => 1%N) Hpt) as Hpt2. hypNeq2 Hpt2 Ept2.
  pose proof (Nsum_const 0%N T 1%N) as Hc. hypNeq2 Hc Ec.
  assert (Hm1 : (T * 1)%N = T) by (rewrite N.mul_1_r; reflexivity).
  rewrite Hm1 in Ec.
  assert (P : Nsum 0%N b (fun a => digit_count digits T a) = T).
  { rewrite Ex, <- Esw, Ept2, Ec. reflexivity. }
  goalNeq2_eq P.
Defined.

Lemma digit_count_bridge : forall (b m a : N), NleS 2 b ->
  NeqS (digit_count (cn_stream b) (cn_total b m) a) (cn_cnt_le b m a).
Proof.
  intros b m a Hb. hypNle2 Hb Pb.
  unfold digit_count, cn_cnt_le.
  induction m as [| n IH] using N.peano_rect.
  - assert (P0 : Nsum 0%N (cn_total b 0%N)
                   (fun p => if N.eqb (cn_stream b p) a then 1%N else 0%N)
             = Nsum 0%N 0%N (fun k => rep_cnt b (N.succ k) a)) by reflexivity.
    goalNeq2_eq P0.
  - pose proof (cn_total_succ b n) as Hs. hypNeq2 Hs Es.
    rewrite Es.
    pose proof (Nsum_split 0%N (cn_total b n) (cn_len b (N.succ n))
      (fun p => if N.eqb (cn_stream b p) a then 1%N else 0%N)) as Hsp.
    hypNeq2 Hsp Esp. rewrite Esp.
    rewrite N.add_0_l.
    hypNeq2 IH Ei.
    assert (Htail : Nsum (cn_total b n) (cn_len b (N.succ n))
      (fun p => if N.eqb (cn_stream b p) a then 1%N else 0%N)
    = rep_cnt b (N.succ n) a).
    { pose proof (Nsum_add_lo (cn_total b n) (cn_len b (N.succ n))
      (fun p => if N.eqb (cn_stream b p) a then 1%N else 0%N)) as Ha.
      hypNeq2 Ha Ea.
      assert (Hpt : forall k : N, NltS k (cn_len b (N.succ n)) ->
        ((fun p => if N.eqb (cn_stream b p) a then 1%N else 0%N) (cn_total b n + k))
     = ((fun t => if N.eqb (cn_digit_left b (N.succ n) t) a then 1%N else 0%N) k)).
      { intros k Hk.
        pose proof (cn_stream_owner_offset b n k Hb Hk) as Hso. hypNeq2 Hso Eso.
        rewrite Eso. reflexivity. }
      pose proof (Nsum_ext (cn_len b (N.succ n)) 0%N
        (fun k => (fun p => if N.eqb (cn_stream b p) a then 1%N else 0%N) (cn_total b n + k))
        (fun k => (fun t => if N.eqb (cn_digit_left b (N.succ n) t) a then 1%N else 0%N) k)
        Hpt) as Hx. hypNeq2 Hx Ex.
      exact (eq_trans Ea Ex). }
    rewrite Htail.
    pose proof (Nsum_succ 0%N n (fun k => rep_cnt b (N.succ k) a)) as Hr. hypNeq2 Hr Er.
    rewrite Er.
    assert (Hidx : (fun k => rep_cnt b (N.succ k) a) (0 + n) = rep_cnt b (N.succ n) a)
      by reflexivity.
    rewrite Hidx.
    assert (P : (Nsum 0%N (cn_total b n)
                   (fun p => if N.eqb (cn_stream b p) a then 1%N else 0%N)
              + rep_cnt b (N.succ n) a)%N
             = (Nsum 0%N n (fun k => rep_cnt b (N.succ k) a)
              + rep_cnt b (N.succ n) a)%N).
    { rewrite Ei. reflexivity. }
    goalNeq2_eq P.
Defined.

Lemma digit_count_mono : forall (digits : N -> N) (T T' a : N),
  NleS T T' -> NleS (digit_count digits T a) (digit_count digits T' a).
Proof.
  intros digits T T' a H. hypNle2 H Hle.
  assert (Hsplit : T' = (T + (T' - T))%N) by lia.
  rewrite Hsplit.
  unfold digit_count.
  pose proof (Nsum_split 0%N T (T' - T)
    (fun p => if N.eqb (digits p) a then 1%N else 0%N)) as Hs. hypNeq2 Hs Es.
  rewrite Es. goalNle2.
Defined.

(* -- *)
(* 6. Band Counting inside Base-b Digit Positions                            *)
(* -- *)

Definition nmin (x y : N) : N := if N.leb x y then x else y.

Lemma nmin_eq_left : forall x y : N, NleS x y -> nmin x y = x.
Proof.
  intros x y H. hypNle2 H Hle.
  unfold nmin. rewrite (proj2 (N.leb_le x y) Hle). reflexivity.
Defined.

Lemma nmin_eq_right : forall x y : N, NleS y x -> nmin x y = y.
Proof.
  intros x y H. hypNle2 H Hle.
  unfold nmin.
  destruct (x <=? y) eqn:Exy.
  - pose proof (proj1 (N.leb_le x y) Exy). lia.
  - reflexivity.
Defined.

Definition band_clamp (len c' a : N) : N :=
  (nmin len ((a + 1) * c') - nmin len (a * c'))%N.

Lemma band_clamp_succ : forall (len c' a : N),
  NeqS (band_clamp (N.succ len) c' a)
       ((band_clamp len c' a
        + (if N.leb (a * c') len then if N.ltb len ((a + 1) * c') then 1%N else 0%N else 0%N))%N).
Proof.
  intros len c' a.
  destruct (N.leb (a * c') len) eqn:I1.
  - apply N.leb_le in I1.
    destruct (N.ltb len ((a + 1) * c')) eqn:I4.
    + apply N.ltb_lt in I4.
      unfold band_clamp.
      assert (Hv1 : nmin (N.succ len) ((a + 1) * c') = (N.succ len)%N)
        by (apply nmin_eq_left; goalNle2).
      assert (Hv2 : nmin (N.succ len) (a * c') = (a * c')%N)
        by (apply nmin_eq_right; goalNle2).
      assert (Hv3 : nmin len ((a + 1) * c') = len) by (apply nmin_eq_left; goalNle2).
      assert (Hv4 : nmin len (a * c') = (a * c')%N) by (apply nmin_eq_right; goalNle2).
      rewrite Hv1, Hv2, Hv3, Hv4. goalNeq2lia.
    + apply N.ltb_ge in I4.
      unfold band_clamp.
      assert (Hv1 : nmin (N.succ len) ((a + 1) * c') = ((a + 1) * c')%N)
        by (apply nmin_eq_right; goalNle2).
      assert (Hv2 : nmin (N.succ len) (a * c') = (a * c')%N)
        by (apply nmin_eq_right; goalNle2).
      assert (Hv3 : nmin len ((a + 1) * c') = ((a + 1) * c')%N)
        by (apply nmin_eq_right; goalNle2).
      assert (Hv4 : nmin len (a * c') = (a * c')%N)
        by (apply nmin_eq_right; goalNle2).
      rewrite Hv1, Hv2, Hv3, Hv4. goalNeq2lia.
  - apply N.leb_gt in I1.
    destruct (N.ltb len ((a + 1) * c')) eqn:I4.
    + apply N.ltb_lt in I4.
      unfold band_clamp.
      assert (Hv1 : nmin (N.succ len) ((a + 1) * c') = (N.succ len)%N)
        by (apply nmin_eq_left; goalNle2).
      assert (Hv2 : nmin (N.succ len) (a * c') = (N.succ len)%N)
        by (apply nmin_eq_left; goalNle2).
      assert (Hv3 : nmin len ((a + 1) * c') = len) by (apply nmin_eq_left; goalNle2).
      assert (Hv4 : nmin len (a * c') = len) by (apply nmin_eq_left; goalNle2).
      rewrite Hv1, Hv2, Hv3, Hv4. goalNeq2lia.
    + apply N.ltb_ge in I4.
      unfold band_clamp.
      assert (Hv1 : nmin (N.succ len) ((a + 1) * c') = ((a + 1) * c')%N)
        by (apply nmin_eq_right; goalNle2).
      assert (Hv2 : nmin (N.succ len) (a * c') = (N.succ len)%N)
        by (apply nmin_eq_left; goalNle2).
      assert (Hv3 : nmin len ((a + 1) * c') = ((a + 1) * c')%N)
        by (apply nmin_eq_right; goalNle2).
      assert (Hv4 : nmin len (a * c') = len) by (apply nmin_eq_left; goalNle2).
      rewrite Hv1, Hv2, Hv3, Hv4. goalNeq2lia.
Defined.

Lemma band_point : forall (b c' q a k : N), NleS 2 b -> NleS 1 c' -> NltS a b ->
  NltS k (b * c') ->
  BoolEq (N.eqb (N.modulo ((q * (b * c') + k) / c') b) a)
         (andb (N.leb (a * c') k) (N.ltb k ((a + 1) * c'))).
Proof.
  intros b c' q a k Hb Hc'1 Hab Hk.
  hypNle2 Hb Pb. hypNle2 Hc'1 Pc1. hypNlt2 Hab Pab. hypNlt2 Hk Pk.
  assert (Hb0 : b <> 0%N) by lia.
  assert (Hc0 : c' <> 0%N) by lia.
  assert (Hassoc : (((q * b) * c' + k)%N = (q * (b * c') + k)%N))
    by (rewrite N.mul_assoc; reflexivity).
  assert (Hdiv : ((q * (b * c') + k) / c')%N = (q * b + k / c')%N).
  { rewrite (N.mul_assoc q b c').
    rewrite (N.div_add_l (q * b) c' k Hc0). reflexivity. }
  rewrite Hdiv.
  assert (Hwlt : (k / c' < b)%N).
  { apply (N.div_lt_upper_bound k c' b Hc0).
    rewrite N.mul_comm. exact Pk. }
  rewrite (N.add_comm (q * b) (k / c')).
  rewrite (N.mod_add (k / c') q b Hb0).
  rewrite (N.mod_small (k / c') b Hwlt).
  destruct (N.leb (a * c') k) eqn:EA; destruct (N.ltb k ((a + 1) * c')) eqn:EB; cbn.
  - destruct (N.eqb (k / c') a) eqn:E1.
    + exact (booleq_refl true).
    + exfalso.
      apply N.eqb_neq in E1.
      assert (Hge : (a <= k / c')%N).
      { apply (N.div_le_lower_bound k c' a Hc0).
        rewrite N.mul_comm. apply N.leb_le in EA. exact EA. }
      assert (Hle2 : (k / c' <= a)%N).
      { assert (Hlt2 : (k / c' < (a + 1))%N).
        { apply (N.div_lt_upper_bound k c' (a + 1) Hc0).
          rewrite (N.mul_comm c' (a + 1)). apply N.ltb_lt in EB. exact EB. }
        lia. }
      lia.
  - destruct (N.eqb (k / c') a) eqn:E1.
    + exfalso.
      pose proof (N.div_mod k c' Hc0) as Hdm.
      pose proof (N.mod_lt k c' Hc0) as Hml.
      apply N.eqb_eq in E1. rewrite E1 in Hdm.
      apply N.ltb_ge in EB. lia.
    + exact (booleq_refl false).
  - destruct (N.eqb (k / c') a) eqn:E1.
    + exfalso.
      pose proof (N.mul_div_le k c' Hc0) as Hmd.
      apply N.eqb_eq in E1. rewrite E1 in Hmd.
      apply N.leb_gt in EA. lia.
    + exact (booleq_refl false).
  - destruct (N.eqb (k / c') a) eqn:E1.
    + exfalso.
      pose proof (N.mul_div_le k c' Hc0) as Hmd.
      apply N.eqb_eq in E1. rewrite E1 in Hmd.
      apply N.leb_gt in EA. lia.
    + exact (booleq_refl false).
Defined.

Lemma Ncnt_split : forall (lo m1 m2 : N) (P : N -> bool),
  NeqS (Ncnt lo (m1 + m2) P) ((Ncnt lo m1 P + Ncnt (lo + m1) m2 P)%N).
Proof.
  intros lo m1 m2 P. unfold Ncnt.
  pose proof (Nsum_split lo m1 m2 (fun x => if P x then 1%N else 0%N)) as Hs.
  hypNeq2 Hs Es. goalNeq2_eq Es.
Defined.

Lemma band_aux : forall (b c' q a len : N), NleS 2 b -> NleS 1 c' -> NltS a b ->
  NleS len (b * c') ->
  NeqS (Ncnt (q * (b * c')) len (fun n => N.eqb (N.modulo (n / c') b) a))
       (band_clamp len c' a).
Proof.
  intros b c' q a len Hb Hc'1 Hab. hypNle2 Hb Pb. hypNle2 Hc'1 Pc1. hypNlt2 Hab Pab.
  induction len as [| n IH] using N.peano_rect; intros Hlen.
  - assert (Hz : Ncnt (q * (b * c')) 0%N (fun n => N.eqb (N.modulo (n / c') b) a) = 0%N)
      by reflexivity.
    rewrite Hz. unfold band_clamp.
    assert (Hv1 : nmin 0%N ((a + 1) * c') = 0%N).
    { unfold nmin. destruct (N.leb 0 ((a + 1) * c')) eqn:Exy.
      - reflexivity.
      - exfalso. apply N.leb_gt in Exy. lia. }
    assert (Hv2 : nmin 0%N (a * c') = 0%N).
    { unfold nmin. destruct (N.leb 0 (a * c')) eqn:Exy.
      - reflexivity.
      - exfalso. apply N.leb_gt in Exy. lia. }
    rewrite Hv1, Hv2.
    assert (Pz : 0%N = (0 - 0)%N) by reflexivity.
    goalNeq2_eq Pz.
  - hypNle2 Hlen Hlen2.
    pose proof (Nsum_succ (q * (b * c')) n
      (fun x => if N.eqb (N.modulo (x / c') b) a then 1%N else 0%N)) as Hs.
    unfold Ncnt.
    hypNeq2 Hs Es. rewrite Es. cbn beta.
    assert (Hbpk : NltS n (b * c')) by goalNlt2.
    pose proof (band_point b c' q a n Hb Hc'1 Hab Hbpk) as Hbp.
    pose proof (band_clamp_succ n c' a) as Hbc. hypNeq2 Hbc Ebc. rewrite Ebc.
    assert (Hbq : N.eqb (N.modulo ((q * (b * c') + n) / c') b) a
                = andb (N.leb (a * c') n) (N.ltb n ((a + 1) * c')))
      by (destruct Hbp; reflexivity).
    destruct (N.leb (a * c') n) eqn:EA2; destruct (N.ltb n ((a + 1) * c')) eqn:EB2; cbn; rewrite Hbq; cbn.
    + assert (Hlenn : NleS n (b * c')) by goalNle2.
      hypNeq2 (IH Hlenn) Ei. unfold Ncnt in Ei.
      assert (P : (Nsum (q * (b * c')) n
                     (fun x => if N.eqb (N.modulo (x / c') b) a then 1%N else 0%N) + 1%N)%N
               = (band_clamp n c' a + 1%N)%N) by lia.
      goalNeq2_eq P.
    + assert (Hlenn : NleS n (b * c')) by goalNle2.
      hypNeq2 (IH Hlenn) Ei. unfold Ncnt in Ei.
      assert (P : (Nsum (q * (b * c')) n
                     (fun x => if N.eqb (N.modulo (x / c') b) a then 1%N else 0%N) + 0%N)%N
               = (band_clamp n c' a + 0%N)%N) by lia.
      goalNeq2_eq P.
    + assert (Hlenn : NleS n (b * c')) by goalNle2.
      hypNeq2 (IH Hlenn) Ei. unfold Ncnt in Ei.
      assert (P : (Nsum (q * (b * c')) n
                     (fun x => if N.eqb (N.modulo (x / c') b) a then 1%N else 0%N) + 0%N)%N
               = (band_clamp n c' a + 0%N)%N) by lia.
      goalNeq2_eq P.
    + assert (Hlenn : NleS n (b * c')) by goalNle2.
      hypNeq2 (IH Hlenn) Ei. unfold Ncnt in Ei.
      assert (P : (Nsum (q * (b * c')) n
                     (fun x => if N.eqb (N.modulo (x / c') b) a then 1%N else 0%N) + 0%N)%N
               = (band_clamp n c' a + 0%N)%N) by lia.
      goalNeq2_eq P.
Defined.

Lemma band_full : forall (b c' q a : N), NleS 2 b -> NleS 1 c' -> NltS a b ->
  NeqS (Ncnt (q * (b * c')) (b * c') (fun n => N.eqb (N.modulo (n / c') b) a)) c'.
Proof.
  intros b c' q a Hb Hc'1 Hab. hypNle2 Hb Pb. hypNle2 Hc'1 Pc1. hypNlt2 Hab Pab.
  assert (Hle0 : NleS (b * c') (b * c')) by apply NleS_refl.
  pose proof (band_aux b c' q a (b * c') Hb Hc'1 Hab Hle0) as Hx. hypNeq2 Hx Ex.
  assert (Hfc : band_clamp (b * c') c' a = c').
  { unfold band_clamp.
    assert (H1p : ((a + 1) * c' <= b * c')%N)
      by (apply N.mul_le_mono_nonneg_r; [apply N.le_0_l | lia]).
    assert (Hc1 : NleS ((a + 1) * c') (b * c')) by goalNle2.
    assert (Hc2 : NleS (a * c') (b * c')) by goalNle2.
    rewrite (nmin_eq_right (b * c') ((a + 1) * c') Hc1).
    rewrite (nmin_eq_right (b * c') (a * c') Hc2).
    assert (Hd : (((a + 1) * c' - a * c')%N = c')) by nia.
    rewrite Hd. reflexivity. }
  rewrite Ex, Hfc.
  assert (P : c'%N = c'%N) by reflexivity.
  goalNeq2_eq P.
Defined.

Lemma Ncnt_blocks : forall (c Q0 Q : N) (P : N -> bool),
  NeqS (Ncnt (Q0 * c) (Q * c) P) (Nsum 0%N Q (fun i => Ncnt ((Q0 + i) * c) c P)).
Proof.
  intros c Q0 Q P.
  induction Q as [| n IH] using N.peano_rect.
  - assert (P0 : Ncnt (Q0 * c) (0 * c) P
              = Nsum 0%N 0%N (fun i => Ncnt ((Q0 + i) * c) c P)) by reflexivity.
    goalNeq2_eq P0.
  - pose proof (Nsum_succ 0%N n (fun i => Ncnt ((Q0 + i) * c) c P)) as Hs.
    hypNeq2 Hs Es. rewrite Es.
    hypNeq2 IH Ei.
    assert (Hlen : (N.succ n * c)%N = (n * c + c)%N) by (rewrite N.mul_succ_l; lia).
    pose proof (Ncnt_split (Q0 * c) (n * c) c P) as Hx. hypNeq2 Hx Ex.
    assert (Hlo : ((Q0 * c) + n * c)%N = ((Q0 + n) * c)%N)
      by (rewrite N.mul_add_distr_r; reflexivity).
    rewrite Hlen, Ex, Hlo.
    assert (Ht : (fun i => Ncnt ((Q0 + i) * c) c P) (0 + n) = Ncnt ((Q0 + n) * c) c P)
      by reflexivity.
    rewrite Ht.
    assert (Pq : (Ncnt (Q0 * c) (n * c) P + Ncnt ((Q0 + n) * c) c P)%N
             = (Nsum 0%N n (fun i => Ncnt ((Q0 + i) * c) c P)
              + Ncnt ((Q0 + n) * c) c P)%N).
    { rewrite Ei. reflexivity. }
    goalNeq2_eq Pq.
Defined.

Lemma Nmul_le_split : forall (b x u v : N), NleS 2 b -> NleS x u -> NleS x v ->
  NleS (b * x) ((u + (b - 1) * v)%N).
Proof.
  intros b x u v Hb Hxu Hxv. hypNle2 Hb Pb. hypNle2 Hxu P1. hypNle2 Hxv P2.
  assert (Hbp : (0 <= b - 1)%N) by lia.
  destruct (NleS_dec u v) as [Huv | Hvu].
  - hypNle2 Huv Huv2.
    assert (Hm : (b * x <= b * u)%N)
      by (apply N.mul_le_mono_nonneg_l; [apply N.le_0_l | exact P1]).
    assert (Hbu : (b * u <= (u + (b - 1) * u))%N).
    { assert (Hbsucc : b = N.succ (b - 1)%N) by lia.
      rewrite Hbsucc, N.mul_succ_l. nia. }
    assert (Hmv : ((b - 1) * u <= (b - 1) * v)%N)
      by (apply N.mul_le_mono_nonneg_l; [lia | exact Huv2]).
    goalNle2.
  - apply NltS_leS in Hvu. hypNle2 Hvu Hvu2.
    assert (Hm : (b * x <= b * v)%N)
      by (apply N.mul_le_mono_nonneg_l; [apply N.le_0_l | exact P2]).
    assert (Hbv : (b * v <= (v + (b - 1) * v))%N).
    { assert (Hbsucc : b = N.succ (b - 1)%N) by lia.
      rewrite Hbsucc, N.mul_succ_l. nia. }
    goalNle2.
Defined.

Lemma band_clamped : forall (b c' lo len a : N), NleS 2 b -> NleS 1 c' -> NltS a b ->
  NleS (b * Ncnt lo len (fun n => N.eqb (N.modulo (n / c') b) a))
       ((len + 2 * ((b - 1) * c'))%N).
Proof.
  intros b c' lo len a Hb Hc'1 Hab.
  hypNle2 Hb Pb. hypNle2 Hc'1 Pc1. hypNlt2 Hab Pab.
  assert (Hb0 : b <> 0%N) by lia.
  assert (Hcz : ((b * c') <> 0)%N) by lia.
  pose proof (N.div_mod lo (b * c') Hcz) as Hdm.
  remember (lo / (b * c')) as q1 eqn:Eq1.
  remember (lo mod (b * c')) as rho eqn:Eq2.
  pose proof (N.mod_lt lo (b * c') Hcz) as Hmr.
  assert (Hrho : (rho < b * c')%N) by (rewrite <- Eq2 in Hmr; exact Hmr).
  assert (Hlo_eq : lo = (q1 * (b * c') + rho)%N) by lia.
  destruct (N.leb len ((b * c') - rho)) eqn:Ecase.
  - apply N.leb_le in Ecase.
    assert (Hcnt1 : NleS (Ncnt lo len (fun n => N.eqb (N.modulo (n / c') b) a)) len)
      by (apply Ncnt_len_bound).
    assert (Hcnt2 : NleS (Ncnt lo len (fun n => N.eqb (N.modulo (n / c') b) a)) c').
    { assert (Hs1 : NleS (q1 * (b * c')) lo) by goalNle2.
      assert (Hs2 : NleS (lo + len) (q1 * (b * c') + b * c')) by goalNle2.
      pose proof (Ncnt_subint_mono (q1 * (b * c')) (b * c') lo len
        (fun n => N.eqb (N.modulo (n / c') b) a) Hs1 Hs2) as Hx.
      pose proof (band_full b c' q1 a Hb Hc'1 Hab) as Hf. hypNeq2 Hf Hf2.
      rewrite Hf2 in Hx. exact Hx. }
    assert (Hfin : NleS (b * Ncnt lo len (fun n => N.eqb (N.modulo (n / c') b) a))
                          ((len + (b - 1) * c')%N))
      by (apply (Nmul_le_split b (Ncnt lo len (fun n => N.eqb (N.modulo (n / c') b) a)) len c');
          [exact Hb | exact Hcnt1 | exact Hcnt2]).
    hypNle2 Hfin Hfin2.
    goalNle2.
  - apply N.leb_gt in Ecase.
    assert (HlenRH : len = ((b * c') - rho + (len - ((b * c') - rho)))%N) by lia.
    rewrite HlenRH.
    pose proof (Ncnt_split lo ((b * c') - rho) (len - ((b * c') - rho))
      (fun n => N.eqb (N.modulo (n / c') b) a)) as Hs1. hypNeq2 Hs1 Es1. rewrite Es1.
    remember (len - ((b * c') - rho)) as R eqn:EqR.
    pose proof (N.div_mod R (b * c') Hcz) as HdmR.
    remember (R / (b * c')) as q2 eqn:Eq3.
    remember (R mod (b * c')) as tl eqn:Eq4.
    pose proof (N.mod_lt R (b * c') Hcz) as Hmr2.
    assert (Htl : (tl < b * c')%N) by (rewrite <- Eq4 in Hmr2; exact Hmr2).
    assert (HR : R = (q2 * (b * c') + tl)%N) by lia.
    rewrite HR.
    pose proof (Ncnt_split (lo + ((b * c') - rho)) (q2 * (b * c')) tl
      (fun n => N.eqb (N.modulo (n / c') b) a)) as Hs2. hypNeq2 Hs2 Es2. rewrite Es2.
    assert (Hhead_end : (lo + ((b * c') - rho))%N = ((q1 + 1) * (b * c'))%N) by lia.
    rewrite Hhead_end.
    assert (Htail_start : ((q1 + 1) * (b * c') + q2 * (b * c'))%N
                       = ((q1 + 1 + q2) * (b * c'))%N)
      by (rewrite <- N.mul_add_distr_r; reflexivity).
    rewrite Htail_start.
    assert (Hint : Ncnt ((q1 + 1) * (b * c')) (q2 * (b * c'))
                     (fun n => N.eqb (N.modulo (n / c') b) a) = (q2 * c')%N).
    { pose proof (Ncnt_blocks (b * c') (q1 + 1) q2
        (fun n => N.eqb (N.modulo (n / c') b) a)) as Hb1. hypNeq2 Hb1 Eb1. rewrite Eb1.
      assert (Hpt : forall i : N, NltS i q2 ->
        Ncnt (((q1 + 1) + i) * (b * c')) (b * c')
          (fun n => N.eqb (N.modulo (n / c') b) a) = c').
      { intros i Hi. hypNlt2 Hi Pi.
        pose proof (band_full b c' ((q1 + 1) + i) a Hb Hc'1 Hab) as Hf.
        hypNeq2 Hf Ef. exact Ef. }
      pose proof (Nsum_ext q2 0%N
        (fun i => Ncnt (((q1 + 1) + i) * (b * c')) (b * c')
                    (fun n => N.eqb (N.modulo (n / c') b) a))
        (fun _ => c') Hpt) as Hx1. hypNeq2 Hx1 Ex1. rewrite Ex1.
      pose proof (Nsum_const 0%N q2 c') as Hx2. hypNeq2 Hx2 Ex2. rewrite Ex2.
      reflexivity. }
    rewrite Hint.
    assert (Hhlen : NleS (Ncnt lo ((b * c') - rho)
                            (fun n => N.eqb (N.modulo (n / c') b) a))
                           ((b * c') - rho)%N)
      by (apply Ncnt_len_bound).
    assert (Hhblk : NleS (Ncnt lo ((b * c') - rho)
                            (fun n => N.eqb (N.modulo (n / c') b) a)) c').
    { assert (Hs1b : NleS (q1 * (b * c')) lo) by goalNle2.
      assert (Hs2b : NleS (lo + ((b * c') - rho)) (q1 * (b * c') + b * c')) by goalNle2.
      pose proof (Ncnt_subint_mono (q1 * (b * c')) (b * c') lo ((b * c') - rho)
        (fun n => N.eqb (N.modulo (n / c') b) a) Hs1b Hs2b) as Hx.
      pose proof (band_full b c' q1 a Hb Hc'1 Hab) as Hf. hypNeq2 Hf Hf2.
      rewrite Hf2 in Hx. exact Hx. }
    assert (Htlen : NleS (Ncnt ((q1 + 1 + q2) * (b * c')) tl
                            (fun n => N.eqb (N.modulo (n / c') b) a)) tl)
      by (apply Ncnt_len_bound).
    assert (Htblk : NleS (Ncnt ((q1 + 1 + q2) * (b * c')) tl
                            (fun n => N.eqb (N.modulo (n / c') b) a)) c').
    { assert (Hs2c : NleS (((q1 + 1 + q2) * (b * c')) + tl)
                           (((q1 + 1 + q2) * (b * c')) + (b * c'))) by goalNle2.
      pose proof (Ncnt_subint_mono ((q1 + 1 + q2) * (b * c')) (b * c')
        ((q1 + 1 + q2) * (b * c')) tl
        (fun n => N.eqb (N.modulo (n / c') b) a) (NleS_refl ((q1 + 1 + q2) * (b * c'))) Hs2c) as Hx.
      pose proof (band_full b c' (q1 + 1 + q2) a Hb Hc'1 Hab) as Hf.
      hypNeq2 Hf Hf2. rewrite Hf2 in Hx. exact Hx. }
    assert (Hfin_h : NleS (b * Ncnt lo ((b * c') - rho)
                              (fun n => N.eqb (N.modulo (n / c') b) a))
                                 (((b * c') - rho + (b - 1) * c')%N))
      by (apply (Nmul_le_split b (Ncnt lo ((b * c') - rho)
              (fun n => N.eqb (N.modulo (n / c') b) a)) ((b * c') - rho) c');
          [exact Hb | exact Hhlen | exact Hhblk]).
    assert (Hfin_t : NleS (b * Ncnt ((q1 + 1 + q2) * (b * c')) tl
                              (fun n => N.eqb (N.modulo (n / c') b) a))
                                 ((tl + (b - 1) * c')%N))
      by (apply (Nmul_le_split b (Ncnt ((q1 + 1 + q2) * (b * c')) tl
              (fun n => N.eqb (N.modulo (n / c') b) a)) tl c');
          [exact Hb | exact Htlen | exact Htblk]).
    assert (Him : (b * (q2 * c'))%N = (q2 * (b * c'))%N) by lia.
    rewrite N.mul_add_distr_l, N.mul_add_distr_l, Him.
    hypNle2 Hfin_h Hfh. hypNle2 Hfin_t Hft.
    goalNle2.
Defined.

(* -- *)
(* 7. Tier Counting: Full Grid Sandwich by Segment                           *)
(* -- *)

Lemma cn_cnt_le_split : forall (b x y a : N),
  NeqS (cn_cnt_le b (x + y)%N a)
       ((cn_cnt_le b x a + Nsum x y (fun k => rep_cnt b (N.succ k) a))%N).
Proof.
  intros b x y a. unfold cn_cnt_le.
  pose proof (Nsum_split 0%N x y (fun k => rep_cnt b (N.succ k) a)) as Hs.
  hypNeq2 Hs Es.
  assert (Hidx : (Nsum (0 + x) y (fun k => rep_cnt b (N.succ k) a))%N
              = Nsum x y (fun k => rep_cnt b (N.succ k) a)) by reflexivity.
  rewrite Hidx in Es. goalNeq2_eq Es.
Defined.

Definition cn_cnt_tier (b e a : N) : N :=
  Nsum (N.pow b (N.pred e)) (tier_len b e) (fun n => rep_cnt b n a).

Lemma tier_pos_leading : forall (b e a : N), NleS 2 b -> NleS 1 e -> NltS a b ->
  NleS (Nsum (N.pow b (N.pred e)) (tier_len b e)
          (fun n => if N.eqb (N.modulo (n / N.pow b ((e - 1 - 0)%N)) b) a then 1%N else 0%N))
       (N.pow b (N.pred e)).
Proof.
  intros b e a Hb He1 Hab. hypNle2 Hb Pb. hypNle2 He1 Pe1. hypNlt2 Hab Pab.
  assert (Hb0 : b <> 0%N) by lia.
  pose proof (N.pow_nonzero b (N.pred e) Hb0) as Hnz.
  assert (HX1 : NleS 1%N (N.pow b (N.pred e))) by goalNle2.
  assert (Hps : (N.succ (N.pred e))%N = e) by (apply N.succ_pred_pos; lia).
  assert (HX : (N.pow b e)%N = (b * N.pow b (N.pred e))%N).
  { rewrite <- Hps at 1.
    rewrite (N.pow_succ_r b (N.pred e) (N.le_0_l (N.pred e))). reflexivity. }
  assert (Htl : tier_len b e = ((b - 1)%N * N.pow b (N.pred e))%N) by reflexivity.
  assert (HbA : (b * N.pow b (N.pred e))%N
             = ((b - 1)%N * N.pow b (N.pred e) + N.pow b (N.pred e))%N) by nia.
  assert (Htot : (N.pow b (N.pred e) + tier_len b e)%N = (N.pow b e)%N).
  { unfold tier_len. rewrite HX. nia. }
  assert (Hsub1 : NleS 0%N (N.pow b (N.pred e))) by goalNle2.
  assert (Hsub2p : (N.pow b (N.pred e) + tier_len b e <= 0 + b * N.pow b (N.pred e))%N)
    by (unfold tier_len; nia).
  assert (Hsub2 : NleS (N.pow b (N.pred e) + tier_len b e) (0 + b * N.pow b (N.pred e)))
    by goalNle2.
  pose proof (Ncnt_subint_mono 0%N (b * N.pow b (N.pred e)) (N.pow b (N.pred e))
    (tier_len b e)
    (fun n => N.eqb (N.modulo (n / N.pow b ((e - 1 - 0)%N)) b) a)
    Hsub1 Hsub2) as Hx.
  assert (Hep : (N.pow b ((e - 1 - 0)%N))%N = (N.pow b (N.pred e))%N)
    by (f_equal; rewrite N.sub_0_r; apply N.sub_1_r).
  rewrite Hep in Hx.
  pose proof (band_full b (N.pow b (N.pred e)) 0%N a Hb HX1 Hab) as Hf.
  hypNeq2 Hf Hf2.
  assert (Hbfm : (0 * (b * N.pow b (N.pred e)))%N = 0%N) by (rewrite N.mul_0_l; reflexivity).
  rewrite Hbfm in Hf2.
  rewrite Hf2 in Hx.
  rewrite Hep.
  exact Hx.
Defined.

Lemma tier_pos_nonleading : forall (b e t a : N), NleS 2 b -> NleS 1 t -> NltS t e ->
  NltS a b ->
  NeqS (Nsum (N.pow b (N.pred e)) (tier_len b e)
          (fun n => if N.eqb (N.modulo (n / N.pow b ((e - 1 - t)%N)) b) a then 1%N else 0%N))
       ((b - 1)%N * N.pow b (N.pred (N.pred e))).
Proof.
  intros b e t a Hb Ht1 Hte Hab.
  hypNle2 Hb Pb. hypNle2 Ht1 Pt1. hypNlt2 Hte Pte. hypNlt2 Hab Pab.
  assert (Hb0 : b <> 0%N) by lia.
  pose proof (N.pow_nonzero b (N.pred e) Hb0) as Hnz1.
  assert (Hc1 : NleS 1%N (N.pow b (e - 1 - t)))
    by (pose proof (N.pow_nonzero b (e - 1 - t) Hb0); goalNle2).
  assert (Hlo : (N.pow b (N.pred e))%N
             = (N.pow b (N.pred t) * N.pow b (e - t))%N).
  { rewrite <- N.pow_add_r. f_equal. lia. }
  assert (Hlen : (tier_len b e)%N
              = (((b - 1)%N * N.pow b (N.pred t)) * N.pow b (e - t))%N).
  { unfold tier_len. rewrite Hlo. rewrite N.mul_assoc. reflexivity. }
  rewrite Hlo, Hlen.
  pose proof (Ncnt_blocks (N.pow b (e - t)) (N.pow b (N.pred t))
    ((b - 1)%N * N.pow b (N.pred t))
    (fun n => N.eqb (N.modulo (n / N.pow b (e - 1 - t)) b) a)) as Hb1.
  hypNeq2 Hb1 Eb1.
  unfold Ncnt in Eb1. rewrite Eb1.
  assert (Hpt : forall i : N, NltS i ((b - 1)%N * N.pow b (N.pred t)) ->
    Ncnt ((N.pow b (N.pred t) + i) * N.pow b (e - t)) (N.pow b (e - t))
      (fun n => N.eqb (N.modulo (n / N.pow b (e - 1 - t)) b) a)
 = (N.pow b (e - 1 - t))).
      { intros i Hi. hypNlt2 Hi Pi.
    assert (Hst : (e - t)%N = N.succ (e - 1 - t)%N) by lia.
    pose proof (N.pow_succ_r b (e - 1 - t) (N.le_0_l (e - 1 - t))) as Hps.
    rewrite <- Hst in Hps. rewrite Hps.
    pose proof (band_full b (N.pow b (e - 1 - t)) (N.pow b (N.pred t) + i) a Hb Hc1 Hab)
          as Hf. hypNeq2 Hf Ef. exact Ef. }
  pose proof (Nsum_ext ((b - 1)%N * N.pow b (N.pred t)) 0%N
    (fun i => Ncnt ((N.pow b (N.pred t) + i) * N.pow b (e - t)) (N.pow b (e - t))
                (fun n => N.eqb (N.modulo (n / N.pow b (e - 1 - t)) b) a))
    (fun _ => N.pow b (e - 1 - t)) Hpt) as Hx1. hypNeq2 Hx1 Ex1.
  unfold Ncnt in Ex1. rewrite Ex1.
  pose proof (Nsum_const 0%N ((b - 1)%N * N.pow b (N.pred t)) (N.pow b (e - 1 - t)))
    as Hx2. hypNeq2 Hx2 Ex2. rewrite Ex2.
  assert (Hfin : ((b - 1)%N * N.pow b (N.pred t) * N.pow b (e - 1 - t))%N
              = ((b - 1)%N * N.pow b (N.pred (N.pred e)))%N).
  { replace (N.pow b (N.pred (N.pred e)))
      with (N.pow b (N.pred t) * N.pow b (e - 1 - t))
      by (rewrite <- N.pow_add_r; f_equal; lia).
    rewrite N.mul_assoc. reflexivity. }
  rewrite Hfin.
  assert (P : ((b - 1)%N * N.pow b (N.pred (N.pred e)))%N
           = ((b - 1)%N * N.pow b (N.pred (N.pred e)))%N) by reflexivity.
  goalNeq2_eq P.
Defined.

Lemma cn_cnt_tier_upper : forall (b e a : N), NleS 2 b -> NleS 1 e -> NltS a b ->
  NleS (b * cn_cnt_tier b e a) ((tier_digits b e + N.pow b (N.pred e))%N).
Proof.
  intros b e a Hb He1 Hab. hypNle2 Hb Pb. hypNlt2 Hab Pab.
  revert He1.
  induction e as [| m IHe] using N.peano_rect.
  - intro He1. exfalso. hypNle2 He1 Pe1. lia.
  - intro He1. hypNle2 He1 Pe1.
    assert (Hpd : (N.pred (N.succ m))%N = m) by (apply N.pred_succ).
    assert (Hs1 : (N.succ m - 1)%N = m) by lia.
    assert (Htl : tier_len b (N.succ m) = ((b - 1)%N * N.pow b m)%N)
      by (unfold tier_len; rewrite Hpd; reflexivity).
    assert (HTD : tier_digits b (N.succ m) = ((N.succ m) * ((b - 1)%N * N.pow b m))%N)
      by (unfold tier_digits; rewrite Htl; reflexivity).
    assert (Hb0 : b <> 0%N) by lia.
    pose proof (N.pow_nonzero b m Hb0) as Hnz.
    assert (HX1 : (1 <= N.pow b m)%N) by lia.
    assert (HbXm : (b * N.pow b m)%N
                = (((b - 1)%N * N.pow b m) + N.pow b m)%N) by nia.
    assert (Hrep : forall k : N, NltS k (tier_len b (N.succ m)) ->
      rep_cnt b (N.pow b m + k) a
   = Nsum 0%N (N.succ m)
       (fun t => if N.eqb (N.modulo ((N.pow b m + k) / N.pow b ((m - t)%N)) b) a
                 then 1%N else 0%N)).
    { intros k Hk. hypNlt2 Hk Pk. unfold rep_cnt, cn_digit_left.
      assert (HlenN : NeqS (cn_len b (N.pow b m + k)) (N.succ m)).
      { apply (cn_len_spec b (N.pow b m + k) (N.succ m) Hb).
        - goalNle2.
        - rewrite Hpd. goalNle2.
        - rewrite (N.pow_succ_r b m (N.le_0_l m)). goalNlt2. }
      hypNeq2 HlenN Hlen.
      rewrite Hlen.
      assert (Hpt0 : forall t0 : N, NltS t0 (N.succ m) ->
        (if N.eqb (N.modulo ((N.pow b m + k) / N.pow b ((N.succ m - 1 - t0)%N)) b) a
          then 1%N else 0%N)
     = (if N.eqb (N.modulo ((N.pow b m + k) / N.pow b ((m - t0)%N)) b) a
          then 1%N else 0%N)).
      { intros t0 _.
        assert (Hst : (N.succ m - 1 - t0)%N = (m - t0)%N) by lia.
        rewrite (Hst). reflexivity. }
      pose proof (Nsum_ext (N.succ m) 0%N
        (fun t0 => if N.eqb (N.modulo ((N.pow b m + k) / N.pow b ((N.succ m - 1 - t0)%N)) b) a
                 then 1%N else 0%N)
        (fun t0 => if N.eqb (N.modulo ((N.pow b m + k) / N.pow b ((m - t0)%N)) b) a
                 then 1%N else 0%N)
        Hpt0) as Hx. hypNeq2 Hx Ex. rewrite Ex. reflexivity. }
    unfold cn_cnt_tier. rewrite Hpd.
    pose proof (Nsum_ext (tier_len b (N.succ m)) (N.pow b m)
      (fun n => rep_cnt b n a)
      (fun n => Nsum 0%N (N.succ m)
                  (fun t => if N.eqb (N.modulo (n / N.pow b ((m - t)%N)) b) a
                          then 1%N else 0%N))
      (fun k Hk => Hrep k Hk)) as Hx0. hypNeq2 Hx0 Ex0. rewrite Ex0.
    pose proof (Nsum_swap (tier_len b (N.succ m)) (N.pow b m) (N.succ m) 0%N
      (fun n t => if N.eqb (N.modulo (n / N.pow b ((m - t)%N)) b) a
                then 1%N else 0%N)) as Hsw.
    hypNeq2 Hsw Esw. cbn beta in Esw |- *. rewrite Esw.
    pose proof (Nsum_mul_l b (N.succ m) 0%N
      (fun t => Nsum (N.pow b m) (tier_len b (N.succ m))
                  (fun n => if N.eqb (N.modulo (n / N.pow b ((m - t)%N)) b) a
                          then 1%N else 0%N))) as Hml.
    hypNeq2 Hml Eml. rewrite Eml.
    assert (Hsplitlen : (N.succ m)%N = (1 + m)%N) by lia.
    pose proof (Nsum_split 0%N 1%N m
      (fun t => b * Nsum (N.pow b m) (tier_len b (N.succ m))
                  (fun n => if N.eqb (N.modulo (n / N.pow b ((m - t)%N)) b) a
                          then 1%N else 0%N))) as Hspl.
    hypNeq2 Hspl Espl.
    assert (Hcv : Nsum 0%N (N.succ m)
      (fun t => b * Nsum (N.pow b m) (tier_len b (N.succ m))
                  (fun n => if N.eqb (N.modulo (n / N.pow b ((m - t)%N)) b) a
                          then 1%N else 0%N))
   = ((b * Nsum (N.pow b m) (tier_len b (N.succ m))
        (fun n => if N.eqb (N.modulo (n / N.pow b ((m - 0)%N)) b) a
                then 1%N else 0%N))
    + Nsum 0%N m
        (fun k => b * Nsum (N.pow b m) (tier_len b (N.succ m))
                    (fun n => if N.eqb (N.modulo (n / N.pow b ((m - (1 + k))%N)) b) a
                            then 1%N else 0%N)))%N).
    { rewrite Hsplitlen at 1. rewrite Espl, N.add_0_l.
      pose proof (Nsum_add_lo 1%N m (fun t => b * Nsum (N.pow b m) (tier_len b (N.succ m))
                  (fun n => if N.eqb (N.modulo (n / N.pow b ((m - t)%N)) b) a
                          then 1%N else 0%N))) as Hsh.
      hypNeq2 Hsh Esh. rewrite Esh. cbn beta. reflexivity. }
    rewrite Hcv.
    assert (Hldrw : NleS (Nsum (N.pow b m) (tier_len b (N.succ m))
                           (fun n => if N.eqb (N.modulo (n / N.pow b m) b) a
                                 then 1%N else 0%N))
                        (N.pow b m)).
    { assert (P1m : NleS 1%N (N.succ m)) by goalNle2.
      pose proof (tier_pos_leading b (N.succ m) a Hb P1m Hab) as Hld.
      rewrite Hpd, Hs1, N.sub_0_r in Hld. exact Hld. }
    assert (Hld2 : (b * Nsum (N.pow b m) (tier_len b (N.succ m))
                      (fun n => if N.eqb (N.modulo (n / N.pow b m) b) a
                            then 1%N else 0%N))%N
                <= (b * N.pow b m)%N)
      by (apply N.mul_le_mono_nonneg_l; [apply N.le_0_l | apply N.leb_le; destruct Hldrw; reflexivity]).
    assert (Hnl : Nsum 0%N m
      (fun k => b * Nsum (N.pow b m) (tier_len b (N.succ m))
                  (fun n => if N.eqb (N.modulo (n / N.pow b ((m - (1 + k))%N)) b) a
                          then 1%N else 0%N))
   = (m * (b * ((b - 1)%N * N.pow b (N.pred m))))%N).
    { assert (Hpt1 : forall k : N, NltS k m ->
        (b * Nsum (N.pow b m) (tier_len b (N.succ m))
              (fun n => if N.eqb (N.modulo (n / N.pow b ((m - (1 + k))%N)) b) a
                      then 1%N else 0%N))
     = (b * ((b - 1)%N * N.pow b (N.pred m)))%N).
      { intros k Hk. hypNlt2 Hk Pk.
        assert (Hk1 : NleS 1%N (1 + k)%N) by goalNle2.
        assert (Hk2 : NltS (1 + k)%N (N.succ m)) by goalNlt2.
        pose proof (tier_pos_nonleading b (N.succ m) (1 + k) a Hb Hk1 Hk2 Hab) as Hnk.
        rewrite Hpd in Hnk.
        assert (Hs2k : (N.succ m - 1 - (1 + k))%N = (m - (1 + k))%N) by lia.
        rewrite Hs2k in Hnk. hypNeq2 Hnk Enk. rewrite Enk. reflexivity. }
      pose proof (Nsum_ext m 0%N
        (fun t => b * Nsum (N.pow b m) (tier_len b (N.succ m))
                    (fun n => if N.eqb (N.modulo (n / N.pow b ((m - (1 + t))%N)) b) a
                            then 1%N else 0%N))
        (fun _ => b * ((b - 1)%N * N.pow b (N.pred m)))
        (fun k Hk => Hpt1 k Hk)) as Hx.
      hypNeq2 Hx Ex. rewrite Ex.
      pose proof (Nsum_const 0%N m (b * ((b - 1)%N * N.pow b (N.pred m)))) as Hc2.
      hypNeq2 Hc2 Ec2. rewrite Ec2. reflexivity. }
    rewrite Hnl.
    rewrite HTD.
    assert (HL2s : (m * (b * ((b - 1)%N * N.pow b (N.pred m))))%N
                <= (m * ((b - 1)%N * N.pow b m))%N).
    { destruct m as [| p].
      - lia.
      - pose proof (N.pow_succ_r b (N.pred (N.pos p)) (N.le_0_l (N.pred (N.pos p)))) as Hps3.
        assert (Hsp : (N.succ (N.pred (N.pos p)))%N = (N.pos p)%N) by lia.
        rewrite Hsp in Hps3.
        rewrite Hps3.
        assert (Hperm2 : (b * ((b - 1)%N * N.pow b (N.pred (N.pos p))))%N
                     = ((b - 1)%N * (b * N.pow b (N.pred (N.pos p))))%N) by lia.
        rewrite Hperm2.
        apply N.mul_le_mono; [lia | lia]. }
    assert (HbX : (b * N.pow b m)%N = (((b - 1)%N * N.pow b m) + N.pow b m)%N) by lia.
    rewrite N.sub_0_r.
    goalNle2.
Defined.

Lemma cn_owner_pos : forall (b p : N), NleS 1%N (cn_owner b p).
Proof.
  intros b p.
  assert (Haux : forall (fuel q : N), NleS 1%N (cn_owner_aux b q fuel)).
  { intros fuel q.
    induction fuel as [| k IHf] using N.peano_rect.
    - unfold cn_owner_aux. rewrite N.peano_rect_base. exact (booleq_refl true).
    - unfold cn_owner_aux. rewrite N.peano_rect_succ. cbn beta.
      destruct (N.ltb q (cn_total b k)).
      + exact IHf.
      + goalNle2. }
  apply (Haux (N.succ p) p).
Defined.

Lemma Ntwo_k1_le : forall (b k : N), NleS 2 b ->
  NleS ((2 * k + 1)%N) ((16 * N.pow b (N.succ k))%N).
Proof.
  intros b k Hb. hypNle2 Hb Pb.
  assert (Hb0 : b <> 0%N) by lia.
  induction k as [| n IH] using N.peano_rect.
  - rewrite N.pow_1_r. goalNle2.
  - hypNle2 IH Hi.
    rewrite (N.pow_succ_r b (N.succ n) (N.le_0_l (N.succ n))).
    assert (Hm : (2 * N.pow b (N.succ n) <= b * N.pow b (N.succ n))%N)
      by (apply N.mul_le_mono_nonneg_r; [apply N.le_0_l | exact Pb]).
    assert (Hone : (1 <= N.pow b (N.succ n))%N) by lia.
    goalNle2.
Defined.

Lemma Nsq_le_pow : forall (b k : N), NleS 2 b ->
  NleS ((N.succ k * N.succ k)%N) ((16 * N.pow b (N.succ k))%N).
Proof.
  intros b k Hb. hypNle2 Hb Pb.
  assert (Hb0 : b <> 0%N) by lia.
  induction k as [| n IH] using N.peano_rect.
  - rewrite N.pow_1_r. goalNle2.
  - hypNle2 IH Hi.
    rewrite (N.pow_succ_r b (N.succ n) (N.le_0_l (N.succ n))).
    pose proof (Ntwo_k1_le b (N.succ n) Hb) as H2k.
    rewrite (N.pow_succ_r b (N.succ n) (N.le_0_l (N.succ n))) in H2k.
    hypNle2 H2k H2k2.
    unfold NleS.
    destruct (N.leb (N.succ (N.succ n) * N.succ (N.succ n))
                    (16 * (b * N.pow b (N.succ n)))) eqn:Egl.
    + exact (booleq_refl true).
    + exfalso.
      assert (Pq : (N.succ (N.succ n) * N.succ (N.succ n)
                  <= 16 * (b * N.pow b (N.succ n)))%N) by nia.
      apply N.leb_le in Pq. rewrite Pq in Egl. discriminate Egl.
Defined.

Lemma rep_cnt_tier_eq : forall (b e n a : N), NleS 2 b -> NleS 1 e ->
  NleS (N.pow b (N.pred e)) n -> NltS n (N.pow b e) ->
  NeqS (rep_cnt b n a)
       (Nsum 0%N e (fun t => if N.eqb (N.modulo (n / N.pow b ((e - 1 - t)%N)) b) a
                          then 1%N else 0%N)).
Proof.
  intros b e n a Hb He1 Hlo Hhi. hypNle2 Hb Pb. hypNle2 He1 Pe1.
  assert (Hb0 : b <> 0%N) by lia.
  unfold rep_cnt, cn_digit_left.
  assert (HlenN : NeqS (cn_len b n) e) by (exact (cn_len_spec b n e Hb He1 Hlo Hhi)).
  hypNeq2 HlenN Hlen.
  rewrite Hlen.
  goalNeq2lia.
Defined.


Lemma Nsum_shift_band : forall (X s1 Y a b : N),
  Nsum 0%N s1 (fun k => if N.eqb (N.modulo ((X + k) / Y) b) a then 1%N else 0%N)
  = Ncnt X s1 (fun x => N.eqb (N.modulo (x / Y) b) a).
Proof.
  intros X s1 Y a b. unfold Ncnt.
  pose proof (Nsum_add_lo X s1 (fun x => if N.eqb (N.modulo (x / Y) b) a then 1%N else 0%N)) as H.
  hypNeq2 H E. cbn beta in E. rewrite <- E. reflexivity.
Defined.

Lemma cn_tail_tsum_bound : forall (b m s1 d X a : N),
  NleS 2 b -> NleS 1 d -> NleS 1 X -> NleS 1 s1 ->
  d = cn_len b m -> X = N.pow b (N.pred d) -> m = ((X - 1) + s1)%N ->
  NltS m (N.pow b d) -> NltS a b ->
  NleS (b * Nsum (X - 1) s1 (fun k => rep_cnt b (N.succ k) a))
       (((b * s1 + d * s1) + 2 * X)%N).
Proof.
  intros b m s1 d X a Hb Hd1 HX1 Hs11 HdE XE HsumX Hmlt Hab.
  hypNle2 Hb Pb. hypNle2 Hd1 Pd1. hypNle2 HX1 PX1. hypNle2 Hs11 Ps11.
  hypNlt2 Hmlt Pmlt.
  assert (Hb0 : b <> 0%N) by lia.
  pose proof (N.pow_nonzero b (N.pred d) Hb0) as Hnz.
  assert (HXX1 : (1 <= X)%N) by (rewrite XE; lia).
  assert (Hlen : forall k : N, NltS k s1 -> cn_len b (X + k) = d).
  { intros k Hk. hypNlt2 Hk Pk.
    assert (Hsp : NeqS (cn_len b (X + k)) d).
    { apply (cn_len_spec b (X + k) d Hb Hd1).
      - rewrite XE in HsumX, PX1. rewrite XE. goalNle2.
      - rewrite XE. goalNlt2. }
    hypNeq2 Hsp Hsp2. exact Hsp2. }
  assert (Hconv : forall Y : N,
    Nsum 0%N s1 (fun k => if N.eqb (N.modulo ((X + k) / N.pow b Y) b) a then 1%N else 0%N)
 = Ncnt X s1 (fun x => N.eqb (N.modulo (x / N.pow b Y) b) a)).
  { intros Y. unfold Ncnt. cbn beta.
    pose proof (Nsum_add_lo X s1 (fun x => if N.eqb (N.modulo (x / N.pow b Y) b) a then 1%N else 0%N)) as H.
    hypNeq2 H E. rewrite <- E. reflexivity. }
  assert (Ea : Nsum (X - 1) s1 (fun k => rep_cnt b (N.succ k) a)
            = Nsum 0%N s1 (fun k => rep_cnt b (N.succ ((X - 1) + k)) a)).
  { pose proof (Nsum_add_lo (X - 1) s1 (fun k => rep_cnt b (N.succ k) a)) as H.
    hypNeq2 H E. rewrite E. reflexivity. }
  assert (Htail : Nsum (X - 1) s1 (fun k => rep_cnt b (N.succ k) a)
               = Nsum 0%N d (fun t => Nsum 0%N s1 (fun k => if N.eqb (N.modulo ((X + k) / N.pow b ((d - 1 - t)%N)) b) a then 1%N else 0%N))).
  { rewrite Ea.
    assert (Hpt : forall k : N, NltS k s1 ->
      rep_cnt b (N.succ ((X - 1) + k)) a
   = Nsum 0%N d (fun t => if N.eqb (N.modulo ((X + k) / N.pow b ((d - 1 - t)%N)) b) a then 1%N else 0%N)).
    { intros k Hk. hypNlt2 Hk Pk.
      assert (Hidx : (N.succ ((X - 1) + k))%N = (X + k)%N) by lia.
      rewrite Hidx.
      assert (Hr1 : NleS (N.pow b (N.pred d)) (X + k)) by goalNle2.
      assert (Hr2 : NltS (X + k) (N.pow b d)) by goalNlt2.
      pose proof (rep_cnt_tier_eq b d (X + k) a Hb Hd1 Hr1 Hr2) as Hr.
      hypNeq2 Hr Er. exact Er. }
    pose proof (Nsum_ext s1 0%N
      (fun k => rep_cnt b (N.succ ((X - 1) + k)) a)
      (fun k => Nsum 0%N d (fun t => if N.eqb (N.modulo ((X + k) / N.pow b ((d - 1 - t)%N)) b) a then 1%N else 0%N))
      Hpt) as Hx. hypNeq2 Hx Ex. rewrite Ex.
    pose proof (Nsum_swap s1 0%N d 0%N
      (fun k t => if N.eqb (N.modulo ((X + k) / N.pow b ((d - 1 - t)%N)) b) a then 1%N else 0%N)) as Hsw.
    hypNeq2 Hsw Esw. rewrite Esw. reflexivity. }
  rewrite Htail.
  assert (Hcnv : Nsum 0%N d (fun t => Nsum 0%N s1 (fun k => if N.eqb (N.modulo ((X + k) / N.pow b ((d - 1 - t)%N)) b) a then 1%N else 0%N))
              = (Ncnt X s1 (fun x => N.eqb (N.modulo (x / N.pow b ((d - 1 - 0)%N)) b) a)
               + Nsum 1%N (d - 1) (fun k => Nsum 0%N s1 (fun k0 => if N.eqb (N.modulo ((X + k0) / N.pow b ((d - 1 - k)%N)) b) a then 1%N else 0%N)))%N).
  { assert (Hs0 : ((d - 1) - 0)%N = (d - 1)%N) by lia.
    assert (Hsd : d = (1 + (d - 1))%N) by lia.
    rewrite Hsd at 1.
    pose proof (Nsum_split 0%N 1%N (d - 1)
      (fun t => Nsum 0%N s1 (fun k => if N.eqb (N.modulo ((X + k) / N.pow b ((d - 1 - t)%N)) b) a then 1%N else 0%N))) as Hs1x.
    hypNeq2 Hs1x Es1x.
    assert (Hg0x : Nsum 0%N 1%N (fun t => Nsum 0%N s1 (fun k => if N.eqb (N.modulo ((X + k) / N.pow b ((d - 1 - t)%N)) b) a then 1%N else 0%N))
              = Nsum 0%N s1 (fun k => if N.eqb (N.modulo ((X + k) / N.pow b ((d - 1 - 0)%N)) b) a then 1%N else 0%N))
      by reflexivity.
    rewrite Es1x, Hg0x, Hs0, N.add_0_l.
    cbn beta.
    rewrite (Hconv (d - 1)).
    reflexivity. }
  rewrite Hcnv.
  rewrite N.mul_add_distr_l.
  pose proof (Nsum_mul_l b (d - 1) 1%N
    (fun k => Nsum 0%N s1 (fun k0 => if N.eqb (N.modulo ((X + k0) / N.pow b ((d - 1 - k)%N)) b) a then 1%N else 0%N))) as Hml.
  hypNeq2 Hml Eml. cbn beta in Eml. rewrite Eml.
  assert (Hl0c : (b * Ncnt X s1 (fun x => N.eqb (N.modulo (x / N.pow b ((d - 1 - 0)%N)) b) a))%N
              <= (b * s1)%N)
    by (pose proof (Ncnt_len_bound X s1 (fun x => N.eqb (N.modulo (x / N.pow b ((d - 1 - 0)%N)) b) a)) as Hl0;
        apply N.mul_le_mono_nonneg_l; [apply N.le_0_l | apply N.leb_le; destruct Hl0; reflexivity]).
  assert (Hnlb : NleS (Nsum 1%N (d - 1)
                   (fun k => (b * Nsum 0%N s1 (fun k0 => if N.eqb (N.modulo ((X + k0) / N.pow b ((d - 1 - k)%N)) b) a then 1%N else 0%N))%N))
                   (Nsum 1%N (d - 1)
                   (fun k => (s1 + 2 * ((b - 1)%N) * N.pow b ((d - 1 - k)%N)))%N)).
  { apply (Nsum_le (d - 1) 1%N
      (fun k => (b * Nsum 0%N s1 (fun k0 => if N.eqb (N.modulo ((X + k0) / N.pow b ((d - 1 - k)%N)) b) a then 1%N else 0%N))%N)
      (fun k => (s1 + 2 * ((b - 1)%N) * N.pow b ((d - 1 - k)%N)))).
    intros j Hj. cbn beta. hypNlt2 Hj Pj.
    assert (Hbt : NltS (1 + j) d) by goalNlt2.
    assert (Hb0j : b <> 0%N) by lia.
    assert (Hc1j : NleS 1%N (N.pow b ((d - 1 - (1 + j))%N)))
      by (pose proof (N.pow_nonzero b ((d - 1 - (1 + j))%N) Hb0j); goalNle2).
    pose proof (band_clamped b (N.pow b ((d - 1 - (1 + j))%N)) X s1 a Hb Hc1j Hab) as Hbc.
    pose proof (Nsum_shift_band X s1 (N.pow b ((d - 1 - (1 + j))%N)) a b) as Hsb.
    rewrite Hsb. hypNle2 Hbc Hbcb. goalNle2. }
  hypNle2 Hnlb Hnlb2.
  assert (Hadd1 : Nsum 1%N (d - 1)
                    (fun t => (s1 + 2 * ((b - 1)%N) * N.pow b ((d - 1 - t)%N)))%N
             = ((Nsum 1%N (d - 1) (fun _ => s1))
              + (Nsum 1%N (d - 1) (fun t => 2 * ((b - 1)%N) * N.pow b ((d - 1 - t)%N))))%N)
    by (pose proof (Nsum_add_distr 1%N (d - 1) (fun _ => s1)
         (fun t => 2 * ((b - 1)%N) * N.pow b ((d - 1 - t)%N))) as Hd;
         hypNeq2 Hd Ead; exact Ead).
  assert (Hcnst : Nsum 1%N (d - 1) (fun _ => s1) = ((d - 1) * s1)%N)
    by (pose proof (Nsum_const 1%N (d - 1) s1) as H; hypNeq2 H E; exact E).
  assert (Hnb2 : (Nsum 1%N (d - 1)
                    (fun k => (s1 + 2 * ((b - 1)%N) * N.pow b ((d - 1 - k)%N)))%N
              <= ((d - 1) * s1 + 2 * X)%N)).
  { pose proof (sum2_le b d Hb) as Hs2. hypNle2 Hs2 Hs2b.
    assert (Hpd : (N.pred d)%N = (d - 1)%N) by (apply N.pred_sub).
    rewrite Hpd in Hs2b. pose proof XE as XE2. rewrite Hpd in XE2.
    rewrite Hadd1, Hcnst. lia. }
  goalNle2.
Defined.

Lemma cn_cnt_le_grid : forall (b k a : N), NleS 2 b -> NltS a b ->
  NleS (b * cn_cnt_le b (N.pow b k - 1)%N a)
       ((cn_total b (N.pow b k - 1) + N.pow b k)%N).
Proof.
  intros b k a Hb Hab. hypNle2 Hb Pb. hypNlt2 Hab Pab.
  assert (Hb0 : b <> 0%N) by lia.
  induction k as [| n IH] using N.peano_rect.
  - assert (H0 : N.pow b 0%N - 1%N = 0%N) by (rewrite N.pow_0_r; lia).
    rewrite H0.
    assert (Hz : cn_cnt_le b 0%N a = 0%N) by reflexivity.
    rewrite Hz. goalNle2.
  - assert (Hpd : (N.pred (N.succ n))%N = n) by (apply N.pred_succ).
    assert (Htl : tier_len b (N.succ n) = ((b - 1)%N * N.pow b n)%N)
      by (unfold tier_len; rewrite Hpd; reflexivity).
    assert (Hidx : (N.pow b (N.succ n) - 1)%N
                = ((N.pow b n - 1) + tier_len b (N.succ n))%N).
    { rewrite (N.pow_succ_r b n (N.le_0_l n)), Htl. lia. }
    rewrite Hidx.
    pose proof (cn_cnt_le_split b (N.pow b n - 1) (tier_len b (N.succ n)) a) as Hsp.
    hypNeq2 Hsp Esp. rewrite Esp.
    assert (Htail : Nsum (N.pow b n - 1) (tier_len b (N.succ n))
                      (fun k => rep_cnt b (N.succ k) a)
                 = cn_cnt_tier b (N.succ n) a).
    { unfold cn_cnt_tier. rewrite Hpd.
      pose proof (Nsum_add_lo (N.pow b n - 1) (tier_len b (N.succ n))
        (fun k => rep_cnt b (N.succ k) a)) as Ha. hypNeq2 Ha Ea. cbn beta in Ea.
      assert (Hpt : forall k : N, NltS k (tier_len b (N.succ n)) ->
        rep_cnt b (N.succ ((N.pow b n - 1) + k)) a = rep_cnt b (N.pow b n + k) a).
      { intros k Hk. hypNlt2 Hk Pk.
        assert (Hidx2 : (N.succ ((N.pow b n - 1) + k))%N = (N.pow b n + k)%N) by lia.
        rewrite Hidx2. reflexivity. }
      pose proof (Nsum_ext (tier_len b (N.succ n)) 0%N
        (fun k => rep_cnt b (N.succ ((N.pow b n - 1) + k)) a)
        (fun k => rep_cnt b (N.pow b n + k) a) Hpt) as Hx.
      hypNeq2 Hx Ex. rewrite Ea, Ex. reflexivity. }
    rewrite Htail.
    assert (P1sn : NleS 1%N (N.succ n)) by goalNle2.
    pose proof (cn_cnt_tier_upper b (N.succ n) a Hb P1sn Hab) as Htu.
    rewrite Hpd in Htu. hypNle2 Htu Htu2.
    hypNle2 IH IH2.
    assert (Hmul : (b * (cn_cnt_le b (N.pow b n - 1) a + cn_cnt_tier b (N.succ n) a))%N
                = (b * cn_cnt_le b (N.pow b n - 1) a + b * cn_cnt_tier b (N.succ n) a)%N)
      by (rewrite N.mul_add_distr_l; reflexivity).
    rewrite Hmul.
    pose proof (cn_total_tier b (N.succ n) Hb P1sn) as Ht2. hypNeq2 Ht2 Et2.
    rewrite <- Hidx. rewrite Et2, Hpd.
    assert (Hm2 : (2 * N.pow b n <= b * N.pow b n)%N)
      by (apply N.mul_le_mono_nonneg_r; [apply N.le_0_l | exact Pb]).
    assert (Hpsn : (b * N.pow b n)%N = (N.pow b (N.succ n))%N)
      by (rewrite (N.pow_succ_r b n (N.le_0_l n)); reflexivity).
    goalNle2.
Defined.

Lemma nsub_mul_le_aux : forall (x y : N), 1 <= x -> x - 1 <= y -> (x - 1) * y <= (y - 1) * x + 1.
Proof.
  intros x y Hx1 Hxy. nia.
Defined.

Lemma nsub_mul_le_aux2 : forall x y : N, (x - 1) * y <= x * y.
Proof.
  intros x y. rewrite (N.mul_comm (x - 1) y), (N.mul_comm x y).
  apply N.mul_le_mono_nonneg_l.
  - lia.
  - lia.
Defined.

(* Band-growth equality: within the top tier [X, b*X), each of the s1     *)
(* numbers X..owner carries exactly d digits, so the digit-mass of the    *)
(* band grows by s1*d on top of the prefix total; stated subtraction-free *)
(* for linear (lia) consumption downstream.                               *)
Lemma cn_total_band_eq : forall (b d X s1 : N),
  NleS 2 b -> NleS 1 d -> NleS 1 X -> NleS 1 s1 ->
  X = N.pow b (N.pred d) ->
  ((X - 1) + s1 < b * X)%N ->
  NeqS (cn_total b (N.pred ((X - 1) + s1)) + d)
       ((cn_total b (X - 1) + s1 * d)%N).
Proof.
  intros b d X s1 Hb Hd1 HX1 Hs11 XE Hlt.
  hypNle2 Hb Pb. hypNle2 Hd1 Pd1. hypNle2 HX1 PX1. hypNle2 Hs11 Ps11.
  assert (Hb0 : b <> 0%N) by lia.
  assert (Hdp : N.succ (N.pred d) = d) by (apply N.succ_pred_pos; lia).
  assert (Hbd : (N.pow b d)%N = (b * X)%N).
  { rewrite <- Hdp.
    rewrite (N.pow_succ_r b (N.pred d) (N.le_0_l (N.pred d))).
    rewrite <- XE. reflexivity. }
  assert (Hlen : forall k : N, NltS k (s1 - 1) ->
    (cn_len b (N.succ ((X - 1) + k)) = d)%N).
  { intros k Hk. hypNlt2 Hk Pk.
    assert (Hlo : NleS (N.pow b (N.pred d)) (N.succ ((X - 1) + k))) by goalNle2.
    assert (Hhi : NltS (N.succ ((X - 1) + k)) (N.pow b d))
      by (rewrite Hbd; goalNlt2).
    pose proof (cn_len_spec b (N.succ ((X - 1) + k)) d Hb Hd1 Hlo Hhi) as Hr.
    hypNeq2 Hr Er. exact Er. }
  assert (Hj : (N.pred ((X - 1) + s1))%N = ((X - 1) + (s1 - 1))%N) by lia.
  rewrite Hj.
  pose proof (cn_total_split b (X - 1) (s1 - 1)) as Hs. hypNeq2 Hs Es.
  rewrite Es.
  pose proof (Nsum_ext (s1 - 1) (X - 1)
    (fun j => cn_len b (N.succ j)) (fun _ : N => d) Hlen) as Hx.
  hypNeq2 Hx Ex. rewrite Ex.
  pose proof (Nsum_const (X - 1) (s1 - 1) d) as Hc. hypNeq2 Hc Ec.
  rewrite Ec.
  assert (Hs1s : N.succ (s1 - 1) = s1).
  { rewrite N.sub_1_r. apply N.succ_pred_pos. lia. }
  assert (Hmul : (s1 * d)%N = ((s1 - 1) * d + d)%N).
  { rewrite <- Hs1s at 1. rewrite N.mul_succ_l. reflexivity. }
  assert (P : (cn_total b (X - 1) + (s1 - 1) * d + d)%N
           = (cn_total b (X - 1) + s1 * d)%N).
  { rewrite Hmul. rewrite N.add_assoc. reflexivity. }
  goalNeq2_eq P.
Defined.

Lemma cn_sandwich_upper : forall (b a T : N), NleS 2 b -> NltS a b -> NleS 1 T ->
  NleS (b * digit_count (cn_stream b) T a)
       ((T + 20 * (b * b) * N.pow b (N.pred (cn_len b (cn_owner b (N.pred T)))))%N).
Proof.
  intros b a T Hb Hab HT1. hypNle2 Hb Pb. hypNlt2 Hab Pab. hypNle2 HT1 Pt1.
  assert (Hb0 : b <> 0%N) by lia.
  assert (Hmpos : NleS 1%N (cn_owner b (N.pred T))) by apply cn_owner_pos.
  pose proof (cn_owner_props b (N.pred T) Hb) as Hown.
  destruct Hown as [Hgt Hmin].
  assert (HsT : N.succ (N.pred T) = T) by lia.
  assert (HTle : NleS T (cn_total b (cn_owner b (N.pred T)))).
  { hypNlt2 Hgt Pgt. rewrite <- HsT at 1. goalNle2. }
  hypNle2 Hmpos Hmpos2.
  assert (Hmin0 : NleS (cn_total b (N.pred (cn_owner b (N.pred T)))) (N.pred T)).
  { destruct (N.eq_dec (cn_owner b (N.pred T)) 1%N) as [Em1 | Ene].
    - rewrite Em1.
      assert (Hp1 : N.pred 1%N = 0%N) by reflexivity.
      rewrite Hp1.
      assert (Hz : cn_total b 0%N = 0%N) by reflexivity.
      rewrite Hz. goalNle2.
    - assert (Hpm1 : NleS 1%N (N.pred (cn_owner b (N.pred T)))) by goalNle2.
      assert (Hpmlt : NltS (N.pred (cn_owner b (N.pred T))) (cn_owner b (N.pred T))) by goalNlt2.
      apply (Hmin (N.pred (cn_owner b (N.pred T))) Hpm1 Hpmlt). }
  pose proof (digit_count_mono (cn_stream b) T (cn_total b (cn_owner b (N.pred T))) a HTle) as Hmono.
  pose proof (digit_count_bridge b (cn_owner b (N.pred T)) a Hb) as Hbr.
  hypNeq2 Hbr Ebr.
  assert (Hdc1 : (b * digit_count (cn_stream b) T a)%N
              <= (b * cn_cnt_le b (cn_owner b (N.pred T)) a)%N).
  { apply N.mul_le_mono_nonneg_l; [apply N.le_0_l |].
    rewrite <- Ebr. apply N.leb_le; destruct Hmono; reflexivity. }
  assert (Hd1 : NleS 1%N (cn_len b (cn_owner b (N.pred T)))) by apply cn_len_pos.
  remember (N.pow b (N.pred (cn_len b (cn_owner b (N.pred T))))) as X eqn:HXdef.
  assert (Hcl1 : N.succ (N.pred (cn_len b (cn_owner b (N.pred T)))) = cn_len b (cn_owner b (N.pred T))).
  { destruct (cn_len b (cn_owner b (N.pred T))) eqn:Ec0.
    - hypNle2 Hd1 Hd1b. lia.
    - hypNle2 Hd1 Hd1b. apply N.succ_pred_pos. lia. }
  assert (HXD : (N.pow b (cn_len b (cn_owner b (N.pred T))))%N = (b * X)%N).
  { rewrite <- Hcl1. rewrite HXdef.
    rewrite (N.pow_succ_r b (N.pred (cn_len b (cn_owner b (N.pred T))))
      (N.le_0_l (N.pred (cn_len b (cn_owner b (N.pred T)))))). reflexivity. }
  assert (Hmlt0 : NltS (cn_owner b (N.pred T)) (N.pow b (cn_len b (cn_owner b (N.pred T)))))
    by (apply cn_len_lt; exact Hb).
  pose proof Hmlt0 as Hmltpow.
  rewrite HXD in Hmlt0.
  remember (cn_owner b (N.pred T) + 1 - X) as s1 eqn:Es1.
  assert (Hmd : NleS X (cn_owner b (N.pred T))).
  { destruct (N.eq_dec (cn_len b (cn_owner b (N.pred T))) 1%N) as [Ed1 | Ene].
    - rewrite Ed1 in HXdef.
      assert (Hp1 : N.pred 1%N = 0%N) by reflexivity.
      rewrite Hp1, N.pow_0_r in HXdef.
      rewrite HXdef. goalNle2.
    - destruct (N.leb X (cn_owner b (N.pred T))) eqn:Ec.
      + unfold NleS. rewrite Ec. exact (booleq_refl true).
      + exfalso.
        apply N.leb_gt in Ec.
        assert (Ec2 : NltS (cn_owner b (N.pred T))
                          (N.pow b (N.pred (cn_len b (cn_owner b (N.pred T)))))) by goalNlt2.
        hypNle2 Hd1 Hd1b.
        assert (He1 : NleS 1%N (N.pred (cn_len b (cn_owner b (N.pred T))))) by goalNle2.
        pose proof (cn_len_anti b (cn_owner b (N.pred T))
          (N.pred (cn_len b (cn_owner b (N.pred T)))) Hb He1 Ec2) as Hanti.
        hypNle2 Hanti Hantib. lia. }
  assert (Hs1ge : NleS 1%N s1) by (hypNle2 Hmd Hmdb; goalNle2).
  assert (Hmeq : cn_owner b (N.pred T) = ((X - 1) + s1)%N) by (hypNle2 Hmd Hmdb; lia).
  assert (Hm1 : (1 <= cn_owner b (N.pred T))%N) by lia.
  pose proof (cn_cnt_le_grid b (N.pred (cn_len b (cn_owner b (N.pred T)))) a Hb Hab) as Hgrid0.
  rewrite <- HXdef in Hgrid0. hypNle2 Hgrid0 Hgrid2.
  pose proof (cn_cnt_le_split b (X - 1) s1 a) as Hsp. hypNeq2 Hsp Hspe.
  assert (Hdistr : (b * cn_cnt_le b (cn_owner b (N.pred T)) a)%N
                = (b * cn_cnt_le b (X - 1) a
                 + b * Nsum (X - 1) s1 (fun k => rep_cnt b (N.succ k) a))%N).
  { rewrite Hmeq, Hspe, N.mul_add_distr_l. reflexivity. }
  assert (HX1p : NleS 1%N X).
  { rewrite HXdef.
    pose proof (N.pow_nonzero b (N.pred (cn_len b (cn_owner b (N.pred T)))) Hb0) as Hpnz1.
    goalNle2. }
  pose proof (cn_tail_tsum_bound b (cn_owner b (N.pred T)) s1
    (cn_len b (cn_owner b (N.pred T))) X a Hb Hd1 HX1p Hs1ge
    (eq_refl : (cn_len b (cn_owner b (N.pred T))) = cn_len b (cn_owner b (N.pred T)))
    HXdef Hmeq Hmltpow Hab) as Htb. hypNle2 Htb Htb2.
  assert (HctT : (cn_total b (X - 1) <= T)%N).
  { hypNle2 Hmd Hmdb. hypNle2 Hmin0 Hmin0b.
    assert (Hmono2 : NleS (cn_total b (X - 1)) (cn_total b (N.pred (cn_owner b (N.pred T)))))
      by (apply cn_total_mono; goalNle2).
    hypNle2 Hmono2 Hmono2b. lia. }
  (* Linear closure: the tail digit-mass d*s1 is absorbed by T through the *)
  (* band-growth equality; only subtraction-free monomials reach lia.      *)
  hypNlt2 Hmlt0 Hmlt0b.
  assert (HltbX : ((X - 1) + s1 < b * X)%N) by (rewrite <- Hmeq; exact Hmlt0b).
  assert (Hs1b : (s1 + X <= b * X)%N) by lia.
  pose proof (cn_total_band_eq b (cn_len b (cn_owner b (N.pred T))) X s1
    Hb Hd1 HX1p Hs1ge HXdef HltbX) as Hgrow. hypNeq2 Hgrow Hgrow2.
  assert (HdX : NleS (cn_len b (cn_owner b (N.pred T))) X).
  { assert (H2pd : NleS (N.succ (N.pred (cn_len b (cn_owner b (N.pred T)))))
                         (N.pow 2 (N.pred (cn_len b (cn_owner b (N.pred T))))))
      by (apply Npow_ge_succ; goalNle2).
    rewrite Hcl1 in H2pd.
    pose proof (N.pow_le_mono_l 2%N b (N.pred (cn_len b (cn_owner b (N.pred T)))) Pb)
      as Hmono2.
    hypNle2 H2pd H2pd2.
    rewrite HXdef. goalNle2. }
  hypNle2 HdX HdXb.
  assert (HV2 : (2 * X <= b * X)%N)
    by (apply N.mul_le_mono_nonneg_r; [apply N.le_0_l | exact Pb]).
  assert (HV4 : (2 * (2 * X) <= b * (b * X))%N)
    by (apply N.mul_le_mono; [exact Pb | exact HV2]).
  assert (Hbs1 : (b * (s1 + X) <= b * (b * X))%N)
    by (apply N.mul_le_mono_nonneg_l; [apply N.le_0_l | exact Hs1b]).
  hypNle2 Hs1ge Hs1geb.
  hypNle2 HX1p HX1pb.
  hypNle2 Hmin0 Hmin0b.
  assert (HpredT : (N.pred T = T - 1)%N) by (symmetry; apply N.sub_1_r).
  rewrite Hmeq, HpredT in Hmin0b.
  goalNle2.
Defined.

Lemma Qdiv_inj_S : forall (x y d : Q), (0 < d)%Q -> QeqS (x / d) (y / d) -> QeqS x y.
Proof.
  intros x y d Hd Heq.
  assert (HdneQ : ~ d == 0).
  { intros E0. unfold Qlt in Hd. unfold Qeq in E0.
    cbn [Qnum Qden] in Hd, E0. lia. }
  assert (Hm1 : (x / d)%Q * d == x).
  { rewrite Qmult_comm. apply Qmult_div_r. exact HdneQ. }
  assert (Hm2 : (y / d)%Q * d == y).
  { rewrite Qmult_comm. apply Qmult_div_r. exact HdneQ. }
  rewrite Qmult_comm in Hm1. rewrite Qmult_comm in Hm2.
  assert (Hprop : x / d == y / d).
  { apply Qeq_bool_iff. destruct Heq. reflexivity. }
  assert (Hmulprop : d * (x / d) == d * (y / d)).
  { setoid_rewrite Hprop. reflexivity. }
  rewrite Hm1 in Hmulprop. rewrite Hm2 in Hmulprop.
  unfold QeqS. destruct (Qeq_bool x y) eqn:Eb.
  - exact (booleq_refl true).
  - exfalso. apply Qeq_eq_bool in Hmulprop. congruence.
Defined.

Definition cn_err (b T : N) : N :=
  20 * (b * b) * N.pow b (N.pred (cn_len b (cn_owner b (N.pred T)))).

Definition cn_modulus (b T : N) : Q :=
  inject_Z (Z.of_N (N.pred b * cn_err b T))
  / (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)).

Lemma cn_freq_identity : forall (b T cnt : N), NleS 1 T -> NleS 1 b ->
  QeqS (inject_Z (Z.of_N cnt) / inject_Z (Z.of_N T)
        - (1 # 1) / inject_Z (Z.of_N b))
       ((inject_Z (Z.of_N b) * inject_Z (Z.of_N cnt) - inject_Z (Z.of_N T))
        / (inject_Z (Z.of_N b) * inject_Z (Z.of_N T))).
Proof.
  intros b T cnt HT1 Hb1. hypNle2 HT1 Pt1. hypNle2 Hb1 Pb1.
  assert (HT0 : ~ inject_Z (Z.of_N T) == 0).
  { assert (Hpos : (0 < inject_Z (Z.of_N T))%Q)
      by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
    exact (Qnot_eq_sym 0%Q (inject_Z (Z.of_N T))
             (Qlt_not_eq 0%Q (inject_Z (Z.of_N T)) Hpos)). }
  assert (HB0 : ~ inject_Z (Z.of_N b) == 0).
  { assert (Hpos : (0 < inject_Z (Z.of_N b))%Q)
      by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
    exact (Qnot_eq_sym 0%Q (inject_Z (Z.of_N b))
             (Qlt_not_eq 0%Q (inject_Z (Z.of_N b)) Hpos)). }
  assert (HBT0 : ~ (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)) == 0).
  { intro H0.
    exact (HT0 (Qmult_integral_l (inject_Z (Z.of_N b)) (inject_Z (Z.of_N T)) HB0 H0)). }
  assert (Hid : (inject_Z (Z.of_N cnt) / inject_Z (Z.of_N T)
              - (1 # 1) / inject_Z (Z.of_N b))
  == (inject_Z (Z.of_N b) * inject_Z (Z.of_N cnt) - inject_Z (Z.of_N T))
     / (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)))
    by (field; repeat split; try assumption).
  unfold QeqS. destruct (Qeq_bool
    (inject_Z (Z.of_N cnt) / inject_Z (Z.of_N T) - (1 # 1) / inject_Z (Z.of_N b))
    ((inject_Z (Z.of_N b) * inject_Z (Z.of_N cnt) - inject_Z (Z.of_N T))
     / (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)))) eqn:E.
  - exact (booleq_refl true).
  - exfalso. apply Qeq_eq_bool in Hid. rewrite Hid in E. discriminate E.
Defined.

Lemma cn_total_lower_tier : forall (b k : N), NleS 2 b -> NleS 1 k ->
  NleS (k * tier_len b k) (cn_total b (N.pow b k - 1)%N).
Proof.
  intros b k Hb Hk1.
  pose proof (cn_total_tier b k Hb Hk1) as Ht. hypNeq2 Ht Et.
  rewrite Et. unfold tier_digits. goalNle2.
Defined.

Lemma cn_sandwich_Z : forall (b a T : N), NleS 2 b -> NltS a b -> NleS 1 T ->
  prod (ZleS ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a)))
              ((Z.of_N T) + (Z.of_N (cn_err b T))))
       (ZleS ((Z.of_N T) - (Z.of_N (N.pred b)) * (Z.of_N (cn_err b T)))
             ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a)))).
Proof.
  intros b a T Hb Hab HT1. hypNle2 Hb Pb. hypNlt2 Hab Pab. hypNle2 HT1 Pt1.
  assert (Hb0 : b <> 0%N) by lia.
  pose proof (cn_sandwich_upper b a T Hb Hab HT1) as Hu. hypNle2 Hu Hu2.
  assert (HZU : ZleS ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a)))
                     ((Z.of_N T) + (Z.of_N (cn_err b T)))).
  { pose proof (proj1 (N2Z.inj_le (b * digit_count (cn_stream b) T a)
                                  (T + cn_err b T)) Hu2) as Hz.
    rewrite N2Z.inj_mul, (N2Z.inj_add T (cn_err b T)) in Hz. goalZle2. }
  pose proof (digit_count_sum (cn_stream b) b T
    (fun p Hp => cn_stream_lt b p Hb)) as Hcons. hypNeq2 Hcons Econ.
  assert (Hpt : forall a' : N, NltS a' b ->
    NleS (b * digit_count (cn_stream b) T a') (T + cn_err b T)).
  { intros a' Ha'. apply (cn_sandwich_upper b a' T Hb Ha' HT1). }
  assert (Hltab : NltS a b) by exact Hab.
  assert (Hsplit : Nsum 0%N b (fun a' => digit_count (cn_stream b) T a')
      = (Nsum 0%N a (fun a' => digit_count (cn_stream b) T a')
       + (digit_count (cn_stream b) T a
       + Nsum (N.succ a) (b - N.succ a) (fun a' => digit_count (cn_stream b) T a')))%N).
  { assert (Hb1 : b = (a + (b - a))%N) by lia.
    assert (Hb2 : (b - a)%N = (1 + (b - a - 1))%N) by lia.
    assert (Hb3 : (b - a - 1)%N = (b - N.succ a)%N) by lia.
    rewrite Hb1 at 1.
    pose proof (Nsum_split 0%N a (b - a) (fun a' => digit_count (cn_stream b) T a')) as H1.
    hypNeq2 H1 E1. rewrite E1, N.add_0_l.
    rewrite Hb2.
    pose proof (Nsum_split a 1 (b - a - 1) (fun a' => digit_count (cn_stream b) T a')) as H2.
    hypNeq2 H2 E2. rewrite E2.
    change (Nsum a 1%N (fun a' => digit_count (cn_stream b) T a'))
      with (digit_count (cn_stream b) T (a + 0%N)).
    rewrite N.add_0_r, N.add_1_r, Hb3. reflexivity. }
  assert (Hsideeq : (a * (T + cn_err b T) + (b - N.succ a) * (T + cn_err b T))%N
                  = ((N.pred b) * (T + cn_err b T))%N).
  { assert (Hcnt : (a + (b - N.succ a))%N = (N.pred b)%N) by lia.
    rewrite <- Hcnt. rewrite N.mul_add_distr_r. reflexivity. }
  assert (Hmul : (b * T)%N
   = (b * digit_count (cn_stream b) T a
    + (b * Nsum 0%N a (fun a' => digit_count (cn_stream b) T a')
     + b * Nsum (N.succ a) (b - N.succ a) (fun a' => digit_count (cn_stream b) T a')))%N).
  { rewrite <- Econ at 1.
    rewrite Hsplit.
    rewrite N.mul_add_distr_l, N.mul_add_distr_l. lia. }
  assert (Hpre : (b * Nsum 0%N a (fun a' => digit_count (cn_stream b) T a'))%N
              <= (a * (T + cn_err b T))%N).
  { pose proof (Nsum_mul_l b a 0%N (fun a' => digit_count (cn_stream b) T a')) as Hmp.
    hypNeq2 Hmp Emp. rewrite Emp.
    pose proof (Nsum_const 0%N a (T + cn_err b T)) as Hc1. hypNeq2 Hc1 Ec1.
    rewrite <- Ec1.
    assert (Hprem : forall k : N, NltS k a ->
      NleS (b * digit_count (cn_stream b) T (0 + k)) (T + cn_err b T)).
    { intros k Hk. hypNlt2 Hk Hka.
      assert (Hkb : NltS k b) by goalNlt2.
      exact (Hpt k Hkb). }
    pose proof (Nsum_le a 0%N (fun a' => b * digit_count (cn_stream b) T a')
      (fun _ => T + cn_err b T) Hprem) as Hle.
    hypNle2 Hle Hle2. exact Hle2. }
  assert (Hsuf : (b * Nsum (N.succ a) (b - N.succ a) (fun a' => digit_count (cn_stream b) T a'))%N
              <= ((b - N.succ a) * (T + cn_err b T))%N).
  { pose proof (Nsum_mul_l b (b - N.succ a) (N.succ a) (fun a' => digit_count (cn_stream b) T a')) as Hms.
    hypNeq2 Hms Ems. rewrite Ems.
    pose proof (Nsum_const 0%N (b - N.succ a) (T + cn_err b T)) as Hc2. hypNeq2 Hc2 Ec2.
    rewrite <- Ec2.
    assert (Hsufm : forall k : N, NltS k (b - N.succ a) ->
      NleS (b * digit_count (cn_stream b) T (N.succ a + k)) (T + cn_err b T)).
    { intros k Hk. hypNlt2 Hk Pk.
      assert (Hkb : NltS (N.succ a + k) b) by goalNlt2.
      exact (Hpt (N.succ a + k) Hkb). }
    pose proof (Nsum_le (b - N.succ a) (N.succ a) (fun a' => b * digit_count (cn_stream b) T a')
      (fun _ => T + cn_err b T) Hsufm) as Hle.
    hypNle2 Hle Hle2. exact Hle2. }
  assert (Hmulle : NleS (b * T)
    (b * digit_count (cn_stream b) T a
     + (N.pred b) * (T + cn_err b T))).
  { rewrite Hmul, <- Hsideeq.
    goalNle2. }
  hypNle2 Hmulle Hmulleb.
  pose proof (proj1 (N2Z.inj_le (b * T)
    (b * digit_count (cn_stream b) T a + (N.pred b) * (T + cn_err b T))) Hmulleb) as Hzl.
  rewrite (N2Z.inj_mul b T) in Hzl.
  rewrite (N2Z.inj_add (b * digit_count (cn_stream b) T a)
    ((N.pred b) * (T + cn_err b T))) in Hzl.
  rewrite (N2Z.inj_mul b (digit_count (cn_stream b) T a)) in Hzl.
  rewrite (N2Z.inj_mul (N.pred b) (T + cn_err b T)) in Hzl.
  rewrite (N2Z.inj_add T (cn_err b T)) in Hzl.
  assert (Hpb1 : NleS 1%N (N.pred b)) by goalNle2.
  hypNle2 Hpb1 Hpb1b.
  assert (HZl : ZleS ((Z.of_N T) - (Z.of_N (N.pred b)) * (Z.of_N (cn_err b T)))
                     ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a)))).
  { goalZle2N. }
  split; [exact HZU | exact HZl].
Defined.

Ltac hypZle2 H P :=
  match type of H with
  | ZleS ?x ?y => assert (P : (x <= y)%Z) by (apply Z.leb_le; destruct H; reflexivity)
  end.

(* inject_Z distributes over Z multiplication and subtraction at the       *)
(* rational level (sign case resolved by constructor reduction); used to   *)
(* cast the Q-level sandwich forms onto inj_div_le_S's Z-inject shapes.    *)
Lemma inject_Z_mul_eq : forall x y : Z, Qeq (inject_Z (x * y)) (inject_Z x * inject_Z y).
Proof.
  intros x y. unfold Qeq, inject_Z, Qmult. cbn [Qnum Qden]. lia.
Defined.

Lemma inject_Z_sub_eq : forall x y : Z, Qeq (inject_Z x - inject_Z y) (inject_Z (x - y)).
Proof.
  intros x y. destruct y as [| p | p];
    unfold Qminus, Qplus, Qopp, Qeq, inject_Z; cbn [Qnum Qden]; lia.
Defined.

Lemma qfrac_cast : forall x1 x2 y : Z,
  Qeq ((inject_Z x1 * inject_Z x2 - inject_Z y) / (inject_Z x1 * inject_Z x2))
      (inject_Z (x1 * x2 - y) / inject_Z (x1 * x2)).
Proof.
  intros x1 x2 y.
  rewrite <- (inject_Z_mul_eq x1 x2).
  setoid_rewrite (inject_Z_sub_eq (x1 * x2) y).
  apply Qeq_refl.
Defined.

Lemma cn_freq_bound : forall (b a T : N), NleS 2 b -> NltS a b -> NleS 1 T ->

  QleS (Qabs (inject_Z (Z.of_N (digit_count (cn_stream b) T a)) / inject_Z (Z.of_N T)
             - (1 # 1) / inject_Z (Z.of_N b)))
       (inject_Z (Z.of_N (N.pred b * cn_err b T))
        / (inject_Z (Z.of_N b) * inject_Z (Z.of_N T))).
Proof.
  intros b a T Hb Hab HT1. hypNle2 Hb Pb. hypNlt2 Hab Pab. hypNle2 HT1 Pt1.
  pose proof (cn_sandwich_Z b a T Hb Hab HT1) as H2. destruct H2 as [HZU HZL].
  hypZle2 HZU HZU2. hypZle2 HZL HZL2.
  assert (Hpb1 : NleS 1%N (N.pred b)) by goalNle2.
  hypNle2 Hpb1 Hpb1b.
  assert (HTpos : (0 < inject_Z (Z.of_N T))%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (Hbpos : (0 < inject_Z (Z.of_N b))%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (HDpos : (0 < inject_Z (Z.of_N b) * inject_Z (Z.of_N T))%Q)
    by (apply Qmult_lt_0_compat; assumption).
  assert (Hbne : inject_Z (Z.of_N b) <> 0%Q).
  { intro E0. unfold inject_Z in E0. injection E0 as E1. lia. }
  assert (Hd1 : NleS 1%N (cn_len b (cn_owner b (N.pred T)))) by apply cn_len_pos.
  assert (Hb1 : NleS 1%N b) by goalNle2.
  pose proof (cn_freq_identity b T (digit_count (cn_stream b) T a) HT1 Hb1) as Hid.
  assert (Hidp : (inject_Z (Z.of_N (digit_count (cn_stream b) T a)) / inject_Z (Z.of_N T)
                - (1 # 1) / inject_Z (Z.of_N b))
  == (inject_Z (Z.of_N b) * inject_Z (Z.of_N (digit_count (cn_stream b) T a)) - inject_Z (Z.of_N T))
     / (inject_Z (Z.of_N b) * inject_Z (Z.of_N T))).
  { apply Qeq_bool_iff. destruct Hid. reflexivity. }
  assert (Hn1 : (cn_err b T <= N.pred b * cn_err b T)%N) by nia.
  assert (Hcerr : (Z.of_N (cn_err b T) <= Z.of_N (N.pred b * cn_err b T))%Z).
  { apply (proj1 (N2Z.inj_le (cn_err b T) (N.pred b * cn_err b T))). exact Hn1. }
  pose proof (N2Z.inj_mul (N.pred b) (cn_err b T)) as Hinjmul.
  assert (Hzpb0 : (0 <= Z.of_N (N.pred b))%Z)
    by (apply (proj1 (N2Z.inj_le 0%N (N.pred b))); lia).
  assert (Hzerr0 : (0 <= Z.of_N (cn_err b T))%Z)
    by (apply (proj1 (N2Z.inj_le 0%N (cn_err b T))); nia).
  assert (HmidupA : QleS (inject_Z ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a))
                          - (Z.of_N T)) / inject_Z ((Z.of_N b) * (Z.of_N T)))
                       (inject_Z (Z.of_N (N.pred b * cn_err b T))
                        / inject_Z ((Z.of_N b) * (Z.of_N T))))
    by (apply (inj_div_le_S ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a)) - (Z.of_N T))
                            (Z.of_N (N.pred b * cn_err b T))
                            ((Z.of_N b) * (Z.of_N T))); [nia | goalZle2]).
  assert (Hmidlo : QleS (inject_Z (- (Z.of_N (N.pred b * cn_err b T)))
                          / inject_Z ((Z.of_N b) * (Z.of_N T)))
                       (inject_Z ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a))
                        - (Z.of_N T)) / inject_Z ((Z.of_N b) * (Z.of_N T))))
    by (apply (inj_div_le_S (- (Z.of_N (N.pred b * cn_err b T)))
                            ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a)) - (Z.of_N T))
                            ((Z.of_N b) * (Z.of_N T))); [nia | goalZle2]).
  assert (Hnmu : QleS (inject_Z (- (Z.of_N (N.pred b * cn_err b T)))
                         / inject_Z ((Z.of_N b) * (Z.of_N T)))
                       (inject_Z (Z.of_N (N.pred b * cn_err b T))
                        / inject_Z ((Z.of_N b) * (Z.of_N T))))
    by (apply (inj_div_le_S (- (Z.of_N (N.pred b * cn_err b T)))
                            (Z.of_N (N.pred b * cn_err b T))
                            ((Z.of_N b) * (Z.of_N T))); [nia | goalZle2]).
  assert (Hchain : QleS (inject_Z (- (Z.of_N (N.pred b * cn_err b T)))
                            / inject_Z ((Z.of_N b) * (Z.of_N T)))
                       (inject_Z ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a))
                        - (Z.of_N T)) / inject_Z ((Z.of_N b) * (Z.of_N T))))
    by exact Hmidlo.
  assert (Hchainp : ((inject_Z (- (Z.of_N (N.pred b * cn_err b T)))
                       / inject_Z ((Z.of_N b) * (Z.of_N T)))
                  <= (inject_Z ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a))
                    - (Z.of_N T)) / inject_Z ((Z.of_N b) * (Z.of_N T))))%Q)
    by (apply Qle_bool_iff; destruct Hchain; reflexivity).
  assert (Hmidup : ((inject_Z ((Z.of_N b) * (Z.of_N (digit_count (cn_stream b) T a))
                   - (Z.of_N T)) / inject_Z ((Z.of_N b) * (Z.of_N T)))
                  <= (inject_Z (Z.of_N (N.pred b * cn_err b T))
                   / inject_Z ((Z.of_N b) * (Z.of_N T))))%Q)
    by (apply Qle_bool_iff; destruct HmidupA; reflexivity).
  assert (HzneD : ~ inject_Z (Z.of_N b * Z.of_N T) == 0).
  { apply Qnot_eq_sym. apply Qlt_not_eq. unfold Qlt, inject_Z. cbn [Qnum Qden]. nia. }
  assert (Hmunegeq : (- (inject_Z (Z.of_N (N.pred b * cn_err b T))
                          / inject_Z (Z.of_N b * Z.of_N T)))
                    == (inject_Z (- (Z.of_N (N.pred b * cn_err b T)))
                       / inject_Z (Z.of_N b * Z.of_N T))).
  { setoid_rewrite (inject_Z_opp (Z.of_N (N.pred b * cn_err b T))).
    field. repeat split; try assumption. }
  assert (Hle : ((Qabs (inject_Z (Z.of_N (digit_count (cn_stream b) T a)) / inject_Z (Z.of_N T)
                   - (1 # 1) / inject_Z (Z.of_N b)))
              <= (inject_Z (Z.of_N (N.pred b * cn_err b T))
                / (inject_Z (Z.of_N b) * inject_Z (Z.of_N T))))%Q).
  { destruct (Qlt_le_dec 0 (inject_Z (Z.of_N (digit_count (cn_stream b) T a)) / inject_Z (Z.of_N T)
                        - (1 # 1) / inject_Z (Z.of_N b))) as [Hpf | Hnf].
    - (* A ≥ 0：分子积/减法/分母积逐段 cast 进 inject_Z 后恰为 Hmidup。
         inject_Z_mul_eq 陈述为 inject_Z(x*y) == inject_Z x * inject_Z y，
         故两处积 cast 须用 <- 方向（展开形压回 inject_Z 形）；
         qfrac_cast 在此不合：其分母积是 x1·x2=b·dc，而本目标分母是 b·T。 *)
      setoid_rewrite (Qabs_pos _ (Qlt_le_weak _ _ Hpf)).
      setoid_rewrite Hidp.
      setoid_rewrite <- (inject_Z_mul_eq (Z.of_N b) (Z.of_N (digit_count (cn_stream b) T a))).
      setoid_rewrite (inject_Z_sub_eq (Z.of_N b * Z.of_N (digit_count (cn_stream b) T a)) (Z.of_N T)).
      setoid_rewrite <- (inject_Z_mul_eq (Z.of_N b) (Z.of_N T)).
      exact Hmidup.
    - (* A ≤ 0：同款三段 cast；负号经 Hwopp 搬进分子，再按 Hmidup 同款
         inj_div_le_S 路线自 HZL2 落地（lra 不吃分母含原子的分式） *)
      setoid_rewrite (Qabs_neg _ Hnf).
      setoid_rewrite Hidp.
      setoid_rewrite <- (inject_Z_mul_eq (Z.of_N b) (Z.of_N (digit_count (cn_stream b) T a))).
      setoid_rewrite (inject_Z_sub_eq (Z.of_N b * Z.of_N (digit_count (cn_stream b) T a)) (Z.of_N T)).
      setoid_rewrite <- (inject_Z_mul_eq (Z.of_N b) (Z.of_N T)).
      assert (Hwopp : (-(inject_Z (Z.of_N b * Z.of_N (digit_count (cn_stream b) T a) - Z.of_N T)
                          / inject_Z (Z.of_N b * Z.of_N T)))
                       == (inject_Z (- (Z.of_N b * Z.of_N (digit_count (cn_stream b) T a) - Z.of_N T))
                          / inject_Z (Z.of_N b * Z.of_N T))).
      { setoid_rewrite (inject_Z_opp (Z.of_N b * Z.of_N (digit_count (cn_stream b) T a) - Z.of_N T)).
        field. repeat split; try assumption. }
      setoid_rewrite Hwopp.
      assert (Hneg2 : QleS (inject_Z (- (Z.of_N b * Z.of_N (digit_count (cn_stream b) T a) - Z.of_N T))
                              / inject_Z (Z.of_N b * Z.of_N T))
                             (inject_Z (Z.of_N (N.pred b * cn_err b T))
                              / inject_Z (Z.of_N b * Z.of_N T)))
        by (apply (inj_div_le_S (- (Z.of_N b * Z.of_N (digit_count (cn_stream b) T a) - Z.of_N T))
                  (Z.of_N (N.pred b * cn_err b T))
                  (Z.of_N b * Z.of_N T)); [nia | goalZle2]).
      apply Qle_bool_iff. destruct Hneg2. reflexivity. }
  unfold QleS. destruct (Qle_bool (Qabs
    (inject_Z (Z.of_N (digit_count (cn_stream b) T a)) / inject_Z (Z.of_N T) - (1 # 1) / inject_Z (Z.of_N b)))
    (inject_Z (Z.of_N (N.pred b * cn_err b T)) / (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)))) eqn:E.
  - exact (booleq_refl true).
  - exfalso. assert (Hbt : Qle_bool (Qabs
      (inject_Z (Z.of_N (digit_count (cn_stream b) T a)) / inject_Z (Z.of_N T)
      - (1 # 1) / inject_Z (Z.of_N b)))
      (inject_Z (Z.of_N (N.pred b * cn_err b T))
       / (inject_Z (Z.of_N b) * inject_Z (Z.of_N T))) = true)
      by (apply Qle_bool_iff; exact Hle).
    rewrite Hbt in E. discriminate E.
Defined.

Lemma cn_modulus_pos : forall b T : N, NleS 2 b -> NleS 1 T -> (0 < cn_modulus b T)%Q.
Proof.
  intros b T Hb HT1. hypNle2 Hb Pb. hypNle2 HT1 Pt1.
  unfold cn_modulus.
  assert (Hb0 : b <> 0%N) by lia.
  assert (HTpos : (0 < inject_Z (Z.of_N T))%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (Hbpos : (0 < inject_Z (Z.of_N b))%Q) by (unfold Qlt, inject_Z; cbn [Qnum Qden]; lia).
  assert (HDpos : (0 < inject_Z (Z.of_N b) * inject_Z (Z.of_N T))%Q)
    by (apply Qmult_lt_0_compat; assumption).
  assert (Hpbn : NleS 1%N (N.pred b)) by goalNle2. hypNle2 Hpbn Hpbn2.
  assert (Hpowge1 : (1 <= N.pow b (N.pred (cn_len b (cn_owner b (N.pred T)))))%N)
    by (pose proof (N.pow_nonzero b (N.pred (cn_len b (cn_owner b (N.pred T)))) Hb0)
        as Hpnz; lia).
  assert (Hp1n : (1 <= N.pred b * cn_err b T)%N) by (unfold cn_err; nia).
  assert (HZp : (1 <= Z.of_N (N.pred b * cn_err b T))%Z)
    by (apply (proj1 (N2Z.inj_le 1%N (N.pred b * cn_err b T))); exact Hp1n).
  assert (Hposn : (0 < inject_Z (Z.of_N (N.pred b * cn_err b T)))%Q).
  { unfold Qlt, inject_Z. cbn [Qnum Qden].
    pose proof (proj1 (N2Z.inj_le 1 (N.pred b * cn_err b T)) Hp1n) as Hzp.
    cbn [Qnum Qden] in Hzp. lia. }
  assert (Hone : (Qinv (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)))
              * (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)) == 1).
  { rewrite Qmult_comm. apply Qmult_inv_r.
    apply Qnot_eq_sym. apply Qlt_not_eq. exact HDpos. }
  assert (Hqi : (0 < Qinv (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)))%Q)
    by (apply Qinv_lt_0_compat; exact HDpos).
  apply (Qmult_lt_0_compat (inject_Z (Z.of_N (N.pred b * cn_err b T)))
    (Qinv (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)))).
  - exact Hposn.
  - exact Hqi.
Defined.

(* -- *)
(* 8. Local Minimal Modulus-Normality Record (unification-registered)        *)
(* -- *)

Module CbINM.
Record IsNormalWithModulus (b : N) (digits : N -> N) : Set := mkIsNormalWithModulus {
  inm_mod : N -> Q;
  inm_mod_pos : forall T : N, NleS 1 T -> (0 < inm_mod T)%Q;
  inm_digit : forall (a T : N), NltS a b -> NleS 1 T ->
    QleS (Qabs (inject_Z (Z.of_N (digit_count digits T a)) / inject_Z (Z.of_N T)
              - (1 # 1) / inject_Z (Z.of_N b)))
          (inm_mod T)
}.
End CbINM.

Theorem champernowne_normal_with_modulus : forall b : N, NleS 2 b ->
  CbINM.IsNormalWithModulus b (cn_stream b).
Proof.
  intros b Hb.
  apply (CbINM.mkIsNormalWithModulus b (cn_stream b) (cn_modulus b)).
  - intros T HT1. apply cn_modulus_pos; assumption.
  - intros a T Ha HT1. apply cn_freq_bound; assumption.
Defined.



(* [Z.pos p # Z.pos q] is the same rational as the inj-div form; pure     *)
(* constructor reduction, no field reasoning.                             *)
Lemma qmake_pos_div_eq : forall (p q : positive),
  Qeq (Z.pos p # q) (inject_Z (Z.pos p) / inject_Z (Z.pos q)).
Proof.
  intros p q. unfold Qeq, inject_Z, Qdiv, Qmult, Qinv.
  cbn [Qnum Qden]. lia.
Defined.

Definition cn_conv_d0 (b q : N) : N := (20 * q * b * b * b + 1)%N.

Definition cn_conv_threshold (b q : N) : N :=
  cn_total b (N.pow b (N.pred (cn_conv_d0 b q)) - 1)%N + 1%N.

Lemma cn_modulus_converges : forall (b : N) (p q : positive), NleS 2 b ->
  forall T : N, NleS (cn_conv_threshold b (N.pos q)) T ->
  QleS (cn_modulus b T) ((Z.pos p) # q).
Proof.
  intros b p q Hb T HTth. hypNle2 Hb Pb. hypNle2 HTth HTth2.
  unfold cn_conv_threshold in HTth2.
  assert (HT1 : NleS 1%N T).
  { pose proof (cn_total_ge b (N.pow b (N.pred (cn_conv_d0 b (N.pos q))) - 1)) as Hg.
    hypNle2 Hg Hg2. goalNle2. }
  hypNle2 HT1 HT1b.
  pose proof (cn_owner_props b (N.pred T) Hb) as Hown.
  destruct Hown as [Hgt Hmin].
  assert (HsT : N.succ (N.pred T) = T) by lia.
  assert (Hmpos : NleS 1%N (cn_owner b (N.pred T))) by apply cn_owner_pos.
  assert (Hb0 : b <> 0%N) by lia.
  assert (Hd1 : NleS 1%N (cn_len b (cn_owner b (N.pred T)))) by apply cn_len_pos.
  assert (Hdge : NleS (cn_conv_d0 b (N.pos q)) (cn_len b (cn_owner b (N.pred T)))).
  { apply cn_len_ge.
    - exact Hb.
    - unfold cn_conv_d0. goalNle2.
    - assert (HX01 : NleS 1%N (N.pow b (N.pred (cn_conv_d0 b (N.pos q)))))
        by (pose proof (N.pow_nonzero b (N.pred (cn_conv_d0 b (N.pos q))) Hb0); goalNle2).
      assert (Hthr : NleS (N.pow b (N.pred (cn_conv_d0 b (N.pos q))) - 1) (N.pred T)).
      { pose proof (cn_total_ge b (N.pow b (N.pred (cn_conv_d0 b (N.pos q))) - 1)) as Htg.
        hypNle2 Htg Htgb. unfold cn_conv_threshold in HTth2. goalNle2. }
      destruct (N.leb (cn_owner b (N.pred T)) (N.pow b (N.pred (cn_conv_d0 b (N.pos q))) - 1)) eqn:Ec.
      + exfalso.
        assert (Ecle : NleS (cn_owner b (N.pred T))
                          (N.pow b (N.pred (cn_conv_d0 b (N.pos q))) - 1)).
        { unfold NleS. rewrite Ec. exact (booleq_refl true). }
        hypNlt2 Hgt Pgt.
        pose proof (cn_total_ge b (cn_owner b (N.pred T))) as Htg2.
        pose proof (cn_total_mono b (cn_owner b (N.pred T))
          (N.pow b (N.pred (cn_conv_d0 b (N.pos q))) - 1) Ecle) as Hmono.
        hypNle2 Htg2 Htg2b. hypNle2 Hmono Hmono2. hypNle2 Hthr Hthrb. lia.
      + apply N.leb_gt in Ec. goalNle2. }
  hypNle2 Hmpos Hm1.
  assert (Hmin0 : NleS (cn_total b (N.pred (cn_owner b (N.pred T)))) (N.pred T)).
  { destruct (N.eq_dec (cn_owner b (N.pred T)) 1%N) as [Em1 | Ene].
    - rewrite Em1.
      assert (Hp1 : N.pred 1%N = 0%N) by reflexivity.
      rewrite Hp1.
      assert (Hz : cn_total b 0%N = 0%N) by reflexivity.
      rewrite Hz. goalNle2.
    - assert (Hpm1 : NleS 1%N (N.pred (cn_owner b (N.pred T)))) by goalNle2.
      assert (Hpmlt : NltS (N.pred (cn_owner b (N.pred T))) (cn_owner b (N.pred T))) by goalNlt2.
      apply (Hmin (N.pred (cn_owner b (N.pred T))) Hpm1 Hpmlt). }
  assert (Hs1pd : (N.succ (N.pred (cn_len b (cn_owner b (N.pred T))))) = (cn_len b (cn_owner b (N.pred T)))).
  { destruct (cn_len b (cn_owner b (N.pred T))) eqn:Ed.
    - hypNle2 Hd1 Hd1b. lia.
    - hypNle2 Hd1 Hd1b. apply N.succ_pred_pos. lia. }
  assert (Hq1t : NleS 1%N (N.pos q)) by goalNle2.
  hypNle2 Hq1t Hq1tb.
  assert (Hcl2 : NleS 2%N (cn_len b (cn_owner b (N.pred T)))).
  { assert (Hd02 : NleS 2%N (cn_conv_d0 b (N.pos q))).
    { unfold cn_conv_d0. goalNle2N. }
    hypNle2 Hd02 Hd02b. hypNle2 Hdge Hdgeb. goalNle2. }
  assert (Hclppd : (N.succ (N.pred (N.pred (cn_len b (cn_owner b (N.pred T)))))) = (N.pred (cn_len b (cn_owner b (N.pred T))))).
  { destruct (cn_len b (cn_owner b (N.pred T))) as [| n0] eqn:Ed.
    - hypNle2 Hd1 Hd1b. lia.
    - assert (Hpos : (0 < N.pred (N.pos n0))%N).
      { destruct n0 as [q1 | q2 | ].
        - reflexivity.
        - reflexivity.
        - exfalso. hypNle2 Hcl2 Hcl2b. lia. }
      apply N.succ_pred_pos. exact Hpos. }
  assert (HX : (N.pow b (N.pred (cn_len b (cn_owner b (N.pred T)))))%N
            = (b * N.pow b (N.pred (N.pred (cn_len b (cn_owner b (N.pred T))))))%N).
  { rewrite <- Hclppd at 1.
    rewrite (N.pow_succ_r b (N.pred (N.pred (cn_len b (cn_owner b (N.pred T)))))
      (N.le_0_l (N.pred (N.pred (cn_len b (cn_owner b (N.pred T))))))). reflexivity. }
  assert (Hpdeq : (N.pred (cn_conv_d0 b (N.pos q)))%N = (20 * (N.pos q) * b * b * b)%N).
  { unfold cn_conv_d0. rewrite N.add_1_r. apply N.pred_succ. }
  assert (Hd3 : NleS 3%N (cn_conv_d0 b (N.pos q))).
  { unfold cn_conv_d0. goalNle2N. }
  assert (Hpdge : NleS (20 * (N.pos q) * b * b * b) (N.pred (cn_conv_d0 b (N.pos q))))
    by (rewrite Hpdeq; goalNle2).
  assert (Hpdmono : NleS (N.pred (cn_conv_d0 b (N.pos q))) (N.pred (cn_len b (cn_owner b (N.pred T))))).
  { rewrite Hpdeq. hypNle2 Hdge Hdgeb.
    pose proof Hdgeb as Hb2. unfold cn_conv_d0 in Hb2. rewrite N.add_1_r in Hb2.
    rewrite <- Hs1pd in Hb2. apply N.succ_le_mono in Hb2. goalNle2. }
  assert (Hpdged : NleS (20 * (N.pos q) * b * b * b) (N.pred (cn_len b (cn_owner b (N.pred T)))))
    by (hypNle2 Hpdge Hpdgeb; hypNle2 Hpdmono Hpdmonob; goalNle2).
  assert (Hmd : NleS (N.pow b (N.pred (cn_len b (cn_owner b (N.pred T))))) (cn_owner b (N.pred T))).
  { destruct (N.leb (N.pow b (N.pred (cn_len b (cn_owner b (N.pred T))))) (cn_owner b (N.pred T))) eqn:Ec.
    - unfold NleS. rewrite Ec. exact (booleq_refl true).
    - exfalso. apply N.leb_gt in Ec.
      hypNle2 Hd1 Hd1b. hypNle2 Hcl2 Hcl2b.
      assert (Ec2 : NltS (cn_owner b (N.pred T))
                          (N.pow b (N.pred (cn_len b (cn_owner b (N.pred T)))))) by goalNlt2.
      assert (Hpm1 : NleS 1%N (N.pred (cn_len b (cn_owner b (N.pred T))))) by goalNle2.
      pose proof (cn_len_anti b (cn_owner b (N.pred T))
        (N.pred (cn_len b (cn_owner b (N.pred T)))) Hb Hpm1 Ec2) as Ha.
      hypNle2 Ha Ha2. lia. }
  assert (HctT2 : (cn_total b (N.pow b (N.pred (cn_len b (cn_owner b (N.pred T)))) - 1) <= T)%N).
  { hypNle2 Hmd Hmdb2. hypNle2 Hmin0 Hmin0b2.
    assert (Hmono3 : NleS (cn_total b (N.pow b (N.pred (cn_len b (cn_owner b (N.pred T)))) - 1))
                           (cn_total b (N.pred (cn_owner b (N.pred T)))))
      by (apply cn_total_mono; goalNle2).
    hypNle2 Hmono3 Hmono3b. lia. }
  assert (Htblower : NleS ((N.pred (cn_len b (cn_owner b (N.pred T))))
                          * ((b - 1) * N.pow b (N.pred (N.pred (cn_len b (cn_owner b (N.pred T))))))) T).
  { hypNle2 Hcl2 Hcl2b.
    assert (Hpm1 : NleS 1%N (N.pred (cn_len b (cn_owner b (N.pred T))))) by goalNle2.
    pose proof (cn_total_lower_tier b (N.pred (cn_len b (cn_owner b (N.pred T)))) Hb Hpm1) as Hlow.
    unfold tier_len in Hlow.
    hypNle2 Hlow Hlowb. goalNle2. }
  remember (b ^ N.pred (N.pred (cn_len b (cn_owner b (N.pred T))))) as Bq eqn:EBq.
  assert (HchN : NleS ((N.pred b) * cn_err b T * (N.pos q)) ((N.pos p) * (b * T))).
  { unfold cn_err. rewrite HX.
    assert (Hpb2 : NleS (N.pred b) b) by goalNle2.
    assert (Hb1p : NleS 1%N (b - 1)) by goalNle2.
    assert (Hp1p : NleS 1%N (N.pos p)) by goalNle2.
    assert (Hpdg : NleS (20 * (N.pos q) * b * b * b) (N.pred (cn_len b (cn_owner b (N.pred T)))))
      by exact Hpdged.
    hypNle2 Hpb2 Pb2b. hypNle2 Hb1p Hb1pb. hypNle2 Hp1p Hp1pb. hypNle2 Hpdg Hpdgb.
    remember (N.pred (cn_len b (cn_owner b (N.pred T)))) as Lv eqn:ELv.
    hypNle2 Htblower Htblb.
    assert (Hq1 : (1 <= N.pos q)%N) by exact Hq1tb.
    assert (Hb11 : (1 <= b - 1)%N) by exact Hb1pb.
    assert (Hbp1 : (1 <= (b - 1) * N.pos p)%N) by nia.
    assert (Ht1 : (N.pred b * (20 * (b * b) * (b * Bq)) * N.pos q
                    <= b * (20 * N.pos q * b * b * b) * ((b - 1) * Bq))%N) by nia.
    assert (Ht2 : (b * (20 * N.pos q * b * b * b) * ((b - 1) * Bq)
                    <= b * (Lv * ((b - 1) * Bq)))%N) by nia.
    assert (Ht3 : (b * (Lv * ((b - 1) * Bq)) <= N.pos p * (b * T))%N) by nia.
    assert (Hfin : (N.pred b * (20 * (b * b) * (b * Bq)) * N.pos q
                     <= N.pos p * (b * T))%N)
      by exact (N.le_trans _ _ _ Ht1 (N.le_trans _ _ _ Ht2 Ht3)).
    assert (Hleb : (N.leb (N.pred b * (20 * (b * b) * (b * Bq)) * N.pos q)
                          (N.pos p * (b * T))) = true).
    { apply (proj2 (N.leb_le _ _)). exact Hfin. }
    unfold NleS. rewrite Hleb. exact (booleq_refl true). }
  assert (HZc : ZleS (Z.of_N ((N.pred b) * cn_err b T * (N.pos q)))
                     (Z.of_N ((N.pos p) * (b * T))))
    by (hypNle2 HchN HchNb;
        pose proof (proj1 (N2Z.inj_le ((N.pred b) * cn_err b T * (N.pos q))
                                       ((N.pos p) * (b * T))) HchNb) as HchZb;
        goalZle2).
  assert (HbTne : ~ inject_Z (Z.of_N (b * T)) == 0).
  { apply Qnot_eq_sym; apply Qlt_not_eq. unfold Qlt, inject_Z. cbn. nia. }
  assert (Hqne : ~ inject_Z (Z.of_N (N.pos q)) == 0).
  { apply Qnot_eq_sym; apply Qlt_not_eq. unfold Qlt, inject_Z. cbn. lia. }
  assert (HDne2 : ~ (inject_Z (Z.of_N (b * T)) * inject_Z (Z.of_N (N.pos q))) == 0).
  { intro Hc. apply Hqne.
    exact (Qmult_integral_l (inject_Z (Z.of_N (b * T))) (inject_Z (Z.of_N (N.pos q))) HbTne Hc). }
  assert (HBD0 : ~ (inject_Z (Z.of_N b) * inject_Z (Z.of_N T)) == 0).
  { apply Qnot_eq_sym; apply Qlt_not_eq. unfold Qlt, inject_Z. cbn. nia. }
  assert (HWQ0 : ~ inject_Z (Z.of_N ((b * T) * (N.pos q))) == 0).
  { apply Qnot_eq_sym; apply Qlt_not_eq. unfold Qlt, inject_Z. cbn. nia. }
  assert (Hzq : ~ inject_Z (Z.pos q) == 0).
  { apply Qnot_eq_sym; apply Qlt_not_eq. unfold Qlt, inject_Z. cbn [Qnum Qden]. lia. }
  assert (Hzwq : ~ (inject_Z (Z.of_N (b * T)) * inject_Z (Z.pos q)) == 0).
  { apply Qnot_eq_sym; apply Qlt_not_eq. unfold Qlt, inject_Z. cbn. nia. }
  assert (Hmuf : cn_modulus b T
              == (inject_Z (Z.of_N ((N.pred b * cn_err b T) * (N.pos q))))
               / (inject_Z (Z.of_N ((b * T) * (N.pos q))))).
  { unfold cn_modulus.
    setoid_rewrite <- (inject_Z_mul_eq (Z.of_N b) (Z.of_N T)).
    rewrite (N2Z.inj_mul (N.pred b * cn_err b T) (N.pos q)).
    rewrite (N2Z.inj_mul (b * T) (N.pos q)).
    setoid_rewrite (inject_Z_mul_eq (Z.of_N (N.pred b * cn_err b T)) (Z.of_N (N.pos q))).
    setoid_rewrite (inject_Z_mul_eq (Z.of_N (b * T)) (Z.of_N (N.pos q))).
    unfold Qdiv.
    rewrite (Qinv_mult_distr (inject_Z (Z.of_N (b * T))) (inject_Z (Z.of_N (N.pos q)))).
    rewrite <- (Qmult_assoc (inject_Z (Z.of_N (N.pred b * cn_err b T)))
               (inject_Z (Z.of_N (N.pos q)))
               (Qinv (inject_Z (Z.of_N (b * T))) * Qinv (inject_Z (Z.of_N (N.pos q))))).
    rewrite (Qmult_assoc (inject_Z (Z.of_N (N.pos q)))
               (Qinv (inject_Z (Z.of_N (b * T))))
               (Qinv (inject_Z (Z.of_N (N.pos q))))).
    rewrite (Qmult_comm (inject_Z (Z.of_N (N.pos q)))
               (Qinv (inject_Z (Z.of_N (b * T))))).
    rewrite <- (Qmult_assoc (Qinv (inject_Z (Z.of_N (b * T))))
               (inject_Z (Z.of_N (N.pos q)))
               (Qinv (inject_Z (Z.of_N (N.pos q))))).
    rewrite (Qmult_inv_r (inject_Z (Z.of_N (N.pos q))) Hqne).
    rewrite Qmult_1_r.
    rewrite <- (N2Z.inj_mul b T).
    apply Qeq_refl. }
  assert (Htgtf : ((Z.pos p) # q)
              == (inject_Z (Z.of_N ((N.pos p) * (b * T))))
               / (inject_Z (Z.of_N ((b * T) * (N.pos q))))).
  { rewrite (qmake_pos_div_eq p q).
    rewrite (N2Z.inj_mul (N.pos p) (b * T)).
    rewrite (N2Z.inj_mul (b * T) (N.pos q)).
    cbn [Z.of_N].
    unfold Qdiv.
    rewrite (Qinv_mult_distr (inject_Z (Z.of_N (b * T))) (inject_Z (Z.pos q))).
    rewrite <- (Qmult_assoc (inject_Z (Z.pos p)) (inject_Z (Z.of_N (b * T)))
               (Qinv (inject_Z (Z.of_N (b * T))) * Qinv (inject_Z (Z.pos q)))).
    rewrite (Qmult_assoc (inject_Z (Z.of_N (b * T)))
               (Qinv (inject_Z (Z.of_N (b * T))))
               (Qinv (inject_Z (Z.pos q)))).
    rewrite (Qmult_inv_r (inject_Z (Z.of_N (b * T))) HbTne).
    rewrite Qmult_1_l.
    apply Qeq_refl. }
  assert (HbTpos : (0 < inject_Z (Z.of_N (b * T)))%Q).
  { unfold Qlt, inject_Z. cbn [Qnum Qden].
    assert (Hbp1 : (1 <= b * T)%N) by nia.
    pose proof (proj1 (N2Z.inj_le 1 (b * T)) Hbp1) as Hz1.
    cbn [Qnum Qden] in Hz1. lia. }
  assert (Hqpos : (0 < inject_Z (Z.of_N (N.pos q)))%Q).
  { unfold Qlt, inject_Z. cbn [Qnum Qden].
    assert (Hq1 : (1 <= N.pos q)%N) by lia.
    pose proof (proj1 (N2Z.inj_le 1 (N.pos q)) Hq1) as Hz1.
    cbn [Qnum Qden] in Hz1. lia. }
  assert (Hfin : (cn_modulus b T <= (Z.pos p) # q)%Q).
  { setoid_rewrite Hmuf.
    setoid_rewrite Htgtf.
    assert (Hraw : QleS (inject_Z (Z.of_N ((N.pred b * cn_err b T) * (N.pos q)))
                         / inject_Z (Z.of_N ((b * T) * (N.pos q))))
                        (inject_Z (Z.of_N ((N.pos p) * (b * T)))
                         / inject_Z (Z.of_N ((b * T) * (N.pos q)))))
      by (apply (inj_div_le_S (Z.of_N ((N.pred b * cn_err b T) * (N.pos q)))
                 (Z.of_N ((N.pos p) * (b * T))) (Z.of_N ((b * T) * (N.pos q))));
          [nia | exact HZc]).
    apply Qle_bool_iff. destruct Hraw. reflexivity. }
  goal_QleS_from Hfin.
Defined.

(* -- *)
(* 9. Base Instances (b = 2, b = 10) and Assumption Certification            *)
(* -- *)

Example cn_stream_b2_p0 : NeqS (cn_stream 2%N 0%N) 1%N.
Proof. vm_compute. reflexivity. Defined.

Example cn_stream_b2_p3 : NeqS (cn_stream 2%N 3%N) 1%N.
Proof. vm_compute. reflexivity. Defined.

Example cn_stream_b10_p0 : NeqS (cn_stream 10%N 0%N) 1%N.
Proof. vm_compute. reflexivity. Defined.

Example cn_stream_b10_p9 : NeqS (cn_stream 10%N 9%N) 1%N.
Proof. vm_compute. reflexivity. Defined.

Example cn_stream_b10_p10 : NeqS (cn_stream 10%N 10%N) 0%N.
Proof. vm_compute. reflexivity. Defined.

Example champernowne_b2 : CbINM.IsNormalWithModulus 2%N (cn_stream 2%N).
Proof. exact (champernowne_normal_with_modulus 2%N (NleS_refl 2%N)). Defined.

Example champernowne_b10 : CbINM.IsNormalWithModulus 10%N (cn_stream 10%N).
Proof.
  exact (champernowne_normal_with_modulus 10%N ltac:(apply Nle_le_NleS; lia)).
Defined.

Print Assumptions champernowne_normal_with_modulus.
Print Assumptions cn_modulus_converges.
Print Assumptions cn_freq_bound.
Print Assumptions cn_sandwich_upper.
Print Assumptions cn_sandwich_Z.
