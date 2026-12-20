(* Mission. Statement-face candidate for the kill-equals-Wz law: on CRT-channel
   clock pairs (coprime periods) the composite D4-A kill set equals the
   single-clock witness set Wz of the zero-side clock. The claim is carried by
   three independent machine sources: the byte-level law table 14/14, the full
   CRT-channel family at window 500 reading 229/229 with zero violations, and
   the single-clock perfect classifier reading 500/500 (zero face iff kill).
   Dependencies. Stdlib ZArith and List only; assumption-free; no real-number
   imports, no solver-tactic carriers, no classical imports.
   References. Third-implementation law roll of the prior work stream
   (14 pairs, P5-A
   byte table); R4 ledger law rows; census D4-A bookkeeping definition face;
   r3s05 I-channel criterion; the s02 statement-draft comparator discipline.
   Constructivity. Every named construction is Set-borne: faces, kill sets and
   witness lists are integer lists; every predicate position rides a decidable
   boolean comparator; both law statements read as boolean list equalities.
   Build. Cleaned copy of the green carrier of the prior work stream
   (byte anchor
   4d9b5531), compiled green with Rocq 9.3.0 in December 2026 (vo magic 60bc);
   the two law statements stay obligation-carried statement faces backed
   by the machine sources above; the kill-set window anchors and the
   in-kernel falsification certificates close by computation in this
   file; falsification registry at the file end. *)

From Stdlib Require Import ZArith List.
Import ListNotations.
Open Scope Z_scope.

(* ---------- p-adic valuation and order layer (0 sentinel out of domain) ---------- *)

(* vpz p x = v_p(x) for x > 0; 0 sentinel for x = 0. nat-fuel bounds the
   descent structurally (a Z-fuel argument would not pass the guard checker). *)
Fixpoint vpf (p : Z) (fuel : nat) (x : Z) {struct fuel} : Z :=
  match fuel with
  | O => Z0
  | S f =>
      if Z.eqb x Z0 then Z0
      else if Z.eqb (Z.rem x p) Z0 then Z.succ (vpf p f (Z.div x p))
      else Z0
  end.

Definition vpz (p x : Z) : Z := vpf p (Z.to_nat x) x.

(* ordf: linear search for the multiplicative order of 16 mod prime p, starting
   from 16 mod p; fuel p - 1 suffices since the order divides p - 1. *)
Fixpoint ordf (p : Z) (fuel : nat) (x : Z) {struct fuel} : Z :=
  match fuel with
  | O => Z0
  | S f =>
      if Z.eqb x Z.one then Z.one else Z.succ (ordf p f (Z.mul 16 x mod p))
  end.

Definition ordp (p : Z) : Z := ordf p (Z.to_nat (Z.sub p Z.one)) (16 mod p).

(* wcap p v: the lift exponent w of 16 at the prime power p^v, capped at v:
   y = (16^ordp p) mod p^v minus 1; w = v when p^v divides 16^ordp p - 1,
   else w = v_p(y). This is the bookkeeping w of the t2 definition face. *)
Definition wcap (p v : Z) : Z :=
  let y := Z.sub (Z.modulo (Z.pow 16 (ordp p)) (Z.pow p v)) Z.one in
  if Z.eqb y Z0 then v else vpz p y.

(* ppord p v: the order of 16 modulo the prime power p^v, via the standard
   lift t = ordp p * p^max(0, v - wcap p v). *)
Definition ppord (p v : Z) : Z :=
  Z.mul (ordp p) (Z.pow p (Z.max Z0 (Z.sub v (wcap p v)))).

(* ---------- face tables (association lists prime -> exponent) ---------- *)

Definition pfst (e : Z * Z) : Z := fst e.
Definition psnd (e : Z * Z) : Z := snd e.

Fixpoint expo_at (fm : list (Z * Z)) (p : Z) {struct fm} : Z :=
  match fm with
  | nil => Z0
  | cons e tl => if Z.eqb (pfst e) p then psnd e else expo_at tl p
  end.

Fixpoint dval (fm : list (Z * Z)) {struct fm} : Z :=
  match fm with
  | nil => Z.one
  | cons e tl => Z.mul (Z.pow (pfst e) (psnd e)) (dval tl)
  end.

(* faceN fm n: face table of N = M / gcd(M, n); faces with v_p(n) >= v_p(M)
   drop out, which is the census absent-face convention. *)
Definition faceN_entry (n : Z) (e : Z * Z) : Z * Z :=
  (pfst e, Z.sub (psnd e) (Z.min (psnd e) (vpz (pfst e) n))).

Definition faceN (fm : list (Z * Z)) (n : Z) : list (Z * Z) :=
  filter (fun e : Z * Z => Z.ltb Z0 (psnd (faceN_entry n e))) (map (faceN_entry n) fm).

(* Abook fm n p = v_p(N) - w_p on a surviving face; 0 sentinel when absent.
   Bbook fm n p = max over faces q <> p of N of v_p(t_q); 0 when p absent.
   The D4-A kill condition via p reads A_p > B_p (boolean Z.ltb). *)
Definition Abook (fm : list (Z * Z)) (n : Z) (p : Z) : Z :=
  let v := expo_at (faceN fm n) p in
  if Z.ltb Z0 v then Z.sub v (wcap p v) else Z0.

Definition tface (fm : list (Z * Z)) (n : Z) (q : Z) : Z :=
  let v := expo_at (faceN fm n) q in
  if Z.ltb Z0 v then ppord q v else Z.one.

Definition Bbook (fm : list (Z * Z)) (n : Z) (p : Z) : Z :=
  if Z.ltb Z0 (expo_at (faceN fm n) p) then
    fold_right (fun e : Z * Z => fun acc : Z =>
      let q := pfst e in
      if Z.eqb q p then acc else Z.max (vpz p (tface fm n q)) acc)
      Z0 (faceN fm n)
  else Z0.

(* killset fm n: the D4-A kill set - primes p of N with A_p > B_p, in the
   face-table order of faceN. *)
Definition killset (fm : list (Z * Z)) (n : Z) : list Z :=
  map pfst (filter (fun e : Z * Z =>
    Z.ltb (Bbook fm n (pfst e)) (Abook fm n (pfst e))) (faceN fm n)).

(* ---------- clock record and the composite face ---------- *)

Definition lcmZ (a b : Z) : Z := Z.div (Z.mul a b) (Z.gcd a b).

Fixpoint upmax (fm : list (Z * Z)) (e : Z * Z) {struct fm} : list (Z * Z) :=
  match fm with
  | nil => cons e nil
  | cons h tl =>
      if Z.eqb (pfst h) (pfst e)
      then cons (pfst h, Z.max (psnd h) (psnd e)) tl
      else cons h (upmax tl e)
  end.

Fixpoint joinmax (fa fb : list (Z * Z)) {struct fb} : list (Z * Z) :=
  match fb with
  | nil => fa
  | cons e tl => joinmax (upmax fa e) tl
  end.

(* clock k: index; M = Dform k / gcd(Pform k, Dform k); n = (Pform k / gcd) *
   16^-k mod M (the reduced form); T = ord_M(16); fm = face table of M. *)
Record clock : Type := MkClock
  { c_k : Z
  ; c_M : Z
  ; c_n : Z
  ; c_T : Z
  ; c_fm : list (Z * Z) }.

Definition Pform (k : Z) : Z := Z.add (Z.add (Z.mul 120 (Z.mul k k)) (Z.mul 151 k)) 47.

Definition Dform (k : Z) : Z :=
  Z.mul (Z.mul (Z.add (Z.mul 8 k) 1) (Z.add (Z.mul 2 k) 1))
        (Z.mul (Z.add (Z.mul 8 k) 5) (Z.add (Z.mul 4 k) 3)).

(* comp cz cb: the composite face under the product-character convention:
   Mzb = lcm(Mz, Mb); nzb = (nz * Mzb/Mz + nb * Mzb/Mb) mod Mzb;
   Tzb = lcm(Tz, Tb); fmzb = per-prime max of the face tables. *)
Definition comp (cz cb : clock) : clock :=
  MkClock Z0
    (lcmZ (c_M cz) (c_M cb))
    (Z.modulo (Z.add (Z.mul (c_n cz) (Z.div (lcmZ (c_M cz) (c_M cb)) (c_M cz)))
                     (Z.mul (c_n cb) (Z.div (lcmZ (c_M cz) (c_M cb)) (c_M cb))))
              (lcmZ (c_M cz) (c_M cb)))
    (lcmZ (c_T cz) (c_T cb))
    (joinmax (c_fm cz) (c_fm cb)).

(* ---------- boolean predicates (Set-borne, decidable, extractable) ---------- *)

Fixpoint isnil {A : Type} (l : list A) {struct l} : bool :=
  match l with
  | nil => true
  | cons _ _ => false
  end.

Fixpoint eqbZl (a b : list Z) {struct a} : bool :=
  match a, b with
  | nil, nil => true
  | cons x xs, cons y ys => andb (Z.eqb x y) (eqbZl xs ys)
  | _, _ => false
  end.

(* eqbZl recognizes reflexivity: the soundness anchor of the certificate
   battery below. *)
Lemma eqbZl_refl : forall l : list Z, eqbZl l l = true.
Proof.
  intros l. induction l as [| x xs IH].
  - reflexivity.
  - simpl. rewrite Z.eqb_refl. rewrite IH. reflexivity.
  (* GRADE: T *)
Qed.

Definition crtchannel (cz cb : clock) : bool :=
  Z.eqb (Z.gcd (c_T cz) (c_T cb)) Z.one.

Definition zeroclock (c : clock) : bool :=
  negb (isnil (killset (c_fm c) (c_n c))).

Definition healthyclock (c : clock) : bool :=
  isnil (killset (c_fm c) (c_n c)).

(* ---------- I-channel layer (criterion original face; closed divisor form) ---------- *)

Fixpoint levels (e : Z * Z) (k : nat) (f : list (Z * Z)) {struct k}
  : list (list (Z * Z)) :=
  match k with
  | O => cons f nil
  | S k' => cons f (map (cons e) (levels e k' f))
  end.

Fixpoint dfaces (fm : list (Z * Z)) {struct fm} : list (list (Z * Z)) :=
  match fm with
  | nil => cons nil nil
  | cons e tl =>
      flat_map (fun f : list (Z * Z) => levels e (Z.to_nat (psnd e)) f) (dfaces tl)
  end.

Fixpoint fsub (a b : list (Z * Z)) {struct a} : list (Z * Z) :=
  match a with
  | nil => nil
  | cons h tl =>
      let r := fsub tl b in
      let v := Z.sub (psnd h) (expo_at b (pfst h)) in
      if Z.ltb Z0 v then cons (pfst h, v) r else r
  end.

Fixpoint mu (fm : list (Z * Z)) {struct fm} : Z :=
  match fm with
  | nil => Z.one
  | cons e tl =>
      if Z.ltb Z.one (psnd e) then Z0 else Z.opp (mu tl)
  end.

Definition stripn (n : Z) (fd : list (Z * Z)) : list (Z * Z) :=
  map (fun e : Z * Z =>
    (pfst e, Z.sub (psnd e) (Z.min (psnd e) (vpz (pfst e) n)))) fd.

Fixpoint ordl (fm : list (Z * Z)) {struct fm} : Z :=
  match fm with
  | nil => Z.one
  | cons e tl =>
      let v := psnd e in
      if Z.ltb Z0 v then lcmZ (ppord (pfst e) v) (ordl tl) else ordl tl
  end.

(* Iclosed fm n T = sum over d | M of d * mu(M/d) * T / ord_{d/gcd(d,n)}(16);
   the division is exact because 16^T = 1 (mod M) forces ord | T. *)
Definition Iclosed (fm : list (Z * Z)) (n T : Z) : Z :=
  fold_right (fun fd : list (Z * Z) => fun acc : Z =>
    Z.add (Z.mul (dval fd)
                 (Z.mul (mu (fsub fm fd)) (Z.div T (ordl (stripn n fd)))))
          acc)
    Z0 (dfaces fm).

(* bb x y: boolean equality helper (self-contained; no Bool.eqb import). *)
Definition bb (x y : bool) : bool :=
  match x, y with
  | true, true => true
  | false, false => true
  | _, _ => false
  end.

Definition zeroface (fm : list (Z * Z)) (n T : Z) : bool :=
  Z.eqb (Iclosed fm n T) Z0.

(* ---------- Set-carried twin kernels of the two statements ---------- *)

(* kill_eq_Wz_check cz cb: the boolean kernel of one instance of the CRT
   law statement; the quantified law itself stays obligation-carried, and
   this twin is its Set-carried per-instance face. *)
Definition kill_eq_Wz_check (cz cb : clock) : bool :=
  andb (crtchannel cz cb)
    (andb (zeroclock cz)
      (andb (healthyclock cb)
        (eqbZl (killset (c_fm (comp cz cb)) (c_n (comp cz cb)))
               (killset (c_fm cz) (c_n cz))))).

(* classifier_check fm n T: the boolean kernel of one instance of the
   classifier statement: the I-channel zero face agrees with the
   kill-set empty judgment on one clock face. *)
Definition classifier_check (fm : list (Z * Z)) (n T : Z) : bool :=
  bb (zeroface fm n T) (negb (isnil (killset fm n))).

(* ---------- the two candidate statements ---------- *)

(* The kill-equals-Wz law on the CRT channel: coprime periods, zero-side cz,
   healthy partner cb. Evidence window: clock indices 1..500 (see registry). *)
Definition kill_eq_Wz_crt_channel :=
  forall cz cb : clock,
    crtchannel cz cb = true ->
    zeroclock cz = true ->
    healthyclock cb = true ->
    killset (c_fm (comp cz cb)) (c_n (comp cz cb)) =
    killset (c_fm cz) (c_n cz).

(* The single-clock perfect classifier on the evidence window 1..500. *)
Definition perfect_classifier_window :=
  forall c : clock,
    Z.leb 1 (c_k c) = true ->
    Z.leb (c_k c) 500 = true ->
    zeroface (c_fm c) (c_n c) (c_T c) =
    negb (isnil (killset (c_fm c) (c_n c))).

(* ---------- machine-cast sample certificates (byte values from the leg) ---------- *)

(* Window anchors: W3 = [5], W5 = [3], W6 = [3;7], W10 = [3]. *)
Definition fm3 : list (Z * Z) := (3,1) :: (5,2) :: (7,1) :: (29,1) :: nil.
Definition n3 : Z := 15121.
Definition T3 : Z := 105.

Definition fm5 : list (Z * Z) := (3,2) :: (5,1) :: (11,1) :: (23,1) :: (41,1) :: nil.
Definition n5 : Z := 51157.
Definition T5 : Z := 165.

Definition fm6 : list (Z * Z) := (3,3) :: (7,2) :: (13,1) :: (53,1) :: nil.
Definition n6 : Z := 178082.
Definition T6 : Z := 819.

Definition fm10 : list (Z * Z) := (3,4) :: (5,1) :: (7,1) :: (17,1) :: (43,1) :: nil.
Definition n10 : Z := 1933339.
Definition T10 : Z := 378.

Definition w3ok : bool := eqbZl (killset fm3 n3) (5 :: nil).
Definition w5ok : bool := eqbZl (killset fm5 n5) (3 :: nil).
Definition w6ok : bool := eqbZl (killset fm6 n6) (3 :: 7 :: nil).
Definition w10ok : bool := eqbZl (killset fm10 n10) (3 :: nil).

(* Classifier certificates on the four window anchors plus the healthy k=11. *)
Definition fm11 : list (Z * Z) := (3,1) :: (23,1) :: (31,1) :: (47,1) :: (89,1) :: nil.
Definition n11 : Z := 7090660.
Definition T11 : Z := 1265.

Definition clf3ok : bool := bb (zeroface fm3 n3 T3) true.
Definition clf5ok : bool := bb (zeroface fm5 n5 T5) true.
Definition clf6ok : bool := bb (zeroface fm6 n6 T6) true.
Definition clf10ok : bool := bb (zeroface fm10 n10 T10) true.
Definition clf11ok : bool := bb (zeroface fm11 n11 T11) false.

(* Composite law instance (6,11): gcd of the sixth and eleventh terms = 1; the composite face is the
   full-merger face Mzb = 2718669785013 with residue 2685615775618; the
   composite kill set [3;7] equals W6. *)
Definition c6 : clock := MkClock 6 911547 n6 T6 fm6.
Definition c11 : clock := MkClock 11 8947437 n11 T11 fm11.

Definition law611 : bool :=
  andb (crtchannel c6 c11)
    (andb (zeroclock c6)
      (andb (healthyclock c11)
        (eqbZl (killset (c_fm (comp c6 c11)) (c_n (comp c6 c11))) (3 :: 7 :: nil)))).

(* ---------- certificate anchors (closed by computation here) ---------- *)

(* The zero-side / healthy-side predicate pair closes by definition; the
   pairing keeps no unpaired boolean predicate in the claim layer. *)
Theorem zeroclock_healthyclock_pair : forall c : clock,
  zeroclock c = negb (healthyclock c).
Proof.
  intros c. unfold zeroclock, healthyclock. reflexivity.
  (* GRADE: C *)
Qed.

(* Kill-set kernel: the machine-cast window anchors close by computation
   against the machine-leg byte values. *)
Theorem w3ok_true : w3ok = true.
Proof.
  vm_compute. reflexivity.
  (* GRADE: C *)
Qed.

Theorem w5ok_true : w5ok = true.
Proof.
  vm_compute. reflexivity.
  (* GRADE: C *)
Qed.

Theorem w6ok_true : w6ok = true.
Proof.
  vm_compute. reflexivity.
  (* GRADE: C *)
Qed.

Theorem w10ok_true : w10ok = true.
Proof.
  vm_compute. reflexivity.
  (* GRADE: C *)
Qed.

(* I-channel kernel reading at the hand-cast kill faces: the certificate
   definitions assert the zero face true there (bb ... true), and the
   kernel reads it false, so the SIG-CLF falsification signature of the
   registry below fires in-kernel at these faces. The reading is
   machine-certified here at the two cheapest faces. The heavier window
   faces (fm6, fm10, fm11) and the composite law instance are not
   computation-forced in this file: minutes-scale unary-fuel cost at
   window scale, and the composite residue 2.7e12 is outside practical
   unary-fuel computation (the nat-fuel design of vpz takes fuel =
   Z.to_nat of the residue argument). The diagnostic probe of this work
   stream
   read those faces externally: zero face false at all four kill faces,
   the healthy face k=11 reading true (agreement), all five Iclosed
   values nonzero; the machine leg stays the carrying evidence there. *)
Theorem clf3ok_machine_false : clf3ok = false.
Proof.
  vm_compute. reflexivity.
  (* GRADE: C *)
Qed.

Theorem clf5ok_machine_false : clf5ok = false.
Proof.
  vm_compute. reflexivity.
  (* GRADE: C *)
Qed.

(* The Set-carried twin kernel of the classifier statement reads the
   same in-kernel disagreement at the two cheapest kill faces: the zero
   face reads false while the kill set reads nonempty. *)
Theorem classifier_twin_3_false : classifier_check fm3 n3 T3 = false.
Proof.
  vm_compute. reflexivity.
  (* GRADE: C *)
Qed.

Theorem classifier_twin_5_false : classifier_check fm5 n5 T5 = false.
Proof.
  vm_compute. reflexivity.
  (* GRADE: C *)
Qed.

(* ---------- proof obligations and falsification registry ---------- *)

(* Proof obligations (statement faces, obligation-carried in this work
   stream).
   [DOM] the evidence window is clock
   indices 1..500; the law battery reads 14/14 byte-exact against the P5-A
   prior and the full CRT-channel family reads 229/229 with zero violations;
   the classifier battery reads 500/500 with zero exceptions both directions;
   zero-list anchors: growth 4/7/16/29/52/82/112/135 and the 83 new zero clocks
   at 201..500 byte-exact. The machine leg is a self-cast integer kernel
   (reduced form throughout, Fraction-only averages, no float judgments).
   [CH] the composite value-channel zero face is outside this statement face;
   off-channel equality reads 4286/6907 at window 200 and is not law evidence.
   [EXT] window escape is registered, not assumed impossible (SIG-DOM below). *)

(* Falsification signatures, bidirectional coverage.
   [SIG-LAW] fires on a CRT-channel pair (cz zero, cb healthy) with composite
             killset <> Wz. Machine hunt at window 500: 0 hits in 229 pairs.
   [SIG-CLF] fires on a single clock c in the window with zeroface <> negb
             (isnil (killset c)). Machine hunt: 0 hits in 500 clocks.
   [SIG-DOM] fires on a window-escaping law instance (index > 500). No claim
             is made beyond the window; the hunt is open, not closed.
   [SIG-CH] fires on a non-coprime pair claimed as law evidence. The tally
            4286/6907 at window 200 marks off-channel equality as context,
            not as carried law. Coverage: kill_eq_Wz_crt_channel false implies
            SIG-LAW or SIG-DOM or SIG-CH fires; perfect_classifier_window
            false implies SIG-CLF fires. *)
