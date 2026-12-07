(* ConstructiveWorld-Set -- two-point Hellinger-square versus KL divergence. *)

(** * abl_div_hellinger_twopoint: two-point H^2 <= KL2 in witness form.

    Mission.  Carrier [dhe_h2] = (sp − sq)^2 + (sp1 − sq1)^2 under four positive
      witnesses (sp^2=p, sq^2=q, sp1^2=1−p, sq1^2=1−q); the cross term sqrt(p·q)
      is read as sp·sq ((sp·sq)^2 = p·q by ring closure, no second square root);
      main route: log-le-linear at t := sq·inv(sp), multiply by p and sum:
      H^2 ≤_B KL2; plus pnt recognition, eps exit, nonnegativity, equality side.

    Dependencies.  abl_div_chisq_twopoint (d2_ring_eq), abl_div_kl_chisq_twopoint
      (dkc_kl2_eq_gaps/dkc_kl2_pnt_eq), PinskerTwoPoint (p2 family), S03/S07/S08
      (real_log_mult, real_log_wd, real_inv_unique, real_inv_pos_correct),
      UpRealLeB/B2/B3 (real_le_b family, leb3 eq_l/eq_r/opp_rev/pos_scale_l),
      G08_Gibbs, UpReqPinskerTransport, UpReqTrainingEquiv, AttnSqrt, S01/S02.

    References.  ConstructiveWorld-Main baseline module of the same name;
      statement names and proof bodies are carried over verbatim.

    Constructivity.  All statement faces are Set-carried: strict order and
      equality are the Set-sorted [real_lt]/[real_eq] over the decidable Q faces
      QltT/QeqT, the non-strict order is Bishop-form [real_le_b] (zero Or-form
      exit); the two sigT statements embed only Set-sorted faces, so no Prop
      component enters a Set carrier; [dhe_h2] is a transparent Definition, all
      closures are Qed on proof terms only; zero admissions, zero classical axioms.

    Build.  python3 -I r237_compile.py <sandbox>/abl_div_hellinger_twopoint.v
      (rocq c -native-compiler no -q -Q <Set Live root> ""); green verdict
      machine-judged; tail Print Assumptions audit, one line per theorem. *)

From Stdlib Require Import QArith.Qring QArith.Qfield.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S07_RealSetoidExpLog.
Require Import S08_RealMainlineDPO.
Require Import PinskerTwoPoint.
Require Import UpRealLeB.
Require Import UpRealLeB2.
Require Import UpRealLeB3.
Require Import G08_Gibbs.
Require Import UpReqPinskerTransport.
Require Import UpReqTrainingEquiv.
Require Import AttnSqrt.
Require Import abl_div_chisq_twopoint.
Require Import abl_div_kl_chisq_twopoint.

(* ---- 1. carrier definition: H^2 := (sqrt p − sqrt q)^2 + (sqrt(1−p) − sqrt(1−q))^2 (witness form) ---- *)
(*   the four witnesses sp^2 == p, sq^2 == q, sp1^2 == 1−p, sq1^2 == 1−q ride *)
(*   alongside (theorem certificate positions); the inner product sum *)
(*   sqrt(p_i q_i) never appears — p2_tvsq sp sq is exactly (sqrt p − sqrt q)^2. *)

Definition dhe_h2 (p q sp sq sp1 sq1 : Real) : Real :=
  real_plus (p2_tvsq sp sq) (p2_tvsq sp1 sq1).

(* ---- 1b. pure-ring shuffle: (a·b)·(c·j) == (a·c)·(b·j) ---- *)
(*   (full-variable form: the ring-closure atom position avoids the remember *)
(*     blockage at certificate-dependent positions — call sites substitute the *)
(*     j position by the real_inv_pos term directly; inside the ring j stays *)
(*     an opaque variable) *)

Lemma dhe_ring_shuffle4 : forall (a b c j : Real),
  real_eq (real_mult (real_mult a b) (real_mult c j))
          (real_mult (real_mult a c) (real_mult b j)).
Proof.
  intros a b c j. d2_ring_eq.
Qed.

(* ---- 2. log root-substitution bridge: x == s·s gives log x == log s + log s ---- *)
(*   (real_log_wd certificate bridge + real_log_mult; the key piece for *)
(*     substituting witnesses) *)

Lemma dhe_log_sq : forall (x s : Real) (Hx : real_lt real_zero x)
  (Hs : real_lt real_zero s) (Hse : real_eq (real_mult s s) x),
  real_eq (real_log x Hx)
          (real_plus (real_log s Hs) (real_log s Hs)).
Proof.
  intros x s Hx Hs Hse.
  apply (real_eq_trans (real_log x Hx)
           (real_log (real_mult s s) (real_mult_positive s s Hs Hs))
           (real_plus (real_log s Hs) (real_log s Hs))).
  - exact (real_log_wd x (real_mult s s) Hx
             (real_mult_positive s s Hs Hs)
             (real_eq_sym (real_mult s s) x Hse)).
  - exact (real_log_mult s s Hs Hs).
Qed.

(* ---- 3. witness multiplication closure: q·inv(p) == (sq·inv(sp))·(sq·inv(sp)) ---- *)
(*   (ring closure of sp^2 == p and sq^2 == q via inv uniqueness real_inv_unique — *)
(*     inv(p) == inv(sp)·inv(sp); multiply by q and regroup purely in the ring; *)
(*     the core piece that avoids forming a second square root) *)

Lemma dhe_wit_ratio_sq : forall (p q sp sq : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hsp : real_lt real_zero sp) (Hsq : real_lt real_zero sq)
  (Hspe : real_eq (real_mult sp sp) p) (Hsqe : real_eq (real_mult sq sq) q),
  real_eq (real_mult q (real_inv_pos p Hp))
          (real_mult (real_mult sq (real_inv_pos sp Hsp))
                     (real_mult sq (real_inv_pos sp Hsp))).
Proof.
  intros p q sp sq Hp Hq Hsp Hsq Hspe Hsqe.
  assert (H1 : real_eq (real_mult p (real_inv_pos p Hp)) real_one)
    by exact (real_inv_pos_correct p Hp).
  assert (HJ : real_eq (real_mult sp (real_inv_pos sp Hsp)) real_one)
    by exact (real_inv_pos_correct sp Hsp).
(* p·(inv sp·inv sp) == 1: (sp·sp)·(j·j) == (sp·j)·(sp·j) == 1·1 == 1 *)
  assert (H2 : real_eq (real_mult p
                          (real_mult (real_inv_pos sp Hsp)
                                     (real_inv_pos sp Hsp)))
                       real_one).
  { apply (real_eq_trans _
             (real_mult (real_mult sp sp)
                        (real_mult (real_inv_pos sp Hsp)
                                   (real_inv_pos sp Hsp)))
             real_one).
    - apply (RealSetoid.real_eq_mult_compat p
               (real_mult (real_inv_pos sp Hsp) (real_inv_pos sp Hsp))
               (real_mult sp sp)
               (real_mult (real_inv_pos sp Hsp) (real_inv_pos sp Hsp))).
      + apply real_eq_sym. exact Hspe.
      + apply real_eq_refl.
    - apply (real_eq_trans
               (real_mult (real_mult sp sp)
                          (real_mult (real_inv_pos sp Hsp)
                                     (real_inv_pos sp Hsp)))
               (real_mult (real_mult sp (real_inv_pos sp Hsp))
                          (real_mult sp (real_inv_pos sp Hsp)))
               real_one).
      + remember (real_inv_pos sp Hsp) as j. d2_ring_eq.
      + apply (real_eq_trans
                 (real_mult (real_mult sp (real_inv_pos sp Hsp))
                            (real_mult sp (real_inv_pos sp Hsp)))
                 (real_mult real_one real_one) real_one).
        * apply (RealSetoid.real_eq_mult_compat
                   (real_mult sp (real_inv_pos sp Hsp))
                   (real_mult sp (real_inv_pos sp Hsp))
                   real_one real_one).
          -- exact HJ.
          -- exact HJ.
        * apply real_mult_one. }
(* inv uniqueness: inv(p) == inv(sp)·inv(sp) *)
  assert (HIJ : real_eq (real_inv_pos p Hp)
                        (real_mult (real_inv_pos sp Hsp)
                                   (real_inv_pos sp Hsp))).
  { exact (real_inv_unique p (real_inv_pos p Hp)
             (real_mult (real_inv_pos sp Hsp) (real_inv_pos sp Hsp))
             H1 H2). }
(* main step: q·inv(p) == q·(j·j) == (sq·sq)·(j·j) == (sq·j)·(sq·j) *)
  apply (real_eq_trans
           (real_mult q (real_inv_pos p Hp))
           (real_mult q (real_mult (real_inv_pos sp Hsp)
                                   (real_inv_pos sp Hsp)))
           (real_mult (real_mult sq (real_inv_pos sp Hsp))
                      (real_mult sq (real_inv_pos sp Hsp)))).
  - apply (RealSetoid.real_eq_mult_compat q (real_inv_pos p Hp) q
             (real_mult (real_inv_pos sp Hsp) (real_inv_pos sp Hsp))).
    + apply real_eq_refl.
    + exact HIJ.
  - apply (real_eq_trans
             (real_mult q (real_mult (real_inv_pos sp Hsp)
                                     (real_inv_pos sp Hsp)))
             (real_mult (real_mult sq sq)
                        (real_mult (real_inv_pos sp Hsp)
                                   (real_inv_pos sp Hsp)))
             (real_mult (real_mult sq (real_inv_pos sp Hsp))
                        (real_mult sq (real_inv_pos sp Hsp)))).
    + apply (RealSetoid.real_eq_mult_compat q
               (real_mult (real_inv_pos sp Hsp) (real_inv_pos sp Hsp))
               (real_mult sq sq)
               (real_mult (real_inv_pos sp Hsp) (real_inv_pos sp Hsp))).
      * apply real_eq_sym. exact Hsqe.
      * apply real_eq_refl.
    + remember (real_inv_pos sp Hsp) as j. d2_ring_eq.
Qed.

(* ---- 4. doubled log-ratio form: log(q/p) == L + L (L := log(sqrt q / sqrt p)) ---- *)
(*   (log(q·inv p) == log q − log p == 2M − 2K closed in the ring; L+L == 2(M−K)) *)

Lemma dhe_log_ratio_double : forall (p q sp sq : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hsp : real_lt real_zero sp) (Hsq : real_lt real_zero sq)
  (Hspe : real_eq (real_mult sp sp) p) (Hsqe : real_eq (real_mult sq sq) q),
  real_eq (real_log (real_mult q (real_inv_pos p Hp))
                    (real_mult_positive q (real_inv_pos p Hp) Hq
                       (real_inv_pos_pos p Hp)))
          (real_plus (real_log (real_mult sq (real_inv_pos sp Hsp))
                               (real_mult_positive sq (real_inv_pos sp Hsp)
                                  Hsq (real_inv_pos_pos sp Hsp)))
                     (real_log (real_mult sq (real_inv_pos sp Hsp))
                               (real_mult_positive sq (real_inv_pos sp Hsp)
                                  Hsq (real_inv_pos_pos sp Hsp)))).
Proof.
  intros p q sp sq Hp Hq Hsp Hsq Hspe Hsqe.
  assert (HL : real_eq (real_log (real_mult sq (real_inv_pos sp Hsp))
                                 (real_mult_positive sq (real_inv_pos sp Hsp)
                                    Hsq (real_inv_pos_pos sp Hsp)))
                       (real_plus (real_log sq Hsq)
                                  (real_opp (real_log sp Hsp)))).
  { apply (real_eq_trans
             (real_log (real_mult sq (real_inv_pos sp Hsp))
                       (real_mult_positive sq (real_inv_pos sp Hsp)
                          Hsq (real_inv_pos_pos sp Hsp)))
             (real_plus (real_log sq Hsq)
                        (real_log (real_inv_pos sp Hsp)
                                  (real_inv_pos_pos sp Hsp)))
             (real_plus (real_log sq Hsq) (real_opp (real_log sp Hsp)))).
    - exact (real_log_mult sq (real_inv_pos sp Hsp) Hsq
               (real_inv_pos_pos sp Hsp)).
    - apply (RealSetoid.real_eq_plus_compat (real_log sq Hsq)
               (real_log (real_inv_pos sp Hsp) (real_inv_pos_pos sp Hsp))
               (real_log sq Hsq) (real_opp (real_log sp Hsp))
               (real_eq_refl (real_log sq Hsq))
               (real_log_inv_pos_opp sp Hsp)). }
  apply (real_eq_trans
           (real_log (real_mult q (real_inv_pos p Hp))
                     (real_mult_positive q (real_inv_pos p Hp) Hq
                        (real_inv_pos_pos p Hp)))
           (real_plus (real_plus (real_log sq Hsq) (real_log sq Hsq))
                      (real_opp (real_plus (real_log sp Hsp)
                                           (real_log sp Hsp))))
           (real_plus (real_log (real_mult sq (real_inv_pos sp Hsp))
                                (real_mult_positive sq (real_inv_pos sp Hsp)
                                   Hsq (real_inv_pos_pos sp Hsp)))
                      (real_log (real_mult sq (real_inv_pos sp Hsp))
                                (real_mult_positive sq (real_inv_pos sp Hsp)
                                   Hsq (real_inv_pos_pos sp Hsp))))).
  - apply (real_eq_trans
             (real_log (real_mult q (real_inv_pos p Hp))
                       (real_mult_positive q (real_inv_pos p Hp) Hq
                          (real_inv_pos_pos p Hp)))
             (real_plus (real_log q Hq)
                        (real_log (real_inv_pos p Hp)
                                  (real_inv_pos_pos p Hp)))
             (real_plus (real_plus (real_log sq Hsq) (real_log sq Hsq))
                        (real_opp (real_plus (real_log sp Hsp)
                                             (real_log sp Hsp))))).
    + exact (real_log_mult q (real_inv_pos p Hp) Hq
               (real_inv_pos_pos p Hp)).
    + apply (RealSetoid.real_eq_plus_compat (real_log q Hq)
               (real_log (real_inv_pos p Hp) (real_inv_pos_pos p Hp))
               (real_plus (real_log sq Hsq) (real_log sq Hsq))
               (real_opp (real_plus (real_log sp Hsp) (real_log sp Hsp)))).
      * exact (dhe_log_sq q sq Hq Hsq Hsqe).
      * apply (real_eq_trans
                 (real_log (real_inv_pos p Hp) (real_inv_pos_pos p Hp))
                 (real_opp (real_log p Hp))
                 (real_opp (real_plus (real_log sp Hsp) (real_log sp Hsp)))).
        -- exact (real_log_inv_pos_opp p Hp).
        -- apply (RealSetoid.real_eq_opp_compat (real_log p Hp)
                     (real_plus (real_log sp Hsp) (real_log sp Hsp))).
           exact (dhe_log_sq p sp Hp Hsp Hspe).
  - apply (real_eq_trans
             (real_plus (real_plus (real_log sq Hsq) (real_log sq Hsq))
                        (real_opp (real_plus (real_log sp Hsp)
                                             (real_log sp Hsp))))
             (real_plus (real_plus (real_log sq Hsq)
                                   (real_opp (real_log sp Hsp)))
                        (real_plus (real_log sq Hsq)
                                   (real_opp (real_log sp Hsp))))
             (real_plus (real_log (real_mult sq (real_inv_pos sp Hsp))
                                  (real_mult_positive sq
                                     (real_inv_pos sp Hsp) Hsq
                                     (real_inv_pos_pos sp Hsp)))
                        (real_log (real_mult sq (real_inv_pos sp Hsp))
                                  (real_mult_positive sq
                                     (real_inv_pos sp Hsp) Hsq
                                     (real_inv_pos_pos sp Hsp))))).
    + remember (real_log sq Hsq) as M.
      remember (real_log sp Hsp) as K.
      d2_ring_eq.
    + apply real_eq_sym.
      apply (RealSetoid.real_eq_plus_compat
               (real_log (real_mult sq (real_inv_pos sp Hsp))
                         (real_mult_positive sq (real_inv_pos sp Hsp)
                            Hsq (real_inv_pos_pos sp Hsp)))
               (real_log (real_mult sq (real_inv_pos sp Hsp))
                         (real_mult_positive sq (real_inv_pos sp Hsp)
                            Hsq (real_inv_pos_pos sp Hsp)))
               (real_plus (real_log sq Hsq) (real_opp (real_log sp Hsp)))
               (real_plus (real_log sq Hsq) (real_opp (real_log sp Hsp)))
               HL HL).
Qed.

(* ---- 5. doubled root-ratio identity for kl: kl == two·p·(−L) (main-bridge reshaping piece) ---- *)

Lemma dhe_kl_twoL : forall (p q sp sq : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hsp : real_lt real_zero sp) (Hsq : real_lt real_zero sq)
  (Hspe : real_eq (real_mult sp sp) p) (Hsqe : real_eq (real_mult sq sq) q),
  real_eq (real_kl_term p q Hp Hq)
          (real_mult d2_two
             (real_mult p (real_opp
                (real_log (real_mult sq (real_inv_pos sp Hsp))
                          (real_mult_positive sq (real_inv_pos sp Hsp)
                             Hsq (real_inv_pos_pos sp Hsp)))))).
Proof.
  intros p q sp sq Hp Hq Hsp Hsq Hspe Hsqe.
  assert (HLD : real_eq (real_log (real_mult q (real_inv_pos p Hp))
                                  (real_mult_positive q (real_inv_pos p Hp)
                                     Hq (real_inv_pos_pos p Hp)))
                        (real_plus (real_log (real_mult sq
                                                (real_inv_pos sp Hsp))
                                             (real_mult_positive sq
                                                (real_inv_pos sp Hsp) Hsq
                                                (real_inv_pos_pos sp Hsp)))
                                   (real_log (real_mult sq
                                                (real_inv_pos sp Hsp))
                                             (real_mult_positive sq
                                                (real_inv_pos sp Hsp) Hsq
                                                (real_inv_pos_pos sp Hsp)))))
    by exact (dhe_log_ratio_double p q sp sq Hp Hq Hsp Hsq Hspe Hsqe).
  assert (Hneg : real_eq
                   (real_opp (real_log (real_mult q (real_inv_pos p Hp))
                                       (real_mult_positive q
                                          (real_inv_pos p Hp) Hq
                                          (real_inv_pos_pos p Hp))))
                   (real_plus
                      (real_opp (real_log (real_mult sq
                                             (real_inv_pos sp Hsp))
                                          (real_mult_positive sq
                                             (real_inv_pos sp Hsp) Hsq
                                             (real_inv_pos_pos sp Hsp))))
                      (real_opp (real_log (real_mult sq
                                             (real_inv_pos sp Hsp))
                                          (real_mult_positive sq
                                             (real_inv_pos sp Hsp) Hsq
                                             (real_inv_pos_pos sp Hsp)))))).
  { apply (real_eq_trans _
             (real_opp (real_plus
                          (real_log (real_mult sq (real_inv_pos sp Hsp))
                                    (real_mult_positive sq
                                       (real_inv_pos sp Hsp) Hsq
                                       (real_inv_pos_pos sp Hsp)))
                          (real_log (real_mult sq (real_inv_pos sp Hsp))
                                    (real_mult_positive sq
                                       (real_inv_pos sp Hsp) Hsq
                                       (real_inv_pos_pos sp Hsp))))) _).
    - exact (RealSetoid.real_eq_opp_compat _ _ HLD).
    - exact (real_opp_plus (real_log (real_mult sq (real_inv_pos sp Hsp))
                                     (real_mult_positive sq
                                        (real_inv_pos sp Hsp) Hsq
                                        (real_inv_pos_pos sp Hsp)))
                           (real_log (real_mult sq (real_inv_pos sp Hsp))
                                     (real_mult_positive sq
                                        (real_inv_pos sp Hsp) Hsq
                                        (real_inv_pos_pos sp Hsp)))). }
  unfold real_kl_term.
  apply (real_eq_trans
           (real_mult p (real_opp (real_log (real_mult q (real_inv_pos p Hp))
                                (real_mult_positive q (real_inv_pos p Hp) Hq
                                   (real_inv_pos_pos p Hp)))))
           (real_mult p
              (real_plus
                 (real_opp (real_log (real_mult sq (real_inv_pos sp Hsp))
                                     (real_mult_positive sq
                                        (real_inv_pos sp Hsp) Hsq
                                        (real_inv_pos_pos sp Hsp))))
                 (real_opp (real_log (real_mult sq (real_inv_pos sp Hsp))
                                     (real_mult_positive sq
                                        (real_inv_pos sp Hsp) Hsq
                                        (real_inv_pos_pos sp Hsp))))))
           (real_mult d2_two
              (real_mult p (real_opp
                 (real_log (real_mult sq (real_inv_pos sp Hsp))
                           (real_mult_positive sq (real_inv_pos sp Hsp)
                              Hsq (real_inv_pos_pos sp Hsp))))))).
  - apply (RealSetoid.real_eq_mult_compat p
             (real_opp (real_log (real_mult q (real_inv_pos p Hp))
                                 (real_mult_positive q (real_inv_pos p Hp)
                                    Hq (real_inv_pos_pos p Hp))))
             p
             (real_plus
                (real_opp (real_log (real_mult sq (real_inv_pos sp Hsp))
                                    (real_mult_positive sq
                                       (real_inv_pos sp Hsp) Hsq
                                       (real_inv_pos_pos sp Hsp))))
                (real_opp (real_log (real_mult sq (real_inv_pos sp Hsp))
                                    (real_mult_positive sq
                                       (real_inv_pos sp Hsp) Hsq
                                       (real_inv_pos_pos sp Hsp)))))).
    + apply real_eq_refl.
    + exact Hneg.
  - apply (real_eq_trans
             (real_mult p
                (real_plus
                   (real_opp (real_log (real_mult sq (real_inv_pos sp Hsp))
                                       (real_mult_positive sq
                                          (real_inv_pos sp Hsp) Hsq
                                          (real_inv_pos_pos sp Hsp))))
                   (real_opp (real_log (real_mult sq (real_inv_pos sp Hsp))
                                       (real_mult_positive sq
                                          (real_inv_pos sp Hsp) Hsq
                                          (real_inv_pos_pos sp Hsp))))))
             (real_plus
                (real_mult p (real_opp (real_log (real_mult sq
                                                    (real_inv_pos sp Hsp))
                                                  (real_mult_positive sq
                                                     (real_inv_pos sp Hsp)
                                                     Hsq
                                                     (real_inv_pos_pos sp Hsp)))))
                (real_mult p (real_opp (real_log (real_mult sq
                                                    (real_inv_pos sp Hsp))
                                                  (real_mult_positive sq
                                                     (real_inv_pos sp Hsp)
                                                     Hsq
                                                     (real_inv_pos_pos sp Hsp))))))
             (real_mult d2_two
                (real_mult p (real_opp
                   (real_log (real_mult sq (real_inv_pos sp Hsp))
                             (real_mult_positive sq (real_inv_pos sp Hsp)
                                Hsq (real_inv_pos_pos sp Hsp))))))).
    + exact (real_distrib p (real_opp (real_log (real_mult sq
                             (real_inv_pos sp Hsp))
                             (real_mult_positive sq (real_inv_pos sp Hsp)
                                Hsq (real_inv_pos_pos sp Hsp))))
               (real_opp (real_log (real_mult sq (real_inv_pos sp Hsp))
                                   (real_mult_positive sq
                                      (real_inv_pos sp Hsp) Hsq
                                      (real_inv_pos_pos sp Hsp))))).
    + exact (d2_double (real_mult p (real_opp
               (real_log (real_mult sq (real_inv_pos sp Hsp))
                         (real_mult_positive sq (real_inv_pos sp Hsp)
                            Hsq (real_inv_pos_pos sp Hsp)))))).
Qed.

(* ---- 6. H term expansion: (sp−sq)^2 == p + q − two·(sp·sq) (witness square substitution) ---- *)

Lemma dhe_h2_term_expand : forall (p q sp sq : Real)
  (Hspe : real_eq (real_mult sp sp) p) (Hsqe : real_eq (real_mult sq sq) q),
  real_eq (p2_tvsq sp sq)
          (real_plus (real_plus p q)
                     (real_opp (real_mult d2_two (real_mult sp sq)))).
Proof.
  intros p q sp sq Hspe Hsqe.
  apply (real_eq_trans (p2_tvsq sp sq)
           (real_plus (real_mult sp sp)
                      (real_plus (real_mult sq sq)
                                 (real_mult (real_opp d2_two)
                                            (real_mult sp sq))))
           (real_plus (real_plus p q)
                      (real_opp (real_mult d2_two (real_mult sp sq))))).
  - d2_ring_eq.
  - apply (real_eq_trans
             (real_plus (real_mult sp sp)
                        (real_plus (real_mult sq sq)
                                   (real_mult (real_opp d2_two)
                                              (real_mult sp sq))))
             (real_plus (real_plus (real_mult sp sp) (real_mult sq sq))
                        (real_mult (real_opp d2_two) (real_mult sp sq)))
             (real_plus (real_plus p q)
                        (real_opp (real_mult d2_two (real_mult sp sq))))).
    + apply real_plus_assoc.
    + apply (RealSetoid.real_eq_plus_compat
               (real_plus (real_mult sp sp) (real_mult sq sq))
               (real_mult (real_opp d2_two) (real_mult sp sq))
               (real_plus p q)
               (real_opp (real_mult d2_two (real_mult sp sq)))).
      * apply (RealSetoid.real_eq_plus_compat (real_mult sp sp)
                 (real_mult sq sq) p q).
        -- exact Hspe.
        -- exact Hsqe.
      * exact (real_eq_sym
                 (real_opp (real_mult d2_two (real_mult sp sq)))
                 (real_mult (real_opp d2_two) (real_mult sp sq))
                 (real_opp_mult_r d2_two (real_mult sp sq))).
Qed.

(* ---- 7. root-ratio lower arm (single-engine core): −(sp·sq) + p ≤_B p·(−L) ---- *)
(*   real_log_le_linear_B at t := sq·inv(sp): log t ≤_B t−1 *)
(*   gives 1−t ≤_B −log t (reversed by leb3_le_b_opp_rev), then multiplied by p *)
(*   as a positive scale; p·t == sp·sq closes in the ring (right cancellation by *)
(*   sp·inv(sp) == 1). *)

Lemma dhe_log_root_ratio_bound : forall (p q sp sq : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hsp : real_lt real_zero sp) (Hsq : real_lt real_zero sq)
  (Hspe : real_eq (real_mult sp sp) p) (Hsqe : real_eq (real_mult sq sq) q),
  real_le_b (real_plus (real_opp (real_mult sp sq)) p)
            (real_mult p (real_opp
               (real_log (real_mult sq (real_inv_pos sp Hsp))
                         (real_mult_positive sq (real_inv_pos sp Hsp)
                            Hsq (real_inv_pos_pos sp Hsp))))).
Proof.
  intros p q sp sq Hp Hq Hsp Hsq Hspe Hsqe.
  assert (E1 : real_le_b (real_log (real_mult sq (real_inv_pos sp Hsp))
                                   (real_mult_positive sq
                                      (real_inv_pos sp Hsp) Hsq
                                      (real_inv_pos_pos sp Hsp)))
                         (real_plus (real_mult sq (real_inv_pos sp Hsp))
                                    (real_opp real_one)))
    by exact (real_log_le_linear_B (real_mult sq (real_inv_pos sp Hsp))
                                   (real_mult_positive sq
                                      (real_inv_pos sp Hsp) Hsq
                                      (real_inv_pos_pos sp Hsp))).
  assert (E2 : real_le_b
                 (real_opp (real_plus (real_mult sq (real_inv_pos sp Hsp))
                                      (real_opp real_one)))
                 (real_opp (real_log (real_mult sq (real_inv_pos sp Hsp))
                                     (real_mult_positive sq
                                        (real_inv_pos sp Hsp) Hsq
                                        (real_inv_pos_pos sp Hsp)))))
    by exact (leb3_le_b_opp_rev _ _ E1).
  assert (E3 : real_le_b
                 (real_plus (real_opp (real_mult sq (real_inv_pos sp Hsp)))
                            real_one)
                 (real_opp (real_log (real_mult sq (real_inv_pos sp Hsp))
                                     (real_mult_positive sq
                                        (real_inv_pos sp Hsp) Hsq
                                        (real_inv_pos_pos sp Hsp))))).
  { apply (leb3_le_b_eq_l
             (real_opp (real_plus (real_mult sq (real_inv_pos sp Hsp))
                                  (real_opp real_one)))
             (real_plus (real_opp (real_mult sq (real_inv_pos sp Hsp)))
                        real_one)
             (real_opp (real_log (real_mult sq (real_inv_pos sp Hsp))
                                 (real_mult_positive sq
                                    (real_inv_pos sp Hsp) Hsq
                                    (real_inv_pos_pos sp Hsp))))).
    - apply (real_eq_trans
               (real_opp (real_plus (real_mult sq (real_inv_pos sp Hsp))
                                    (real_opp real_one)))
               (real_plus (real_opp (real_mult sq (real_inv_pos sp Hsp)))
                          (real_opp (real_opp real_one)))
               (real_plus (real_opp (real_mult sq (real_inv_pos sp Hsp)))
                          real_one)).
      + exact (real_opp_plus (real_mult sq (real_inv_pos sp Hsp))
                             (real_opp real_one)).
      + apply (RealSetoid.real_eq_plus_compat
                 (real_opp (real_mult sq (real_inv_pos sp Hsp)))
                 (real_opp (real_opp real_one))
                 (real_opp (real_mult sq (real_inv_pos sp Hsp)))
                 real_one
                 (real_eq_refl (real_opp (real_mult sq
                                            (real_inv_pos sp Hsp))))
                 (real_opp_opp real_one)).
    - exact E2. }
  assert (E4 : real_le_b
                 (real_mult p
                    (real_plus (real_opp (real_mult sq
                                             (real_inv_pos sp Hsp)))
                               real_one))
                 (real_mult p (real_opp
                    (real_log (real_mult sq (real_inv_pos sp Hsp))
                              (real_mult_positive sq
                                 (real_inv_pos sp Hsp) Hsq
                                 (real_inv_pos_pos sp Hsp))))))
    by exact (leb3_le_b_pos_scale_l
                (real_plus (real_opp (real_mult sq (real_inv_pos sp Hsp)))
                           real_one)
                (real_opp (real_log (real_mult sq (real_inv_pos sp Hsp))
                                    (real_mult_positive sq
                                       (real_inv_pos sp Hsp) Hsq
                                       (real_inv_pos_pos sp Hsp))))
                p E3 Hp).
(* left-end reshape: p·((−t)+1) == −(p·t) + p == −(sp·sq) + p *)
  apply (leb3_le_b_eq_l
           (real_mult p
              (real_plus (real_opp (real_mult sq (real_inv_pos sp Hsp)))
                         real_one))
           (real_plus (real_opp (real_mult sp sq)) p)
           (real_mult p (real_opp
              (real_log (real_mult sq (real_inv_pos sp Hsp))
                        (real_mult_positive sq (real_inv_pos sp Hsp)
                           Hsq (real_inv_pos_pos sp Hsp)))))).
  - apply (real_eq_trans
             (real_mult p
                (real_plus (real_opp (real_mult sq (real_inv_pos sp Hsp)))
                           real_one))
             (real_plus (real_mult p
                            (real_opp (real_mult sq
                                         (real_inv_pos sp Hsp))))
                        (real_mult p real_one))
             (real_plus (real_opp (real_mult sp sq)) p)).
    + exact (real_distrib p
               (real_opp (real_mult sq (real_inv_pos sp Hsp))) real_one).
    + apply (real_eq_trans
               (real_plus (real_mult p
                              (real_opp (real_mult sq
                                           (real_inv_pos sp Hsp))))
                          (real_mult p real_one))
               (real_plus (real_opp (real_mult p
                                        (real_mult sq
                                           (real_inv_pos sp Hsp))))
                          p)
               (real_plus (real_opp (real_mult sp sq)) p)).
      * apply (RealSetoid.real_eq_plus_compat
                 (real_mult p
                    (real_opp (real_mult sq (real_inv_pos sp Hsp))))
                 (real_mult p real_one)
                 (real_opp (real_mult p
                              (real_mult sq (real_inv_pos sp Hsp))))
                 p).
      -- exact (real_mult_opp_l p (real_mult sq (real_inv_pos sp Hsp))).
      -- exact (real_mult_one p).
      * apply (RealSetoid.real_eq_plus_compat
                 (real_opp (real_mult p (real_mult sq
                                           (real_inv_pos sp Hsp))))
                 p (real_opp (real_mult sp sq)) p).
        { apply (RealSetoid.real_eq_opp_compat
                   (real_mult p (real_mult sq (real_inv_pos sp Hsp)))
                   (real_mult sp sq)).
(* p·(sq·inv sp) == sp·sq: substitute sp^2 == p, then right-cancel by sp·inv(sp) == 1 *)
          apply (real_eq_trans
                   (real_mult p (real_mult sq (real_inv_pos sp Hsp)))
                   (real_mult (real_mult sp sp)
                              (real_mult sq (real_inv_pos sp Hsp)))
                   (real_mult sp sq)).
          - apply (RealSetoid.real_eq_mult_compat p
                     (real_mult sq (real_inv_pos sp Hsp))
                     (real_mult sp sp)
                     (real_mult sq (real_inv_pos sp Hsp))).
            + apply real_eq_sym. exact Hspe.
            + apply real_eq_refl.
          - apply (real_eq_trans
                     (real_mult (real_mult sp sp)
                                (real_mult sq (real_inv_pos sp Hsp)))
                     (real_mult (real_mult sp sq)
                                (real_mult sp (real_inv_pos sp Hsp)))
                     (real_mult sp sq)).
            + exact (dhe_ring_shuffle4 sp sp sq (real_inv_pos sp Hsp)).
            + apply (real_eq_trans
                       (real_mult (real_mult sp sq)
                                  (real_mult sp (real_inv_pos sp Hsp)))
                       (real_mult (real_mult sp sq) real_one)
                       (real_mult sp sq)).
              * apply (RealSetoid.real_eq_mult_compat
                         (real_mult sp sq)
                         (real_mult sp (real_inv_pos sp Hsp))
                         (real_mult sp sq) real_one).
                -- apply real_eq_refl.
                -- exact (real_inv_pos_correct sp Hsp).
              * apply real_mult_one. }
        { apply real_eq_refl. }
  - exact E4.
Qed.

(* ---- 8. pointwise core: H term ≤_B gap (gap := kl + (y−x)) ---- *)
(*   the difference element == two·(p·(−L) − (−sp·sq+p)) ≥_B 0 (piece 7 scaled); *)
(*   the H term is expanded by piece 6, kl is substituted by two·p·(−L) via piece *)
(*   5, and the normalization cancellation is pure ring. *)

Lemma dhe_gap_ge_h2term : forall (p q sp sq : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hsp : real_lt real_zero sp) (Hsq : real_lt real_zero sq)
  (Hspe : real_eq (real_mult sp sp) p) (Hsqe : real_eq (real_mult sq sq) q),
  real_le_b (p2_tvsq sp sq)
            (real_plus (real_kl_term p q Hp Hq)
                       (real_plus q (real_opp p))).
Proof.
  intros p q sp sq Hp Hq Hsp Hsq Hspe Hsqe.
  assert (HKL : real_eq (real_kl_term p q Hp Hq)
                        (real_mult d2_two
                           (real_mult p (real_opp
                              (real_log (real_mult sq (real_inv_pos sp Hsp))
                                        (real_mult_positive sq
                                           (real_inv_pos sp Hsp) Hsq
                                           (real_inv_pos_pos sp Hsp)))))))
    by exact (dhe_kl_twoL p q sp sq Hp Hq Hsp Hsq Hspe Hsqe).
  assert (HRB : real_le_b (real_plus (real_opp (real_mult sp sq)) p)
                          (real_mult p (real_opp
                             (real_log (real_mult sq (real_inv_pos sp Hsp))
                                       (real_mult_positive sq
                                          (real_inv_pos sp Hsp) Hsq
                                          (real_inv_pos_pos sp Hsp))))))
    by exact (dhe_log_root_ratio_bound p q sp sq Hp Hq Hsp Hsq Hspe Hsqe).
(* doubling scale: two·(−sp·sq+p) ≤_B two·p·(−L) *)
  assert (HE4 : real_le_b
                  (real_mult d2_two (real_plus (real_opp (real_mult sp sq)) p))
                  (real_mult d2_two
                     (real_mult p (real_opp
                        (real_log (real_mult sq (real_inv_pos sp Hsp))
                                  (real_mult_positive sq
                                     (real_inv_pos sp Hsp) Hsq
                                     (real_inv_pos_pos sp Hsp)))))))
    by exact (leb3_le_b_pos_scale_l
                (real_plus (real_opp (real_mult sp sq)) p)
                (real_mult p (real_opp
                   (real_log (real_mult sq (real_inv_pos sp Hsp))
                             (real_mult_positive sq (real_inv_pos sp Hsp)
                                Hsq (real_inv_pos_pos sp Hsp)))))
                d2_two HRB d2_two_pos).
  unfold real_le_b. intros e He.
(* eps form of the nonnegative difference: 0 < (two·p·(−L) + e) + −(two·(−sp·sq+p)) *)
  assert (H0 : real_lt real_zero
                 (real_plus
                    (real_plus
                       (real_mult d2_two
                          (real_mult p (real_opp
                             (real_log (real_mult sq
                                          (real_inv_pos sp Hsp))
                                        (real_mult_positive sq
                                           (real_inv_pos sp Hsp) Hsq
                                           (real_inv_pos_pos sp Hsp))))))
                       e)
                    (real_opp (real_mult d2_two
                                  (real_plus (real_opp (real_mult sp sq))
                                             p))))).
  { exact (real_lt_opp_plus
             (real_mult d2_two (real_plus (real_opp (real_mult sp sq)) p))
             (real_plus
                (real_mult d2_two
                   (real_mult p (real_opp
                      (real_log (real_mult sq (real_inv_pos sp Hsp))
                                (real_mult_positive sq
                                   (real_inv_pos sp Hsp) Hsq
                                   (real_inv_pos_pos sp Hsp))))))
                e)
             (HE4 e He)). }
(* reshape: 0 < two·p·(−L) + (−two·(−sp·sq+p) + e) (pure ring rearrangement) *)
  assert (H0' : real_lt real_zero
                  (real_plus
                     (real_mult d2_two
                        (real_mult p (real_opp
                           (real_log (real_mult sq (real_inv_pos sp Hsp))
                                     (real_mult_positive sq
                                        (real_inv_pos sp Hsp) Hsq
                                        (real_inv_pos_pos sp Hsp))))))
                     (real_plus
                        (real_opp (real_mult d2_two
                                      (real_plus (real_opp (real_mult sp sq))
                                                 p)))
                        e))).
  { apply (RealSetoid.real_lt_id_r real_zero
             (real_plus
                (real_plus
                   (real_mult d2_two
                      (real_mult p (real_opp
                         (real_log (real_mult sq (real_inv_pos sp Hsp))
                                   (real_mult_positive sq
                                      (real_inv_pos sp Hsp) Hsq
                                      (real_inv_pos_pos sp Hsp))))))
                e)
                (real_opp (real_mult d2_two
                              (real_plus (real_opp (real_mult sp sq))
                                         p))))
             (real_plus
                (real_mult d2_two
                   (real_mult p (real_opp
                      (real_log (real_mult sq (real_inv_pos sp Hsp))
                                (real_mult_positive sq
                                   (real_inv_pos sp Hsp) Hsq
                                   (real_inv_pos_pos sp Hsp))))))
                (real_plus
                   (real_opp (real_mult d2_two
                              (real_plus (real_opp (real_mult sp sq))
                                         p)))
                   e))).
    - remember (real_mult d2_two
                  (real_mult p (real_opp
                     (real_log (real_mult sq (real_inv_pos sp Hsp))
                               (real_mult_positive sq
                                  (real_inv_pos sp Hsp) Hsq
                                  (real_inv_pos_pos sp Hsp)))))) as XB.
      d2_ring_eq.
    - exact H0. }
(* translate: C + 0 < C + difference + e, C := p + q − two·sp·sq *)
  apply (RealSetoid.real_lt_id_l (p2_tvsq sp sq)
           (real_plus (real_plus p q)
                      (real_opp (real_mult d2_two (real_mult sp sq))))
           (real_plus
              (real_plus (real_kl_term p q Hp Hq)
                         (real_plus q (real_opp p)))
              e)).
  - exact (dhe_h2_term_expand p q sp sq Hspe Hsqe).
  - apply (RealSetoid.real_lt_id_r
             (real_plus (real_plus p q)
                        (real_opp (real_mult d2_two (real_mult sp sq))))
             (real_plus
                (real_plus
                   (real_plus p q)
                   (real_opp (real_mult d2_two (real_mult sp sq))))
                (real_plus
                   (real_mult d2_two
                      (real_mult p (real_opp
                         (real_log (real_mult sq (real_inv_pos sp Hsp))
                                   (real_mult_positive sq
                                      (real_inv_pos sp Hsp) Hsq
                                      (real_inv_pos_pos sp Hsp))))))
                (real_plus
                   (real_opp (real_mult d2_two
                              (real_plus (real_opp (real_mult sp sq))
                                         p)))
                   e)))
             (real_plus (real_plus (real_kl_term p q Hp Hq)
                                   (real_plus q (real_opp p))) e)).
    + apply (real_eq_trans
               (real_plus
                  (real_plus
                     (real_plus p q)
                     (real_opp (real_mult d2_two (real_mult sp sq))))
                  (real_plus
                     (real_mult d2_two
                        (real_mult p (real_opp
                           (real_log (real_mult sq (real_inv_pos sp Hsp))
                                     (real_mult_positive sq
                                        (real_inv_pos sp Hsp) Hsq
                                        (real_inv_pos_pos sp Hsp))))))
                  (real_plus
                     (real_opp (real_mult d2_two
                                (real_plus (real_opp (real_mult sp sq))
                                           p)))
                     e)))
               (real_plus
                  (real_plus
                     (real_mult d2_two
                        (real_mult p (real_opp
                           (real_log (real_mult sq (real_inv_pos sp Hsp))
                                     (real_mult_positive sq
                                        (real_inv_pos sp Hsp) Hsq
                                        (real_inv_pos_pos sp Hsp))))))
                     (real_plus q (real_opp p)))
                  e)
               (real_plus (real_plus (real_kl_term p q Hp Hq)
                                     (real_plus q (real_opp p))) e)).
      * remember (real_mult d2_two
                    (real_mult p (real_opp
                       (real_log (real_mult sq (real_inv_pos sp Hsp))
                                 (real_mult_positive sq
                                    (real_inv_pos sp Hsp) Hsq
                                    (real_inv_pos_pos sp Hsp)))))) as XB.
        d2_ring_eq.
      * apply (RealSetoid.real_eq_plus_compat
                 (real_plus
                    (real_mult d2_two
                       (real_mult p (real_opp
                          (real_log (real_mult sq (real_inv_pos sp Hsp))
                                    (real_mult_positive sq
                                       (real_inv_pos sp Hsp) Hsq
                                       (real_inv_pos_pos sp Hsp))))))
                    (real_plus q (real_opp p)))
                 e
                 (real_plus (real_kl_term p q Hp Hq)
                            (real_plus q (real_opp p)))
                 e).
        -- apply (RealSetoid.real_eq_plus_compat
                     (real_mult d2_two
                        (real_mult p (real_opp
                           (real_log (real_mult sq (real_inv_pos sp Hsp))
                                     (real_mult_positive sq
                                        (real_inv_pos sp Hsp) Hsq
                                        (real_inv_pos_pos sp Hsp))))))
                     (real_plus q (real_opp p))
                     (real_kl_term p q Hp Hq)
                     (real_plus q (real_opp p))).
          ** apply real_eq_sym. exact HKL.
          ** apply real_eq_refl.
        -- apply real_eq_refl.
    + apply (RealSetoid.real_lt_id_l
               (real_plus (real_plus p q)
                          (real_opp (real_mult d2_two (real_mult sp sq))))
               (real_plus
                  (real_plus (real_plus p q)
                             (real_opp (real_mult d2_two
                                          (real_mult sp sq))))
                  real_zero)
               (real_plus
                  (real_plus
                     (real_plus p q)
                     (real_opp (real_mult d2_two (real_mult sp sq))))
                  (real_plus
                     (real_mult d2_two
                        (real_mult p (real_opp
                           (real_log (real_mult sq (real_inv_pos sp Hsp))
                                     (real_mult_positive sq
                                        (real_inv_pos sp Hsp) Hsq
                                        (real_inv_pos_pos sp Hsp))))))
                  (real_plus
                     (real_opp (real_mult d2_two
                                (real_plus (real_opp (real_mult sp sq))
                                           p)))
                     e)))).
      * apply real_eq_sym. apply real_plus_zero.
      * exact (real_lt_plus_translate
                 (real_plus (real_plus p q)
                            (real_opp (real_mult d2_two
                                         (real_mult sp sq))))
                 real_zero
                 (real_plus
                    (real_mult d2_two
                       (real_mult p (real_opp
                          (real_log (real_mult sq (real_inv_pos sp Hsp))
                                    (real_mult_positive sq
                                       (real_inv_pos sp Hsp) Hsq
                                       (real_inv_pos_pos sp Hsp))))))
                    (real_plus
                       (real_opp (real_mult d2_two
                          (real_plus (real_opp (real_mult sp sq)) p)))
                       e)) H0').
Qed.

(* ---- 9. main theorem: H^2 ≤_B KL2 (two points, Bishop-form exit, zero Or branch) ---- *)
(*   both arms run the pointwise core (piece 8) merged by plus_compat and closed *)
(*   by substituting back via dkc_kl2_eq_gaps (use of piece 2).  The *)
(*   normalizations kl2 == gap1 + gap2 and H^2 == Hterm1 + Hterm2 are completed *)
(*   inside each arm; the main theorem is pure assembly. *)

Theorem dhe_h2_le_kl2 : forall (p q sp sq sp1 sq1 : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q))
  (Hsp : real_lt real_zero sp) (Hsq : real_lt real_zero sq)
  (Hsp1 : real_lt real_zero sp1) (Hsq1 : real_lt real_zero sq1)
  (Hspe : real_eq (real_mult sp sp) p) (Hsqe : real_eq (real_mult sq sq) q)
  (Hsp1e : real_eq (real_mult sp1 sp1) (p2_one_minus p))
  (Hsq1e : real_eq (real_mult sq1 sq1) (p2_one_minus q)),
  real_le_b (dhe_h2 p q sp sq sp1 sq1) (p2_kl2 p q Hp Hq Hp1 Hq1).
Proof.
  intros p q sp sq sp1 sq1 Hp Hq Hp1 Hq1 Hsp Hsq Hsp1 Hsq1
    Hspe Hsqe Hsp1e Hsq1e.
  apply (leb3_le_b_eq_r (dhe_h2 p q sp sq sp1 sq1)
           (real_plus
              (real_plus (real_kl_term p q Hp Hq)
                         (real_plus q (real_opp p)))
              (real_plus
                 (real_kl_term (p2_one_minus p) (p2_one_minus q) Hp1 Hq1)
                 (real_plus (p2_one_minus q)
                            (real_opp (p2_one_minus p)))))
           (p2_kl2 p q Hp Hq Hp1 Hq1)).
  - exact (real_le_b_plus_compat
             (p2_tvsq sp sq)
             (real_plus (real_kl_term p q Hp Hq)
                        (real_plus q (real_opp p)))
             (p2_tvsq sp1 sq1)
             (real_plus (real_kl_term (p2_one_minus p) (p2_one_minus q)
                                    Hp1 Hq1)
                        (real_plus (p2_one_minus q)
                                   (real_opp (p2_one_minus p))))
             (dhe_gap_ge_h2term p q sp sq Hp Hq Hsp Hsq Hspe Hsqe)
             (dhe_gap_ge_h2term (p2_one_minus p) (p2_one_minus q) sp1 sq1
                Hp1 Hq1 Hsp1 Hsq1 Hsp1e Hsq1e)).
  - apply real_eq_sym. exact (dkc_kl2_eq_gaps p q Hp Hq Hp1 Hq1).
Qed.

(* ---- 10. pnt transport recognition: H^2 ≤_B pnt_kl2 (no fourth alias, by the no-alias contract) ---- *)

Theorem dhe_h2_le_kl2_pnt : forall (p q sp sq sp1 sq1 : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q))
  (Hsp : real_lt real_zero sp) (Hsq : real_lt real_zero sq)
  (Hsp1 : real_lt real_zero sp1) (Hsq1 : real_lt real_zero sq1)
  (Hspe : real_eq (real_mult sp sp) p) (Hsqe : real_eq (real_mult sq sq) q)
  (Hsp1e : real_eq (real_mult sp1 sp1) (p2_one_minus p))
  (Hsq1e : real_eq (real_mult sq1 sq1) (p2_one_minus q)),
  real_le_b (dhe_h2 p q sp sq sp1 sq1) (pnt_kl2 p q Hp Hq Hp1 Hq1).
Proof.
  intros p q sp sq sp1 sq1 Hp Hq Hp1 Hq1 Hsp Hsq Hsp1 Hsq1
    Hspe Hsqe Hsp1e Hsq1e.
  apply (leb3_le_b_eq_r (dhe_h2 p q sp sq sp1 sq1)
           (p2_kl2 p q Hp Hq Hp1 Hq1) (pnt_kl2 p q Hp Hq Hp1 Hq1)).
  - exact (dhe_h2_le_kl2 p q sp sq sp1 sq1 Hp Hq Hp1 Hq1 Hsp Hsq Hsp1 Hsq1
             Hspe Hsqe Hsp1e Hsq1e).
  - exact (dkc_kl2_pnt_eq p q Hp Hq Hp1 Hq1).
Qed.

(* ---- 11. corollary A (eps-form exit): H^2 < KL2 + eps, explicit per eps ---- *)

Theorem dhe_h2_le_kl2_eps : forall (p q sp sq sp1 sq1 : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q))
  (Hsp : real_lt real_zero sp) (Hsq : real_lt real_zero sq)
  (Hsp1 : real_lt real_zero sp1) (Hsq1 : real_lt real_zero sq1)
  (Hspe : real_eq (real_mult sp sp) p) (Hsqe : real_eq (real_mult sq sq) q)
  (Hsp1e : real_eq (real_mult sp1 sp1) (p2_one_minus p))
  (Hsq1e : real_eq (real_mult sq1 sq1) (p2_one_minus q))
  (eps : Real) (Heps : real_lt real_zero eps),
  real_lt (dhe_h2 p q sp sq sp1 sq1)
          (real_plus (p2_kl2 p q Hp Hq Hp1 Hq1) eps).
Proof.
  intros p q sp sq sp1 sq1 Hp Hq Hp1 Hq1 Hsp Hsq Hsp1 Hsq1
    Hspe Hsqe Hsp1e Hsq1e eps Heps.
  exact (dhe_h2_le_kl2 p q sp sq sp1 sq1 Hp Hq Hp1 Hq1 Hsp Hsq Hsp1 Hsq1
           Hspe Hsqe Hsp1e Hsq1e eps Heps).
Qed.

(* ---- 12. Bishop nonnegativity of H^2 (sum of squares, real_square_nonneg_B finisher) ---- *)

Theorem dhe_h2_nonneg : forall (p q sp sq sp1 sq1 : Real),
  real_le_b real_zero (dhe_h2 p q sp sq sp1 sq1).
Proof.
  intros p q sp sq sp1 sq1.
  apply (leb3_le_b_eq_l (real_plus real_zero real_zero) real_zero
           (dhe_h2 p q sp sq sp1 sq1)).
  - apply real_plus_zero.
  - exact (real_le_b_plus_compat real_zero (p2_tvsq sp sq)
             real_zero (p2_tvsq sp1 sq1)
             (real_square_nonneg_B (p2_diff sp sq))
             (real_square_nonneg_B (p2_diff sp1 sq1))).
Qed.

(* ---- 13. corollary B (equality side): KL2 == 0 gives H^2 == 0 ---- *)
(*   H^2 ≤_B KL2 == 0 (main theorem + eq_r) and 0 ≤_B H^2 (piece 12); *)
(*   Bishop antisymmetry closes. *)

Theorem dhe_kl2_zero_of_h2_zero : forall (p q sp sq sp1 sq1 : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q))
  (Hsp : real_lt real_zero sp) (Hsq : real_lt real_zero sq)
  (Hsp1 : real_lt real_zero sp1) (Hsq1 : real_lt real_zero sq1)
  (Hspe : real_eq (real_mult sp sp) p) (Hsqe : real_eq (real_mult sq sq) q)
  (Hsp1e : real_eq (real_mult sp1 sp1) (p2_one_minus p))
  (Hsq1e : real_eq (real_mult sq1 sq1) (p2_one_minus q))
  (Hkl : real_eq (p2_kl2 p q Hp Hq Hp1 Hq1) real_zero),
  real_eq (dhe_h2 p q sp sq sp1 sq1) real_zero.
Proof.
  intros p q sp sq sp1 sq1 Hp Hq Hp1 Hq1 Hsp Hsq Hsp1 Hsq1
    Hspe Hsqe Hsp1e Hsq1e Hkl.
  assert (Hle : real_le_b (dhe_h2 p q sp sq sp1 sq1) real_zero).
  { apply (leb3_le_b_eq_r (dhe_h2 p q sp sq sp1 sq1)
             (p2_kl2 p q Hp Hq Hp1 Hq1) real_zero).
    - exact (dhe_h2_le_kl2 p q sp sq sp1 sq1 Hp Hq Hp1 Hq1 Hsp Hsq Hsp1
               Hsq1 Hspe Hsqe Hsp1e Hsq1e).
    - exact Hkl. }
  exact (gibbe2_le_b_antisym (dhe_h2 p q sp sq sp1 sq1) real_zero Hle
           (dhe_h2_nonneg p q sp sq sp1 sq1)).
Qed.

(* ---- 14. sqrt witness extraction slot (downstream supply): 0 < d gives a positive witness ---- *)
(*   real_sqrt_exists returns (r, 0 ≤ r and r·r == d); the r == 0 case is excluded *)
(*   by contradiction with d == 0 and real_lt_irrefl, closing as 0 < r. *)

Theorem dhe_sqrt_witness : forall (d : Real) (Hd : real_lt real_zero d),
  sigT (fun r : Real =>
        sigT (fun _ : real_lt real_zero r =>
              real_eq (real_mult r r) d)).
Proof.
  intros d Hd.
  destruct (real_sqrt_exists d (inl Hd)) as [r [Hr Hreq]].
  destruct Hr as [Hrlt | Hr0].
  - exact (existT (fun r : Real =>
              sigT (fun _ : real_lt real_zero r =>
                    real_eq (real_mult r r) d))
             r
             (existT (fun _ : real_lt real_zero r =>
                    real_eq (real_mult r r) d)
                Hrlt Hreq)).
  - exfalso.
    assert (Hdz : real_eq d real_zero).
    { apply (real_eq_trans d (real_mult r r) real_zero).
      - apply real_eq_sym. exact Hreq.
      - apply (real_eq_trans (real_mult r r)
                 (real_mult real_zero real_zero) real_zero).
        + apply (RealSetoid.real_eq_mult_compat r r real_zero real_zero
                   (real_eq_sym real_zero r Hr0) (real_eq_sym real_zero r Hr0)).
        + apply real_mult_zero. }
    exact (match real_lt_irrefl real_zero
             (RealSetoid.real_lt_id_r real_zero d real_zero Hdz Hd) with end).
Qed.

(* ---- 15. four-witness packaged corollary: positive p,q give witness existence and H^2 ≤_B KL2 in one bundle ---- *)
(*   (four positive witnesses extracted via AttnSqrt + main theorem assembled *)
(*     directly — end to end: the sqrt extraction branch is taken once per point, *)
(*     and no square root is formed again anywhere.) *)

Theorem dhe_h2_le_kl2_of_sqrt : forall (p q : Real)
  (Hp : real_lt real_zero p) (Hq : real_lt real_zero q)
  (Hp1 : real_lt real_zero (p2_one_minus p))
  (Hq1 : real_lt real_zero (p2_one_minus q)),
  sigT (fun sp : Real =>
        sigT (fun sq : Real =>
        sigT (fun sp1 : Real =>
        sigT (fun sq1 : Real =>
          real_le_b (dhe_h2 p q sp sq sp1 sq1)
                    (p2_kl2 p q Hp Hq Hp1 Hq1))))).
Proof.
  intros p q Hp Hq Hp1 Hq1.
  destruct (dhe_sqrt_witness p Hp) as [sp [Hspl Hspe]].
  destruct (dhe_sqrt_witness q Hq) as [sq [Hsql Hsqe]].
  destruct (dhe_sqrt_witness (p2_one_minus p) Hp1) as [sp1 [Hsp1l Hsp1e]].
  destruct (dhe_sqrt_witness (p2_one_minus q) Hq1) as [sq1 [Hsq1l Hsq1e]].
  exact (existT
           (fun sp : Real =>
              sigT (fun sq : Real =>
                    sigT (fun sp1 : Real =>
                          sigT (fun sq1 : Real =>
                                real_le_b (dhe_h2 p q sp sq sp1 sq1)
                                          (p2_kl2 p q Hp Hq Hp1 Hq1)))))
           sp
           (existT
              (fun sq : Real =>
                 sigT (fun sp1 : Real =>
                       sigT (fun sq1 : Real =>
                             real_le_b (dhe_h2 p q sp sq sp1 sq1)
                                       (p2_kl2 p q Hp Hq Hp1 Hq1))))
              sq
              (existT
                 (fun sp1 : Real =>
                    sigT (fun sq1 : Real =>
                          real_le_b (dhe_h2 p q sp sq sp1 sq1)
                                    (p2_kl2 p q Hp Hq Hp1 Hq1)))
                 sp1
                 (existT
                    (fun sq1 : Real =>
                       real_le_b (dhe_h2 p q sp sq sp1 sq1)
                                 (p2_kl2 p q Hp Hq Hp1 Hq1))
                    sq1
                    (dhe_h2_le_kl2 p q sp sq sp1 sq1 Hp Hq Hp1 Hq1
                       Hspl Hsql Hsp1l Hsq1l Hspe Hsqe Hsp1e Hsq1e))))).
Qed.

(* ---- 99. tail audit ---- *)
Print Assumptions dhe_h2_le_kl2.
Print Assumptions dhe_h2_le_kl2_pnt.
Print Assumptions dhe_h2_le_kl2_eps.
Print Assumptions dhe_h2_nonneg.
Print Assumptions dhe_kl2_zero_of_h2_zero.
Print Assumptions dhe_sqrt_witness.
Print Assumptions dhe_h2_le_kl2_of_sqrt.
