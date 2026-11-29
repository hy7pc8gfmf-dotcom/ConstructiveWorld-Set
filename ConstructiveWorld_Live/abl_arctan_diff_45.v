(* ========================================================================= *)
(* Module   : abl_arctan_diff_45                                           *)
(* Mission. Three results closing the equal-step chain of the arctan-     *)
(*            difference axis: (1) abl9_arctan_arg_wd (tail-agreement     *)
(*            transfers to cauchy_real_arctan by real_eq); (2)            *)
(*            abl9_Hcert_real (path-denominator positivity 0 < 1+(x+h)x   *)
(*            from |x_n| <= 1 pointwise and |h| < 1/4); (3)               *)
(*            abl9_const_chain (equal-step values phi(t_N) and phi(0)     *)
(*            agree by real_eq for small-span s).                         *)
(* Dependencies. S01_BaseRing (NatLe), S02_CauchyComplete (Real,         *)
(*            real_eq/real_lt/real_le, QltT/QleT'/QeqT bridge family,    *)
(*            real_* projections), S03_QExp (real_abs/real_abs_proj),     *)
(*            S09_EntropyReal (q_lt_minus_shift), S11_TP3B5               *)
(*            (cauchy_real_arctan, arctan_real_proj, arctan_partial,      *)
(*            b3r_one_proj), abl_arctan_diff_20 (abl9_q_path_den,         *)
(*            Stdlib QArith/Lia.                                          *)
(* References. NsepBudgetVerify.v (header and audit form);                *)
(*            S01_BaseRing.v and LW0LeibWindow.v (decidable Q-order       *)
(* Constructivity. statement faces are Set-sorted throughout: rational    *)
(*            order and agreement use the decidable forms QltT/QleT'/     *)
(*            QeqT and NatLe (the tail-agreement and index-bound faces    *)
(*            are stated in these decidable forms); real_lt is S02's      *)
(*            sigT carrier whose components hold only the decidable       *)
(*            QltT face (declared here per the mirrored-carrier rule);    *)
(*            Qeq/Qle/Qlt appear only inside proof bodies; no axioms,     *)
(*            no admits; every lemma is closed by Defined since all       *)
(*            conclusions are Set-valued (no Qed proof bridge here).      *)
(* Build. rocq c -native-compiler no -q -Q <Live root> "" single shot.   *)
(* ========================================================================= *)

Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import S03_QExp.
Require Import S09_EntropyReal.
Require Import S11_TP3B5.
Require Import abl_arctan_diff_20.
Require Import abl_arctan_cert_bridge_21.
From Stdlib Require Import QArith.QArith QArith.Qabs.
From Stdlib Require Import Lia.

(* ============================================================ *)
(* Section W1: argument well-definedness for cauchy_real_arctan.        *)
(*   The projection identity arctan_real_proj is a QeqT point identity, *)
(*   so tail agreement of the arguments transports to agreement of the  *)
(*   arctan values; abl9_brg_pt_eq then lifts it to real_eq.            *)
(* ============================================================ *)

Lemma abl9_arctan_arg_wd : forall (u v : Real)
  (Hu : forall n : nat, QleT' (Qabs (projT1 u n)) 1)
  (Hv : forall n : nat, QleT' (Qabs (projT1 v n)) 1)
  (N : nat),
  (forall n : nat, NatLe N n -> QeqT (projT1 u n) (projT1 v n)) ->
  real_eq (cauchy_real_arctan u Hu) (cauchy_real_arctan v Hv).
Proof.
  intros u v Hu Hv N Hpt.
  apply (abl9_brg_pt_eq _ _ N). intros n Hn.
  apply qeq_imp_qeqT.
  assert (Pu : projT1 (cauchy_real_arctan u Hu) n
               == arctan_partial n (projT1 u n))
    by (apply qeqT_imp_qeq; exact (arctan_real_proj u Hu n)).
  assert (Pv : projT1 (cauchy_real_arctan v Hv) n
               == arctan_partial n (projT1 v n))
    by (apply qeqT_imp_qeq; exact (arctan_real_proj v Hv n)).
  rewrite Pu. rewrite Pv.
  rewrite (qeqT_imp_qeq (projT1 u n) (projT1 v n) (Hpt n Hn)).
  ring.
Defined.

(* ============================================================ *)
(* Section W2: the Real-layer positivity certificate of the path        *)
(*   denominator. From |x_n| <= 1 and the eventual bound |h| < 1/4,     *)
(*   the point engine abl9_q_path_den gives 3/4 <= 1+(x_n+h_n)x_n on    *)
(*   the tail, hence 1/2 < 1+(x+h)x as a real_lt fact (eps = 1/2).      *)
(* ============================================================ *)

Lemma abl9_Hcert_real : forall (x h : Real)
  (Hx : forall n : nat, QleT' (Qabs (projT1 x n)) 1)
  (Hh4 : real_lt (real_abs h) (real_const (1 # 4))),
  real_lt real_zero (real_plus real_one (real_mult (real_plus x h) x)).
Proof.
  intros x h Hx Hh4.
  destruct Hh4 as [e [He [N HN]]].
  exists (1 # 2). split.
  - apply Qlt_to_QltT. unfold Qlt. simpl. lia.
  - exists N. intros n Hn.
    (* the |h| < 1/4 tail bound, with both carrier projections unfolded *)
    assert (Hcst : projT1 (real_const (1 # 4)) n - projT1 (real_abs h) n
                   == (1 # 4) - Qabs (projT1 h n)).
    { rewrite (qeqT_imp_qeq _ _ (real_const_proj (1 # 4) n)).
      rewrite (qeqT_imp_qeq _ _ (real_abs_proj h n)).
      reflexivity. }
    assert (Hlt2 : QltT (Qabs (projT1 h n)) ((1 # 4) - e)).
    { apply (q_lt_minus_shift e (1 # 4) (Qabs (projT1 h n))).
      apply (abl9_QltT_transfer_r e
               (projT1 (real_const (1 # 4)) n - projT1 (real_abs h) n)
               ((1 # 4) - Qabs (projT1 h n)) Hcst (HN n Hn)). }
    assert (Hhn4 : Qle (Qabs (projT1 h n)) (1 # 4)).
    { apply (Qle_trans (Qabs (projT1 h n)) ((1 # 4) - e) (1 # 4)).
      - apply Qlt_le_weak. apply QltT_to_Qlt. exact Hlt2.
      - assert (He0q : Qle 0 e)
          by (apply Qlt_le_weak; apply QltT_to_Qlt; exact He).
        apply (Qle_trans ((1 # 4) - e) ((1 # 4) - e + 0) (1 # 4)).
        + apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring.
        + apply (Qle_trans ((1 # 4) - e + 0) ((1 # 4) - e + e) (1 # 4)).
          * apply Qplus_le_compat.
            -- apply Qle_refl.
            -- exact He0q.
          * apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. ring. }
    assert (Hxa : Qle (Qabs (projT1 x n)) 1).
    { apply (QleT'_to_Qle (Qabs (projT1 x n)) 1). exact (Hx n). }
    pose proof (abl9_q_path_den (projT1 x n) (projT1 h n) Hxa Hhn4) as Hd.
    apply Qlt_to_QltT.
    apply (Qlt_le_trans (1 # 2) (3 # 4)
             (projT1 (real_plus real_one (real_mult (real_plus x h) x)) n
              - projT1 real_zero n)).
    + unfold Qlt. simpl. lia.
    + assert (HY : projT1 (real_plus real_one (real_mult (real_plus x h) x)) n
                   == 1 + (projT1 x n + projT1 h n) * projT1 x n).
      { rewrite (qeqT_imp_qeq _ _ (real_plus_proj real_one
                   (real_mult (real_plus x h) x) n)).
        rewrite (qeqT_imp_qeq _ _ (real_mult_proj (real_plus x h) x n)).
        rewrite (qeqT_imp_qeq _ _ (real_plus_proj x h n)).
        rewrite (qeqT_imp_qeq _ _ (b3r_one_proj n)).
        reflexivity. }
      assert (H0 : 1 + (projT1 x n + projT1 h n) * projT1 x n
                   == projT1 (real_plus real_one (real_mult (real_plus x h) x)) n
                      - projT1 real_zero n).
      { rewrite HY. cbn [projT1 real_zero]. ring. }
      apply (Qle_trans (3 # 4)
               (1 + (projT1 x n + projT1 h n) * projT1 x n)
               (projT1 (real_plus real_one (real_mult (real_plus x h) x)) n
                - projT1 real_zero n)).
      * exact (QleT'_to_Qle _ _ Hd).
      * apply QleT'_to_Qle. apply qeq_imp_qle. apply qeq_imp_qeqT. exact H0.
Defined.

(* ============================================================ *)
(* Section W3: the equal-step chain over iterated sums.                 *)
(*   abl9_powN s i is the i-fold iterated sum t_0 = 0, t_{i+1} =        *)
(*   t_i + s. One uniform increment estimate per base point plus the    *)
(*   single-step criterion abl9_const_crit chains along N by induction  *)
(*   through real_eq_trans.                                             *)
(* ============================================================ *)

Fixpoint abl9_powN (s : Real) (i : nat) : Real :=
  match i with
  | O => real_zero
  | Datatypes.S i' => real_plus (abl9_powN s i') s
  end.

(* NatLe step faces over the successor, through the le constructor le_S. *)
Lemma natle_le_S : forall (i N : nat), NatLe i N -> NatLe i (Datatypes.S N).
Proof.
  intros i N Hi.
  apply NatLe_lift. apply (le_S i N).
  apply NatLe_drop. exact Hi.
Defined.

Lemma natle_succ_diag : forall N : nat, NatLe N (Datatypes.S N).
Proof.
  intros N. apply natle_le_S. apply NatLe_refl.
Defined.

Lemma abl9_const_chain : forall (phi : Real -> Real) (N : nat) (s delta : Real),
  real_lt real_zero delta ->
  real_lt (real_abs s) delta ->
  (forall i : nat, NatLe i N ->
     forall (eps eps' : Real), real_lt real_zero eps -> real_lt real_zero eps' ->
     real_le (real_abs (real_plus (phi (real_plus (abl9_powN s i) s))
                        (real_opp (phi (abl9_powN s i)))))
             (real_plus (real_mult eps (real_abs s)) eps')) ->
  real_eq (phi (abl9_powN s N)) (phi real_zero).
Proof.
  intros phi N s delta Hdelta Hspan.
  induction N as [| N IH].
  - intros Hstep. cbn [abl9_powN]. apply real_eq_refl.
  - intros Hstep.
    apply (real_eq_trans (phi (abl9_powN s (Datatypes.S N)))
                         (phi (abl9_powN s N)) (phi real_zero)).
    + exact (abl9_const_crit phi (abl9_powN s N) s delta Hdelta Hspan
               (fun (eps eps' : Real) (Heps : real_lt real_zero eps)
                   (Heps' : real_lt real_zero eps') =>
                  Hstep N (natle_succ_diag N) eps eps' Heps Heps')).
    + exact (IH (fun (i : nat) (Hi : NatLe i N) (eps eps' : Real)
                    (Heps : real_lt real_zero eps)
                    (Heps' : real_lt real_zero eps') =>
                   Hstep i (natle_le_S i N Hi) eps eps' Heps Heps')).
Defined.

(* ============================================================ *)
(* Section W4: assumption audit -- one Print Assumptions per theorem.   *)
(* ============================================================ *)

Print Assumptions natle_le_S.
Print Assumptions natle_succ_diag.
Print Assumptions abl9_arctan_arg_wd.
Print Assumptions abl9_Hcert_real.
Print Assumptions abl9_const_chain.
