(* Mission. hya_covering_cert module (Zeng-side pi-normality return batch SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library.
   References. pi-normality return packs, batch SETCI-RSI-MINT2-PI-ZENG;
     provenance: the pi-normality return directory (batch SETCI-RSI-MINT2-PI-ZENG).
   Constructivity. scan-clean: admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* Mission.        Module B of the pi-normality return batch: the covering    *)
(*                 congruence certificate face. A finite certificate shape (a *)
(*                 list of modulus/residue class pairs), a fixpoint checker   *)
(*                 that decides covering completeness of the certificate over *)
(*                 one sweep period M, and the reliability lemma: inside a    *)
(*                 Section whose Hypotheses carry (a) per-class nonvanishing  *)
(*                 of the linear form n |-> A*n + B modulo the class modulus  *)
(*                 and (b) checker acceptance, the linear form vanishes       *)
(*                 nowhere on Z. Certificate data is left OPEN: no concrete   *)
(*                 certificate is minted here; the pilot module backfills     *)
(*                 concrete data against the checker.                         *)
(* Honest anchor.  Pi normality is NOT proven here or anywhere else in this  *)
(*                 layer of the development. The two Hypotheses are premise  *)
(*                 carriers (the registered Section-Hypothesis exception to  *)
(*                 the zero-axiom discipline); the global nonvanishing       *)
(*                 conclusion is conditional on them. No theorem below       *)
(*                 asserts normality of any concrete constant, and no        *)
(*                 readout-level quantity is quoted as a theorem.            *)
(* Layer ledger.   The L3 covering-congruence line this module serves is     *)
(*                 [open-problem]-layer program material (brief section 4).    *)
(*                 Everything compiled below is [proven]-receipt-layer       *)
(*                 material, unconditional except the stated Section         *)
(*                 hypotheses; open-problem-layer talk stays in comments and   *)
(*                 never touches the compiled statements.                    *)
(* Checker scope.  cert_covers_complete decides acceptance of the            *)
(*                 certificate at a stated sweep period M. Soundness (the    *)
(*                 direction the reliability lemma uses) is compiled below.  *)
(*                 The converse direction (every genuine finite cover is     *)
(*                 accepted at a suitable M, via lcm) is NOT cast here and   *)
(*                 is registered as an open gap of this batch.               *)
(* Negative controls. Three proven-rejected wrong certificates (empty,      *)
(*                 incomplete, period-mismatched) and two proven-accepted    *)
(*                 correct certificates are compiled as boolean Examples.    *)
(* Dependencies.   Rocq Stdlib (Bool, List, ZArith) only; admission-free and       *)
(*                 postulate-free, no Skip, no Classical logic.        *)
(* References.     Shared brief: the pi-normality brief in OUT/pi-zeng/,      *)
(*                 sections 3 and 4 (L3 line, Section-Hypothesis exception,   *)
(*                 negative-control quota). Section-Hypothesis precedent:     *)
(*                 ConstructiveWorld_Live/abl_concmix_step_calc.v:631-655.    *)
(*                 Naming note: the work order writes the certificate type   *)
(*                 as list (mod Z x res Z); "mod" is a reserved keyword of   *)
(*                 the Rocq lexer, so the two carriers are wrapped as the    *)
(*                 records cmod / cres and cert is a list of their pairs.    *)
(* ========================================================================= *)

From Stdlib Require Import Bool List Lia ZArith.
Import ListNotations.
Open Scope Z_scope.

(* -- Certificate shape (data left empty for the pilot module) -- *)

Record cmod := CMod { cmod_v : Z }.
Record cres := CRes { cres_v : Z }.

Definition cert := list (cmod * cres).

(* -- Single-class coverage: class (m, r) covers the shift s when m is      *)
(* -- positive and s = r (mod m) -- *)

Definition cls_covers (p : cmod * cres) (s : Z) : bool :=
  (0 <? cmod_v (fst p)) &&
  ((s - cres_v (snd p)) mod cmod_v (fst p) =? 0).

(* -- Checker, part 1: does some listed class cover the shift s? -- *)

Fixpoint cert_covers_shift (c : cert) (s : Z) : bool :=
  match c with
  | [] => false
  | p :: c' => cls_covers p s || cert_covers_shift c' s
  end.

(* -- Checker, part 2: residue sweep over 0..k -- *)

Fixpoint sys_covers_nat (c : cert) (k : nat) : bool :=
  match k with
  | O => cert_covers_shift c 0
  | S k' => cert_covers_shift c (Z.of_nat (S k')) && sys_covers_nat c k'
  end.

(* -- Checker, part 3: every class modulus is positive and divides M --     *)
(* -- (this gate is what lifts a sweep-period cover to a global cover) --  *)

Fixpoint cert_periods_ok (c : cert) (M : Z) : bool :=
  match c with
  | [] => true
  | p :: c' =>
      (0 <? cmod_v (fst p)) &&
      (M mod cmod_v (fst p) =? 0) &&
      cert_periods_ok c' M
  end.

(* -- Covering-completeness decision at sweep period M -- *)

Definition cert_covers_complete (c : cert) (M : Z) : bool :=
  (0 <? M) && cert_periods_ok c M && sys_covers_nat c (Z.to_nat (M - 1)).

(* -- Checker semantics (receipt layer) -- *)

Lemma cls_covers_sem :
  forall p s, cls_covers p s = true ->
    0 < cmod_v (fst p) /\
    exists q : Z, s = cres_v (snd p) + cmod_v (fst p) * q.
Proof.
  intros p s H. unfold cls_covers in H.
  apply andb_true_iff in H. destruct H as [Hm Hmod].
  apply Z.ltb_lt in Hm. apply Z.eqb_eq in Hmod.
  destruct p as [m r]. simpl in Hm, Hmod. simpl.
  split; [exact Hm |].
  assert (Hne : cmod_v m <> 0) by lia.
  apply (Zmod_divides (s - cres_v r) (cmod_v m) Hne) in Hmod.
  destruct Hmod as [q Hq].
  exists q. lia.
Qed.

Lemma cert_covers_shift_sem :
  forall c s, cert_covers_shift c s = true ->
    exists p, In p c /\ cls_covers p s = true.
Proof.
  induction c as [| p c IH]; intros s H; simpl in H.
  - discriminate H.
  - apply orb_true_iff in H. destruct H as [H | H].
    + exists p. split; [left; reflexivity | exact H].
    + destruct (IH s H) as [p' [Hin Hcls']].
      exists p'. split; [right; exact Hin | exact Hcls'].
Qed.

Lemma cert_periods_ok_sem :
  forall c M, cert_periods_ok c M = true ->
    forall p, In p c ->
      0 < cmod_v (fst p) /\ exists k : Z, M = cmod_v (fst p) * k.
Proof.
  induction c as [| p0 c IH]; intros M H p Hin; simpl in H.
  - destruct Hin.
  - apply andb_true_iff in H. destruct H as [Hpm Htail].
    apply andb_true_iff in Hpm. destruct Hpm as [Hpos Hmod].
    apply Z.ltb_lt in Hpos. apply Z.eqb_eq in Hmod.
    assert (Hne : cmod_v (fst p0) <> 0) by lia.
    destruct Hin as [Heq | Hin].
    + subst p0.
      split; [exact Hpos |].
      apply (Zmod_divides M (cmod_v (fst p)) Hne) in Hmod.
      destruct Hmod as [k2 HMk].
      exists k2. exact HMk.
    + apply IH with (M := M); assumption.
Qed.

Lemma sys_covers_nat_sem :
  forall k c, sys_covers_nat c k = true ->
    forall s, 0 <= s -> s <= Z.of_nat k -> cert_covers_shift c s = true.
Proof.
  induction k as [| k IH]; intros c H s H0 H1; simpl in H.
  - assert (Hs0 : s = 0) by lia. rewrite Hs0. exact H.
  - apply andb_true_iff in H. destruct H as [Hhead Htail].
    destruct (Z.eq_dec s (Z.of_nat (S k))) as [Heq | Hne].
    + rewrite Heq. exact Hhead.
    + apply IH with (s := s); [exact Htail | exact H0 | lia].
Qed.

(* -- Linear form carried by the certificate face -- *)

Definition linform (A B n : Z) : Z := A * n + B.

(* -- Reliability lemma (conditional face; Section premise carrier) -- *)

Section CoveringSoundness.

Variable A B : Z.
Variable c : cert.
Variable M : Z.

(* Premise 1: on every listed class the linear form avoids 0 modulo the    *)
(* class modulus (per-class assumption of the work order).                 *)
Hypothesis cert_ok :
  Forall (fun p : cmod * cres =>
            0 < cmod_v (fst p) /\
            linform A B (cres_v (snd p)) mod cmod_v (fst p) <> 0) c.

(* Premise 2: the checker accepts the certificate at sweep period M.       *)
Hypothesis cover_ok : cert_covers_complete c M = true.

Theorem linform_nonzero_covered : forall n : Z, linform A B n <> 0.
Proof.
  intros n.
  unfold cert_covers_complete in cover_ok.
  apply andb_true_iff in cover_ok. destruct cover_ok as [Hpb Hsweep].
  apply andb_true_iff in Hpb. destruct Hpb as [Hpos Hper].
  apply Z.ltb_lt in Hpos.
  assert (Hs : 0 <= n mod M < M) by (apply Z.mod_pos_bound; exact Hpos).
  assert (Hsw : cert_covers_shift c (n mod M) = true).
  { apply (sys_covers_nat_sem (Z.to_nat (M - 1)) c Hsweep (n mod M));
      [lia | rewrite Z2Nat.id by lia; lia]. }
  destruct (cert_covers_shift_sem c (n mod M) Hsw) as [p [Hin Hcls]].
  destruct (cert_periods_ok_sem c M Hper p Hin) as [Hmpos [k HMk]].
  destruct (cls_covers_sem p (n mod M) Hcls) as [_ [q Hcq]].
  (* the sweep shift s = n mod M satisfies n = s + M * Q, and m divides M,  *)
  (* so both class facts compose: n = r + m * (k * Q + q)                   *)
  assert (HMne : M <> 0) by lia.
  assert (Hnq : n = n mod M + M * (n / M)).
  { pose proof (Z.div_mod n M HMne) as Hd0.
    rewrite Z.add_comm in Hd0.
    exact Hd0. }
  remember (n / M) as Q eqn:HQ.
  assert (Hn : n = cres_v (snd p) + cmod_v (fst p) * (k * Q + q)).
  { rewrite Hnq, Hcq.
    replace (M * Q) with (cmod_v (fst p) * k * Q)
      by (rewrite HMk; ring).
    ring. }
  (* per-class assumption on class p *)
  rewrite Forall_forall in cert_ok.
  destruct (cert_ok p Hin) as [_ Hmodr].
  (* linform n = linform r + m * (A * (k * Q + q)), so its residue equals   *)
  (* linform r modulo m                                                     *)
  assert (Hcong : linform A B n mod cmod_v (fst p)
                  = linform A B (cres_v (snd p)) mod cmod_v (fst p)).
  { unfold linform in *.
    rewrite Hn.
    replace (A * (cres_v (snd p) + cmod_v (fst p) * (k * Q + q)) + B)
      with (A * cres_v (snd p) + B + A * (k * Q + q) * cmod_v (fst p))
      by ring.
    apply Z.mod_add. lia. }
  intros Hzero. rewrite Hzero in Hcong.
  replace (0 mod cmod_v (fst p)) with 0 in Hcong by reflexivity.
  symmetry in Hcong. contradiction.
Qed.

End CoveringSoundness.

(* -- Negative controls: wrong certificate data must be rejected. --       *)
(* -- NC1: the empty certificate covers nothing (reject at M=5). --        *)

Example neg_ctl_empty_cert : cert_covers_complete [] 5 = false.
Proof. vm_compute. reflexivity. Qed.

(* -- NC2: the single class (2,0) misses the odd residue; the sweep        *)
(* -- rejects at M=2. --                                                   *)

Example neg_ctl_incomplete_cert :
  cert_covers_complete [pair (CMod 2) (CRes 0)] 2 = false.
Proof. vm_compute. reflexivity. Qed.

(* -- NC3: the sweep succeeds but the period gate fails (3 does not        *)
(* -- divide 2); the checker must reject. This is the soundness-critical   *)
(* -- branch: without the period gate this wrong certificate would pass.   *)

Example neg_ctl_period_mismatch :
  cert_covers_complete [pair (CMod 3) (CRes 0); pair (CMod 3) (CRes 1)] 2 = false.
Proof. vm_compute. reflexivity. Qed.

(* -- Positive controls: correct certificate data is accepted. -- *)

Example pos_ctl_parity_cert :
  cert_covers_complete [pair (CMod 2) (CRes 0); pair (CMod 2) (CRes 1)] 2 = true.
Proof. vm_compute. reflexivity. Qed.

Example pos_ctl_four_class_cert :
  cert_covers_complete [pair (CMod 4) (CRes 0); pair (CMod 4) (CRes 1);
                        pair (CMod 4) (CRes 2); pair (CMod 4) (CRes 3)] 4 = true.
Proof. vm_compute. reflexivity. Qed.

(* -- Control certificates: assumption audit of the theorem. -- *)

Print Assumptions linform_nonzero_covered.
