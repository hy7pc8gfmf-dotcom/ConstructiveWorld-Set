(* Mission. cp89 closure stage face (structural).
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith List Bool Lia.

Require Import leaf_machine.
Require Import cp89c_s2_leaf_period.

(* The predicate of one row on its interval [b, c): F at least s on the  *)
(* upper rows, F below s on the lower rows.  The level is the one of the *)
(* row.                                                                   *)
Definition cp89_I_ok (sbc : N * N * N) : bool :=
  match sbc with
  | (s, b, c) =>
      forallb (fun n => Z.leb (Z.of_N s) (cp89_F n)) (cp89_seqN (N.to_nat (N.sub c b)) b)
  end.

Definition cp89_J_ok (sbc : N * N * N) : bool :=
  match sbc with
  | (s, b, c) =>
      forallb (fun n => Z.ltb (cp89_F n) (Z.of_N s)) (cp89_seqN (N.to_nat (N.sub c b)) b)
  end.

(* The scan of all rows is stated in the form in which the validity      *)
(* lemmas read it, so that no later step compares the scan with a folded  *)
(* name of it.                                                            *)
Lemma cp89_pairs_scan_true :
  andb (forallb cp89_I_ok Ipairs) (forallb cp89_J_ok Jpairs) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma cp89_seqN_in_interval : forall b c n,
  (b <= n < c)%N -> In n (cp89_seqN (N.to_nat (N.sub c b)) b).
Proof.
  intros b c n Hn.
  apply (cp89_seqN_in (N.to_nat (N.sub c b)) b n).
  - lia.
  - rewrite N2Nat.id, N.add_comm, N.sub_add by lia. lia.
Qed.

Lemma cp89_I_ok_spec : forall s b c,
  cp89_I_ok (s, b, c) = true -> forall n, (b <= n < c)%N -> (Z.of_N s <= cp89_F n)%Z.
Proof.
  intros s b c H n Hn.
  change (forallb (fun n => Z.leb (Z.of_N s) (cp89_F n))
                   (cp89_seqN (N.to_nat (N.sub c b)) b) = true) in H.
  apply Z.leb_le.
  exact (proj1 (forallb_forall _ _) H n (cp89_seqN_in_interval b c n Hn)).
Qed.

Lemma cp89_J_ok_spec : forall s b c,
  cp89_J_ok (s, b, c) = true -> forall n, (b <= n < c)%N -> (cp89_F n < Z.of_N s)%Z.
Proof.
  intros s b c H n Hn.
  change (forallb (fun n => Z.ltb (cp89_F n) (Z.of_N s))
                   (cp89_seqN (N.to_nat (N.sub c b)) b) = true) in H.
  apply Z.ltb_lt.
  exact (proj1 (forallb_forall _ _) H n (cp89_seqN_in_interval b c n Hn)).
Qed.

Lemma cp89_pairs_upper_valid : forall s b c,
  In (s, b, c) Ipairs -> (0 < s)%N -> forall n, (b <= n < c)%N -> (Z.of_N s <= cp89_F n)%Z.
Proof.
  intros s b c Hin Hs n Hn.
  apply (cp89_I_ok_spec s b c).
  - exact (proj1 (forallb_forall _ _)
             (proj1 (proj1 (andb_true_iff _ _) cp89_pairs_scan_true)) (s, b, c) Hin).
  - exact Hn.
Qed.

Lemma cp89_pairs_lower_valid : forall s b c,
  In (s, b, c) Jpairs -> (0 < s)%N -> forall n, (b <= n < c)%N -> (cp89_F n < Z.of_N s)%Z.
Proof.
  intros s b c Hin Hs n Hn.
  apply (cp89_J_ok_spec s b c).
  - exact (proj1 (forallb_forall _ _)
             (proj2 (proj1 (andb_true_iff _ _) cp89_pairs_scan_true)) (s, b, c) Hin).
  - exact Hn.
Qed.
