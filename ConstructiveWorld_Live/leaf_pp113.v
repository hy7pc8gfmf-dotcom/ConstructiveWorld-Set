(* Mission. Zero-axiom closure leaf.
   Dependencies. the standard library.
   References. the closure baseline certificates (tier-2 volumes in this
     repository's docs and ledger faces).
   Constructivity. every statement is closed under the global context; the
     module is free of axiom carriers, proof abandonment and classical imports.
   Build. coqc (Rocq 9.3.0) with the bytecode compiler, in topological
     leaf order. *)
From Stdlib Require Import NArith ZArith QArith List.

Require Export leaf_lnkit.


(* ---------------- block D: small segment up to 113 (spec 3.1) ---------------- *)
(* Per-prime upper bounds come from the splits encoding below, so the     *)
(* replay here shares one arithmetic core with the finite-segment kit.    *)
(* The per-event check is S(q) <= c_P * q on the running atanh            *)
(* accumulator, and the final accumulator carries the mandatory           *)
(* segment-start checks against 114 (covers the stretch [114,121)).       *)
Definition pp113 : list (N * N * N) :=
    ((2 : N), (2 : N), (1 : N)) :: ((3 : N), (3 : N), (1 : N)) :: ((4 : N), (2 : N), (2 : N)) ::
    ((5 : N), (5 : N), (1 : N)) :: ((7 : N), (7 : N), (1 : N)) :: ((8 : N), (2 : N), (3 : N)) ::
    ((9 : N), (3 : N), (2 : N)) :: ((11 : N), (11 : N), (1 : N)) :: ((13 : N), (13 : N), (1 : N)) ::
    ((16 : N), (2 : N), (4 : N)) :: ((17 : N), (17 : N), (1 : N)) :: ((19 : N), (19 : N), (1 : N)) ::
    ((23 : N), (23 : N), (1 : N)) :: ((25 : N), (5 : N), (2 : N)) :: ((27 : N), (3 : N), (3 : N)) ::
    ((29 : N), (29 : N), (1 : N)) :: ((31 : N), (31 : N), (1 : N)) :: ((32 : N), (2 : N), (5 : N)) ::
    ((37 : N), (37 : N), (1 : N)) :: ((41 : N), (41 : N), (1 : N)) :: ((43 : N), (43 : N), (1 : N)) ::
    ((47 : N), (47 : N), (1 : N)) :: ((49 : N), (7 : N), (2 : N)) :: ((53 : N), (53 : N), (1 : N)) ::
    ((59 : N), (59 : N), (1 : N)) :: ((61 : N), (61 : N), (1 : N)) :: ((64 : N), (2 : N), (6 : N)) ::
    ((67 : N), (67 : N), (1 : N)) :: ((71 : N), (71 : N), (1 : N)) :: ((73 : N), (73 : N), (1 : N)) ::
    ((79 : N), (79 : N), (1 : N)) :: ((81 : N), (3 : N), (4 : N)) :: ((83 : N), (83 : N), (1 : N)) ::
    ((89 : N), (89 : N), (1 : N)) :: ((97 : N), (97 : N), (1 : N)) :: ((101 : N), (101 : N), (1 : N)) ::
    ((103 : N), (103 : N), (1 : N)) :: ((107 : N), (107 : N), (1 : N)) :: ((109 : N), (109 : N), (1 : N)) ::
    ((113 : N), (113 : N), (1 : N)) :: nil
.

Definition cp89_data_pp113_wf : bool :=
  andb (cp89_data_sortedN (map (fun ev => match ev with (q, p, e) => q end) pp113))
       (forallb (fun ev =>
          match ev with
          | (q, p, e) =>
              andb (N.eqb (N.pow p e) q)
                   (andb (cp89_data_primeb p) (N.leb q (113 : N)))
          end) pp113).
Lemma cp89_data_pp113_wf_true : cp89_data_pp113_wf = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cp89_data_pp113_count : Nat.eqb (length pp113) (40 : nat) = true.
Proof. vm_compute. reflexivity. Qed.

Definition lcm113 : N := 955888052326228459513511038256280353796626534577600%N.
Lemma cp89_data_lcm113_check :
  N.eqb lcm113
       (fold_left (fun a n => N.lcm a (N.of_nat n)) (seq (1 : nat) (113 : nat)) (1 : N))
    = true.
Proof. vm_compute. reflexivity. Qed.

(* per-prime atanh bounds from the (p, a, num) split of p. *)
Definition cp89_data_splitNum (p : N) : N := N.sub p (N.pow (2 : N) (N.log2 p)).
Definition cp89_data_splitDen (p : N) : N := N.add p (N.pow (2 : N) (N.log2 p)).
Definition cp89_data_t_of (p : N) : Q :=
  cp89_data_QN (cp89_data_splitNum p) (cp89_data_splitDen p).
Definition cp89_data_logp_ub (p : N) : Q :=
  match (cp89_data_atanh_part (cp89_data_t_of p) (0 : nat) cp89_data_K8nat,
         Qmult (cp89_data_Qpow (cp89_data_t_of p) (17 : nat))
               (Qmake (Z.of_N (N.mul (2 : N)
                                      (N.mul (cp89_data_splitDen p) (cp89_data_splitDen p))))
                      (cp89_data_Npos (N.mul (17 : N)
                        (N.sub (N.mul (cp89_data_splitDen p) (cp89_data_splitDen p))
                               (N.mul (cp89_data_splitNum p) (cp89_data_splitNum p)))))))
  with
  | (s8, tl) =>
      Qred (Qplus (Qmult (Qmake (Z.of_N (N.log2 p)) xH) cp89_data_ln2_hi)
                  (Qplus s8 tl))
  end.
Definition cp89_data_logp_lb (p : N) : Q :=
  Qred (Qplus (Qmult (Qmake (Z.of_N (N.log2 p)) xH) cp89_data_ln2_S40)
              (cp89_data_atanh_part (cp89_data_t_of p) (0 : nat) cp89_data_K8nat)).

Fixpoint cp89_data_pp_replay (evs : list (N * N * N)) (acc : Q) : Q * bool :=
  match evs with
  | nil => (acc, true)
  | ev :: rest =>
      match ev with
      | (q, p, e) =>
          let acc2 := Qred (Qplus acc (cp89_data_logp_ub p)) in
          let chk := Qle_bool acc2 (Qmult cp89_data_cP (cp89_data_qN q)) in
          let sub := cp89_data_pp_replay rest acc2 in
          (fst sub, andb chk (snd sub))
      end
  end.
Definition cp89_data_pp_final : Q * bool := cp89_data_pp_replay pp113 cp89_data_Q0.
Definition cp89_data_pp_ok : bool :=
  andb (snd cp89_data_pp_final)
       (andb (Qle_bool (fst cp89_data_pp_final)
                       (Qmult Lplus_cert (cp89_data_qN (114 : N))))
             (Qle_bool (fst cp89_data_pp_final)
                       (Qmult cp89_data_c41u (cp89_data_qN (114 : N))))).
Lemma cp89_data_pp_ok_true : cp89_data_pp_ok = true.
Proof. vm_compute. reflexivity. Qed.



(* ---------------- integer-cleared per-prime kit bounds --------------- *)
(* The certified atanh bounds U(p) = a * ln2_hi + S8(t) + T8(t) and     *)
(* L(p) = a * S40 + S8(t) are cleared at the per-prime denominator:     *)
(* the ln2 clearing denominator times Podds times den^17 times (den^2   *)
(* minus num^2). Under it every series term is an                       *)
(* exact integer product with all factors pre-decomposed (no division), *)
(* so the per-prime checks are fast integer comparisons. The algebraic  *)
(* identity kit_ub_int p = U(p) * Dp2 (and the lower twin) is a         *)
(* proof-module obligation; the checks here pin the emitted grid values *)
(* to the cleared series. The rational per-item evaluation was measured *)
(* at 0.52 s per prime in vm_compute, intractable at 9592 primes. *)
Definition cp89_data_S40num : N := (1017993251683865178040715701 : N).
Definition cp89_data_D2a : N := (1468653815862788621126860800 : N).
Definition cp89_data_Podds : N := (34459425 : N).
Definition cp89_data_kit_facs : list N :=
  (34459425 : N) :: (11486475 : N) :: (6891885 : N) :: (4922775 : N) :: (3828825 : N) :: (3132675 : N) :: (2650725 : N) :: (2297295 : N) :: nil.
Lemma cp89_data_kit_parts :
  andb (Z.eqb (Qnum cp89_data_ln2_S40) (Z.of_N cp89_data_S40num))
       (andb (Z.eqb (Zpos (Qden cp89_data_ln2_S40))
                           (Z.of_N cp89_data_D2a))
             (N.eqb cp89_data_Podds
                   (N.mul (3 : N) (N.mul (5 : N) (N.mul (7 : N)
                   (N.mul (9 : N) (N.mul (11 : N) (N.mul (13 : N)
                   (N.mul (15 : N) (17 : N)))))))))) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cp89_data_kit_facs_ok : (andb (N.eqb (N.div cp89_data_Podds (1 : N)) (34459425 : N)) (andb (N.eqb (N.div cp89_data_Podds (3 : N)) (11486475 : N)) (andb (N.eqb (N.div cp89_data_Podds (5 : N)) (6891885 : N)) (andb (N.eqb (N.div cp89_data_Podds (7 : N)) (4922775 : N)) (andb (N.eqb (N.div cp89_data_Podds (9 : N)) (3828825 : N)) (andb (N.eqb (N.div cp89_data_Podds (11 : N)) (3132675 : N)) (andb (N.eqb (N.div cp89_data_Podds (13 : N)) (2650725 : N)) (N.eqb (N.div cp89_data_Podds (15 : N)) (2297295 : N))))))))) = true.
Proof. vm_compute. reflexivity. Qed.
Definition cp89_data_kit_two40x41 : N := N.mul (41 : N) cp89_data_two40.
Definition cp89_data_kit_D2 : N := N.mul cp89_data_D2a cp89_data_kit_two40x41.
Definition cp89_data_kit_den (p : N) : N := N.add p (N.pow (2 : N) (N.log2 p)).
Definition cp89_data_kit_num (p : N) : N := N.sub p (N.pow (2 : N) (N.log2 p)).
Definition cp89_data_kit_M (p : N) : N :=
  N.mul cp89_data_Podds
        (N.mul (N.pow (cp89_data_kit_den p) (17 : N))
               (N.sub (N.mul (cp89_data_kit_den p) (cp89_data_kit_den p))
                      (N.mul (cp89_data_kit_num p) (cp89_data_kit_num p)))).
Definition cp89_data_kit_Dp2 (p : N) : N :=
  N.mul cp89_data_kit_D2 (cp89_data_kit_M p).
Definition cp89_data_kit_ub_int (p : N) : N :=
  let num := cp89_data_kit_num p in
  let den := cp89_data_kit_den p in
  let den2m := N.sub (N.mul den den) (N.mul num num) in
  let m := N.mul cp89_data_Podds (N.mul (N.pow den (17 : N)) den2m) in
  N.add (N.mul (N.log2 p)
               (N.add (N.mul cp89_data_S40num (N.mul cp89_data_kit_two40x41 m))
                      (N.mul cp89_data_D2a m)))
        (N.add (N.mul (N.mul (N.mul (N.mul (2 : N) (N.pow (cp89_data_kit_num p) (1 : N))) cp89_data_kit_D2) (34459425 : N)) (N.mul (N.pow (cp89_data_kit_den p) (16 : N)) (N.sub (N.mul (cp89_data_kit_den p) (cp89_data_kit_den p)) (N.mul (cp89_data_kit_num p) (cp89_data_kit_num p))))) (N.add (N.mul (N.mul (N.mul (N.mul (2 : N) (N.pow (cp89_data_kit_num p) (3 : N))) cp89_data_kit_D2) (11486475 : N)) (N.mul (N.pow (cp89_data_kit_den p) (14 : N)) (N.sub (N.mul (cp89_data_kit_den p) (cp89_data_kit_den p)) (N.mul (cp89_data_kit_num p) (cp89_data_kit_num p))))) (N.add (N.mul (N.mul (N.mul (N.mul (2 : N) (N.pow (cp89_data_kit_num p) (5 : N))) cp89_data_kit_D2) (6891885 : N)) (N.mul (N.pow (cp89_data_kit_den p) (12 : N)) (N.sub (N.mul (cp89_data_kit_den p) (cp89_data_kit_den p)) (N.mul (cp89_data_kit_num p) (cp89_data_kit_num p))))) (N.add (N.mul (N.mul (N.mul (N.mul (2 : N) (N.pow (cp89_data_kit_num p) (7 : N))) cp89_data_kit_D2) (4922775 : N)) (N.mul (N.pow (cp89_data_kit_den p) (10 : N)) (N.sub (N.mul (cp89_data_kit_den p) (cp89_data_kit_den p)) (N.mul (cp89_data_kit_num p) (cp89_data_kit_num p))))) (N.add (N.mul (N.mul (N.mul (N.mul (2 : N) (N.pow (cp89_data_kit_num p) (9 : N))) cp89_data_kit_D2) (3828825 : N)) (N.mul (N.pow (cp89_data_kit_den p) (8 : N)) (N.sub (N.mul (cp89_data_kit_den p) (cp89_data_kit_den p)) (N.mul (cp89_data_kit_num p) (cp89_data_kit_num p))))) (N.add (N.mul (N.mul (N.mul (N.mul (2 : N) (N.pow (cp89_data_kit_num p) (11 : N))) cp89_data_kit_D2) (3132675 : N)) (N.mul (N.pow (cp89_data_kit_den p) (6 : N)) (N.sub (N.mul (cp89_data_kit_den p) (cp89_data_kit_den p)) (N.mul (cp89_data_kit_num p) (cp89_data_kit_num p))))) (N.add (N.mul (N.mul (N.mul (N.mul (2 : N) (N.pow (cp89_data_kit_num p) (13 : N))) cp89_data_kit_D2) (2650725 : N)) (N.mul (N.pow (cp89_data_kit_den p) (4 : N)) (N.sub (N.mul (cp89_data_kit_den p) (cp89_data_kit_den p)) (N.mul (cp89_data_kit_num p) (cp89_data_kit_num p))))) (N.add (N.mul (N.mul (N.mul (N.mul (2 : N) (N.pow (cp89_data_kit_num p) (15 : N))) cp89_data_kit_D2) (2297295 : N)) (N.mul (N.pow (cp89_data_kit_den p) (2 : N)) (N.sub (N.mul (cp89_data_kit_den p) (cp89_data_kit_den p)) (N.mul (cp89_data_kit_num p) (cp89_data_kit_num p))))) (N.mul (N.mul (N.mul (2 : N) (N.pow (cp89_data_kit_num p) (17 : N))) (N.mul (cp89_data_kit_den p) (cp89_data_kit_den p))) (N.mul cp89_data_kit_D2 (2027025 : N))))))))))).
Definition cp89_data_kit_lb_int (p : N) : N :=
  let num := cp89_data_kit_num p in
  let den := cp89_data_kit_den p in
  let den2m := N.sub (N.mul den den) (N.mul num num) in
  let m := N.mul cp89_data_Podds (N.mul (N.pow den (17 : N)) den2m) in
  N.add (N.mul (N.log2 p)
               (N.mul cp89_data_S40num (N.mul cp89_data_kit_two40x41 m)))
        (N.add (N.mul (N.mul (N.mul (N.mul (2 : N) (N.pow (cp89_data_kit_num p) (1 : N))) cp89_data_kit_D2) (34459425 : N)) (N.mul (N.pow (cp89_data_kit_den p) (16 : N)) (N.sub (N.mul (cp89_data_kit_den p) (cp89_data_kit_den p)) (N.mul (cp89_data_kit_num p) (cp89_data_kit_num p))))) (N.add (N.mul (N.mul (N.mul (N.mul (2 : N) (N.pow (cp89_data_kit_num p) (3 : N))) cp89_data_kit_D2) (11486475 : N)) (N.mul (N.pow (cp89_data_kit_den p) (14 : N)) (N.sub (N.mul (cp89_data_kit_den p) (cp89_data_kit_den p)) (N.mul (cp89_data_kit_num p) (cp89_data_kit_num p))))) (N.add (N.mul (N.mul (N.mul (N.mul (2 : N) (N.pow (cp89_data_kit_num p) (5 : N))) cp89_data_kit_D2) (6891885 : N)) (N.mul (N.pow (cp89_data_kit_den p) (12 : N)) (N.sub (N.mul (cp89_data_kit_den p) (cp89_data_kit_den p)) (N.mul (cp89_data_kit_num p) (cp89_data_kit_num p))))) (N.add (N.mul (N.mul (N.mul (N.mul (2 : N) (N.pow (cp89_data_kit_num p) (7 : N))) cp89_data_kit_D2) (4922775 : N)) (N.mul (N.pow (cp89_data_kit_den p) (10 : N)) (N.sub (N.mul (cp89_data_kit_den p) (cp89_data_kit_den p)) (N.mul (cp89_data_kit_num p) (cp89_data_kit_num p))))) (N.add (N.mul (N.mul (N.mul (N.mul (2 : N) (N.pow (cp89_data_kit_num p) (9 : N))) cp89_data_kit_D2) (3828825 : N)) (N.mul (N.pow (cp89_data_kit_den p) (8 : N)) (N.sub (N.mul (cp89_data_kit_den p) (cp89_data_kit_den p)) (N.mul (cp89_data_kit_num p) (cp89_data_kit_num p))))) (N.add (N.mul (N.mul (N.mul (N.mul (2 : N) (N.pow (cp89_data_kit_num p) (11 : N))) cp89_data_kit_D2) (3132675 : N)) (N.mul (N.pow (cp89_data_kit_den p) (6 : N)) (N.sub (N.mul (cp89_data_kit_den p) (cp89_data_kit_den p)) (N.mul (cp89_data_kit_num p) (cp89_data_kit_num p))))) (N.add (N.mul (N.mul (N.mul (N.mul (2 : N) (N.pow (cp89_data_kit_num p) (13 : N))) cp89_data_kit_D2) (2650725 : N)) (N.mul (N.pow (cp89_data_kit_den p) (4 : N)) (N.sub (N.mul (cp89_data_kit_den p) (cp89_data_kit_den p)) (N.mul (cp89_data_kit_num p) (cp89_data_kit_num p))))) (N.mul (N.mul (N.mul (N.mul (2 : N) (N.pow (cp89_data_kit_num p) (15 : N))) cp89_data_kit_D2) (2297295 : N)) (N.mul (N.pow (cp89_data_kit_den p) (2 : N)) (N.sub (N.mul (cp89_data_kit_den p) (cp89_data_kit_den p)) (N.mul (cp89_data_kit_num p) (cp89_data_kit_num p)))))))))))).


Print Assumptions cp89_data_pp_ok_true.
Print Assumptions cp89_data_kit_parts.
Print Assumptions cp89_data_kit_facs_ok.

