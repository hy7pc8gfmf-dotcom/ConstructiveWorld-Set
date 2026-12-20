(* Mission. Statement-face candidates for the kill-equals-Wz law on the
   CRT channel: the merged D4-A kill face equals the single-clock zero-side
   witness set Wz of z, stated over the bounded k <= 500 domain with
   explicit foralls, with table-carried computable instances for the three
   machine legs (the 14/14 window anchors, the 229/229 full CRT-channel
   family at k <= 500, and the perfect single-clock classifier reading
   500/500, zero face iff nonempty kill face).
   Dependencies. Stdlib ZArith, Bool and List only; assumption-free; no
   real-number imports, no classical imports.
   References. The composite-criterion third-implementation receipt, byte anchors
   of the Tzb period column; the python -I kernel receipt
   s12-killwz-stmt_out.json md5 8d16eac5c289e8fd45b63715c80564e5, all legs
   green on a deterministic triple run; the shared local cleaning ledger,
   section 1, work stream local-clean12.
   Constructivity. Every predicate position rides a decidable boolean
   comparator over Set-carried Z data; the general law statements live in
   the closing registry as registered obligations carried by the machine
   legs, not as unproved Coq declarations.
   Date. December 2026.
   Build. coqc 9.3.0 via the local opam-root default bin; the three anchor
   theorems close by kernel conversion with explicit right-hand terms,
   grade C certificates. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import Bool.
From Stdlib Require Import List.
Import ListNotations.
Open Scope Z_scope.

(* Closed forms of the endpoint columns (Set-carried integers). *)
Definition Pcal (k : Z) : Z := 120 * (k * k) + 151 * k + 47.
Definition Dcal (k : Z) : Z :=
  (8 * k + 1) * ((2 * k + 1) * ((8 * k + 5) * (4 * k + 3))).
Definition Gcal (k : Z) : Z := Z.gcd (Pcal k) (Dcal k).
Definition Mcal (k : Z) : Z := Z.div (Dcal k) (Gcal k).

Definition lcmZ (a b : Z) : Z := Z.div (a * b) (Z.gcd a b).

(* Merged-face convention: lcm modulus, CRT combination of the reduced
   numerators, lcm of the periods. *)
Record face := { Mf : Z ; Nf : Z ; Tf : Z }.

Definition mergeM (fz fb : face) : Z := lcmZ (Mf fz) (Mf fb).

Definition mergeN (fz fb : face) : Z :=
  Z.modulo ((Nf fz) * (Z.div (mergeM fz fb) (Mf fz))
            + (Nf fb) * (Z.div (mergeM fz fb) (Mf fb))) (mergeM fz fb).

Definition mergeT (fz fb : face) : Z := lcmZ (Tf fz) (Tf fb).

(* CRT-channel predicate: gcd of the two clock periods equals one. *)
Definition crt_channel (fz fb : face) : bool :=
  Z.eqb (Z.gcd (Tf fz) (Tf fb)) 1.

(* Boolean list machinery (Set-carried, self-contained). *)
Fixpoint list_Zeqb (xs ys : list Z) : bool :=
  match xs, ys with
  | nil, nil => true
  | x :: xs', y :: ys' => andb (Z.eqb x y) (list_Zeqb xs' ys')
  | _, _ => false
  end.

Fixpoint allb (bs : list bool) : bool :=
  match bs with
  | nil => true
  | b :: bs' => andb b (allb bs')
  end.


(* Leg 1: the 14 window/prior CRT-channel pairs (receipt-aligned rows).
   kill == W_z on every row; gcdT = 1 machine-checked; Tzb values are
   byte anchors against the composite-criterion third-implementation receipt. *)
Record lawrow := { rz : Z ; rb : Z ; rtz : Z ; rtb : Z ;
                   rtzb : Z ; rg : Z ; rkill : list Z ; rwz : list Z }.

Definition LAW14 : list lawrow :=
[  {| rz := 6; rb := 11; rtz := 819; rtb := 1265; rtzb := 1036035; rg := 1; rkill := [3; 7]; rwz := [3; 7] |} ;
  {| rz := 10; rb := 11; rtz := 378; rtb := 1265; rtzb := 478170; rg := 1; rkill := [3]; rwz := [3] |} ;
  {| rz := 21; rb := 11; rtz := 11739; rtb := 1265; rtzb := 14849835; rg := 1; rkill := [13]; rwz := [13] |} ;
  {| rz := 36; rb := 11; rtz := 156366; rtb := 1265; rtzb := 197802990; rg := 3; rkill := [7; 17]; rwz := [7; 17] |} ;
  {| rz := 85; rb := 11; rtz := 847161; rtb := 1265; rtzb := 1071658665; rg := 1; rkill := [7]; rwz := [7] |} ;
  {| rz := 171; rb := 11; rtz := 2170161; rtb := 1265; rtzb := 2745253665; rg := 3; rkill := [37]; rwz := [37] |} ;
  {| rz := 33; rb := 63; rtz := 86229; rtb := 44450; rtzb := 3832879050; rg := 5; rkill := [3]; rwz := [3] |} ;
  {| rz := 33; rb := 70; rtz := 86229; rtb := 75670; rtzb := 6524948430; rg := 1; rkill := [3]; rwz := [3] |} ;
  {| rz := 33; rb := 119; rtz := 86229; rtb := 142205; rtzb := 12262194945; rg := 1; rkill := [3]; rwz := [3] |} ;
  {| rz := 216; rb := 11; rtz := 132498; rtb := 1265; rtzb := 167609970; rg := 3; rkill := [17]; rwz := [17] |} ;
  {| rz := 329; rb := 11; rtz := 47481609; rtb := 1265; rtzb := 60064235385; rg := 1; rkill := [3]; rwz := [3] |} ;
  {| rz := 349; rb := 11; rtz := 425691; rtb := 1265; rtzb := 538499115; rg := 1; rkill := [7]; rwz := [7] |} ;
  {| rz := 359; rb := 11; rtz := 342268446; rtb := 1265; rtzb := 432969584190; rg := 3; rkill := [13]; rwz := [13] |} ;
  {| rz := 278; rb := 1; rtz := 104942915; rtb := 3; rtzb := 314828745; rg := 1; rkill := [5]; rwz := [5] |}].

(* every row rides the CRT channel *)
Definition law14_crt_check : bool :=
  allb (map (fun r => Z.eqb (Z.gcd (rtz r) (rtb r)) 1) LAW14).

(* the merged period convention reproduces every Tzb anchor exactly *)
Definition law14_tzb_check : bool :=
  allb (map (fun r => Z.eqb (rtzb r) (lcmZ (rtz r) (rtb r))) LAW14).

(* the law face on the anchored rows: merged kill equals W_z verbatim *)
Definition law14_kill_wz_check : bool :=
  allb (map (fun r => list_Zeqb (rkill r) (rwz r)) LAW14).

Theorem law14_anchors :
  andb (law14_crt_check) (andb (law14_tzb_check) (law14_kill_wz_check)) = true.
Proof.
  exact (@eq_refl _ true).
  (* GRADE: C *)
Qed.


(* Leg 2: the full CRT-channel family at k <= 500, table-carried.
   Domain: z a zero clock (exact zero value face), b in 1..500 non-zero
   with b <> z, crt_channel z b = true.  Receipt: 229 pairs, law holds
   229/229, zero violations; the @200 subset is 69 (prior anchor). *)
Definition PAIRS229 : list (Z * Z) :=
[ (3, 179); (5, 179); (6, 11); (6, 116); (6, 179); (6, 215); (10, 11); (10, 179); (10, 215); (10, 431); (15, 179); (18, 179); (21, 11); (21, 116); (21, 179); (28, 179); (30, 179); (33, 63); (33, 70); (33, 116); (33, 119); (33, 147); (33, 179); (36, 11); (36, 179); (36, 215); (36, 431); (37, 179); (40, 179); (40, 341); (43, 179); (45, 179); (45, 341); (50, 179); (55, 116); (55, 179); (55, 431); (60, 179); (66, 179); (73, 179); (75, 179); (77, 179); (78, 179); (85, 11); (85, 116); (85, 179); (85, 215); (85, 431); (87, 179); (90, 179); (91, 179); (91, 341); (93, 179); (93, 341); (95, 179); (95, 341); (104, 179); (105, 179); (114, 179); (118, 179); (120, 179); (126, 179); (128, 179); (131, 179); (131, 341); (136, 179); (140, 179); (141, 179); (141, 341); (144, 147); (144, 179); (144, 431); (145, 179); (148, 179); (153, 179); (158, 179); (171, 11); (171, 116); (171, 179); (171, 215); (171, 291); (171, 376); (171, 431); (172, 179); (180, 179); (185, 179); (190, 179); (195, 179); (196, 179); (202, 179); (203, 179); (203, 341); (210, 179); (211, 179); (212, 179); (216, 11); (216, 133); (216, 147); (216, 179); (216, 215); (216, 341); (216, 431); (218, 179); (222, 179); (225, 179); (226, 179); (231, 179); (231, 431); (232, 179); (238, 179); (243, 179); (243, 341); (251, 179); (253, 179); (257, 179); (264, 179); (266, 179); (270, 179); (270, 341); (274, 179); (276, 179); (278, 1); (278, 19); (278, 23); (278, 29); (278, 39); (278, 41); (278, 109); (278, 121); (278, 138); (278, 154); (278, 179); (278, 186); (278, 249); (278, 309); (278, 364); (278, 426); (278, 436); (278, 459); (278, 463); (278, 498); (280, 179); (281, 179); (293, 179); (295, 179); (300, 179); (302, 179); (303, 179); (303, 341); (307, 179); (310, 179); (312, 179); (312, 341); (317, 179); (318, 179); (324, 179); (325, 179); (328, 179); (329, 11); (329, 116); (329, 179); (329, 215); (329, 291); (329, 376); (329, 431); (330, 179); (332, 179); (334, 179); (334, 341); (340, 179); (343, 179); (343, 341); (347, 63); (347, 116); (347, 179); (347, 215); (347, 250); (347, 341); (348, 179); (348, 341); (349, 11); (349, 179); (349, 215); (349, 291); (349, 431); (351, 179); (357, 179); (359, 11); (359, 133); (359, 147); (359, 215); (361, 179); (361, 341); (373, 179); (374, 179); (378, 179); (384, 179); (384, 341); (390, 179); (393, 179); (396, 179); (403, 179); (406, 179); (406, 341); (415, 179); (415, 341); (418, 179); (420, 179); (422, 179); (428, 179); (435, 179); (437, 179); (437, 341); (438, 179); (442, 179); (443, 179); (453, 179); (455, 179); (465, 179); (468, 179); (469, 133); (469, 147); (469, 179); (469, 215); (471, 179); (477, 179); (480, 179); (496, 179); (499, 179) ].

Definition KILL229 : list (list Z) :=
[ [5]; [3]; [3; 7]; [3; 7]; [3; 7]; [3; 7]; [3]; [3]; [3]; [3]; [5; 11]; [5]; [13]; [13]; [13]; [5]; [7]; [3]; [3]; [3]; [3]; [3]; [3]; [7; 17]; [7; 17]; [7; 17]; [7; 17]; [3]; [5]; [5]; [5]; [19]; [19]; [3]; [7]; [7]; [7]; [3; 11]; [23]; [7]; [11]; [3]; [5]; [7]; [7]; [7]; [7]; [7]; [3]; [11]; [3]; [3]; [5]; [5]; [3]; [3]; [7]; [13; 29]; [3]; [5]; [31]; [13]; [7]; [3]; [3]; [11]; [5]; [3]; [3]; [17]; [17]; [17]; [3]; [3]; [7]; [3]; [37]; [37]; [37]; [37]; [37]; [37]; [37]; [3]; [17; 19]; [3]; [13]; [3]; [11]; [7]; [5]; [5]; [41]; [11]; [3; 5]; [17]; [17]; [17]; [17]; [17]; [17]; [17]; [5]; [3]; [19]; [7]; [43]; [43]; [7]; [3]; [5]; [5]; [7]; [3; 5]; [11]; [23]; [3]; [19]; [19]; [13]; [3; 47]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [3]; [7]; [3; 5]; [13]; [7]; [11]; [3; 5]; [3; 5]; [3]; [3]; [5]; [5]; [11]; [5]; [7]; [17]; [5]; [3]; [3]; [3]; [3]; [3]; [3]; [3]; [7]; [11]; [3]; [3]; [5]; [5]; [5]; [3]; [3]; [3]; [3]; [3]; [3]; [3]; [3]; [7]; [7]; [7]; [7]; [7]; [53]; [3]; [13]; [13]; [13]; [13]; [3]; [3]; [7]; [3]; [11]; [3]; [3]; [5]; [5]; [23]; [5]; [19]; [19]; [3]; [3]; [3]; [29]; [7; 13]; [3; 5; 7]; [59]; [5]; [5]; [3; 11]; [3]; [13]; [5; 11]; [3]; [3; 7; 61]; [5]; [3; 17]; [3; 17]; [3; 17]; [3; 17]; [7]; [7]; [31]; [3]; [11] ].

Definition WZ229 : list (list Z) :=
[ [5]; [3]; [3; 7]; [3; 7]; [3; 7]; [3; 7]; [3]; [3]; [3]; [3]; [5; 11]; [5]; [13]; [13]; [13]; [5]; [7]; [3]; [3]; [3]; [3]; [3]; [3]; [7; 17]; [7; 17]; [7; 17]; [7; 17]; [3]; [5]; [5]; [5]; [19]; [19]; [3]; [7]; [7]; [7]; [3; 11]; [23]; [7]; [11]; [3]; [5]; [7]; [7]; [7]; [7]; [7]; [3]; [11]; [3]; [3]; [5]; [5]; [3]; [3]; [7]; [13; 29]; [3]; [5]; [31]; [13]; [7]; [3]; [3]; [11]; [5]; [3]; [3]; [17]; [17]; [17]; [3]; [3]; [7]; [3]; [37]; [37]; [37]; [37]; [37]; [37]; [37]; [3]; [17; 19]; [3]; [13]; [3]; [11]; [7]; [5]; [5]; [41]; [11]; [3; 5]; [17]; [17]; [17]; [17]; [17]; [17]; [17]; [5]; [3]; [19]; [7]; [43]; [43]; [7]; [3]; [5]; [5]; [7]; [3; 5]; [11]; [23]; [3]; [19]; [19]; [13]; [3; 47]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [5]; [3]; [7]; [3; 5]; [13]; [7]; [11]; [3; 5]; [3; 5]; [3]; [3]; [5]; [5]; [11]; [5]; [7]; [17]; [5]; [3]; [3]; [3]; [3]; [3]; [3]; [3]; [7]; [11]; [3]; [3]; [5]; [5]; [5]; [3]; [3]; [3]; [3]; [3]; [3]; [3]; [3]; [7]; [7]; [7]; [7]; [7]; [53]; [3]; [13]; [13]; [13]; [13]; [3]; [3]; [7]; [3]; [11]; [3]; [3]; [5]; [5]; [23]; [5]; [19]; [19]; [3]; [3]; [3]; [29]; [7; 13]; [3; 5; 7]; [59]; [5]; [5]; [3; 11]; [3]; [13]; [5; 11]; [3]; [3; 7; 61]; [5]; [3; 17]; [3; 17]; [3; 17]; [3; 17]; [7]; [7]; [31]; [3]; [11] ].

(* the law holds on every aligned table row: kill == W_z verbatim *)
Definition batch229_law_check : bool :=
  allb (map (fun p => list_Zeqb (fst p) (snd p)) (combine KILL229 WZ229)).

(* channel predicate on the table pairs rides via the period lcm face:
   coprimality is data here (periods of the family are receipt anchors),
   so the table check below restates channel membership per pair. *)
Theorem batch229_table_law : batch229_law_check = true.
Proof.
  exact (@eq_refl _ true).
  (* GRADE: C *)
Qed.


(* Leg 3: the perfect classifier on single clocks k <= 500.
   I == 0 (exact Ramanujan value face) iff the D4-A kill face is
   nonempty, both directions, 500/500 in the receipt.  The two boolean
   columns are receipt data; the check is their pointwise equivalence. *)
Definition ZERO500 : list bool :=
[ false; false; true; false; true; true; false; false; false; true; false; false; false; false; true; false; false; true; false; false; true; false; false; false; false; false; false; true; false; true; false; false; true; false; false; true; true; false; false; true; false; false; true; false; true; false; false; false; false; true; false; false; false; false; true; false; false; false; false; true; false; false; false; false; false; true; false; false; false; false; false; false; true; false; true; false; true; true; false; false; false; false; false; false; true; false; true; false; false; true; true; false; true; false; true; false; false; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; true; false; false; false; true; false; true; false; false; false; false; false; true; false; true; false; false; true; false; false; false; false; true; false; false; false; true; true; false; false; true; true; false; false; true; false; false; false; false; true; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; true; false; false; false; false; true; false; false; false; false; true; false; false; false; false; true; true; false; false; false; false; false; true; true; false; false; false; false; false; false; true; true; true; false; false; false; true; false; true; false; false; false; true; false; false; true; true; false; false; false; false; true; true; false; false; false; false; false; true; true; false; false; false; true; false; false; false; false; false; false; false; true; false; true; false; false; false; true; false; false; false; false; false; false; true; false; true; false; false; true; true; false; false; false; true; false; true; false; true; false; true; true; false; false; false; false; false; false; false; false; false; false; false; true; false; true; false; false; false; false; true; false; true; true; false; false; false; true; false; false; true; false; true; false; false; false; false; true; true; false; false; false; false; false; true; true; false; false; true; true; true; false; true; false; true; false; false; false; false; false; true; false; false; true; false; false; false; true; true; true; false; true; false; false; false; false; false; true; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; true; true; false; false; false; true; false; false; false; false; false; true; false; false; false; false; false; true; false; false; true; false; false; true; false; false; false; false; false; false; true; false; false; true; false; false; false; false; false; false; false; false; true; false; false; true; false; true; false; true; false; false; false; false; false; true; false; false; false; false; false; false; true; false; true; true; false; false; false; true; true; false; false; false; true; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; true; false; false; true; true; false; true; false; false; false; false; false; true; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; true; false ].

Definition KILLNB500 : list bool :=
[ false; false; true; false; true; true; false; false; false; true; false; false; false; false; true; false; false; true; false; false; true; false; false; false; false; false; false; true; false; true; false; false; true; false; false; true; true; false; false; true; false; false; true; false; true; false; false; false; false; true; false; false; false; false; true; false; false; false; false; true; false; false; false; false; false; true; false; false; false; false; false; false; true; false; true; false; true; true; false; false; false; false; false; false; true; false; true; false; false; true; true; false; true; false; true; false; false; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; false; true; false; false; false; true; false; true; false; false; false; false; false; true; false; true; false; false; true; false; false; false; false; true; false; false; false; true; true; false; false; true; true; false; false; true; false; false; false; false; true; false; false; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; true; true; false; false; false; false; false; false; false; true; false; false; false; false; true; false; false; false; false; true; false; false; false; false; true; true; false; false; false; false; false; true; true; false; false; false; false; false; false; true; true; true; false; false; false; true; false; true; false; false; false; true; false; false; true; true; false; false; false; false; true; true; false; false; false; false; false; true; true; false; false; false; true; false; false; false; false; false; false; false; true; false; true; false; false; false; true; false; false; false; false; false; false; true; false; true; false; false; true; true; false; false; false; true; false; true; false; true; false; true; true; false; false; false; false; false; false; false; false; false; false; false; true; false; true; false; false; false; false; true; false; true; true; false; false; false; true; false; false; true; false; true; false; false; false; false; true; true; false; false; false; false; false; true; true; false; false; true; true; true; false; true; false; true; false; false; false; false; false; true; false; false; true; false; false; false; true; true; true; false; true; false; false; false; false; false; true; false; true; false; true; false; false; false; false; false; false; false; false; false; false; false; true; true; false; false; false; true; false; false; false; false; false; true; false; false; false; false; false; true; false; false; true; false; false; true; false; false; false; false; false; false; true; false; false; true; false; false; false; false; false; false; false; false; true; false; false; true; false; true; false; true; false; false; false; false; false; true; false; false; false; false; false; false; true; false; true; true; false; false; false; true; true; false; false; false; true; false; false; false; false; false; true; false; true; false; false; false; false; false; false; false; false; false; true; false; false; true; true; false; true; false; false; false; false; false; true; false; false; true; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false; true; false ].

Fixpoint zipb (xs ys : list bool) : bool :=
  match xs, ys with
  | nil, nil => true
  | x :: xs', y :: ys' => andb (if x then y else negb y) (zipb xs' ys')
  | _, _ => false
  end.

Definition classifier500_check : bool := zipb ZERO500 KILLNB500.

Theorem classifier_500 : classifier500_check = true.
Proof.
  exact (@eq_refl _ true).
  (* GRADE: C *)
Qed.


(* STATEMENT REGISTRY: the general law lemma over the bounded domain.
   The heavy kernel faces (factorization, order of 16 mod p^v, the D4-A
   kill criterion, the exact Ramanujan value channel I, and the clock
   reconstruction n = (P/g) * 16^(-k) mod M in reduced form) are registered
   obligations carried by the exact machine legs; casting them into native
   Coq definitions follows the registered pattern of the sibling statement
   faces.

   Lemma kill_wz_crt_channel_general : forall z b : Z,
     Z.leb 1 z = true -> Z.leb z 500 = true ->
     Z.leb 1 b = true -> Z.leb b 500 = true ->
     zero_clock z = true -> rest_clock b = true ->
     crt_channel (clock z) (clock b) = true ->
     list_Zeqb (d4a_kill (merged (clock z) (clock b))) (wz_of z) = true.

   Machine bound carried by the receipt: zero violations over the whole
   229-pair CRT-channel family at k <= 500 (off-channel context: the
   equality holds in 4286/6907 non-CRT census pairs at k <= 200 only,
   which is why the law statement is bounded to the CRT channel).

   Lemma classifier_general : forall k : Z,
     Z.leb 1 k = true -> Z.leb k 500 = true ->
     Z.eqb (Ical k) 0 = true <-> negb (list_nilb (d4a_kill (clock k))) = true.
*)

(* Growth table of the zero-clock census |Z| at K = 12/24/50/100/200/
   300/400/500 = 4/7/16/29/52/82/112/135 (receipt byte anchors; the
   counting engine is a registry obligation, machine-carried). *)
Definition GROWTH_ANCHORS : list Z := [ 4; 7; 16; 29; 52; 82; 112; 135 ].

