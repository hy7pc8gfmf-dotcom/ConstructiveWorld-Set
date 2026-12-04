(* ========================================================================= *)
(* Module   : piu_zz_tau_enclosure_bank4                                    *)
(* Mission. Pointwise decision table for the discrete prime set P_n at      *)
(*           n = 1024 over p = 1537..2048 (table entries 2049..2560):       *)
(*           the Set-carried verdict [Bid bool (zz_in_Pn 1024 p) v] for     *)
(*           every p, consumed pointwise by the zz_Phi literal chain.  For  *)
(*           p >= 1537 the window test 3*1024 < 2*p holds, so the verdict   *)
(*           equals the primality bit zz_primeb p: minimal prime divisor    *)
(*           witness certificates for the 445 composites (via               *)
(*           piu_zz_nodiv_upto_hit), closed-form evaluation for 67 primes.  *)
(* Dependencies. piu_zz_tau_enclosure_bank3 (previous slice of the same    *)
(*           table; exports piu_zz_tau_enclosure_base with                 *)
(*           piu_zz_nodiv_upto_hit :1378), piu_zz_poincare_engine,         *)
(*           piu_zz_padic_clearing (Bid :46, BidT :48, Bid_elim :52,       *)
(*           Bid_intro :55, BidT_intro :58, zz_primeb :303, zz_in_Pn :365) *)
(*           Stdlib QArith/ZArith/Arith/PArith/Lia/List/Bool.              *)
(* References. piu_zz_tau_enclosure_bank2 (same-regime slice p = 513..1024, *)
(*           same witness-certificate and BidT faces); bank1/bank3 earlier. *)
(* Constructivity. Every conclusion face is a Set-carried bool verdict     *)
(*           (Bid bool _ _ / BidT _); no statement carries a Prop          *)
(*           predicate and no Set carrier embeds a Prop component.  All    *)
(*           lemmas close Defined so carriers stay transparent and         *)
(*           extractable; the only Prop proof bridges consumed             *)
(*           (Bid_intro/Bid_elim/BidT_intro, opaque in their home module)  *)
(*           mirror stdlib identity forms; vm_compute is confined to       *)
(*           concrete numeric pins; zero axioms, zero classical logic;     *)
(*           every theorem audits Closed in the tail section.              *)
(* Build. rocq c -native-compiler no -q -Q <module root> "" on this file,  *)
(*           single shot, this directory as workdir.                       *)
(* ========================================================================= *)

Require Export piu_zz_tau_enclosure_bank3.
From Stdlib Require Import QArith ZArith Arith PArith Lia List Bool.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section T1: p = 1537..2048 -- the window test holds throughout, so the
   verdict equals the primality bit zz_primeb p: minimal prime divisor
   witness certificates for composites, direct closed-form evaluation
   for primes. *)
Lemma piu_zz_primeb_false_1537 : Bid bool (zz_primeb 1537) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1537) (1537 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1537) (1537 - 1)%nat 29).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1537 : Bid bool (zz_in_Pn 1024 1537) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1537) false piu_zz_primeb_false_1537).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1538 : Bid bool (zz_primeb 1538) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1538) (1538 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1538) (1538 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1538 : Bid bool (zz_in_Pn 1024 1538) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1538) false piu_zz_primeb_false_1538).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1539 : Bid bool (zz_primeb 1539) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1539) (1539 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1539) (1539 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1539 : Bid bool (zz_in_Pn 1024 1539) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1539) false piu_zz_primeb_false_1539).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1540 : Bid bool (zz_primeb 1540) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1540) (1540 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1540) (1540 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1540 : Bid bool (zz_in_Pn 1024 1540) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1540) false piu_zz_primeb_false_1540).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1541 : Bid bool (zz_primeb 1541) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1541) (1541 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1541) (1541 - 1)%nat 23).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1541 : Bid bool (zz_in_Pn 1024 1541) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1541) false piu_zz_primeb_false_1541).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1542 : Bid bool (zz_primeb 1542) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1542) (1542 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1542) (1542 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1542 : Bid bool (zz_in_Pn 1024 1542) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1542) false piu_zz_primeb_false_1542).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1543 : BidT (zz_in_Pn 1024 1543).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1543) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1544 : Bid bool (zz_primeb 1544) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1544) (1544 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1544) (1544 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1544 : Bid bool (zz_in_Pn 1024 1544) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1544) false piu_zz_primeb_false_1544).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1545 : Bid bool (zz_primeb 1545) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1545) (1545 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1545) (1545 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1545 : Bid bool (zz_in_Pn 1024 1545) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1545) false piu_zz_primeb_false_1545).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1546 : Bid bool (zz_primeb 1546) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1546) (1546 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1546) (1546 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1546 : Bid bool (zz_in_Pn 1024 1546) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1546) false piu_zz_primeb_false_1546).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1547 : Bid bool (zz_primeb 1547) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1547) (1547 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1547) (1547 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1547 : Bid bool (zz_in_Pn 1024 1547) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1547) false piu_zz_primeb_false_1547).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1548 : Bid bool (zz_primeb 1548) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1548) (1548 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1548) (1548 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1548 : Bid bool (zz_in_Pn 1024 1548) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1548) false piu_zz_primeb_false_1548).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1549 : BidT (zz_in_Pn 1024 1549).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1549) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1550 : Bid bool (zz_primeb 1550) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1550) (1550 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1550) (1550 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1550 : Bid bool (zz_in_Pn 1024 1550) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1550) false piu_zz_primeb_false_1550).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1551 : Bid bool (zz_primeb 1551) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1551) (1551 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1551) (1551 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1551 : Bid bool (zz_in_Pn 1024 1551) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1551) false piu_zz_primeb_false_1551).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1552 : Bid bool (zz_primeb 1552) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1552) (1552 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1552) (1552 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1552 : Bid bool (zz_in_Pn 1024 1552) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1552) false piu_zz_primeb_false_1552).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1553 : BidT (zz_in_Pn 1024 1553).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1553) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1554 : Bid bool (zz_primeb 1554) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1554) (1554 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1554) (1554 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1554 : Bid bool (zz_in_Pn 1024 1554) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1554) false piu_zz_primeb_false_1554).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1555 : Bid bool (zz_primeb 1555) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1555) (1555 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1555) (1555 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1555 : Bid bool (zz_in_Pn 1024 1555) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1555) false piu_zz_primeb_false_1555).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1556 : Bid bool (zz_primeb 1556) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1556) (1556 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1556) (1556 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1556 : Bid bool (zz_in_Pn 1024 1556) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1556) false piu_zz_primeb_false_1556).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1557 : Bid bool (zz_primeb 1557) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1557) (1557 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1557) (1557 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1557 : Bid bool (zz_in_Pn 1024 1557) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1557) false piu_zz_primeb_false_1557).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1558 : Bid bool (zz_primeb 1558) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1558) (1558 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1558) (1558 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1558 : Bid bool (zz_in_Pn 1024 1558) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1558) false piu_zz_primeb_false_1558).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1559 : BidT (zz_in_Pn 1024 1559).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1559) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1560 : Bid bool (zz_primeb 1560) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1560) (1560 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1560) (1560 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1560 : Bid bool (zz_in_Pn 1024 1560) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1560) false piu_zz_primeb_false_1560).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1561 : Bid bool (zz_primeb 1561) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1561) (1561 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1561) (1561 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1561 : Bid bool (zz_in_Pn 1024 1561) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1561) false piu_zz_primeb_false_1561).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1562 : Bid bool (zz_primeb 1562) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1562) (1562 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1562) (1562 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1562 : Bid bool (zz_in_Pn 1024 1562) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1562) false piu_zz_primeb_false_1562).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1563 : Bid bool (zz_primeb 1563) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1563) (1563 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1563) (1563 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1563 : Bid bool (zz_in_Pn 1024 1563) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1563) false piu_zz_primeb_false_1563).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1564 : Bid bool (zz_primeb 1564) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1564) (1564 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1564) (1564 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1564 : Bid bool (zz_in_Pn 1024 1564) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1564) false piu_zz_primeb_false_1564).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1565 : Bid bool (zz_primeb 1565) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1565) (1565 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1565) (1565 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1565 : Bid bool (zz_in_Pn 1024 1565) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1565) false piu_zz_primeb_false_1565).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1566 : Bid bool (zz_primeb 1566) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1566) (1566 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1566) (1566 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1566 : Bid bool (zz_in_Pn 1024 1566) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1566) false piu_zz_primeb_false_1566).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1567 : BidT (zz_in_Pn 1024 1567).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1567) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1568 : Bid bool (zz_primeb 1568) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1568) (1568 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1568) (1568 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1568 : Bid bool (zz_in_Pn 1024 1568) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1568) false piu_zz_primeb_false_1568).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1569 : Bid bool (zz_primeb 1569) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1569) (1569 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1569) (1569 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1569 : Bid bool (zz_in_Pn 1024 1569) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1569) false piu_zz_primeb_false_1569).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1570 : Bid bool (zz_primeb 1570) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1570) (1570 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1570) (1570 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1570 : Bid bool (zz_in_Pn 1024 1570) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1570) false piu_zz_primeb_false_1570).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1571 : BidT (zz_in_Pn 1024 1571).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1571) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1572 : Bid bool (zz_primeb 1572) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1572) (1572 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1572) (1572 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1572 : Bid bool (zz_in_Pn 1024 1572) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1572) false piu_zz_primeb_false_1572).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1573 : Bid bool (zz_primeb 1573) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1573) (1573 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1573) (1573 - 1)%nat 11).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1573 : Bid bool (zz_in_Pn 1024 1573) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1573) false piu_zz_primeb_false_1573).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1574 : Bid bool (zz_primeb 1574) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1574) (1574 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1574) (1574 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1574 : Bid bool (zz_in_Pn 1024 1574) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1574) false piu_zz_primeb_false_1574).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1575 : Bid bool (zz_primeb 1575) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1575) (1575 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1575) (1575 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1575 : Bid bool (zz_in_Pn 1024 1575) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1575) false piu_zz_primeb_false_1575).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1576 : Bid bool (zz_primeb 1576) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1576) (1576 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1576) (1576 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1576 : Bid bool (zz_in_Pn 1024 1576) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1576) false piu_zz_primeb_false_1576).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1577 : Bid bool (zz_primeb 1577) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1577) (1577 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1577) (1577 - 1)%nat 19).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1577 : Bid bool (zz_in_Pn 1024 1577) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1577) false piu_zz_primeb_false_1577).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1578 : Bid bool (zz_primeb 1578) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1578) (1578 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1578) (1578 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1578 : Bid bool (zz_in_Pn 1024 1578) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1578) false piu_zz_primeb_false_1578).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1579 : BidT (zz_in_Pn 1024 1579).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1579) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1580 : Bid bool (zz_primeb 1580) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1580) (1580 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1580) (1580 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1580 : Bid bool (zz_in_Pn 1024 1580) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1580) false piu_zz_primeb_false_1580).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1581 : Bid bool (zz_primeb 1581) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1581) (1581 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1581) (1581 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1581 : Bid bool (zz_in_Pn 1024 1581) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1581) false piu_zz_primeb_false_1581).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1582 : Bid bool (zz_primeb 1582) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1582) (1582 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1582) (1582 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1582 : Bid bool (zz_in_Pn 1024 1582) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1582) false piu_zz_primeb_false_1582).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1583 : BidT (zz_in_Pn 1024 1583).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1583) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1584 : Bid bool (zz_primeb 1584) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1584) (1584 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1584) (1584 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1584 : Bid bool (zz_in_Pn 1024 1584) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1584) false piu_zz_primeb_false_1584).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1585 : Bid bool (zz_primeb 1585) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1585) (1585 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1585) (1585 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1585 : Bid bool (zz_in_Pn 1024 1585) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1585) false piu_zz_primeb_false_1585).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1586 : Bid bool (zz_primeb 1586) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1586) (1586 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1586) (1586 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1586 : Bid bool (zz_in_Pn 1024 1586) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1586) false piu_zz_primeb_false_1586).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1587 : Bid bool (zz_primeb 1587) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1587) (1587 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1587) (1587 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1587 : Bid bool (zz_in_Pn 1024 1587) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1587) false piu_zz_primeb_false_1587).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1588 : Bid bool (zz_primeb 1588) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1588) (1588 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1588) (1588 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1588 : Bid bool (zz_in_Pn 1024 1588) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1588) false piu_zz_primeb_false_1588).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1589 : Bid bool (zz_primeb 1589) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1589) (1589 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1589) (1589 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1589 : Bid bool (zz_in_Pn 1024 1589) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1589) false piu_zz_primeb_false_1589).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1590 : Bid bool (zz_primeb 1590) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1590) (1590 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1590) (1590 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1590 : Bid bool (zz_in_Pn 1024 1590) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1590) false piu_zz_primeb_false_1590).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1591 : Bid bool (zz_primeb 1591) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1591) (1591 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1591) (1591 - 1)%nat 37).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1591 : Bid bool (zz_in_Pn 1024 1591) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1591) false piu_zz_primeb_false_1591).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1592 : Bid bool (zz_primeb 1592) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1592) (1592 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1592) (1592 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1592 : Bid bool (zz_in_Pn 1024 1592) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1592) false piu_zz_primeb_false_1592).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1593 : Bid bool (zz_primeb 1593) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1593) (1593 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1593) (1593 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1593 : Bid bool (zz_in_Pn 1024 1593) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1593) false piu_zz_primeb_false_1593).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1594 : Bid bool (zz_primeb 1594) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1594) (1594 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1594) (1594 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1594 : Bid bool (zz_in_Pn 1024 1594) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1594) false piu_zz_primeb_false_1594).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1595 : Bid bool (zz_primeb 1595) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1595) (1595 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1595) (1595 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1595 : Bid bool (zz_in_Pn 1024 1595) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1595) false piu_zz_primeb_false_1595).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1596 : Bid bool (zz_primeb 1596) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1596) (1596 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1596) (1596 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1596 : Bid bool (zz_in_Pn 1024 1596) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1596) false piu_zz_primeb_false_1596).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1597 : BidT (zz_in_Pn 1024 1597).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1597) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1598 : Bid bool (zz_primeb 1598) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1598) (1598 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1598) (1598 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1598 : Bid bool (zz_in_Pn 1024 1598) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1598) false piu_zz_primeb_false_1598).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1599 : Bid bool (zz_primeb 1599) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1599) (1599 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1599) (1599 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1599 : Bid bool (zz_in_Pn 1024 1599) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1599) false piu_zz_primeb_false_1599).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1600 : Bid bool (zz_primeb 1600) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1600) (1600 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1600) (1600 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1600 : Bid bool (zz_in_Pn 1024 1600) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1600) false piu_zz_primeb_false_1600).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1601 : BidT (zz_in_Pn 1024 1601).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1601) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1602 : Bid bool (zz_primeb 1602) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1602) (1602 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1602) (1602 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1602 : Bid bool (zz_in_Pn 1024 1602) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1602) false piu_zz_primeb_false_1602).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1603 : Bid bool (zz_primeb 1603) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1603) (1603 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1603) (1603 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1603 : Bid bool (zz_in_Pn 1024 1603) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1603) false piu_zz_primeb_false_1603).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1604 : Bid bool (zz_primeb 1604) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1604) (1604 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1604) (1604 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1604 : Bid bool (zz_in_Pn 1024 1604) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1604) false piu_zz_primeb_false_1604).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1605 : Bid bool (zz_primeb 1605) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1605) (1605 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1605) (1605 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1605 : Bid bool (zz_in_Pn 1024 1605) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1605) false piu_zz_primeb_false_1605).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1606 : Bid bool (zz_primeb 1606) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1606) (1606 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1606) (1606 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1606 : Bid bool (zz_in_Pn 1024 1606) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1606) false piu_zz_primeb_false_1606).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1607 : BidT (zz_in_Pn 1024 1607).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1607) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1608 : Bid bool (zz_primeb 1608) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1608) (1608 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1608) (1608 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1608 : Bid bool (zz_in_Pn 1024 1608) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1608) false piu_zz_primeb_false_1608).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1609 : BidT (zz_in_Pn 1024 1609).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1609) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1610 : Bid bool (zz_primeb 1610) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1610) (1610 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1610) (1610 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1610 : Bid bool (zz_in_Pn 1024 1610) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1610) false piu_zz_primeb_false_1610).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1611 : Bid bool (zz_primeb 1611) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1611) (1611 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1611) (1611 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1611 : Bid bool (zz_in_Pn 1024 1611) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1611) false piu_zz_primeb_false_1611).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1612 : Bid bool (zz_primeb 1612) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1612) (1612 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1612) (1612 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1612 : Bid bool (zz_in_Pn 1024 1612) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1612) false piu_zz_primeb_false_1612).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1613 : BidT (zz_in_Pn 1024 1613).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1613) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1614 : Bid bool (zz_primeb 1614) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1614) (1614 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1614) (1614 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1614 : Bid bool (zz_in_Pn 1024 1614) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1614) false piu_zz_primeb_false_1614).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1615 : Bid bool (zz_primeb 1615) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1615) (1615 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1615) (1615 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1615 : Bid bool (zz_in_Pn 1024 1615) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1615) false piu_zz_primeb_false_1615).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1616 : Bid bool (zz_primeb 1616) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1616) (1616 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1616) (1616 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1616 : Bid bool (zz_in_Pn 1024 1616) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1616) false piu_zz_primeb_false_1616).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1617 : Bid bool (zz_primeb 1617) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1617) (1617 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1617) (1617 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1617 : Bid bool (zz_in_Pn 1024 1617) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1617) false piu_zz_primeb_false_1617).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1618 : Bid bool (zz_primeb 1618) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1618) (1618 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1618) (1618 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1618 : Bid bool (zz_in_Pn 1024 1618) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1618) false piu_zz_primeb_false_1618).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1619 : BidT (zz_in_Pn 1024 1619).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1619) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1620 : Bid bool (zz_primeb 1620) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1620) (1620 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1620) (1620 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1620 : Bid bool (zz_in_Pn 1024 1620) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1620) false piu_zz_primeb_false_1620).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1621 : BidT (zz_in_Pn 1024 1621).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1621) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1622 : Bid bool (zz_primeb 1622) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1622) (1622 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1622) (1622 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1622 : Bid bool (zz_in_Pn 1024 1622) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1622) false piu_zz_primeb_false_1622).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1623 : Bid bool (zz_primeb 1623) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1623) (1623 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1623) (1623 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1623 : Bid bool (zz_in_Pn 1024 1623) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1623) false piu_zz_primeb_false_1623).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1624 : Bid bool (zz_primeb 1624) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1624) (1624 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1624) (1624 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1624 : Bid bool (zz_in_Pn 1024 1624) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1624) false piu_zz_primeb_false_1624).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1625 : Bid bool (zz_primeb 1625) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1625) (1625 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1625) (1625 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1625 : Bid bool (zz_in_Pn 1024 1625) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1625) false piu_zz_primeb_false_1625).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1626 : Bid bool (zz_primeb 1626) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1626) (1626 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1626) (1626 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1626 : Bid bool (zz_in_Pn 1024 1626) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1626) false piu_zz_primeb_false_1626).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1627 : BidT (zz_in_Pn 1024 1627).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1627) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1628 : Bid bool (zz_primeb 1628) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1628) (1628 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1628) (1628 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1628 : Bid bool (zz_in_Pn 1024 1628) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1628) false piu_zz_primeb_false_1628).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1629 : Bid bool (zz_primeb 1629) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1629) (1629 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1629) (1629 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1629 : Bid bool (zz_in_Pn 1024 1629) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1629) false piu_zz_primeb_false_1629).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1630 : Bid bool (zz_primeb 1630) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1630) (1630 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1630) (1630 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1630 : Bid bool (zz_in_Pn 1024 1630) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1630) false piu_zz_primeb_false_1630).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1631 : Bid bool (zz_primeb 1631) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1631) (1631 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1631) (1631 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1631 : Bid bool (zz_in_Pn 1024 1631) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1631) false piu_zz_primeb_false_1631).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1632 : Bid bool (zz_primeb 1632) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1632) (1632 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1632) (1632 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1632 : Bid bool (zz_in_Pn 1024 1632) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1632) false piu_zz_primeb_false_1632).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1633 : Bid bool (zz_primeb 1633) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1633) (1633 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1633) (1633 - 1)%nat 23).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1633 : Bid bool (zz_in_Pn 1024 1633) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1633) false piu_zz_primeb_false_1633).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1634 : Bid bool (zz_primeb 1634) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1634) (1634 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1634) (1634 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1634 : Bid bool (zz_in_Pn 1024 1634) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1634) false piu_zz_primeb_false_1634).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1635 : Bid bool (zz_primeb 1635) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1635) (1635 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1635) (1635 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1635 : Bid bool (zz_in_Pn 1024 1635) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1635) false piu_zz_primeb_false_1635).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1636 : Bid bool (zz_primeb 1636) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1636) (1636 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1636) (1636 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1636 : Bid bool (zz_in_Pn 1024 1636) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1636) false piu_zz_primeb_false_1636).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1637 : BidT (zz_in_Pn 1024 1637).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1637) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1638 : Bid bool (zz_primeb 1638) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1638) (1638 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1638) (1638 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1638 : Bid bool (zz_in_Pn 1024 1638) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1638) false piu_zz_primeb_false_1638).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1639 : Bid bool (zz_primeb 1639) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1639) (1639 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1639) (1639 - 1)%nat 11).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1639 : Bid bool (zz_in_Pn 1024 1639) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1639) false piu_zz_primeb_false_1639).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1640 : Bid bool (zz_primeb 1640) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1640) (1640 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1640) (1640 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1640 : Bid bool (zz_in_Pn 1024 1640) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1640) false piu_zz_primeb_false_1640).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1641 : Bid bool (zz_primeb 1641) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1641) (1641 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1641) (1641 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1641 : Bid bool (zz_in_Pn 1024 1641) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1641) false piu_zz_primeb_false_1641).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1642 : Bid bool (zz_primeb 1642) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1642) (1642 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1642) (1642 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1642 : Bid bool (zz_in_Pn 1024 1642) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1642) false piu_zz_primeb_false_1642).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1643 : Bid bool (zz_primeb 1643) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1643) (1643 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1643) (1643 - 1)%nat 31).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1643 : Bid bool (zz_in_Pn 1024 1643) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1643) false piu_zz_primeb_false_1643).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1644 : Bid bool (zz_primeb 1644) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1644) (1644 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1644) (1644 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1644 : Bid bool (zz_in_Pn 1024 1644) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1644) false piu_zz_primeb_false_1644).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1645 : Bid bool (zz_primeb 1645) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1645) (1645 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1645) (1645 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1645 : Bid bool (zz_in_Pn 1024 1645) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1645) false piu_zz_primeb_false_1645).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1646 : Bid bool (zz_primeb 1646) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1646) (1646 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1646) (1646 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1646 : Bid bool (zz_in_Pn 1024 1646) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1646) false piu_zz_primeb_false_1646).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1647 : Bid bool (zz_primeb 1647) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1647) (1647 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1647) (1647 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1647 : Bid bool (zz_in_Pn 1024 1647) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1647) false piu_zz_primeb_false_1647).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1648 : Bid bool (zz_primeb 1648) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1648) (1648 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1648) (1648 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1648 : Bid bool (zz_in_Pn 1024 1648) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1648) false piu_zz_primeb_false_1648).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1649 : Bid bool (zz_primeb 1649) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1649) (1649 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1649) (1649 - 1)%nat 17).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1649 : Bid bool (zz_in_Pn 1024 1649) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1649) false piu_zz_primeb_false_1649).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1650 : Bid bool (zz_primeb 1650) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1650) (1650 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1650) (1650 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1650 : Bid bool (zz_in_Pn 1024 1650) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1650) false piu_zz_primeb_false_1650).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1651 : Bid bool (zz_primeb 1651) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1651) (1651 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1651) (1651 - 1)%nat 13).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1651 : Bid bool (zz_in_Pn 1024 1651) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1651) false piu_zz_primeb_false_1651).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1652 : Bid bool (zz_primeb 1652) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1652) (1652 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1652) (1652 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1652 : Bid bool (zz_in_Pn 1024 1652) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1652) false piu_zz_primeb_false_1652).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1653 : Bid bool (zz_primeb 1653) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1653) (1653 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1653) (1653 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1653 : Bid bool (zz_in_Pn 1024 1653) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1653) false piu_zz_primeb_false_1653).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1654 : Bid bool (zz_primeb 1654) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1654) (1654 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1654) (1654 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1654 : Bid bool (zz_in_Pn 1024 1654) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1654) false piu_zz_primeb_false_1654).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1655 : Bid bool (zz_primeb 1655) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1655) (1655 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1655) (1655 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1655 : Bid bool (zz_in_Pn 1024 1655) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1655) false piu_zz_primeb_false_1655).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1656 : Bid bool (zz_primeb 1656) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1656) (1656 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1656) (1656 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1656 : Bid bool (zz_in_Pn 1024 1656) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1656) false piu_zz_primeb_false_1656).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1657 : BidT (zz_in_Pn 1024 1657).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1657) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1658 : Bid bool (zz_primeb 1658) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1658) (1658 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1658) (1658 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1658 : Bid bool (zz_in_Pn 1024 1658) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1658) false piu_zz_primeb_false_1658).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1659 : Bid bool (zz_primeb 1659) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1659) (1659 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1659) (1659 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1659 : Bid bool (zz_in_Pn 1024 1659) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1659) false piu_zz_primeb_false_1659).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1660 : Bid bool (zz_primeb 1660) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1660) (1660 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1660) (1660 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1660 : Bid bool (zz_in_Pn 1024 1660) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1660) false piu_zz_primeb_false_1660).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1661 : Bid bool (zz_primeb 1661) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1661) (1661 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1661) (1661 - 1)%nat 11).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1661 : Bid bool (zz_in_Pn 1024 1661) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1661) false piu_zz_primeb_false_1661).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1662 : Bid bool (zz_primeb 1662) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1662) (1662 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1662) (1662 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1662 : Bid bool (zz_in_Pn 1024 1662) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1662) false piu_zz_primeb_false_1662).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1663 : BidT (zz_in_Pn 1024 1663).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1663) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1664 : Bid bool (zz_primeb 1664) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1664) (1664 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1664) (1664 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1664 : Bid bool (zz_in_Pn 1024 1664) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1664) false piu_zz_primeb_false_1664).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1665 : Bid bool (zz_primeb 1665) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1665) (1665 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1665) (1665 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1665 : Bid bool (zz_in_Pn 1024 1665) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1665) false piu_zz_primeb_false_1665).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1666 : Bid bool (zz_primeb 1666) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1666) (1666 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1666) (1666 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1666 : Bid bool (zz_in_Pn 1024 1666) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1666) false piu_zz_primeb_false_1666).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1667 : BidT (zz_in_Pn 1024 1667).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1667) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1668 : Bid bool (zz_primeb 1668) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1668) (1668 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1668) (1668 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1668 : Bid bool (zz_in_Pn 1024 1668) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1668) false piu_zz_primeb_false_1668).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1669 : BidT (zz_in_Pn 1024 1669).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1669) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1670 : Bid bool (zz_primeb 1670) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1670) (1670 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1670) (1670 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1670 : Bid bool (zz_in_Pn 1024 1670) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1670) false piu_zz_primeb_false_1670).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1671 : Bid bool (zz_primeb 1671) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1671) (1671 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1671) (1671 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1671 : Bid bool (zz_in_Pn 1024 1671) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1671) false piu_zz_primeb_false_1671).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1672 : Bid bool (zz_primeb 1672) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1672) (1672 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1672) (1672 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1672 : Bid bool (zz_in_Pn 1024 1672) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1672) false piu_zz_primeb_false_1672).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1673 : Bid bool (zz_primeb 1673) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1673) (1673 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1673) (1673 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1673 : Bid bool (zz_in_Pn 1024 1673) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1673) false piu_zz_primeb_false_1673).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1674 : Bid bool (zz_primeb 1674) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1674) (1674 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1674) (1674 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1674 : Bid bool (zz_in_Pn 1024 1674) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1674) false piu_zz_primeb_false_1674).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1675 : Bid bool (zz_primeb 1675) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1675) (1675 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1675) (1675 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1675 : Bid bool (zz_in_Pn 1024 1675) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1675) false piu_zz_primeb_false_1675).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1676 : Bid bool (zz_primeb 1676) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1676) (1676 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1676) (1676 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1676 : Bid bool (zz_in_Pn 1024 1676) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1676) false piu_zz_primeb_false_1676).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1677 : Bid bool (zz_primeb 1677) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1677) (1677 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1677) (1677 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1677 : Bid bool (zz_in_Pn 1024 1677) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1677) false piu_zz_primeb_false_1677).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1678 : Bid bool (zz_primeb 1678) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1678) (1678 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1678) (1678 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1678 : Bid bool (zz_in_Pn 1024 1678) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1678) false piu_zz_primeb_false_1678).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1679 : Bid bool (zz_primeb 1679) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1679) (1679 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1679) (1679 - 1)%nat 23).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1679 : Bid bool (zz_in_Pn 1024 1679) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1679) false piu_zz_primeb_false_1679).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1680 : Bid bool (zz_primeb 1680) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1680) (1680 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1680) (1680 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1680 : Bid bool (zz_in_Pn 1024 1680) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1680) false piu_zz_primeb_false_1680).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1681 : Bid bool (zz_primeb 1681) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1681) (1681 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1681) (1681 - 1)%nat 41).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1681 : Bid bool (zz_in_Pn 1024 1681) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1681) false piu_zz_primeb_false_1681).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1682 : Bid bool (zz_primeb 1682) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1682) (1682 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1682) (1682 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1682 : Bid bool (zz_in_Pn 1024 1682) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1682) false piu_zz_primeb_false_1682).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1683 : Bid bool (zz_primeb 1683) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1683) (1683 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1683) (1683 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1683 : Bid bool (zz_in_Pn 1024 1683) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1683) false piu_zz_primeb_false_1683).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1684 : Bid bool (zz_primeb 1684) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1684) (1684 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1684) (1684 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1684 : Bid bool (zz_in_Pn 1024 1684) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1684) false piu_zz_primeb_false_1684).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1685 : Bid bool (zz_primeb 1685) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1685) (1685 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1685) (1685 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1685 : Bid bool (zz_in_Pn 1024 1685) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1685) false piu_zz_primeb_false_1685).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1686 : Bid bool (zz_primeb 1686) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1686) (1686 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1686) (1686 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1686 : Bid bool (zz_in_Pn 1024 1686) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1686) false piu_zz_primeb_false_1686).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1687 : Bid bool (zz_primeb 1687) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1687) (1687 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1687) (1687 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1687 : Bid bool (zz_in_Pn 1024 1687) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1687) false piu_zz_primeb_false_1687).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1688 : Bid bool (zz_primeb 1688) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1688) (1688 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1688) (1688 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1688 : Bid bool (zz_in_Pn 1024 1688) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1688) false piu_zz_primeb_false_1688).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1689 : Bid bool (zz_primeb 1689) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1689) (1689 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1689) (1689 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1689 : Bid bool (zz_in_Pn 1024 1689) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1689) false piu_zz_primeb_false_1689).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1690 : Bid bool (zz_primeb 1690) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1690) (1690 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1690) (1690 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1690 : Bid bool (zz_in_Pn 1024 1690) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1690) false piu_zz_primeb_false_1690).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1691 : Bid bool (zz_primeb 1691) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1691) (1691 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1691) (1691 - 1)%nat 19).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1691 : Bid bool (zz_in_Pn 1024 1691) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1691) false piu_zz_primeb_false_1691).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1692 : Bid bool (zz_primeb 1692) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1692) (1692 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1692) (1692 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1692 : Bid bool (zz_in_Pn 1024 1692) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1692) false piu_zz_primeb_false_1692).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1693 : BidT (zz_in_Pn 1024 1693).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1693) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1694 : Bid bool (zz_primeb 1694) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1694) (1694 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1694) (1694 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1694 : Bid bool (zz_in_Pn 1024 1694) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1694) false piu_zz_primeb_false_1694).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1695 : Bid bool (zz_primeb 1695) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1695) (1695 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1695) (1695 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1695 : Bid bool (zz_in_Pn 1024 1695) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1695) false piu_zz_primeb_false_1695).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1696 : Bid bool (zz_primeb 1696) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1696) (1696 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1696) (1696 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1696 : Bid bool (zz_in_Pn 1024 1696) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1696) false piu_zz_primeb_false_1696).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1697 : BidT (zz_in_Pn 1024 1697).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1697) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1698 : Bid bool (zz_primeb 1698) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1698) (1698 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1698) (1698 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1698 : Bid bool (zz_in_Pn 1024 1698) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1698) false piu_zz_primeb_false_1698).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1699 : BidT (zz_in_Pn 1024 1699).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1699) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1700 : Bid bool (zz_primeb 1700) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1700) (1700 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1700) (1700 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1700 : Bid bool (zz_in_Pn 1024 1700) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1700) false piu_zz_primeb_false_1700).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1701 : Bid bool (zz_primeb 1701) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1701) (1701 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1701) (1701 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1701 : Bid bool (zz_in_Pn 1024 1701) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1701) false piu_zz_primeb_false_1701).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1702 : Bid bool (zz_primeb 1702) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1702) (1702 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1702) (1702 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1702 : Bid bool (zz_in_Pn 1024 1702) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1702) false piu_zz_primeb_false_1702).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1703 : Bid bool (zz_primeb 1703) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1703) (1703 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1703) (1703 - 1)%nat 13).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1703 : Bid bool (zz_in_Pn 1024 1703) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1703) false piu_zz_primeb_false_1703).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1704 : Bid bool (zz_primeb 1704) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1704) (1704 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1704) (1704 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1704 : Bid bool (zz_in_Pn 1024 1704) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1704) false piu_zz_primeb_false_1704).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1705 : Bid bool (zz_primeb 1705) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1705) (1705 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1705) (1705 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1705 : Bid bool (zz_in_Pn 1024 1705) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1705) false piu_zz_primeb_false_1705).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1706 : Bid bool (zz_primeb 1706) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1706) (1706 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1706) (1706 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1706 : Bid bool (zz_in_Pn 1024 1706) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1706) false piu_zz_primeb_false_1706).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1707 : Bid bool (zz_primeb 1707) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1707) (1707 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1707) (1707 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1707 : Bid bool (zz_in_Pn 1024 1707) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1707) false piu_zz_primeb_false_1707).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1708 : Bid bool (zz_primeb 1708) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1708) (1708 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1708) (1708 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1708 : Bid bool (zz_in_Pn 1024 1708) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1708) false piu_zz_primeb_false_1708).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1709 : BidT (zz_in_Pn 1024 1709).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1709) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1710 : Bid bool (zz_primeb 1710) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1710) (1710 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1710) (1710 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1710 : Bid bool (zz_in_Pn 1024 1710) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1710) false piu_zz_primeb_false_1710).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1711 : Bid bool (zz_primeb 1711) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1711) (1711 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1711) (1711 - 1)%nat 29).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1711 : Bid bool (zz_in_Pn 1024 1711) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1711) false piu_zz_primeb_false_1711).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1712 : Bid bool (zz_primeb 1712) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1712) (1712 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1712) (1712 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1712 : Bid bool (zz_in_Pn 1024 1712) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1712) false piu_zz_primeb_false_1712).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1713 : Bid bool (zz_primeb 1713) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1713) (1713 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1713) (1713 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1713 : Bid bool (zz_in_Pn 1024 1713) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1713) false piu_zz_primeb_false_1713).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1714 : Bid bool (zz_primeb 1714) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1714) (1714 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1714) (1714 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1714 : Bid bool (zz_in_Pn 1024 1714) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1714) false piu_zz_primeb_false_1714).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1715 : Bid bool (zz_primeb 1715) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1715) (1715 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1715) (1715 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1715 : Bid bool (zz_in_Pn 1024 1715) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1715) false piu_zz_primeb_false_1715).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1716 : Bid bool (zz_primeb 1716) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1716) (1716 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1716) (1716 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1716 : Bid bool (zz_in_Pn 1024 1716) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1716) false piu_zz_primeb_false_1716).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1717 : Bid bool (zz_primeb 1717) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1717) (1717 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1717) (1717 - 1)%nat 17).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1717 : Bid bool (zz_in_Pn 1024 1717) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1717) false piu_zz_primeb_false_1717).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1718 : Bid bool (zz_primeb 1718) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1718) (1718 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1718) (1718 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1718 : Bid bool (zz_in_Pn 1024 1718) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1718) false piu_zz_primeb_false_1718).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1719 : Bid bool (zz_primeb 1719) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1719) (1719 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1719) (1719 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1719 : Bid bool (zz_in_Pn 1024 1719) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1719) false piu_zz_primeb_false_1719).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1720 : Bid bool (zz_primeb 1720) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1720) (1720 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1720) (1720 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1720 : Bid bool (zz_in_Pn 1024 1720) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1720) false piu_zz_primeb_false_1720).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1721 : BidT (zz_in_Pn 1024 1721).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1721) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1722 : Bid bool (zz_primeb 1722) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1722) (1722 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1722) (1722 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1722 : Bid bool (zz_in_Pn 1024 1722) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1722) false piu_zz_primeb_false_1722).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1723 : BidT (zz_in_Pn 1024 1723).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1723) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1724 : Bid bool (zz_primeb 1724) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1724) (1724 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1724) (1724 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1724 : Bid bool (zz_in_Pn 1024 1724) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1724) false piu_zz_primeb_false_1724).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1725 : Bid bool (zz_primeb 1725) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1725) (1725 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1725) (1725 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1725 : Bid bool (zz_in_Pn 1024 1725) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1725) false piu_zz_primeb_false_1725).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1726 : Bid bool (zz_primeb 1726) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1726) (1726 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1726) (1726 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1726 : Bid bool (zz_in_Pn 1024 1726) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1726) false piu_zz_primeb_false_1726).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1727 : Bid bool (zz_primeb 1727) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1727) (1727 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1727) (1727 - 1)%nat 11).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1727 : Bid bool (zz_in_Pn 1024 1727) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1727) false piu_zz_primeb_false_1727).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1728 : Bid bool (zz_primeb 1728) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1728) (1728 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1728) (1728 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1728 : Bid bool (zz_in_Pn 1024 1728) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1728) false piu_zz_primeb_false_1728).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1729 : Bid bool (zz_primeb 1729) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1729) (1729 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1729) (1729 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1729 : Bid bool (zz_in_Pn 1024 1729) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1729) false piu_zz_primeb_false_1729).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1730 : Bid bool (zz_primeb 1730) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1730) (1730 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1730) (1730 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1730 : Bid bool (zz_in_Pn 1024 1730) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1730) false piu_zz_primeb_false_1730).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1731 : Bid bool (zz_primeb 1731) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1731) (1731 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1731) (1731 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1731 : Bid bool (zz_in_Pn 1024 1731) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1731) false piu_zz_primeb_false_1731).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1732 : Bid bool (zz_primeb 1732) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1732) (1732 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1732) (1732 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1732 : Bid bool (zz_in_Pn 1024 1732) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1732) false piu_zz_primeb_false_1732).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1733 : BidT (zz_in_Pn 1024 1733).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1733) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1734 : Bid bool (zz_primeb 1734) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1734) (1734 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1734) (1734 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1734 : Bid bool (zz_in_Pn 1024 1734) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1734) false piu_zz_primeb_false_1734).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1735 : Bid bool (zz_primeb 1735) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1735) (1735 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1735) (1735 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1735 : Bid bool (zz_in_Pn 1024 1735) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1735) false piu_zz_primeb_false_1735).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1736 : Bid bool (zz_primeb 1736) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1736) (1736 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1736) (1736 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1736 : Bid bool (zz_in_Pn 1024 1736) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1736) false piu_zz_primeb_false_1736).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1737 : Bid bool (zz_primeb 1737) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1737) (1737 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1737) (1737 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1737 : Bid bool (zz_in_Pn 1024 1737) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1737) false piu_zz_primeb_false_1737).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1738 : Bid bool (zz_primeb 1738) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1738) (1738 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1738) (1738 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1738 : Bid bool (zz_in_Pn 1024 1738) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1738) false piu_zz_primeb_false_1738).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1739 : Bid bool (zz_primeb 1739) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1739) (1739 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1739) (1739 - 1)%nat 37).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1739 : Bid bool (zz_in_Pn 1024 1739) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1739) false piu_zz_primeb_false_1739).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1740 : Bid bool (zz_primeb 1740) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1740) (1740 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1740) (1740 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1740 : Bid bool (zz_in_Pn 1024 1740) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1740) false piu_zz_primeb_false_1740).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1741 : BidT (zz_in_Pn 1024 1741).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1741) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1742 : Bid bool (zz_primeb 1742) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1742) (1742 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1742) (1742 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1742 : Bid bool (zz_in_Pn 1024 1742) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1742) false piu_zz_primeb_false_1742).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1743 : Bid bool (zz_primeb 1743) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1743) (1743 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1743) (1743 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1743 : Bid bool (zz_in_Pn 1024 1743) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1743) false piu_zz_primeb_false_1743).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1744 : Bid bool (zz_primeb 1744) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1744) (1744 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1744) (1744 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1744 : Bid bool (zz_in_Pn 1024 1744) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1744) false piu_zz_primeb_false_1744).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1745 : Bid bool (zz_primeb 1745) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1745) (1745 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1745) (1745 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1745 : Bid bool (zz_in_Pn 1024 1745) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1745) false piu_zz_primeb_false_1745).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1746 : Bid bool (zz_primeb 1746) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1746) (1746 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1746) (1746 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1746 : Bid bool (zz_in_Pn 1024 1746) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1746) false piu_zz_primeb_false_1746).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1747 : BidT (zz_in_Pn 1024 1747).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1747) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1748 : Bid bool (zz_primeb 1748) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1748) (1748 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1748) (1748 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1748 : Bid bool (zz_in_Pn 1024 1748) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1748) false piu_zz_primeb_false_1748).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1749 : Bid bool (zz_primeb 1749) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1749) (1749 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1749) (1749 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1749 : Bid bool (zz_in_Pn 1024 1749) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1749) false piu_zz_primeb_false_1749).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1750 : Bid bool (zz_primeb 1750) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1750) (1750 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1750) (1750 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1750 : Bid bool (zz_in_Pn 1024 1750) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1750) false piu_zz_primeb_false_1750).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1751 : Bid bool (zz_primeb 1751) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1751) (1751 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1751) (1751 - 1)%nat 17).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1751 : Bid bool (zz_in_Pn 1024 1751) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1751) false piu_zz_primeb_false_1751).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1752 : Bid bool (zz_primeb 1752) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1752) (1752 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1752) (1752 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1752 : Bid bool (zz_in_Pn 1024 1752) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1752) false piu_zz_primeb_false_1752).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1753 : BidT (zz_in_Pn 1024 1753).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1753) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1754 : Bid bool (zz_primeb 1754) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1754) (1754 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1754) (1754 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1754 : Bid bool (zz_in_Pn 1024 1754) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1754) false piu_zz_primeb_false_1754).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1755 : Bid bool (zz_primeb 1755) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1755) (1755 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1755) (1755 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1755 : Bid bool (zz_in_Pn 1024 1755) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1755) false piu_zz_primeb_false_1755).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1756 : Bid bool (zz_primeb 1756) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1756) (1756 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1756) (1756 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1756 : Bid bool (zz_in_Pn 1024 1756) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1756) false piu_zz_primeb_false_1756).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1757 : Bid bool (zz_primeb 1757) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1757) (1757 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1757) (1757 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1757 : Bid bool (zz_in_Pn 1024 1757) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1757) false piu_zz_primeb_false_1757).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1758 : Bid bool (zz_primeb 1758) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1758) (1758 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1758) (1758 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1758 : Bid bool (zz_in_Pn 1024 1758) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1758) false piu_zz_primeb_false_1758).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1759 : BidT (zz_in_Pn 1024 1759).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1759) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1760 : Bid bool (zz_primeb 1760) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1760) (1760 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1760) (1760 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1760 : Bid bool (zz_in_Pn 1024 1760) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1760) false piu_zz_primeb_false_1760).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1761 : Bid bool (zz_primeb 1761) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1761) (1761 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1761) (1761 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1761 : Bid bool (zz_in_Pn 1024 1761) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1761) false piu_zz_primeb_false_1761).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1762 : Bid bool (zz_primeb 1762) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1762) (1762 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1762) (1762 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1762 : Bid bool (zz_in_Pn 1024 1762) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1762) false piu_zz_primeb_false_1762).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1763 : Bid bool (zz_primeb 1763) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1763) (1763 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1763) (1763 - 1)%nat 41).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1763 : Bid bool (zz_in_Pn 1024 1763) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1763) false piu_zz_primeb_false_1763).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1764 : Bid bool (zz_primeb 1764) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1764) (1764 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1764) (1764 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1764 : Bid bool (zz_in_Pn 1024 1764) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1764) false piu_zz_primeb_false_1764).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1765 : Bid bool (zz_primeb 1765) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1765) (1765 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1765) (1765 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1765 : Bid bool (zz_in_Pn 1024 1765) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1765) false piu_zz_primeb_false_1765).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1766 : Bid bool (zz_primeb 1766) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1766) (1766 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1766) (1766 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1766 : Bid bool (zz_in_Pn 1024 1766) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1766) false piu_zz_primeb_false_1766).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1767 : Bid bool (zz_primeb 1767) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1767) (1767 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1767) (1767 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1767 : Bid bool (zz_in_Pn 1024 1767) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1767) false piu_zz_primeb_false_1767).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1768 : Bid bool (zz_primeb 1768) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1768) (1768 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1768) (1768 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1768 : Bid bool (zz_in_Pn 1024 1768) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1768) false piu_zz_primeb_false_1768).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1769 : Bid bool (zz_primeb 1769) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1769) (1769 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1769) (1769 - 1)%nat 29).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1769 : Bid bool (zz_in_Pn 1024 1769) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1769) false piu_zz_primeb_false_1769).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1770 : Bid bool (zz_primeb 1770) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1770) (1770 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1770) (1770 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1770 : Bid bool (zz_in_Pn 1024 1770) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1770) false piu_zz_primeb_false_1770).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1771 : Bid bool (zz_primeb 1771) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1771) (1771 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1771) (1771 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1771 : Bid bool (zz_in_Pn 1024 1771) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1771) false piu_zz_primeb_false_1771).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1772 : Bid bool (zz_primeb 1772) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1772) (1772 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1772) (1772 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1772 : Bid bool (zz_in_Pn 1024 1772) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1772) false piu_zz_primeb_false_1772).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1773 : Bid bool (zz_primeb 1773) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1773) (1773 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1773) (1773 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1773 : Bid bool (zz_in_Pn 1024 1773) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1773) false piu_zz_primeb_false_1773).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1774 : Bid bool (zz_primeb 1774) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1774) (1774 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1774) (1774 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1774 : Bid bool (zz_in_Pn 1024 1774) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1774) false piu_zz_primeb_false_1774).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1775 : Bid bool (zz_primeb 1775) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1775) (1775 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1775) (1775 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1775 : Bid bool (zz_in_Pn 1024 1775) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1775) false piu_zz_primeb_false_1775).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1776 : Bid bool (zz_primeb 1776) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1776) (1776 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1776) (1776 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1776 : Bid bool (zz_in_Pn 1024 1776) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1776) false piu_zz_primeb_false_1776).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1777 : BidT (zz_in_Pn 1024 1777).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1777) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1778 : Bid bool (zz_primeb 1778) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1778) (1778 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1778) (1778 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1778 : Bid bool (zz_in_Pn 1024 1778) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1778) false piu_zz_primeb_false_1778).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1779 : Bid bool (zz_primeb 1779) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1779) (1779 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1779) (1779 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1779 : Bid bool (zz_in_Pn 1024 1779) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1779) false piu_zz_primeb_false_1779).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1780 : Bid bool (zz_primeb 1780) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1780) (1780 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1780) (1780 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1780 : Bid bool (zz_in_Pn 1024 1780) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1780) false piu_zz_primeb_false_1780).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1781 : Bid bool (zz_primeb 1781) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1781) (1781 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1781) (1781 - 1)%nat 13).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1781 : Bid bool (zz_in_Pn 1024 1781) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1781) false piu_zz_primeb_false_1781).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1782 : Bid bool (zz_primeb 1782) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1782) (1782 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1782) (1782 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1782 : Bid bool (zz_in_Pn 1024 1782) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1782) false piu_zz_primeb_false_1782).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1783 : BidT (zz_in_Pn 1024 1783).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1783) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1784 : Bid bool (zz_primeb 1784) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1784) (1784 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1784) (1784 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1784 : Bid bool (zz_in_Pn 1024 1784) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1784) false piu_zz_primeb_false_1784).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1785 : Bid bool (zz_primeb 1785) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1785) (1785 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1785) (1785 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1785 : Bid bool (zz_in_Pn 1024 1785) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1785) false piu_zz_primeb_false_1785).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1786 : Bid bool (zz_primeb 1786) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1786) (1786 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1786) (1786 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1786 : Bid bool (zz_in_Pn 1024 1786) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1786) false piu_zz_primeb_false_1786).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1787 : BidT (zz_in_Pn 1024 1787).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1787) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1788 : Bid bool (zz_primeb 1788) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1788) (1788 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1788) (1788 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1788 : Bid bool (zz_in_Pn 1024 1788) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1788) false piu_zz_primeb_false_1788).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1789 : BidT (zz_in_Pn 1024 1789).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1789) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1790 : Bid bool (zz_primeb 1790) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1790) (1790 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1790) (1790 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1790 : Bid bool (zz_in_Pn 1024 1790) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1790) false piu_zz_primeb_false_1790).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1791 : Bid bool (zz_primeb 1791) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1791) (1791 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1791) (1791 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1791 : Bid bool (zz_in_Pn 1024 1791) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1791) false piu_zz_primeb_false_1791).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1792 : Bid bool (zz_primeb 1792) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1792) (1792 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1792) (1792 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1792 : Bid bool (zz_in_Pn 1024 1792) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1792) false piu_zz_primeb_false_1792).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1793 : Bid bool (zz_primeb 1793) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1793) (1793 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1793) (1793 - 1)%nat 11).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1793 : Bid bool (zz_in_Pn 1024 1793) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1793) false piu_zz_primeb_false_1793).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1794 : Bid bool (zz_primeb 1794) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1794) (1794 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1794) (1794 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1794 : Bid bool (zz_in_Pn 1024 1794) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1794) false piu_zz_primeb_false_1794).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1795 : Bid bool (zz_primeb 1795) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1795) (1795 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1795) (1795 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1795 : Bid bool (zz_in_Pn 1024 1795) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1795) false piu_zz_primeb_false_1795).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1796 : Bid bool (zz_primeb 1796) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1796) (1796 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1796) (1796 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1796 : Bid bool (zz_in_Pn 1024 1796) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1796) false piu_zz_primeb_false_1796).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1797 : Bid bool (zz_primeb 1797) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1797) (1797 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1797) (1797 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1797 : Bid bool (zz_in_Pn 1024 1797) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1797) false piu_zz_primeb_false_1797).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1798 : Bid bool (zz_primeb 1798) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1798) (1798 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1798) (1798 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1798 : Bid bool (zz_in_Pn 1024 1798) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1798) false piu_zz_primeb_false_1798).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1799 : Bid bool (zz_primeb 1799) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1799) (1799 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1799) (1799 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1799 : Bid bool (zz_in_Pn 1024 1799) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1799) false piu_zz_primeb_false_1799).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1800 : Bid bool (zz_primeb 1800) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1800) (1800 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1800) (1800 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1800 : Bid bool (zz_in_Pn 1024 1800) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1800) false piu_zz_primeb_false_1800).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1801 : BidT (zz_in_Pn 1024 1801).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1801) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1802 : Bid bool (zz_primeb 1802) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1802) (1802 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1802) (1802 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1802 : Bid bool (zz_in_Pn 1024 1802) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1802) false piu_zz_primeb_false_1802).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1803 : Bid bool (zz_primeb 1803) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1803) (1803 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1803) (1803 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1803 : Bid bool (zz_in_Pn 1024 1803) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1803) false piu_zz_primeb_false_1803).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1804 : Bid bool (zz_primeb 1804) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1804) (1804 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1804) (1804 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1804 : Bid bool (zz_in_Pn 1024 1804) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1804) false piu_zz_primeb_false_1804).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1805 : Bid bool (zz_primeb 1805) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1805) (1805 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1805) (1805 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1805 : Bid bool (zz_in_Pn 1024 1805) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1805) false piu_zz_primeb_false_1805).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1806 : Bid bool (zz_primeb 1806) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1806) (1806 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1806) (1806 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1806 : Bid bool (zz_in_Pn 1024 1806) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1806) false piu_zz_primeb_false_1806).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1807 : Bid bool (zz_primeb 1807) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1807) (1807 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1807) (1807 - 1)%nat 13).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1807 : Bid bool (zz_in_Pn 1024 1807) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1807) false piu_zz_primeb_false_1807).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1808 : Bid bool (zz_primeb 1808) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1808) (1808 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1808) (1808 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1808 : Bid bool (zz_in_Pn 1024 1808) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1808) false piu_zz_primeb_false_1808).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1809 : Bid bool (zz_primeb 1809) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1809) (1809 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1809) (1809 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1809 : Bid bool (zz_in_Pn 1024 1809) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1809) false piu_zz_primeb_false_1809).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1810 : Bid bool (zz_primeb 1810) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1810) (1810 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1810) (1810 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1810 : Bid bool (zz_in_Pn 1024 1810) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1810) false piu_zz_primeb_false_1810).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1811 : BidT (zz_in_Pn 1024 1811).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1811) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1812 : Bid bool (zz_primeb 1812) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1812) (1812 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1812) (1812 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1812 : Bid bool (zz_in_Pn 1024 1812) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1812) false piu_zz_primeb_false_1812).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1813 : Bid bool (zz_primeb 1813) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1813) (1813 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1813) (1813 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1813 : Bid bool (zz_in_Pn 1024 1813) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1813) false piu_zz_primeb_false_1813).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1814 : Bid bool (zz_primeb 1814) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1814) (1814 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1814) (1814 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1814 : Bid bool (zz_in_Pn 1024 1814) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1814) false piu_zz_primeb_false_1814).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1815 : Bid bool (zz_primeb 1815) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1815) (1815 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1815) (1815 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1815 : Bid bool (zz_in_Pn 1024 1815) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1815) false piu_zz_primeb_false_1815).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1816 : Bid bool (zz_primeb 1816) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1816) (1816 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1816) (1816 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1816 : Bid bool (zz_in_Pn 1024 1816) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1816) false piu_zz_primeb_false_1816).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1817 : Bid bool (zz_primeb 1817) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1817) (1817 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1817) (1817 - 1)%nat 23).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1817 : Bid bool (zz_in_Pn 1024 1817) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1817) false piu_zz_primeb_false_1817).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1818 : Bid bool (zz_primeb 1818) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1818) (1818 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1818) (1818 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1818 : Bid bool (zz_in_Pn 1024 1818) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1818) false piu_zz_primeb_false_1818).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1819 : Bid bool (zz_primeb 1819) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1819) (1819 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1819) (1819 - 1)%nat 17).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1819 : Bid bool (zz_in_Pn 1024 1819) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1819) false piu_zz_primeb_false_1819).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1820 : Bid bool (zz_primeb 1820) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1820) (1820 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1820) (1820 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1820 : Bid bool (zz_in_Pn 1024 1820) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1820) false piu_zz_primeb_false_1820).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1821 : Bid bool (zz_primeb 1821) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1821) (1821 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1821) (1821 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1821 : Bid bool (zz_in_Pn 1024 1821) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1821) false piu_zz_primeb_false_1821).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1822 : Bid bool (zz_primeb 1822) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1822) (1822 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1822) (1822 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1822 : Bid bool (zz_in_Pn 1024 1822) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1822) false piu_zz_primeb_false_1822).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1823 : BidT (zz_in_Pn 1024 1823).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1823) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1824 : Bid bool (zz_primeb 1824) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1824) (1824 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1824) (1824 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1824 : Bid bool (zz_in_Pn 1024 1824) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1824) false piu_zz_primeb_false_1824).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1825 : Bid bool (zz_primeb 1825) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1825) (1825 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1825) (1825 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1825 : Bid bool (zz_in_Pn 1024 1825) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1825) false piu_zz_primeb_false_1825).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1826 : Bid bool (zz_primeb 1826) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1826) (1826 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1826) (1826 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1826 : Bid bool (zz_in_Pn 1024 1826) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1826) false piu_zz_primeb_false_1826).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1827 : Bid bool (zz_primeb 1827) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1827) (1827 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1827) (1827 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1827 : Bid bool (zz_in_Pn 1024 1827) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1827) false piu_zz_primeb_false_1827).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1828 : Bid bool (zz_primeb 1828) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1828) (1828 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1828) (1828 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1828 : Bid bool (zz_in_Pn 1024 1828) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1828) false piu_zz_primeb_false_1828).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1829 : Bid bool (zz_primeb 1829) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1829) (1829 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1829) (1829 - 1)%nat 31).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1829 : Bid bool (zz_in_Pn 1024 1829) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1829) false piu_zz_primeb_false_1829).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1830 : Bid bool (zz_primeb 1830) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1830) (1830 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1830) (1830 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1830 : Bid bool (zz_in_Pn 1024 1830) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1830) false piu_zz_primeb_false_1830).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1831 : BidT (zz_in_Pn 1024 1831).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1831) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1832 : Bid bool (zz_primeb 1832) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1832) (1832 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1832) (1832 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1832 : Bid bool (zz_in_Pn 1024 1832) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1832) false piu_zz_primeb_false_1832).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1833 : Bid bool (zz_primeb 1833) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1833) (1833 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1833) (1833 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1833 : Bid bool (zz_in_Pn 1024 1833) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1833) false piu_zz_primeb_false_1833).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1834 : Bid bool (zz_primeb 1834) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1834) (1834 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1834) (1834 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1834 : Bid bool (zz_in_Pn 1024 1834) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1834) false piu_zz_primeb_false_1834).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1835 : Bid bool (zz_primeb 1835) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1835) (1835 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1835) (1835 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1835 : Bid bool (zz_in_Pn 1024 1835) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1835) false piu_zz_primeb_false_1835).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1836 : Bid bool (zz_primeb 1836) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1836) (1836 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1836) (1836 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1836 : Bid bool (zz_in_Pn 1024 1836) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1836) false piu_zz_primeb_false_1836).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1837 : Bid bool (zz_primeb 1837) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1837) (1837 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1837) (1837 - 1)%nat 11).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1837 : Bid bool (zz_in_Pn 1024 1837) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1837) false piu_zz_primeb_false_1837).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1838 : Bid bool (zz_primeb 1838) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1838) (1838 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1838) (1838 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1838 : Bid bool (zz_in_Pn 1024 1838) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1838) false piu_zz_primeb_false_1838).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1839 : Bid bool (zz_primeb 1839) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1839) (1839 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1839) (1839 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1839 : Bid bool (zz_in_Pn 1024 1839) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1839) false piu_zz_primeb_false_1839).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1840 : Bid bool (zz_primeb 1840) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1840) (1840 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1840) (1840 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1840 : Bid bool (zz_in_Pn 1024 1840) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1840) false piu_zz_primeb_false_1840).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1841 : Bid bool (zz_primeb 1841) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1841) (1841 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1841) (1841 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1841 : Bid bool (zz_in_Pn 1024 1841) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1841) false piu_zz_primeb_false_1841).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1842 : Bid bool (zz_primeb 1842) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1842) (1842 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1842) (1842 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1842 : Bid bool (zz_in_Pn 1024 1842) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1842) false piu_zz_primeb_false_1842).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1843 : Bid bool (zz_primeb 1843) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1843) (1843 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1843) (1843 - 1)%nat 19).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1843 : Bid bool (zz_in_Pn 1024 1843) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1843) false piu_zz_primeb_false_1843).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1844 : Bid bool (zz_primeb 1844) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1844) (1844 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1844) (1844 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1844 : Bid bool (zz_in_Pn 1024 1844) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1844) false piu_zz_primeb_false_1844).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1845 : Bid bool (zz_primeb 1845) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1845) (1845 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1845) (1845 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1845 : Bid bool (zz_in_Pn 1024 1845) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1845) false piu_zz_primeb_false_1845).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1846 : Bid bool (zz_primeb 1846) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1846) (1846 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1846) (1846 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1846 : Bid bool (zz_in_Pn 1024 1846) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1846) false piu_zz_primeb_false_1846).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1847 : BidT (zz_in_Pn 1024 1847).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1847) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1848 : Bid bool (zz_primeb 1848) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1848) (1848 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1848) (1848 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1848 : Bid bool (zz_in_Pn 1024 1848) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1848) false piu_zz_primeb_false_1848).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1849 : Bid bool (zz_primeb 1849) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1849) (1849 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1849) (1849 - 1)%nat 43).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1849 : Bid bool (zz_in_Pn 1024 1849) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1849) false piu_zz_primeb_false_1849).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1850 : Bid bool (zz_primeb 1850) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1850) (1850 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1850) (1850 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1850 : Bid bool (zz_in_Pn 1024 1850) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1850) false piu_zz_primeb_false_1850).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1851 : Bid bool (zz_primeb 1851) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1851) (1851 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1851) (1851 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1851 : Bid bool (zz_in_Pn 1024 1851) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1851) false piu_zz_primeb_false_1851).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1852 : Bid bool (zz_primeb 1852) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1852) (1852 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1852) (1852 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1852 : Bid bool (zz_in_Pn 1024 1852) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1852) false piu_zz_primeb_false_1852).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1853 : Bid bool (zz_primeb 1853) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1853) (1853 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1853) (1853 - 1)%nat 17).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1853 : Bid bool (zz_in_Pn 1024 1853) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1853) false piu_zz_primeb_false_1853).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1854 : Bid bool (zz_primeb 1854) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1854) (1854 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1854) (1854 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1854 : Bid bool (zz_in_Pn 1024 1854) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1854) false piu_zz_primeb_false_1854).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1855 : Bid bool (zz_primeb 1855) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1855) (1855 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1855) (1855 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1855 : Bid bool (zz_in_Pn 1024 1855) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1855) false piu_zz_primeb_false_1855).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1856 : Bid bool (zz_primeb 1856) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1856) (1856 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1856) (1856 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1856 : Bid bool (zz_in_Pn 1024 1856) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1856) false piu_zz_primeb_false_1856).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1857 : Bid bool (zz_primeb 1857) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1857) (1857 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1857) (1857 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1857 : Bid bool (zz_in_Pn 1024 1857) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1857) false piu_zz_primeb_false_1857).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1858 : Bid bool (zz_primeb 1858) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1858) (1858 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1858) (1858 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1858 : Bid bool (zz_in_Pn 1024 1858) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1858) false piu_zz_primeb_false_1858).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1859 : Bid bool (zz_primeb 1859) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1859) (1859 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1859) (1859 - 1)%nat 11).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1859 : Bid bool (zz_in_Pn 1024 1859) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1859) false piu_zz_primeb_false_1859).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1860 : Bid bool (zz_primeb 1860) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1860) (1860 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1860) (1860 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1860 : Bid bool (zz_in_Pn 1024 1860) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1860) false piu_zz_primeb_false_1860).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1861 : BidT (zz_in_Pn 1024 1861).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1861) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1862 : Bid bool (zz_primeb 1862) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1862) (1862 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1862) (1862 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1862 : Bid bool (zz_in_Pn 1024 1862) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1862) false piu_zz_primeb_false_1862).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1863 : Bid bool (zz_primeb 1863) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1863) (1863 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1863) (1863 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1863 : Bid bool (zz_in_Pn 1024 1863) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1863) false piu_zz_primeb_false_1863).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1864 : Bid bool (zz_primeb 1864) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1864) (1864 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1864) (1864 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1864 : Bid bool (zz_in_Pn 1024 1864) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1864) false piu_zz_primeb_false_1864).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1865 : Bid bool (zz_primeb 1865) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1865) (1865 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1865) (1865 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1865 : Bid bool (zz_in_Pn 1024 1865) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1865) false piu_zz_primeb_false_1865).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1866 : Bid bool (zz_primeb 1866) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1866) (1866 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1866) (1866 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1866 : Bid bool (zz_in_Pn 1024 1866) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1866) false piu_zz_primeb_false_1866).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1867 : BidT (zz_in_Pn 1024 1867).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1867) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1868 : Bid bool (zz_primeb 1868) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1868) (1868 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1868) (1868 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1868 : Bid bool (zz_in_Pn 1024 1868) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1868) false piu_zz_primeb_false_1868).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1869 : Bid bool (zz_primeb 1869) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1869) (1869 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1869) (1869 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1869 : Bid bool (zz_in_Pn 1024 1869) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1869) false piu_zz_primeb_false_1869).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1870 : Bid bool (zz_primeb 1870) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1870) (1870 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1870) (1870 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1870 : Bid bool (zz_in_Pn 1024 1870) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1870) false piu_zz_primeb_false_1870).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1871 : BidT (zz_in_Pn 1024 1871).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1871) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1872 : Bid bool (zz_primeb 1872) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1872) (1872 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1872) (1872 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1872 : Bid bool (zz_in_Pn 1024 1872) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1872) false piu_zz_primeb_false_1872).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1873 : BidT (zz_in_Pn 1024 1873).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1873) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1874 : Bid bool (zz_primeb 1874) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1874) (1874 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1874) (1874 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1874 : Bid bool (zz_in_Pn 1024 1874) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1874) false piu_zz_primeb_false_1874).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1875 : Bid bool (zz_primeb 1875) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1875) (1875 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1875) (1875 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1875 : Bid bool (zz_in_Pn 1024 1875) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1875) false piu_zz_primeb_false_1875).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1876 : Bid bool (zz_primeb 1876) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1876) (1876 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1876) (1876 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1876 : Bid bool (zz_in_Pn 1024 1876) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1876) false piu_zz_primeb_false_1876).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1877 : BidT (zz_in_Pn 1024 1877).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1877) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1878 : Bid bool (zz_primeb 1878) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1878) (1878 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1878) (1878 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1878 : Bid bool (zz_in_Pn 1024 1878) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1878) false piu_zz_primeb_false_1878).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1879 : BidT (zz_in_Pn 1024 1879).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1879) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1880 : Bid bool (zz_primeb 1880) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1880) (1880 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1880) (1880 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1880 : Bid bool (zz_in_Pn 1024 1880) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1880) false piu_zz_primeb_false_1880).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1881 : Bid bool (zz_primeb 1881) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1881) (1881 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1881) (1881 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1881 : Bid bool (zz_in_Pn 1024 1881) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1881) false piu_zz_primeb_false_1881).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1882 : Bid bool (zz_primeb 1882) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1882) (1882 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1882) (1882 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1882 : Bid bool (zz_in_Pn 1024 1882) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1882) false piu_zz_primeb_false_1882).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1883 : Bid bool (zz_primeb 1883) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1883) (1883 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1883) (1883 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1883 : Bid bool (zz_in_Pn 1024 1883) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1883) false piu_zz_primeb_false_1883).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1884 : Bid bool (zz_primeb 1884) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1884) (1884 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1884) (1884 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1884 : Bid bool (zz_in_Pn 1024 1884) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1884) false piu_zz_primeb_false_1884).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1885 : Bid bool (zz_primeb 1885) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1885) (1885 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1885) (1885 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1885 : Bid bool (zz_in_Pn 1024 1885) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1885) false piu_zz_primeb_false_1885).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1886 : Bid bool (zz_primeb 1886) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1886) (1886 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1886) (1886 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1886 : Bid bool (zz_in_Pn 1024 1886) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1886) false piu_zz_primeb_false_1886).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1887 : Bid bool (zz_primeb 1887) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1887) (1887 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1887) (1887 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1887 : Bid bool (zz_in_Pn 1024 1887) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1887) false piu_zz_primeb_false_1887).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1888 : Bid bool (zz_primeb 1888) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1888) (1888 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1888) (1888 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1888 : Bid bool (zz_in_Pn 1024 1888) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1888) false piu_zz_primeb_false_1888).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1889 : BidT (zz_in_Pn 1024 1889).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1889) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1890 : Bid bool (zz_primeb 1890) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1890) (1890 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1890) (1890 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1890 : Bid bool (zz_in_Pn 1024 1890) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1890) false piu_zz_primeb_false_1890).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1891 : Bid bool (zz_primeb 1891) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1891) (1891 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1891) (1891 - 1)%nat 31).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1891 : Bid bool (zz_in_Pn 1024 1891) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1891) false piu_zz_primeb_false_1891).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1892 : Bid bool (zz_primeb 1892) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1892) (1892 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1892) (1892 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1892 : Bid bool (zz_in_Pn 1024 1892) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1892) false piu_zz_primeb_false_1892).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1893 : Bid bool (zz_primeb 1893) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1893) (1893 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1893) (1893 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1893 : Bid bool (zz_in_Pn 1024 1893) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1893) false piu_zz_primeb_false_1893).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1894 : Bid bool (zz_primeb 1894) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1894) (1894 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1894) (1894 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1894 : Bid bool (zz_in_Pn 1024 1894) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1894) false piu_zz_primeb_false_1894).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1895 : Bid bool (zz_primeb 1895) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1895) (1895 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1895) (1895 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1895 : Bid bool (zz_in_Pn 1024 1895) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1895) false piu_zz_primeb_false_1895).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1896 : Bid bool (zz_primeb 1896) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1896) (1896 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1896) (1896 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1896 : Bid bool (zz_in_Pn 1024 1896) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1896) false piu_zz_primeb_false_1896).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1897 : Bid bool (zz_primeb 1897) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1897) (1897 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1897) (1897 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1897 : Bid bool (zz_in_Pn 1024 1897) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1897) false piu_zz_primeb_false_1897).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1898 : Bid bool (zz_primeb 1898) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1898) (1898 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1898) (1898 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1898 : Bid bool (zz_in_Pn 1024 1898) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1898) false piu_zz_primeb_false_1898).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1899 : Bid bool (zz_primeb 1899) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1899) (1899 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1899) (1899 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1899 : Bid bool (zz_in_Pn 1024 1899) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1899) false piu_zz_primeb_false_1899).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1900 : Bid bool (zz_primeb 1900) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1900) (1900 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1900) (1900 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1900 : Bid bool (zz_in_Pn 1024 1900) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1900) false piu_zz_primeb_false_1900).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1901 : BidT (zz_in_Pn 1024 1901).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1901) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1902 : Bid bool (zz_primeb 1902) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1902) (1902 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1902) (1902 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1902 : Bid bool (zz_in_Pn 1024 1902) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1902) false piu_zz_primeb_false_1902).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1903 : Bid bool (zz_primeb 1903) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1903) (1903 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1903) (1903 - 1)%nat 11).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1903 : Bid bool (zz_in_Pn 1024 1903) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1903) false piu_zz_primeb_false_1903).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1904 : Bid bool (zz_primeb 1904) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1904) (1904 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1904) (1904 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1904 : Bid bool (zz_in_Pn 1024 1904) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1904) false piu_zz_primeb_false_1904).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1905 : Bid bool (zz_primeb 1905) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1905) (1905 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1905) (1905 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1905 : Bid bool (zz_in_Pn 1024 1905) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1905) false piu_zz_primeb_false_1905).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1906 : Bid bool (zz_primeb 1906) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1906) (1906 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1906) (1906 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1906 : Bid bool (zz_in_Pn 1024 1906) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1906) false piu_zz_primeb_false_1906).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1907 : BidT (zz_in_Pn 1024 1907).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1907) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1908 : Bid bool (zz_primeb 1908) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1908) (1908 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1908) (1908 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1908 : Bid bool (zz_in_Pn 1024 1908) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1908) false piu_zz_primeb_false_1908).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1909 : Bid bool (zz_primeb 1909) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1909) (1909 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1909) (1909 - 1)%nat 23).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1909 : Bid bool (zz_in_Pn 1024 1909) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1909) false piu_zz_primeb_false_1909).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1910 : Bid bool (zz_primeb 1910) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1910) (1910 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1910) (1910 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1910 : Bid bool (zz_in_Pn 1024 1910) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1910) false piu_zz_primeb_false_1910).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1911 : Bid bool (zz_primeb 1911) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1911) (1911 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1911) (1911 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1911 : Bid bool (zz_in_Pn 1024 1911) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1911) false piu_zz_primeb_false_1911).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1912 : Bid bool (zz_primeb 1912) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1912) (1912 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1912) (1912 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1912 : Bid bool (zz_in_Pn 1024 1912) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1912) false piu_zz_primeb_false_1912).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1913 : BidT (zz_in_Pn 1024 1913).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1913) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1914 : Bid bool (zz_primeb 1914) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1914) (1914 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1914) (1914 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1914 : Bid bool (zz_in_Pn 1024 1914) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1914) false piu_zz_primeb_false_1914).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1915 : Bid bool (zz_primeb 1915) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1915) (1915 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1915) (1915 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1915 : Bid bool (zz_in_Pn 1024 1915) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1915) false piu_zz_primeb_false_1915).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1916 : Bid bool (zz_primeb 1916) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1916) (1916 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1916) (1916 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1916 : Bid bool (zz_in_Pn 1024 1916) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1916) false piu_zz_primeb_false_1916).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1917 : Bid bool (zz_primeb 1917) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1917) (1917 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1917) (1917 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1917 : Bid bool (zz_in_Pn 1024 1917) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1917) false piu_zz_primeb_false_1917).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1918 : Bid bool (zz_primeb 1918) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1918) (1918 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1918) (1918 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1918 : Bid bool (zz_in_Pn 1024 1918) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1918) false piu_zz_primeb_false_1918).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1919 : Bid bool (zz_primeb 1919) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1919) (1919 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1919) (1919 - 1)%nat 19).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1919 : Bid bool (zz_in_Pn 1024 1919) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1919) false piu_zz_primeb_false_1919).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1920 : Bid bool (zz_primeb 1920) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1920) (1920 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1920) (1920 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1920 : Bid bool (zz_in_Pn 1024 1920) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1920) false piu_zz_primeb_false_1920).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1921 : Bid bool (zz_primeb 1921) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1921) (1921 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1921) (1921 - 1)%nat 17).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1921 : Bid bool (zz_in_Pn 1024 1921) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1921) false piu_zz_primeb_false_1921).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1922 : Bid bool (zz_primeb 1922) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1922) (1922 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1922) (1922 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1922 : Bid bool (zz_in_Pn 1024 1922) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1922) false piu_zz_primeb_false_1922).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1923 : Bid bool (zz_primeb 1923) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1923) (1923 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1923) (1923 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1923 : Bid bool (zz_in_Pn 1024 1923) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1923) false piu_zz_primeb_false_1923).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1924 : Bid bool (zz_primeb 1924) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1924) (1924 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1924) (1924 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1924 : Bid bool (zz_in_Pn 1024 1924) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1924) false piu_zz_primeb_false_1924).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1925 : Bid bool (zz_primeb 1925) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1925) (1925 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1925) (1925 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1925 : Bid bool (zz_in_Pn 1024 1925) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1925) false piu_zz_primeb_false_1925).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1926 : Bid bool (zz_primeb 1926) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1926) (1926 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1926) (1926 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1926 : Bid bool (zz_in_Pn 1024 1926) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1926) false piu_zz_primeb_false_1926).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1927 : Bid bool (zz_primeb 1927) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1927) (1927 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1927) (1927 - 1)%nat 41).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1927 : Bid bool (zz_in_Pn 1024 1927) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1927) false piu_zz_primeb_false_1927).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1928 : Bid bool (zz_primeb 1928) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1928) (1928 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1928) (1928 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1928 : Bid bool (zz_in_Pn 1024 1928) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1928) false piu_zz_primeb_false_1928).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1929 : Bid bool (zz_primeb 1929) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1929) (1929 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1929) (1929 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1929 : Bid bool (zz_in_Pn 1024 1929) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1929) false piu_zz_primeb_false_1929).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1930 : Bid bool (zz_primeb 1930) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1930) (1930 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1930) (1930 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1930 : Bid bool (zz_in_Pn 1024 1930) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1930) false piu_zz_primeb_false_1930).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1931 : BidT (zz_in_Pn 1024 1931).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1931) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1932 : Bid bool (zz_primeb 1932) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1932) (1932 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1932) (1932 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1932 : Bid bool (zz_in_Pn 1024 1932) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1932) false piu_zz_primeb_false_1932).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1933 : BidT (zz_in_Pn 1024 1933).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1933) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1934 : Bid bool (zz_primeb 1934) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1934) (1934 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1934) (1934 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1934 : Bid bool (zz_in_Pn 1024 1934) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1934) false piu_zz_primeb_false_1934).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1935 : Bid bool (zz_primeb 1935) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1935) (1935 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1935) (1935 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1935 : Bid bool (zz_in_Pn 1024 1935) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1935) false piu_zz_primeb_false_1935).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1936 : Bid bool (zz_primeb 1936) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1936) (1936 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1936) (1936 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1936 : Bid bool (zz_in_Pn 1024 1936) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1936) false piu_zz_primeb_false_1936).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1937 : Bid bool (zz_primeb 1937) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1937) (1937 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1937) (1937 - 1)%nat 13).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1937 : Bid bool (zz_in_Pn 1024 1937) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1937) false piu_zz_primeb_false_1937).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1938 : Bid bool (zz_primeb 1938) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1938) (1938 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1938) (1938 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1938 : Bid bool (zz_in_Pn 1024 1938) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1938) false piu_zz_primeb_false_1938).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1939 : Bid bool (zz_primeb 1939) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1939) (1939 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1939) (1939 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1939 : Bid bool (zz_in_Pn 1024 1939) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1939) false piu_zz_primeb_false_1939).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1940 : Bid bool (zz_primeb 1940) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1940) (1940 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1940) (1940 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1940 : Bid bool (zz_in_Pn 1024 1940) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1940) false piu_zz_primeb_false_1940).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1941 : Bid bool (zz_primeb 1941) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1941) (1941 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1941) (1941 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1941 : Bid bool (zz_in_Pn 1024 1941) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1941) false piu_zz_primeb_false_1941).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1942 : Bid bool (zz_primeb 1942) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1942) (1942 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1942) (1942 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1942 : Bid bool (zz_in_Pn 1024 1942) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1942) false piu_zz_primeb_false_1942).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1943 : Bid bool (zz_primeb 1943) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1943) (1943 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1943) (1943 - 1)%nat 29).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1943 : Bid bool (zz_in_Pn 1024 1943) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1943) false piu_zz_primeb_false_1943).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1944 : Bid bool (zz_primeb 1944) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1944) (1944 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1944) (1944 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1944 : Bid bool (zz_in_Pn 1024 1944) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1944) false piu_zz_primeb_false_1944).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1945 : Bid bool (zz_primeb 1945) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1945) (1945 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1945) (1945 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1945 : Bid bool (zz_in_Pn 1024 1945) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1945) false piu_zz_primeb_false_1945).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1946 : Bid bool (zz_primeb 1946) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1946) (1946 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1946) (1946 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1946 : Bid bool (zz_in_Pn 1024 1946) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1946) false piu_zz_primeb_false_1946).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1947 : Bid bool (zz_primeb 1947) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1947) (1947 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1947) (1947 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1947 : Bid bool (zz_in_Pn 1024 1947) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1947) false piu_zz_primeb_false_1947).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1948 : Bid bool (zz_primeb 1948) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1948) (1948 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1948) (1948 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1948 : Bid bool (zz_in_Pn 1024 1948) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1948) false piu_zz_primeb_false_1948).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1949 : BidT (zz_in_Pn 1024 1949).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1949) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1950 : Bid bool (zz_primeb 1950) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1950) (1950 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1950) (1950 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1950 : Bid bool (zz_in_Pn 1024 1950) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1950) false piu_zz_primeb_false_1950).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1951 : BidT (zz_in_Pn 1024 1951).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1951) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1952 : Bid bool (zz_primeb 1952) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1952) (1952 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1952) (1952 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1952 : Bid bool (zz_in_Pn 1024 1952) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1952) false piu_zz_primeb_false_1952).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1953 : Bid bool (zz_primeb 1953) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1953) (1953 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1953) (1953 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1953 : Bid bool (zz_in_Pn 1024 1953) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1953) false piu_zz_primeb_false_1953).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1954 : Bid bool (zz_primeb 1954) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1954) (1954 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1954) (1954 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1954 : Bid bool (zz_in_Pn 1024 1954) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1954) false piu_zz_primeb_false_1954).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1955 : Bid bool (zz_primeb 1955) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1955) (1955 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1955) (1955 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1955 : Bid bool (zz_in_Pn 1024 1955) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1955) false piu_zz_primeb_false_1955).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1956 : Bid bool (zz_primeb 1956) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1956) (1956 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1956) (1956 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1956 : Bid bool (zz_in_Pn 1024 1956) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1956) false piu_zz_primeb_false_1956).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1957 : Bid bool (zz_primeb 1957) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1957) (1957 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1957) (1957 - 1)%nat 19).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1957 : Bid bool (zz_in_Pn 1024 1957) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1957) false piu_zz_primeb_false_1957).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1958 : Bid bool (zz_primeb 1958) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1958) (1958 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1958) (1958 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1958 : Bid bool (zz_in_Pn 1024 1958) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1958) false piu_zz_primeb_false_1958).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1959 : Bid bool (zz_primeb 1959) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1959) (1959 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1959) (1959 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1959 : Bid bool (zz_in_Pn 1024 1959) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1959) false piu_zz_primeb_false_1959).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1960 : Bid bool (zz_primeb 1960) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1960) (1960 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1960) (1960 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1960 : Bid bool (zz_in_Pn 1024 1960) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1960) false piu_zz_primeb_false_1960).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1961 : Bid bool (zz_primeb 1961) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1961) (1961 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1961) (1961 - 1)%nat 37).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1961 : Bid bool (zz_in_Pn 1024 1961) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1961) false piu_zz_primeb_false_1961).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1962 : Bid bool (zz_primeb 1962) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1962) (1962 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1962) (1962 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1962 : Bid bool (zz_in_Pn 1024 1962) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1962) false piu_zz_primeb_false_1962).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1963 : Bid bool (zz_primeb 1963) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1963) (1963 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1963) (1963 - 1)%nat 13).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1963 : Bid bool (zz_in_Pn 1024 1963) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1963) false piu_zz_primeb_false_1963).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1964 : Bid bool (zz_primeb 1964) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1964) (1964 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1964) (1964 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1964 : Bid bool (zz_in_Pn 1024 1964) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1964) false piu_zz_primeb_false_1964).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1965 : Bid bool (zz_primeb 1965) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1965) (1965 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1965) (1965 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1965 : Bid bool (zz_in_Pn 1024 1965) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1965) false piu_zz_primeb_false_1965).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1966 : Bid bool (zz_primeb 1966) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1966) (1966 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1966) (1966 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1966 : Bid bool (zz_in_Pn 1024 1966) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1966) false piu_zz_primeb_false_1966).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1967 : Bid bool (zz_primeb 1967) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1967) (1967 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1967) (1967 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1967 : Bid bool (zz_in_Pn 1024 1967) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1967) false piu_zz_primeb_false_1967).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1968 : Bid bool (zz_primeb 1968) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1968) (1968 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1968) (1968 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1968 : Bid bool (zz_in_Pn 1024 1968) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1968) false piu_zz_primeb_false_1968).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1969 : Bid bool (zz_primeb 1969) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1969) (1969 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1969) (1969 - 1)%nat 11).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1969 : Bid bool (zz_in_Pn 1024 1969) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1969) false piu_zz_primeb_false_1969).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1970 : Bid bool (zz_primeb 1970) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1970) (1970 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1970) (1970 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1970 : Bid bool (zz_in_Pn 1024 1970) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1970) false piu_zz_primeb_false_1970).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1971 : Bid bool (zz_primeb 1971) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1971) (1971 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1971) (1971 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1971 : Bid bool (zz_in_Pn 1024 1971) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1971) false piu_zz_primeb_false_1971).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1972 : Bid bool (zz_primeb 1972) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1972) (1972 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1972) (1972 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1972 : Bid bool (zz_in_Pn 1024 1972) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1972) false piu_zz_primeb_false_1972).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1973 : BidT (zz_in_Pn 1024 1973).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1973) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1974 : Bid bool (zz_primeb 1974) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1974) (1974 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1974) (1974 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1974 : Bid bool (zz_in_Pn 1024 1974) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1974) false piu_zz_primeb_false_1974).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1975 : Bid bool (zz_primeb 1975) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1975) (1975 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1975) (1975 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1975 : Bid bool (zz_in_Pn 1024 1975) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1975) false piu_zz_primeb_false_1975).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1976 : Bid bool (zz_primeb 1976) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1976) (1976 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1976) (1976 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1976 : Bid bool (zz_in_Pn 1024 1976) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1976) false piu_zz_primeb_false_1976).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1977 : Bid bool (zz_primeb 1977) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1977) (1977 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1977) (1977 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1977 : Bid bool (zz_in_Pn 1024 1977) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1977) false piu_zz_primeb_false_1977).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1978 : Bid bool (zz_primeb 1978) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1978) (1978 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1978) (1978 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1978 : Bid bool (zz_in_Pn 1024 1978) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1978) false piu_zz_primeb_false_1978).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1979 : BidT (zz_in_Pn 1024 1979).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1979) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1980 : Bid bool (zz_primeb 1980) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1980) (1980 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1980) (1980 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1980 : Bid bool (zz_in_Pn 1024 1980) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1980) false piu_zz_primeb_false_1980).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1981 : Bid bool (zz_primeb 1981) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1981) (1981 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1981) (1981 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1981 : Bid bool (zz_in_Pn 1024 1981) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1981) false piu_zz_primeb_false_1981).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1982 : Bid bool (zz_primeb 1982) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1982) (1982 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1982) (1982 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1982 : Bid bool (zz_in_Pn 1024 1982) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1982) false piu_zz_primeb_false_1982).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1983 : Bid bool (zz_primeb 1983) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1983) (1983 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1983) (1983 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1983 : Bid bool (zz_in_Pn 1024 1983) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1983) false piu_zz_primeb_false_1983).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1984 : Bid bool (zz_primeb 1984) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1984) (1984 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1984) (1984 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1984 : Bid bool (zz_in_Pn 1024 1984) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1984) false piu_zz_primeb_false_1984).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1985 : Bid bool (zz_primeb 1985) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1985) (1985 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1985) (1985 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1985 : Bid bool (zz_in_Pn 1024 1985) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1985) false piu_zz_primeb_false_1985).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1986 : Bid bool (zz_primeb 1986) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1986) (1986 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1986) (1986 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1986 : Bid bool (zz_in_Pn 1024 1986) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1986) false piu_zz_primeb_false_1986).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1987 : BidT (zz_in_Pn 1024 1987).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1987) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1988 : Bid bool (zz_primeb 1988) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1988) (1988 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1988) (1988 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1988 : Bid bool (zz_in_Pn 1024 1988) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1988) false piu_zz_primeb_false_1988).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1989 : Bid bool (zz_primeb 1989) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1989) (1989 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1989) (1989 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1989 : Bid bool (zz_in_Pn 1024 1989) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1989) false piu_zz_primeb_false_1989).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1990 : Bid bool (zz_primeb 1990) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1990) (1990 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1990) (1990 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1990 : Bid bool (zz_in_Pn 1024 1990) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1990) false piu_zz_primeb_false_1990).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1991 : Bid bool (zz_primeb 1991) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1991) (1991 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1991) (1991 - 1)%nat 11).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1991 : Bid bool (zz_in_Pn 1024 1991) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1991) false piu_zz_primeb_false_1991).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1992 : Bid bool (zz_primeb 1992) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1992) (1992 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1992) (1992 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1992 : Bid bool (zz_in_Pn 1024 1992) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1992) false piu_zz_primeb_false_1992).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1993 : BidT (zz_in_Pn 1024 1993).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1993) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1994 : Bid bool (zz_primeb 1994) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1994) (1994 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1994) (1994 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1994 : Bid bool (zz_in_Pn 1024 1994) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1994) false piu_zz_primeb_false_1994).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1995 : Bid bool (zz_primeb 1995) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1995) (1995 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1995) (1995 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1995 : Bid bool (zz_in_Pn 1024 1995) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1995) false piu_zz_primeb_false_1995).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1996 : Bid bool (zz_primeb 1996) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1996) (1996 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1996) (1996 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1996 : Bid bool (zz_in_Pn 1024 1996) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1996) false piu_zz_primeb_false_1996).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1997 : BidT (zz_in_Pn 1024 1997).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1997) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1998 : Bid bool (zz_primeb 1998) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1998) (1998 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1998) (1998 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_1998 : Bid bool (zz_in_Pn 1024 1998) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1998) false piu_zz_primeb_false_1998).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1999 : BidT (zz_in_Pn 1024 1999).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1999) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2000 : Bid bool (zz_primeb 2000) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2000) (2000 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2000) (2000 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2000 : Bid bool (zz_in_Pn 1024 2000) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2000) false piu_zz_primeb_false_2000).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2001 : Bid bool (zz_primeb 2001) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2001) (2001 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2001) (2001 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2001 : Bid bool (zz_in_Pn 1024 2001) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2001) false piu_zz_primeb_false_2001).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2002 : Bid bool (zz_primeb 2002) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2002) (2002 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2002) (2002 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2002 : Bid bool (zz_in_Pn 1024 2002) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2002) false piu_zz_primeb_false_2002).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_2003 : BidT (zz_in_Pn 1024 2003).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 2003) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2004 : Bid bool (zz_primeb 2004) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2004) (2004 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2004) (2004 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2004 : Bid bool (zz_in_Pn 1024 2004) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2004) false piu_zz_primeb_false_2004).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2005 : Bid bool (zz_primeb 2005) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2005) (2005 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2005) (2005 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2005 : Bid bool (zz_in_Pn 1024 2005) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2005) false piu_zz_primeb_false_2005).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2006 : Bid bool (zz_primeb 2006) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2006) (2006 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2006) (2006 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2006 : Bid bool (zz_in_Pn 1024 2006) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2006) false piu_zz_primeb_false_2006).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2007 : Bid bool (zz_primeb 2007) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2007) (2007 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2007) (2007 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2007 : Bid bool (zz_in_Pn 1024 2007) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2007) false piu_zz_primeb_false_2007).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2008 : Bid bool (zz_primeb 2008) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2008) (2008 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2008) (2008 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2008 : Bid bool (zz_in_Pn 1024 2008) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2008) false piu_zz_primeb_false_2008).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2009 : Bid bool (zz_primeb 2009) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2009) (2009 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2009) (2009 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2009 : Bid bool (zz_in_Pn 1024 2009) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2009) false piu_zz_primeb_false_2009).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2010 : Bid bool (zz_primeb 2010) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2010) (2010 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2010) (2010 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2010 : Bid bool (zz_in_Pn 1024 2010) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2010) false piu_zz_primeb_false_2010).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_2011 : BidT (zz_in_Pn 1024 2011).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 2011) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2012 : Bid bool (zz_primeb 2012) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2012) (2012 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2012) (2012 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2012 : Bid bool (zz_in_Pn 1024 2012) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2012) false piu_zz_primeb_false_2012).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2013 : Bid bool (zz_primeb 2013) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2013) (2013 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2013) (2013 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2013 : Bid bool (zz_in_Pn 1024 2013) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2013) false piu_zz_primeb_false_2013).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2014 : Bid bool (zz_primeb 2014) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2014) (2014 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2014) (2014 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2014 : Bid bool (zz_in_Pn 1024 2014) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2014) false piu_zz_primeb_false_2014).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2015 : Bid bool (zz_primeb 2015) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2015) (2015 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2015) (2015 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2015 : Bid bool (zz_in_Pn 1024 2015) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2015) false piu_zz_primeb_false_2015).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2016 : Bid bool (zz_primeb 2016) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2016) (2016 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2016) (2016 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2016 : Bid bool (zz_in_Pn 1024 2016) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2016) false piu_zz_primeb_false_2016).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_2017 : BidT (zz_in_Pn 1024 2017).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 2017) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2018 : Bid bool (zz_primeb 2018) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2018) (2018 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2018) (2018 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2018 : Bid bool (zz_in_Pn 1024 2018) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2018) false piu_zz_primeb_false_2018).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2019 : Bid bool (zz_primeb 2019) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2019) (2019 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2019) (2019 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2019 : Bid bool (zz_in_Pn 1024 2019) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2019) false piu_zz_primeb_false_2019).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2020 : Bid bool (zz_primeb 2020) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2020) (2020 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2020) (2020 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2020 : Bid bool (zz_in_Pn 1024 2020) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2020) false piu_zz_primeb_false_2020).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2021 : Bid bool (zz_primeb 2021) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2021) (2021 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2021) (2021 - 1)%nat 43).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2021 : Bid bool (zz_in_Pn 1024 2021) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2021) false piu_zz_primeb_false_2021).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2022 : Bid bool (zz_primeb 2022) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2022) (2022 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2022) (2022 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2022 : Bid bool (zz_in_Pn 1024 2022) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2022) false piu_zz_primeb_false_2022).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2023 : Bid bool (zz_primeb 2023) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2023) (2023 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2023) (2023 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2023 : Bid bool (zz_in_Pn 1024 2023) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2023) false piu_zz_primeb_false_2023).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2024 : Bid bool (zz_primeb 2024) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2024) (2024 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2024) (2024 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2024 : Bid bool (zz_in_Pn 1024 2024) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2024) false piu_zz_primeb_false_2024).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2025 : Bid bool (zz_primeb 2025) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2025) (2025 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2025) (2025 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2025 : Bid bool (zz_in_Pn 1024 2025) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2025) false piu_zz_primeb_false_2025).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2026 : Bid bool (zz_primeb 2026) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2026) (2026 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2026) (2026 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2026 : Bid bool (zz_in_Pn 1024 2026) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2026) false piu_zz_primeb_false_2026).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_2027 : BidT (zz_in_Pn 1024 2027).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 2027) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2028 : Bid bool (zz_primeb 2028) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2028) (2028 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2028) (2028 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2028 : Bid bool (zz_in_Pn 1024 2028) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2028) false piu_zz_primeb_false_2028).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_2029 : BidT (zz_in_Pn 1024 2029).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 2029) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2030 : Bid bool (zz_primeb 2030) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2030) (2030 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2030) (2030 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2030 : Bid bool (zz_in_Pn 1024 2030) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2030) false piu_zz_primeb_false_2030).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2031 : Bid bool (zz_primeb 2031) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2031) (2031 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2031) (2031 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2031 : Bid bool (zz_in_Pn 1024 2031) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2031) false piu_zz_primeb_false_2031).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2032 : Bid bool (zz_primeb 2032) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2032) (2032 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2032) (2032 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2032 : Bid bool (zz_in_Pn 1024 2032) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2032) false piu_zz_primeb_false_2032).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2033 : Bid bool (zz_primeb 2033) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2033) (2033 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2033) (2033 - 1)%nat 19).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2033 : Bid bool (zz_in_Pn 1024 2033) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2033) false piu_zz_primeb_false_2033).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2034 : Bid bool (zz_primeb 2034) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2034) (2034 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2034) (2034 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2034 : Bid bool (zz_in_Pn 1024 2034) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2034) false piu_zz_primeb_false_2034).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2035 : Bid bool (zz_primeb 2035) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2035) (2035 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2035) (2035 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2035 : Bid bool (zz_in_Pn 1024 2035) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2035) false piu_zz_primeb_false_2035).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2036 : Bid bool (zz_primeb 2036) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2036) (2036 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2036) (2036 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2036 : Bid bool (zz_in_Pn 1024 2036) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2036) false piu_zz_primeb_false_2036).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2037 : Bid bool (zz_primeb 2037) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2037) (2037 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2037) (2037 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2037 : Bid bool (zz_in_Pn 1024 2037) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2037) false piu_zz_primeb_false_2037).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2038 : Bid bool (zz_primeb 2038) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2038) (2038 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2038) (2038 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2038 : Bid bool (zz_in_Pn 1024 2038) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2038) false piu_zz_primeb_false_2038).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_2039 : BidT (zz_in_Pn 1024 2039).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 2039) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2040 : Bid bool (zz_primeb 2040) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2040) (2040 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2040) (2040 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2040 : Bid bool (zz_in_Pn 1024 2040) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2040) false piu_zz_primeb_false_2040).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2041 : Bid bool (zz_primeb 2041) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2041) (2041 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2041) (2041 - 1)%nat 13).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2041 : Bid bool (zz_in_Pn 1024 2041) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2041) false piu_zz_primeb_false_2041).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2042 : Bid bool (zz_primeb 2042) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2042) (2042 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2042) (2042 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2042 : Bid bool (zz_in_Pn 1024 2042) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2042) false piu_zz_primeb_false_2042).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2043 : Bid bool (zz_primeb 2043) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2043) (2043 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2043) (2043 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2043 : Bid bool (zz_in_Pn 1024 2043) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2043) false piu_zz_primeb_false_2043).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2044 : Bid bool (zz_primeb 2044) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2044) (2044 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2044) (2044 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2044 : Bid bool (zz_in_Pn 1024 2044) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2044) false piu_zz_primeb_false_2044).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2045 : Bid bool (zz_primeb 2045) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2045) (2045 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2045) (2045 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2045 : Bid bool (zz_in_Pn 1024 2045) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2045) false piu_zz_primeb_false_2045).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2046 : Bid bool (zz_primeb 2046) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2046) (2046 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2046) (2046 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2046 : Bid bool (zz_in_Pn 1024 2046) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2046) false piu_zz_primeb_false_2046).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2047 : Bid bool (zz_primeb 2047) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2047) (2047 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2047) (2047 - 1)%nat 23).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2047 : Bid bool (zz_in_Pn 1024 2047) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2047) false piu_zz_primeb_false_2047).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_2048 : Bid bool (zz_primeb 2048) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 2048) (2048 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 2048) (2048 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_2048 : Bid bool (zz_in_Pn 1024 2048) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 2048) false piu_zz_primeb_false_2048).
  reflexivity.
Defined.

(* ==================================================================== *)
(* Section T2: assumption audit (the 957 verdict lemmas of this piece)   *)
(* ==================================================================== *)

Print Assumptions piu_zz_primeb_false_1537.
Print Assumptions piu_zz_inPn_1024_1537.
Print Assumptions piu_zz_primeb_false_1538.
Print Assumptions piu_zz_inPn_1024_1538.
Print Assumptions piu_zz_primeb_false_1539.
Print Assumptions piu_zz_inPn_1024_1539.
Print Assumptions piu_zz_primeb_false_1540.
Print Assumptions piu_zz_inPn_1024_1540.
Print Assumptions piu_zz_primeb_false_1541.
Print Assumptions piu_zz_inPn_1024_1541.
Print Assumptions piu_zz_primeb_false_1542.
Print Assumptions piu_zz_inPn_1024_1542.
Print Assumptions piu_zz_inPn_1024_1543.
Print Assumptions piu_zz_primeb_false_1544.
Print Assumptions piu_zz_inPn_1024_1544.
Print Assumptions piu_zz_primeb_false_1545.
Print Assumptions piu_zz_inPn_1024_1545.
Print Assumptions piu_zz_primeb_false_1546.
Print Assumptions piu_zz_inPn_1024_1546.
Print Assumptions piu_zz_primeb_false_1547.
Print Assumptions piu_zz_inPn_1024_1547.
Print Assumptions piu_zz_primeb_false_1548.
Print Assumptions piu_zz_inPn_1024_1548.
Print Assumptions piu_zz_inPn_1024_1549.
Print Assumptions piu_zz_primeb_false_1550.
Print Assumptions piu_zz_inPn_1024_1550.
Print Assumptions piu_zz_primeb_false_1551.
Print Assumptions piu_zz_inPn_1024_1551.
Print Assumptions piu_zz_primeb_false_1552.
Print Assumptions piu_zz_inPn_1024_1552.
Print Assumptions piu_zz_inPn_1024_1553.
Print Assumptions piu_zz_primeb_false_1554.
Print Assumptions piu_zz_inPn_1024_1554.
Print Assumptions piu_zz_primeb_false_1555.
Print Assumptions piu_zz_inPn_1024_1555.
Print Assumptions piu_zz_primeb_false_1556.
Print Assumptions piu_zz_inPn_1024_1556.
Print Assumptions piu_zz_primeb_false_1557.
Print Assumptions piu_zz_inPn_1024_1557.
Print Assumptions piu_zz_primeb_false_1558.
Print Assumptions piu_zz_inPn_1024_1558.
Print Assumptions piu_zz_inPn_1024_1559.
Print Assumptions piu_zz_primeb_false_1560.
Print Assumptions piu_zz_inPn_1024_1560.
Print Assumptions piu_zz_primeb_false_1561.
Print Assumptions piu_zz_inPn_1024_1561.
Print Assumptions piu_zz_primeb_false_1562.
Print Assumptions piu_zz_inPn_1024_1562.
Print Assumptions piu_zz_primeb_false_1563.
Print Assumptions piu_zz_inPn_1024_1563.
Print Assumptions piu_zz_primeb_false_1564.
Print Assumptions piu_zz_inPn_1024_1564.
Print Assumptions piu_zz_primeb_false_1565.
Print Assumptions piu_zz_inPn_1024_1565.
Print Assumptions piu_zz_primeb_false_1566.
Print Assumptions piu_zz_inPn_1024_1566.
Print Assumptions piu_zz_inPn_1024_1567.
Print Assumptions piu_zz_primeb_false_1568.
Print Assumptions piu_zz_inPn_1024_1568.
Print Assumptions piu_zz_primeb_false_1569.
Print Assumptions piu_zz_inPn_1024_1569.
Print Assumptions piu_zz_primeb_false_1570.
Print Assumptions piu_zz_inPn_1024_1570.
Print Assumptions piu_zz_inPn_1024_1571.
Print Assumptions piu_zz_primeb_false_1572.
Print Assumptions piu_zz_inPn_1024_1572.
Print Assumptions piu_zz_primeb_false_1573.
Print Assumptions piu_zz_inPn_1024_1573.
Print Assumptions piu_zz_primeb_false_1574.
Print Assumptions piu_zz_inPn_1024_1574.
Print Assumptions piu_zz_primeb_false_1575.
Print Assumptions piu_zz_inPn_1024_1575.
Print Assumptions piu_zz_primeb_false_1576.
Print Assumptions piu_zz_inPn_1024_1576.
Print Assumptions piu_zz_primeb_false_1577.
Print Assumptions piu_zz_inPn_1024_1577.
Print Assumptions piu_zz_primeb_false_1578.
Print Assumptions piu_zz_inPn_1024_1578.
Print Assumptions piu_zz_inPn_1024_1579.
Print Assumptions piu_zz_primeb_false_1580.
Print Assumptions piu_zz_inPn_1024_1580.
Print Assumptions piu_zz_primeb_false_1581.
Print Assumptions piu_zz_inPn_1024_1581.
Print Assumptions piu_zz_primeb_false_1582.
Print Assumptions piu_zz_inPn_1024_1582.
Print Assumptions piu_zz_inPn_1024_1583.
Print Assumptions piu_zz_primeb_false_1584.
Print Assumptions piu_zz_inPn_1024_1584.
Print Assumptions piu_zz_primeb_false_1585.
Print Assumptions piu_zz_inPn_1024_1585.
Print Assumptions piu_zz_primeb_false_1586.
Print Assumptions piu_zz_inPn_1024_1586.
Print Assumptions piu_zz_primeb_false_1587.
Print Assumptions piu_zz_inPn_1024_1587.
Print Assumptions piu_zz_primeb_false_1588.
Print Assumptions piu_zz_inPn_1024_1588.
Print Assumptions piu_zz_primeb_false_1589.
Print Assumptions piu_zz_inPn_1024_1589.
Print Assumptions piu_zz_primeb_false_1590.
Print Assumptions piu_zz_inPn_1024_1590.
Print Assumptions piu_zz_primeb_false_1591.
Print Assumptions piu_zz_inPn_1024_1591.
Print Assumptions piu_zz_primeb_false_1592.
Print Assumptions piu_zz_inPn_1024_1592.
Print Assumptions piu_zz_primeb_false_1593.
Print Assumptions piu_zz_inPn_1024_1593.
Print Assumptions piu_zz_primeb_false_1594.
Print Assumptions piu_zz_inPn_1024_1594.
Print Assumptions piu_zz_primeb_false_1595.
Print Assumptions piu_zz_inPn_1024_1595.
Print Assumptions piu_zz_primeb_false_1596.
Print Assumptions piu_zz_inPn_1024_1596.
Print Assumptions piu_zz_inPn_1024_1597.
Print Assumptions piu_zz_primeb_false_1598.
Print Assumptions piu_zz_inPn_1024_1598.
Print Assumptions piu_zz_primeb_false_1599.
Print Assumptions piu_zz_inPn_1024_1599.
Print Assumptions piu_zz_primeb_false_1600.
Print Assumptions piu_zz_inPn_1024_1600.
Print Assumptions piu_zz_inPn_1024_1601.
Print Assumptions piu_zz_primeb_false_1602.
Print Assumptions piu_zz_inPn_1024_1602.
Print Assumptions piu_zz_primeb_false_1603.
Print Assumptions piu_zz_inPn_1024_1603.
Print Assumptions piu_zz_primeb_false_1604.
Print Assumptions piu_zz_inPn_1024_1604.
Print Assumptions piu_zz_primeb_false_1605.
Print Assumptions piu_zz_inPn_1024_1605.
Print Assumptions piu_zz_primeb_false_1606.
Print Assumptions piu_zz_inPn_1024_1606.
Print Assumptions piu_zz_inPn_1024_1607.
Print Assumptions piu_zz_primeb_false_1608.
Print Assumptions piu_zz_inPn_1024_1608.
Print Assumptions piu_zz_inPn_1024_1609.
Print Assumptions piu_zz_primeb_false_1610.
Print Assumptions piu_zz_inPn_1024_1610.
Print Assumptions piu_zz_primeb_false_1611.
Print Assumptions piu_zz_inPn_1024_1611.
Print Assumptions piu_zz_primeb_false_1612.
Print Assumptions piu_zz_inPn_1024_1612.
Print Assumptions piu_zz_inPn_1024_1613.
Print Assumptions piu_zz_primeb_false_1614.
Print Assumptions piu_zz_inPn_1024_1614.
Print Assumptions piu_zz_primeb_false_1615.
Print Assumptions piu_zz_inPn_1024_1615.
Print Assumptions piu_zz_primeb_false_1616.
Print Assumptions piu_zz_inPn_1024_1616.
Print Assumptions piu_zz_primeb_false_1617.
Print Assumptions piu_zz_inPn_1024_1617.
Print Assumptions piu_zz_primeb_false_1618.
Print Assumptions piu_zz_inPn_1024_1618.
Print Assumptions piu_zz_inPn_1024_1619.
Print Assumptions piu_zz_primeb_false_1620.
Print Assumptions piu_zz_inPn_1024_1620.
Print Assumptions piu_zz_inPn_1024_1621.
Print Assumptions piu_zz_primeb_false_1622.
Print Assumptions piu_zz_inPn_1024_1622.
Print Assumptions piu_zz_primeb_false_1623.
Print Assumptions piu_zz_inPn_1024_1623.
Print Assumptions piu_zz_primeb_false_1624.
Print Assumptions piu_zz_inPn_1024_1624.
Print Assumptions piu_zz_primeb_false_1625.
Print Assumptions piu_zz_inPn_1024_1625.
Print Assumptions piu_zz_primeb_false_1626.
Print Assumptions piu_zz_inPn_1024_1626.
Print Assumptions piu_zz_inPn_1024_1627.
Print Assumptions piu_zz_primeb_false_1628.
Print Assumptions piu_zz_inPn_1024_1628.
Print Assumptions piu_zz_primeb_false_1629.
Print Assumptions piu_zz_inPn_1024_1629.
Print Assumptions piu_zz_primeb_false_1630.
Print Assumptions piu_zz_inPn_1024_1630.
Print Assumptions piu_zz_primeb_false_1631.
Print Assumptions piu_zz_inPn_1024_1631.
Print Assumptions piu_zz_primeb_false_1632.
Print Assumptions piu_zz_inPn_1024_1632.
Print Assumptions piu_zz_primeb_false_1633.
Print Assumptions piu_zz_inPn_1024_1633.
Print Assumptions piu_zz_primeb_false_1634.
Print Assumptions piu_zz_inPn_1024_1634.
Print Assumptions piu_zz_primeb_false_1635.
Print Assumptions piu_zz_inPn_1024_1635.
Print Assumptions piu_zz_primeb_false_1636.
Print Assumptions piu_zz_inPn_1024_1636.
Print Assumptions piu_zz_inPn_1024_1637.
Print Assumptions piu_zz_primeb_false_1638.
Print Assumptions piu_zz_inPn_1024_1638.
Print Assumptions piu_zz_primeb_false_1639.
Print Assumptions piu_zz_inPn_1024_1639.
Print Assumptions piu_zz_primeb_false_1640.
Print Assumptions piu_zz_inPn_1024_1640.
Print Assumptions piu_zz_primeb_false_1641.
Print Assumptions piu_zz_inPn_1024_1641.
Print Assumptions piu_zz_primeb_false_1642.
Print Assumptions piu_zz_inPn_1024_1642.
Print Assumptions piu_zz_primeb_false_1643.
Print Assumptions piu_zz_inPn_1024_1643.
Print Assumptions piu_zz_primeb_false_1644.
Print Assumptions piu_zz_inPn_1024_1644.
Print Assumptions piu_zz_primeb_false_1645.
Print Assumptions piu_zz_inPn_1024_1645.
Print Assumptions piu_zz_primeb_false_1646.
Print Assumptions piu_zz_inPn_1024_1646.
Print Assumptions piu_zz_primeb_false_1647.
Print Assumptions piu_zz_inPn_1024_1647.
Print Assumptions piu_zz_primeb_false_1648.
Print Assumptions piu_zz_inPn_1024_1648.
Print Assumptions piu_zz_primeb_false_1649.
Print Assumptions piu_zz_inPn_1024_1649.
Print Assumptions piu_zz_primeb_false_1650.
Print Assumptions piu_zz_inPn_1024_1650.
Print Assumptions piu_zz_primeb_false_1651.
Print Assumptions piu_zz_inPn_1024_1651.
Print Assumptions piu_zz_primeb_false_1652.
Print Assumptions piu_zz_inPn_1024_1652.
Print Assumptions piu_zz_primeb_false_1653.
Print Assumptions piu_zz_inPn_1024_1653.
Print Assumptions piu_zz_primeb_false_1654.
Print Assumptions piu_zz_inPn_1024_1654.
Print Assumptions piu_zz_primeb_false_1655.
Print Assumptions piu_zz_inPn_1024_1655.
Print Assumptions piu_zz_primeb_false_1656.
Print Assumptions piu_zz_inPn_1024_1656.
Print Assumptions piu_zz_inPn_1024_1657.
Print Assumptions piu_zz_primeb_false_1658.
Print Assumptions piu_zz_inPn_1024_1658.
Print Assumptions piu_zz_primeb_false_1659.
Print Assumptions piu_zz_inPn_1024_1659.
Print Assumptions piu_zz_primeb_false_1660.
Print Assumptions piu_zz_inPn_1024_1660.
Print Assumptions piu_zz_primeb_false_1661.
Print Assumptions piu_zz_inPn_1024_1661.
Print Assumptions piu_zz_primeb_false_1662.
Print Assumptions piu_zz_inPn_1024_1662.
Print Assumptions piu_zz_inPn_1024_1663.
Print Assumptions piu_zz_primeb_false_1664.
Print Assumptions piu_zz_inPn_1024_1664.
Print Assumptions piu_zz_primeb_false_1665.
Print Assumptions piu_zz_inPn_1024_1665.
Print Assumptions piu_zz_primeb_false_1666.
Print Assumptions piu_zz_inPn_1024_1666.
Print Assumptions piu_zz_inPn_1024_1667.
Print Assumptions piu_zz_primeb_false_1668.
Print Assumptions piu_zz_inPn_1024_1668.
Print Assumptions piu_zz_inPn_1024_1669.
Print Assumptions piu_zz_primeb_false_1670.
Print Assumptions piu_zz_inPn_1024_1670.
Print Assumptions piu_zz_primeb_false_1671.
Print Assumptions piu_zz_inPn_1024_1671.
Print Assumptions piu_zz_primeb_false_1672.
Print Assumptions piu_zz_inPn_1024_1672.
Print Assumptions piu_zz_primeb_false_1673.
Print Assumptions piu_zz_inPn_1024_1673.
Print Assumptions piu_zz_primeb_false_1674.
Print Assumptions piu_zz_inPn_1024_1674.
Print Assumptions piu_zz_primeb_false_1675.
Print Assumptions piu_zz_inPn_1024_1675.
Print Assumptions piu_zz_primeb_false_1676.
Print Assumptions piu_zz_inPn_1024_1676.
Print Assumptions piu_zz_primeb_false_1677.
Print Assumptions piu_zz_inPn_1024_1677.
Print Assumptions piu_zz_primeb_false_1678.
Print Assumptions piu_zz_inPn_1024_1678.
Print Assumptions piu_zz_primeb_false_1679.
Print Assumptions piu_zz_inPn_1024_1679.
Print Assumptions piu_zz_primeb_false_1680.
Print Assumptions piu_zz_inPn_1024_1680.
Print Assumptions piu_zz_primeb_false_1681.
Print Assumptions piu_zz_inPn_1024_1681.
Print Assumptions piu_zz_primeb_false_1682.
Print Assumptions piu_zz_inPn_1024_1682.
Print Assumptions piu_zz_primeb_false_1683.
Print Assumptions piu_zz_inPn_1024_1683.
Print Assumptions piu_zz_primeb_false_1684.
Print Assumptions piu_zz_inPn_1024_1684.
Print Assumptions piu_zz_primeb_false_1685.
Print Assumptions piu_zz_inPn_1024_1685.
Print Assumptions piu_zz_primeb_false_1686.
Print Assumptions piu_zz_inPn_1024_1686.
Print Assumptions piu_zz_primeb_false_1687.
Print Assumptions piu_zz_inPn_1024_1687.
Print Assumptions piu_zz_primeb_false_1688.
Print Assumptions piu_zz_inPn_1024_1688.
Print Assumptions piu_zz_primeb_false_1689.
Print Assumptions piu_zz_inPn_1024_1689.
Print Assumptions piu_zz_primeb_false_1690.
Print Assumptions piu_zz_inPn_1024_1690.
Print Assumptions piu_zz_primeb_false_1691.
Print Assumptions piu_zz_inPn_1024_1691.
Print Assumptions piu_zz_primeb_false_1692.
Print Assumptions piu_zz_inPn_1024_1692.
Print Assumptions piu_zz_inPn_1024_1693.
Print Assumptions piu_zz_primeb_false_1694.
Print Assumptions piu_zz_inPn_1024_1694.
Print Assumptions piu_zz_primeb_false_1695.
Print Assumptions piu_zz_inPn_1024_1695.
Print Assumptions piu_zz_primeb_false_1696.
Print Assumptions piu_zz_inPn_1024_1696.
Print Assumptions piu_zz_inPn_1024_1697.
Print Assumptions piu_zz_primeb_false_1698.
Print Assumptions piu_zz_inPn_1024_1698.
Print Assumptions piu_zz_inPn_1024_1699.
Print Assumptions piu_zz_primeb_false_1700.
Print Assumptions piu_zz_inPn_1024_1700.
Print Assumptions piu_zz_primeb_false_1701.
Print Assumptions piu_zz_inPn_1024_1701.
Print Assumptions piu_zz_primeb_false_1702.
Print Assumptions piu_zz_inPn_1024_1702.
Print Assumptions piu_zz_primeb_false_1703.
Print Assumptions piu_zz_inPn_1024_1703.
Print Assumptions piu_zz_primeb_false_1704.
Print Assumptions piu_zz_inPn_1024_1704.
Print Assumptions piu_zz_primeb_false_1705.
Print Assumptions piu_zz_inPn_1024_1705.
Print Assumptions piu_zz_primeb_false_1706.
Print Assumptions piu_zz_inPn_1024_1706.
Print Assumptions piu_zz_primeb_false_1707.
Print Assumptions piu_zz_inPn_1024_1707.
Print Assumptions piu_zz_primeb_false_1708.
Print Assumptions piu_zz_inPn_1024_1708.
Print Assumptions piu_zz_inPn_1024_1709.
Print Assumptions piu_zz_primeb_false_1710.
Print Assumptions piu_zz_inPn_1024_1710.
Print Assumptions piu_zz_primeb_false_1711.
Print Assumptions piu_zz_inPn_1024_1711.
Print Assumptions piu_zz_primeb_false_1712.
Print Assumptions piu_zz_inPn_1024_1712.
Print Assumptions piu_zz_primeb_false_1713.
Print Assumptions piu_zz_inPn_1024_1713.
Print Assumptions piu_zz_primeb_false_1714.
Print Assumptions piu_zz_inPn_1024_1714.
Print Assumptions piu_zz_primeb_false_1715.
Print Assumptions piu_zz_inPn_1024_1715.
Print Assumptions piu_zz_primeb_false_1716.
Print Assumptions piu_zz_inPn_1024_1716.
Print Assumptions piu_zz_primeb_false_1717.
Print Assumptions piu_zz_inPn_1024_1717.
Print Assumptions piu_zz_primeb_false_1718.
Print Assumptions piu_zz_inPn_1024_1718.
Print Assumptions piu_zz_primeb_false_1719.
Print Assumptions piu_zz_inPn_1024_1719.
Print Assumptions piu_zz_primeb_false_1720.
Print Assumptions piu_zz_inPn_1024_1720.
Print Assumptions piu_zz_inPn_1024_1721.
Print Assumptions piu_zz_primeb_false_1722.
Print Assumptions piu_zz_inPn_1024_1722.
Print Assumptions piu_zz_inPn_1024_1723.
Print Assumptions piu_zz_primeb_false_1724.
Print Assumptions piu_zz_inPn_1024_1724.
Print Assumptions piu_zz_primeb_false_1725.
Print Assumptions piu_zz_inPn_1024_1725.
Print Assumptions piu_zz_primeb_false_1726.
Print Assumptions piu_zz_inPn_1024_1726.
Print Assumptions piu_zz_primeb_false_1727.
Print Assumptions piu_zz_inPn_1024_1727.
Print Assumptions piu_zz_primeb_false_1728.
Print Assumptions piu_zz_inPn_1024_1728.
Print Assumptions piu_zz_primeb_false_1729.
Print Assumptions piu_zz_inPn_1024_1729.
Print Assumptions piu_zz_primeb_false_1730.
Print Assumptions piu_zz_inPn_1024_1730.
Print Assumptions piu_zz_primeb_false_1731.
Print Assumptions piu_zz_inPn_1024_1731.
Print Assumptions piu_zz_primeb_false_1732.
Print Assumptions piu_zz_inPn_1024_1732.
Print Assumptions piu_zz_inPn_1024_1733.
Print Assumptions piu_zz_primeb_false_1734.
Print Assumptions piu_zz_inPn_1024_1734.
Print Assumptions piu_zz_primeb_false_1735.
Print Assumptions piu_zz_inPn_1024_1735.
Print Assumptions piu_zz_primeb_false_1736.
Print Assumptions piu_zz_inPn_1024_1736.
Print Assumptions piu_zz_primeb_false_1737.
Print Assumptions piu_zz_inPn_1024_1737.
Print Assumptions piu_zz_primeb_false_1738.
Print Assumptions piu_zz_inPn_1024_1738.
Print Assumptions piu_zz_primeb_false_1739.
Print Assumptions piu_zz_inPn_1024_1739.
Print Assumptions piu_zz_primeb_false_1740.
Print Assumptions piu_zz_inPn_1024_1740.
Print Assumptions piu_zz_inPn_1024_1741.
Print Assumptions piu_zz_primeb_false_1742.
Print Assumptions piu_zz_inPn_1024_1742.
Print Assumptions piu_zz_primeb_false_1743.
Print Assumptions piu_zz_inPn_1024_1743.
Print Assumptions piu_zz_primeb_false_1744.
Print Assumptions piu_zz_inPn_1024_1744.
Print Assumptions piu_zz_primeb_false_1745.
Print Assumptions piu_zz_inPn_1024_1745.
Print Assumptions piu_zz_primeb_false_1746.
Print Assumptions piu_zz_inPn_1024_1746.
Print Assumptions piu_zz_inPn_1024_1747.
Print Assumptions piu_zz_primeb_false_1748.
Print Assumptions piu_zz_inPn_1024_1748.
Print Assumptions piu_zz_primeb_false_1749.
Print Assumptions piu_zz_inPn_1024_1749.
Print Assumptions piu_zz_primeb_false_1750.
Print Assumptions piu_zz_inPn_1024_1750.
Print Assumptions piu_zz_primeb_false_1751.
Print Assumptions piu_zz_inPn_1024_1751.
Print Assumptions piu_zz_primeb_false_1752.
Print Assumptions piu_zz_inPn_1024_1752.
Print Assumptions piu_zz_inPn_1024_1753.
Print Assumptions piu_zz_primeb_false_1754.
Print Assumptions piu_zz_inPn_1024_1754.
Print Assumptions piu_zz_primeb_false_1755.
Print Assumptions piu_zz_inPn_1024_1755.
Print Assumptions piu_zz_primeb_false_1756.
Print Assumptions piu_zz_inPn_1024_1756.
Print Assumptions piu_zz_primeb_false_1757.
Print Assumptions piu_zz_inPn_1024_1757.
Print Assumptions piu_zz_primeb_false_1758.
Print Assumptions piu_zz_inPn_1024_1758.
Print Assumptions piu_zz_inPn_1024_1759.
Print Assumptions piu_zz_primeb_false_1760.
Print Assumptions piu_zz_inPn_1024_1760.
Print Assumptions piu_zz_primeb_false_1761.
Print Assumptions piu_zz_inPn_1024_1761.
Print Assumptions piu_zz_primeb_false_1762.
Print Assumptions piu_zz_inPn_1024_1762.
Print Assumptions piu_zz_primeb_false_1763.
Print Assumptions piu_zz_inPn_1024_1763.
Print Assumptions piu_zz_primeb_false_1764.
Print Assumptions piu_zz_inPn_1024_1764.
Print Assumptions piu_zz_primeb_false_1765.
Print Assumptions piu_zz_inPn_1024_1765.
Print Assumptions piu_zz_primeb_false_1766.
Print Assumptions piu_zz_inPn_1024_1766.
Print Assumptions piu_zz_primeb_false_1767.
Print Assumptions piu_zz_inPn_1024_1767.
Print Assumptions piu_zz_primeb_false_1768.
Print Assumptions piu_zz_inPn_1024_1768.
Print Assumptions piu_zz_primeb_false_1769.
Print Assumptions piu_zz_inPn_1024_1769.
Print Assumptions piu_zz_primeb_false_1770.
Print Assumptions piu_zz_inPn_1024_1770.
Print Assumptions piu_zz_primeb_false_1771.
Print Assumptions piu_zz_inPn_1024_1771.
Print Assumptions piu_zz_primeb_false_1772.
Print Assumptions piu_zz_inPn_1024_1772.
Print Assumptions piu_zz_primeb_false_1773.
Print Assumptions piu_zz_inPn_1024_1773.
Print Assumptions piu_zz_primeb_false_1774.
Print Assumptions piu_zz_inPn_1024_1774.
Print Assumptions piu_zz_primeb_false_1775.
Print Assumptions piu_zz_inPn_1024_1775.
Print Assumptions piu_zz_primeb_false_1776.
Print Assumptions piu_zz_inPn_1024_1776.
Print Assumptions piu_zz_inPn_1024_1777.
Print Assumptions piu_zz_primeb_false_1778.
Print Assumptions piu_zz_inPn_1024_1778.
Print Assumptions piu_zz_primeb_false_1779.
Print Assumptions piu_zz_inPn_1024_1779.
Print Assumptions piu_zz_primeb_false_1780.
Print Assumptions piu_zz_inPn_1024_1780.
Print Assumptions piu_zz_primeb_false_1781.
Print Assumptions piu_zz_inPn_1024_1781.
Print Assumptions piu_zz_primeb_false_1782.
Print Assumptions piu_zz_inPn_1024_1782.
Print Assumptions piu_zz_inPn_1024_1783.
Print Assumptions piu_zz_primeb_false_1784.
Print Assumptions piu_zz_inPn_1024_1784.
Print Assumptions piu_zz_primeb_false_1785.
Print Assumptions piu_zz_inPn_1024_1785.
Print Assumptions piu_zz_primeb_false_1786.
Print Assumptions piu_zz_inPn_1024_1786.
Print Assumptions piu_zz_inPn_1024_1787.
Print Assumptions piu_zz_primeb_false_1788.
Print Assumptions piu_zz_inPn_1024_1788.
Print Assumptions piu_zz_inPn_1024_1789.
Print Assumptions piu_zz_primeb_false_1790.
Print Assumptions piu_zz_inPn_1024_1790.
Print Assumptions piu_zz_primeb_false_1791.
Print Assumptions piu_zz_inPn_1024_1791.
Print Assumptions piu_zz_primeb_false_1792.
Print Assumptions piu_zz_inPn_1024_1792.
Print Assumptions piu_zz_primeb_false_1793.
Print Assumptions piu_zz_inPn_1024_1793.
Print Assumptions piu_zz_primeb_false_1794.
Print Assumptions piu_zz_inPn_1024_1794.
Print Assumptions piu_zz_primeb_false_1795.
Print Assumptions piu_zz_inPn_1024_1795.
Print Assumptions piu_zz_primeb_false_1796.
Print Assumptions piu_zz_inPn_1024_1796.
Print Assumptions piu_zz_primeb_false_1797.
Print Assumptions piu_zz_inPn_1024_1797.
Print Assumptions piu_zz_primeb_false_1798.
Print Assumptions piu_zz_inPn_1024_1798.
Print Assumptions piu_zz_primeb_false_1799.
Print Assumptions piu_zz_inPn_1024_1799.
Print Assumptions piu_zz_primeb_false_1800.
Print Assumptions piu_zz_inPn_1024_1800.
Print Assumptions piu_zz_inPn_1024_1801.
Print Assumptions piu_zz_primeb_false_1802.
Print Assumptions piu_zz_inPn_1024_1802.
Print Assumptions piu_zz_primeb_false_1803.
Print Assumptions piu_zz_inPn_1024_1803.
Print Assumptions piu_zz_primeb_false_1804.
Print Assumptions piu_zz_inPn_1024_1804.
Print Assumptions piu_zz_primeb_false_1805.
Print Assumptions piu_zz_inPn_1024_1805.
Print Assumptions piu_zz_primeb_false_1806.
Print Assumptions piu_zz_inPn_1024_1806.
Print Assumptions piu_zz_primeb_false_1807.
Print Assumptions piu_zz_inPn_1024_1807.
Print Assumptions piu_zz_primeb_false_1808.
Print Assumptions piu_zz_inPn_1024_1808.
Print Assumptions piu_zz_primeb_false_1809.
Print Assumptions piu_zz_inPn_1024_1809.
Print Assumptions piu_zz_primeb_false_1810.
Print Assumptions piu_zz_inPn_1024_1810.
Print Assumptions piu_zz_inPn_1024_1811.
Print Assumptions piu_zz_primeb_false_1812.
Print Assumptions piu_zz_inPn_1024_1812.
Print Assumptions piu_zz_primeb_false_1813.
Print Assumptions piu_zz_inPn_1024_1813.
Print Assumptions piu_zz_primeb_false_1814.
Print Assumptions piu_zz_inPn_1024_1814.
Print Assumptions piu_zz_primeb_false_1815.
Print Assumptions piu_zz_inPn_1024_1815.
Print Assumptions piu_zz_primeb_false_1816.
Print Assumptions piu_zz_inPn_1024_1816.
Print Assumptions piu_zz_primeb_false_1817.
Print Assumptions piu_zz_inPn_1024_1817.
Print Assumptions piu_zz_primeb_false_1818.
Print Assumptions piu_zz_inPn_1024_1818.
Print Assumptions piu_zz_primeb_false_1819.
Print Assumptions piu_zz_inPn_1024_1819.
Print Assumptions piu_zz_primeb_false_1820.
Print Assumptions piu_zz_inPn_1024_1820.
Print Assumptions piu_zz_primeb_false_1821.
Print Assumptions piu_zz_inPn_1024_1821.
Print Assumptions piu_zz_primeb_false_1822.
Print Assumptions piu_zz_inPn_1024_1822.
Print Assumptions piu_zz_inPn_1024_1823.
Print Assumptions piu_zz_primeb_false_1824.
Print Assumptions piu_zz_inPn_1024_1824.
Print Assumptions piu_zz_primeb_false_1825.
Print Assumptions piu_zz_inPn_1024_1825.
Print Assumptions piu_zz_primeb_false_1826.
Print Assumptions piu_zz_inPn_1024_1826.
Print Assumptions piu_zz_primeb_false_1827.
Print Assumptions piu_zz_inPn_1024_1827.
Print Assumptions piu_zz_primeb_false_1828.
Print Assumptions piu_zz_inPn_1024_1828.
Print Assumptions piu_zz_primeb_false_1829.
Print Assumptions piu_zz_inPn_1024_1829.
Print Assumptions piu_zz_primeb_false_1830.
Print Assumptions piu_zz_inPn_1024_1830.
Print Assumptions piu_zz_inPn_1024_1831.
Print Assumptions piu_zz_primeb_false_1832.
Print Assumptions piu_zz_inPn_1024_1832.
Print Assumptions piu_zz_primeb_false_1833.
Print Assumptions piu_zz_inPn_1024_1833.
Print Assumptions piu_zz_primeb_false_1834.
Print Assumptions piu_zz_inPn_1024_1834.
Print Assumptions piu_zz_primeb_false_1835.
Print Assumptions piu_zz_inPn_1024_1835.
Print Assumptions piu_zz_primeb_false_1836.
Print Assumptions piu_zz_inPn_1024_1836.
Print Assumptions piu_zz_primeb_false_1837.
Print Assumptions piu_zz_inPn_1024_1837.
Print Assumptions piu_zz_primeb_false_1838.
Print Assumptions piu_zz_inPn_1024_1838.
Print Assumptions piu_zz_primeb_false_1839.
Print Assumptions piu_zz_inPn_1024_1839.
Print Assumptions piu_zz_primeb_false_1840.
Print Assumptions piu_zz_inPn_1024_1840.
Print Assumptions piu_zz_primeb_false_1841.
Print Assumptions piu_zz_inPn_1024_1841.
Print Assumptions piu_zz_primeb_false_1842.
Print Assumptions piu_zz_inPn_1024_1842.
Print Assumptions piu_zz_primeb_false_1843.
Print Assumptions piu_zz_inPn_1024_1843.
Print Assumptions piu_zz_primeb_false_1844.
Print Assumptions piu_zz_inPn_1024_1844.
Print Assumptions piu_zz_primeb_false_1845.
Print Assumptions piu_zz_inPn_1024_1845.
Print Assumptions piu_zz_primeb_false_1846.
Print Assumptions piu_zz_inPn_1024_1846.
Print Assumptions piu_zz_inPn_1024_1847.
Print Assumptions piu_zz_primeb_false_1848.
Print Assumptions piu_zz_inPn_1024_1848.
Print Assumptions piu_zz_primeb_false_1849.
Print Assumptions piu_zz_inPn_1024_1849.
Print Assumptions piu_zz_primeb_false_1850.
Print Assumptions piu_zz_inPn_1024_1850.
Print Assumptions piu_zz_primeb_false_1851.
Print Assumptions piu_zz_inPn_1024_1851.
Print Assumptions piu_zz_primeb_false_1852.
Print Assumptions piu_zz_inPn_1024_1852.
Print Assumptions piu_zz_primeb_false_1853.
Print Assumptions piu_zz_inPn_1024_1853.
Print Assumptions piu_zz_primeb_false_1854.
Print Assumptions piu_zz_inPn_1024_1854.
Print Assumptions piu_zz_primeb_false_1855.
Print Assumptions piu_zz_inPn_1024_1855.
Print Assumptions piu_zz_primeb_false_1856.
Print Assumptions piu_zz_inPn_1024_1856.
Print Assumptions piu_zz_primeb_false_1857.
Print Assumptions piu_zz_inPn_1024_1857.
Print Assumptions piu_zz_primeb_false_1858.
Print Assumptions piu_zz_inPn_1024_1858.
Print Assumptions piu_zz_primeb_false_1859.
Print Assumptions piu_zz_inPn_1024_1859.
Print Assumptions piu_zz_primeb_false_1860.
Print Assumptions piu_zz_inPn_1024_1860.
Print Assumptions piu_zz_inPn_1024_1861.
Print Assumptions piu_zz_primeb_false_1862.
Print Assumptions piu_zz_inPn_1024_1862.
Print Assumptions piu_zz_primeb_false_1863.
Print Assumptions piu_zz_inPn_1024_1863.
Print Assumptions piu_zz_primeb_false_1864.
Print Assumptions piu_zz_inPn_1024_1864.
Print Assumptions piu_zz_primeb_false_1865.
Print Assumptions piu_zz_inPn_1024_1865.
Print Assumptions piu_zz_primeb_false_1866.
Print Assumptions piu_zz_inPn_1024_1866.
Print Assumptions piu_zz_inPn_1024_1867.
Print Assumptions piu_zz_primeb_false_1868.
Print Assumptions piu_zz_inPn_1024_1868.
Print Assumptions piu_zz_primeb_false_1869.
Print Assumptions piu_zz_inPn_1024_1869.
Print Assumptions piu_zz_primeb_false_1870.
Print Assumptions piu_zz_inPn_1024_1870.
Print Assumptions piu_zz_inPn_1024_1871.
Print Assumptions piu_zz_primeb_false_1872.
Print Assumptions piu_zz_inPn_1024_1872.
Print Assumptions piu_zz_inPn_1024_1873.
Print Assumptions piu_zz_primeb_false_1874.
Print Assumptions piu_zz_inPn_1024_1874.
Print Assumptions piu_zz_primeb_false_1875.
Print Assumptions piu_zz_inPn_1024_1875.
Print Assumptions piu_zz_primeb_false_1876.
Print Assumptions piu_zz_inPn_1024_1876.
Print Assumptions piu_zz_inPn_1024_1877.
Print Assumptions piu_zz_primeb_false_1878.
Print Assumptions piu_zz_inPn_1024_1878.
Print Assumptions piu_zz_inPn_1024_1879.
Print Assumptions piu_zz_primeb_false_1880.
Print Assumptions piu_zz_inPn_1024_1880.
Print Assumptions piu_zz_primeb_false_1881.
Print Assumptions piu_zz_inPn_1024_1881.
Print Assumptions piu_zz_primeb_false_1882.
Print Assumptions piu_zz_inPn_1024_1882.
Print Assumptions piu_zz_primeb_false_1883.
Print Assumptions piu_zz_inPn_1024_1883.
Print Assumptions piu_zz_primeb_false_1884.
Print Assumptions piu_zz_inPn_1024_1884.
Print Assumptions piu_zz_primeb_false_1885.
Print Assumptions piu_zz_inPn_1024_1885.
Print Assumptions piu_zz_primeb_false_1886.
Print Assumptions piu_zz_inPn_1024_1886.
Print Assumptions piu_zz_primeb_false_1887.
Print Assumptions piu_zz_inPn_1024_1887.
Print Assumptions piu_zz_primeb_false_1888.
Print Assumptions piu_zz_inPn_1024_1888.
Print Assumptions piu_zz_inPn_1024_1889.
Print Assumptions piu_zz_primeb_false_1890.
Print Assumptions piu_zz_inPn_1024_1890.
Print Assumptions piu_zz_primeb_false_1891.
Print Assumptions piu_zz_inPn_1024_1891.
Print Assumptions piu_zz_primeb_false_1892.
Print Assumptions piu_zz_inPn_1024_1892.
Print Assumptions piu_zz_primeb_false_1893.
Print Assumptions piu_zz_inPn_1024_1893.
Print Assumptions piu_zz_primeb_false_1894.
Print Assumptions piu_zz_inPn_1024_1894.
Print Assumptions piu_zz_primeb_false_1895.
Print Assumptions piu_zz_inPn_1024_1895.
Print Assumptions piu_zz_primeb_false_1896.
Print Assumptions piu_zz_inPn_1024_1896.
Print Assumptions piu_zz_primeb_false_1897.
Print Assumptions piu_zz_inPn_1024_1897.
Print Assumptions piu_zz_primeb_false_1898.
Print Assumptions piu_zz_inPn_1024_1898.
Print Assumptions piu_zz_primeb_false_1899.
Print Assumptions piu_zz_inPn_1024_1899.
Print Assumptions piu_zz_primeb_false_1900.
Print Assumptions piu_zz_inPn_1024_1900.
Print Assumptions piu_zz_inPn_1024_1901.
Print Assumptions piu_zz_primeb_false_1902.
Print Assumptions piu_zz_inPn_1024_1902.
Print Assumptions piu_zz_primeb_false_1903.
Print Assumptions piu_zz_inPn_1024_1903.
Print Assumptions piu_zz_primeb_false_1904.
Print Assumptions piu_zz_inPn_1024_1904.
Print Assumptions piu_zz_primeb_false_1905.
Print Assumptions piu_zz_inPn_1024_1905.
Print Assumptions piu_zz_primeb_false_1906.
Print Assumptions piu_zz_inPn_1024_1906.
Print Assumptions piu_zz_inPn_1024_1907.
Print Assumptions piu_zz_primeb_false_1908.
Print Assumptions piu_zz_inPn_1024_1908.
Print Assumptions piu_zz_primeb_false_1909.
Print Assumptions piu_zz_inPn_1024_1909.
Print Assumptions piu_zz_primeb_false_1910.
Print Assumptions piu_zz_inPn_1024_1910.
Print Assumptions piu_zz_primeb_false_1911.
Print Assumptions piu_zz_inPn_1024_1911.
Print Assumptions piu_zz_primeb_false_1912.
Print Assumptions piu_zz_inPn_1024_1912.
Print Assumptions piu_zz_inPn_1024_1913.
Print Assumptions piu_zz_primeb_false_1914.
Print Assumptions piu_zz_inPn_1024_1914.
Print Assumptions piu_zz_primeb_false_1915.
Print Assumptions piu_zz_inPn_1024_1915.
Print Assumptions piu_zz_primeb_false_1916.
Print Assumptions piu_zz_inPn_1024_1916.
Print Assumptions piu_zz_primeb_false_1917.
Print Assumptions piu_zz_inPn_1024_1917.
Print Assumptions piu_zz_primeb_false_1918.
Print Assumptions piu_zz_inPn_1024_1918.
Print Assumptions piu_zz_primeb_false_1919.
Print Assumptions piu_zz_inPn_1024_1919.
Print Assumptions piu_zz_primeb_false_1920.
Print Assumptions piu_zz_inPn_1024_1920.
Print Assumptions piu_zz_primeb_false_1921.
Print Assumptions piu_zz_inPn_1024_1921.
Print Assumptions piu_zz_primeb_false_1922.
Print Assumptions piu_zz_inPn_1024_1922.
Print Assumptions piu_zz_primeb_false_1923.
Print Assumptions piu_zz_inPn_1024_1923.
Print Assumptions piu_zz_primeb_false_1924.
Print Assumptions piu_zz_inPn_1024_1924.
Print Assumptions piu_zz_primeb_false_1925.
Print Assumptions piu_zz_inPn_1024_1925.
Print Assumptions piu_zz_primeb_false_1926.
Print Assumptions piu_zz_inPn_1024_1926.
Print Assumptions piu_zz_primeb_false_1927.
Print Assumptions piu_zz_inPn_1024_1927.
Print Assumptions piu_zz_primeb_false_1928.
Print Assumptions piu_zz_inPn_1024_1928.
Print Assumptions piu_zz_primeb_false_1929.
Print Assumptions piu_zz_inPn_1024_1929.
Print Assumptions piu_zz_primeb_false_1930.
Print Assumptions piu_zz_inPn_1024_1930.
Print Assumptions piu_zz_inPn_1024_1931.
Print Assumptions piu_zz_primeb_false_1932.
Print Assumptions piu_zz_inPn_1024_1932.
Print Assumptions piu_zz_inPn_1024_1933.
Print Assumptions piu_zz_primeb_false_1934.
Print Assumptions piu_zz_inPn_1024_1934.
Print Assumptions piu_zz_primeb_false_1935.
Print Assumptions piu_zz_inPn_1024_1935.
Print Assumptions piu_zz_primeb_false_1936.
Print Assumptions piu_zz_inPn_1024_1936.
Print Assumptions piu_zz_primeb_false_1937.
Print Assumptions piu_zz_inPn_1024_1937.
Print Assumptions piu_zz_primeb_false_1938.
Print Assumptions piu_zz_inPn_1024_1938.
Print Assumptions piu_zz_primeb_false_1939.
Print Assumptions piu_zz_inPn_1024_1939.
Print Assumptions piu_zz_primeb_false_1940.
Print Assumptions piu_zz_inPn_1024_1940.
Print Assumptions piu_zz_primeb_false_1941.
Print Assumptions piu_zz_inPn_1024_1941.
Print Assumptions piu_zz_primeb_false_1942.
Print Assumptions piu_zz_inPn_1024_1942.
Print Assumptions piu_zz_primeb_false_1943.
Print Assumptions piu_zz_inPn_1024_1943.
Print Assumptions piu_zz_primeb_false_1944.
Print Assumptions piu_zz_inPn_1024_1944.
Print Assumptions piu_zz_primeb_false_1945.
Print Assumptions piu_zz_inPn_1024_1945.
Print Assumptions piu_zz_primeb_false_1946.
Print Assumptions piu_zz_inPn_1024_1946.
Print Assumptions piu_zz_primeb_false_1947.
Print Assumptions piu_zz_inPn_1024_1947.
Print Assumptions piu_zz_primeb_false_1948.
Print Assumptions piu_zz_inPn_1024_1948.
Print Assumptions piu_zz_inPn_1024_1949.
Print Assumptions piu_zz_primeb_false_1950.
Print Assumptions piu_zz_inPn_1024_1950.
Print Assumptions piu_zz_inPn_1024_1951.
Print Assumptions piu_zz_primeb_false_1952.
Print Assumptions piu_zz_inPn_1024_1952.
Print Assumptions piu_zz_primeb_false_1953.
Print Assumptions piu_zz_inPn_1024_1953.
Print Assumptions piu_zz_primeb_false_1954.
Print Assumptions piu_zz_inPn_1024_1954.
Print Assumptions piu_zz_primeb_false_1955.
Print Assumptions piu_zz_inPn_1024_1955.
Print Assumptions piu_zz_primeb_false_1956.
Print Assumptions piu_zz_inPn_1024_1956.
Print Assumptions piu_zz_primeb_false_1957.
Print Assumptions piu_zz_inPn_1024_1957.
Print Assumptions piu_zz_primeb_false_1958.
Print Assumptions piu_zz_inPn_1024_1958.
Print Assumptions piu_zz_primeb_false_1959.
Print Assumptions piu_zz_inPn_1024_1959.
Print Assumptions piu_zz_primeb_false_1960.
Print Assumptions piu_zz_inPn_1024_1960.
Print Assumptions piu_zz_primeb_false_1961.
Print Assumptions piu_zz_inPn_1024_1961.
Print Assumptions piu_zz_primeb_false_1962.
Print Assumptions piu_zz_inPn_1024_1962.
Print Assumptions piu_zz_primeb_false_1963.
Print Assumptions piu_zz_inPn_1024_1963.
Print Assumptions piu_zz_primeb_false_1964.
Print Assumptions piu_zz_inPn_1024_1964.
Print Assumptions piu_zz_primeb_false_1965.
Print Assumptions piu_zz_inPn_1024_1965.
Print Assumptions piu_zz_primeb_false_1966.
Print Assumptions piu_zz_inPn_1024_1966.
Print Assumptions piu_zz_primeb_false_1967.
Print Assumptions piu_zz_inPn_1024_1967.
Print Assumptions piu_zz_primeb_false_1968.
Print Assumptions piu_zz_inPn_1024_1968.
Print Assumptions piu_zz_primeb_false_1969.
Print Assumptions piu_zz_inPn_1024_1969.
Print Assumptions piu_zz_primeb_false_1970.
Print Assumptions piu_zz_inPn_1024_1970.
Print Assumptions piu_zz_primeb_false_1971.
Print Assumptions piu_zz_inPn_1024_1971.
Print Assumptions piu_zz_primeb_false_1972.
Print Assumptions piu_zz_inPn_1024_1972.
Print Assumptions piu_zz_inPn_1024_1973.
Print Assumptions piu_zz_primeb_false_1974.
Print Assumptions piu_zz_inPn_1024_1974.
Print Assumptions piu_zz_primeb_false_1975.
Print Assumptions piu_zz_inPn_1024_1975.
Print Assumptions piu_zz_primeb_false_1976.
Print Assumptions piu_zz_inPn_1024_1976.
Print Assumptions piu_zz_primeb_false_1977.
Print Assumptions piu_zz_inPn_1024_1977.
Print Assumptions piu_zz_primeb_false_1978.
Print Assumptions piu_zz_inPn_1024_1978.
Print Assumptions piu_zz_inPn_1024_1979.
Print Assumptions piu_zz_primeb_false_1980.
Print Assumptions piu_zz_inPn_1024_1980.
Print Assumptions piu_zz_primeb_false_1981.
Print Assumptions piu_zz_inPn_1024_1981.
Print Assumptions piu_zz_primeb_false_1982.
Print Assumptions piu_zz_inPn_1024_1982.
Print Assumptions piu_zz_primeb_false_1983.
Print Assumptions piu_zz_inPn_1024_1983.
Print Assumptions piu_zz_primeb_false_1984.
Print Assumptions piu_zz_inPn_1024_1984.
Print Assumptions piu_zz_primeb_false_1985.
Print Assumptions piu_zz_inPn_1024_1985.
Print Assumptions piu_zz_primeb_false_1986.
Print Assumptions piu_zz_inPn_1024_1986.
Print Assumptions piu_zz_inPn_1024_1987.
Print Assumptions piu_zz_primeb_false_1988.
Print Assumptions piu_zz_inPn_1024_1988.
Print Assumptions piu_zz_primeb_false_1989.
Print Assumptions piu_zz_inPn_1024_1989.
Print Assumptions piu_zz_primeb_false_1990.
Print Assumptions piu_zz_inPn_1024_1990.
Print Assumptions piu_zz_primeb_false_1991.
Print Assumptions piu_zz_inPn_1024_1991.
Print Assumptions piu_zz_primeb_false_1992.
Print Assumptions piu_zz_inPn_1024_1992.
Print Assumptions piu_zz_inPn_1024_1993.
Print Assumptions piu_zz_primeb_false_1994.
Print Assumptions piu_zz_inPn_1024_1994.
Print Assumptions piu_zz_primeb_false_1995.
Print Assumptions piu_zz_inPn_1024_1995.
Print Assumptions piu_zz_primeb_false_1996.
Print Assumptions piu_zz_inPn_1024_1996.
Print Assumptions piu_zz_inPn_1024_1997.
Print Assumptions piu_zz_primeb_false_1998.
Print Assumptions piu_zz_inPn_1024_1998.
Print Assumptions piu_zz_inPn_1024_1999.
Print Assumptions piu_zz_primeb_false_2000.
Print Assumptions piu_zz_inPn_1024_2000.
Print Assumptions piu_zz_primeb_false_2001.
Print Assumptions piu_zz_inPn_1024_2001.
Print Assumptions piu_zz_primeb_false_2002.
Print Assumptions piu_zz_inPn_1024_2002.
Print Assumptions piu_zz_inPn_1024_2003.
Print Assumptions piu_zz_primeb_false_2004.
Print Assumptions piu_zz_inPn_1024_2004.
Print Assumptions piu_zz_primeb_false_2005.
Print Assumptions piu_zz_inPn_1024_2005.
Print Assumptions piu_zz_primeb_false_2006.
Print Assumptions piu_zz_inPn_1024_2006.
Print Assumptions piu_zz_primeb_false_2007.
Print Assumptions piu_zz_inPn_1024_2007.
Print Assumptions piu_zz_primeb_false_2008.
Print Assumptions piu_zz_inPn_1024_2008.
Print Assumptions piu_zz_primeb_false_2009.
Print Assumptions piu_zz_inPn_1024_2009.
Print Assumptions piu_zz_primeb_false_2010.
Print Assumptions piu_zz_inPn_1024_2010.
Print Assumptions piu_zz_inPn_1024_2011.
Print Assumptions piu_zz_primeb_false_2012.
Print Assumptions piu_zz_inPn_1024_2012.
Print Assumptions piu_zz_primeb_false_2013.
Print Assumptions piu_zz_inPn_1024_2013.
Print Assumptions piu_zz_primeb_false_2014.
Print Assumptions piu_zz_inPn_1024_2014.
Print Assumptions piu_zz_primeb_false_2015.
Print Assumptions piu_zz_inPn_1024_2015.
Print Assumptions piu_zz_primeb_false_2016.
Print Assumptions piu_zz_inPn_1024_2016.
Print Assumptions piu_zz_inPn_1024_2017.
Print Assumptions piu_zz_primeb_false_2018.
Print Assumptions piu_zz_inPn_1024_2018.
Print Assumptions piu_zz_primeb_false_2019.
Print Assumptions piu_zz_inPn_1024_2019.
Print Assumptions piu_zz_primeb_false_2020.
Print Assumptions piu_zz_inPn_1024_2020.
Print Assumptions piu_zz_primeb_false_2021.
Print Assumptions piu_zz_inPn_1024_2021.
Print Assumptions piu_zz_primeb_false_2022.
Print Assumptions piu_zz_inPn_1024_2022.
Print Assumptions piu_zz_primeb_false_2023.
Print Assumptions piu_zz_inPn_1024_2023.
Print Assumptions piu_zz_primeb_false_2024.
Print Assumptions piu_zz_inPn_1024_2024.
Print Assumptions piu_zz_primeb_false_2025.
Print Assumptions piu_zz_inPn_1024_2025.
Print Assumptions piu_zz_primeb_false_2026.
Print Assumptions piu_zz_inPn_1024_2026.
Print Assumptions piu_zz_inPn_1024_2027.
Print Assumptions piu_zz_primeb_false_2028.
Print Assumptions piu_zz_inPn_1024_2028.
Print Assumptions piu_zz_inPn_1024_2029.
Print Assumptions piu_zz_primeb_false_2030.
Print Assumptions piu_zz_inPn_1024_2030.
Print Assumptions piu_zz_primeb_false_2031.
Print Assumptions piu_zz_inPn_1024_2031.
Print Assumptions piu_zz_primeb_false_2032.
Print Assumptions piu_zz_inPn_1024_2032.
Print Assumptions piu_zz_primeb_false_2033.
Print Assumptions piu_zz_inPn_1024_2033.
Print Assumptions piu_zz_primeb_false_2034.
Print Assumptions piu_zz_inPn_1024_2034.
Print Assumptions piu_zz_primeb_false_2035.
Print Assumptions piu_zz_inPn_1024_2035.
Print Assumptions piu_zz_primeb_false_2036.
Print Assumptions piu_zz_inPn_1024_2036.
Print Assumptions piu_zz_primeb_false_2037.
Print Assumptions piu_zz_inPn_1024_2037.
Print Assumptions piu_zz_primeb_false_2038.
Print Assumptions piu_zz_inPn_1024_2038.
Print Assumptions piu_zz_inPn_1024_2039.
Print Assumptions piu_zz_primeb_false_2040.
Print Assumptions piu_zz_inPn_1024_2040.
Print Assumptions piu_zz_primeb_false_2041.
Print Assumptions piu_zz_inPn_1024_2041.
Print Assumptions piu_zz_primeb_false_2042.
Print Assumptions piu_zz_inPn_1024_2042.
Print Assumptions piu_zz_primeb_false_2043.
Print Assumptions piu_zz_inPn_1024_2043.
Print Assumptions piu_zz_primeb_false_2044.
Print Assumptions piu_zz_inPn_1024_2044.
Print Assumptions piu_zz_primeb_false_2045.
Print Assumptions piu_zz_inPn_1024_2045.
Print Assumptions piu_zz_primeb_false_2046.
Print Assumptions piu_zz_inPn_1024_2046.
Print Assumptions piu_zz_primeb_false_2047.
Print Assumptions piu_zz_inPn_1024_2047.
Print Assumptions piu_zz_primeb_false_2048.
Print Assumptions piu_zz_inPn_1024_2048.
