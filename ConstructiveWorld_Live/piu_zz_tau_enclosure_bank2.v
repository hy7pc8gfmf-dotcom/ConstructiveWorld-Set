(* ========================================================================= *)
(* Module   : piu_zz_tau_enclosure_bank2                                   *)
(* Mission. Pointwise decision table for the discrete prime set P_n at     *)
(*            n = 1024 over p = 513..1024 (table entries 1025..1536): the  *)
(*            Set-carried verdict [Bid bool (zz_in_Pn 1024 p) false] or    *)
(*            [BidT (zz_in_Pn 1024 p)], consumed by the zz_Phi literal     *)
(*            chain.  Composites p = 615..682 carry a minimal prime        *)
(*            divisor witness via piu_zz_nodiv_upto_hit; other composites *)
(*            fall to one failing window conjunct closed by a single bool  *)
(*            pin; primes evaluate true by closed form.                    *)
(* Dependencies. piu_zz_tau_enclosure_base (piu_zz_nodiv_upto_hit :1378),  *)
(*            piu_zz_poincare_engine, piu_zz_padic_clearing (Bid :46,      *)
(*            BidT :48, zz_primeb :303, zz_in_Pn :365); Stdlib QArith/     *)
(*            ZArith/Arith/PArith/Lia/List/Bool.                           *)
(* References. Bid (piu_zz_padic_clearing :46) is the Set-sorted verdict   *)
(*            of a bool evaluation, with eliminator Bid_elim :             *)
(*            Bid A a b -> a = b; the sibling piece                        *)
(*            piu_zz_tau_enclosure_bank1 carries the n = 512 slice of      *)
(*            the same table in the same faces.                            *)
(* Constructivity. Every conclusion face is a Set-carried bool verdict     *)
(*            (Bid bool _ _ / BidT _); no statement carries a Prop         *)
(*            predicate.  All verdict lemmas close Defined so the Set      *)
(*            carriers stay transparent and extractable; the only Prop     *)
(*            proof bridges consumed (Bid_intro/Bid_elim, opaque in their  *)
(*            home module) mirror stdlib identity forms; vm_compute is     *)
(*            confined to concrete numeric pins; zero axioms, zero proof   *)
(*            gaps, zero classical logic; every theorem audits Closed.     *)
(* Build. rocq c -native-compiler no -q -Q <module root> "" on             *)
(*            piu_zz_tau_enclosure_bank2.v, single shot.                   *)
(* ========================================================================= *)

Require Export piu_zz_tau_enclosure_base.
From Stdlib Require Import QArith ZArith Arith PArith Lia List Bool.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section T1: verdict false for p = 513..614 -- the window test
   3*(1024 mod p) < 2*p is false, so no primality computation is owed. *)

Lemma piu_zz_inPn_1024_513 : Bid bool (zz_in_Pn 1024 513) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 513)) (2 * 513)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_514 : Bid bool (zz_in_Pn 1024 514) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 514)) (2 * 514)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_515 : Bid bool (zz_in_Pn 1024 515) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 515)) (2 * 515)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_516 : Bid bool (zz_in_Pn 1024 516) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 516)) (2 * 516)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_517 : Bid bool (zz_in_Pn 1024 517) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 517)) (2 * 517)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_518 : Bid bool (zz_in_Pn 1024 518) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 518)) (2 * 518)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_519 : Bid bool (zz_in_Pn 1024 519) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 519)) (2 * 519)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_520 : Bid bool (zz_in_Pn 1024 520) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 520)) (2 * 520)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_521 : Bid bool (zz_in_Pn 1024 521) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 521)) (2 * 521)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_522 : Bid bool (zz_in_Pn 1024 522) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 522)) (2 * 522)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_523 : Bid bool (zz_in_Pn 1024 523) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 523)) (2 * 523)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_524 : Bid bool (zz_in_Pn 1024 524) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 524)) (2 * 524)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_525 : Bid bool (zz_in_Pn 1024 525) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 525)) (2 * 525)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_526 : Bid bool (zz_in_Pn 1024 526) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 526)) (2 * 526)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_527 : Bid bool (zz_in_Pn 1024 527) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 527)) (2 * 527)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_528 : Bid bool (zz_in_Pn 1024 528) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 528)) (2 * 528)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_529 : Bid bool (zz_in_Pn 1024 529) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 529)) (2 * 529)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_530 : Bid bool (zz_in_Pn 1024 530) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 530)) (2 * 530)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_531 : Bid bool (zz_in_Pn 1024 531) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 531)) (2 * 531)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_532 : Bid bool (zz_in_Pn 1024 532) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 532)) (2 * 532)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_533 : Bid bool (zz_in_Pn 1024 533) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 533)) (2 * 533)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_534 : Bid bool (zz_in_Pn 1024 534) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 534)) (2 * 534)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_535 : Bid bool (zz_in_Pn 1024 535) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 535)) (2 * 535)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_536 : Bid bool (zz_in_Pn 1024 536) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 536)) (2 * 536)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_537 : Bid bool (zz_in_Pn 1024 537) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 537)) (2 * 537)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_538 : Bid bool (zz_in_Pn 1024 538) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 538)) (2 * 538)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_539 : Bid bool (zz_in_Pn 1024 539) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 539)) (2 * 539)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_540 : Bid bool (zz_in_Pn 1024 540) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 540)) (2 * 540)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_541 : Bid bool (zz_in_Pn 1024 541) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 541)) (2 * 541)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_542 : Bid bool (zz_in_Pn 1024 542) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 542)) (2 * 542)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_543 : Bid bool (zz_in_Pn 1024 543) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 543)) (2 * 543)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_544 : Bid bool (zz_in_Pn 1024 544) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 544)) (2 * 544)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_545 : Bid bool (zz_in_Pn 1024 545) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 545)) (2 * 545)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_546 : Bid bool (zz_in_Pn 1024 546) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 546)) (2 * 546)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_547 : Bid bool (zz_in_Pn 1024 547) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 547)) (2 * 547)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_548 : Bid bool (zz_in_Pn 1024 548) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 548)) (2 * 548)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_549 : Bid bool (zz_in_Pn 1024 549) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 549)) (2 * 549)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_550 : Bid bool (zz_in_Pn 1024 550) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 550)) (2 * 550)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_551 : Bid bool (zz_in_Pn 1024 551) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 551)) (2 * 551)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_552 : Bid bool (zz_in_Pn 1024 552) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 552)) (2 * 552)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_553 : Bid bool (zz_in_Pn 1024 553) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 553)) (2 * 553)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_554 : Bid bool (zz_in_Pn 1024 554) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 554)) (2 * 554)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_555 : Bid bool (zz_in_Pn 1024 555) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 555)) (2 * 555)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_556 : Bid bool (zz_in_Pn 1024 556) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 556)) (2 * 556)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_557 : Bid bool (zz_in_Pn 1024 557) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 557)) (2 * 557)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_558 : Bid bool (zz_in_Pn 1024 558) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 558)) (2 * 558)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_559 : Bid bool (zz_in_Pn 1024 559) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 559)) (2 * 559)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_560 : Bid bool (zz_in_Pn 1024 560) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 560)) (2 * 560)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_561 : Bid bool (zz_in_Pn 1024 561) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 561)) (2 * 561)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_562 : Bid bool (zz_in_Pn 1024 562) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 562)) (2 * 562)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_563 : Bid bool (zz_in_Pn 1024 563) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 563)) (2 * 563)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_564 : Bid bool (zz_in_Pn 1024 564) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 564)) (2 * 564)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_565 : Bid bool (zz_in_Pn 1024 565) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 565)) (2 * 565)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_566 : Bid bool (zz_in_Pn 1024 566) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 566)) (2 * 566)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_567 : Bid bool (zz_in_Pn 1024 567) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 567)) (2 * 567)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_568 : Bid bool (zz_in_Pn 1024 568) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 568)) (2 * 568)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_569 : Bid bool (zz_in_Pn 1024 569) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 569)) (2 * 569)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_570 : Bid bool (zz_in_Pn 1024 570) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 570)) (2 * 570)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_571 : Bid bool (zz_in_Pn 1024 571) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 571)) (2 * 571)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_572 : Bid bool (zz_in_Pn 1024 572) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 572)) (2 * 572)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_573 : Bid bool (zz_in_Pn 1024 573) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 573)) (2 * 573)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_574 : Bid bool (zz_in_Pn 1024 574) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 574)) (2 * 574)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_575 : Bid bool (zz_in_Pn 1024 575) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 575)) (2 * 575)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_576 : Bid bool (zz_in_Pn 1024 576) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 576)) (2 * 576)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_577 : Bid bool (zz_in_Pn 1024 577) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 577)) (2 * 577)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_578 : Bid bool (zz_in_Pn 1024 578) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 578)) (2 * 578)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_579 : Bid bool (zz_in_Pn 1024 579) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 579)) (2 * 579)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_580 : Bid bool (zz_in_Pn 1024 580) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 580)) (2 * 580)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_581 : Bid bool (zz_in_Pn 1024 581) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 581)) (2 * 581)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_582 : Bid bool (zz_in_Pn 1024 582) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 582)) (2 * 582)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_583 : Bid bool (zz_in_Pn 1024 583) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 583)) (2 * 583)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_584 : Bid bool (zz_in_Pn 1024 584) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 584)) (2 * 584)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_585 : Bid bool (zz_in_Pn 1024 585) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 585)) (2 * 585)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_586 : Bid bool (zz_in_Pn 1024 586) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 586)) (2 * 586)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_587 : Bid bool (zz_in_Pn 1024 587) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 587)) (2 * 587)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_588 : Bid bool (zz_in_Pn 1024 588) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 588)) (2 * 588)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_589 : Bid bool (zz_in_Pn 1024 589) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 589)) (2 * 589)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_590 : Bid bool (zz_in_Pn 1024 590) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 590)) (2 * 590)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_591 : Bid bool (zz_in_Pn 1024 591) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 591)) (2 * 591)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_592 : Bid bool (zz_in_Pn 1024 592) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 592)) (2 * 592)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_593 : Bid bool (zz_in_Pn 1024 593) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 593)) (2 * 593)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_594 : Bid bool (zz_in_Pn 1024 594) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 594)) (2 * 594)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_595 : Bid bool (zz_in_Pn 1024 595) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 595)) (2 * 595)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_596 : Bid bool (zz_in_Pn 1024 596) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 596)) (2 * 596)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_597 : Bid bool (zz_in_Pn 1024 597) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 597)) (2 * 597)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_598 : Bid bool (zz_in_Pn 1024 598) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 598)) (2 * 598)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_599 : Bid bool (zz_in_Pn 1024 599) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 599)) (2 * 599)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_600 : Bid bool (zz_in_Pn 1024 600) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 600)) (2 * 600)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_601 : Bid bool (zz_in_Pn 1024 601) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 601)) (2 * 601)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_602 : Bid bool (zz_in_Pn 1024 602) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 602)) (2 * 602)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_603 : Bid bool (zz_in_Pn 1024 603) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 603)) (2 * 603)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_604 : Bid bool (zz_in_Pn 1024 604) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 604)) (2 * 604)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_605 : Bid bool (zz_in_Pn 1024 605) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 605)) (2 * 605)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_606 : Bid bool (zz_in_Pn 1024 606) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 606)) (2 * 606)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_607 : Bid bool (zz_in_Pn 1024 607) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 607)) (2 * 607)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_608 : Bid bool (zz_in_Pn 1024 608) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 608)) (2 * 608)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_609 : Bid bool (zz_in_Pn 1024 609) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 609)) (2 * 609)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_610 : Bid bool (zz_in_Pn 1024 610) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 610)) (2 * 610)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_611 : Bid bool (zz_in_Pn 1024 611) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 611)) (2 * 611)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_612 : Bid bool (zz_in_Pn 1024 612) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 612)) (2 * 612)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_613 : Bid bool (zz_in_Pn 1024 613) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 613)) (2 * 613)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_614 : Bid bool (zz_in_Pn 1024 614) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (1024 mod 614)) (2 * 614)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

(* Section T2: p = 615..682 -- the window test holds, so the verdict
   equals the primality bit zz_primeb p: minimal prime divisor witness
   certificates for composites, direct closed-form evaluation for
   primes. *)

Lemma piu_zz_primeb_false_615 : Bid bool (zz_primeb 615) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 615) (615 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 615) (615 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_615 : Bid bool (zz_in_Pn 1024 615) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 615) false piu_zz_primeb_false_615).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_616 : Bid bool (zz_primeb 616) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 616) (616 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 616) (616 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_616 : Bid bool (zz_in_Pn 1024 616) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 616) false piu_zz_primeb_false_616).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_617 : BidT (zz_in_Pn 1024 617).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 617) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_618 : Bid bool (zz_primeb 618) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 618) (618 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 618) (618 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_618 : Bid bool (zz_in_Pn 1024 618) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 618) false piu_zz_primeb_false_618).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_619 : BidT (zz_in_Pn 1024 619).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 619) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_620 : Bid bool (zz_primeb 620) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 620) (620 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 620) (620 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_620 : Bid bool (zz_in_Pn 1024 620) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 620) false piu_zz_primeb_false_620).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_621 : Bid bool (zz_primeb 621) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 621) (621 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 621) (621 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_621 : Bid bool (zz_in_Pn 1024 621) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 621) false piu_zz_primeb_false_621).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_622 : Bid bool (zz_primeb 622) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 622) (622 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 622) (622 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_622 : Bid bool (zz_in_Pn 1024 622) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 622) false piu_zz_primeb_false_622).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_623 : Bid bool (zz_primeb 623) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 623) (623 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 623) (623 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_623 : Bid bool (zz_in_Pn 1024 623) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 623) false piu_zz_primeb_false_623).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_624 : Bid bool (zz_primeb 624) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 624) (624 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 624) (624 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_624 : Bid bool (zz_in_Pn 1024 624) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 624) false piu_zz_primeb_false_624).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_625 : Bid bool (zz_primeb 625) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 625) (625 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 625) (625 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_625 : Bid bool (zz_in_Pn 1024 625) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 625) false piu_zz_primeb_false_625).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_626 : Bid bool (zz_primeb 626) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 626) (626 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 626) (626 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_626 : Bid bool (zz_in_Pn 1024 626) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 626) false piu_zz_primeb_false_626).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_627 : Bid bool (zz_primeb 627) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 627) (627 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 627) (627 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_627 : Bid bool (zz_in_Pn 1024 627) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 627) false piu_zz_primeb_false_627).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_628 : Bid bool (zz_primeb 628) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 628) (628 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 628) (628 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_628 : Bid bool (zz_in_Pn 1024 628) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 628) false piu_zz_primeb_false_628).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_629 : Bid bool (zz_primeb 629) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 629) (629 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 629) (629 - 1)%nat 17).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_629 : Bid bool (zz_in_Pn 1024 629) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 629) false piu_zz_primeb_false_629).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_630 : Bid bool (zz_primeb 630) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 630) (630 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 630) (630 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_630 : Bid bool (zz_in_Pn 1024 630) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 630) false piu_zz_primeb_false_630).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_631 : BidT (zz_in_Pn 1024 631).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 631) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_632 : Bid bool (zz_primeb 632) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 632) (632 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 632) (632 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_632 : Bid bool (zz_in_Pn 1024 632) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 632) false piu_zz_primeb_false_632).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_633 : Bid bool (zz_primeb 633) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 633) (633 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 633) (633 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_633 : Bid bool (zz_in_Pn 1024 633) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 633) false piu_zz_primeb_false_633).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_634 : Bid bool (zz_primeb 634) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 634) (634 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 634) (634 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_634 : Bid bool (zz_in_Pn 1024 634) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 634) false piu_zz_primeb_false_634).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_635 : Bid bool (zz_primeb 635) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 635) (635 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 635) (635 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_635 : Bid bool (zz_in_Pn 1024 635) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 635) false piu_zz_primeb_false_635).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_636 : Bid bool (zz_primeb 636) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 636) (636 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 636) (636 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_636 : Bid bool (zz_in_Pn 1024 636) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 636) false piu_zz_primeb_false_636).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_637 : Bid bool (zz_primeb 637) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 637) (637 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 637) (637 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_637 : Bid bool (zz_in_Pn 1024 637) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 637) false piu_zz_primeb_false_637).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_638 : Bid bool (zz_primeb 638) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 638) (638 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 638) (638 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_638 : Bid bool (zz_in_Pn 1024 638) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 638) false piu_zz_primeb_false_638).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_639 : Bid bool (zz_primeb 639) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 639) (639 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 639) (639 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_639 : Bid bool (zz_in_Pn 1024 639) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 639) false piu_zz_primeb_false_639).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_640 : Bid bool (zz_primeb 640) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 640) (640 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 640) (640 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_640 : Bid bool (zz_in_Pn 1024 640) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 640) false piu_zz_primeb_false_640).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_641 : BidT (zz_in_Pn 1024 641).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 641) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_642 : Bid bool (zz_primeb 642) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 642) (642 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 642) (642 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_642 : Bid bool (zz_in_Pn 1024 642) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 642) false piu_zz_primeb_false_642).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_643 : BidT (zz_in_Pn 1024 643).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 643) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_644 : Bid bool (zz_primeb 644) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 644) (644 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 644) (644 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_644 : Bid bool (zz_in_Pn 1024 644) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 644) false piu_zz_primeb_false_644).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_645 : Bid bool (zz_primeb 645) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 645) (645 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 645) (645 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_645 : Bid bool (zz_in_Pn 1024 645) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 645) false piu_zz_primeb_false_645).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_646 : Bid bool (zz_primeb 646) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 646) (646 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 646) (646 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_646 : Bid bool (zz_in_Pn 1024 646) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 646) false piu_zz_primeb_false_646).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_647 : BidT (zz_in_Pn 1024 647).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 647) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_648 : Bid bool (zz_primeb 648) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 648) (648 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 648) (648 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_648 : Bid bool (zz_in_Pn 1024 648) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 648) false piu_zz_primeb_false_648).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_649 : Bid bool (zz_primeb 649) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 649) (649 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 649) (649 - 1)%nat 11).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_649 : Bid bool (zz_in_Pn 1024 649) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 649) false piu_zz_primeb_false_649).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_650 : Bid bool (zz_primeb 650) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 650) (650 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 650) (650 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_650 : Bid bool (zz_in_Pn 1024 650) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 650) false piu_zz_primeb_false_650).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_651 : Bid bool (zz_primeb 651) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 651) (651 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 651) (651 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_651 : Bid bool (zz_in_Pn 1024 651) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 651) false piu_zz_primeb_false_651).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_652 : Bid bool (zz_primeb 652) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 652) (652 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 652) (652 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_652 : Bid bool (zz_in_Pn 1024 652) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 652) false piu_zz_primeb_false_652).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_653 : BidT (zz_in_Pn 1024 653).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 653) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_654 : Bid bool (zz_primeb 654) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 654) (654 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 654) (654 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_654 : Bid bool (zz_in_Pn 1024 654) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 654) false piu_zz_primeb_false_654).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_655 : Bid bool (zz_primeb 655) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 655) (655 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 655) (655 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_655 : Bid bool (zz_in_Pn 1024 655) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 655) false piu_zz_primeb_false_655).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_656 : Bid bool (zz_primeb 656) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 656) (656 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 656) (656 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_656 : Bid bool (zz_in_Pn 1024 656) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 656) false piu_zz_primeb_false_656).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_657 : Bid bool (zz_primeb 657) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 657) (657 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 657) (657 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_657 : Bid bool (zz_in_Pn 1024 657) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 657) false piu_zz_primeb_false_657).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_658 : Bid bool (zz_primeb 658) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 658) (658 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 658) (658 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_658 : Bid bool (zz_in_Pn 1024 658) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 658) false piu_zz_primeb_false_658).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_659 : BidT (zz_in_Pn 1024 659).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 659) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_660 : Bid bool (zz_primeb 660) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 660) (660 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 660) (660 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_660 : Bid bool (zz_in_Pn 1024 660) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 660) false piu_zz_primeb_false_660).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_661 : BidT (zz_in_Pn 1024 661).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 661) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_662 : Bid bool (zz_primeb 662) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 662) (662 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 662) (662 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_662 : Bid bool (zz_in_Pn 1024 662) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 662) false piu_zz_primeb_false_662).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_663 : Bid bool (zz_primeb 663) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 663) (663 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 663) (663 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_663 : Bid bool (zz_in_Pn 1024 663) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 663) false piu_zz_primeb_false_663).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_664 : Bid bool (zz_primeb 664) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 664) (664 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 664) (664 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_664 : Bid bool (zz_in_Pn 1024 664) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 664) false piu_zz_primeb_false_664).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_665 : Bid bool (zz_primeb 665) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 665) (665 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 665) (665 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_665 : Bid bool (zz_in_Pn 1024 665) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 665) false piu_zz_primeb_false_665).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_666 : Bid bool (zz_primeb 666) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 666) (666 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 666) (666 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_666 : Bid bool (zz_in_Pn 1024 666) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 666) false piu_zz_primeb_false_666).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_667 : Bid bool (zz_primeb 667) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 667) (667 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 667) (667 - 1)%nat 23).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_667 : Bid bool (zz_in_Pn 1024 667) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 667) false piu_zz_primeb_false_667).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_668 : Bid bool (zz_primeb 668) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 668) (668 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 668) (668 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_668 : Bid bool (zz_in_Pn 1024 668) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 668) false piu_zz_primeb_false_668).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_669 : Bid bool (zz_primeb 669) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 669) (669 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 669) (669 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_669 : Bid bool (zz_in_Pn 1024 669) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 669) false piu_zz_primeb_false_669).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_670 : Bid bool (zz_primeb 670) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 670) (670 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 670) (670 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_670 : Bid bool (zz_in_Pn 1024 670) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 670) false piu_zz_primeb_false_670).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_671 : Bid bool (zz_primeb 671) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 671) (671 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 671) (671 - 1)%nat 11).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_671 : Bid bool (zz_in_Pn 1024 671) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 671) false piu_zz_primeb_false_671).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_672 : Bid bool (zz_primeb 672) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 672) (672 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 672) (672 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_672 : Bid bool (zz_in_Pn 1024 672) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 672) false piu_zz_primeb_false_672).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_673 : BidT (zz_in_Pn 1024 673).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 673) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_674 : Bid bool (zz_primeb 674) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 674) (674 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 674) (674 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_674 : Bid bool (zz_in_Pn 1024 674) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 674) false piu_zz_primeb_false_674).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_675 : Bid bool (zz_primeb 675) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 675) (675 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 675) (675 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_675 : Bid bool (zz_in_Pn 1024 675) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 675) false piu_zz_primeb_false_675).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_676 : Bid bool (zz_primeb 676) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 676) (676 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 676) (676 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_676 : Bid bool (zz_in_Pn 1024 676) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 676) false piu_zz_primeb_false_676).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_677 : BidT (zz_in_Pn 1024 677).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 677) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_678 : Bid bool (zz_primeb 678) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 678) (678 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 678) (678 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_678 : Bid bool (zz_in_Pn 1024 678) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 678) false piu_zz_primeb_false_678).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_679 : Bid bool (zz_primeb 679) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 679) (679 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 679) (679 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_679 : Bid bool (zz_in_Pn 1024 679) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 679) false piu_zz_primeb_false_679).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_680 : Bid bool (zz_primeb 680) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 680) (680 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 680) (680 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_680 : Bid bool (zz_in_Pn 1024 680) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 680) false piu_zz_primeb_false_680).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_681 : Bid bool (zz_primeb 681) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 681) (681 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 681) (681 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_681 : Bid bool (zz_in_Pn 1024 681) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 681) false piu_zz_primeb_false_681).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_682 : Bid bool (zz_primeb 682) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 682) (682 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 682) (682 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_1024_682 : Bid bool (zz_in_Pn 1024 682) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 682) false piu_zz_primeb_false_682).
  reflexivity.
Defined.

(* Section T3: p = 683..1024 -- the window test fails at the
   p <= 2*(1024 mod p) conjunct, so no primality computation is owed. *)

Lemma piu_zz_inPn_1024_683 : Bid bool (zz_in_Pn 1024 683) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 683 (2 * (1024 mod 683))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_684 : Bid bool (zz_in_Pn 1024 684) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 684 (2 * (1024 mod 684))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_685 : Bid bool (zz_in_Pn 1024 685) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 685 (2 * (1024 mod 685))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_686 : Bid bool (zz_in_Pn 1024 686) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 686 (2 * (1024 mod 686))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_687 : Bid bool (zz_in_Pn 1024 687) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 687 (2 * (1024 mod 687))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_688 : Bid bool (zz_in_Pn 1024 688) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 688 (2 * (1024 mod 688))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_689 : Bid bool (zz_in_Pn 1024 689) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 689 (2 * (1024 mod 689))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_690 : Bid bool (zz_in_Pn 1024 690) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 690 (2 * (1024 mod 690))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_691 : Bid bool (zz_in_Pn 1024 691) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 691 (2 * (1024 mod 691))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_692 : Bid bool (zz_in_Pn 1024 692) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 692 (2 * (1024 mod 692))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_693 : Bid bool (zz_in_Pn 1024 693) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 693 (2 * (1024 mod 693))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_694 : Bid bool (zz_in_Pn 1024 694) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 694 (2 * (1024 mod 694))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_695 : Bid bool (zz_in_Pn 1024 695) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 695 (2 * (1024 mod 695))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_696 : Bid bool (zz_in_Pn 1024 696) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 696 (2 * (1024 mod 696))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_697 : Bid bool (zz_in_Pn 1024 697) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 697 (2 * (1024 mod 697))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_698 : Bid bool (zz_in_Pn 1024 698) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 698 (2 * (1024 mod 698))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_699 : Bid bool (zz_in_Pn 1024 699) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 699 (2 * (1024 mod 699))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_700 : Bid bool (zz_in_Pn 1024 700) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 700 (2 * (1024 mod 700))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_701 : Bid bool (zz_in_Pn 1024 701) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 701 (2 * (1024 mod 701))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_702 : Bid bool (zz_in_Pn 1024 702) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 702 (2 * (1024 mod 702))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_703 : Bid bool (zz_in_Pn 1024 703) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 703 (2 * (1024 mod 703))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_704 : Bid bool (zz_in_Pn 1024 704) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 704 (2 * (1024 mod 704))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_705 : Bid bool (zz_in_Pn 1024 705) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 705 (2 * (1024 mod 705))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_706 : Bid bool (zz_in_Pn 1024 706) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 706 (2 * (1024 mod 706))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_707 : Bid bool (zz_in_Pn 1024 707) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 707 (2 * (1024 mod 707))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_708 : Bid bool (zz_in_Pn 1024 708) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 708 (2 * (1024 mod 708))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_709 : Bid bool (zz_in_Pn 1024 709) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 709 (2 * (1024 mod 709))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_710 : Bid bool (zz_in_Pn 1024 710) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 710 (2 * (1024 mod 710))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_711 : Bid bool (zz_in_Pn 1024 711) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 711 (2 * (1024 mod 711))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_712 : Bid bool (zz_in_Pn 1024 712) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 712 (2 * (1024 mod 712))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_713 : Bid bool (zz_in_Pn 1024 713) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 713 (2 * (1024 mod 713))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_714 : Bid bool (zz_in_Pn 1024 714) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 714 (2 * (1024 mod 714))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_715 : Bid bool (zz_in_Pn 1024 715) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 715 (2 * (1024 mod 715))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_716 : Bid bool (zz_in_Pn 1024 716) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 716 (2 * (1024 mod 716))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_717 : Bid bool (zz_in_Pn 1024 717) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 717 (2 * (1024 mod 717))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_718 : Bid bool (zz_in_Pn 1024 718) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 718 (2 * (1024 mod 718))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_719 : Bid bool (zz_in_Pn 1024 719) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 719 (2 * (1024 mod 719))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_720 : Bid bool (zz_in_Pn 1024 720) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 720 (2 * (1024 mod 720))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_721 : Bid bool (zz_in_Pn 1024 721) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 721 (2 * (1024 mod 721))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_722 : Bid bool (zz_in_Pn 1024 722) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 722 (2 * (1024 mod 722))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_723 : Bid bool (zz_in_Pn 1024 723) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 723 (2 * (1024 mod 723))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_724 : Bid bool (zz_in_Pn 1024 724) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 724 (2 * (1024 mod 724))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_725 : Bid bool (zz_in_Pn 1024 725) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 725 (2 * (1024 mod 725))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_726 : Bid bool (zz_in_Pn 1024 726) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 726 (2 * (1024 mod 726))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_727 : Bid bool (zz_in_Pn 1024 727) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 727 (2 * (1024 mod 727))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_728 : Bid bool (zz_in_Pn 1024 728) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 728 (2 * (1024 mod 728))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_729 : Bid bool (zz_in_Pn 1024 729) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 729 (2 * (1024 mod 729))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_730 : Bid bool (zz_in_Pn 1024 730) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 730 (2 * (1024 mod 730))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_731 : Bid bool (zz_in_Pn 1024 731) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 731 (2 * (1024 mod 731))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_732 : Bid bool (zz_in_Pn 1024 732) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 732 (2 * (1024 mod 732))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_733 : Bid bool (zz_in_Pn 1024 733) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 733 (2 * (1024 mod 733))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_734 : Bid bool (zz_in_Pn 1024 734) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 734 (2 * (1024 mod 734))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_735 : Bid bool (zz_in_Pn 1024 735) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 735 (2 * (1024 mod 735))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_736 : Bid bool (zz_in_Pn 1024 736) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 736 (2 * (1024 mod 736))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_737 : Bid bool (zz_in_Pn 1024 737) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 737 (2 * (1024 mod 737))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_738 : Bid bool (zz_in_Pn 1024 738) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 738 (2 * (1024 mod 738))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_739 : Bid bool (zz_in_Pn 1024 739) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 739 (2 * (1024 mod 739))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_740 : Bid bool (zz_in_Pn 1024 740) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 740 (2 * (1024 mod 740))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_741 : Bid bool (zz_in_Pn 1024 741) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 741 (2 * (1024 mod 741))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_742 : Bid bool (zz_in_Pn 1024 742) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 742 (2 * (1024 mod 742))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_743 : Bid bool (zz_in_Pn 1024 743) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 743 (2 * (1024 mod 743))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_744 : Bid bool (zz_in_Pn 1024 744) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 744 (2 * (1024 mod 744))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_745 : Bid bool (zz_in_Pn 1024 745) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 745 (2 * (1024 mod 745))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_746 : Bid bool (zz_in_Pn 1024 746) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 746 (2 * (1024 mod 746))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_747 : Bid bool (zz_in_Pn 1024 747) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 747 (2 * (1024 mod 747))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_748 : Bid bool (zz_in_Pn 1024 748) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 748 (2 * (1024 mod 748))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_749 : Bid bool (zz_in_Pn 1024 749) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 749 (2 * (1024 mod 749))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_750 : Bid bool (zz_in_Pn 1024 750) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 750 (2 * (1024 mod 750))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_751 : Bid bool (zz_in_Pn 1024 751) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 751 (2 * (1024 mod 751))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_752 : Bid bool (zz_in_Pn 1024 752) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 752 (2 * (1024 mod 752))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_753 : Bid bool (zz_in_Pn 1024 753) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 753 (2 * (1024 mod 753))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_754 : Bid bool (zz_in_Pn 1024 754) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 754 (2 * (1024 mod 754))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_755 : Bid bool (zz_in_Pn 1024 755) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 755 (2 * (1024 mod 755))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_756 : Bid bool (zz_in_Pn 1024 756) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 756 (2 * (1024 mod 756))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_757 : Bid bool (zz_in_Pn 1024 757) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 757 (2 * (1024 mod 757))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_758 : Bid bool (zz_in_Pn 1024 758) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 758 (2 * (1024 mod 758))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_759 : Bid bool (zz_in_Pn 1024 759) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 759 (2 * (1024 mod 759))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_760 : Bid bool (zz_in_Pn 1024 760) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 760 (2 * (1024 mod 760))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_761 : Bid bool (zz_in_Pn 1024 761) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 761 (2 * (1024 mod 761))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_762 : Bid bool (zz_in_Pn 1024 762) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 762 (2 * (1024 mod 762))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_763 : Bid bool (zz_in_Pn 1024 763) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 763 (2 * (1024 mod 763))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_764 : Bid bool (zz_in_Pn 1024 764) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 764 (2 * (1024 mod 764))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_765 : Bid bool (zz_in_Pn 1024 765) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 765 (2 * (1024 mod 765))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_766 : Bid bool (zz_in_Pn 1024 766) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 766 (2 * (1024 mod 766))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_767 : Bid bool (zz_in_Pn 1024 767) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 767 (2 * (1024 mod 767))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_768 : Bid bool (zz_in_Pn 1024 768) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 768 (2 * (1024 mod 768))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_769 : Bid bool (zz_in_Pn 1024 769) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 769 (2 * (1024 mod 769))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_770 : Bid bool (zz_in_Pn 1024 770) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 770 (2 * (1024 mod 770))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_771 : Bid bool (zz_in_Pn 1024 771) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 771 (2 * (1024 mod 771))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_772 : Bid bool (zz_in_Pn 1024 772) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 772 (2 * (1024 mod 772))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_773 : Bid bool (zz_in_Pn 1024 773) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 773 (2 * (1024 mod 773))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_774 : Bid bool (zz_in_Pn 1024 774) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 774 (2 * (1024 mod 774))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_775 : Bid bool (zz_in_Pn 1024 775) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 775 (2 * (1024 mod 775))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_776 : Bid bool (zz_in_Pn 1024 776) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 776 (2 * (1024 mod 776))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_777 : Bid bool (zz_in_Pn 1024 777) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 777 (2 * (1024 mod 777))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_778 : Bid bool (zz_in_Pn 1024 778) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 778 (2 * (1024 mod 778))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_779 : Bid bool (zz_in_Pn 1024 779) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 779 (2 * (1024 mod 779))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_780 : Bid bool (zz_in_Pn 1024 780) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 780 (2 * (1024 mod 780))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_781 : Bid bool (zz_in_Pn 1024 781) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 781 (2 * (1024 mod 781))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_782 : Bid bool (zz_in_Pn 1024 782) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 782 (2 * (1024 mod 782))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_783 : Bid bool (zz_in_Pn 1024 783) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 783 (2 * (1024 mod 783))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_784 : Bid bool (zz_in_Pn 1024 784) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 784 (2 * (1024 mod 784))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_785 : Bid bool (zz_in_Pn 1024 785) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 785 (2 * (1024 mod 785))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_786 : Bid bool (zz_in_Pn 1024 786) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 786 (2 * (1024 mod 786))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_787 : Bid bool (zz_in_Pn 1024 787) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 787 (2 * (1024 mod 787))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_788 : Bid bool (zz_in_Pn 1024 788) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 788 (2 * (1024 mod 788))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_789 : Bid bool (zz_in_Pn 1024 789) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 789 (2 * (1024 mod 789))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_790 : Bid bool (zz_in_Pn 1024 790) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 790 (2 * (1024 mod 790))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_791 : Bid bool (zz_in_Pn 1024 791) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 791 (2 * (1024 mod 791))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_792 : Bid bool (zz_in_Pn 1024 792) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 792 (2 * (1024 mod 792))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_793 : Bid bool (zz_in_Pn 1024 793) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 793 (2 * (1024 mod 793))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_794 : Bid bool (zz_in_Pn 1024 794) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 794 (2 * (1024 mod 794))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_795 : Bid bool (zz_in_Pn 1024 795) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 795 (2 * (1024 mod 795))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_796 : Bid bool (zz_in_Pn 1024 796) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 796 (2 * (1024 mod 796))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_797 : Bid bool (zz_in_Pn 1024 797) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 797 (2 * (1024 mod 797))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_798 : Bid bool (zz_in_Pn 1024 798) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 798 (2 * (1024 mod 798))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_799 : Bid bool (zz_in_Pn 1024 799) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 799 (2 * (1024 mod 799))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_800 : Bid bool (zz_in_Pn 1024 800) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 800 (2 * (1024 mod 800))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_801 : Bid bool (zz_in_Pn 1024 801) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 801 (2 * (1024 mod 801))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_802 : Bid bool (zz_in_Pn 1024 802) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 802 (2 * (1024 mod 802))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_803 : Bid bool (zz_in_Pn 1024 803) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 803 (2 * (1024 mod 803))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_804 : Bid bool (zz_in_Pn 1024 804) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 804 (2 * (1024 mod 804))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_805 : Bid bool (zz_in_Pn 1024 805) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 805 (2 * (1024 mod 805))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_806 : Bid bool (zz_in_Pn 1024 806) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 806 (2 * (1024 mod 806))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_807 : Bid bool (zz_in_Pn 1024 807) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 807 (2 * (1024 mod 807))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_808 : Bid bool (zz_in_Pn 1024 808) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 808 (2 * (1024 mod 808))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_809 : Bid bool (zz_in_Pn 1024 809) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 809 (2 * (1024 mod 809))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_810 : Bid bool (zz_in_Pn 1024 810) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 810 (2 * (1024 mod 810))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_811 : Bid bool (zz_in_Pn 1024 811) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 811 (2 * (1024 mod 811))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_812 : Bid bool (zz_in_Pn 1024 812) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 812 (2 * (1024 mod 812))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_813 : Bid bool (zz_in_Pn 1024 813) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 813 (2 * (1024 mod 813))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_814 : Bid bool (zz_in_Pn 1024 814) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 814 (2 * (1024 mod 814))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_815 : Bid bool (zz_in_Pn 1024 815) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 815 (2 * (1024 mod 815))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_816 : Bid bool (zz_in_Pn 1024 816) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 816 (2 * (1024 mod 816))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_817 : Bid bool (zz_in_Pn 1024 817) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 817 (2 * (1024 mod 817))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_818 : Bid bool (zz_in_Pn 1024 818) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 818 (2 * (1024 mod 818))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_819 : Bid bool (zz_in_Pn 1024 819) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 819 (2 * (1024 mod 819))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_820 : Bid bool (zz_in_Pn 1024 820) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 820 (2 * (1024 mod 820))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_821 : Bid bool (zz_in_Pn 1024 821) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 821 (2 * (1024 mod 821))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_822 : Bid bool (zz_in_Pn 1024 822) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 822 (2 * (1024 mod 822))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_823 : Bid bool (zz_in_Pn 1024 823) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 823 (2 * (1024 mod 823))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_824 : Bid bool (zz_in_Pn 1024 824) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 824 (2 * (1024 mod 824))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_825 : Bid bool (zz_in_Pn 1024 825) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 825 (2 * (1024 mod 825))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_826 : Bid bool (zz_in_Pn 1024 826) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 826 (2 * (1024 mod 826))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_827 : Bid bool (zz_in_Pn 1024 827) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 827 (2 * (1024 mod 827))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_828 : Bid bool (zz_in_Pn 1024 828) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 828 (2 * (1024 mod 828))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_829 : Bid bool (zz_in_Pn 1024 829) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 829 (2 * (1024 mod 829))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_830 : Bid bool (zz_in_Pn 1024 830) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 830 (2 * (1024 mod 830))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_831 : Bid bool (zz_in_Pn 1024 831) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 831 (2 * (1024 mod 831))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_832 : Bid bool (zz_in_Pn 1024 832) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 832 (2 * (1024 mod 832))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_833 : Bid bool (zz_in_Pn 1024 833) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 833 (2 * (1024 mod 833))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_834 : Bid bool (zz_in_Pn 1024 834) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 834 (2 * (1024 mod 834))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_835 : Bid bool (zz_in_Pn 1024 835) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 835 (2 * (1024 mod 835))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_836 : Bid bool (zz_in_Pn 1024 836) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 836 (2 * (1024 mod 836))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_837 : Bid bool (zz_in_Pn 1024 837) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 837 (2 * (1024 mod 837))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_838 : Bid bool (zz_in_Pn 1024 838) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 838 (2 * (1024 mod 838))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_839 : Bid bool (zz_in_Pn 1024 839) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 839 (2 * (1024 mod 839))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_840 : Bid bool (zz_in_Pn 1024 840) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 840 (2 * (1024 mod 840))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_841 : Bid bool (zz_in_Pn 1024 841) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 841 (2 * (1024 mod 841))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_842 : Bid bool (zz_in_Pn 1024 842) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 842 (2 * (1024 mod 842))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_843 : Bid bool (zz_in_Pn 1024 843) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 843 (2 * (1024 mod 843))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_844 : Bid bool (zz_in_Pn 1024 844) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 844 (2 * (1024 mod 844))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_845 : Bid bool (zz_in_Pn 1024 845) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 845 (2 * (1024 mod 845))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_846 : Bid bool (zz_in_Pn 1024 846) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 846 (2 * (1024 mod 846))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_847 : Bid bool (zz_in_Pn 1024 847) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 847 (2 * (1024 mod 847))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_848 : Bid bool (zz_in_Pn 1024 848) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 848 (2 * (1024 mod 848))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_849 : Bid bool (zz_in_Pn 1024 849) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 849 (2 * (1024 mod 849))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_850 : Bid bool (zz_in_Pn 1024 850) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 850 (2 * (1024 mod 850))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_851 : Bid bool (zz_in_Pn 1024 851) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 851 (2 * (1024 mod 851))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_852 : Bid bool (zz_in_Pn 1024 852) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 852 (2 * (1024 mod 852))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_853 : Bid bool (zz_in_Pn 1024 853) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 853 (2 * (1024 mod 853))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_854 : Bid bool (zz_in_Pn 1024 854) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 854 (2 * (1024 mod 854))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_855 : Bid bool (zz_in_Pn 1024 855) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 855 (2 * (1024 mod 855))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_856 : Bid bool (zz_in_Pn 1024 856) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 856 (2 * (1024 mod 856))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_857 : Bid bool (zz_in_Pn 1024 857) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 857 (2 * (1024 mod 857))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_858 : Bid bool (zz_in_Pn 1024 858) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 858 (2 * (1024 mod 858))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_859 : Bid bool (zz_in_Pn 1024 859) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 859 (2 * (1024 mod 859))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_860 : Bid bool (zz_in_Pn 1024 860) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 860 (2 * (1024 mod 860))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_861 : Bid bool (zz_in_Pn 1024 861) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 861 (2 * (1024 mod 861))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_862 : Bid bool (zz_in_Pn 1024 862) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 862 (2 * (1024 mod 862))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_863 : Bid bool (zz_in_Pn 1024 863) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 863 (2 * (1024 mod 863))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_864 : Bid bool (zz_in_Pn 1024 864) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 864 (2 * (1024 mod 864))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_865 : Bid bool (zz_in_Pn 1024 865) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 865 (2 * (1024 mod 865))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_866 : Bid bool (zz_in_Pn 1024 866) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 866 (2 * (1024 mod 866))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_867 : Bid bool (zz_in_Pn 1024 867) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 867 (2 * (1024 mod 867))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_868 : Bid bool (zz_in_Pn 1024 868) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 868 (2 * (1024 mod 868))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_869 : Bid bool (zz_in_Pn 1024 869) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 869 (2 * (1024 mod 869))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_870 : Bid bool (zz_in_Pn 1024 870) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 870 (2 * (1024 mod 870))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_871 : Bid bool (zz_in_Pn 1024 871) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 871 (2 * (1024 mod 871))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_872 : Bid bool (zz_in_Pn 1024 872) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 872 (2 * (1024 mod 872))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_873 : Bid bool (zz_in_Pn 1024 873) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 873 (2 * (1024 mod 873))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_874 : Bid bool (zz_in_Pn 1024 874) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 874 (2 * (1024 mod 874))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_875 : Bid bool (zz_in_Pn 1024 875) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 875 (2 * (1024 mod 875))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_876 : Bid bool (zz_in_Pn 1024 876) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 876 (2 * (1024 mod 876))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_877 : Bid bool (zz_in_Pn 1024 877) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 877 (2 * (1024 mod 877))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_878 : Bid bool (zz_in_Pn 1024 878) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 878 (2 * (1024 mod 878))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_879 : Bid bool (zz_in_Pn 1024 879) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 879 (2 * (1024 mod 879))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_880 : Bid bool (zz_in_Pn 1024 880) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 880 (2 * (1024 mod 880))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_881 : Bid bool (zz_in_Pn 1024 881) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 881 (2 * (1024 mod 881))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_882 : Bid bool (zz_in_Pn 1024 882) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 882 (2 * (1024 mod 882))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_883 : Bid bool (zz_in_Pn 1024 883) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 883 (2 * (1024 mod 883))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_884 : Bid bool (zz_in_Pn 1024 884) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 884 (2 * (1024 mod 884))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_885 : Bid bool (zz_in_Pn 1024 885) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 885 (2 * (1024 mod 885))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_886 : Bid bool (zz_in_Pn 1024 886) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 886 (2 * (1024 mod 886))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_887 : Bid bool (zz_in_Pn 1024 887) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 887 (2 * (1024 mod 887))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_888 : Bid bool (zz_in_Pn 1024 888) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 888 (2 * (1024 mod 888))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_889 : Bid bool (zz_in_Pn 1024 889) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 889 (2 * (1024 mod 889))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_890 : Bid bool (zz_in_Pn 1024 890) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 890 (2 * (1024 mod 890))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_891 : Bid bool (zz_in_Pn 1024 891) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 891 (2 * (1024 mod 891))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_892 : Bid bool (zz_in_Pn 1024 892) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 892 (2 * (1024 mod 892))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_893 : Bid bool (zz_in_Pn 1024 893) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 893 (2 * (1024 mod 893))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_894 : Bid bool (zz_in_Pn 1024 894) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 894 (2 * (1024 mod 894))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_895 : Bid bool (zz_in_Pn 1024 895) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 895 (2 * (1024 mod 895))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_896 : Bid bool (zz_in_Pn 1024 896) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 896 (2 * (1024 mod 896))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_897 : Bid bool (zz_in_Pn 1024 897) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 897 (2 * (1024 mod 897))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_898 : Bid bool (zz_in_Pn 1024 898) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 898 (2 * (1024 mod 898))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_899 : Bid bool (zz_in_Pn 1024 899) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 899 (2 * (1024 mod 899))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_900 : Bid bool (zz_in_Pn 1024 900) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 900 (2 * (1024 mod 900))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_901 : Bid bool (zz_in_Pn 1024 901) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 901 (2 * (1024 mod 901))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_902 : Bid bool (zz_in_Pn 1024 902) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 902 (2 * (1024 mod 902))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_903 : Bid bool (zz_in_Pn 1024 903) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 903 (2 * (1024 mod 903))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_904 : Bid bool (zz_in_Pn 1024 904) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 904 (2 * (1024 mod 904))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_905 : Bid bool (zz_in_Pn 1024 905) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 905 (2 * (1024 mod 905))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_906 : Bid bool (zz_in_Pn 1024 906) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 906 (2 * (1024 mod 906))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_907 : Bid bool (zz_in_Pn 1024 907) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 907 (2 * (1024 mod 907))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_908 : Bid bool (zz_in_Pn 1024 908) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 908 (2 * (1024 mod 908))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_909 : Bid bool (zz_in_Pn 1024 909) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 909 (2 * (1024 mod 909))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_910 : Bid bool (zz_in_Pn 1024 910) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 910 (2 * (1024 mod 910))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_911 : Bid bool (zz_in_Pn 1024 911) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 911 (2 * (1024 mod 911))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_912 : Bid bool (zz_in_Pn 1024 912) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 912 (2 * (1024 mod 912))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_913 : Bid bool (zz_in_Pn 1024 913) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 913 (2 * (1024 mod 913))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_914 : Bid bool (zz_in_Pn 1024 914) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 914 (2 * (1024 mod 914))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_915 : Bid bool (zz_in_Pn 1024 915) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 915 (2 * (1024 mod 915))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_916 : Bid bool (zz_in_Pn 1024 916) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 916 (2 * (1024 mod 916))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_917 : Bid bool (zz_in_Pn 1024 917) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 917 (2 * (1024 mod 917))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_918 : Bid bool (zz_in_Pn 1024 918) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 918 (2 * (1024 mod 918))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_919 : Bid bool (zz_in_Pn 1024 919) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 919 (2 * (1024 mod 919))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_920 : Bid bool (zz_in_Pn 1024 920) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 920 (2 * (1024 mod 920))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_921 : Bid bool (zz_in_Pn 1024 921) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 921 (2 * (1024 mod 921))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_922 : Bid bool (zz_in_Pn 1024 922) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 922 (2 * (1024 mod 922))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_923 : Bid bool (zz_in_Pn 1024 923) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 923 (2 * (1024 mod 923))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_924 : Bid bool (zz_in_Pn 1024 924) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 924 (2 * (1024 mod 924))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_925 : Bid bool (zz_in_Pn 1024 925) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 925 (2 * (1024 mod 925))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_926 : Bid bool (zz_in_Pn 1024 926) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 926 (2 * (1024 mod 926))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_927 : Bid bool (zz_in_Pn 1024 927) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 927 (2 * (1024 mod 927))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_928 : Bid bool (zz_in_Pn 1024 928) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 928 (2 * (1024 mod 928))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_929 : Bid bool (zz_in_Pn 1024 929) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 929 (2 * (1024 mod 929))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_930 : Bid bool (zz_in_Pn 1024 930) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 930 (2 * (1024 mod 930))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_931 : Bid bool (zz_in_Pn 1024 931) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 931 (2 * (1024 mod 931))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_932 : Bid bool (zz_in_Pn 1024 932) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 932 (2 * (1024 mod 932))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_933 : Bid bool (zz_in_Pn 1024 933) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 933 (2 * (1024 mod 933))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_934 : Bid bool (zz_in_Pn 1024 934) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 934 (2 * (1024 mod 934))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_935 : Bid bool (zz_in_Pn 1024 935) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 935 (2 * (1024 mod 935))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_936 : Bid bool (zz_in_Pn 1024 936) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 936 (2 * (1024 mod 936))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_937 : Bid bool (zz_in_Pn 1024 937) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 937 (2 * (1024 mod 937))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_938 : Bid bool (zz_in_Pn 1024 938) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 938 (2 * (1024 mod 938))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_939 : Bid bool (zz_in_Pn 1024 939) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 939 (2 * (1024 mod 939))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_940 : Bid bool (zz_in_Pn 1024 940) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 940 (2 * (1024 mod 940))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_941 : Bid bool (zz_in_Pn 1024 941) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 941 (2 * (1024 mod 941))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_942 : Bid bool (zz_in_Pn 1024 942) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 942 (2 * (1024 mod 942))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_943 : Bid bool (zz_in_Pn 1024 943) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 943 (2 * (1024 mod 943))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_944 : Bid bool (zz_in_Pn 1024 944) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 944 (2 * (1024 mod 944))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_945 : Bid bool (zz_in_Pn 1024 945) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 945 (2 * (1024 mod 945))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_946 : Bid bool (zz_in_Pn 1024 946) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 946 (2 * (1024 mod 946))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_947 : Bid bool (zz_in_Pn 1024 947) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 947 (2 * (1024 mod 947))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_948 : Bid bool (zz_in_Pn 1024 948) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 948 (2 * (1024 mod 948))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_949 : Bid bool (zz_in_Pn 1024 949) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 949 (2 * (1024 mod 949))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_950 : Bid bool (zz_in_Pn 1024 950) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 950 (2 * (1024 mod 950))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_951 : Bid bool (zz_in_Pn 1024 951) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 951 (2 * (1024 mod 951))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_952 : Bid bool (zz_in_Pn 1024 952) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 952 (2 * (1024 mod 952))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_953 : Bid bool (zz_in_Pn 1024 953) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 953 (2 * (1024 mod 953))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_954 : Bid bool (zz_in_Pn 1024 954) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 954 (2 * (1024 mod 954))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_955 : Bid bool (zz_in_Pn 1024 955) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 955 (2 * (1024 mod 955))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_956 : Bid bool (zz_in_Pn 1024 956) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 956 (2 * (1024 mod 956))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_957 : Bid bool (zz_in_Pn 1024 957) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 957 (2 * (1024 mod 957))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_958 : Bid bool (zz_in_Pn 1024 958) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 958 (2 * (1024 mod 958))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_959 : Bid bool (zz_in_Pn 1024 959) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 959 (2 * (1024 mod 959))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_960 : Bid bool (zz_in_Pn 1024 960) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 960 (2 * (1024 mod 960))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_961 : Bid bool (zz_in_Pn 1024 961) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 961 (2 * (1024 mod 961))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_962 : Bid bool (zz_in_Pn 1024 962) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 962 (2 * (1024 mod 962))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_963 : Bid bool (zz_in_Pn 1024 963) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 963 (2 * (1024 mod 963))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_964 : Bid bool (zz_in_Pn 1024 964) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 964 (2 * (1024 mod 964))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_965 : Bid bool (zz_in_Pn 1024 965) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 965 (2 * (1024 mod 965))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_966 : Bid bool (zz_in_Pn 1024 966) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 966 (2 * (1024 mod 966))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_967 : Bid bool (zz_in_Pn 1024 967) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 967 (2 * (1024 mod 967))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_968 : Bid bool (zz_in_Pn 1024 968) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 968 (2 * (1024 mod 968))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_969 : Bid bool (zz_in_Pn 1024 969) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 969 (2 * (1024 mod 969))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_970 : Bid bool (zz_in_Pn 1024 970) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 970 (2 * (1024 mod 970))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_971 : Bid bool (zz_in_Pn 1024 971) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 971 (2 * (1024 mod 971))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_972 : Bid bool (zz_in_Pn 1024 972) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 972 (2 * (1024 mod 972))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_973 : Bid bool (zz_in_Pn 1024 973) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 973 (2 * (1024 mod 973))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_974 : Bid bool (zz_in_Pn 1024 974) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 974 (2 * (1024 mod 974))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_975 : Bid bool (zz_in_Pn 1024 975) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 975 (2 * (1024 mod 975))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_976 : Bid bool (zz_in_Pn 1024 976) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 976 (2 * (1024 mod 976))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_977 : Bid bool (zz_in_Pn 1024 977) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 977 (2 * (1024 mod 977))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_978 : Bid bool (zz_in_Pn 1024 978) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 978 (2 * (1024 mod 978))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_979 : Bid bool (zz_in_Pn 1024 979) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 979 (2 * (1024 mod 979))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_980 : Bid bool (zz_in_Pn 1024 980) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 980 (2 * (1024 mod 980))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_981 : Bid bool (zz_in_Pn 1024 981) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 981 (2 * (1024 mod 981))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_982 : Bid bool (zz_in_Pn 1024 982) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 982 (2 * (1024 mod 982))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_983 : Bid bool (zz_in_Pn 1024 983) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 983 (2 * (1024 mod 983))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_984 : Bid bool (zz_in_Pn 1024 984) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 984 (2 * (1024 mod 984))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_985 : Bid bool (zz_in_Pn 1024 985) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 985 (2 * (1024 mod 985))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_986 : Bid bool (zz_in_Pn 1024 986) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 986 (2 * (1024 mod 986))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_987 : Bid bool (zz_in_Pn 1024 987) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 987 (2 * (1024 mod 987))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_988 : Bid bool (zz_in_Pn 1024 988) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 988 (2 * (1024 mod 988))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_989 : Bid bool (zz_in_Pn 1024 989) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 989 (2 * (1024 mod 989))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_990 : Bid bool (zz_in_Pn 1024 990) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 990 (2 * (1024 mod 990))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_991 : Bid bool (zz_in_Pn 1024 991) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 991 (2 * (1024 mod 991))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_992 : Bid bool (zz_in_Pn 1024 992) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 992 (2 * (1024 mod 992))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_993 : Bid bool (zz_in_Pn 1024 993) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 993 (2 * (1024 mod 993))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_994 : Bid bool (zz_in_Pn 1024 994) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 994 (2 * (1024 mod 994))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_995 : Bid bool (zz_in_Pn 1024 995) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 995 (2 * (1024 mod 995))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_996 : Bid bool (zz_in_Pn 1024 996) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 996 (2 * (1024 mod 996))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_997 : Bid bool (zz_in_Pn 1024 997) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 997 (2 * (1024 mod 997))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_998 : Bid bool (zz_in_Pn 1024 998) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 998 (2 * (1024 mod 998))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_999 : Bid bool (zz_in_Pn 1024 999) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 999 (2 * (1024 mod 999))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1000 : Bid bool (zz_in_Pn 1024 1000) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1000 (2 * (1024 mod 1000))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1001 : Bid bool (zz_in_Pn 1024 1001) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1001 (2 * (1024 mod 1001))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1002 : Bid bool (zz_in_Pn 1024 1002) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1002 (2 * (1024 mod 1002))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1003 : Bid bool (zz_in_Pn 1024 1003) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1003 (2 * (1024 mod 1003))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1004 : Bid bool (zz_in_Pn 1024 1004) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1004 (2 * (1024 mod 1004))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1005 : Bid bool (zz_in_Pn 1024 1005) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1005 (2 * (1024 mod 1005))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1006 : Bid bool (zz_in_Pn 1024 1006) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1006 (2 * (1024 mod 1006))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1007 : Bid bool (zz_in_Pn 1024 1007) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1007 (2 * (1024 mod 1007))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1008 : Bid bool (zz_in_Pn 1024 1008) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1008 (2 * (1024 mod 1008))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1009 : Bid bool (zz_in_Pn 1024 1009) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1009 (2 * (1024 mod 1009))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1010 : Bid bool (zz_in_Pn 1024 1010) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1010 (2 * (1024 mod 1010))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1011 : Bid bool (zz_in_Pn 1024 1011) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1011 (2 * (1024 mod 1011))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1012 : Bid bool (zz_in_Pn 1024 1012) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1012 (2 * (1024 mod 1012))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1013 : Bid bool (zz_in_Pn 1024 1013) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1013 (2 * (1024 mod 1013))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1014 : Bid bool (zz_in_Pn 1024 1014) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1014 (2 * (1024 mod 1014))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1015 : Bid bool (zz_in_Pn 1024 1015) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1015 (2 * (1024 mod 1015))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1016 : Bid bool (zz_in_Pn 1024 1016) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1016 (2 * (1024 mod 1016))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1017 : Bid bool (zz_in_Pn 1024 1017) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1017 (2 * (1024 mod 1017))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1018 : Bid bool (zz_in_Pn 1024 1018) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1018 (2 * (1024 mod 1018))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1019 : Bid bool (zz_in_Pn 1024 1019) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1019 (2 * (1024 mod 1019))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1020 : Bid bool (zz_in_Pn 1024 1020) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1020 (2 * (1024 mod 1020))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1021 : Bid bool (zz_in_Pn 1024 1021) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1021 (2 * (1024 mod 1021))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1022 : Bid bool (zz_in_Pn 1024 1022) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1022 (2 * (1024 mod 1022))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1023 : Bid bool (zz_in_Pn 1024 1023) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1023 (2 * (1024 mod 1023))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_1024_1024 : Bid bool (zz_in_Pn 1024 1024) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.leb 1024 (2 * (1024 mod 1024))) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

(* ============================================================ *)
(* Section A: assumption audit -- every theorem of this piece,   *)
(* in declaration order.                                        *)
(* ============================================================ *)

Print Assumptions piu_zz_inPn_1024_513.
Print Assumptions piu_zz_inPn_1024_514.
Print Assumptions piu_zz_inPn_1024_515.
Print Assumptions piu_zz_inPn_1024_516.
Print Assumptions piu_zz_inPn_1024_517.
Print Assumptions piu_zz_inPn_1024_518.
Print Assumptions piu_zz_inPn_1024_519.
Print Assumptions piu_zz_inPn_1024_520.
Print Assumptions piu_zz_inPn_1024_521.
Print Assumptions piu_zz_inPn_1024_522.
Print Assumptions piu_zz_inPn_1024_523.
Print Assumptions piu_zz_inPn_1024_524.
Print Assumptions piu_zz_inPn_1024_525.
Print Assumptions piu_zz_inPn_1024_526.
Print Assumptions piu_zz_inPn_1024_527.
Print Assumptions piu_zz_inPn_1024_528.
Print Assumptions piu_zz_inPn_1024_529.
Print Assumptions piu_zz_inPn_1024_530.
Print Assumptions piu_zz_inPn_1024_531.
Print Assumptions piu_zz_inPn_1024_532.
Print Assumptions piu_zz_inPn_1024_533.
Print Assumptions piu_zz_inPn_1024_534.
Print Assumptions piu_zz_inPn_1024_535.
Print Assumptions piu_zz_inPn_1024_536.
Print Assumptions piu_zz_inPn_1024_537.
Print Assumptions piu_zz_inPn_1024_538.
Print Assumptions piu_zz_inPn_1024_539.
Print Assumptions piu_zz_inPn_1024_540.
Print Assumptions piu_zz_inPn_1024_541.
Print Assumptions piu_zz_inPn_1024_542.
Print Assumptions piu_zz_inPn_1024_543.
Print Assumptions piu_zz_inPn_1024_544.
Print Assumptions piu_zz_inPn_1024_545.
Print Assumptions piu_zz_inPn_1024_546.
Print Assumptions piu_zz_inPn_1024_547.
Print Assumptions piu_zz_inPn_1024_548.
Print Assumptions piu_zz_inPn_1024_549.
Print Assumptions piu_zz_inPn_1024_550.
Print Assumptions piu_zz_inPn_1024_551.
Print Assumptions piu_zz_inPn_1024_552.
Print Assumptions piu_zz_inPn_1024_553.
Print Assumptions piu_zz_inPn_1024_554.
Print Assumptions piu_zz_inPn_1024_555.
Print Assumptions piu_zz_inPn_1024_556.
Print Assumptions piu_zz_inPn_1024_557.
Print Assumptions piu_zz_inPn_1024_558.
Print Assumptions piu_zz_inPn_1024_559.
Print Assumptions piu_zz_inPn_1024_560.
Print Assumptions piu_zz_inPn_1024_561.
Print Assumptions piu_zz_inPn_1024_562.
Print Assumptions piu_zz_inPn_1024_563.
Print Assumptions piu_zz_inPn_1024_564.
Print Assumptions piu_zz_inPn_1024_565.
Print Assumptions piu_zz_inPn_1024_566.
Print Assumptions piu_zz_inPn_1024_567.
Print Assumptions piu_zz_inPn_1024_568.
Print Assumptions piu_zz_inPn_1024_569.
Print Assumptions piu_zz_inPn_1024_570.
Print Assumptions piu_zz_inPn_1024_571.
Print Assumptions piu_zz_inPn_1024_572.
Print Assumptions piu_zz_inPn_1024_573.
Print Assumptions piu_zz_inPn_1024_574.
Print Assumptions piu_zz_inPn_1024_575.
Print Assumptions piu_zz_inPn_1024_576.
Print Assumptions piu_zz_inPn_1024_577.
Print Assumptions piu_zz_inPn_1024_578.
Print Assumptions piu_zz_inPn_1024_579.
Print Assumptions piu_zz_inPn_1024_580.
Print Assumptions piu_zz_inPn_1024_581.
Print Assumptions piu_zz_inPn_1024_582.
Print Assumptions piu_zz_inPn_1024_583.
Print Assumptions piu_zz_inPn_1024_584.
Print Assumptions piu_zz_inPn_1024_585.
Print Assumptions piu_zz_inPn_1024_586.
Print Assumptions piu_zz_inPn_1024_587.
Print Assumptions piu_zz_inPn_1024_588.
Print Assumptions piu_zz_inPn_1024_589.
Print Assumptions piu_zz_inPn_1024_590.
Print Assumptions piu_zz_inPn_1024_591.
Print Assumptions piu_zz_inPn_1024_592.
Print Assumptions piu_zz_inPn_1024_593.
Print Assumptions piu_zz_inPn_1024_594.
Print Assumptions piu_zz_inPn_1024_595.
Print Assumptions piu_zz_inPn_1024_596.
Print Assumptions piu_zz_inPn_1024_597.
Print Assumptions piu_zz_inPn_1024_598.
Print Assumptions piu_zz_inPn_1024_599.
Print Assumptions piu_zz_inPn_1024_600.
Print Assumptions piu_zz_inPn_1024_601.
Print Assumptions piu_zz_inPn_1024_602.
Print Assumptions piu_zz_inPn_1024_603.
Print Assumptions piu_zz_inPn_1024_604.
Print Assumptions piu_zz_inPn_1024_605.
Print Assumptions piu_zz_inPn_1024_606.
Print Assumptions piu_zz_inPn_1024_607.
Print Assumptions piu_zz_inPn_1024_608.
Print Assumptions piu_zz_inPn_1024_609.
Print Assumptions piu_zz_inPn_1024_610.
Print Assumptions piu_zz_inPn_1024_611.
Print Assumptions piu_zz_inPn_1024_612.
Print Assumptions piu_zz_inPn_1024_613.
Print Assumptions piu_zz_inPn_1024_614.
Print Assumptions piu_zz_primeb_false_615.
Print Assumptions piu_zz_inPn_1024_615.
Print Assumptions piu_zz_primeb_false_616.
Print Assumptions piu_zz_inPn_1024_616.
Print Assumptions piu_zz_inPn_1024_617.
Print Assumptions piu_zz_primeb_false_618.
Print Assumptions piu_zz_inPn_1024_618.
Print Assumptions piu_zz_inPn_1024_619.
Print Assumptions piu_zz_primeb_false_620.
Print Assumptions piu_zz_inPn_1024_620.
Print Assumptions piu_zz_primeb_false_621.
Print Assumptions piu_zz_inPn_1024_621.
Print Assumptions piu_zz_primeb_false_622.
Print Assumptions piu_zz_inPn_1024_622.
Print Assumptions piu_zz_primeb_false_623.
Print Assumptions piu_zz_inPn_1024_623.
Print Assumptions piu_zz_primeb_false_624.
Print Assumptions piu_zz_inPn_1024_624.
Print Assumptions piu_zz_primeb_false_625.
Print Assumptions piu_zz_inPn_1024_625.
Print Assumptions piu_zz_primeb_false_626.
Print Assumptions piu_zz_inPn_1024_626.
Print Assumptions piu_zz_primeb_false_627.
Print Assumptions piu_zz_inPn_1024_627.
Print Assumptions piu_zz_primeb_false_628.
Print Assumptions piu_zz_inPn_1024_628.
Print Assumptions piu_zz_primeb_false_629.
Print Assumptions piu_zz_inPn_1024_629.
Print Assumptions piu_zz_primeb_false_630.
Print Assumptions piu_zz_inPn_1024_630.
Print Assumptions piu_zz_inPn_1024_631.
Print Assumptions piu_zz_primeb_false_632.
Print Assumptions piu_zz_inPn_1024_632.
Print Assumptions piu_zz_primeb_false_633.
Print Assumptions piu_zz_inPn_1024_633.
Print Assumptions piu_zz_primeb_false_634.
Print Assumptions piu_zz_inPn_1024_634.
Print Assumptions piu_zz_primeb_false_635.
Print Assumptions piu_zz_inPn_1024_635.
Print Assumptions piu_zz_primeb_false_636.
Print Assumptions piu_zz_inPn_1024_636.
Print Assumptions piu_zz_primeb_false_637.
Print Assumptions piu_zz_inPn_1024_637.
Print Assumptions piu_zz_primeb_false_638.
Print Assumptions piu_zz_inPn_1024_638.
Print Assumptions piu_zz_primeb_false_639.
Print Assumptions piu_zz_inPn_1024_639.
Print Assumptions piu_zz_primeb_false_640.
Print Assumptions piu_zz_inPn_1024_640.
Print Assumptions piu_zz_inPn_1024_641.
Print Assumptions piu_zz_primeb_false_642.
Print Assumptions piu_zz_inPn_1024_642.
Print Assumptions piu_zz_inPn_1024_643.
Print Assumptions piu_zz_primeb_false_644.
Print Assumptions piu_zz_inPn_1024_644.
Print Assumptions piu_zz_primeb_false_645.
Print Assumptions piu_zz_inPn_1024_645.
Print Assumptions piu_zz_primeb_false_646.
Print Assumptions piu_zz_inPn_1024_646.
Print Assumptions piu_zz_inPn_1024_647.
Print Assumptions piu_zz_primeb_false_648.
Print Assumptions piu_zz_inPn_1024_648.
Print Assumptions piu_zz_primeb_false_649.
Print Assumptions piu_zz_inPn_1024_649.
Print Assumptions piu_zz_primeb_false_650.
Print Assumptions piu_zz_inPn_1024_650.
Print Assumptions piu_zz_primeb_false_651.
Print Assumptions piu_zz_inPn_1024_651.
Print Assumptions piu_zz_primeb_false_652.
Print Assumptions piu_zz_inPn_1024_652.
Print Assumptions piu_zz_inPn_1024_653.
Print Assumptions piu_zz_primeb_false_654.
Print Assumptions piu_zz_inPn_1024_654.
Print Assumptions piu_zz_primeb_false_655.
Print Assumptions piu_zz_inPn_1024_655.
Print Assumptions piu_zz_primeb_false_656.
Print Assumptions piu_zz_inPn_1024_656.
Print Assumptions piu_zz_primeb_false_657.
Print Assumptions piu_zz_inPn_1024_657.
Print Assumptions piu_zz_primeb_false_658.
Print Assumptions piu_zz_inPn_1024_658.
Print Assumptions piu_zz_inPn_1024_659.
Print Assumptions piu_zz_primeb_false_660.
Print Assumptions piu_zz_inPn_1024_660.
Print Assumptions piu_zz_inPn_1024_661.
Print Assumptions piu_zz_primeb_false_662.
Print Assumptions piu_zz_inPn_1024_662.
Print Assumptions piu_zz_primeb_false_663.
Print Assumptions piu_zz_inPn_1024_663.
Print Assumptions piu_zz_primeb_false_664.
Print Assumptions piu_zz_inPn_1024_664.
Print Assumptions piu_zz_primeb_false_665.
Print Assumptions piu_zz_inPn_1024_665.
Print Assumptions piu_zz_primeb_false_666.
Print Assumptions piu_zz_inPn_1024_666.
Print Assumptions piu_zz_primeb_false_667.
Print Assumptions piu_zz_inPn_1024_667.
Print Assumptions piu_zz_primeb_false_668.
Print Assumptions piu_zz_inPn_1024_668.
Print Assumptions piu_zz_primeb_false_669.
Print Assumptions piu_zz_inPn_1024_669.
Print Assumptions piu_zz_primeb_false_670.
Print Assumptions piu_zz_inPn_1024_670.
Print Assumptions piu_zz_primeb_false_671.
Print Assumptions piu_zz_inPn_1024_671.
Print Assumptions piu_zz_primeb_false_672.
Print Assumptions piu_zz_inPn_1024_672.
Print Assumptions piu_zz_inPn_1024_673.
Print Assumptions piu_zz_primeb_false_674.
Print Assumptions piu_zz_inPn_1024_674.
Print Assumptions piu_zz_primeb_false_675.
Print Assumptions piu_zz_inPn_1024_675.
Print Assumptions piu_zz_primeb_false_676.
Print Assumptions piu_zz_inPn_1024_676.
Print Assumptions piu_zz_inPn_1024_677.
Print Assumptions piu_zz_primeb_false_678.
Print Assumptions piu_zz_inPn_1024_678.
Print Assumptions piu_zz_primeb_false_679.
Print Assumptions piu_zz_inPn_1024_679.
Print Assumptions piu_zz_primeb_false_680.
Print Assumptions piu_zz_inPn_1024_680.
Print Assumptions piu_zz_primeb_false_681.
Print Assumptions piu_zz_inPn_1024_681.
Print Assumptions piu_zz_primeb_false_682.
Print Assumptions piu_zz_inPn_1024_682.
Print Assumptions piu_zz_inPn_1024_683.
Print Assumptions piu_zz_inPn_1024_684.
Print Assumptions piu_zz_inPn_1024_685.
Print Assumptions piu_zz_inPn_1024_686.
Print Assumptions piu_zz_inPn_1024_687.
Print Assumptions piu_zz_inPn_1024_688.
Print Assumptions piu_zz_inPn_1024_689.
Print Assumptions piu_zz_inPn_1024_690.
Print Assumptions piu_zz_inPn_1024_691.
Print Assumptions piu_zz_inPn_1024_692.
Print Assumptions piu_zz_inPn_1024_693.
Print Assumptions piu_zz_inPn_1024_694.
Print Assumptions piu_zz_inPn_1024_695.
Print Assumptions piu_zz_inPn_1024_696.
Print Assumptions piu_zz_inPn_1024_697.
Print Assumptions piu_zz_inPn_1024_698.
Print Assumptions piu_zz_inPn_1024_699.
Print Assumptions piu_zz_inPn_1024_700.
Print Assumptions piu_zz_inPn_1024_701.
Print Assumptions piu_zz_inPn_1024_702.
Print Assumptions piu_zz_inPn_1024_703.
Print Assumptions piu_zz_inPn_1024_704.
Print Assumptions piu_zz_inPn_1024_705.
Print Assumptions piu_zz_inPn_1024_706.
Print Assumptions piu_zz_inPn_1024_707.
Print Assumptions piu_zz_inPn_1024_708.
Print Assumptions piu_zz_inPn_1024_709.
Print Assumptions piu_zz_inPn_1024_710.
Print Assumptions piu_zz_inPn_1024_711.
Print Assumptions piu_zz_inPn_1024_712.
Print Assumptions piu_zz_inPn_1024_713.
Print Assumptions piu_zz_inPn_1024_714.
Print Assumptions piu_zz_inPn_1024_715.
Print Assumptions piu_zz_inPn_1024_716.
Print Assumptions piu_zz_inPn_1024_717.
Print Assumptions piu_zz_inPn_1024_718.
Print Assumptions piu_zz_inPn_1024_719.
Print Assumptions piu_zz_inPn_1024_720.
Print Assumptions piu_zz_inPn_1024_721.
Print Assumptions piu_zz_inPn_1024_722.
Print Assumptions piu_zz_inPn_1024_723.
Print Assumptions piu_zz_inPn_1024_724.
Print Assumptions piu_zz_inPn_1024_725.
Print Assumptions piu_zz_inPn_1024_726.
Print Assumptions piu_zz_inPn_1024_727.
Print Assumptions piu_zz_inPn_1024_728.
Print Assumptions piu_zz_inPn_1024_729.
Print Assumptions piu_zz_inPn_1024_730.
Print Assumptions piu_zz_inPn_1024_731.
Print Assumptions piu_zz_inPn_1024_732.
Print Assumptions piu_zz_inPn_1024_733.
Print Assumptions piu_zz_inPn_1024_734.
Print Assumptions piu_zz_inPn_1024_735.
Print Assumptions piu_zz_inPn_1024_736.
Print Assumptions piu_zz_inPn_1024_737.
Print Assumptions piu_zz_inPn_1024_738.
Print Assumptions piu_zz_inPn_1024_739.
Print Assumptions piu_zz_inPn_1024_740.
Print Assumptions piu_zz_inPn_1024_741.
Print Assumptions piu_zz_inPn_1024_742.
Print Assumptions piu_zz_inPn_1024_743.
Print Assumptions piu_zz_inPn_1024_744.
Print Assumptions piu_zz_inPn_1024_745.
Print Assumptions piu_zz_inPn_1024_746.
Print Assumptions piu_zz_inPn_1024_747.
Print Assumptions piu_zz_inPn_1024_748.
Print Assumptions piu_zz_inPn_1024_749.
Print Assumptions piu_zz_inPn_1024_750.
Print Assumptions piu_zz_inPn_1024_751.
Print Assumptions piu_zz_inPn_1024_752.
Print Assumptions piu_zz_inPn_1024_753.
Print Assumptions piu_zz_inPn_1024_754.
Print Assumptions piu_zz_inPn_1024_755.
Print Assumptions piu_zz_inPn_1024_756.
Print Assumptions piu_zz_inPn_1024_757.
Print Assumptions piu_zz_inPn_1024_758.
Print Assumptions piu_zz_inPn_1024_759.
Print Assumptions piu_zz_inPn_1024_760.
Print Assumptions piu_zz_inPn_1024_761.
Print Assumptions piu_zz_inPn_1024_762.
Print Assumptions piu_zz_inPn_1024_763.
Print Assumptions piu_zz_inPn_1024_764.
Print Assumptions piu_zz_inPn_1024_765.
Print Assumptions piu_zz_inPn_1024_766.
Print Assumptions piu_zz_inPn_1024_767.
Print Assumptions piu_zz_inPn_1024_768.
Print Assumptions piu_zz_inPn_1024_769.
Print Assumptions piu_zz_inPn_1024_770.
Print Assumptions piu_zz_inPn_1024_771.
Print Assumptions piu_zz_inPn_1024_772.
Print Assumptions piu_zz_inPn_1024_773.
Print Assumptions piu_zz_inPn_1024_774.
Print Assumptions piu_zz_inPn_1024_775.
Print Assumptions piu_zz_inPn_1024_776.
Print Assumptions piu_zz_inPn_1024_777.
Print Assumptions piu_zz_inPn_1024_778.
Print Assumptions piu_zz_inPn_1024_779.
Print Assumptions piu_zz_inPn_1024_780.
Print Assumptions piu_zz_inPn_1024_781.
Print Assumptions piu_zz_inPn_1024_782.
Print Assumptions piu_zz_inPn_1024_783.
Print Assumptions piu_zz_inPn_1024_784.
Print Assumptions piu_zz_inPn_1024_785.
Print Assumptions piu_zz_inPn_1024_786.
Print Assumptions piu_zz_inPn_1024_787.
Print Assumptions piu_zz_inPn_1024_788.
Print Assumptions piu_zz_inPn_1024_789.
Print Assumptions piu_zz_inPn_1024_790.
Print Assumptions piu_zz_inPn_1024_791.
Print Assumptions piu_zz_inPn_1024_792.
Print Assumptions piu_zz_inPn_1024_793.
Print Assumptions piu_zz_inPn_1024_794.
Print Assumptions piu_zz_inPn_1024_795.
Print Assumptions piu_zz_inPn_1024_796.
Print Assumptions piu_zz_inPn_1024_797.
Print Assumptions piu_zz_inPn_1024_798.
Print Assumptions piu_zz_inPn_1024_799.
Print Assumptions piu_zz_inPn_1024_800.
Print Assumptions piu_zz_inPn_1024_801.
Print Assumptions piu_zz_inPn_1024_802.
Print Assumptions piu_zz_inPn_1024_803.
Print Assumptions piu_zz_inPn_1024_804.
Print Assumptions piu_zz_inPn_1024_805.
Print Assumptions piu_zz_inPn_1024_806.
Print Assumptions piu_zz_inPn_1024_807.
Print Assumptions piu_zz_inPn_1024_808.
Print Assumptions piu_zz_inPn_1024_809.
Print Assumptions piu_zz_inPn_1024_810.
Print Assumptions piu_zz_inPn_1024_811.
Print Assumptions piu_zz_inPn_1024_812.
Print Assumptions piu_zz_inPn_1024_813.
Print Assumptions piu_zz_inPn_1024_814.
Print Assumptions piu_zz_inPn_1024_815.
Print Assumptions piu_zz_inPn_1024_816.
Print Assumptions piu_zz_inPn_1024_817.
Print Assumptions piu_zz_inPn_1024_818.
Print Assumptions piu_zz_inPn_1024_819.
Print Assumptions piu_zz_inPn_1024_820.
Print Assumptions piu_zz_inPn_1024_821.
Print Assumptions piu_zz_inPn_1024_822.
Print Assumptions piu_zz_inPn_1024_823.
Print Assumptions piu_zz_inPn_1024_824.
Print Assumptions piu_zz_inPn_1024_825.
Print Assumptions piu_zz_inPn_1024_826.
Print Assumptions piu_zz_inPn_1024_827.
Print Assumptions piu_zz_inPn_1024_828.
Print Assumptions piu_zz_inPn_1024_829.
Print Assumptions piu_zz_inPn_1024_830.
Print Assumptions piu_zz_inPn_1024_831.
Print Assumptions piu_zz_inPn_1024_832.
Print Assumptions piu_zz_inPn_1024_833.
Print Assumptions piu_zz_inPn_1024_834.
Print Assumptions piu_zz_inPn_1024_835.
Print Assumptions piu_zz_inPn_1024_836.
Print Assumptions piu_zz_inPn_1024_837.
Print Assumptions piu_zz_inPn_1024_838.
Print Assumptions piu_zz_inPn_1024_839.
Print Assumptions piu_zz_inPn_1024_840.
Print Assumptions piu_zz_inPn_1024_841.
Print Assumptions piu_zz_inPn_1024_842.
Print Assumptions piu_zz_inPn_1024_843.
Print Assumptions piu_zz_inPn_1024_844.
Print Assumptions piu_zz_inPn_1024_845.
Print Assumptions piu_zz_inPn_1024_846.
Print Assumptions piu_zz_inPn_1024_847.
Print Assumptions piu_zz_inPn_1024_848.
Print Assumptions piu_zz_inPn_1024_849.
Print Assumptions piu_zz_inPn_1024_850.
Print Assumptions piu_zz_inPn_1024_851.
Print Assumptions piu_zz_inPn_1024_852.
Print Assumptions piu_zz_inPn_1024_853.
Print Assumptions piu_zz_inPn_1024_854.
Print Assumptions piu_zz_inPn_1024_855.
Print Assumptions piu_zz_inPn_1024_856.
Print Assumptions piu_zz_inPn_1024_857.
Print Assumptions piu_zz_inPn_1024_858.
Print Assumptions piu_zz_inPn_1024_859.
Print Assumptions piu_zz_inPn_1024_860.
Print Assumptions piu_zz_inPn_1024_861.
Print Assumptions piu_zz_inPn_1024_862.
Print Assumptions piu_zz_inPn_1024_863.
Print Assumptions piu_zz_inPn_1024_864.
Print Assumptions piu_zz_inPn_1024_865.
Print Assumptions piu_zz_inPn_1024_866.
Print Assumptions piu_zz_inPn_1024_867.
Print Assumptions piu_zz_inPn_1024_868.
Print Assumptions piu_zz_inPn_1024_869.
Print Assumptions piu_zz_inPn_1024_870.
Print Assumptions piu_zz_inPn_1024_871.
Print Assumptions piu_zz_inPn_1024_872.
Print Assumptions piu_zz_inPn_1024_873.
Print Assumptions piu_zz_inPn_1024_874.
Print Assumptions piu_zz_inPn_1024_875.
Print Assumptions piu_zz_inPn_1024_876.
Print Assumptions piu_zz_inPn_1024_877.
Print Assumptions piu_zz_inPn_1024_878.
Print Assumptions piu_zz_inPn_1024_879.
Print Assumptions piu_zz_inPn_1024_880.
Print Assumptions piu_zz_inPn_1024_881.
Print Assumptions piu_zz_inPn_1024_882.
Print Assumptions piu_zz_inPn_1024_883.
Print Assumptions piu_zz_inPn_1024_884.
Print Assumptions piu_zz_inPn_1024_885.
Print Assumptions piu_zz_inPn_1024_886.
Print Assumptions piu_zz_inPn_1024_887.
Print Assumptions piu_zz_inPn_1024_888.
Print Assumptions piu_zz_inPn_1024_889.
Print Assumptions piu_zz_inPn_1024_890.
Print Assumptions piu_zz_inPn_1024_891.
Print Assumptions piu_zz_inPn_1024_892.
Print Assumptions piu_zz_inPn_1024_893.
Print Assumptions piu_zz_inPn_1024_894.
Print Assumptions piu_zz_inPn_1024_895.
Print Assumptions piu_zz_inPn_1024_896.
Print Assumptions piu_zz_inPn_1024_897.
Print Assumptions piu_zz_inPn_1024_898.
Print Assumptions piu_zz_inPn_1024_899.
Print Assumptions piu_zz_inPn_1024_900.
Print Assumptions piu_zz_inPn_1024_901.
Print Assumptions piu_zz_inPn_1024_902.
Print Assumptions piu_zz_inPn_1024_903.
Print Assumptions piu_zz_inPn_1024_904.
Print Assumptions piu_zz_inPn_1024_905.
Print Assumptions piu_zz_inPn_1024_906.
Print Assumptions piu_zz_inPn_1024_907.
Print Assumptions piu_zz_inPn_1024_908.
Print Assumptions piu_zz_inPn_1024_909.
Print Assumptions piu_zz_inPn_1024_910.
Print Assumptions piu_zz_inPn_1024_911.
Print Assumptions piu_zz_inPn_1024_912.
Print Assumptions piu_zz_inPn_1024_913.
Print Assumptions piu_zz_inPn_1024_914.
Print Assumptions piu_zz_inPn_1024_915.
Print Assumptions piu_zz_inPn_1024_916.
Print Assumptions piu_zz_inPn_1024_917.
Print Assumptions piu_zz_inPn_1024_918.
Print Assumptions piu_zz_inPn_1024_919.
Print Assumptions piu_zz_inPn_1024_920.
Print Assumptions piu_zz_inPn_1024_921.
Print Assumptions piu_zz_inPn_1024_922.
Print Assumptions piu_zz_inPn_1024_923.
Print Assumptions piu_zz_inPn_1024_924.
Print Assumptions piu_zz_inPn_1024_925.
Print Assumptions piu_zz_inPn_1024_926.
Print Assumptions piu_zz_inPn_1024_927.
Print Assumptions piu_zz_inPn_1024_928.
Print Assumptions piu_zz_inPn_1024_929.
Print Assumptions piu_zz_inPn_1024_930.
Print Assumptions piu_zz_inPn_1024_931.
Print Assumptions piu_zz_inPn_1024_932.
Print Assumptions piu_zz_inPn_1024_933.
Print Assumptions piu_zz_inPn_1024_934.
Print Assumptions piu_zz_inPn_1024_935.
Print Assumptions piu_zz_inPn_1024_936.
Print Assumptions piu_zz_inPn_1024_937.
Print Assumptions piu_zz_inPn_1024_938.
Print Assumptions piu_zz_inPn_1024_939.
Print Assumptions piu_zz_inPn_1024_940.
Print Assumptions piu_zz_inPn_1024_941.
Print Assumptions piu_zz_inPn_1024_942.
Print Assumptions piu_zz_inPn_1024_943.
Print Assumptions piu_zz_inPn_1024_944.
Print Assumptions piu_zz_inPn_1024_945.
Print Assumptions piu_zz_inPn_1024_946.
Print Assumptions piu_zz_inPn_1024_947.
Print Assumptions piu_zz_inPn_1024_948.
Print Assumptions piu_zz_inPn_1024_949.
Print Assumptions piu_zz_inPn_1024_950.
Print Assumptions piu_zz_inPn_1024_951.
Print Assumptions piu_zz_inPn_1024_952.
Print Assumptions piu_zz_inPn_1024_953.
Print Assumptions piu_zz_inPn_1024_954.
Print Assumptions piu_zz_inPn_1024_955.
Print Assumptions piu_zz_inPn_1024_956.
Print Assumptions piu_zz_inPn_1024_957.
Print Assumptions piu_zz_inPn_1024_958.
Print Assumptions piu_zz_inPn_1024_959.
Print Assumptions piu_zz_inPn_1024_960.
Print Assumptions piu_zz_inPn_1024_961.
Print Assumptions piu_zz_inPn_1024_962.
Print Assumptions piu_zz_inPn_1024_963.
Print Assumptions piu_zz_inPn_1024_964.
Print Assumptions piu_zz_inPn_1024_965.
Print Assumptions piu_zz_inPn_1024_966.
Print Assumptions piu_zz_inPn_1024_967.
Print Assumptions piu_zz_inPn_1024_968.
Print Assumptions piu_zz_inPn_1024_969.
Print Assumptions piu_zz_inPn_1024_970.
Print Assumptions piu_zz_inPn_1024_971.
Print Assumptions piu_zz_inPn_1024_972.
Print Assumptions piu_zz_inPn_1024_973.
Print Assumptions piu_zz_inPn_1024_974.
Print Assumptions piu_zz_inPn_1024_975.
Print Assumptions piu_zz_inPn_1024_976.
Print Assumptions piu_zz_inPn_1024_977.
Print Assumptions piu_zz_inPn_1024_978.
Print Assumptions piu_zz_inPn_1024_979.
Print Assumptions piu_zz_inPn_1024_980.
Print Assumptions piu_zz_inPn_1024_981.
Print Assumptions piu_zz_inPn_1024_982.
Print Assumptions piu_zz_inPn_1024_983.
Print Assumptions piu_zz_inPn_1024_984.
Print Assumptions piu_zz_inPn_1024_985.
Print Assumptions piu_zz_inPn_1024_986.
Print Assumptions piu_zz_inPn_1024_987.
Print Assumptions piu_zz_inPn_1024_988.
Print Assumptions piu_zz_inPn_1024_989.
Print Assumptions piu_zz_inPn_1024_990.
Print Assumptions piu_zz_inPn_1024_991.
Print Assumptions piu_zz_inPn_1024_992.
Print Assumptions piu_zz_inPn_1024_993.
Print Assumptions piu_zz_inPn_1024_994.
Print Assumptions piu_zz_inPn_1024_995.
Print Assumptions piu_zz_inPn_1024_996.
Print Assumptions piu_zz_inPn_1024_997.
Print Assumptions piu_zz_inPn_1024_998.
Print Assumptions piu_zz_inPn_1024_999.
Print Assumptions piu_zz_inPn_1024_1000.
Print Assumptions piu_zz_inPn_1024_1001.
Print Assumptions piu_zz_inPn_1024_1002.
Print Assumptions piu_zz_inPn_1024_1003.
Print Assumptions piu_zz_inPn_1024_1004.
Print Assumptions piu_zz_inPn_1024_1005.
Print Assumptions piu_zz_inPn_1024_1006.
Print Assumptions piu_zz_inPn_1024_1007.
Print Assumptions piu_zz_inPn_1024_1008.
Print Assumptions piu_zz_inPn_1024_1009.
Print Assumptions piu_zz_inPn_1024_1010.
Print Assumptions piu_zz_inPn_1024_1011.
Print Assumptions piu_zz_inPn_1024_1012.
Print Assumptions piu_zz_inPn_1024_1013.
Print Assumptions piu_zz_inPn_1024_1014.
Print Assumptions piu_zz_inPn_1024_1015.
Print Assumptions piu_zz_inPn_1024_1016.
Print Assumptions piu_zz_inPn_1024_1017.
Print Assumptions piu_zz_inPn_1024_1018.
Print Assumptions piu_zz_inPn_1024_1019.
Print Assumptions piu_zz_inPn_1024_1020.
Print Assumptions piu_zz_inPn_1024_1021.
Print Assumptions piu_zz_inPn_1024_1022.
Print Assumptions piu_zz_inPn_1024_1023.
Print Assumptions piu_zz_inPn_1024_1024.
