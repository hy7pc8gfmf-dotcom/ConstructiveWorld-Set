(* ========================================================================= *)
(* Module   : piu_zz_tau_enclosure_bank1                                    *)
(* Mission. Pointwise decision table for the discrete prime set P_n at     *)
(*            n = 512 over p = 513..1024: for every p, the Set-carried     *)
(*            verdict [Bid bool (zz_in_Pn 512 p) false] (resp. [BidT       *)
(*            (zz_in_Pn 512 p)] when true), consumed by the zz_Phi         *)
(*            literal chain.  Composites p <= 768 fall to the false        *)
(*            window test 3*(512 mod p) < 2*p; composites p >= 770 carry   *)
(*            a minimal prime-divisor witness via piu_zz_nodiv_upto_hit;   *)
(*            primes evaluate to true by closed form.                      *)
(* Dependencies. piu_zz_tau_enclosure_base (piu_zz_nodiv_upto_hit :1378),   *)
(*            piu_zz_poincare_engine, piu_zz_padic_clearing (Bid :46,       *)
(*            BidT :48, zz_primeb :303, zz_in_Pn :365); Stdlib QArith/      *)
(*            ZArith/Arith/PArith/Lia/List/Bool.                            *)
(* References. Bid (piu_zz_padic_clearing :46) is the Set-sorted verdict    *)
(*            of a bool evaluation, eliminator Bid_elim : Bid A a b ->      *)
(*            a = b; the single-piece predecessor piu_zz_tau_enclosure     *)
(*            carries the same table in bool-equality faces.               *)
(* Constructivity. Every conclusion face is a Set-carried bool verdict      *)
(*            (Bid bool _ _); the statement face carries no Prop predicate. *)
(*            All verdict lemmas close Defined, keeping the Set carriers    *)
(*            transparent and extractable; the only Prop proof bridges      *)
(*            consumed (Bid_intro/Bid_elim) are opaque in their home        *)
(*            module.  vm_compute is confined to concrete numeric pins.     *)
(*            Zero axioms, zero admits, zero classical logic; every         *)
(*            theorem audits Closed.                                        *)
(* Build. rocq c -native-compiler no -q -Q <module root> "" (this           *)
(*            directory as workdir) on piu_zz_tau_enclosure_bank1.v.v,     *)
(*            single shot.                                                  *)
(* ========================================================================= *)

Require Export piu_zz_tau_enclosure_base.
From Stdlib Require Import QArith ZArith Arith PArith Lia List Bool.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Section T1: verdict false for p = 513..768 -- the window test
   3*(512 mod p) < 2*p is false, so no primality computation is owed. *)

Lemma piu_zz_inPn_512_513 : Bid bool (zz_in_Pn 512 513) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 513)) (2 * 513)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_514 : Bid bool (zz_in_Pn 512 514) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 514)) (2 * 514)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_515 : Bid bool (zz_in_Pn 512 515) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 515)) (2 * 515)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_516 : Bid bool (zz_in_Pn 512 516) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 516)) (2 * 516)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_517 : Bid bool (zz_in_Pn 512 517) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 517)) (2 * 517)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_518 : Bid bool (zz_in_Pn 512 518) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 518)) (2 * 518)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_519 : Bid bool (zz_in_Pn 512 519) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 519)) (2 * 519)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_520 : Bid bool (zz_in_Pn 512 520) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 520)) (2 * 520)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_521 : Bid bool (zz_in_Pn 512 521) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 521)) (2 * 521)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_522 : Bid bool (zz_in_Pn 512 522) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 522)) (2 * 522)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_523 : Bid bool (zz_in_Pn 512 523) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 523)) (2 * 523)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_524 : Bid bool (zz_in_Pn 512 524) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 524)) (2 * 524)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_525 : Bid bool (zz_in_Pn 512 525) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 525)) (2 * 525)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_526 : Bid bool (zz_in_Pn 512 526) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 526)) (2 * 526)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_527 : Bid bool (zz_in_Pn 512 527) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 527)) (2 * 527)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_528 : Bid bool (zz_in_Pn 512 528) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 528)) (2 * 528)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_529 : Bid bool (zz_in_Pn 512 529) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 529)) (2 * 529)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_530 : Bid bool (zz_in_Pn 512 530) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 530)) (2 * 530)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_531 : Bid bool (zz_in_Pn 512 531) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 531)) (2 * 531)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_532 : Bid bool (zz_in_Pn 512 532) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 532)) (2 * 532)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_533 : Bid bool (zz_in_Pn 512 533) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 533)) (2 * 533)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_534 : Bid bool (zz_in_Pn 512 534) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 534)) (2 * 534)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_535 : Bid bool (zz_in_Pn 512 535) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 535)) (2 * 535)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_536 : Bid bool (zz_in_Pn 512 536) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 536)) (2 * 536)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_537 : Bid bool (zz_in_Pn 512 537) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 537)) (2 * 537)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_538 : Bid bool (zz_in_Pn 512 538) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 538)) (2 * 538)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_539 : Bid bool (zz_in_Pn 512 539) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 539)) (2 * 539)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_540 : Bid bool (zz_in_Pn 512 540) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 540)) (2 * 540)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_541 : Bid bool (zz_in_Pn 512 541) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 541)) (2 * 541)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_542 : Bid bool (zz_in_Pn 512 542) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 542)) (2 * 542)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_543 : Bid bool (zz_in_Pn 512 543) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 543)) (2 * 543)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_544 : Bid bool (zz_in_Pn 512 544) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 544)) (2 * 544)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_545 : Bid bool (zz_in_Pn 512 545) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 545)) (2 * 545)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_546 : Bid bool (zz_in_Pn 512 546) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 546)) (2 * 546)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_547 : Bid bool (zz_in_Pn 512 547) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 547)) (2 * 547)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_548 : Bid bool (zz_in_Pn 512 548) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 548)) (2 * 548)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_549 : Bid bool (zz_in_Pn 512 549) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 549)) (2 * 549)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_550 : Bid bool (zz_in_Pn 512 550) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 550)) (2 * 550)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_551 : Bid bool (zz_in_Pn 512 551) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 551)) (2 * 551)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_552 : Bid bool (zz_in_Pn 512 552) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 552)) (2 * 552)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_553 : Bid bool (zz_in_Pn 512 553) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 553)) (2 * 553)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_554 : Bid bool (zz_in_Pn 512 554) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 554)) (2 * 554)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_555 : Bid bool (zz_in_Pn 512 555) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 555)) (2 * 555)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_556 : Bid bool (zz_in_Pn 512 556) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 556)) (2 * 556)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_557 : Bid bool (zz_in_Pn 512 557) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 557)) (2 * 557)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_558 : Bid bool (zz_in_Pn 512 558) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 558)) (2 * 558)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_559 : Bid bool (zz_in_Pn 512 559) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 559)) (2 * 559)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_560 : Bid bool (zz_in_Pn 512 560) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 560)) (2 * 560)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_561 : Bid bool (zz_in_Pn 512 561) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 561)) (2 * 561)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_562 : Bid bool (zz_in_Pn 512 562) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 562)) (2 * 562)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_563 : Bid bool (zz_in_Pn 512 563) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 563)) (2 * 563)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_564 : Bid bool (zz_in_Pn 512 564) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 564)) (2 * 564)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_565 : Bid bool (zz_in_Pn 512 565) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 565)) (2 * 565)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_566 : Bid bool (zz_in_Pn 512 566) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 566)) (2 * 566)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_567 : Bid bool (zz_in_Pn 512 567) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 567)) (2 * 567)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_568 : Bid bool (zz_in_Pn 512 568) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 568)) (2 * 568)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_569 : Bid bool (zz_in_Pn 512 569) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 569)) (2 * 569)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_570 : Bid bool (zz_in_Pn 512 570) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 570)) (2 * 570)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_571 : Bid bool (zz_in_Pn 512 571) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 571)) (2 * 571)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_572 : Bid bool (zz_in_Pn 512 572) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 572)) (2 * 572)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_573 : Bid bool (zz_in_Pn 512 573) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 573)) (2 * 573)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_574 : Bid bool (zz_in_Pn 512 574) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 574)) (2 * 574)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_575 : Bid bool (zz_in_Pn 512 575) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 575)) (2 * 575)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_576 : Bid bool (zz_in_Pn 512 576) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 576)) (2 * 576)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_577 : Bid bool (zz_in_Pn 512 577) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 577)) (2 * 577)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_578 : Bid bool (zz_in_Pn 512 578) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 578)) (2 * 578)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_579 : Bid bool (zz_in_Pn 512 579) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 579)) (2 * 579)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_580 : Bid bool (zz_in_Pn 512 580) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 580)) (2 * 580)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_581 : Bid bool (zz_in_Pn 512 581) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 581)) (2 * 581)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_582 : Bid bool (zz_in_Pn 512 582) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 582)) (2 * 582)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_583 : Bid bool (zz_in_Pn 512 583) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 583)) (2 * 583)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_584 : Bid bool (zz_in_Pn 512 584) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 584)) (2 * 584)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_585 : Bid bool (zz_in_Pn 512 585) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 585)) (2 * 585)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_586 : Bid bool (zz_in_Pn 512 586) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 586)) (2 * 586)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_587 : Bid bool (zz_in_Pn 512 587) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 587)) (2 * 587)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_588 : Bid bool (zz_in_Pn 512 588) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 588)) (2 * 588)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_589 : Bid bool (zz_in_Pn 512 589) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 589)) (2 * 589)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_590 : Bid bool (zz_in_Pn 512 590) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 590)) (2 * 590)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_591 : Bid bool (zz_in_Pn 512 591) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 591)) (2 * 591)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_592 : Bid bool (zz_in_Pn 512 592) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 592)) (2 * 592)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_593 : Bid bool (zz_in_Pn 512 593) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 593)) (2 * 593)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_594 : Bid bool (zz_in_Pn 512 594) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 594)) (2 * 594)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_595 : Bid bool (zz_in_Pn 512 595) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 595)) (2 * 595)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_596 : Bid bool (zz_in_Pn 512 596) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 596)) (2 * 596)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_597 : Bid bool (zz_in_Pn 512 597) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 597)) (2 * 597)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_598 : Bid bool (zz_in_Pn 512 598) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 598)) (2 * 598)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_599 : Bid bool (zz_in_Pn 512 599) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 599)) (2 * 599)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_600 : Bid bool (zz_in_Pn 512 600) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 600)) (2 * 600)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_601 : Bid bool (zz_in_Pn 512 601) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 601)) (2 * 601)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_602 : Bid bool (zz_in_Pn 512 602) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 602)) (2 * 602)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_603 : Bid bool (zz_in_Pn 512 603) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 603)) (2 * 603)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_604 : Bid bool (zz_in_Pn 512 604) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 604)) (2 * 604)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_605 : Bid bool (zz_in_Pn 512 605) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 605)) (2 * 605)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_606 : Bid bool (zz_in_Pn 512 606) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 606)) (2 * 606)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_607 : Bid bool (zz_in_Pn 512 607) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 607)) (2 * 607)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_608 : Bid bool (zz_in_Pn 512 608) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 608)) (2 * 608)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_609 : Bid bool (zz_in_Pn 512 609) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 609)) (2 * 609)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_610 : Bid bool (zz_in_Pn 512 610) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 610)) (2 * 610)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_611 : Bid bool (zz_in_Pn 512 611) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 611)) (2 * 611)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_612 : Bid bool (zz_in_Pn 512 612) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 612)) (2 * 612)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_613 : Bid bool (zz_in_Pn 512 613) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 613)) (2 * 613)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_614 : Bid bool (zz_in_Pn 512 614) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 614)) (2 * 614)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_615 : Bid bool (zz_in_Pn 512 615) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 615)) (2 * 615)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_616 : Bid bool (zz_in_Pn 512 616) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 616)) (2 * 616)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_617 : Bid bool (zz_in_Pn 512 617) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 617)) (2 * 617)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_618 : Bid bool (zz_in_Pn 512 618) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 618)) (2 * 618)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_619 : Bid bool (zz_in_Pn 512 619) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 619)) (2 * 619)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_620 : Bid bool (zz_in_Pn 512 620) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 620)) (2 * 620)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_621 : Bid bool (zz_in_Pn 512 621) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 621)) (2 * 621)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_622 : Bid bool (zz_in_Pn 512 622) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 622)) (2 * 622)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_623 : Bid bool (zz_in_Pn 512 623) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 623)) (2 * 623)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_624 : Bid bool (zz_in_Pn 512 624) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 624)) (2 * 624)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_625 : Bid bool (zz_in_Pn 512 625) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 625)) (2 * 625)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_626 : Bid bool (zz_in_Pn 512 626) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 626)) (2 * 626)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_627 : Bid bool (zz_in_Pn 512 627) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 627)) (2 * 627)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_628 : Bid bool (zz_in_Pn 512 628) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 628)) (2 * 628)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_629 : Bid bool (zz_in_Pn 512 629) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 629)) (2 * 629)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_630 : Bid bool (zz_in_Pn 512 630) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 630)) (2 * 630)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_631 : Bid bool (zz_in_Pn 512 631) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 631)) (2 * 631)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_632 : Bid bool (zz_in_Pn 512 632) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 632)) (2 * 632)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_633 : Bid bool (zz_in_Pn 512 633) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 633)) (2 * 633)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_634 : Bid bool (zz_in_Pn 512 634) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 634)) (2 * 634)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_635 : Bid bool (zz_in_Pn 512 635) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 635)) (2 * 635)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_636 : Bid bool (zz_in_Pn 512 636) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 636)) (2 * 636)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_637 : Bid bool (zz_in_Pn 512 637) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 637)) (2 * 637)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_638 : Bid bool (zz_in_Pn 512 638) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 638)) (2 * 638)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_639 : Bid bool (zz_in_Pn 512 639) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 639)) (2 * 639)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_640 : Bid bool (zz_in_Pn 512 640) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 640)) (2 * 640)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_641 : Bid bool (zz_in_Pn 512 641) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 641)) (2 * 641)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_642 : Bid bool (zz_in_Pn 512 642) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 642)) (2 * 642)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_643 : Bid bool (zz_in_Pn 512 643) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 643)) (2 * 643)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_644 : Bid bool (zz_in_Pn 512 644) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 644)) (2 * 644)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_645 : Bid bool (zz_in_Pn 512 645) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 645)) (2 * 645)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_646 : Bid bool (zz_in_Pn 512 646) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 646)) (2 * 646)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_647 : Bid bool (zz_in_Pn 512 647) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 647)) (2 * 647)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_648 : Bid bool (zz_in_Pn 512 648) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 648)) (2 * 648)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_649 : Bid bool (zz_in_Pn 512 649) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 649)) (2 * 649)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_650 : Bid bool (zz_in_Pn 512 650) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 650)) (2 * 650)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_651 : Bid bool (zz_in_Pn 512 651) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 651)) (2 * 651)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_652 : Bid bool (zz_in_Pn 512 652) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 652)) (2 * 652)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_653 : Bid bool (zz_in_Pn 512 653) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 653)) (2 * 653)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_654 : Bid bool (zz_in_Pn 512 654) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 654)) (2 * 654)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_655 : Bid bool (zz_in_Pn 512 655) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 655)) (2 * 655)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_656 : Bid bool (zz_in_Pn 512 656) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 656)) (2 * 656)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_657 : Bid bool (zz_in_Pn 512 657) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 657)) (2 * 657)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_658 : Bid bool (zz_in_Pn 512 658) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 658)) (2 * 658)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_659 : Bid bool (zz_in_Pn 512 659) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 659)) (2 * 659)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_660 : Bid bool (zz_in_Pn 512 660) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 660)) (2 * 660)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_661 : Bid bool (zz_in_Pn 512 661) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 661)) (2 * 661)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_662 : Bid bool (zz_in_Pn 512 662) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 662)) (2 * 662)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_663 : Bid bool (zz_in_Pn 512 663) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 663)) (2 * 663)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_664 : Bid bool (zz_in_Pn 512 664) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 664)) (2 * 664)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_665 : Bid bool (zz_in_Pn 512 665) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 665)) (2 * 665)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_666 : Bid bool (zz_in_Pn 512 666) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 666)) (2 * 666)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_667 : Bid bool (zz_in_Pn 512 667) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 667)) (2 * 667)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_668 : Bid bool (zz_in_Pn 512 668) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 668)) (2 * 668)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_669 : Bid bool (zz_in_Pn 512 669) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 669)) (2 * 669)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_670 : Bid bool (zz_in_Pn 512 670) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 670)) (2 * 670)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_671 : Bid bool (zz_in_Pn 512 671) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 671)) (2 * 671)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_672 : Bid bool (zz_in_Pn 512 672) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 672)) (2 * 672)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_673 : Bid bool (zz_in_Pn 512 673) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 673)) (2 * 673)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_674 : Bid bool (zz_in_Pn 512 674) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 674)) (2 * 674)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_675 : Bid bool (zz_in_Pn 512 675) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 675)) (2 * 675)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_676 : Bid bool (zz_in_Pn 512 676) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 676)) (2 * 676)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_677 : Bid bool (zz_in_Pn 512 677) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 677)) (2 * 677)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_678 : Bid bool (zz_in_Pn 512 678) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 678)) (2 * 678)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_679 : Bid bool (zz_in_Pn 512 679) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 679)) (2 * 679)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_680 : Bid bool (zz_in_Pn 512 680) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 680)) (2 * 680)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_681 : Bid bool (zz_in_Pn 512 681) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 681)) (2 * 681)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_682 : Bid bool (zz_in_Pn 512 682) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 682)) (2 * 682)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_683 : Bid bool (zz_in_Pn 512 683) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 683)) (2 * 683)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_684 : Bid bool (zz_in_Pn 512 684) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 684)) (2 * 684)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_685 : Bid bool (zz_in_Pn 512 685) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 685)) (2 * 685)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_686 : Bid bool (zz_in_Pn 512 686) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 686)) (2 * 686)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_687 : Bid bool (zz_in_Pn 512 687) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 687)) (2 * 687)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_688 : Bid bool (zz_in_Pn 512 688) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 688)) (2 * 688)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_689 : Bid bool (zz_in_Pn 512 689) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 689)) (2 * 689)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_690 : Bid bool (zz_in_Pn 512 690) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 690)) (2 * 690)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_691 : Bid bool (zz_in_Pn 512 691) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 691)) (2 * 691)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_692 : Bid bool (zz_in_Pn 512 692) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 692)) (2 * 692)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_693 : Bid bool (zz_in_Pn 512 693) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 693)) (2 * 693)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_694 : Bid bool (zz_in_Pn 512 694) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 694)) (2 * 694)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_695 : Bid bool (zz_in_Pn 512 695) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 695)) (2 * 695)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_696 : Bid bool (zz_in_Pn 512 696) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 696)) (2 * 696)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_697 : Bid bool (zz_in_Pn 512 697) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 697)) (2 * 697)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_698 : Bid bool (zz_in_Pn 512 698) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 698)) (2 * 698)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_699 : Bid bool (zz_in_Pn 512 699) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 699)) (2 * 699)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_700 : Bid bool (zz_in_Pn 512 700) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 700)) (2 * 700)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_701 : Bid bool (zz_in_Pn 512 701) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 701)) (2 * 701)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_702 : Bid bool (zz_in_Pn 512 702) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 702)) (2 * 702)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_703 : Bid bool (zz_in_Pn 512 703) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 703)) (2 * 703)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_704 : Bid bool (zz_in_Pn 512 704) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 704)) (2 * 704)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_705 : Bid bool (zz_in_Pn 512 705) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 705)) (2 * 705)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_706 : Bid bool (zz_in_Pn 512 706) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 706)) (2 * 706)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_707 : Bid bool (zz_in_Pn 512 707) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 707)) (2 * 707)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_708 : Bid bool (zz_in_Pn 512 708) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 708)) (2 * 708)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_709 : Bid bool (zz_in_Pn 512 709) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 709)) (2 * 709)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_710 : Bid bool (zz_in_Pn 512 710) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 710)) (2 * 710)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_711 : Bid bool (zz_in_Pn 512 711) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 711)) (2 * 711)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_712 : Bid bool (zz_in_Pn 512 712) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 712)) (2 * 712)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_713 : Bid bool (zz_in_Pn 512 713) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 713)) (2 * 713)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_714 : Bid bool (zz_in_Pn 512 714) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 714)) (2 * 714)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_715 : Bid bool (zz_in_Pn 512 715) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 715)) (2 * 715)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_716 : Bid bool (zz_in_Pn 512 716) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 716)) (2 * 716)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_717 : Bid bool (zz_in_Pn 512 717) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 717)) (2 * 717)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_718 : Bid bool (zz_in_Pn 512 718) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 718)) (2 * 718)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_719 : Bid bool (zz_in_Pn 512 719) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 719)) (2 * 719)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_720 : Bid bool (zz_in_Pn 512 720) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 720)) (2 * 720)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_721 : Bid bool (zz_in_Pn 512 721) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 721)) (2 * 721)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_722 : Bid bool (zz_in_Pn 512 722) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 722)) (2 * 722)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_723 : Bid bool (zz_in_Pn 512 723) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 723)) (2 * 723)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_724 : Bid bool (zz_in_Pn 512 724) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 724)) (2 * 724)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_725 : Bid bool (zz_in_Pn 512 725) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 725)) (2 * 725)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_726 : Bid bool (zz_in_Pn 512 726) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 726)) (2 * 726)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_727 : Bid bool (zz_in_Pn 512 727) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 727)) (2 * 727)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_728 : Bid bool (zz_in_Pn 512 728) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 728)) (2 * 728)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_729 : Bid bool (zz_in_Pn 512 729) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 729)) (2 * 729)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_730 : Bid bool (zz_in_Pn 512 730) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 730)) (2 * 730)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_731 : Bid bool (zz_in_Pn 512 731) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 731)) (2 * 731)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_732 : Bid bool (zz_in_Pn 512 732) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 732)) (2 * 732)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_733 : Bid bool (zz_in_Pn 512 733) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 733)) (2 * 733)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_734 : Bid bool (zz_in_Pn 512 734) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 734)) (2 * 734)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_735 : Bid bool (zz_in_Pn 512 735) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 735)) (2 * 735)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_736 : Bid bool (zz_in_Pn 512 736) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 736)) (2 * 736)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_737 : Bid bool (zz_in_Pn 512 737) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 737)) (2 * 737)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_738 : Bid bool (zz_in_Pn 512 738) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 738)) (2 * 738)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_739 : Bid bool (zz_in_Pn 512 739) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 739)) (2 * 739)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_740 : Bid bool (zz_in_Pn 512 740) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 740)) (2 * 740)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_741 : Bid bool (zz_in_Pn 512 741) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 741)) (2 * 741)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_742 : Bid bool (zz_in_Pn 512 742) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 742)) (2 * 742)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_743 : Bid bool (zz_in_Pn 512 743) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 743)) (2 * 743)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_744 : Bid bool (zz_in_Pn 512 744) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 744)) (2 * 744)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_745 : Bid bool (zz_in_Pn 512 745) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 745)) (2 * 745)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_746 : Bid bool (zz_in_Pn 512 746) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 746)) (2 * 746)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_747 : Bid bool (zz_in_Pn 512 747) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 747)) (2 * 747)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_748 : Bid bool (zz_in_Pn 512 748) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 748)) (2 * 748)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_749 : Bid bool (zz_in_Pn 512 749) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 749)) (2 * 749)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_750 : Bid bool (zz_in_Pn 512 750) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 750)) (2 * 750)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_751 : Bid bool (zz_in_Pn 512 751) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 751)) (2 * 751)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_752 : Bid bool (zz_in_Pn 512 752) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 752)) (2 * 752)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_753 : Bid bool (zz_in_Pn 512 753) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 753)) (2 * 753)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_754 : Bid bool (zz_in_Pn 512 754) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 754)) (2 * 754)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_755 : Bid bool (zz_in_Pn 512 755) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 755)) (2 * 755)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_756 : Bid bool (zz_in_Pn 512 756) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 756)) (2 * 756)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_757 : Bid bool (zz_in_Pn 512 757) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 757)) (2 * 757)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_758 : Bid bool (zz_in_Pn 512 758) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 758)) (2 * 758)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_759 : Bid bool (zz_in_Pn 512 759) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 759)) (2 * 759)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_760 : Bid bool (zz_in_Pn 512 760) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 760)) (2 * 760)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_761 : Bid bool (zz_in_Pn 512 761) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 761)) (2 * 761)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_762 : Bid bool (zz_in_Pn 512 762) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 762)) (2 * 762)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_763 : Bid bool (zz_in_Pn 512 763) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 763)) (2 * 763)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_764 : Bid bool (zz_in_Pn 512 764) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 764)) (2 * 764)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_765 : Bid bool (zz_in_Pn 512 765) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 765)) (2 * 765)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_766 : Bid bool (zz_in_Pn 512 766) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 766)) (2 * 766)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_767 : Bid bool (zz_in_Pn 512 767) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 767)) (2 * 767)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_768 : Bid bool (zz_in_Pn 512 768) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  replace (Nat.ltb (3 * (512 mod 768)) (2 * 768)) with false
    by (vm_compute; reflexivity).
  repeat (rewrite andb_false_l || rewrite andb_false_r).
  reflexivity.
Defined.

(* Section T2: p = 769..1024 -- the window test holds, so the
   verdict equals the primality bit zz_primeb p: minimal prime
   divisor witness certificates for composites, direct closed-form
   evaluation for primes. *)

Lemma piu_zz_inPn_512_769 : BidT (zz_in_Pn 512 769).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 769) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_770 : Bid bool (zz_primeb 770) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 770) (770 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 770) (770 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_770 : Bid bool (zz_in_Pn 512 770) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 770) false piu_zz_primeb_false_770).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_771 : Bid bool (zz_primeb 771) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 771) (771 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 771) (771 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_771 : Bid bool (zz_in_Pn 512 771) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 771) false piu_zz_primeb_false_771).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_772 : Bid bool (zz_primeb 772) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 772) (772 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 772) (772 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_772 : Bid bool (zz_in_Pn 512 772) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 772) false piu_zz_primeb_false_772).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_773 : BidT (zz_in_Pn 512 773).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 773) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_774 : Bid bool (zz_primeb 774) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 774) (774 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 774) (774 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_774 : Bid bool (zz_in_Pn 512 774) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 774) false piu_zz_primeb_false_774).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_775 : Bid bool (zz_primeb 775) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 775) (775 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 775) (775 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_775 : Bid bool (zz_in_Pn 512 775) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 775) false piu_zz_primeb_false_775).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_776 : Bid bool (zz_primeb 776) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 776) (776 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 776) (776 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_776 : Bid bool (zz_in_Pn 512 776) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 776) false piu_zz_primeb_false_776).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_777 : Bid bool (zz_primeb 777) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 777) (777 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 777) (777 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_777 : Bid bool (zz_in_Pn 512 777) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 777) false piu_zz_primeb_false_777).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_778 : Bid bool (zz_primeb 778) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 778) (778 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 778) (778 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_778 : Bid bool (zz_in_Pn 512 778) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 778) false piu_zz_primeb_false_778).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_779 : Bid bool (zz_primeb 779) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 779) (779 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 779) (779 - 1)%nat 19).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_779 : Bid bool (zz_in_Pn 512 779) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 779) false piu_zz_primeb_false_779).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_780 : Bid bool (zz_primeb 780) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 780) (780 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 780) (780 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_780 : Bid bool (zz_in_Pn 512 780) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 780) false piu_zz_primeb_false_780).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_781 : Bid bool (zz_primeb 781) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 781) (781 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 781) (781 - 1)%nat 11).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_781 : Bid bool (zz_in_Pn 512 781) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 781) false piu_zz_primeb_false_781).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_782 : Bid bool (zz_primeb 782) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 782) (782 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 782) (782 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_782 : Bid bool (zz_in_Pn 512 782) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 782) false piu_zz_primeb_false_782).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_783 : Bid bool (zz_primeb 783) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 783) (783 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 783) (783 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_783 : Bid bool (zz_in_Pn 512 783) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 783) false piu_zz_primeb_false_783).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_784 : Bid bool (zz_primeb 784) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 784) (784 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 784) (784 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_784 : Bid bool (zz_in_Pn 512 784) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 784) false piu_zz_primeb_false_784).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_785 : Bid bool (zz_primeb 785) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 785) (785 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 785) (785 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_785 : Bid bool (zz_in_Pn 512 785) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 785) false piu_zz_primeb_false_785).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_786 : Bid bool (zz_primeb 786) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 786) (786 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 786) (786 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_786 : Bid bool (zz_in_Pn 512 786) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 786) false piu_zz_primeb_false_786).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_787 : BidT (zz_in_Pn 512 787).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 787) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_788 : Bid bool (zz_primeb 788) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 788) (788 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 788) (788 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_788 : Bid bool (zz_in_Pn 512 788) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 788) false piu_zz_primeb_false_788).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_789 : Bid bool (zz_primeb 789) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 789) (789 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 789) (789 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_789 : Bid bool (zz_in_Pn 512 789) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 789) false piu_zz_primeb_false_789).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_790 : Bid bool (zz_primeb 790) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 790) (790 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 790) (790 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_790 : Bid bool (zz_in_Pn 512 790) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 790) false piu_zz_primeb_false_790).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_791 : Bid bool (zz_primeb 791) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 791) (791 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 791) (791 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_791 : Bid bool (zz_in_Pn 512 791) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 791) false piu_zz_primeb_false_791).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_792 : Bid bool (zz_primeb 792) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 792) (792 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 792) (792 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_792 : Bid bool (zz_in_Pn 512 792) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 792) false piu_zz_primeb_false_792).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_793 : Bid bool (zz_primeb 793) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 793) (793 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 793) (793 - 1)%nat 13).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_793 : Bid bool (zz_in_Pn 512 793) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 793) false piu_zz_primeb_false_793).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_794 : Bid bool (zz_primeb 794) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 794) (794 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 794) (794 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_794 : Bid bool (zz_in_Pn 512 794) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 794) false piu_zz_primeb_false_794).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_795 : Bid bool (zz_primeb 795) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 795) (795 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 795) (795 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_795 : Bid bool (zz_in_Pn 512 795) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 795) false piu_zz_primeb_false_795).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_796 : Bid bool (zz_primeb 796) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 796) (796 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 796) (796 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_796 : Bid bool (zz_in_Pn 512 796) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 796) false piu_zz_primeb_false_796).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_797 : BidT (zz_in_Pn 512 797).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 797) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_798 : Bid bool (zz_primeb 798) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 798) (798 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 798) (798 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_798 : Bid bool (zz_in_Pn 512 798) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 798) false piu_zz_primeb_false_798).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_799 : Bid bool (zz_primeb 799) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 799) (799 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 799) (799 - 1)%nat 17).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_799 : Bid bool (zz_in_Pn 512 799) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 799) false piu_zz_primeb_false_799).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_800 : Bid bool (zz_primeb 800) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 800) (800 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 800) (800 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_800 : Bid bool (zz_in_Pn 512 800) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 800) false piu_zz_primeb_false_800).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_801 : Bid bool (zz_primeb 801) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 801) (801 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 801) (801 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_801 : Bid bool (zz_in_Pn 512 801) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 801) false piu_zz_primeb_false_801).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_802 : Bid bool (zz_primeb 802) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 802) (802 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 802) (802 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_802 : Bid bool (zz_in_Pn 512 802) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 802) false piu_zz_primeb_false_802).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_803 : Bid bool (zz_primeb 803) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 803) (803 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 803) (803 - 1)%nat 11).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_803 : Bid bool (zz_in_Pn 512 803) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 803) false piu_zz_primeb_false_803).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_804 : Bid bool (zz_primeb 804) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 804) (804 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 804) (804 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_804 : Bid bool (zz_in_Pn 512 804) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 804) false piu_zz_primeb_false_804).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_805 : Bid bool (zz_primeb 805) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 805) (805 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 805) (805 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_805 : Bid bool (zz_in_Pn 512 805) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 805) false piu_zz_primeb_false_805).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_806 : Bid bool (zz_primeb 806) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 806) (806 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 806) (806 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_806 : Bid bool (zz_in_Pn 512 806) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 806) false piu_zz_primeb_false_806).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_807 : Bid bool (zz_primeb 807) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 807) (807 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 807) (807 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_807 : Bid bool (zz_in_Pn 512 807) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 807) false piu_zz_primeb_false_807).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_808 : Bid bool (zz_primeb 808) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 808) (808 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 808) (808 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_808 : Bid bool (zz_in_Pn 512 808) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 808) false piu_zz_primeb_false_808).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_809 : BidT (zz_in_Pn 512 809).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 809) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_810 : Bid bool (zz_primeb 810) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 810) (810 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 810) (810 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_810 : Bid bool (zz_in_Pn 512 810) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 810) false piu_zz_primeb_false_810).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_811 : BidT (zz_in_Pn 512 811).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 811) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_812 : Bid bool (zz_primeb 812) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 812) (812 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 812) (812 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_812 : Bid bool (zz_in_Pn 512 812) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 812) false piu_zz_primeb_false_812).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_813 : Bid bool (zz_primeb 813) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 813) (813 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 813) (813 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_813 : Bid bool (zz_in_Pn 512 813) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 813) false piu_zz_primeb_false_813).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_814 : Bid bool (zz_primeb 814) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 814) (814 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 814) (814 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_814 : Bid bool (zz_in_Pn 512 814) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 814) false piu_zz_primeb_false_814).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_815 : Bid bool (zz_primeb 815) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 815) (815 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 815) (815 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_815 : Bid bool (zz_in_Pn 512 815) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 815) false piu_zz_primeb_false_815).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_816 : Bid bool (zz_primeb 816) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 816) (816 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 816) (816 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_816 : Bid bool (zz_in_Pn 512 816) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 816) false piu_zz_primeb_false_816).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_817 : Bid bool (zz_primeb 817) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 817) (817 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 817) (817 - 1)%nat 19).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_817 : Bid bool (zz_in_Pn 512 817) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 817) false piu_zz_primeb_false_817).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_818 : Bid bool (zz_primeb 818) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 818) (818 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 818) (818 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_818 : Bid bool (zz_in_Pn 512 818) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 818) false piu_zz_primeb_false_818).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_819 : Bid bool (zz_primeb 819) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 819) (819 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 819) (819 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_819 : Bid bool (zz_in_Pn 512 819) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 819) false piu_zz_primeb_false_819).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_820 : Bid bool (zz_primeb 820) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 820) (820 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 820) (820 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_820 : Bid bool (zz_in_Pn 512 820) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 820) false piu_zz_primeb_false_820).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_821 : BidT (zz_in_Pn 512 821).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 821) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_822 : Bid bool (zz_primeb 822) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 822) (822 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 822) (822 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_822 : Bid bool (zz_in_Pn 512 822) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 822) false piu_zz_primeb_false_822).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_823 : BidT (zz_in_Pn 512 823).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 823) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_824 : Bid bool (zz_primeb 824) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 824) (824 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 824) (824 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_824 : Bid bool (zz_in_Pn 512 824) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 824) false piu_zz_primeb_false_824).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_825 : Bid bool (zz_primeb 825) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 825) (825 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 825) (825 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_825 : Bid bool (zz_in_Pn 512 825) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 825) false piu_zz_primeb_false_825).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_826 : Bid bool (zz_primeb 826) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 826) (826 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 826) (826 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_826 : Bid bool (zz_in_Pn 512 826) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 826) false piu_zz_primeb_false_826).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_827 : BidT (zz_in_Pn 512 827).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 827) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_828 : Bid bool (zz_primeb 828) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 828) (828 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 828) (828 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_828 : Bid bool (zz_in_Pn 512 828) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 828) false piu_zz_primeb_false_828).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_829 : BidT (zz_in_Pn 512 829).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 829) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_830 : Bid bool (zz_primeb 830) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 830) (830 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 830) (830 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_830 : Bid bool (zz_in_Pn 512 830) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 830) false piu_zz_primeb_false_830).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_831 : Bid bool (zz_primeb 831) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 831) (831 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 831) (831 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_831 : Bid bool (zz_in_Pn 512 831) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 831) false piu_zz_primeb_false_831).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_832 : Bid bool (zz_primeb 832) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 832) (832 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 832) (832 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_832 : Bid bool (zz_in_Pn 512 832) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 832) false piu_zz_primeb_false_832).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_833 : Bid bool (zz_primeb 833) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 833) (833 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 833) (833 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_833 : Bid bool (zz_in_Pn 512 833) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 833) false piu_zz_primeb_false_833).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_834 : Bid bool (zz_primeb 834) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 834) (834 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 834) (834 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_834 : Bid bool (zz_in_Pn 512 834) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 834) false piu_zz_primeb_false_834).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_835 : Bid bool (zz_primeb 835) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 835) (835 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 835) (835 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_835 : Bid bool (zz_in_Pn 512 835) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 835) false piu_zz_primeb_false_835).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_836 : Bid bool (zz_primeb 836) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 836) (836 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 836) (836 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_836 : Bid bool (zz_in_Pn 512 836) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 836) false piu_zz_primeb_false_836).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_837 : Bid bool (zz_primeb 837) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 837) (837 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 837) (837 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_837 : Bid bool (zz_in_Pn 512 837) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 837) false piu_zz_primeb_false_837).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_838 : Bid bool (zz_primeb 838) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 838) (838 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 838) (838 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_838 : Bid bool (zz_in_Pn 512 838) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 838) false piu_zz_primeb_false_838).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_839 : BidT (zz_in_Pn 512 839).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 839) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_840 : Bid bool (zz_primeb 840) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 840) (840 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 840) (840 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_840 : Bid bool (zz_in_Pn 512 840) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 840) false piu_zz_primeb_false_840).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_841 : Bid bool (zz_primeb 841) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 841) (841 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 841) (841 - 1)%nat 29).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_841 : Bid bool (zz_in_Pn 512 841) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 841) false piu_zz_primeb_false_841).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_842 : Bid bool (zz_primeb 842) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 842) (842 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 842) (842 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_842 : Bid bool (zz_in_Pn 512 842) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 842) false piu_zz_primeb_false_842).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_843 : Bid bool (zz_primeb 843) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 843) (843 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 843) (843 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_843 : Bid bool (zz_in_Pn 512 843) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 843) false piu_zz_primeb_false_843).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_844 : Bid bool (zz_primeb 844) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 844) (844 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 844) (844 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_844 : Bid bool (zz_in_Pn 512 844) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 844) false piu_zz_primeb_false_844).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_845 : Bid bool (zz_primeb 845) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 845) (845 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 845) (845 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_845 : Bid bool (zz_in_Pn 512 845) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 845) false piu_zz_primeb_false_845).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_846 : Bid bool (zz_primeb 846) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 846) (846 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 846) (846 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_846 : Bid bool (zz_in_Pn 512 846) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 846) false piu_zz_primeb_false_846).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_847 : Bid bool (zz_primeb 847) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 847) (847 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 847) (847 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_847 : Bid bool (zz_in_Pn 512 847) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 847) false piu_zz_primeb_false_847).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_848 : Bid bool (zz_primeb 848) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 848) (848 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 848) (848 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_848 : Bid bool (zz_in_Pn 512 848) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 848) false piu_zz_primeb_false_848).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_849 : Bid bool (zz_primeb 849) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 849) (849 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 849) (849 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_849 : Bid bool (zz_in_Pn 512 849) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 849) false piu_zz_primeb_false_849).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_850 : Bid bool (zz_primeb 850) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 850) (850 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 850) (850 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_850 : Bid bool (zz_in_Pn 512 850) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 850) false piu_zz_primeb_false_850).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_851 : Bid bool (zz_primeb 851) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 851) (851 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 851) (851 - 1)%nat 23).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_851 : Bid bool (zz_in_Pn 512 851) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 851) false piu_zz_primeb_false_851).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_852 : Bid bool (zz_primeb 852) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 852) (852 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 852) (852 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_852 : Bid bool (zz_in_Pn 512 852) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 852) false piu_zz_primeb_false_852).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_853 : BidT (zz_in_Pn 512 853).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 853) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_854 : Bid bool (zz_primeb 854) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 854) (854 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 854) (854 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_854 : Bid bool (zz_in_Pn 512 854) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 854) false piu_zz_primeb_false_854).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_855 : Bid bool (zz_primeb 855) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 855) (855 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 855) (855 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_855 : Bid bool (zz_in_Pn 512 855) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 855) false piu_zz_primeb_false_855).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_856 : Bid bool (zz_primeb 856) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 856) (856 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 856) (856 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_856 : Bid bool (zz_in_Pn 512 856) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 856) false piu_zz_primeb_false_856).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_857 : BidT (zz_in_Pn 512 857).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 857) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_858 : Bid bool (zz_primeb 858) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 858) (858 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 858) (858 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_858 : Bid bool (zz_in_Pn 512 858) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 858) false piu_zz_primeb_false_858).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_859 : BidT (zz_in_Pn 512 859).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 859) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_860 : Bid bool (zz_primeb 860) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 860) (860 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 860) (860 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_860 : Bid bool (zz_in_Pn 512 860) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 860) false piu_zz_primeb_false_860).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_861 : Bid bool (zz_primeb 861) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 861) (861 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 861) (861 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_861 : Bid bool (zz_in_Pn 512 861) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 861) false piu_zz_primeb_false_861).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_862 : Bid bool (zz_primeb 862) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 862) (862 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 862) (862 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_862 : Bid bool (zz_in_Pn 512 862) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 862) false piu_zz_primeb_false_862).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_863 : BidT (zz_in_Pn 512 863).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 863) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_864 : Bid bool (zz_primeb 864) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 864) (864 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 864) (864 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_864 : Bid bool (zz_in_Pn 512 864) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 864) false piu_zz_primeb_false_864).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_865 : Bid bool (zz_primeb 865) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 865) (865 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 865) (865 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_865 : Bid bool (zz_in_Pn 512 865) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 865) false piu_zz_primeb_false_865).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_866 : Bid bool (zz_primeb 866) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 866) (866 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 866) (866 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_866 : Bid bool (zz_in_Pn 512 866) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 866) false piu_zz_primeb_false_866).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_867 : Bid bool (zz_primeb 867) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 867) (867 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 867) (867 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_867 : Bid bool (zz_in_Pn 512 867) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 867) false piu_zz_primeb_false_867).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_868 : Bid bool (zz_primeb 868) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 868) (868 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 868) (868 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_868 : Bid bool (zz_in_Pn 512 868) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 868) false piu_zz_primeb_false_868).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_869 : Bid bool (zz_primeb 869) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 869) (869 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 869) (869 - 1)%nat 11).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_869 : Bid bool (zz_in_Pn 512 869) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 869) false piu_zz_primeb_false_869).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_870 : Bid bool (zz_primeb 870) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 870) (870 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 870) (870 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_870 : Bid bool (zz_in_Pn 512 870) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 870) false piu_zz_primeb_false_870).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_871 : Bid bool (zz_primeb 871) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 871) (871 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 871) (871 - 1)%nat 13).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_871 : Bid bool (zz_in_Pn 512 871) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 871) false piu_zz_primeb_false_871).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_872 : Bid bool (zz_primeb 872) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 872) (872 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 872) (872 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_872 : Bid bool (zz_in_Pn 512 872) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 872) false piu_zz_primeb_false_872).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_873 : Bid bool (zz_primeb 873) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 873) (873 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 873) (873 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_873 : Bid bool (zz_in_Pn 512 873) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 873) false piu_zz_primeb_false_873).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_874 : Bid bool (zz_primeb 874) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 874) (874 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 874) (874 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_874 : Bid bool (zz_in_Pn 512 874) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 874) false piu_zz_primeb_false_874).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_875 : Bid bool (zz_primeb 875) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 875) (875 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 875) (875 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_875 : Bid bool (zz_in_Pn 512 875) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 875) false piu_zz_primeb_false_875).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_876 : Bid bool (zz_primeb 876) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 876) (876 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 876) (876 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_876 : Bid bool (zz_in_Pn 512 876) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 876) false piu_zz_primeb_false_876).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_877 : BidT (zz_in_Pn 512 877).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 877) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_878 : Bid bool (zz_primeb 878) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 878) (878 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 878) (878 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_878 : Bid bool (zz_in_Pn 512 878) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 878) false piu_zz_primeb_false_878).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_879 : Bid bool (zz_primeb 879) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 879) (879 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 879) (879 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_879 : Bid bool (zz_in_Pn 512 879) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 879) false piu_zz_primeb_false_879).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_880 : Bid bool (zz_primeb 880) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 880) (880 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 880) (880 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_880 : Bid bool (zz_in_Pn 512 880) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 880) false piu_zz_primeb_false_880).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_881 : BidT (zz_in_Pn 512 881).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 881) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_882 : Bid bool (zz_primeb 882) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 882) (882 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 882) (882 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_882 : Bid bool (zz_in_Pn 512 882) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 882) false piu_zz_primeb_false_882).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_883 : BidT (zz_in_Pn 512 883).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 883) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_884 : Bid bool (zz_primeb 884) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 884) (884 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 884) (884 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_884 : Bid bool (zz_in_Pn 512 884) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 884) false piu_zz_primeb_false_884).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_885 : Bid bool (zz_primeb 885) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 885) (885 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 885) (885 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_885 : Bid bool (zz_in_Pn 512 885) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 885) false piu_zz_primeb_false_885).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_886 : Bid bool (zz_primeb 886) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 886) (886 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 886) (886 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_886 : Bid bool (zz_in_Pn 512 886) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 886) false piu_zz_primeb_false_886).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_887 : BidT (zz_in_Pn 512 887).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 887) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_888 : Bid bool (zz_primeb 888) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 888) (888 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 888) (888 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_888 : Bid bool (zz_in_Pn 512 888) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 888) false piu_zz_primeb_false_888).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_889 : Bid bool (zz_primeb 889) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 889) (889 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 889) (889 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_889 : Bid bool (zz_in_Pn 512 889) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 889) false piu_zz_primeb_false_889).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_890 : Bid bool (zz_primeb 890) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 890) (890 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 890) (890 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_890 : Bid bool (zz_in_Pn 512 890) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 890) false piu_zz_primeb_false_890).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_891 : Bid bool (zz_primeb 891) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 891) (891 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 891) (891 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_891 : Bid bool (zz_in_Pn 512 891) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 891) false piu_zz_primeb_false_891).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_892 : Bid bool (zz_primeb 892) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 892) (892 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 892) (892 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_892 : Bid bool (zz_in_Pn 512 892) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 892) false piu_zz_primeb_false_892).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_893 : Bid bool (zz_primeb 893) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 893) (893 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 893) (893 - 1)%nat 19).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_893 : Bid bool (zz_in_Pn 512 893) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 893) false piu_zz_primeb_false_893).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_894 : Bid bool (zz_primeb 894) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 894) (894 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 894) (894 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_894 : Bid bool (zz_in_Pn 512 894) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 894) false piu_zz_primeb_false_894).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_895 : Bid bool (zz_primeb 895) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 895) (895 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 895) (895 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_895 : Bid bool (zz_in_Pn 512 895) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 895) false piu_zz_primeb_false_895).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_896 : Bid bool (zz_primeb 896) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 896) (896 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 896) (896 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_896 : Bid bool (zz_in_Pn 512 896) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 896) false piu_zz_primeb_false_896).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_897 : Bid bool (zz_primeb 897) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 897) (897 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 897) (897 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_897 : Bid bool (zz_in_Pn 512 897) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 897) false piu_zz_primeb_false_897).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_898 : Bid bool (zz_primeb 898) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 898) (898 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 898) (898 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_898 : Bid bool (zz_in_Pn 512 898) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 898) false piu_zz_primeb_false_898).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_899 : Bid bool (zz_primeb 899) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 899) (899 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 899) (899 - 1)%nat 29).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_899 : Bid bool (zz_in_Pn 512 899) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 899) false piu_zz_primeb_false_899).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_900 : Bid bool (zz_primeb 900) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 900) (900 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 900) (900 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_900 : Bid bool (zz_in_Pn 512 900) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 900) false piu_zz_primeb_false_900).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_901 : Bid bool (zz_primeb 901) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 901) (901 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 901) (901 - 1)%nat 17).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_901 : Bid bool (zz_in_Pn 512 901) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 901) false piu_zz_primeb_false_901).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_902 : Bid bool (zz_primeb 902) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 902) (902 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 902) (902 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_902 : Bid bool (zz_in_Pn 512 902) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 902) false piu_zz_primeb_false_902).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_903 : Bid bool (zz_primeb 903) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 903) (903 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 903) (903 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_903 : Bid bool (zz_in_Pn 512 903) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 903) false piu_zz_primeb_false_903).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_904 : Bid bool (zz_primeb 904) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 904) (904 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 904) (904 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_904 : Bid bool (zz_in_Pn 512 904) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 904) false piu_zz_primeb_false_904).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_905 : Bid bool (zz_primeb 905) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 905) (905 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 905) (905 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_905 : Bid bool (zz_in_Pn 512 905) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 905) false piu_zz_primeb_false_905).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_906 : Bid bool (zz_primeb 906) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 906) (906 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 906) (906 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_906 : Bid bool (zz_in_Pn 512 906) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 906) false piu_zz_primeb_false_906).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_907 : BidT (zz_in_Pn 512 907).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 907) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_908 : Bid bool (zz_primeb 908) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 908) (908 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 908) (908 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_908 : Bid bool (zz_in_Pn 512 908) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 908) false piu_zz_primeb_false_908).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_909 : Bid bool (zz_primeb 909) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 909) (909 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 909) (909 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_909 : Bid bool (zz_in_Pn 512 909) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 909) false piu_zz_primeb_false_909).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_910 : Bid bool (zz_primeb 910) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 910) (910 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 910) (910 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_910 : Bid bool (zz_in_Pn 512 910) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 910) false piu_zz_primeb_false_910).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_911 : BidT (zz_in_Pn 512 911).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 911) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_912 : Bid bool (zz_primeb 912) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 912) (912 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 912) (912 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_912 : Bid bool (zz_in_Pn 512 912) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 912) false piu_zz_primeb_false_912).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_913 : Bid bool (zz_primeb 913) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 913) (913 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 913) (913 - 1)%nat 11).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_913 : Bid bool (zz_in_Pn 512 913) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 913) false piu_zz_primeb_false_913).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_914 : Bid bool (zz_primeb 914) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 914) (914 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 914) (914 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_914 : Bid bool (zz_in_Pn 512 914) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 914) false piu_zz_primeb_false_914).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_915 : Bid bool (zz_primeb 915) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 915) (915 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 915) (915 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_915 : Bid bool (zz_in_Pn 512 915) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 915) false piu_zz_primeb_false_915).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_916 : Bid bool (zz_primeb 916) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 916) (916 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 916) (916 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_916 : Bid bool (zz_in_Pn 512 916) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 916) false piu_zz_primeb_false_916).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_917 : Bid bool (zz_primeb 917) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 917) (917 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 917) (917 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_917 : Bid bool (zz_in_Pn 512 917) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 917) false piu_zz_primeb_false_917).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_918 : Bid bool (zz_primeb 918) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 918) (918 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 918) (918 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_918 : Bid bool (zz_in_Pn 512 918) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 918) false piu_zz_primeb_false_918).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_919 : BidT (zz_in_Pn 512 919).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 919) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_920 : Bid bool (zz_primeb 920) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 920) (920 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 920) (920 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_920 : Bid bool (zz_in_Pn 512 920) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 920) false piu_zz_primeb_false_920).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_921 : Bid bool (zz_primeb 921) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 921) (921 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 921) (921 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_921 : Bid bool (zz_in_Pn 512 921) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 921) false piu_zz_primeb_false_921).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_922 : Bid bool (zz_primeb 922) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 922) (922 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 922) (922 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_922 : Bid bool (zz_in_Pn 512 922) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 922) false piu_zz_primeb_false_922).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_923 : Bid bool (zz_primeb 923) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 923) (923 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 923) (923 - 1)%nat 13).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_923 : Bid bool (zz_in_Pn 512 923) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 923) false piu_zz_primeb_false_923).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_924 : Bid bool (zz_primeb 924) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 924) (924 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 924) (924 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_924 : Bid bool (zz_in_Pn 512 924) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 924) false piu_zz_primeb_false_924).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_925 : Bid bool (zz_primeb 925) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 925) (925 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 925) (925 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_925 : Bid bool (zz_in_Pn 512 925) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 925) false piu_zz_primeb_false_925).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_926 : Bid bool (zz_primeb 926) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 926) (926 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 926) (926 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_926 : Bid bool (zz_in_Pn 512 926) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 926) false piu_zz_primeb_false_926).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_927 : Bid bool (zz_primeb 927) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 927) (927 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 927) (927 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_927 : Bid bool (zz_in_Pn 512 927) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 927) false piu_zz_primeb_false_927).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_928 : Bid bool (zz_primeb 928) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 928) (928 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 928) (928 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_928 : Bid bool (zz_in_Pn 512 928) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 928) false piu_zz_primeb_false_928).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_929 : BidT (zz_in_Pn 512 929).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 929) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_930 : Bid bool (zz_primeb 930) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 930) (930 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 930) (930 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_930 : Bid bool (zz_in_Pn 512 930) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 930) false piu_zz_primeb_false_930).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_931 : Bid bool (zz_primeb 931) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 931) (931 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 931) (931 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_931 : Bid bool (zz_in_Pn 512 931) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 931) false piu_zz_primeb_false_931).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_932 : Bid bool (zz_primeb 932) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 932) (932 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 932) (932 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_932 : Bid bool (zz_in_Pn 512 932) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 932) false piu_zz_primeb_false_932).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_933 : Bid bool (zz_primeb 933) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 933) (933 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 933) (933 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_933 : Bid bool (zz_in_Pn 512 933) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 933) false piu_zz_primeb_false_933).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_934 : Bid bool (zz_primeb 934) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 934) (934 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 934) (934 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_934 : Bid bool (zz_in_Pn 512 934) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 934) false piu_zz_primeb_false_934).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_935 : Bid bool (zz_primeb 935) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 935) (935 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 935) (935 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_935 : Bid bool (zz_in_Pn 512 935) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 935) false piu_zz_primeb_false_935).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_936 : Bid bool (zz_primeb 936) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 936) (936 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 936) (936 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_936 : Bid bool (zz_in_Pn 512 936) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 936) false piu_zz_primeb_false_936).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_937 : BidT (zz_in_Pn 512 937).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 937) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_938 : Bid bool (zz_primeb 938) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 938) (938 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 938) (938 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_938 : Bid bool (zz_in_Pn 512 938) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 938) false piu_zz_primeb_false_938).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_939 : Bid bool (zz_primeb 939) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 939) (939 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 939) (939 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_939 : Bid bool (zz_in_Pn 512 939) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 939) false piu_zz_primeb_false_939).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_940 : Bid bool (zz_primeb 940) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 940) (940 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 940) (940 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_940 : Bid bool (zz_in_Pn 512 940) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 940) false piu_zz_primeb_false_940).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_941 : BidT (zz_in_Pn 512 941).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 941) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_942 : Bid bool (zz_primeb 942) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 942) (942 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 942) (942 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_942 : Bid bool (zz_in_Pn 512 942) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 942) false piu_zz_primeb_false_942).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_943 : Bid bool (zz_primeb 943) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 943) (943 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 943) (943 - 1)%nat 23).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_943 : Bid bool (zz_in_Pn 512 943) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 943) false piu_zz_primeb_false_943).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_944 : Bid bool (zz_primeb 944) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 944) (944 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 944) (944 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_944 : Bid bool (zz_in_Pn 512 944) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 944) false piu_zz_primeb_false_944).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_945 : Bid bool (zz_primeb 945) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 945) (945 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 945) (945 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_945 : Bid bool (zz_in_Pn 512 945) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 945) false piu_zz_primeb_false_945).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_946 : Bid bool (zz_primeb 946) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 946) (946 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 946) (946 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_946 : Bid bool (zz_in_Pn 512 946) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 946) false piu_zz_primeb_false_946).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_947 : BidT (zz_in_Pn 512 947).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 947) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_948 : Bid bool (zz_primeb 948) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 948) (948 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 948) (948 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_948 : Bid bool (zz_in_Pn 512 948) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 948) false piu_zz_primeb_false_948).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_949 : Bid bool (zz_primeb 949) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 949) (949 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 949) (949 - 1)%nat 13).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_949 : Bid bool (zz_in_Pn 512 949) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 949) false piu_zz_primeb_false_949).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_950 : Bid bool (zz_primeb 950) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 950) (950 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 950) (950 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_950 : Bid bool (zz_in_Pn 512 950) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 950) false piu_zz_primeb_false_950).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_951 : Bid bool (zz_primeb 951) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 951) (951 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 951) (951 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_951 : Bid bool (zz_in_Pn 512 951) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 951) false piu_zz_primeb_false_951).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_952 : Bid bool (zz_primeb 952) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 952) (952 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 952) (952 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_952 : Bid bool (zz_in_Pn 512 952) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 952) false piu_zz_primeb_false_952).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_953 : BidT (zz_in_Pn 512 953).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 953) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_954 : Bid bool (zz_primeb 954) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 954) (954 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 954) (954 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_954 : Bid bool (zz_in_Pn 512 954) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 954) false piu_zz_primeb_false_954).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_955 : Bid bool (zz_primeb 955) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 955) (955 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 955) (955 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_955 : Bid bool (zz_in_Pn 512 955) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 955) false piu_zz_primeb_false_955).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_956 : Bid bool (zz_primeb 956) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 956) (956 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 956) (956 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_956 : Bid bool (zz_in_Pn 512 956) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 956) false piu_zz_primeb_false_956).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_957 : Bid bool (zz_primeb 957) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 957) (957 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 957) (957 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_957 : Bid bool (zz_in_Pn 512 957) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 957) false piu_zz_primeb_false_957).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_958 : Bid bool (zz_primeb 958) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 958) (958 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 958) (958 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_958 : Bid bool (zz_in_Pn 512 958) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 958) false piu_zz_primeb_false_958).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_959 : Bid bool (zz_primeb 959) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 959) (959 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 959) (959 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_959 : Bid bool (zz_in_Pn 512 959) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 959) false piu_zz_primeb_false_959).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_960 : Bid bool (zz_primeb 960) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 960) (960 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 960) (960 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_960 : Bid bool (zz_in_Pn 512 960) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 960) false piu_zz_primeb_false_960).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_961 : Bid bool (zz_primeb 961) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 961) (961 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 961) (961 - 1)%nat 31).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_961 : Bid bool (zz_in_Pn 512 961) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 961) false piu_zz_primeb_false_961).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_962 : Bid bool (zz_primeb 962) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 962) (962 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 962) (962 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_962 : Bid bool (zz_in_Pn 512 962) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 962) false piu_zz_primeb_false_962).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_963 : Bid bool (zz_primeb 963) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 963) (963 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 963) (963 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_963 : Bid bool (zz_in_Pn 512 963) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 963) false piu_zz_primeb_false_963).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_964 : Bid bool (zz_primeb 964) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 964) (964 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 964) (964 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_964 : Bid bool (zz_in_Pn 512 964) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 964) false piu_zz_primeb_false_964).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_965 : Bid bool (zz_primeb 965) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 965) (965 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 965) (965 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_965 : Bid bool (zz_in_Pn 512 965) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 965) false piu_zz_primeb_false_965).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_966 : Bid bool (zz_primeb 966) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 966) (966 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 966) (966 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_966 : Bid bool (zz_in_Pn 512 966) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 966) false piu_zz_primeb_false_966).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_967 : BidT (zz_in_Pn 512 967).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 967) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_968 : Bid bool (zz_primeb 968) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 968) (968 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 968) (968 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_968 : Bid bool (zz_in_Pn 512 968) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 968) false piu_zz_primeb_false_968).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_969 : Bid bool (zz_primeb 969) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 969) (969 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 969) (969 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_969 : Bid bool (zz_in_Pn 512 969) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 969) false piu_zz_primeb_false_969).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_970 : Bid bool (zz_primeb 970) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 970) (970 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 970) (970 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_970 : Bid bool (zz_in_Pn 512 970) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 970) false piu_zz_primeb_false_970).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_971 : BidT (zz_in_Pn 512 971).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 971) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_972 : Bid bool (zz_primeb 972) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 972) (972 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 972) (972 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_972 : Bid bool (zz_in_Pn 512 972) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 972) false piu_zz_primeb_false_972).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_973 : Bid bool (zz_primeb 973) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 973) (973 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 973) (973 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_973 : Bid bool (zz_in_Pn 512 973) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 973) false piu_zz_primeb_false_973).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_974 : Bid bool (zz_primeb 974) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 974) (974 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 974) (974 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_974 : Bid bool (zz_in_Pn 512 974) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 974) false piu_zz_primeb_false_974).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_975 : Bid bool (zz_primeb 975) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 975) (975 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 975) (975 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_975 : Bid bool (zz_in_Pn 512 975) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 975) false piu_zz_primeb_false_975).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_976 : Bid bool (zz_primeb 976) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 976) (976 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 976) (976 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_976 : Bid bool (zz_in_Pn 512 976) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 976) false piu_zz_primeb_false_976).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_977 : BidT (zz_in_Pn 512 977).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 977) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_978 : Bid bool (zz_primeb 978) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 978) (978 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 978) (978 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_978 : Bid bool (zz_in_Pn 512 978) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 978) false piu_zz_primeb_false_978).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_979 : Bid bool (zz_primeb 979) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 979) (979 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 979) (979 - 1)%nat 11).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_979 : Bid bool (zz_in_Pn 512 979) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 979) false piu_zz_primeb_false_979).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_980 : Bid bool (zz_primeb 980) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 980) (980 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 980) (980 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_980 : Bid bool (zz_in_Pn 512 980) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 980) false piu_zz_primeb_false_980).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_981 : Bid bool (zz_primeb 981) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 981) (981 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 981) (981 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_981 : Bid bool (zz_in_Pn 512 981) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 981) false piu_zz_primeb_false_981).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_982 : Bid bool (zz_primeb 982) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 982) (982 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 982) (982 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_982 : Bid bool (zz_in_Pn 512 982) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 982) false piu_zz_primeb_false_982).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_983 : BidT (zz_in_Pn 512 983).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 983) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_984 : Bid bool (zz_primeb 984) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 984) (984 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 984) (984 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_984 : Bid bool (zz_in_Pn 512 984) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 984) false piu_zz_primeb_false_984).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_985 : Bid bool (zz_primeb 985) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 985) (985 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 985) (985 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_985 : Bid bool (zz_in_Pn 512 985) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 985) false piu_zz_primeb_false_985).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_986 : Bid bool (zz_primeb 986) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 986) (986 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 986) (986 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_986 : Bid bool (zz_in_Pn 512 986) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 986) false piu_zz_primeb_false_986).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_987 : Bid bool (zz_primeb 987) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 987) (987 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 987) (987 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_987 : Bid bool (zz_in_Pn 512 987) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 987) false piu_zz_primeb_false_987).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_988 : Bid bool (zz_primeb 988) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 988) (988 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 988) (988 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_988 : Bid bool (zz_in_Pn 512 988) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 988) false piu_zz_primeb_false_988).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_989 : Bid bool (zz_primeb 989) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 989) (989 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 989) (989 - 1)%nat 23).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_989 : Bid bool (zz_in_Pn 512 989) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 989) false piu_zz_primeb_false_989).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_990 : Bid bool (zz_primeb 990) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 990) (990 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 990) (990 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_990 : Bid bool (zz_in_Pn 512 990) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 990) false piu_zz_primeb_false_990).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_991 : BidT (zz_in_Pn 512 991).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 991) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_992 : Bid bool (zz_primeb 992) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 992) (992 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 992) (992 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_992 : Bid bool (zz_in_Pn 512 992) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 992) false piu_zz_primeb_false_992).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_993 : Bid bool (zz_primeb 993) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 993) (993 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 993) (993 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_993 : Bid bool (zz_in_Pn 512 993) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 993) false piu_zz_primeb_false_993).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_994 : Bid bool (zz_primeb 994) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 994) (994 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 994) (994 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_994 : Bid bool (zz_in_Pn 512 994) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 994) false piu_zz_primeb_false_994).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_995 : Bid bool (zz_primeb 995) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 995) (995 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 995) (995 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_995 : Bid bool (zz_in_Pn 512 995) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 995) false piu_zz_primeb_false_995).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_996 : Bid bool (zz_primeb 996) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 996) (996 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 996) (996 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_996 : Bid bool (zz_in_Pn 512 996) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 996) false piu_zz_primeb_false_996).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_997 : BidT (zz_in_Pn 512 997).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 997) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_998 : Bid bool (zz_primeb 998) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 998) (998 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 998) (998 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_998 : Bid bool (zz_in_Pn 512 998) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 998) false piu_zz_primeb_false_998).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_999 : Bid bool (zz_primeb 999) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 999) (999 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 999) (999 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_999 : Bid bool (zz_in_Pn 512 999) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 999) false piu_zz_primeb_false_999).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1000 : Bid bool (zz_primeb 1000) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1000) (1000 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1000) (1000 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_1000 : Bid bool (zz_in_Pn 512 1000) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1000) false piu_zz_primeb_false_1000).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1001 : Bid bool (zz_primeb 1001) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1001) (1001 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1001) (1001 - 1)%nat 7).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_1001 : Bid bool (zz_in_Pn 512 1001) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1001) false piu_zz_primeb_false_1001).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1002 : Bid bool (zz_primeb 1002) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1002) (1002 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1002) (1002 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_1002 : Bid bool (zz_in_Pn 512 1002) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1002) false piu_zz_primeb_false_1002).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1003 : Bid bool (zz_primeb 1003) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1003) (1003 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1003) (1003 - 1)%nat 17).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_1003 : Bid bool (zz_in_Pn 512 1003) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1003) false piu_zz_primeb_false_1003).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1004 : Bid bool (zz_primeb 1004) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1004) (1004 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1004) (1004 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_1004 : Bid bool (zz_in_Pn 512 1004) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1004) false piu_zz_primeb_false_1004).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1005 : Bid bool (zz_primeb 1005) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1005) (1005 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1005) (1005 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_1005 : Bid bool (zz_in_Pn 512 1005) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1005) false piu_zz_primeb_false_1005).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1006 : Bid bool (zz_primeb 1006) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1006) (1006 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1006) (1006 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_1006 : Bid bool (zz_in_Pn 512 1006) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1006) false piu_zz_primeb_false_1006).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1007 : Bid bool (zz_primeb 1007) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1007) (1007 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1007) (1007 - 1)%nat 19).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_1007 : Bid bool (zz_in_Pn 512 1007) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1007) false piu_zz_primeb_false_1007).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1008 : Bid bool (zz_primeb 1008) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1008) (1008 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1008) (1008 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_1008 : Bid bool (zz_in_Pn 512 1008) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1008) false piu_zz_primeb_false_1008).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_1009 : BidT (zz_in_Pn 512 1009).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1009) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1010 : Bid bool (zz_primeb 1010) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1010) (1010 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1010) (1010 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_1010 : Bid bool (zz_in_Pn 512 1010) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1010) false piu_zz_primeb_false_1010).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1011 : Bid bool (zz_primeb 1011) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1011) (1011 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1011) (1011 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_1011 : Bid bool (zz_in_Pn 512 1011) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1011) false piu_zz_primeb_false_1011).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1012 : Bid bool (zz_primeb 1012) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1012) (1012 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1012) (1012 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_1012 : Bid bool (zz_in_Pn 512 1012) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1012) false piu_zz_primeb_false_1012).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_1013 : BidT (zz_in_Pn 512 1013).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1013) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1014 : Bid bool (zz_primeb 1014) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1014) (1014 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1014) (1014 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_1014 : Bid bool (zz_in_Pn 512 1014) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1014) false piu_zz_primeb_false_1014).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1015 : Bid bool (zz_primeb 1015) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1015) (1015 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1015) (1015 - 1)%nat 5).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_1015 : Bid bool (zz_in_Pn 512 1015) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1015) false piu_zz_primeb_false_1015).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1016 : Bid bool (zz_primeb 1016) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1016) (1016 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1016) (1016 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_1016 : Bid bool (zz_in_Pn 512 1016) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1016) false piu_zz_primeb_false_1016).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1017 : Bid bool (zz_primeb 1017) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1017) (1017 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1017) (1017 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_1017 : Bid bool (zz_in_Pn 512 1017) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1017) false piu_zz_primeb_false_1017).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1018 : Bid bool (zz_primeb 1018) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1018) (1018 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1018) (1018 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_1018 : Bid bool (zz_in_Pn 512 1018) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1018) false piu_zz_primeb_false_1018).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_1019 : BidT (zz_in_Pn 512 1019).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1019) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1020 : Bid bool (zz_primeb 1020) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1020) (1020 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1020) (1020 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_1020 : Bid bool (zz_in_Pn 512 1020) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1020) false piu_zz_primeb_false_1020).
  reflexivity.
Defined.

Lemma piu_zz_inPn_512_1021 : BidT (zz_in_Pn 512 1021).
Proof.
  apply BidT_intro. unfold zz_in_Pn.
  replace (zz_primeb 1021) with true by (vm_compute; reflexivity).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1022 : Bid bool (zz_primeb 1022) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1022) (1022 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1022) (1022 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_1022 : Bid bool (zz_in_Pn 512 1022) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1022) false piu_zz_primeb_false_1022).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1023 : Bid bool (zz_primeb 1023) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1023) (1023 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1023) (1023 - 1)%nat 3).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_1023 : Bid bool (zz_in_Pn 512 1023) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1023) false piu_zz_primeb_false_1023).
  reflexivity.
Defined.

Lemma piu_zz_primeb_false_1024 : Bid bool (zz_primeb 1024) false.
Proof.
  apply Bid_intro. unfold zz_primeb.
  assert (Hh : zz_nodiv_upto (Z.of_nat 1024) (1024 - 1)%nat = false).
  { apply Bid_elim.
    apply (piu_zz_nodiv_upto_hit (Z.of_nat 1024) (1024 - 1)%nat 2).
    - lia.
    - lia.
    - vm_compute. reflexivity. }
  rewrite Hh. apply andb_false_r.
Defined.

Lemma piu_zz_inPn_512_1024 : Bid bool (zz_in_Pn 512 1024) false.
Proof.
  apply Bid_intro. unfold zz_in_Pn.
  rewrite (Bid_elim bool (zz_primeb 1024) false piu_zz_primeb_false_1024).
  reflexivity.
Defined.

(* Section T3: assumption audit, one Print Assumptions per theorem. *)
Print Assumptions piu_zz_inPn_512_513.
Print Assumptions piu_zz_inPn_512_514.
Print Assumptions piu_zz_inPn_512_515.
Print Assumptions piu_zz_inPn_512_516.
Print Assumptions piu_zz_inPn_512_517.
Print Assumptions piu_zz_inPn_512_518.
Print Assumptions piu_zz_inPn_512_519.
Print Assumptions piu_zz_inPn_512_520.
Print Assumptions piu_zz_inPn_512_521.
Print Assumptions piu_zz_inPn_512_522.
Print Assumptions piu_zz_inPn_512_523.
Print Assumptions piu_zz_inPn_512_524.
Print Assumptions piu_zz_inPn_512_525.
Print Assumptions piu_zz_inPn_512_526.
Print Assumptions piu_zz_inPn_512_527.
Print Assumptions piu_zz_inPn_512_528.
Print Assumptions piu_zz_inPn_512_529.
Print Assumptions piu_zz_inPn_512_530.
Print Assumptions piu_zz_inPn_512_531.
Print Assumptions piu_zz_inPn_512_532.
Print Assumptions piu_zz_inPn_512_533.
Print Assumptions piu_zz_inPn_512_534.
Print Assumptions piu_zz_inPn_512_535.
Print Assumptions piu_zz_inPn_512_536.
Print Assumptions piu_zz_inPn_512_537.
Print Assumptions piu_zz_inPn_512_538.
Print Assumptions piu_zz_inPn_512_539.
Print Assumptions piu_zz_inPn_512_540.
Print Assumptions piu_zz_inPn_512_541.
Print Assumptions piu_zz_inPn_512_542.
Print Assumptions piu_zz_inPn_512_543.
Print Assumptions piu_zz_inPn_512_544.
Print Assumptions piu_zz_inPn_512_545.
Print Assumptions piu_zz_inPn_512_546.
Print Assumptions piu_zz_inPn_512_547.
Print Assumptions piu_zz_inPn_512_548.
Print Assumptions piu_zz_inPn_512_549.
Print Assumptions piu_zz_inPn_512_550.
Print Assumptions piu_zz_inPn_512_551.
Print Assumptions piu_zz_inPn_512_552.
Print Assumptions piu_zz_inPn_512_553.
Print Assumptions piu_zz_inPn_512_554.
Print Assumptions piu_zz_inPn_512_555.
Print Assumptions piu_zz_inPn_512_556.
Print Assumptions piu_zz_inPn_512_557.
Print Assumptions piu_zz_inPn_512_558.
Print Assumptions piu_zz_inPn_512_559.
Print Assumptions piu_zz_inPn_512_560.
Print Assumptions piu_zz_inPn_512_561.
Print Assumptions piu_zz_inPn_512_562.
Print Assumptions piu_zz_inPn_512_563.
Print Assumptions piu_zz_inPn_512_564.
Print Assumptions piu_zz_inPn_512_565.
Print Assumptions piu_zz_inPn_512_566.
Print Assumptions piu_zz_inPn_512_567.
Print Assumptions piu_zz_inPn_512_568.
Print Assumptions piu_zz_inPn_512_569.
Print Assumptions piu_zz_inPn_512_570.
Print Assumptions piu_zz_inPn_512_571.
Print Assumptions piu_zz_inPn_512_572.
Print Assumptions piu_zz_inPn_512_573.
Print Assumptions piu_zz_inPn_512_574.
Print Assumptions piu_zz_inPn_512_575.
Print Assumptions piu_zz_inPn_512_576.
Print Assumptions piu_zz_inPn_512_577.
Print Assumptions piu_zz_inPn_512_578.
Print Assumptions piu_zz_inPn_512_579.
Print Assumptions piu_zz_inPn_512_580.
Print Assumptions piu_zz_inPn_512_581.
Print Assumptions piu_zz_inPn_512_582.
Print Assumptions piu_zz_inPn_512_583.
Print Assumptions piu_zz_inPn_512_584.
Print Assumptions piu_zz_inPn_512_585.
Print Assumptions piu_zz_inPn_512_586.
Print Assumptions piu_zz_inPn_512_587.
Print Assumptions piu_zz_inPn_512_588.
Print Assumptions piu_zz_inPn_512_589.
Print Assumptions piu_zz_inPn_512_590.
Print Assumptions piu_zz_inPn_512_591.
Print Assumptions piu_zz_inPn_512_592.
Print Assumptions piu_zz_inPn_512_593.
Print Assumptions piu_zz_inPn_512_594.
Print Assumptions piu_zz_inPn_512_595.
Print Assumptions piu_zz_inPn_512_596.
Print Assumptions piu_zz_inPn_512_597.
Print Assumptions piu_zz_inPn_512_598.
Print Assumptions piu_zz_inPn_512_599.
Print Assumptions piu_zz_inPn_512_600.
Print Assumptions piu_zz_inPn_512_601.
Print Assumptions piu_zz_inPn_512_602.
Print Assumptions piu_zz_inPn_512_603.
Print Assumptions piu_zz_inPn_512_604.
Print Assumptions piu_zz_inPn_512_605.
Print Assumptions piu_zz_inPn_512_606.
Print Assumptions piu_zz_inPn_512_607.
Print Assumptions piu_zz_inPn_512_608.
Print Assumptions piu_zz_inPn_512_609.
Print Assumptions piu_zz_inPn_512_610.
Print Assumptions piu_zz_inPn_512_611.
Print Assumptions piu_zz_inPn_512_612.
Print Assumptions piu_zz_inPn_512_613.
Print Assumptions piu_zz_inPn_512_614.
Print Assumptions piu_zz_inPn_512_615.
Print Assumptions piu_zz_inPn_512_616.
Print Assumptions piu_zz_inPn_512_617.
Print Assumptions piu_zz_inPn_512_618.
Print Assumptions piu_zz_inPn_512_619.
Print Assumptions piu_zz_inPn_512_620.
Print Assumptions piu_zz_inPn_512_621.
Print Assumptions piu_zz_inPn_512_622.
Print Assumptions piu_zz_inPn_512_623.
Print Assumptions piu_zz_inPn_512_624.
Print Assumptions piu_zz_inPn_512_625.
Print Assumptions piu_zz_inPn_512_626.
Print Assumptions piu_zz_inPn_512_627.
Print Assumptions piu_zz_inPn_512_628.
Print Assumptions piu_zz_inPn_512_629.
Print Assumptions piu_zz_inPn_512_630.
Print Assumptions piu_zz_inPn_512_631.
Print Assumptions piu_zz_inPn_512_632.
Print Assumptions piu_zz_inPn_512_633.
Print Assumptions piu_zz_inPn_512_634.
Print Assumptions piu_zz_inPn_512_635.
Print Assumptions piu_zz_inPn_512_636.
Print Assumptions piu_zz_inPn_512_637.
Print Assumptions piu_zz_inPn_512_638.
Print Assumptions piu_zz_inPn_512_639.
Print Assumptions piu_zz_inPn_512_640.
Print Assumptions piu_zz_inPn_512_641.
Print Assumptions piu_zz_inPn_512_642.
Print Assumptions piu_zz_inPn_512_643.
Print Assumptions piu_zz_inPn_512_644.
Print Assumptions piu_zz_inPn_512_645.
Print Assumptions piu_zz_inPn_512_646.
Print Assumptions piu_zz_inPn_512_647.
Print Assumptions piu_zz_inPn_512_648.
Print Assumptions piu_zz_inPn_512_649.
Print Assumptions piu_zz_inPn_512_650.
Print Assumptions piu_zz_inPn_512_651.
Print Assumptions piu_zz_inPn_512_652.
Print Assumptions piu_zz_inPn_512_653.
Print Assumptions piu_zz_inPn_512_654.
Print Assumptions piu_zz_inPn_512_655.
Print Assumptions piu_zz_inPn_512_656.
Print Assumptions piu_zz_inPn_512_657.
Print Assumptions piu_zz_inPn_512_658.
Print Assumptions piu_zz_inPn_512_659.
Print Assumptions piu_zz_inPn_512_660.
Print Assumptions piu_zz_inPn_512_661.
Print Assumptions piu_zz_inPn_512_662.
Print Assumptions piu_zz_inPn_512_663.
Print Assumptions piu_zz_inPn_512_664.
Print Assumptions piu_zz_inPn_512_665.
Print Assumptions piu_zz_inPn_512_666.
Print Assumptions piu_zz_inPn_512_667.
Print Assumptions piu_zz_inPn_512_668.
Print Assumptions piu_zz_inPn_512_669.
Print Assumptions piu_zz_inPn_512_670.
Print Assumptions piu_zz_inPn_512_671.
Print Assumptions piu_zz_inPn_512_672.
Print Assumptions piu_zz_inPn_512_673.
Print Assumptions piu_zz_inPn_512_674.
Print Assumptions piu_zz_inPn_512_675.
Print Assumptions piu_zz_inPn_512_676.
Print Assumptions piu_zz_inPn_512_677.
Print Assumptions piu_zz_inPn_512_678.
Print Assumptions piu_zz_inPn_512_679.
Print Assumptions piu_zz_inPn_512_680.
Print Assumptions piu_zz_inPn_512_681.
Print Assumptions piu_zz_inPn_512_682.
Print Assumptions piu_zz_inPn_512_683.
Print Assumptions piu_zz_inPn_512_684.
Print Assumptions piu_zz_inPn_512_685.
Print Assumptions piu_zz_inPn_512_686.
Print Assumptions piu_zz_inPn_512_687.
Print Assumptions piu_zz_inPn_512_688.
Print Assumptions piu_zz_inPn_512_689.
Print Assumptions piu_zz_inPn_512_690.
Print Assumptions piu_zz_inPn_512_691.
Print Assumptions piu_zz_inPn_512_692.
Print Assumptions piu_zz_inPn_512_693.
Print Assumptions piu_zz_inPn_512_694.
Print Assumptions piu_zz_inPn_512_695.
Print Assumptions piu_zz_inPn_512_696.
Print Assumptions piu_zz_inPn_512_697.
Print Assumptions piu_zz_inPn_512_698.
Print Assumptions piu_zz_inPn_512_699.
Print Assumptions piu_zz_inPn_512_700.
Print Assumptions piu_zz_inPn_512_701.
Print Assumptions piu_zz_inPn_512_702.
Print Assumptions piu_zz_inPn_512_703.
Print Assumptions piu_zz_inPn_512_704.
Print Assumptions piu_zz_inPn_512_705.
Print Assumptions piu_zz_inPn_512_706.
Print Assumptions piu_zz_inPn_512_707.
Print Assumptions piu_zz_inPn_512_708.
Print Assumptions piu_zz_inPn_512_709.
Print Assumptions piu_zz_inPn_512_710.
Print Assumptions piu_zz_inPn_512_711.
Print Assumptions piu_zz_inPn_512_712.
Print Assumptions piu_zz_inPn_512_713.
Print Assumptions piu_zz_inPn_512_714.
Print Assumptions piu_zz_inPn_512_715.
Print Assumptions piu_zz_inPn_512_716.
Print Assumptions piu_zz_inPn_512_717.
Print Assumptions piu_zz_inPn_512_718.
Print Assumptions piu_zz_inPn_512_719.
Print Assumptions piu_zz_inPn_512_720.
Print Assumptions piu_zz_inPn_512_721.
Print Assumptions piu_zz_inPn_512_722.
Print Assumptions piu_zz_inPn_512_723.
Print Assumptions piu_zz_inPn_512_724.
Print Assumptions piu_zz_inPn_512_725.
Print Assumptions piu_zz_inPn_512_726.
Print Assumptions piu_zz_inPn_512_727.
Print Assumptions piu_zz_inPn_512_728.
Print Assumptions piu_zz_inPn_512_729.
Print Assumptions piu_zz_inPn_512_730.
Print Assumptions piu_zz_inPn_512_731.
Print Assumptions piu_zz_inPn_512_732.
Print Assumptions piu_zz_inPn_512_733.
Print Assumptions piu_zz_inPn_512_734.
Print Assumptions piu_zz_inPn_512_735.
Print Assumptions piu_zz_inPn_512_736.
Print Assumptions piu_zz_inPn_512_737.
Print Assumptions piu_zz_inPn_512_738.
Print Assumptions piu_zz_inPn_512_739.
Print Assumptions piu_zz_inPn_512_740.
Print Assumptions piu_zz_inPn_512_741.
Print Assumptions piu_zz_inPn_512_742.
Print Assumptions piu_zz_inPn_512_743.
Print Assumptions piu_zz_inPn_512_744.
Print Assumptions piu_zz_inPn_512_745.
Print Assumptions piu_zz_inPn_512_746.
Print Assumptions piu_zz_inPn_512_747.
Print Assumptions piu_zz_inPn_512_748.
Print Assumptions piu_zz_inPn_512_749.
Print Assumptions piu_zz_inPn_512_750.
Print Assumptions piu_zz_inPn_512_751.
Print Assumptions piu_zz_inPn_512_752.
Print Assumptions piu_zz_inPn_512_753.
Print Assumptions piu_zz_inPn_512_754.
Print Assumptions piu_zz_inPn_512_755.
Print Assumptions piu_zz_inPn_512_756.
Print Assumptions piu_zz_inPn_512_757.
Print Assumptions piu_zz_inPn_512_758.
Print Assumptions piu_zz_inPn_512_759.
Print Assumptions piu_zz_inPn_512_760.
Print Assumptions piu_zz_inPn_512_761.
Print Assumptions piu_zz_inPn_512_762.
Print Assumptions piu_zz_inPn_512_763.
Print Assumptions piu_zz_inPn_512_764.
Print Assumptions piu_zz_inPn_512_765.
Print Assumptions piu_zz_inPn_512_766.
Print Assumptions piu_zz_inPn_512_767.
Print Assumptions piu_zz_inPn_512_768.
Print Assumptions piu_zz_inPn_512_769.
Print Assumptions piu_zz_primeb_false_770.
Print Assumptions piu_zz_inPn_512_770.
Print Assumptions piu_zz_primeb_false_771.
Print Assumptions piu_zz_inPn_512_771.
Print Assumptions piu_zz_primeb_false_772.
Print Assumptions piu_zz_inPn_512_772.
Print Assumptions piu_zz_inPn_512_773.
Print Assumptions piu_zz_primeb_false_774.
Print Assumptions piu_zz_inPn_512_774.
Print Assumptions piu_zz_primeb_false_775.
Print Assumptions piu_zz_inPn_512_775.
Print Assumptions piu_zz_primeb_false_776.
Print Assumptions piu_zz_inPn_512_776.
Print Assumptions piu_zz_primeb_false_777.
Print Assumptions piu_zz_inPn_512_777.
Print Assumptions piu_zz_primeb_false_778.
Print Assumptions piu_zz_inPn_512_778.
Print Assumptions piu_zz_primeb_false_779.
Print Assumptions piu_zz_inPn_512_779.
Print Assumptions piu_zz_primeb_false_780.
Print Assumptions piu_zz_inPn_512_780.
Print Assumptions piu_zz_primeb_false_781.
Print Assumptions piu_zz_inPn_512_781.
Print Assumptions piu_zz_primeb_false_782.
Print Assumptions piu_zz_inPn_512_782.
Print Assumptions piu_zz_primeb_false_783.
Print Assumptions piu_zz_inPn_512_783.
Print Assumptions piu_zz_primeb_false_784.
Print Assumptions piu_zz_inPn_512_784.
Print Assumptions piu_zz_primeb_false_785.
Print Assumptions piu_zz_inPn_512_785.
Print Assumptions piu_zz_primeb_false_786.
Print Assumptions piu_zz_inPn_512_786.
Print Assumptions piu_zz_inPn_512_787.
Print Assumptions piu_zz_primeb_false_788.
Print Assumptions piu_zz_inPn_512_788.
Print Assumptions piu_zz_primeb_false_789.
Print Assumptions piu_zz_inPn_512_789.
Print Assumptions piu_zz_primeb_false_790.
Print Assumptions piu_zz_inPn_512_790.
Print Assumptions piu_zz_primeb_false_791.
Print Assumptions piu_zz_inPn_512_791.
Print Assumptions piu_zz_primeb_false_792.
Print Assumptions piu_zz_inPn_512_792.
Print Assumptions piu_zz_primeb_false_793.
Print Assumptions piu_zz_inPn_512_793.
Print Assumptions piu_zz_primeb_false_794.
Print Assumptions piu_zz_inPn_512_794.
Print Assumptions piu_zz_primeb_false_795.
Print Assumptions piu_zz_inPn_512_795.
Print Assumptions piu_zz_primeb_false_796.
Print Assumptions piu_zz_inPn_512_796.
Print Assumptions piu_zz_inPn_512_797.
Print Assumptions piu_zz_primeb_false_798.
Print Assumptions piu_zz_inPn_512_798.
Print Assumptions piu_zz_primeb_false_799.
Print Assumptions piu_zz_inPn_512_799.
Print Assumptions piu_zz_primeb_false_800.
Print Assumptions piu_zz_inPn_512_800.
Print Assumptions piu_zz_primeb_false_801.
Print Assumptions piu_zz_inPn_512_801.
Print Assumptions piu_zz_primeb_false_802.
Print Assumptions piu_zz_inPn_512_802.
Print Assumptions piu_zz_primeb_false_803.
Print Assumptions piu_zz_inPn_512_803.
Print Assumptions piu_zz_primeb_false_804.
Print Assumptions piu_zz_inPn_512_804.
Print Assumptions piu_zz_primeb_false_805.
Print Assumptions piu_zz_inPn_512_805.
Print Assumptions piu_zz_primeb_false_806.
Print Assumptions piu_zz_inPn_512_806.
Print Assumptions piu_zz_primeb_false_807.
Print Assumptions piu_zz_inPn_512_807.
Print Assumptions piu_zz_primeb_false_808.
Print Assumptions piu_zz_inPn_512_808.
Print Assumptions piu_zz_inPn_512_809.
Print Assumptions piu_zz_primeb_false_810.
Print Assumptions piu_zz_inPn_512_810.
Print Assumptions piu_zz_inPn_512_811.
Print Assumptions piu_zz_primeb_false_812.
Print Assumptions piu_zz_inPn_512_812.
Print Assumptions piu_zz_primeb_false_813.
Print Assumptions piu_zz_inPn_512_813.
Print Assumptions piu_zz_primeb_false_814.
Print Assumptions piu_zz_inPn_512_814.
Print Assumptions piu_zz_primeb_false_815.
Print Assumptions piu_zz_inPn_512_815.
Print Assumptions piu_zz_primeb_false_816.
Print Assumptions piu_zz_inPn_512_816.
Print Assumptions piu_zz_primeb_false_817.
Print Assumptions piu_zz_inPn_512_817.
Print Assumptions piu_zz_primeb_false_818.
Print Assumptions piu_zz_inPn_512_818.
Print Assumptions piu_zz_primeb_false_819.
Print Assumptions piu_zz_inPn_512_819.
Print Assumptions piu_zz_primeb_false_820.
Print Assumptions piu_zz_inPn_512_820.
Print Assumptions piu_zz_inPn_512_821.
Print Assumptions piu_zz_primeb_false_822.
Print Assumptions piu_zz_inPn_512_822.
Print Assumptions piu_zz_inPn_512_823.
Print Assumptions piu_zz_primeb_false_824.
Print Assumptions piu_zz_inPn_512_824.
Print Assumptions piu_zz_primeb_false_825.
Print Assumptions piu_zz_inPn_512_825.
Print Assumptions piu_zz_primeb_false_826.
Print Assumptions piu_zz_inPn_512_826.
Print Assumptions piu_zz_inPn_512_827.
Print Assumptions piu_zz_primeb_false_828.
Print Assumptions piu_zz_inPn_512_828.
Print Assumptions piu_zz_inPn_512_829.
Print Assumptions piu_zz_primeb_false_830.
Print Assumptions piu_zz_inPn_512_830.
Print Assumptions piu_zz_primeb_false_831.
Print Assumptions piu_zz_inPn_512_831.
Print Assumptions piu_zz_primeb_false_832.
Print Assumptions piu_zz_inPn_512_832.
Print Assumptions piu_zz_primeb_false_833.
Print Assumptions piu_zz_inPn_512_833.
Print Assumptions piu_zz_primeb_false_834.
Print Assumptions piu_zz_inPn_512_834.
Print Assumptions piu_zz_primeb_false_835.
Print Assumptions piu_zz_inPn_512_835.
Print Assumptions piu_zz_primeb_false_836.
Print Assumptions piu_zz_inPn_512_836.
Print Assumptions piu_zz_primeb_false_837.
Print Assumptions piu_zz_inPn_512_837.
Print Assumptions piu_zz_primeb_false_838.
Print Assumptions piu_zz_inPn_512_838.
Print Assumptions piu_zz_inPn_512_839.
Print Assumptions piu_zz_primeb_false_840.
Print Assumptions piu_zz_inPn_512_840.
Print Assumptions piu_zz_primeb_false_841.
Print Assumptions piu_zz_inPn_512_841.
Print Assumptions piu_zz_primeb_false_842.
Print Assumptions piu_zz_inPn_512_842.
Print Assumptions piu_zz_primeb_false_843.
Print Assumptions piu_zz_inPn_512_843.
Print Assumptions piu_zz_primeb_false_844.
Print Assumptions piu_zz_inPn_512_844.
Print Assumptions piu_zz_primeb_false_845.
Print Assumptions piu_zz_inPn_512_845.
Print Assumptions piu_zz_primeb_false_846.
Print Assumptions piu_zz_inPn_512_846.
Print Assumptions piu_zz_primeb_false_847.
Print Assumptions piu_zz_inPn_512_847.
Print Assumptions piu_zz_primeb_false_848.
Print Assumptions piu_zz_inPn_512_848.
Print Assumptions piu_zz_primeb_false_849.
Print Assumptions piu_zz_inPn_512_849.
Print Assumptions piu_zz_primeb_false_850.
Print Assumptions piu_zz_inPn_512_850.
Print Assumptions piu_zz_primeb_false_851.
Print Assumptions piu_zz_inPn_512_851.
Print Assumptions piu_zz_primeb_false_852.
Print Assumptions piu_zz_inPn_512_852.
Print Assumptions piu_zz_inPn_512_853.
Print Assumptions piu_zz_primeb_false_854.
Print Assumptions piu_zz_inPn_512_854.
Print Assumptions piu_zz_primeb_false_855.
Print Assumptions piu_zz_inPn_512_855.
Print Assumptions piu_zz_primeb_false_856.
Print Assumptions piu_zz_inPn_512_856.
Print Assumptions piu_zz_inPn_512_857.
Print Assumptions piu_zz_primeb_false_858.
Print Assumptions piu_zz_inPn_512_858.
Print Assumptions piu_zz_inPn_512_859.
Print Assumptions piu_zz_primeb_false_860.
Print Assumptions piu_zz_inPn_512_860.
Print Assumptions piu_zz_primeb_false_861.
Print Assumptions piu_zz_inPn_512_861.
Print Assumptions piu_zz_primeb_false_862.
Print Assumptions piu_zz_inPn_512_862.
Print Assumptions piu_zz_inPn_512_863.
Print Assumptions piu_zz_primeb_false_864.
Print Assumptions piu_zz_inPn_512_864.
Print Assumptions piu_zz_primeb_false_865.
Print Assumptions piu_zz_inPn_512_865.
Print Assumptions piu_zz_primeb_false_866.
Print Assumptions piu_zz_inPn_512_866.
Print Assumptions piu_zz_primeb_false_867.
Print Assumptions piu_zz_inPn_512_867.
Print Assumptions piu_zz_primeb_false_868.
Print Assumptions piu_zz_inPn_512_868.
Print Assumptions piu_zz_primeb_false_869.
Print Assumptions piu_zz_inPn_512_869.
Print Assumptions piu_zz_primeb_false_870.
Print Assumptions piu_zz_inPn_512_870.
Print Assumptions piu_zz_primeb_false_871.
Print Assumptions piu_zz_inPn_512_871.
Print Assumptions piu_zz_primeb_false_872.
Print Assumptions piu_zz_inPn_512_872.
Print Assumptions piu_zz_primeb_false_873.
Print Assumptions piu_zz_inPn_512_873.
Print Assumptions piu_zz_primeb_false_874.
Print Assumptions piu_zz_inPn_512_874.
Print Assumptions piu_zz_primeb_false_875.
Print Assumptions piu_zz_inPn_512_875.
Print Assumptions piu_zz_primeb_false_876.
Print Assumptions piu_zz_inPn_512_876.
Print Assumptions piu_zz_inPn_512_877.
Print Assumptions piu_zz_primeb_false_878.
Print Assumptions piu_zz_inPn_512_878.
Print Assumptions piu_zz_primeb_false_879.
Print Assumptions piu_zz_inPn_512_879.
Print Assumptions piu_zz_primeb_false_880.
Print Assumptions piu_zz_inPn_512_880.
Print Assumptions piu_zz_inPn_512_881.
Print Assumptions piu_zz_primeb_false_882.
Print Assumptions piu_zz_inPn_512_882.
Print Assumptions piu_zz_inPn_512_883.
Print Assumptions piu_zz_primeb_false_884.
Print Assumptions piu_zz_inPn_512_884.
Print Assumptions piu_zz_primeb_false_885.
Print Assumptions piu_zz_inPn_512_885.
Print Assumptions piu_zz_primeb_false_886.
Print Assumptions piu_zz_inPn_512_886.
Print Assumptions piu_zz_inPn_512_887.
Print Assumptions piu_zz_primeb_false_888.
Print Assumptions piu_zz_inPn_512_888.
Print Assumptions piu_zz_primeb_false_889.
Print Assumptions piu_zz_inPn_512_889.
Print Assumptions piu_zz_primeb_false_890.
Print Assumptions piu_zz_inPn_512_890.
Print Assumptions piu_zz_primeb_false_891.
Print Assumptions piu_zz_inPn_512_891.
Print Assumptions piu_zz_primeb_false_892.
Print Assumptions piu_zz_inPn_512_892.
Print Assumptions piu_zz_primeb_false_893.
Print Assumptions piu_zz_inPn_512_893.
Print Assumptions piu_zz_primeb_false_894.
Print Assumptions piu_zz_inPn_512_894.
Print Assumptions piu_zz_primeb_false_895.
Print Assumptions piu_zz_inPn_512_895.
Print Assumptions piu_zz_primeb_false_896.
Print Assumptions piu_zz_inPn_512_896.
Print Assumptions piu_zz_primeb_false_897.
Print Assumptions piu_zz_inPn_512_897.
Print Assumptions piu_zz_primeb_false_898.
Print Assumptions piu_zz_inPn_512_898.
Print Assumptions piu_zz_primeb_false_899.
Print Assumptions piu_zz_inPn_512_899.
Print Assumptions piu_zz_primeb_false_900.
Print Assumptions piu_zz_inPn_512_900.
Print Assumptions piu_zz_primeb_false_901.
Print Assumptions piu_zz_inPn_512_901.
Print Assumptions piu_zz_primeb_false_902.
Print Assumptions piu_zz_inPn_512_902.
Print Assumptions piu_zz_primeb_false_903.
Print Assumptions piu_zz_inPn_512_903.
Print Assumptions piu_zz_primeb_false_904.
Print Assumptions piu_zz_inPn_512_904.
Print Assumptions piu_zz_primeb_false_905.
Print Assumptions piu_zz_inPn_512_905.
Print Assumptions piu_zz_primeb_false_906.
Print Assumptions piu_zz_inPn_512_906.
Print Assumptions piu_zz_inPn_512_907.
Print Assumptions piu_zz_primeb_false_908.
Print Assumptions piu_zz_inPn_512_908.
Print Assumptions piu_zz_primeb_false_909.
Print Assumptions piu_zz_inPn_512_909.
Print Assumptions piu_zz_primeb_false_910.
Print Assumptions piu_zz_inPn_512_910.
Print Assumptions piu_zz_inPn_512_911.
Print Assumptions piu_zz_primeb_false_912.
Print Assumptions piu_zz_inPn_512_912.
Print Assumptions piu_zz_primeb_false_913.
Print Assumptions piu_zz_inPn_512_913.
Print Assumptions piu_zz_primeb_false_914.
Print Assumptions piu_zz_inPn_512_914.
Print Assumptions piu_zz_primeb_false_915.
Print Assumptions piu_zz_inPn_512_915.
Print Assumptions piu_zz_primeb_false_916.
Print Assumptions piu_zz_inPn_512_916.
Print Assumptions piu_zz_primeb_false_917.
Print Assumptions piu_zz_inPn_512_917.
Print Assumptions piu_zz_primeb_false_918.
Print Assumptions piu_zz_inPn_512_918.
Print Assumptions piu_zz_inPn_512_919.
Print Assumptions piu_zz_primeb_false_920.
Print Assumptions piu_zz_inPn_512_920.
Print Assumptions piu_zz_primeb_false_921.
Print Assumptions piu_zz_inPn_512_921.
Print Assumptions piu_zz_primeb_false_922.
Print Assumptions piu_zz_inPn_512_922.
Print Assumptions piu_zz_primeb_false_923.
Print Assumptions piu_zz_inPn_512_923.
Print Assumptions piu_zz_primeb_false_924.
Print Assumptions piu_zz_inPn_512_924.
Print Assumptions piu_zz_primeb_false_925.
Print Assumptions piu_zz_inPn_512_925.
Print Assumptions piu_zz_primeb_false_926.
Print Assumptions piu_zz_inPn_512_926.
Print Assumptions piu_zz_primeb_false_927.
Print Assumptions piu_zz_inPn_512_927.
Print Assumptions piu_zz_primeb_false_928.
Print Assumptions piu_zz_inPn_512_928.
Print Assumptions piu_zz_inPn_512_929.
Print Assumptions piu_zz_primeb_false_930.
Print Assumptions piu_zz_inPn_512_930.
Print Assumptions piu_zz_primeb_false_931.
Print Assumptions piu_zz_inPn_512_931.
Print Assumptions piu_zz_primeb_false_932.
Print Assumptions piu_zz_inPn_512_932.
Print Assumptions piu_zz_primeb_false_933.
Print Assumptions piu_zz_inPn_512_933.
Print Assumptions piu_zz_primeb_false_934.
Print Assumptions piu_zz_inPn_512_934.
Print Assumptions piu_zz_primeb_false_935.
Print Assumptions piu_zz_inPn_512_935.
Print Assumptions piu_zz_primeb_false_936.
Print Assumptions piu_zz_inPn_512_936.
Print Assumptions piu_zz_inPn_512_937.
Print Assumptions piu_zz_primeb_false_938.
Print Assumptions piu_zz_inPn_512_938.
Print Assumptions piu_zz_primeb_false_939.
Print Assumptions piu_zz_inPn_512_939.
Print Assumptions piu_zz_primeb_false_940.
Print Assumptions piu_zz_inPn_512_940.
Print Assumptions piu_zz_inPn_512_941.
Print Assumptions piu_zz_primeb_false_942.
Print Assumptions piu_zz_inPn_512_942.
Print Assumptions piu_zz_primeb_false_943.
Print Assumptions piu_zz_inPn_512_943.
Print Assumptions piu_zz_primeb_false_944.
Print Assumptions piu_zz_inPn_512_944.
Print Assumptions piu_zz_primeb_false_945.
Print Assumptions piu_zz_inPn_512_945.
Print Assumptions piu_zz_primeb_false_946.
Print Assumptions piu_zz_inPn_512_946.
Print Assumptions piu_zz_inPn_512_947.
Print Assumptions piu_zz_primeb_false_948.
Print Assumptions piu_zz_inPn_512_948.
Print Assumptions piu_zz_primeb_false_949.
Print Assumptions piu_zz_inPn_512_949.
Print Assumptions piu_zz_primeb_false_950.
Print Assumptions piu_zz_inPn_512_950.
Print Assumptions piu_zz_primeb_false_951.
Print Assumptions piu_zz_inPn_512_951.
Print Assumptions piu_zz_primeb_false_952.
Print Assumptions piu_zz_inPn_512_952.
Print Assumptions piu_zz_inPn_512_953.
Print Assumptions piu_zz_primeb_false_954.
Print Assumptions piu_zz_inPn_512_954.
Print Assumptions piu_zz_primeb_false_955.
Print Assumptions piu_zz_inPn_512_955.
Print Assumptions piu_zz_primeb_false_956.
Print Assumptions piu_zz_inPn_512_956.
Print Assumptions piu_zz_primeb_false_957.
Print Assumptions piu_zz_inPn_512_957.
Print Assumptions piu_zz_primeb_false_958.
Print Assumptions piu_zz_inPn_512_958.
Print Assumptions piu_zz_primeb_false_959.
Print Assumptions piu_zz_inPn_512_959.
Print Assumptions piu_zz_primeb_false_960.
Print Assumptions piu_zz_inPn_512_960.
Print Assumptions piu_zz_primeb_false_961.
Print Assumptions piu_zz_inPn_512_961.
Print Assumptions piu_zz_primeb_false_962.
Print Assumptions piu_zz_inPn_512_962.
Print Assumptions piu_zz_primeb_false_963.
Print Assumptions piu_zz_inPn_512_963.
Print Assumptions piu_zz_primeb_false_964.
Print Assumptions piu_zz_inPn_512_964.
Print Assumptions piu_zz_primeb_false_965.
Print Assumptions piu_zz_inPn_512_965.
Print Assumptions piu_zz_primeb_false_966.
Print Assumptions piu_zz_inPn_512_966.
Print Assumptions piu_zz_inPn_512_967.
Print Assumptions piu_zz_primeb_false_968.
Print Assumptions piu_zz_inPn_512_968.
Print Assumptions piu_zz_primeb_false_969.
Print Assumptions piu_zz_inPn_512_969.
Print Assumptions piu_zz_primeb_false_970.
Print Assumptions piu_zz_inPn_512_970.
Print Assumptions piu_zz_inPn_512_971.
Print Assumptions piu_zz_primeb_false_972.
Print Assumptions piu_zz_inPn_512_972.
Print Assumptions piu_zz_primeb_false_973.
Print Assumptions piu_zz_inPn_512_973.
Print Assumptions piu_zz_primeb_false_974.
Print Assumptions piu_zz_inPn_512_974.
Print Assumptions piu_zz_primeb_false_975.
Print Assumptions piu_zz_inPn_512_975.
Print Assumptions piu_zz_primeb_false_976.
Print Assumptions piu_zz_inPn_512_976.
Print Assumptions piu_zz_inPn_512_977.
Print Assumptions piu_zz_primeb_false_978.
Print Assumptions piu_zz_inPn_512_978.
Print Assumptions piu_zz_primeb_false_979.
Print Assumptions piu_zz_inPn_512_979.
Print Assumptions piu_zz_primeb_false_980.
Print Assumptions piu_zz_inPn_512_980.
Print Assumptions piu_zz_primeb_false_981.
Print Assumptions piu_zz_inPn_512_981.
Print Assumptions piu_zz_primeb_false_982.
Print Assumptions piu_zz_inPn_512_982.
Print Assumptions piu_zz_inPn_512_983.
Print Assumptions piu_zz_primeb_false_984.
Print Assumptions piu_zz_inPn_512_984.
Print Assumptions piu_zz_primeb_false_985.
Print Assumptions piu_zz_inPn_512_985.
Print Assumptions piu_zz_primeb_false_986.
Print Assumptions piu_zz_inPn_512_986.
Print Assumptions piu_zz_primeb_false_987.
Print Assumptions piu_zz_inPn_512_987.
Print Assumptions piu_zz_primeb_false_988.
Print Assumptions piu_zz_inPn_512_988.
Print Assumptions piu_zz_primeb_false_989.
Print Assumptions piu_zz_inPn_512_989.
Print Assumptions piu_zz_primeb_false_990.
Print Assumptions piu_zz_inPn_512_990.
Print Assumptions piu_zz_inPn_512_991.
Print Assumptions piu_zz_primeb_false_992.
Print Assumptions piu_zz_inPn_512_992.
Print Assumptions piu_zz_primeb_false_993.
Print Assumptions piu_zz_inPn_512_993.
Print Assumptions piu_zz_primeb_false_994.
Print Assumptions piu_zz_inPn_512_994.
Print Assumptions piu_zz_primeb_false_995.
Print Assumptions piu_zz_inPn_512_995.
Print Assumptions piu_zz_primeb_false_996.
Print Assumptions piu_zz_inPn_512_996.
Print Assumptions piu_zz_inPn_512_997.
Print Assumptions piu_zz_primeb_false_998.
Print Assumptions piu_zz_inPn_512_998.
Print Assumptions piu_zz_primeb_false_999.
Print Assumptions piu_zz_inPn_512_999.
Print Assumptions piu_zz_primeb_false_1000.
Print Assumptions piu_zz_inPn_512_1000.
Print Assumptions piu_zz_primeb_false_1001.
Print Assumptions piu_zz_inPn_512_1001.
Print Assumptions piu_zz_primeb_false_1002.
Print Assumptions piu_zz_inPn_512_1002.
Print Assumptions piu_zz_primeb_false_1003.
Print Assumptions piu_zz_inPn_512_1003.
Print Assumptions piu_zz_primeb_false_1004.
Print Assumptions piu_zz_inPn_512_1004.
Print Assumptions piu_zz_primeb_false_1005.
Print Assumptions piu_zz_inPn_512_1005.
Print Assumptions piu_zz_primeb_false_1006.
Print Assumptions piu_zz_inPn_512_1006.
Print Assumptions piu_zz_primeb_false_1007.
Print Assumptions piu_zz_inPn_512_1007.
Print Assumptions piu_zz_primeb_false_1008.
Print Assumptions piu_zz_inPn_512_1008.
Print Assumptions piu_zz_inPn_512_1009.
Print Assumptions piu_zz_primeb_false_1010.
Print Assumptions piu_zz_inPn_512_1010.
Print Assumptions piu_zz_primeb_false_1011.
Print Assumptions piu_zz_inPn_512_1011.
Print Assumptions piu_zz_primeb_false_1012.
Print Assumptions piu_zz_inPn_512_1012.
Print Assumptions piu_zz_inPn_512_1013.
Print Assumptions piu_zz_primeb_false_1014.
Print Assumptions piu_zz_inPn_512_1014.
Print Assumptions piu_zz_primeb_false_1015.
Print Assumptions piu_zz_inPn_512_1015.
Print Assumptions piu_zz_primeb_false_1016.
Print Assumptions piu_zz_inPn_512_1016.
Print Assumptions piu_zz_primeb_false_1017.
Print Assumptions piu_zz_inPn_512_1017.
Print Assumptions piu_zz_primeb_false_1018.
Print Assumptions piu_zz_inPn_512_1018.
Print Assumptions piu_zz_inPn_512_1019.
Print Assumptions piu_zz_primeb_false_1020.
Print Assumptions piu_zz_inPn_512_1020.
Print Assumptions piu_zz_inPn_512_1021.
Print Assumptions piu_zz_primeb_false_1022.
Print Assumptions piu_zz_inPn_512_1022.
Print Assumptions piu_zz_primeb_false_1023.
Print Assumptions piu_zz_inPn_512_1023.
Print Assumptions piu_zz_primeb_false_1024.
Print Assumptions piu_zz_inPn_512_1024.
