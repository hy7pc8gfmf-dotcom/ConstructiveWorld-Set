(* ========================================================================= *)
(* Module   : piu_zz_tau_enclosure_bank2                                     *)
(* Mission.  Pointwise evaluation table of zz_in_Pn 1024 k for k in          *)
(*            513..1024 (piu_zz_inPn_1024_513 through piu_zz_inPn_1024_1024) *)
(*            and trial-division primality refutations piu_zz_primeb_false_k *)
(*            for composites in 615..682, supporting the zz_Phi chain.       *)
(* Dependencies. piu_zz_tau_enclosure_bank1 (re-exported);                   *)
(*            piu_zz_poincare_engine; piu_zz_padic_clearing (Bid, BidRefl,   *)
(*            Bid_elim, zz_in_Pn, zz_primeb); Stdlib QArith, ZArith, Arith,  *)
(*            PArith, Lia, List.                                             *)
(* References. Zeilberger-Zudilin arXiv:1912.06345 (discrete prime window    *)
(*            P_n for the pi irrationality measure); piu_zz_tau_enclosure    *)
(*            second pointwise bank.                                         *)
(* Constructivity. Purely constructive, zero axioms, zero hypotheses, zero   *)
(*            Prop leakage. Every named statement is carried in Set via Bid  *)
(*            over bool and closes by binary-indexed window refutation or    *)
(*            closed arithmetic reduction; all theorems end Defined.         *)
(* Build.    coqc -native-compiler no -q -Q . ""                             *)
(*            piu_zz_tau_enclosure_bank2.v                                   *)
(* ========================================================================= *)
Require Export piu_zz_tau_enclosure_bank1.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* ========================================================================= *)
(* Section 0. Shared Set-carried binary-indexed refutation helpers for       *)
(*            n = 1024 window bounds and composite propagation.              *)
(* ========================================================================= *)

Lemma piu_zz_inPn_1024_low_window : forall p : positive,
  Bid bool (Nat.ltb (3 * (1024 mod Pos.to_nat p)) (2 * Pos.to_nat p)) false ->
  Bid bool (zz_in_Pn 1024 (Pos.to_nat p)) false.
Proof.
  intros p H.
  assert (Heq : zz_in_Pn 1024 (Pos.to_nat p) = false).
  { apply Bid_elim in H. unfold zz_in_Pn. rewrite H.
    repeat (rewrite andb_false_l || rewrite andb_false_r). reflexivity. }
  exact (match Heq in (_ = z) return Bid bool (zz_in_Pn 1024 (Pos.to_nat p)) z with
         | eq_refl => BidRefl bool (zz_in_Pn 1024 (Pos.to_nat p))
         end).
Defined.

Lemma piu_zz_inPn_1024_high_window : forall p : positive,
  Bid bool (Nat.leb (Pos.to_nat p) (2 * (1024 mod Pos.to_nat p))) false ->
  Bid bool (zz_in_Pn 1024 (Pos.to_nat p)) false.
Proof.
  intros p H.
  assert (Heq : zz_in_Pn 1024 (Pos.to_nat p) = false).
  { apply Bid_elim in H. unfold zz_in_Pn. rewrite H.
    repeat (rewrite andb_false_l || rewrite andb_false_r). reflexivity. }
  exact (match Heq in (_ = z) return Bid bool (zz_in_Pn 1024 (Pos.to_nat p)) z with
         | eq_refl => BidRefl bool (zz_in_Pn 1024 (Pos.to_nat p))
         end).
Defined.

Lemma piu_zz_inPn_1024_of_primeb_false : forall p : positive,
  Bid bool (zz_primeb (Pos.to_nat p)) false ->
  Bid bool (zz_in_Pn 1024 (Pos.to_nat p)) false.
Proof.
  intros p H.
  assert (Heq : zz_in_Pn 1024 (Pos.to_nat p) = false).
  { apply Bid_elim in H. unfold zz_in_Pn. rewrite H. reflexivity. }
  exact (match Heq in (_ = z) return Bid bool (zz_in_Pn 1024 (Pos.to_nat p)) z with
         | eq_refl => BidRefl bool (zz_in_Pn 1024 (Pos.to_nat p))
         end).
Defined.

(* ========================================================================= *)
(* Section 1. Pointwise zz_in_Pn 1024 k table for k = 513..1024.             *)
(* ========================================================================= *)

Lemma piu_zz_inPn_1024_513 : Bid bool (zz_in_Pn 1024 513) false.
Proof. apply (piu_zz_inPn_1024_low_window 513%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_514 : Bid bool (zz_in_Pn 1024 514) false.
Proof. apply (piu_zz_inPn_1024_low_window 514%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_515 : Bid bool (zz_in_Pn 1024 515) false.
Proof. apply (piu_zz_inPn_1024_low_window 515%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_516 : Bid bool (zz_in_Pn 1024 516) false.
Proof. apply (piu_zz_inPn_1024_low_window 516%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_517 : Bid bool (zz_in_Pn 1024 517) false.
Proof. apply (piu_zz_inPn_1024_low_window 517%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_518 : Bid bool (zz_in_Pn 1024 518) false.
Proof. apply (piu_zz_inPn_1024_low_window 518%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_519 : Bid bool (zz_in_Pn 1024 519) false.
Proof. apply (piu_zz_inPn_1024_low_window 519%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_520 : Bid bool (zz_in_Pn 1024 520) false.
Proof. apply (piu_zz_inPn_1024_low_window 520%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_521 : Bid bool (zz_in_Pn 1024 521) false.
Proof. apply (piu_zz_inPn_1024_low_window 521%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_522 : Bid bool (zz_in_Pn 1024 522) false.
Proof. apply (piu_zz_inPn_1024_low_window 522%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_523 : Bid bool (zz_in_Pn 1024 523) false.
Proof. apply (piu_zz_inPn_1024_low_window 523%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_524 : Bid bool (zz_in_Pn 1024 524) false.
Proof. apply (piu_zz_inPn_1024_low_window 524%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_525 : Bid bool (zz_in_Pn 1024 525) false.
Proof. apply (piu_zz_inPn_1024_low_window 525%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_526 : Bid bool (zz_in_Pn 1024 526) false.
Proof. apply (piu_zz_inPn_1024_low_window 526%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_527 : Bid bool (zz_in_Pn 1024 527) false.
Proof. apply (piu_zz_inPn_1024_low_window 527%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_528 : Bid bool (zz_in_Pn 1024 528) false.
Proof. apply (piu_zz_inPn_1024_low_window 528%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_529 : Bid bool (zz_in_Pn 1024 529) false.
Proof. apply (piu_zz_inPn_1024_low_window 529%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_530 : Bid bool (zz_in_Pn 1024 530) false.
Proof. apply (piu_zz_inPn_1024_low_window 530%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_531 : Bid bool (zz_in_Pn 1024 531) false.
Proof. apply (piu_zz_inPn_1024_low_window 531%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_532 : Bid bool (zz_in_Pn 1024 532) false.
Proof. apply (piu_zz_inPn_1024_low_window 532%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_533 : Bid bool (zz_in_Pn 1024 533) false.
Proof. apply (piu_zz_inPn_1024_low_window 533%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_534 : Bid bool (zz_in_Pn 1024 534) false.
Proof. apply (piu_zz_inPn_1024_low_window 534%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_535 : Bid bool (zz_in_Pn 1024 535) false.
Proof. apply (piu_zz_inPn_1024_low_window 535%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_536 : Bid bool (zz_in_Pn 1024 536) false.
Proof. apply (piu_zz_inPn_1024_low_window 536%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_537 : Bid bool (zz_in_Pn 1024 537) false.
Proof. apply (piu_zz_inPn_1024_low_window 537%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_538 : Bid bool (zz_in_Pn 1024 538) false.
Proof. apply (piu_zz_inPn_1024_low_window 538%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_539 : Bid bool (zz_in_Pn 1024 539) false.
Proof. apply (piu_zz_inPn_1024_low_window 539%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_540 : Bid bool (zz_in_Pn 1024 540) false.
Proof. apply (piu_zz_inPn_1024_low_window 540%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_541 : Bid bool (zz_in_Pn 1024 541) false.
Proof. apply (piu_zz_inPn_1024_low_window 541%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_542 : Bid bool (zz_in_Pn 1024 542) false.
Proof. apply (piu_zz_inPn_1024_low_window 542%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_543 : Bid bool (zz_in_Pn 1024 543) false.
Proof. apply (piu_zz_inPn_1024_low_window 543%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_544 : Bid bool (zz_in_Pn 1024 544) false.
Proof. apply (piu_zz_inPn_1024_low_window 544%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_545 : Bid bool (zz_in_Pn 1024 545) false.
Proof. apply (piu_zz_inPn_1024_low_window 545%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_546 : Bid bool (zz_in_Pn 1024 546) false.
Proof. apply (piu_zz_inPn_1024_low_window 546%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_547 : Bid bool (zz_in_Pn 1024 547) false.
Proof. apply (piu_zz_inPn_1024_low_window 547%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_548 : Bid bool (zz_in_Pn 1024 548) false.
Proof. apply (piu_zz_inPn_1024_low_window 548%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_549 : Bid bool (zz_in_Pn 1024 549) false.
Proof. apply (piu_zz_inPn_1024_low_window 549%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_550 : Bid bool (zz_in_Pn 1024 550) false.
Proof. apply (piu_zz_inPn_1024_low_window 550%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_551 : Bid bool (zz_in_Pn 1024 551) false.
Proof. apply (piu_zz_inPn_1024_low_window 551%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_552 : Bid bool (zz_in_Pn 1024 552) false.
Proof. apply (piu_zz_inPn_1024_low_window 552%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_553 : Bid bool (zz_in_Pn 1024 553) false.
Proof. apply (piu_zz_inPn_1024_low_window 553%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_554 : Bid bool (zz_in_Pn 1024 554) false.
Proof. apply (piu_zz_inPn_1024_low_window 554%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_555 : Bid bool (zz_in_Pn 1024 555) false.
Proof. apply (piu_zz_inPn_1024_low_window 555%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_556 : Bid bool (zz_in_Pn 1024 556) false.
Proof. apply (piu_zz_inPn_1024_low_window 556%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_557 : Bid bool (zz_in_Pn 1024 557) false.
Proof. apply (piu_zz_inPn_1024_low_window 557%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_558 : Bid bool (zz_in_Pn 1024 558) false.
Proof. apply (piu_zz_inPn_1024_low_window 558%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_559 : Bid bool (zz_in_Pn 1024 559) false.
Proof. apply (piu_zz_inPn_1024_low_window 559%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_560 : Bid bool (zz_in_Pn 1024 560) false.
Proof. apply (piu_zz_inPn_1024_low_window 560%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_561 : Bid bool (zz_in_Pn 1024 561) false.
Proof. apply (piu_zz_inPn_1024_low_window 561%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_562 : Bid bool (zz_in_Pn 1024 562) false.
Proof. apply (piu_zz_inPn_1024_low_window 562%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_563 : Bid bool (zz_in_Pn 1024 563) false.
Proof. apply (piu_zz_inPn_1024_low_window 563%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_564 : Bid bool (zz_in_Pn 1024 564) false.
Proof. apply (piu_zz_inPn_1024_low_window 564%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_565 : Bid bool (zz_in_Pn 1024 565) false.
Proof. apply (piu_zz_inPn_1024_low_window 565%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_566 : Bid bool (zz_in_Pn 1024 566) false.
Proof. apply (piu_zz_inPn_1024_low_window 566%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_567 : Bid bool (zz_in_Pn 1024 567) false.
Proof. apply (piu_zz_inPn_1024_low_window 567%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_568 : Bid bool (zz_in_Pn 1024 568) false.
Proof. apply (piu_zz_inPn_1024_low_window 568%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_569 : Bid bool (zz_in_Pn 1024 569) false.
Proof. apply (piu_zz_inPn_1024_low_window 569%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_570 : Bid bool (zz_in_Pn 1024 570) false.
Proof. apply (piu_zz_inPn_1024_low_window 570%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_571 : Bid bool (zz_in_Pn 1024 571) false.
Proof. apply (piu_zz_inPn_1024_low_window 571%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_572 : Bid bool (zz_in_Pn 1024 572) false.
Proof. apply (piu_zz_inPn_1024_low_window 572%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_573 : Bid bool (zz_in_Pn 1024 573) false.
Proof. apply (piu_zz_inPn_1024_low_window 573%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_574 : Bid bool (zz_in_Pn 1024 574) false.
Proof. apply (piu_zz_inPn_1024_low_window 574%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_575 : Bid bool (zz_in_Pn 1024 575) false.
Proof. apply (piu_zz_inPn_1024_low_window 575%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_576 : Bid bool (zz_in_Pn 1024 576) false.
Proof. apply (piu_zz_inPn_1024_low_window 576%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_577 : Bid bool (zz_in_Pn 1024 577) false.
Proof. apply (piu_zz_inPn_1024_low_window 577%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_578 : Bid bool (zz_in_Pn 1024 578) false.
Proof. apply (piu_zz_inPn_1024_low_window 578%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_579 : Bid bool (zz_in_Pn 1024 579) false.
Proof. apply (piu_zz_inPn_1024_low_window 579%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_580 : Bid bool (zz_in_Pn 1024 580) false.
Proof. apply (piu_zz_inPn_1024_low_window 580%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_581 : Bid bool (zz_in_Pn 1024 581) false.
Proof. apply (piu_zz_inPn_1024_low_window 581%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_582 : Bid bool (zz_in_Pn 1024 582) false.
Proof. apply (piu_zz_inPn_1024_low_window 582%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_583 : Bid bool (zz_in_Pn 1024 583) false.
Proof. apply (piu_zz_inPn_1024_low_window 583%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_584 : Bid bool (zz_in_Pn 1024 584) false.
Proof. apply (piu_zz_inPn_1024_low_window 584%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_585 : Bid bool (zz_in_Pn 1024 585) false.
Proof. apply (piu_zz_inPn_1024_low_window 585%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_586 : Bid bool (zz_in_Pn 1024 586) false.
Proof. apply (piu_zz_inPn_1024_low_window 586%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_587 : Bid bool (zz_in_Pn 1024 587) false.
Proof. apply (piu_zz_inPn_1024_low_window 587%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_588 : Bid bool (zz_in_Pn 1024 588) false.
Proof. apply (piu_zz_inPn_1024_low_window 588%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_589 : Bid bool (zz_in_Pn 1024 589) false.
Proof. apply (piu_zz_inPn_1024_low_window 589%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_590 : Bid bool (zz_in_Pn 1024 590) false.
Proof. apply (piu_zz_inPn_1024_low_window 590%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_591 : Bid bool (zz_in_Pn 1024 591) false.
Proof. apply (piu_zz_inPn_1024_low_window 591%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_592 : Bid bool (zz_in_Pn 1024 592) false.
Proof. apply (piu_zz_inPn_1024_low_window 592%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_593 : Bid bool (zz_in_Pn 1024 593) false.
Proof. apply (piu_zz_inPn_1024_low_window 593%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_594 : Bid bool (zz_in_Pn 1024 594) false.
Proof. apply (piu_zz_inPn_1024_low_window 594%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_595 : Bid bool (zz_in_Pn 1024 595) false.
Proof. apply (piu_zz_inPn_1024_low_window 595%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_596 : Bid bool (zz_in_Pn 1024 596) false.
Proof. apply (piu_zz_inPn_1024_low_window 596%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_597 : Bid bool (zz_in_Pn 1024 597) false.
Proof. apply (piu_zz_inPn_1024_low_window 597%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_598 : Bid bool (zz_in_Pn 1024 598) false.
Proof. apply (piu_zz_inPn_1024_low_window 598%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_599 : Bid bool (zz_in_Pn 1024 599) false.
Proof. apply (piu_zz_inPn_1024_low_window 599%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_600 : Bid bool (zz_in_Pn 1024 600) false.
Proof. apply (piu_zz_inPn_1024_low_window 600%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_601 : Bid bool (zz_in_Pn 1024 601) false.
Proof. apply (piu_zz_inPn_1024_low_window 601%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_602 : Bid bool (zz_in_Pn 1024 602) false.
Proof. apply (piu_zz_inPn_1024_low_window 602%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_603 : Bid bool (zz_in_Pn 1024 603) false.
Proof. apply (piu_zz_inPn_1024_low_window 603%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_604 : Bid bool (zz_in_Pn 1024 604) false.
Proof. apply (piu_zz_inPn_1024_low_window 604%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_605 : Bid bool (zz_in_Pn 1024 605) false.
Proof. apply (piu_zz_inPn_1024_low_window 605%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_606 : Bid bool (zz_in_Pn 1024 606) false.
Proof. apply (piu_zz_inPn_1024_low_window 606%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_607 : Bid bool (zz_in_Pn 1024 607) false.
Proof. apply (piu_zz_inPn_1024_low_window 607%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_608 : Bid bool (zz_in_Pn 1024 608) false.
Proof. apply (piu_zz_inPn_1024_low_window 608%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_609 : Bid bool (zz_in_Pn 1024 609) false.
Proof. apply (piu_zz_inPn_1024_low_window 609%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_610 : Bid bool (zz_in_Pn 1024 610) false.
Proof. apply (piu_zz_inPn_1024_low_window 610%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_611 : Bid bool (zz_in_Pn 1024 611) false.
Proof. apply (piu_zz_inPn_1024_low_window 611%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_612 : Bid bool (zz_in_Pn 1024 612) false.
Proof. apply (piu_zz_inPn_1024_low_window 612%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_613 : Bid bool (zz_in_Pn 1024 613) false.
Proof. apply (piu_zz_inPn_1024_low_window 613%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_614 : Bid bool (zz_in_Pn 1024 614) false.
Proof. apply (piu_zz_inPn_1024_low_window 614%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_primeb_false_615 : Bid bool (zz_primeb 615) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_615 : Bid bool (zz_in_Pn 1024 615) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 615%positive piu_zz_primeb_false_615). Defined.

Lemma piu_zz_primeb_false_616 : Bid bool (zz_primeb 616) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_616 : Bid bool (zz_in_Pn 1024 616) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 616%positive piu_zz_primeb_false_616). Defined.

Lemma piu_zz_inPn_1024_617 : Bid bool (zz_in_Pn 1024 617) true.
Proof. vm_compute. exact (BidRefl bool true). Defined.

Lemma piu_zz_primeb_false_618 : Bid bool (zz_primeb 618) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_618 : Bid bool (zz_in_Pn 1024 618) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 618%positive piu_zz_primeb_false_618). Defined.

Lemma piu_zz_inPn_1024_619 : Bid bool (zz_in_Pn 1024 619) true.
Proof. vm_compute. exact (BidRefl bool true). Defined.

Lemma piu_zz_primeb_false_620 : Bid bool (zz_primeb 620) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_620 : Bid bool (zz_in_Pn 1024 620) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 620%positive piu_zz_primeb_false_620). Defined.

Lemma piu_zz_primeb_false_621 : Bid bool (zz_primeb 621) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_621 : Bid bool (zz_in_Pn 1024 621) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 621%positive piu_zz_primeb_false_621). Defined.

Lemma piu_zz_primeb_false_622 : Bid bool (zz_primeb 622) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_622 : Bid bool (zz_in_Pn 1024 622) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 622%positive piu_zz_primeb_false_622). Defined.

Lemma piu_zz_primeb_false_623 : Bid bool (zz_primeb 623) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_623 : Bid bool (zz_in_Pn 1024 623) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 623%positive piu_zz_primeb_false_623). Defined.

Lemma piu_zz_primeb_false_624 : Bid bool (zz_primeb 624) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_624 : Bid bool (zz_in_Pn 1024 624) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 624%positive piu_zz_primeb_false_624). Defined.

Lemma piu_zz_primeb_false_625 : Bid bool (zz_primeb 625) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_625 : Bid bool (zz_in_Pn 1024 625) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 625%positive piu_zz_primeb_false_625). Defined.

Lemma piu_zz_primeb_false_626 : Bid bool (zz_primeb 626) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_626 : Bid bool (zz_in_Pn 1024 626) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 626%positive piu_zz_primeb_false_626). Defined.

Lemma piu_zz_primeb_false_627 : Bid bool (zz_primeb 627) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_627 : Bid bool (zz_in_Pn 1024 627) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 627%positive piu_zz_primeb_false_627). Defined.

Lemma piu_zz_primeb_false_628 : Bid bool (zz_primeb 628) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_628 : Bid bool (zz_in_Pn 1024 628) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 628%positive piu_zz_primeb_false_628). Defined.

Lemma piu_zz_primeb_false_629 : Bid bool (zz_primeb 629) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_629 : Bid bool (zz_in_Pn 1024 629) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 629%positive piu_zz_primeb_false_629). Defined.

Lemma piu_zz_primeb_false_630 : Bid bool (zz_primeb 630) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_630 : Bid bool (zz_in_Pn 1024 630) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 630%positive piu_zz_primeb_false_630). Defined.

Lemma piu_zz_inPn_1024_631 : Bid bool (zz_in_Pn 1024 631) true.
Proof. vm_compute. exact (BidRefl bool true). Defined.

Lemma piu_zz_primeb_false_632 : Bid bool (zz_primeb 632) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_632 : Bid bool (zz_in_Pn 1024 632) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 632%positive piu_zz_primeb_false_632). Defined.

Lemma piu_zz_primeb_false_633 : Bid bool (zz_primeb 633) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_633 : Bid bool (zz_in_Pn 1024 633) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 633%positive piu_zz_primeb_false_633). Defined.

Lemma piu_zz_primeb_false_634 : Bid bool (zz_primeb 634) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_634 : Bid bool (zz_in_Pn 1024 634) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 634%positive piu_zz_primeb_false_634). Defined.

Lemma piu_zz_primeb_false_635 : Bid bool (zz_primeb 635) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_635 : Bid bool (zz_in_Pn 1024 635) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 635%positive piu_zz_primeb_false_635). Defined.

Lemma piu_zz_primeb_false_636 : Bid bool (zz_primeb 636) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_636 : Bid bool (zz_in_Pn 1024 636) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 636%positive piu_zz_primeb_false_636). Defined.

Lemma piu_zz_primeb_false_637 : Bid bool (zz_primeb 637) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_637 : Bid bool (zz_in_Pn 1024 637) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 637%positive piu_zz_primeb_false_637). Defined.

Lemma piu_zz_primeb_false_638 : Bid bool (zz_primeb 638) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_638 : Bid bool (zz_in_Pn 1024 638) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 638%positive piu_zz_primeb_false_638). Defined.

Lemma piu_zz_primeb_false_639 : Bid bool (zz_primeb 639) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_639 : Bid bool (zz_in_Pn 1024 639) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 639%positive piu_zz_primeb_false_639). Defined.

Lemma piu_zz_primeb_false_640 : Bid bool (zz_primeb 640) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_640 : Bid bool (zz_in_Pn 1024 640) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 640%positive piu_zz_primeb_false_640). Defined.

Lemma piu_zz_inPn_1024_641 : Bid bool (zz_in_Pn 1024 641) true.
Proof. vm_compute. exact (BidRefl bool true). Defined.

Lemma piu_zz_primeb_false_642 : Bid bool (zz_primeb 642) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_642 : Bid bool (zz_in_Pn 1024 642) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 642%positive piu_zz_primeb_false_642). Defined.

Lemma piu_zz_inPn_1024_643 : Bid bool (zz_in_Pn 1024 643) true.
Proof. vm_compute. exact (BidRefl bool true). Defined.

Lemma piu_zz_primeb_false_644 : Bid bool (zz_primeb 644) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_644 : Bid bool (zz_in_Pn 1024 644) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 644%positive piu_zz_primeb_false_644). Defined.

Lemma piu_zz_primeb_false_645 : Bid bool (zz_primeb 645) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_645 : Bid bool (zz_in_Pn 1024 645) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 645%positive piu_zz_primeb_false_645). Defined.

Lemma piu_zz_primeb_false_646 : Bid bool (zz_primeb 646) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_646 : Bid bool (zz_in_Pn 1024 646) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 646%positive piu_zz_primeb_false_646). Defined.

Lemma piu_zz_inPn_1024_647 : Bid bool (zz_in_Pn 1024 647) true.
Proof. vm_compute. exact (BidRefl bool true). Defined.

Lemma piu_zz_primeb_false_648 : Bid bool (zz_primeb 648) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_648 : Bid bool (zz_in_Pn 1024 648) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 648%positive piu_zz_primeb_false_648). Defined.

Lemma piu_zz_primeb_false_649 : Bid bool (zz_primeb 649) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_649 : Bid bool (zz_in_Pn 1024 649) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 649%positive piu_zz_primeb_false_649). Defined.

Lemma piu_zz_primeb_false_650 : Bid bool (zz_primeb 650) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_650 : Bid bool (zz_in_Pn 1024 650) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 650%positive piu_zz_primeb_false_650). Defined.

Lemma piu_zz_primeb_false_651 : Bid bool (zz_primeb 651) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_651 : Bid bool (zz_in_Pn 1024 651) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 651%positive piu_zz_primeb_false_651). Defined.

Lemma piu_zz_primeb_false_652 : Bid bool (zz_primeb 652) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_652 : Bid bool (zz_in_Pn 1024 652) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 652%positive piu_zz_primeb_false_652). Defined.

Lemma piu_zz_inPn_1024_653 : Bid bool (zz_in_Pn 1024 653) true.
Proof. vm_compute. exact (BidRefl bool true). Defined.

Lemma piu_zz_primeb_false_654 : Bid bool (zz_primeb 654) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_654 : Bid bool (zz_in_Pn 1024 654) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 654%positive piu_zz_primeb_false_654). Defined.

Lemma piu_zz_primeb_false_655 : Bid bool (zz_primeb 655) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_655 : Bid bool (zz_in_Pn 1024 655) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 655%positive piu_zz_primeb_false_655). Defined.

Lemma piu_zz_primeb_false_656 : Bid bool (zz_primeb 656) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_656 : Bid bool (zz_in_Pn 1024 656) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 656%positive piu_zz_primeb_false_656). Defined.

Lemma piu_zz_primeb_false_657 : Bid bool (zz_primeb 657) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_657 : Bid bool (zz_in_Pn 1024 657) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 657%positive piu_zz_primeb_false_657). Defined.

Lemma piu_zz_primeb_false_658 : Bid bool (zz_primeb 658) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_658 : Bid bool (zz_in_Pn 1024 658) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 658%positive piu_zz_primeb_false_658). Defined.

Lemma piu_zz_inPn_1024_659 : Bid bool (zz_in_Pn 1024 659) true.
Proof. vm_compute. exact (BidRefl bool true). Defined.

Lemma piu_zz_primeb_false_660 : Bid bool (zz_primeb 660) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_660 : Bid bool (zz_in_Pn 1024 660) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 660%positive piu_zz_primeb_false_660). Defined.

Lemma piu_zz_inPn_1024_661 : Bid bool (zz_in_Pn 1024 661) true.
Proof. vm_compute. exact (BidRefl bool true). Defined.

Lemma piu_zz_primeb_false_662 : Bid bool (zz_primeb 662) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_662 : Bid bool (zz_in_Pn 1024 662) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 662%positive piu_zz_primeb_false_662). Defined.

Lemma piu_zz_primeb_false_663 : Bid bool (zz_primeb 663) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_663 : Bid bool (zz_in_Pn 1024 663) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 663%positive piu_zz_primeb_false_663). Defined.

Lemma piu_zz_primeb_false_664 : Bid bool (zz_primeb 664) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_664 : Bid bool (zz_in_Pn 1024 664) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 664%positive piu_zz_primeb_false_664). Defined.

Lemma piu_zz_primeb_false_665 : Bid bool (zz_primeb 665) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_665 : Bid bool (zz_in_Pn 1024 665) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 665%positive piu_zz_primeb_false_665). Defined.

Lemma piu_zz_primeb_false_666 : Bid bool (zz_primeb 666) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_666 : Bid bool (zz_in_Pn 1024 666) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 666%positive piu_zz_primeb_false_666). Defined.

Lemma piu_zz_primeb_false_667 : Bid bool (zz_primeb 667) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_667 : Bid bool (zz_in_Pn 1024 667) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 667%positive piu_zz_primeb_false_667). Defined.

Lemma piu_zz_primeb_false_668 : Bid bool (zz_primeb 668) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_668 : Bid bool (zz_in_Pn 1024 668) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 668%positive piu_zz_primeb_false_668). Defined.

Lemma piu_zz_primeb_false_669 : Bid bool (zz_primeb 669) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_669 : Bid bool (zz_in_Pn 1024 669) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 669%positive piu_zz_primeb_false_669). Defined.

Lemma piu_zz_primeb_false_670 : Bid bool (zz_primeb 670) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_670 : Bid bool (zz_in_Pn 1024 670) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 670%positive piu_zz_primeb_false_670). Defined.

Lemma piu_zz_primeb_false_671 : Bid bool (zz_primeb 671) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_671 : Bid bool (zz_in_Pn 1024 671) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 671%positive piu_zz_primeb_false_671). Defined.

Lemma piu_zz_primeb_false_672 : Bid bool (zz_primeb 672) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_672 : Bid bool (zz_in_Pn 1024 672) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 672%positive piu_zz_primeb_false_672). Defined.

Lemma piu_zz_inPn_1024_673 : Bid bool (zz_in_Pn 1024 673) true.
Proof. vm_compute. exact (BidRefl bool true). Defined.

Lemma piu_zz_primeb_false_674 : Bid bool (zz_primeb 674) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_674 : Bid bool (zz_in_Pn 1024 674) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 674%positive piu_zz_primeb_false_674). Defined.

Lemma piu_zz_primeb_false_675 : Bid bool (zz_primeb 675) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_675 : Bid bool (zz_in_Pn 1024 675) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 675%positive piu_zz_primeb_false_675). Defined.

Lemma piu_zz_primeb_false_676 : Bid bool (zz_primeb 676) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_676 : Bid bool (zz_in_Pn 1024 676) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 676%positive piu_zz_primeb_false_676). Defined.

Lemma piu_zz_inPn_1024_677 : Bid bool (zz_in_Pn 1024 677) true.
Proof. vm_compute. exact (BidRefl bool true). Defined.

Lemma piu_zz_primeb_false_678 : Bid bool (zz_primeb 678) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_678 : Bid bool (zz_in_Pn 1024 678) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 678%positive piu_zz_primeb_false_678). Defined.

Lemma piu_zz_primeb_false_679 : Bid bool (zz_primeb 679) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_679 : Bid bool (zz_in_Pn 1024 679) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 679%positive piu_zz_primeb_false_679). Defined.

Lemma piu_zz_primeb_false_680 : Bid bool (zz_primeb 680) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_680 : Bid bool (zz_in_Pn 1024 680) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 680%positive piu_zz_primeb_false_680). Defined.

Lemma piu_zz_primeb_false_681 : Bid bool (zz_primeb 681) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_681 : Bid bool (zz_in_Pn 1024 681) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 681%positive piu_zz_primeb_false_681). Defined.

Lemma piu_zz_primeb_false_682 : Bid bool (zz_primeb 682) false.
Proof. vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_682 : Bid bool (zz_in_Pn 1024 682) false.
Proof. exact (piu_zz_inPn_1024_of_primeb_false 682%positive piu_zz_primeb_false_682). Defined.

Lemma piu_zz_inPn_1024_683 : Bid bool (zz_in_Pn 1024 683) false.
Proof. apply (piu_zz_inPn_1024_high_window 683%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_684 : Bid bool (zz_in_Pn 1024 684) false.
Proof. apply (piu_zz_inPn_1024_high_window 684%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_685 : Bid bool (zz_in_Pn 1024 685) false.
Proof. apply (piu_zz_inPn_1024_high_window 685%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_686 : Bid bool (zz_in_Pn 1024 686) false.
Proof. apply (piu_zz_inPn_1024_high_window 686%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_687 : Bid bool (zz_in_Pn 1024 687) false.
Proof. apply (piu_zz_inPn_1024_high_window 687%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_688 : Bid bool (zz_in_Pn 1024 688) false.
Proof. apply (piu_zz_inPn_1024_high_window 688%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_689 : Bid bool (zz_in_Pn 1024 689) false.
Proof. apply (piu_zz_inPn_1024_high_window 689%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_690 : Bid bool (zz_in_Pn 1024 690) false.
Proof. apply (piu_zz_inPn_1024_high_window 690%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_691 : Bid bool (zz_in_Pn 1024 691) false.
Proof. apply (piu_zz_inPn_1024_high_window 691%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_692 : Bid bool (zz_in_Pn 1024 692) false.
Proof. apply (piu_zz_inPn_1024_high_window 692%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_693 : Bid bool (zz_in_Pn 1024 693) false.
Proof. apply (piu_zz_inPn_1024_high_window 693%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_694 : Bid bool (zz_in_Pn 1024 694) false.
Proof. apply (piu_zz_inPn_1024_high_window 694%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_695 : Bid bool (zz_in_Pn 1024 695) false.
Proof. apply (piu_zz_inPn_1024_high_window 695%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_696 : Bid bool (zz_in_Pn 1024 696) false.
Proof. apply (piu_zz_inPn_1024_high_window 696%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_697 : Bid bool (zz_in_Pn 1024 697) false.
Proof. apply (piu_zz_inPn_1024_high_window 697%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_698 : Bid bool (zz_in_Pn 1024 698) false.
Proof. apply (piu_zz_inPn_1024_high_window 698%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_699 : Bid bool (zz_in_Pn 1024 699) false.
Proof. apply (piu_zz_inPn_1024_high_window 699%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_700 : Bid bool (zz_in_Pn 1024 700) false.
Proof. apply (piu_zz_inPn_1024_high_window 700%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_701 : Bid bool (zz_in_Pn 1024 701) false.
Proof. apply (piu_zz_inPn_1024_high_window 701%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_702 : Bid bool (zz_in_Pn 1024 702) false.
Proof. apply (piu_zz_inPn_1024_high_window 702%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_703 : Bid bool (zz_in_Pn 1024 703) false.
Proof. apply (piu_zz_inPn_1024_high_window 703%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_704 : Bid bool (zz_in_Pn 1024 704) false.
Proof. apply (piu_zz_inPn_1024_high_window 704%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_705 : Bid bool (zz_in_Pn 1024 705) false.
Proof. apply (piu_zz_inPn_1024_high_window 705%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_706 : Bid bool (zz_in_Pn 1024 706) false.
Proof. apply (piu_zz_inPn_1024_high_window 706%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_707 : Bid bool (zz_in_Pn 1024 707) false.
Proof. apply (piu_zz_inPn_1024_high_window 707%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_708 : Bid bool (zz_in_Pn 1024 708) false.
Proof. apply (piu_zz_inPn_1024_high_window 708%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_709 : Bid bool (zz_in_Pn 1024 709) false.
Proof. apply (piu_zz_inPn_1024_high_window 709%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_710 : Bid bool (zz_in_Pn 1024 710) false.
Proof. apply (piu_zz_inPn_1024_high_window 710%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_711 : Bid bool (zz_in_Pn 1024 711) false.
Proof. apply (piu_zz_inPn_1024_high_window 711%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_712 : Bid bool (zz_in_Pn 1024 712) false.
Proof. apply (piu_zz_inPn_1024_high_window 712%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_713 : Bid bool (zz_in_Pn 1024 713) false.
Proof. apply (piu_zz_inPn_1024_high_window 713%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_714 : Bid bool (zz_in_Pn 1024 714) false.
Proof. apply (piu_zz_inPn_1024_high_window 714%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_715 : Bid bool (zz_in_Pn 1024 715) false.
Proof. apply (piu_zz_inPn_1024_high_window 715%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_716 : Bid bool (zz_in_Pn 1024 716) false.
Proof. apply (piu_zz_inPn_1024_high_window 716%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_717 : Bid bool (zz_in_Pn 1024 717) false.
Proof. apply (piu_zz_inPn_1024_high_window 717%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_718 : Bid bool (zz_in_Pn 1024 718) false.
Proof. apply (piu_zz_inPn_1024_high_window 718%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_719 : Bid bool (zz_in_Pn 1024 719) false.
Proof. apply (piu_zz_inPn_1024_high_window 719%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_720 : Bid bool (zz_in_Pn 1024 720) false.
Proof. apply (piu_zz_inPn_1024_high_window 720%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_721 : Bid bool (zz_in_Pn 1024 721) false.
Proof. apply (piu_zz_inPn_1024_high_window 721%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_722 : Bid bool (zz_in_Pn 1024 722) false.
Proof. apply (piu_zz_inPn_1024_high_window 722%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_723 : Bid bool (zz_in_Pn 1024 723) false.
Proof. apply (piu_zz_inPn_1024_high_window 723%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_724 : Bid bool (zz_in_Pn 1024 724) false.
Proof. apply (piu_zz_inPn_1024_high_window 724%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_725 : Bid bool (zz_in_Pn 1024 725) false.
Proof. apply (piu_zz_inPn_1024_high_window 725%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_726 : Bid bool (zz_in_Pn 1024 726) false.
Proof. apply (piu_zz_inPn_1024_high_window 726%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_727 : Bid bool (zz_in_Pn 1024 727) false.
Proof. apply (piu_zz_inPn_1024_high_window 727%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_728 : Bid bool (zz_in_Pn 1024 728) false.
Proof. apply (piu_zz_inPn_1024_high_window 728%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_729 : Bid bool (zz_in_Pn 1024 729) false.
Proof. apply (piu_zz_inPn_1024_high_window 729%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_730 : Bid bool (zz_in_Pn 1024 730) false.
Proof. apply (piu_zz_inPn_1024_high_window 730%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_731 : Bid bool (zz_in_Pn 1024 731) false.
Proof. apply (piu_zz_inPn_1024_high_window 731%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_732 : Bid bool (zz_in_Pn 1024 732) false.
Proof. apply (piu_zz_inPn_1024_high_window 732%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_733 : Bid bool (zz_in_Pn 1024 733) false.
Proof. apply (piu_zz_inPn_1024_high_window 733%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_734 : Bid bool (zz_in_Pn 1024 734) false.
Proof. apply (piu_zz_inPn_1024_high_window 734%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_735 : Bid bool (zz_in_Pn 1024 735) false.
Proof. apply (piu_zz_inPn_1024_high_window 735%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_736 : Bid bool (zz_in_Pn 1024 736) false.
Proof. apply (piu_zz_inPn_1024_high_window 736%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_737 : Bid bool (zz_in_Pn 1024 737) false.
Proof. apply (piu_zz_inPn_1024_high_window 737%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_738 : Bid bool (zz_in_Pn 1024 738) false.
Proof. apply (piu_zz_inPn_1024_high_window 738%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_739 : Bid bool (zz_in_Pn 1024 739) false.
Proof. apply (piu_zz_inPn_1024_high_window 739%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_740 : Bid bool (zz_in_Pn 1024 740) false.
Proof. apply (piu_zz_inPn_1024_high_window 740%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_741 : Bid bool (zz_in_Pn 1024 741) false.
Proof. apply (piu_zz_inPn_1024_high_window 741%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_742 : Bid bool (zz_in_Pn 1024 742) false.
Proof. apply (piu_zz_inPn_1024_high_window 742%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_743 : Bid bool (zz_in_Pn 1024 743) false.
Proof. apply (piu_zz_inPn_1024_high_window 743%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_744 : Bid bool (zz_in_Pn 1024 744) false.
Proof. apply (piu_zz_inPn_1024_high_window 744%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_745 : Bid bool (zz_in_Pn 1024 745) false.
Proof. apply (piu_zz_inPn_1024_high_window 745%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_746 : Bid bool (zz_in_Pn 1024 746) false.
Proof. apply (piu_zz_inPn_1024_high_window 746%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_747 : Bid bool (zz_in_Pn 1024 747) false.
Proof. apply (piu_zz_inPn_1024_high_window 747%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_748 : Bid bool (zz_in_Pn 1024 748) false.
Proof. apply (piu_zz_inPn_1024_high_window 748%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_749 : Bid bool (zz_in_Pn 1024 749) false.
Proof. apply (piu_zz_inPn_1024_high_window 749%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_750 : Bid bool (zz_in_Pn 1024 750) false.
Proof. apply (piu_zz_inPn_1024_high_window 750%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_751 : Bid bool (zz_in_Pn 1024 751) false.
Proof. apply (piu_zz_inPn_1024_high_window 751%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_752 : Bid bool (zz_in_Pn 1024 752) false.
Proof. apply (piu_zz_inPn_1024_high_window 752%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_753 : Bid bool (zz_in_Pn 1024 753) false.
Proof. apply (piu_zz_inPn_1024_high_window 753%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_754 : Bid bool (zz_in_Pn 1024 754) false.
Proof. apply (piu_zz_inPn_1024_high_window 754%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_755 : Bid bool (zz_in_Pn 1024 755) false.
Proof. apply (piu_zz_inPn_1024_high_window 755%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_756 : Bid bool (zz_in_Pn 1024 756) false.
Proof. apply (piu_zz_inPn_1024_high_window 756%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_757 : Bid bool (zz_in_Pn 1024 757) false.
Proof. apply (piu_zz_inPn_1024_high_window 757%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_758 : Bid bool (zz_in_Pn 1024 758) false.
Proof. apply (piu_zz_inPn_1024_high_window 758%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_759 : Bid bool (zz_in_Pn 1024 759) false.
Proof. apply (piu_zz_inPn_1024_high_window 759%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_760 : Bid bool (zz_in_Pn 1024 760) false.
Proof. apply (piu_zz_inPn_1024_high_window 760%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_761 : Bid bool (zz_in_Pn 1024 761) false.
Proof. apply (piu_zz_inPn_1024_high_window 761%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_762 : Bid bool (zz_in_Pn 1024 762) false.
Proof. apply (piu_zz_inPn_1024_high_window 762%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_763 : Bid bool (zz_in_Pn 1024 763) false.
Proof. apply (piu_zz_inPn_1024_high_window 763%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_764 : Bid bool (zz_in_Pn 1024 764) false.
Proof. apply (piu_zz_inPn_1024_high_window 764%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_765 : Bid bool (zz_in_Pn 1024 765) false.
Proof. apply (piu_zz_inPn_1024_high_window 765%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_766 : Bid bool (zz_in_Pn 1024 766) false.
Proof. apply (piu_zz_inPn_1024_high_window 766%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_767 : Bid bool (zz_in_Pn 1024 767) false.
Proof. apply (piu_zz_inPn_1024_high_window 767%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_768 : Bid bool (zz_in_Pn 1024 768) false.
Proof. apply (piu_zz_inPn_1024_high_window 768%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_769 : Bid bool (zz_in_Pn 1024 769) false.
Proof. apply (piu_zz_inPn_1024_high_window 769%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_770 : Bid bool (zz_in_Pn 1024 770) false.
Proof. apply (piu_zz_inPn_1024_high_window 770%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_771 : Bid bool (zz_in_Pn 1024 771) false.
Proof. apply (piu_zz_inPn_1024_high_window 771%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_772 : Bid bool (zz_in_Pn 1024 772) false.
Proof. apply (piu_zz_inPn_1024_high_window 772%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_773 : Bid bool (zz_in_Pn 1024 773) false.
Proof. apply (piu_zz_inPn_1024_high_window 773%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_774 : Bid bool (zz_in_Pn 1024 774) false.
Proof. apply (piu_zz_inPn_1024_high_window 774%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_775 : Bid bool (zz_in_Pn 1024 775) false.
Proof. apply (piu_zz_inPn_1024_high_window 775%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_776 : Bid bool (zz_in_Pn 1024 776) false.
Proof. apply (piu_zz_inPn_1024_high_window 776%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_777 : Bid bool (zz_in_Pn 1024 777) false.
Proof. apply (piu_zz_inPn_1024_high_window 777%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_778 : Bid bool (zz_in_Pn 1024 778) false.
Proof. apply (piu_zz_inPn_1024_high_window 778%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_779 : Bid bool (zz_in_Pn 1024 779) false.
Proof. apply (piu_zz_inPn_1024_high_window 779%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_780 : Bid bool (zz_in_Pn 1024 780) false.
Proof. apply (piu_zz_inPn_1024_high_window 780%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_781 : Bid bool (zz_in_Pn 1024 781) false.
Proof. apply (piu_zz_inPn_1024_high_window 781%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_782 : Bid bool (zz_in_Pn 1024 782) false.
Proof. apply (piu_zz_inPn_1024_high_window 782%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_783 : Bid bool (zz_in_Pn 1024 783) false.
Proof. apply (piu_zz_inPn_1024_high_window 783%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_784 : Bid bool (zz_in_Pn 1024 784) false.
Proof. apply (piu_zz_inPn_1024_high_window 784%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_785 : Bid bool (zz_in_Pn 1024 785) false.
Proof. apply (piu_zz_inPn_1024_high_window 785%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_786 : Bid bool (zz_in_Pn 1024 786) false.
Proof. apply (piu_zz_inPn_1024_high_window 786%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_787 : Bid bool (zz_in_Pn 1024 787) false.
Proof. apply (piu_zz_inPn_1024_high_window 787%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_788 : Bid bool (zz_in_Pn 1024 788) false.
Proof. apply (piu_zz_inPn_1024_high_window 788%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_789 : Bid bool (zz_in_Pn 1024 789) false.
Proof. apply (piu_zz_inPn_1024_high_window 789%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_790 : Bid bool (zz_in_Pn 1024 790) false.
Proof. apply (piu_zz_inPn_1024_high_window 790%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_791 : Bid bool (zz_in_Pn 1024 791) false.
Proof. apply (piu_zz_inPn_1024_high_window 791%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_792 : Bid bool (zz_in_Pn 1024 792) false.
Proof. apply (piu_zz_inPn_1024_high_window 792%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_793 : Bid bool (zz_in_Pn 1024 793) false.
Proof. apply (piu_zz_inPn_1024_high_window 793%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_794 : Bid bool (zz_in_Pn 1024 794) false.
Proof. apply (piu_zz_inPn_1024_high_window 794%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_795 : Bid bool (zz_in_Pn 1024 795) false.
Proof. apply (piu_zz_inPn_1024_high_window 795%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_796 : Bid bool (zz_in_Pn 1024 796) false.
Proof. apply (piu_zz_inPn_1024_high_window 796%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_797 : Bid bool (zz_in_Pn 1024 797) false.
Proof. apply (piu_zz_inPn_1024_high_window 797%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_798 : Bid bool (zz_in_Pn 1024 798) false.
Proof. apply (piu_zz_inPn_1024_high_window 798%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_799 : Bid bool (zz_in_Pn 1024 799) false.
Proof. apply (piu_zz_inPn_1024_high_window 799%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_800 : Bid bool (zz_in_Pn 1024 800) false.
Proof. apply (piu_zz_inPn_1024_high_window 800%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_801 : Bid bool (zz_in_Pn 1024 801) false.
Proof. apply (piu_zz_inPn_1024_high_window 801%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_802 : Bid bool (zz_in_Pn 1024 802) false.
Proof. apply (piu_zz_inPn_1024_high_window 802%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_803 : Bid bool (zz_in_Pn 1024 803) false.
Proof. apply (piu_zz_inPn_1024_high_window 803%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_804 : Bid bool (zz_in_Pn 1024 804) false.
Proof. apply (piu_zz_inPn_1024_high_window 804%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_805 : Bid bool (zz_in_Pn 1024 805) false.
Proof. apply (piu_zz_inPn_1024_high_window 805%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_806 : Bid bool (zz_in_Pn 1024 806) false.
Proof. apply (piu_zz_inPn_1024_high_window 806%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_807 : Bid bool (zz_in_Pn 1024 807) false.
Proof. apply (piu_zz_inPn_1024_high_window 807%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_808 : Bid bool (zz_in_Pn 1024 808) false.
Proof. apply (piu_zz_inPn_1024_high_window 808%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_809 : Bid bool (zz_in_Pn 1024 809) false.
Proof. apply (piu_zz_inPn_1024_high_window 809%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_810 : Bid bool (zz_in_Pn 1024 810) false.
Proof. apply (piu_zz_inPn_1024_high_window 810%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_811 : Bid bool (zz_in_Pn 1024 811) false.
Proof. apply (piu_zz_inPn_1024_high_window 811%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_812 : Bid bool (zz_in_Pn 1024 812) false.
Proof. apply (piu_zz_inPn_1024_high_window 812%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_813 : Bid bool (zz_in_Pn 1024 813) false.
Proof. apply (piu_zz_inPn_1024_high_window 813%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_814 : Bid bool (zz_in_Pn 1024 814) false.
Proof. apply (piu_zz_inPn_1024_high_window 814%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_815 : Bid bool (zz_in_Pn 1024 815) false.
Proof. apply (piu_zz_inPn_1024_high_window 815%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_816 : Bid bool (zz_in_Pn 1024 816) false.
Proof. apply (piu_zz_inPn_1024_high_window 816%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_817 : Bid bool (zz_in_Pn 1024 817) false.
Proof. apply (piu_zz_inPn_1024_high_window 817%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_818 : Bid bool (zz_in_Pn 1024 818) false.
Proof. apply (piu_zz_inPn_1024_high_window 818%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_819 : Bid bool (zz_in_Pn 1024 819) false.
Proof. apply (piu_zz_inPn_1024_high_window 819%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_820 : Bid bool (zz_in_Pn 1024 820) false.
Proof. apply (piu_zz_inPn_1024_high_window 820%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_821 : Bid bool (zz_in_Pn 1024 821) false.
Proof. apply (piu_zz_inPn_1024_high_window 821%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_822 : Bid bool (zz_in_Pn 1024 822) false.
Proof. apply (piu_zz_inPn_1024_high_window 822%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_823 : Bid bool (zz_in_Pn 1024 823) false.
Proof. apply (piu_zz_inPn_1024_high_window 823%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_824 : Bid bool (zz_in_Pn 1024 824) false.
Proof. apply (piu_zz_inPn_1024_high_window 824%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_825 : Bid bool (zz_in_Pn 1024 825) false.
Proof. apply (piu_zz_inPn_1024_high_window 825%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_826 : Bid bool (zz_in_Pn 1024 826) false.
Proof. apply (piu_zz_inPn_1024_high_window 826%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_827 : Bid bool (zz_in_Pn 1024 827) false.
Proof. apply (piu_zz_inPn_1024_high_window 827%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_828 : Bid bool (zz_in_Pn 1024 828) false.
Proof. apply (piu_zz_inPn_1024_high_window 828%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_829 : Bid bool (zz_in_Pn 1024 829) false.
Proof. apply (piu_zz_inPn_1024_high_window 829%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_830 : Bid bool (zz_in_Pn 1024 830) false.
Proof. apply (piu_zz_inPn_1024_high_window 830%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_831 : Bid bool (zz_in_Pn 1024 831) false.
Proof. apply (piu_zz_inPn_1024_high_window 831%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_832 : Bid bool (zz_in_Pn 1024 832) false.
Proof. apply (piu_zz_inPn_1024_high_window 832%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_833 : Bid bool (zz_in_Pn 1024 833) false.
Proof. apply (piu_zz_inPn_1024_high_window 833%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_834 : Bid bool (zz_in_Pn 1024 834) false.
Proof. apply (piu_zz_inPn_1024_high_window 834%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_835 : Bid bool (zz_in_Pn 1024 835) false.
Proof. apply (piu_zz_inPn_1024_high_window 835%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_836 : Bid bool (zz_in_Pn 1024 836) false.
Proof. apply (piu_zz_inPn_1024_high_window 836%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_837 : Bid bool (zz_in_Pn 1024 837) false.
Proof. apply (piu_zz_inPn_1024_high_window 837%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_838 : Bid bool (zz_in_Pn 1024 838) false.
Proof. apply (piu_zz_inPn_1024_high_window 838%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_839 : Bid bool (zz_in_Pn 1024 839) false.
Proof. apply (piu_zz_inPn_1024_high_window 839%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_840 : Bid bool (zz_in_Pn 1024 840) false.
Proof. apply (piu_zz_inPn_1024_high_window 840%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_841 : Bid bool (zz_in_Pn 1024 841) false.
Proof. apply (piu_zz_inPn_1024_high_window 841%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_842 : Bid bool (zz_in_Pn 1024 842) false.
Proof. apply (piu_zz_inPn_1024_high_window 842%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_843 : Bid bool (zz_in_Pn 1024 843) false.
Proof. apply (piu_zz_inPn_1024_high_window 843%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_844 : Bid bool (zz_in_Pn 1024 844) false.
Proof. apply (piu_zz_inPn_1024_high_window 844%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_845 : Bid bool (zz_in_Pn 1024 845) false.
Proof. apply (piu_zz_inPn_1024_high_window 845%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_846 : Bid bool (zz_in_Pn 1024 846) false.
Proof. apply (piu_zz_inPn_1024_high_window 846%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_847 : Bid bool (zz_in_Pn 1024 847) false.
Proof. apply (piu_zz_inPn_1024_high_window 847%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_848 : Bid bool (zz_in_Pn 1024 848) false.
Proof. apply (piu_zz_inPn_1024_high_window 848%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_849 : Bid bool (zz_in_Pn 1024 849) false.
Proof. apply (piu_zz_inPn_1024_high_window 849%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_850 : Bid bool (zz_in_Pn 1024 850) false.
Proof. apply (piu_zz_inPn_1024_high_window 850%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_851 : Bid bool (zz_in_Pn 1024 851) false.
Proof. apply (piu_zz_inPn_1024_high_window 851%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_852 : Bid bool (zz_in_Pn 1024 852) false.
Proof. apply (piu_zz_inPn_1024_high_window 852%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_853 : Bid bool (zz_in_Pn 1024 853) false.
Proof. apply (piu_zz_inPn_1024_high_window 853%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_854 : Bid bool (zz_in_Pn 1024 854) false.
Proof. apply (piu_zz_inPn_1024_high_window 854%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_855 : Bid bool (zz_in_Pn 1024 855) false.
Proof. apply (piu_zz_inPn_1024_high_window 855%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_856 : Bid bool (zz_in_Pn 1024 856) false.
Proof. apply (piu_zz_inPn_1024_high_window 856%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_857 : Bid bool (zz_in_Pn 1024 857) false.
Proof. apply (piu_zz_inPn_1024_high_window 857%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_858 : Bid bool (zz_in_Pn 1024 858) false.
Proof. apply (piu_zz_inPn_1024_high_window 858%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_859 : Bid bool (zz_in_Pn 1024 859) false.
Proof. apply (piu_zz_inPn_1024_high_window 859%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_860 : Bid bool (zz_in_Pn 1024 860) false.
Proof. apply (piu_zz_inPn_1024_high_window 860%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_861 : Bid bool (zz_in_Pn 1024 861) false.
Proof. apply (piu_zz_inPn_1024_high_window 861%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_862 : Bid bool (zz_in_Pn 1024 862) false.
Proof. apply (piu_zz_inPn_1024_high_window 862%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_863 : Bid bool (zz_in_Pn 1024 863) false.
Proof. apply (piu_zz_inPn_1024_high_window 863%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_864 : Bid bool (zz_in_Pn 1024 864) false.
Proof. apply (piu_zz_inPn_1024_high_window 864%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_865 : Bid bool (zz_in_Pn 1024 865) false.
Proof. apply (piu_zz_inPn_1024_high_window 865%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_866 : Bid bool (zz_in_Pn 1024 866) false.
Proof. apply (piu_zz_inPn_1024_high_window 866%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_867 : Bid bool (zz_in_Pn 1024 867) false.
Proof. apply (piu_zz_inPn_1024_high_window 867%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_868 : Bid bool (zz_in_Pn 1024 868) false.
Proof. apply (piu_zz_inPn_1024_high_window 868%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_869 : Bid bool (zz_in_Pn 1024 869) false.
Proof. apply (piu_zz_inPn_1024_high_window 869%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_870 : Bid bool (zz_in_Pn 1024 870) false.
Proof. apply (piu_zz_inPn_1024_high_window 870%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_871 : Bid bool (zz_in_Pn 1024 871) false.
Proof. apply (piu_zz_inPn_1024_high_window 871%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_872 : Bid bool (zz_in_Pn 1024 872) false.
Proof. apply (piu_zz_inPn_1024_high_window 872%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_873 : Bid bool (zz_in_Pn 1024 873) false.
Proof. apply (piu_zz_inPn_1024_high_window 873%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_874 : Bid bool (zz_in_Pn 1024 874) false.
Proof. apply (piu_zz_inPn_1024_high_window 874%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_875 : Bid bool (zz_in_Pn 1024 875) false.
Proof. apply (piu_zz_inPn_1024_high_window 875%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_876 : Bid bool (zz_in_Pn 1024 876) false.
Proof. apply (piu_zz_inPn_1024_high_window 876%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_877 : Bid bool (zz_in_Pn 1024 877) false.
Proof. apply (piu_zz_inPn_1024_high_window 877%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_878 : Bid bool (zz_in_Pn 1024 878) false.
Proof. apply (piu_zz_inPn_1024_high_window 878%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_879 : Bid bool (zz_in_Pn 1024 879) false.
Proof. apply (piu_zz_inPn_1024_high_window 879%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_880 : Bid bool (zz_in_Pn 1024 880) false.
Proof. apply (piu_zz_inPn_1024_high_window 880%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_881 : Bid bool (zz_in_Pn 1024 881) false.
Proof. apply (piu_zz_inPn_1024_high_window 881%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_882 : Bid bool (zz_in_Pn 1024 882) false.
Proof. apply (piu_zz_inPn_1024_high_window 882%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_883 : Bid bool (zz_in_Pn 1024 883) false.
Proof. apply (piu_zz_inPn_1024_high_window 883%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_884 : Bid bool (zz_in_Pn 1024 884) false.
Proof. apply (piu_zz_inPn_1024_high_window 884%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_885 : Bid bool (zz_in_Pn 1024 885) false.
Proof. apply (piu_zz_inPn_1024_high_window 885%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_886 : Bid bool (zz_in_Pn 1024 886) false.
Proof. apply (piu_zz_inPn_1024_high_window 886%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_887 : Bid bool (zz_in_Pn 1024 887) false.
Proof. apply (piu_zz_inPn_1024_high_window 887%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_888 : Bid bool (zz_in_Pn 1024 888) false.
Proof. apply (piu_zz_inPn_1024_high_window 888%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_889 : Bid bool (zz_in_Pn 1024 889) false.
Proof. apply (piu_zz_inPn_1024_high_window 889%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_890 : Bid bool (zz_in_Pn 1024 890) false.
Proof. apply (piu_zz_inPn_1024_high_window 890%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_891 : Bid bool (zz_in_Pn 1024 891) false.
Proof. apply (piu_zz_inPn_1024_high_window 891%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_892 : Bid bool (zz_in_Pn 1024 892) false.
Proof. apply (piu_zz_inPn_1024_high_window 892%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_893 : Bid bool (zz_in_Pn 1024 893) false.
Proof. apply (piu_zz_inPn_1024_high_window 893%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_894 : Bid bool (zz_in_Pn 1024 894) false.
Proof. apply (piu_zz_inPn_1024_high_window 894%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_895 : Bid bool (zz_in_Pn 1024 895) false.
Proof. apply (piu_zz_inPn_1024_high_window 895%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_896 : Bid bool (zz_in_Pn 1024 896) false.
Proof. apply (piu_zz_inPn_1024_high_window 896%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_897 : Bid bool (zz_in_Pn 1024 897) false.
Proof. apply (piu_zz_inPn_1024_high_window 897%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_898 : Bid bool (zz_in_Pn 1024 898) false.
Proof. apply (piu_zz_inPn_1024_high_window 898%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_899 : Bid bool (zz_in_Pn 1024 899) false.
Proof. apply (piu_zz_inPn_1024_high_window 899%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_900 : Bid bool (zz_in_Pn 1024 900) false.
Proof. apply (piu_zz_inPn_1024_high_window 900%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_901 : Bid bool (zz_in_Pn 1024 901) false.
Proof. apply (piu_zz_inPn_1024_high_window 901%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_902 : Bid bool (zz_in_Pn 1024 902) false.
Proof. apply (piu_zz_inPn_1024_high_window 902%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_903 : Bid bool (zz_in_Pn 1024 903) false.
Proof. apply (piu_zz_inPn_1024_high_window 903%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_904 : Bid bool (zz_in_Pn 1024 904) false.
Proof. apply (piu_zz_inPn_1024_high_window 904%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_905 : Bid bool (zz_in_Pn 1024 905) false.
Proof. apply (piu_zz_inPn_1024_high_window 905%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_906 : Bid bool (zz_in_Pn 1024 906) false.
Proof. apply (piu_zz_inPn_1024_high_window 906%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_907 : Bid bool (zz_in_Pn 1024 907) false.
Proof. apply (piu_zz_inPn_1024_high_window 907%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_908 : Bid bool (zz_in_Pn 1024 908) false.
Proof. apply (piu_zz_inPn_1024_high_window 908%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_909 : Bid bool (zz_in_Pn 1024 909) false.
Proof. apply (piu_zz_inPn_1024_high_window 909%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_910 : Bid bool (zz_in_Pn 1024 910) false.
Proof. apply (piu_zz_inPn_1024_high_window 910%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_911 : Bid bool (zz_in_Pn 1024 911) false.
Proof. apply (piu_zz_inPn_1024_high_window 911%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_912 : Bid bool (zz_in_Pn 1024 912) false.
Proof. apply (piu_zz_inPn_1024_high_window 912%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_913 : Bid bool (zz_in_Pn 1024 913) false.
Proof. apply (piu_zz_inPn_1024_high_window 913%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_914 : Bid bool (zz_in_Pn 1024 914) false.
Proof. apply (piu_zz_inPn_1024_high_window 914%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_915 : Bid bool (zz_in_Pn 1024 915) false.
Proof. apply (piu_zz_inPn_1024_high_window 915%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_916 : Bid bool (zz_in_Pn 1024 916) false.
Proof. apply (piu_zz_inPn_1024_high_window 916%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_917 : Bid bool (zz_in_Pn 1024 917) false.
Proof. apply (piu_zz_inPn_1024_high_window 917%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_918 : Bid bool (zz_in_Pn 1024 918) false.
Proof. apply (piu_zz_inPn_1024_high_window 918%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_919 : Bid bool (zz_in_Pn 1024 919) false.
Proof. apply (piu_zz_inPn_1024_high_window 919%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_920 : Bid bool (zz_in_Pn 1024 920) false.
Proof. apply (piu_zz_inPn_1024_high_window 920%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_921 : Bid bool (zz_in_Pn 1024 921) false.
Proof. apply (piu_zz_inPn_1024_high_window 921%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_922 : Bid bool (zz_in_Pn 1024 922) false.
Proof. apply (piu_zz_inPn_1024_high_window 922%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_923 : Bid bool (zz_in_Pn 1024 923) false.
Proof. apply (piu_zz_inPn_1024_high_window 923%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_924 : Bid bool (zz_in_Pn 1024 924) false.
Proof. apply (piu_zz_inPn_1024_high_window 924%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_925 : Bid bool (zz_in_Pn 1024 925) false.
Proof. apply (piu_zz_inPn_1024_high_window 925%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_926 : Bid bool (zz_in_Pn 1024 926) false.
Proof. apply (piu_zz_inPn_1024_high_window 926%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_927 : Bid bool (zz_in_Pn 1024 927) false.
Proof. apply (piu_zz_inPn_1024_high_window 927%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_928 : Bid bool (zz_in_Pn 1024 928) false.
Proof. apply (piu_zz_inPn_1024_high_window 928%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_929 : Bid bool (zz_in_Pn 1024 929) false.
Proof. apply (piu_zz_inPn_1024_high_window 929%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_930 : Bid bool (zz_in_Pn 1024 930) false.
Proof. apply (piu_zz_inPn_1024_high_window 930%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_931 : Bid bool (zz_in_Pn 1024 931) false.
Proof. apply (piu_zz_inPn_1024_high_window 931%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_932 : Bid bool (zz_in_Pn 1024 932) false.
Proof. apply (piu_zz_inPn_1024_high_window 932%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_933 : Bid bool (zz_in_Pn 1024 933) false.
Proof. apply (piu_zz_inPn_1024_high_window 933%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_934 : Bid bool (zz_in_Pn 1024 934) false.
Proof. apply (piu_zz_inPn_1024_high_window 934%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_935 : Bid bool (zz_in_Pn 1024 935) false.
Proof. apply (piu_zz_inPn_1024_high_window 935%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_936 : Bid bool (zz_in_Pn 1024 936) false.
Proof. apply (piu_zz_inPn_1024_high_window 936%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_937 : Bid bool (zz_in_Pn 1024 937) false.
Proof. apply (piu_zz_inPn_1024_high_window 937%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_938 : Bid bool (zz_in_Pn 1024 938) false.
Proof. apply (piu_zz_inPn_1024_high_window 938%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_939 : Bid bool (zz_in_Pn 1024 939) false.
Proof. apply (piu_zz_inPn_1024_high_window 939%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_940 : Bid bool (zz_in_Pn 1024 940) false.
Proof. apply (piu_zz_inPn_1024_high_window 940%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_941 : Bid bool (zz_in_Pn 1024 941) false.
Proof. apply (piu_zz_inPn_1024_high_window 941%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_942 : Bid bool (zz_in_Pn 1024 942) false.
Proof. apply (piu_zz_inPn_1024_high_window 942%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_943 : Bid bool (zz_in_Pn 1024 943) false.
Proof. apply (piu_zz_inPn_1024_high_window 943%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_944 : Bid bool (zz_in_Pn 1024 944) false.
Proof. apply (piu_zz_inPn_1024_high_window 944%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_945 : Bid bool (zz_in_Pn 1024 945) false.
Proof. apply (piu_zz_inPn_1024_high_window 945%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_946 : Bid bool (zz_in_Pn 1024 946) false.
Proof. apply (piu_zz_inPn_1024_high_window 946%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_947 : Bid bool (zz_in_Pn 1024 947) false.
Proof. apply (piu_zz_inPn_1024_high_window 947%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_948 : Bid bool (zz_in_Pn 1024 948) false.
Proof. apply (piu_zz_inPn_1024_high_window 948%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_949 : Bid bool (zz_in_Pn 1024 949) false.
Proof. apply (piu_zz_inPn_1024_high_window 949%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_950 : Bid bool (zz_in_Pn 1024 950) false.
Proof. apply (piu_zz_inPn_1024_high_window 950%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_951 : Bid bool (zz_in_Pn 1024 951) false.
Proof. apply (piu_zz_inPn_1024_high_window 951%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_952 : Bid bool (zz_in_Pn 1024 952) false.
Proof. apply (piu_zz_inPn_1024_high_window 952%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_953 : Bid bool (zz_in_Pn 1024 953) false.
Proof. apply (piu_zz_inPn_1024_high_window 953%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_954 : Bid bool (zz_in_Pn 1024 954) false.
Proof. apply (piu_zz_inPn_1024_high_window 954%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_955 : Bid bool (zz_in_Pn 1024 955) false.
Proof. apply (piu_zz_inPn_1024_high_window 955%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_956 : Bid bool (zz_in_Pn 1024 956) false.
Proof. apply (piu_zz_inPn_1024_high_window 956%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_957 : Bid bool (zz_in_Pn 1024 957) false.
Proof. apply (piu_zz_inPn_1024_high_window 957%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_958 : Bid bool (zz_in_Pn 1024 958) false.
Proof. apply (piu_zz_inPn_1024_high_window 958%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_959 : Bid bool (zz_in_Pn 1024 959) false.
Proof. apply (piu_zz_inPn_1024_high_window 959%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_960 : Bid bool (zz_in_Pn 1024 960) false.
Proof. apply (piu_zz_inPn_1024_high_window 960%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_961 : Bid bool (zz_in_Pn 1024 961) false.
Proof. apply (piu_zz_inPn_1024_high_window 961%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_962 : Bid bool (zz_in_Pn 1024 962) false.
Proof. apply (piu_zz_inPn_1024_high_window 962%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_963 : Bid bool (zz_in_Pn 1024 963) false.
Proof. apply (piu_zz_inPn_1024_high_window 963%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_964 : Bid bool (zz_in_Pn 1024 964) false.
Proof. apply (piu_zz_inPn_1024_high_window 964%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_965 : Bid bool (zz_in_Pn 1024 965) false.
Proof. apply (piu_zz_inPn_1024_high_window 965%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_966 : Bid bool (zz_in_Pn 1024 966) false.
Proof. apply (piu_zz_inPn_1024_high_window 966%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_967 : Bid bool (zz_in_Pn 1024 967) false.
Proof. apply (piu_zz_inPn_1024_high_window 967%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_968 : Bid bool (zz_in_Pn 1024 968) false.
Proof. apply (piu_zz_inPn_1024_high_window 968%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_969 : Bid bool (zz_in_Pn 1024 969) false.
Proof. apply (piu_zz_inPn_1024_high_window 969%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_970 : Bid bool (zz_in_Pn 1024 970) false.
Proof. apply (piu_zz_inPn_1024_high_window 970%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_971 : Bid bool (zz_in_Pn 1024 971) false.
Proof. apply (piu_zz_inPn_1024_high_window 971%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_972 : Bid bool (zz_in_Pn 1024 972) false.
Proof. apply (piu_zz_inPn_1024_high_window 972%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_973 : Bid bool (zz_in_Pn 1024 973) false.
Proof. apply (piu_zz_inPn_1024_high_window 973%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_974 : Bid bool (zz_in_Pn 1024 974) false.
Proof. apply (piu_zz_inPn_1024_high_window 974%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_975 : Bid bool (zz_in_Pn 1024 975) false.
Proof. apply (piu_zz_inPn_1024_high_window 975%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_976 : Bid bool (zz_in_Pn 1024 976) false.
Proof. apply (piu_zz_inPn_1024_high_window 976%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_977 : Bid bool (zz_in_Pn 1024 977) false.
Proof. apply (piu_zz_inPn_1024_high_window 977%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_978 : Bid bool (zz_in_Pn 1024 978) false.
Proof. apply (piu_zz_inPn_1024_high_window 978%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_979 : Bid bool (zz_in_Pn 1024 979) false.
Proof. apply (piu_zz_inPn_1024_high_window 979%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_980 : Bid bool (zz_in_Pn 1024 980) false.
Proof. apply (piu_zz_inPn_1024_high_window 980%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_981 : Bid bool (zz_in_Pn 1024 981) false.
Proof. apply (piu_zz_inPn_1024_high_window 981%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_982 : Bid bool (zz_in_Pn 1024 982) false.
Proof. apply (piu_zz_inPn_1024_high_window 982%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_983 : Bid bool (zz_in_Pn 1024 983) false.
Proof. apply (piu_zz_inPn_1024_high_window 983%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_984 : Bid bool (zz_in_Pn 1024 984) false.
Proof. apply (piu_zz_inPn_1024_high_window 984%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_985 : Bid bool (zz_in_Pn 1024 985) false.
Proof. apply (piu_zz_inPn_1024_high_window 985%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_986 : Bid bool (zz_in_Pn 1024 986) false.
Proof. apply (piu_zz_inPn_1024_high_window 986%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_987 : Bid bool (zz_in_Pn 1024 987) false.
Proof. apply (piu_zz_inPn_1024_high_window 987%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_988 : Bid bool (zz_in_Pn 1024 988) false.
Proof. apply (piu_zz_inPn_1024_high_window 988%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_989 : Bid bool (zz_in_Pn 1024 989) false.
Proof. apply (piu_zz_inPn_1024_high_window 989%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_990 : Bid bool (zz_in_Pn 1024 990) false.
Proof. apply (piu_zz_inPn_1024_high_window 990%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_991 : Bid bool (zz_in_Pn 1024 991) false.
Proof. apply (piu_zz_inPn_1024_high_window 991%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_992 : Bid bool (zz_in_Pn 1024 992) false.
Proof. apply (piu_zz_inPn_1024_high_window 992%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_993 : Bid bool (zz_in_Pn 1024 993) false.
Proof. apply (piu_zz_inPn_1024_high_window 993%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_994 : Bid bool (zz_in_Pn 1024 994) false.
Proof. apply (piu_zz_inPn_1024_high_window 994%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_995 : Bid bool (zz_in_Pn 1024 995) false.
Proof. apply (piu_zz_inPn_1024_high_window 995%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_996 : Bid bool (zz_in_Pn 1024 996) false.
Proof. apply (piu_zz_inPn_1024_high_window 996%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_997 : Bid bool (zz_in_Pn 1024 997) false.
Proof. apply (piu_zz_inPn_1024_high_window 997%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_998 : Bid bool (zz_in_Pn 1024 998) false.
Proof. apply (piu_zz_inPn_1024_high_window 998%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_999 : Bid bool (zz_in_Pn 1024 999) false.
Proof. apply (piu_zz_inPn_1024_high_window 999%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1000 : Bid bool (zz_in_Pn 1024 1000) false.
Proof. apply (piu_zz_inPn_1024_high_window 1000%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1001 : Bid bool (zz_in_Pn 1024 1001) false.
Proof. apply (piu_zz_inPn_1024_high_window 1001%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1002 : Bid bool (zz_in_Pn 1024 1002) false.
Proof. apply (piu_zz_inPn_1024_high_window 1002%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1003 : Bid bool (zz_in_Pn 1024 1003) false.
Proof. apply (piu_zz_inPn_1024_high_window 1003%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1004 : Bid bool (zz_in_Pn 1024 1004) false.
Proof. apply (piu_zz_inPn_1024_high_window 1004%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1005 : Bid bool (zz_in_Pn 1024 1005) false.
Proof. apply (piu_zz_inPn_1024_high_window 1005%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1006 : Bid bool (zz_in_Pn 1024 1006) false.
Proof. apply (piu_zz_inPn_1024_high_window 1006%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1007 : Bid bool (zz_in_Pn 1024 1007) false.
Proof. apply (piu_zz_inPn_1024_high_window 1007%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1008 : Bid bool (zz_in_Pn 1024 1008) false.
Proof. apply (piu_zz_inPn_1024_high_window 1008%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1009 : Bid bool (zz_in_Pn 1024 1009) false.
Proof. apply (piu_zz_inPn_1024_high_window 1009%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1010 : Bid bool (zz_in_Pn 1024 1010) false.
Proof. apply (piu_zz_inPn_1024_high_window 1010%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1011 : Bid bool (zz_in_Pn 1024 1011) false.
Proof. apply (piu_zz_inPn_1024_high_window 1011%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1012 : Bid bool (zz_in_Pn 1024 1012) false.
Proof. apply (piu_zz_inPn_1024_high_window 1012%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1013 : Bid bool (zz_in_Pn 1024 1013) false.
Proof. apply (piu_zz_inPn_1024_high_window 1013%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1014 : Bid bool (zz_in_Pn 1024 1014) false.
Proof. apply (piu_zz_inPn_1024_high_window 1014%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1015 : Bid bool (zz_in_Pn 1024 1015) false.
Proof. apply (piu_zz_inPn_1024_high_window 1015%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1016 : Bid bool (zz_in_Pn 1024 1016) false.
Proof. apply (piu_zz_inPn_1024_high_window 1016%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1017 : Bid bool (zz_in_Pn 1024 1017) false.
Proof. apply (piu_zz_inPn_1024_high_window 1017%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1018 : Bid bool (zz_in_Pn 1024 1018) false.
Proof. apply (piu_zz_inPn_1024_high_window 1018%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1019 : Bid bool (zz_in_Pn 1024 1019) false.
Proof. apply (piu_zz_inPn_1024_high_window 1019%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1020 : Bid bool (zz_in_Pn 1024 1020) false.
Proof. apply (piu_zz_inPn_1024_high_window 1020%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1021 : Bid bool (zz_in_Pn 1024 1021) false.
Proof. apply (piu_zz_inPn_1024_high_window 1021%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1022 : Bid bool (zz_in_Pn 1024 1022) false.
Proof. apply (piu_zz_inPn_1024_high_window 1022%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1023 : Bid bool (zz_in_Pn 1024 1023) false.
Proof. apply (piu_zz_inPn_1024_high_window 1023%positive). vm_compute. exact (BidRefl bool false). Defined.

Lemma piu_zz_inPn_1024_1024 : Bid bool (zz_in_Pn 1024 1024) false.
Proof. apply (piu_zz_inPn_1024_high_window 1024%positive). vm_compute. exact (BidRefl bool false). Defined.

