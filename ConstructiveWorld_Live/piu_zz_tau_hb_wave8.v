(* ========================================================================= *)
(* Module   : piu_zz_tau_hb_wave8                                           *)
(* Mission. Sixteen closed product identities for the 1024 segment of the  *)
(*   tau enclosure: for each 16-factor block with start offset 512, 528,   *)
(*   544, 560, 576, 592, 608, 624, 640, 656, 672, 688, 704, 720, 736, 752, *)
(*   the segment product piu_zz_zprod_seg 1024 start 16 equals the explicit *)
(*   nested product of (if zz_in_Pn 1024 k then Z.of_nat k else 1) over    *)
(*   sixteen consecutive indices; for n = 1024 no index between 513 and    *)
(*   768 satisfies the P_n membership test, so every factor reduces to 1.  *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (export chain through          *)
(*   piu_zz_tau_enclosure_base and banks 1 to 3), piu_zz_poincare_engine,  *)
(*   piu_zz_padic_clearing; Stdlib QArith, ZArith, Arith, PArith, Lia,     *)
(*   List.                                                                 *)
(* References. piu_zz_tau_enclosure.v zzPhi_1024 segment table, rows       *)
(*   Hb80 to Hb95.                                                         *)
(* Constructivity. All conclusions live in Set; proofs are constructive,   *)
(*   ending Defined; zero axioms, zero admits, no classical extensions.    *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> ""             *)
(*   piu_zz_tau_hb_wave8.v                                                *)
(* ========================================================================= *)

Require Export piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Local Open Scope Z_scope.

(* Section 0 : readout bridge from the Bid identity carrier to rewrite rules. *)
Definition Bid_eq {A : Type} {a x : A} (h : Bid A a x) : a = x :=
  match h as h0 in Bid _ _ i return (a = i) with
  | BidRefl _ _ => eq_refl
  end.

(* Block Hb80 : 16 factors at indices 753 to 768, segment start offset 752. *)
Lemma piu_zz_hb_1024_80 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 240%nat) 16%nat)
      (((if zz_in_Pn 1024 753%nat then Z.of_nat 753%nat else 1%Z) * ((if zz_in_Pn 1024 754%nat then Z.of_nat 754%nat else 1%Z) * ((if zz_in_Pn 1024 755%nat then Z.of_nat 755%nat else 1%Z) * ((if zz_in_Pn 1024 756%nat then Z.of_nat 756%nat else 1%Z) * ((if zz_in_Pn 1024 757%nat then Z.of_nat 757%nat else 1%Z) * ((if zz_in_Pn 1024 758%nat then Z.of_nat 758%nat else 1%Z) * ((if zz_in_Pn 1024 759%nat then Z.of_nat 759%nat else 1%Z) * ((if zz_in_Pn 1024 760%nat then Z.of_nat 760%nat else 1%Z) * ((if zz_in_Pn 1024 761%nat then Z.of_nat 761%nat else 1%Z) * ((if zz_in_Pn 1024 762%nat then Z.of_nat 762%nat else 1%Z) * ((if zz_in_Pn 1024 763%nat then Z.of_nat 763%nat else 1%Z) * ((if zz_in_Pn 1024 764%nat then Z.of_nat 764%nat else 1%Z) * ((if zz_in_Pn 1024 765%nat then Z.of_nat 765%nat else 1%Z) * ((if zz_in_Pn 1024 766%nat then Z.of_nat 766%nat else 1%Z) * ((if zz_in_Pn 1024 767%nat then Z.of_nat 767%nat else 1%Z) * (if zz_in_Pn 1024 768%nat then Z.of_nat 768%nat else 1%Z))))))))))))))))).
Proof.
    cbn [piu_zz_zprod_seg Nat.add].
    rewrite (Bid_eq piu_zz_inPn_1024_768).
    rewrite (Bid_eq piu_zz_inPn_1024_767).
    rewrite (Bid_eq piu_zz_inPn_1024_766).
    rewrite (Bid_eq piu_zz_inPn_1024_765).
    rewrite (Bid_eq piu_zz_inPn_1024_764).
    rewrite (Bid_eq piu_zz_inPn_1024_763).
    rewrite (Bid_eq piu_zz_inPn_1024_762).
    rewrite (Bid_eq piu_zz_inPn_1024_761).
    rewrite (Bid_eq piu_zz_inPn_1024_760).
    rewrite (Bid_eq piu_zz_inPn_1024_759).
    rewrite (Bid_eq piu_zz_inPn_1024_758).
    rewrite (Bid_eq piu_zz_inPn_1024_757).
    rewrite (Bid_eq piu_zz_inPn_1024_756).
    rewrite (Bid_eq piu_zz_inPn_1024_755).
    rewrite (Bid_eq piu_zz_inPn_1024_754).
    rewrite (Bid_eq piu_zz_inPn_1024_753).
    apply BidRefl.
Defined.

(* Block Hb81 : 16 factors at indices 737 to 752, segment start offset 736. *)
Lemma piu_zz_hb_1024_81 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 224%nat) 16%nat)
      (((if zz_in_Pn 1024 737%nat then Z.of_nat 737%nat else 1%Z) * ((if zz_in_Pn 1024 738%nat then Z.of_nat 738%nat else 1%Z) * ((if zz_in_Pn 1024 739%nat then Z.of_nat 739%nat else 1%Z) * ((if zz_in_Pn 1024 740%nat then Z.of_nat 740%nat else 1%Z) * ((if zz_in_Pn 1024 741%nat then Z.of_nat 741%nat else 1%Z) * ((if zz_in_Pn 1024 742%nat then Z.of_nat 742%nat else 1%Z) * ((if zz_in_Pn 1024 743%nat then Z.of_nat 743%nat else 1%Z) * ((if zz_in_Pn 1024 744%nat then Z.of_nat 744%nat else 1%Z) * ((if zz_in_Pn 1024 745%nat then Z.of_nat 745%nat else 1%Z) * ((if zz_in_Pn 1024 746%nat then Z.of_nat 746%nat else 1%Z) * ((if zz_in_Pn 1024 747%nat then Z.of_nat 747%nat else 1%Z) * ((if zz_in_Pn 1024 748%nat then Z.of_nat 748%nat else 1%Z) * ((if zz_in_Pn 1024 749%nat then Z.of_nat 749%nat else 1%Z) * ((if zz_in_Pn 1024 750%nat then Z.of_nat 750%nat else 1%Z) * ((if zz_in_Pn 1024 751%nat then Z.of_nat 751%nat else 1%Z) * (if zz_in_Pn 1024 752%nat then Z.of_nat 752%nat else 1%Z))))))))))))))))).
Proof.
    cbn [piu_zz_zprod_seg Nat.add].
    rewrite (Bid_eq piu_zz_inPn_1024_752).
    rewrite (Bid_eq piu_zz_inPn_1024_751).
    rewrite (Bid_eq piu_zz_inPn_1024_750).
    rewrite (Bid_eq piu_zz_inPn_1024_749).
    rewrite (Bid_eq piu_zz_inPn_1024_748).
    rewrite (Bid_eq piu_zz_inPn_1024_747).
    rewrite (Bid_eq piu_zz_inPn_1024_746).
    rewrite (Bid_eq piu_zz_inPn_1024_745).
    rewrite (Bid_eq piu_zz_inPn_1024_744).
    rewrite (Bid_eq piu_zz_inPn_1024_743).
    rewrite (Bid_eq piu_zz_inPn_1024_742).
    rewrite (Bid_eq piu_zz_inPn_1024_741).
    rewrite (Bid_eq piu_zz_inPn_1024_740).
    rewrite (Bid_eq piu_zz_inPn_1024_739).
    rewrite (Bid_eq piu_zz_inPn_1024_738).
    rewrite (Bid_eq piu_zz_inPn_1024_737).
    apply BidRefl.
Defined.

(* Block Hb82 : 16 factors at indices 721 to 736, segment start offset 720. *)
Lemma piu_zz_hb_1024_82 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 208%nat) 16%nat)
      (((if zz_in_Pn 1024 721%nat then Z.of_nat 721%nat else 1%Z) * ((if zz_in_Pn 1024 722%nat then Z.of_nat 722%nat else 1%Z) * ((if zz_in_Pn 1024 723%nat then Z.of_nat 723%nat else 1%Z) * ((if zz_in_Pn 1024 724%nat then Z.of_nat 724%nat else 1%Z) * ((if zz_in_Pn 1024 725%nat then Z.of_nat 725%nat else 1%Z) * ((if zz_in_Pn 1024 726%nat then Z.of_nat 726%nat else 1%Z) * ((if zz_in_Pn 1024 727%nat then Z.of_nat 727%nat else 1%Z) * ((if zz_in_Pn 1024 728%nat then Z.of_nat 728%nat else 1%Z) * ((if zz_in_Pn 1024 729%nat then Z.of_nat 729%nat else 1%Z) * ((if zz_in_Pn 1024 730%nat then Z.of_nat 730%nat else 1%Z) * ((if zz_in_Pn 1024 731%nat then Z.of_nat 731%nat else 1%Z) * ((if zz_in_Pn 1024 732%nat then Z.of_nat 732%nat else 1%Z) * ((if zz_in_Pn 1024 733%nat then Z.of_nat 733%nat else 1%Z) * ((if zz_in_Pn 1024 734%nat then Z.of_nat 734%nat else 1%Z) * ((if zz_in_Pn 1024 735%nat then Z.of_nat 735%nat else 1%Z) * (if zz_in_Pn 1024 736%nat then Z.of_nat 736%nat else 1%Z))))))))))))))))).
Proof.
    cbn [piu_zz_zprod_seg Nat.add].
    rewrite (Bid_eq piu_zz_inPn_1024_736).
    rewrite (Bid_eq piu_zz_inPn_1024_735).
    rewrite (Bid_eq piu_zz_inPn_1024_734).
    rewrite (Bid_eq piu_zz_inPn_1024_733).
    rewrite (Bid_eq piu_zz_inPn_1024_732).
    rewrite (Bid_eq piu_zz_inPn_1024_731).
    rewrite (Bid_eq piu_zz_inPn_1024_730).
    rewrite (Bid_eq piu_zz_inPn_1024_729).
    rewrite (Bid_eq piu_zz_inPn_1024_728).
    rewrite (Bid_eq piu_zz_inPn_1024_727).
    rewrite (Bid_eq piu_zz_inPn_1024_726).
    rewrite (Bid_eq piu_zz_inPn_1024_725).
    rewrite (Bid_eq piu_zz_inPn_1024_724).
    rewrite (Bid_eq piu_zz_inPn_1024_723).
    rewrite (Bid_eq piu_zz_inPn_1024_722).
    rewrite (Bid_eq piu_zz_inPn_1024_721).
    apply BidRefl.
Defined.

(* Block Hb83 : 16 factors at indices 705 to 720, segment start offset 704. *)
Lemma piu_zz_hb_1024_83 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 192%nat) 16%nat)
      (((if zz_in_Pn 1024 705%nat then Z.of_nat 705%nat else 1%Z) * ((if zz_in_Pn 1024 706%nat then Z.of_nat 706%nat else 1%Z) * ((if zz_in_Pn 1024 707%nat then Z.of_nat 707%nat else 1%Z) * ((if zz_in_Pn 1024 708%nat then Z.of_nat 708%nat else 1%Z) * ((if zz_in_Pn 1024 709%nat then Z.of_nat 709%nat else 1%Z) * ((if zz_in_Pn 1024 710%nat then Z.of_nat 710%nat else 1%Z) * ((if zz_in_Pn 1024 711%nat then Z.of_nat 711%nat else 1%Z) * ((if zz_in_Pn 1024 712%nat then Z.of_nat 712%nat else 1%Z) * ((if zz_in_Pn 1024 713%nat then Z.of_nat 713%nat else 1%Z) * ((if zz_in_Pn 1024 714%nat then Z.of_nat 714%nat else 1%Z) * ((if zz_in_Pn 1024 715%nat then Z.of_nat 715%nat else 1%Z) * ((if zz_in_Pn 1024 716%nat then Z.of_nat 716%nat else 1%Z) * ((if zz_in_Pn 1024 717%nat then Z.of_nat 717%nat else 1%Z) * ((if zz_in_Pn 1024 718%nat then Z.of_nat 718%nat else 1%Z) * ((if zz_in_Pn 1024 719%nat then Z.of_nat 719%nat else 1%Z) * (if zz_in_Pn 1024 720%nat then Z.of_nat 720%nat else 1%Z))))))))))))))))).
Proof.
    cbn [piu_zz_zprod_seg Nat.add].
    rewrite (Bid_eq piu_zz_inPn_1024_720).
    rewrite (Bid_eq piu_zz_inPn_1024_719).
    rewrite (Bid_eq piu_zz_inPn_1024_718).
    rewrite (Bid_eq piu_zz_inPn_1024_717).
    rewrite (Bid_eq piu_zz_inPn_1024_716).
    rewrite (Bid_eq piu_zz_inPn_1024_715).
    rewrite (Bid_eq piu_zz_inPn_1024_714).
    rewrite (Bid_eq piu_zz_inPn_1024_713).
    rewrite (Bid_eq piu_zz_inPn_1024_712).
    rewrite (Bid_eq piu_zz_inPn_1024_711).
    rewrite (Bid_eq piu_zz_inPn_1024_710).
    rewrite (Bid_eq piu_zz_inPn_1024_709).
    rewrite (Bid_eq piu_zz_inPn_1024_708).
    rewrite (Bid_eq piu_zz_inPn_1024_707).
    rewrite (Bid_eq piu_zz_inPn_1024_706).
    rewrite (Bid_eq piu_zz_inPn_1024_705).
    apply BidRefl.
Defined.

(* Block Hb84 : 16 factors at indices 689 to 704, segment start offset 688. *)
Lemma piu_zz_hb_1024_84 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 176%nat) 16%nat)
      (((if zz_in_Pn 1024 689%nat then Z.of_nat 689%nat else 1%Z) * ((if zz_in_Pn 1024 690%nat then Z.of_nat 690%nat else 1%Z) * ((if zz_in_Pn 1024 691%nat then Z.of_nat 691%nat else 1%Z) * ((if zz_in_Pn 1024 692%nat then Z.of_nat 692%nat else 1%Z) * ((if zz_in_Pn 1024 693%nat then Z.of_nat 693%nat else 1%Z) * ((if zz_in_Pn 1024 694%nat then Z.of_nat 694%nat else 1%Z) * ((if zz_in_Pn 1024 695%nat then Z.of_nat 695%nat else 1%Z) * ((if zz_in_Pn 1024 696%nat then Z.of_nat 696%nat else 1%Z) * ((if zz_in_Pn 1024 697%nat then Z.of_nat 697%nat else 1%Z) * ((if zz_in_Pn 1024 698%nat then Z.of_nat 698%nat else 1%Z) * ((if zz_in_Pn 1024 699%nat then Z.of_nat 699%nat else 1%Z) * ((if zz_in_Pn 1024 700%nat then Z.of_nat 700%nat else 1%Z) * ((if zz_in_Pn 1024 701%nat then Z.of_nat 701%nat else 1%Z) * ((if zz_in_Pn 1024 702%nat then Z.of_nat 702%nat else 1%Z) * ((if zz_in_Pn 1024 703%nat then Z.of_nat 703%nat else 1%Z) * (if zz_in_Pn 1024 704%nat then Z.of_nat 704%nat else 1%Z))))))))))))))))).
Proof.
    cbn [piu_zz_zprod_seg Nat.add].
    rewrite (Bid_eq piu_zz_inPn_1024_704).
    rewrite (Bid_eq piu_zz_inPn_1024_703).
    rewrite (Bid_eq piu_zz_inPn_1024_702).
    rewrite (Bid_eq piu_zz_inPn_1024_701).
    rewrite (Bid_eq piu_zz_inPn_1024_700).
    rewrite (Bid_eq piu_zz_inPn_1024_699).
    rewrite (Bid_eq piu_zz_inPn_1024_698).
    rewrite (Bid_eq piu_zz_inPn_1024_697).
    rewrite (Bid_eq piu_zz_inPn_1024_696).
    rewrite (Bid_eq piu_zz_inPn_1024_695).
    rewrite (Bid_eq piu_zz_inPn_1024_694).
    rewrite (Bid_eq piu_zz_inPn_1024_693).
    rewrite (Bid_eq piu_zz_inPn_1024_692).
    rewrite (Bid_eq piu_zz_inPn_1024_691).
    rewrite (Bid_eq piu_zz_inPn_1024_690).
    rewrite (Bid_eq piu_zz_inPn_1024_689).
    apply BidRefl.
Defined.

(* Block Hb85 : 16 factors at indices 673 to 688, segment start offset 672. *)
Lemma piu_zz_hb_1024_85 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 160%nat) 16%nat)
      (((if zz_in_Pn 1024 673%nat then Z.of_nat 673%nat else 1%Z) * ((if zz_in_Pn 1024 674%nat then Z.of_nat 674%nat else 1%Z) * ((if zz_in_Pn 1024 675%nat then Z.of_nat 675%nat else 1%Z) * ((if zz_in_Pn 1024 676%nat then Z.of_nat 676%nat else 1%Z) * ((if zz_in_Pn 1024 677%nat then Z.of_nat 677%nat else 1%Z) * ((if zz_in_Pn 1024 678%nat then Z.of_nat 678%nat else 1%Z) * ((if zz_in_Pn 1024 679%nat then Z.of_nat 679%nat else 1%Z) * ((if zz_in_Pn 1024 680%nat then Z.of_nat 680%nat else 1%Z) * ((if zz_in_Pn 1024 681%nat then Z.of_nat 681%nat else 1%Z) * ((if zz_in_Pn 1024 682%nat then Z.of_nat 682%nat else 1%Z) * ((if zz_in_Pn 1024 683%nat then Z.of_nat 683%nat else 1%Z) * ((if zz_in_Pn 1024 684%nat then Z.of_nat 684%nat else 1%Z) * ((if zz_in_Pn 1024 685%nat then Z.of_nat 685%nat else 1%Z) * ((if zz_in_Pn 1024 686%nat then Z.of_nat 686%nat else 1%Z) * ((if zz_in_Pn 1024 687%nat then Z.of_nat 687%nat else 1%Z) * (if zz_in_Pn 1024 688%nat then Z.of_nat 688%nat else 1%Z))))))))))))))))).
Proof.
    cbn [piu_zz_zprod_seg Nat.add].
    rewrite (Bid_eq piu_zz_inPn_1024_688).
    rewrite (Bid_eq piu_zz_inPn_1024_687).
    rewrite (Bid_eq piu_zz_inPn_1024_686).
    rewrite (Bid_eq piu_zz_inPn_1024_685).
    rewrite (Bid_eq piu_zz_inPn_1024_684).
    rewrite (Bid_eq piu_zz_inPn_1024_683).
    rewrite (Bid_eq piu_zz_inPn_1024_682).
    rewrite (Bid_eq piu_zz_inPn_1024_681).
    rewrite (Bid_eq piu_zz_inPn_1024_680).
    rewrite (Bid_eq piu_zz_inPn_1024_679).
    rewrite (Bid_eq piu_zz_inPn_1024_678).
    rewrite (Bid_eq piu_zz_inPn_1024_677).
    rewrite (Bid_eq piu_zz_inPn_1024_676).
    rewrite (Bid_eq piu_zz_inPn_1024_675).
    rewrite (Bid_eq piu_zz_inPn_1024_674).
    rewrite (Bid_eq piu_zz_inPn_1024_673).
    apply BidRefl.
Defined.

(* Block Hb86 : 16 factors at indices 657 to 672, segment start offset 656. *)
Lemma piu_zz_hb_1024_86 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 144%nat) 16%nat)
      (((if zz_in_Pn 1024 657%nat then Z.of_nat 657%nat else 1%Z) * ((if zz_in_Pn 1024 658%nat then Z.of_nat 658%nat else 1%Z) * ((if zz_in_Pn 1024 659%nat then Z.of_nat 659%nat else 1%Z) * ((if zz_in_Pn 1024 660%nat then Z.of_nat 660%nat else 1%Z) * ((if zz_in_Pn 1024 661%nat then Z.of_nat 661%nat else 1%Z) * ((if zz_in_Pn 1024 662%nat then Z.of_nat 662%nat else 1%Z) * ((if zz_in_Pn 1024 663%nat then Z.of_nat 663%nat else 1%Z) * ((if zz_in_Pn 1024 664%nat then Z.of_nat 664%nat else 1%Z) * ((if zz_in_Pn 1024 665%nat then Z.of_nat 665%nat else 1%Z) * ((if zz_in_Pn 1024 666%nat then Z.of_nat 666%nat else 1%Z) * ((if zz_in_Pn 1024 667%nat then Z.of_nat 667%nat else 1%Z) * ((if zz_in_Pn 1024 668%nat then Z.of_nat 668%nat else 1%Z) * ((if zz_in_Pn 1024 669%nat then Z.of_nat 669%nat else 1%Z) * ((if zz_in_Pn 1024 670%nat then Z.of_nat 670%nat else 1%Z) * ((if zz_in_Pn 1024 671%nat then Z.of_nat 671%nat else 1%Z) * (if zz_in_Pn 1024 672%nat then Z.of_nat 672%nat else 1%Z))))))))))))))))).
Proof.
    cbn [piu_zz_zprod_seg Nat.add].
    rewrite (Bid_eq piu_zz_inPn_1024_672).
    rewrite (Bid_eq piu_zz_inPn_1024_671).
    rewrite (Bid_eq piu_zz_inPn_1024_670).
    rewrite (Bid_eq piu_zz_inPn_1024_669).
    rewrite (Bid_eq piu_zz_inPn_1024_668).
    rewrite (Bid_eq piu_zz_inPn_1024_667).
    rewrite (Bid_eq piu_zz_inPn_1024_666).
    rewrite (Bid_eq piu_zz_inPn_1024_665).
    rewrite (Bid_eq piu_zz_inPn_1024_664).
    rewrite (Bid_eq piu_zz_inPn_1024_663).
    rewrite (Bid_eq piu_zz_inPn_1024_662).
    rewrite (Bid_eq piu_zz_inPn_1024_661).
    rewrite (Bid_eq piu_zz_inPn_1024_660).
    rewrite (Bid_eq piu_zz_inPn_1024_659).
    rewrite (Bid_eq piu_zz_inPn_1024_658).
    rewrite (Bid_eq piu_zz_inPn_1024_657).
    apply BidRefl.
Defined.

(* Block Hb87 : 16 factors at indices 641 to 656, segment start offset 640. *)
Lemma piu_zz_hb_1024_87 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 128%nat) 16%nat)
      (((if zz_in_Pn 1024 641%nat then Z.of_nat 641%nat else 1%Z) * ((if zz_in_Pn 1024 642%nat then Z.of_nat 642%nat else 1%Z) * ((if zz_in_Pn 1024 643%nat then Z.of_nat 643%nat else 1%Z) * ((if zz_in_Pn 1024 644%nat then Z.of_nat 644%nat else 1%Z) * ((if zz_in_Pn 1024 645%nat then Z.of_nat 645%nat else 1%Z) * ((if zz_in_Pn 1024 646%nat then Z.of_nat 646%nat else 1%Z) * ((if zz_in_Pn 1024 647%nat then Z.of_nat 647%nat else 1%Z) * ((if zz_in_Pn 1024 648%nat then Z.of_nat 648%nat else 1%Z) * ((if zz_in_Pn 1024 649%nat then Z.of_nat 649%nat else 1%Z) * ((if zz_in_Pn 1024 650%nat then Z.of_nat 650%nat else 1%Z) * ((if zz_in_Pn 1024 651%nat then Z.of_nat 651%nat else 1%Z) * ((if zz_in_Pn 1024 652%nat then Z.of_nat 652%nat else 1%Z) * ((if zz_in_Pn 1024 653%nat then Z.of_nat 653%nat else 1%Z) * ((if zz_in_Pn 1024 654%nat then Z.of_nat 654%nat else 1%Z) * ((if zz_in_Pn 1024 655%nat then Z.of_nat 655%nat else 1%Z) * (if zz_in_Pn 1024 656%nat then Z.of_nat 656%nat else 1%Z))))))))))))))))).
Proof.
    cbn [piu_zz_zprod_seg Nat.add].
    rewrite (Bid_eq piu_zz_inPn_1024_656).
    rewrite (Bid_eq piu_zz_inPn_1024_655).
    rewrite (Bid_eq piu_zz_inPn_1024_654).
    rewrite (Bid_eq piu_zz_inPn_1024_653).
    rewrite (Bid_eq piu_zz_inPn_1024_652).
    rewrite (Bid_eq piu_zz_inPn_1024_651).
    rewrite (Bid_eq piu_zz_inPn_1024_650).
    rewrite (Bid_eq piu_zz_inPn_1024_649).
    rewrite (Bid_eq piu_zz_inPn_1024_648).
    rewrite (Bid_eq piu_zz_inPn_1024_647).
    rewrite (Bid_eq piu_zz_inPn_1024_646).
    rewrite (Bid_eq piu_zz_inPn_1024_645).
    rewrite (Bid_eq piu_zz_inPn_1024_644).
    rewrite (Bid_eq piu_zz_inPn_1024_643).
    rewrite (Bid_eq piu_zz_inPn_1024_642).
    rewrite (Bid_eq piu_zz_inPn_1024_641).
    apply BidRefl.
Defined.

(* Block Hb88 : 16 factors at indices 625 to 640, segment start offset 624. *)
Lemma piu_zz_hb_1024_88 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 112%nat) 16%nat)
      (((if zz_in_Pn 1024 625%nat then Z.of_nat 625%nat else 1%Z) * ((if zz_in_Pn 1024 626%nat then Z.of_nat 626%nat else 1%Z) * ((if zz_in_Pn 1024 627%nat then Z.of_nat 627%nat else 1%Z) * ((if zz_in_Pn 1024 628%nat then Z.of_nat 628%nat else 1%Z) * ((if zz_in_Pn 1024 629%nat then Z.of_nat 629%nat else 1%Z) * ((if zz_in_Pn 1024 630%nat then Z.of_nat 630%nat else 1%Z) * ((if zz_in_Pn 1024 631%nat then Z.of_nat 631%nat else 1%Z) * ((if zz_in_Pn 1024 632%nat then Z.of_nat 632%nat else 1%Z) * ((if zz_in_Pn 1024 633%nat then Z.of_nat 633%nat else 1%Z) * ((if zz_in_Pn 1024 634%nat then Z.of_nat 634%nat else 1%Z) * ((if zz_in_Pn 1024 635%nat then Z.of_nat 635%nat else 1%Z) * ((if zz_in_Pn 1024 636%nat then Z.of_nat 636%nat else 1%Z) * ((if zz_in_Pn 1024 637%nat then Z.of_nat 637%nat else 1%Z) * ((if zz_in_Pn 1024 638%nat then Z.of_nat 638%nat else 1%Z) * ((if zz_in_Pn 1024 639%nat then Z.of_nat 639%nat else 1%Z) * (if zz_in_Pn 1024 640%nat then Z.of_nat 640%nat else 1%Z))))))))))))))))).
Proof.
    cbn [piu_zz_zprod_seg Nat.add].
    rewrite (Bid_eq piu_zz_inPn_1024_640).
    rewrite (Bid_eq piu_zz_inPn_1024_639).
    rewrite (Bid_eq piu_zz_inPn_1024_638).
    rewrite (Bid_eq piu_zz_inPn_1024_637).
    rewrite (Bid_eq piu_zz_inPn_1024_636).
    rewrite (Bid_eq piu_zz_inPn_1024_635).
    rewrite (Bid_eq piu_zz_inPn_1024_634).
    rewrite (Bid_eq piu_zz_inPn_1024_633).
    rewrite (Bid_eq piu_zz_inPn_1024_632).
    rewrite (Bid_eq piu_zz_inPn_1024_631).
    rewrite (Bid_eq piu_zz_inPn_1024_630).
    rewrite (Bid_eq piu_zz_inPn_1024_629).
    rewrite (Bid_eq piu_zz_inPn_1024_628).
    rewrite (Bid_eq piu_zz_inPn_1024_627).
    rewrite (Bid_eq piu_zz_inPn_1024_626).
    rewrite (Bid_eq piu_zz_inPn_1024_625).
    apply BidRefl.
Defined.

(* Block Hb89 : 16 factors at indices 609 to 624, segment start offset 608. *)
Lemma piu_zz_hb_1024_89 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 96%nat) 16%nat)
      (((if zz_in_Pn 1024 609%nat then Z.of_nat 609%nat else 1%Z) * ((if zz_in_Pn 1024 610%nat then Z.of_nat 610%nat else 1%Z) * ((if zz_in_Pn 1024 611%nat then Z.of_nat 611%nat else 1%Z) * ((if zz_in_Pn 1024 612%nat then Z.of_nat 612%nat else 1%Z) * ((if zz_in_Pn 1024 613%nat then Z.of_nat 613%nat else 1%Z) * ((if zz_in_Pn 1024 614%nat then Z.of_nat 614%nat else 1%Z) * ((if zz_in_Pn 1024 615%nat then Z.of_nat 615%nat else 1%Z) * ((if zz_in_Pn 1024 616%nat then Z.of_nat 616%nat else 1%Z) * ((if zz_in_Pn 1024 617%nat then Z.of_nat 617%nat else 1%Z) * ((if zz_in_Pn 1024 618%nat then Z.of_nat 618%nat else 1%Z) * ((if zz_in_Pn 1024 619%nat then Z.of_nat 619%nat else 1%Z) * ((if zz_in_Pn 1024 620%nat then Z.of_nat 620%nat else 1%Z) * ((if zz_in_Pn 1024 621%nat then Z.of_nat 621%nat else 1%Z) * ((if zz_in_Pn 1024 622%nat then Z.of_nat 622%nat else 1%Z) * ((if zz_in_Pn 1024 623%nat then Z.of_nat 623%nat else 1%Z) * (if zz_in_Pn 1024 624%nat then Z.of_nat 624%nat else 1%Z))))))))))))))))).
Proof.
    cbn [piu_zz_zprod_seg Nat.add].
    rewrite (Bid_eq piu_zz_inPn_1024_624).
    rewrite (Bid_eq piu_zz_inPn_1024_623).
    rewrite (Bid_eq piu_zz_inPn_1024_622).
    rewrite (Bid_eq piu_zz_inPn_1024_621).
    rewrite (Bid_eq piu_zz_inPn_1024_620).
    rewrite (Bid_eq piu_zz_inPn_1024_619).
    rewrite (Bid_eq piu_zz_inPn_1024_618).
    rewrite (Bid_eq piu_zz_inPn_1024_617).
    rewrite (Bid_eq piu_zz_inPn_1024_616).
    rewrite (Bid_eq piu_zz_inPn_1024_615).
    rewrite (Bid_eq piu_zz_inPn_1024_614).
    rewrite (Bid_eq piu_zz_inPn_1024_613).
    rewrite (Bid_eq piu_zz_inPn_1024_612).
    rewrite (Bid_eq piu_zz_inPn_1024_611).
    rewrite (Bid_eq piu_zz_inPn_1024_610).
    rewrite (Bid_eq piu_zz_inPn_1024_609).
    apply BidRefl.
Defined.

(* Block Hb90 : 16 factors at indices 593 to 608, segment start offset 592. *)
Lemma piu_zz_hb_1024_90 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 80%nat) 16%nat)
      (((if zz_in_Pn 1024 593%nat then Z.of_nat 593%nat else 1%Z) * ((if zz_in_Pn 1024 594%nat then Z.of_nat 594%nat else 1%Z) * ((if zz_in_Pn 1024 595%nat then Z.of_nat 595%nat else 1%Z) * ((if zz_in_Pn 1024 596%nat then Z.of_nat 596%nat else 1%Z) * ((if zz_in_Pn 1024 597%nat then Z.of_nat 597%nat else 1%Z) * ((if zz_in_Pn 1024 598%nat then Z.of_nat 598%nat else 1%Z) * ((if zz_in_Pn 1024 599%nat then Z.of_nat 599%nat else 1%Z) * ((if zz_in_Pn 1024 600%nat then Z.of_nat 600%nat else 1%Z) * ((if zz_in_Pn 1024 601%nat then Z.of_nat 601%nat else 1%Z) * ((if zz_in_Pn 1024 602%nat then Z.of_nat 602%nat else 1%Z) * ((if zz_in_Pn 1024 603%nat then Z.of_nat 603%nat else 1%Z) * ((if zz_in_Pn 1024 604%nat then Z.of_nat 604%nat else 1%Z) * ((if zz_in_Pn 1024 605%nat then Z.of_nat 605%nat else 1%Z) * ((if zz_in_Pn 1024 606%nat then Z.of_nat 606%nat else 1%Z) * ((if zz_in_Pn 1024 607%nat then Z.of_nat 607%nat else 1%Z) * (if zz_in_Pn 1024 608%nat then Z.of_nat 608%nat else 1%Z))))))))))))))))).
Proof.
    cbn [piu_zz_zprod_seg Nat.add].
    rewrite (Bid_eq piu_zz_inPn_1024_608).
    rewrite (Bid_eq piu_zz_inPn_1024_607).
    rewrite (Bid_eq piu_zz_inPn_1024_606).
    rewrite (Bid_eq piu_zz_inPn_1024_605).
    rewrite (Bid_eq piu_zz_inPn_1024_604).
    rewrite (Bid_eq piu_zz_inPn_1024_603).
    rewrite (Bid_eq piu_zz_inPn_1024_602).
    rewrite (Bid_eq piu_zz_inPn_1024_601).
    rewrite (Bid_eq piu_zz_inPn_1024_600).
    rewrite (Bid_eq piu_zz_inPn_1024_599).
    rewrite (Bid_eq piu_zz_inPn_1024_598).
    rewrite (Bid_eq piu_zz_inPn_1024_597).
    rewrite (Bid_eq piu_zz_inPn_1024_596).
    rewrite (Bid_eq piu_zz_inPn_1024_595).
    rewrite (Bid_eq piu_zz_inPn_1024_594).
    rewrite (Bid_eq piu_zz_inPn_1024_593).
    apply BidRefl.
Defined.

(* Block Hb91 : 16 factors at indices 577 to 592, segment start offset 576. *)
Lemma piu_zz_hb_1024_91 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 64%nat) 16%nat)
      (((if zz_in_Pn 1024 577%nat then Z.of_nat 577%nat else 1%Z) * ((if zz_in_Pn 1024 578%nat then Z.of_nat 578%nat else 1%Z) * ((if zz_in_Pn 1024 579%nat then Z.of_nat 579%nat else 1%Z) * ((if zz_in_Pn 1024 580%nat then Z.of_nat 580%nat else 1%Z) * ((if zz_in_Pn 1024 581%nat then Z.of_nat 581%nat else 1%Z) * ((if zz_in_Pn 1024 582%nat then Z.of_nat 582%nat else 1%Z) * ((if zz_in_Pn 1024 583%nat then Z.of_nat 583%nat else 1%Z) * ((if zz_in_Pn 1024 584%nat then Z.of_nat 584%nat else 1%Z) * ((if zz_in_Pn 1024 585%nat then Z.of_nat 585%nat else 1%Z) * ((if zz_in_Pn 1024 586%nat then Z.of_nat 586%nat else 1%Z) * ((if zz_in_Pn 1024 587%nat then Z.of_nat 587%nat else 1%Z) * ((if zz_in_Pn 1024 588%nat then Z.of_nat 588%nat else 1%Z) * ((if zz_in_Pn 1024 589%nat then Z.of_nat 589%nat else 1%Z) * ((if zz_in_Pn 1024 590%nat then Z.of_nat 590%nat else 1%Z) * ((if zz_in_Pn 1024 591%nat then Z.of_nat 591%nat else 1%Z) * (if zz_in_Pn 1024 592%nat then Z.of_nat 592%nat else 1%Z))))))))))))))))).
Proof.
    cbn [piu_zz_zprod_seg Nat.add].
    rewrite (Bid_eq piu_zz_inPn_1024_592).
    rewrite (Bid_eq piu_zz_inPn_1024_591).
    rewrite (Bid_eq piu_zz_inPn_1024_590).
    rewrite (Bid_eq piu_zz_inPn_1024_589).
    rewrite (Bid_eq piu_zz_inPn_1024_588).
    rewrite (Bid_eq piu_zz_inPn_1024_587).
    rewrite (Bid_eq piu_zz_inPn_1024_586).
    rewrite (Bid_eq piu_zz_inPn_1024_585).
    rewrite (Bid_eq piu_zz_inPn_1024_584).
    rewrite (Bid_eq piu_zz_inPn_1024_583).
    rewrite (Bid_eq piu_zz_inPn_1024_582).
    rewrite (Bid_eq piu_zz_inPn_1024_581).
    rewrite (Bid_eq piu_zz_inPn_1024_580).
    rewrite (Bid_eq piu_zz_inPn_1024_579).
    rewrite (Bid_eq piu_zz_inPn_1024_578).
    rewrite (Bid_eq piu_zz_inPn_1024_577).
    apply BidRefl.
Defined.

(* Block Hb92 : 16 factors at indices 561 to 576, segment start offset 560. *)
Lemma piu_zz_hb_1024_92 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 48%nat) 16%nat)
      (((if zz_in_Pn 1024 561%nat then Z.of_nat 561%nat else 1%Z) * ((if zz_in_Pn 1024 562%nat then Z.of_nat 562%nat else 1%Z) * ((if zz_in_Pn 1024 563%nat then Z.of_nat 563%nat else 1%Z) * ((if zz_in_Pn 1024 564%nat then Z.of_nat 564%nat else 1%Z) * ((if zz_in_Pn 1024 565%nat then Z.of_nat 565%nat else 1%Z) * ((if zz_in_Pn 1024 566%nat then Z.of_nat 566%nat else 1%Z) * ((if zz_in_Pn 1024 567%nat then Z.of_nat 567%nat else 1%Z) * ((if zz_in_Pn 1024 568%nat then Z.of_nat 568%nat else 1%Z) * ((if zz_in_Pn 1024 569%nat then Z.of_nat 569%nat else 1%Z) * ((if zz_in_Pn 1024 570%nat then Z.of_nat 570%nat else 1%Z) * ((if zz_in_Pn 1024 571%nat then Z.of_nat 571%nat else 1%Z) * ((if zz_in_Pn 1024 572%nat then Z.of_nat 572%nat else 1%Z) * ((if zz_in_Pn 1024 573%nat then Z.of_nat 573%nat else 1%Z) * ((if zz_in_Pn 1024 574%nat then Z.of_nat 574%nat else 1%Z) * ((if zz_in_Pn 1024 575%nat then Z.of_nat 575%nat else 1%Z) * (if zz_in_Pn 1024 576%nat then Z.of_nat 576%nat else 1%Z))))))))))))))))).
Proof.
    cbn [piu_zz_zprod_seg Nat.add].
    rewrite (Bid_eq piu_zz_inPn_1024_576).
    rewrite (Bid_eq piu_zz_inPn_1024_575).
    rewrite (Bid_eq piu_zz_inPn_1024_574).
    rewrite (Bid_eq piu_zz_inPn_1024_573).
    rewrite (Bid_eq piu_zz_inPn_1024_572).
    rewrite (Bid_eq piu_zz_inPn_1024_571).
    rewrite (Bid_eq piu_zz_inPn_1024_570).
    rewrite (Bid_eq piu_zz_inPn_1024_569).
    rewrite (Bid_eq piu_zz_inPn_1024_568).
    rewrite (Bid_eq piu_zz_inPn_1024_567).
    rewrite (Bid_eq piu_zz_inPn_1024_566).
    rewrite (Bid_eq piu_zz_inPn_1024_565).
    rewrite (Bid_eq piu_zz_inPn_1024_564).
    rewrite (Bid_eq piu_zz_inPn_1024_563).
    rewrite (Bid_eq piu_zz_inPn_1024_562).
    rewrite (Bid_eq piu_zz_inPn_1024_561).
    apply BidRefl.
Defined.

(* Block Hb93 : 16 factors at indices 545 to 560, segment start offset 544. *)
Lemma piu_zz_hb_1024_93 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 32%nat) 16%nat)
      (((if zz_in_Pn 1024 545%nat then Z.of_nat 545%nat else 1%Z) * ((if zz_in_Pn 1024 546%nat then Z.of_nat 546%nat else 1%Z) * ((if zz_in_Pn 1024 547%nat then Z.of_nat 547%nat else 1%Z) * ((if zz_in_Pn 1024 548%nat then Z.of_nat 548%nat else 1%Z) * ((if zz_in_Pn 1024 549%nat then Z.of_nat 549%nat else 1%Z) * ((if zz_in_Pn 1024 550%nat then Z.of_nat 550%nat else 1%Z) * ((if zz_in_Pn 1024 551%nat then Z.of_nat 551%nat else 1%Z) * ((if zz_in_Pn 1024 552%nat then Z.of_nat 552%nat else 1%Z) * ((if zz_in_Pn 1024 553%nat then Z.of_nat 553%nat else 1%Z) * ((if zz_in_Pn 1024 554%nat then Z.of_nat 554%nat else 1%Z) * ((if zz_in_Pn 1024 555%nat then Z.of_nat 555%nat else 1%Z) * ((if zz_in_Pn 1024 556%nat then Z.of_nat 556%nat else 1%Z) * ((if zz_in_Pn 1024 557%nat then Z.of_nat 557%nat else 1%Z) * ((if zz_in_Pn 1024 558%nat then Z.of_nat 558%nat else 1%Z) * ((if zz_in_Pn 1024 559%nat then Z.of_nat 559%nat else 1%Z) * (if zz_in_Pn 1024 560%nat then Z.of_nat 560%nat else 1%Z))))))))))))))))).
Proof.
    cbn [piu_zz_zprod_seg Nat.add].
    rewrite (Bid_eq piu_zz_inPn_1024_560).
    rewrite (Bid_eq piu_zz_inPn_1024_559).
    rewrite (Bid_eq piu_zz_inPn_1024_558).
    rewrite (Bid_eq piu_zz_inPn_1024_557).
    rewrite (Bid_eq piu_zz_inPn_1024_556).
    rewrite (Bid_eq piu_zz_inPn_1024_555).
    rewrite (Bid_eq piu_zz_inPn_1024_554).
    rewrite (Bid_eq piu_zz_inPn_1024_553).
    rewrite (Bid_eq piu_zz_inPn_1024_552).
    rewrite (Bid_eq piu_zz_inPn_1024_551).
    rewrite (Bid_eq piu_zz_inPn_1024_550).
    rewrite (Bid_eq piu_zz_inPn_1024_549).
    rewrite (Bid_eq piu_zz_inPn_1024_548).
    rewrite (Bid_eq piu_zz_inPn_1024_547).
    rewrite (Bid_eq piu_zz_inPn_1024_546).
    rewrite (Bid_eq piu_zz_inPn_1024_545).
    apply BidRefl.
Defined.

(* Block Hb94 : 16 factors at indices 529 to 544, segment start offset 528. *)
Lemma piu_zz_hb_1024_94 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 16%nat) 16%nat)
      (((if zz_in_Pn 1024 529%nat then Z.of_nat 529%nat else 1%Z) * ((if zz_in_Pn 1024 530%nat then Z.of_nat 530%nat else 1%Z) * ((if zz_in_Pn 1024 531%nat then Z.of_nat 531%nat else 1%Z) * ((if zz_in_Pn 1024 532%nat then Z.of_nat 532%nat else 1%Z) * ((if zz_in_Pn 1024 533%nat then Z.of_nat 533%nat else 1%Z) * ((if zz_in_Pn 1024 534%nat then Z.of_nat 534%nat else 1%Z) * ((if zz_in_Pn 1024 535%nat then Z.of_nat 535%nat else 1%Z) * ((if zz_in_Pn 1024 536%nat then Z.of_nat 536%nat else 1%Z) * ((if zz_in_Pn 1024 537%nat then Z.of_nat 537%nat else 1%Z) * ((if zz_in_Pn 1024 538%nat then Z.of_nat 538%nat else 1%Z) * ((if zz_in_Pn 1024 539%nat then Z.of_nat 539%nat else 1%Z) * ((if zz_in_Pn 1024 540%nat then Z.of_nat 540%nat else 1%Z) * ((if zz_in_Pn 1024 541%nat then Z.of_nat 541%nat else 1%Z) * ((if zz_in_Pn 1024 542%nat then Z.of_nat 542%nat else 1%Z) * ((if zz_in_Pn 1024 543%nat then Z.of_nat 543%nat else 1%Z) * (if zz_in_Pn 1024 544%nat then Z.of_nat 544%nat else 1%Z))))))))))))))))).
Proof.
    cbn [piu_zz_zprod_seg Nat.add].
    rewrite (Bid_eq piu_zz_inPn_1024_544).
    rewrite (Bid_eq piu_zz_inPn_1024_543).
    rewrite (Bid_eq piu_zz_inPn_1024_542).
    rewrite (Bid_eq piu_zz_inPn_1024_541).
    rewrite (Bid_eq piu_zz_inPn_1024_540).
    rewrite (Bid_eq piu_zz_inPn_1024_539).
    rewrite (Bid_eq piu_zz_inPn_1024_538).
    rewrite (Bid_eq piu_zz_inPn_1024_537).
    rewrite (Bid_eq piu_zz_inPn_1024_536).
    rewrite (Bid_eq piu_zz_inPn_1024_535).
    rewrite (Bid_eq piu_zz_inPn_1024_534).
    rewrite (Bid_eq piu_zz_inPn_1024_533).
    rewrite (Bid_eq piu_zz_inPn_1024_532).
    rewrite (Bid_eq piu_zz_inPn_1024_531).
    rewrite (Bid_eq piu_zz_inPn_1024_530).
    rewrite (Bid_eq piu_zz_inPn_1024_529).
    apply BidRefl.
Defined.

(* Block Hb95 : 16 factors at indices 513 to 528, segment start offset 512. *)
Lemma piu_zz_hb_1024_95 :
  Bid Z (piu_zz_zprod_seg 1024%nat 512%nat 16%nat)
      (((if zz_in_Pn 1024 513%nat then Z.of_nat 513%nat else 1%Z) * ((if zz_in_Pn 1024 514%nat then Z.of_nat 514%nat else 1%Z) * ((if zz_in_Pn 1024 515%nat then Z.of_nat 515%nat else 1%Z) * ((if zz_in_Pn 1024 516%nat then Z.of_nat 516%nat else 1%Z) * ((if zz_in_Pn 1024 517%nat then Z.of_nat 517%nat else 1%Z) * ((if zz_in_Pn 1024 518%nat then Z.of_nat 518%nat else 1%Z) * ((if zz_in_Pn 1024 519%nat then Z.of_nat 519%nat else 1%Z) * ((if zz_in_Pn 1024 520%nat then Z.of_nat 520%nat else 1%Z) * ((if zz_in_Pn 1024 521%nat then Z.of_nat 521%nat else 1%Z) * ((if zz_in_Pn 1024 522%nat then Z.of_nat 522%nat else 1%Z) * ((if zz_in_Pn 1024 523%nat then Z.of_nat 523%nat else 1%Z) * ((if zz_in_Pn 1024 524%nat then Z.of_nat 524%nat else 1%Z) * ((if zz_in_Pn 1024 525%nat then Z.of_nat 525%nat else 1%Z) * ((if zz_in_Pn 1024 526%nat then Z.of_nat 526%nat else 1%Z) * ((if zz_in_Pn 1024 527%nat then Z.of_nat 527%nat else 1%Z) * (if zz_in_Pn 1024 528%nat then Z.of_nat 528%nat else 1%Z))))))))))))))))).
Proof.
    cbn [piu_zz_zprod_seg Nat.add].
    rewrite (Bid_eq piu_zz_inPn_1024_528).
    rewrite (Bid_eq piu_zz_inPn_1024_527).
    rewrite (Bid_eq piu_zz_inPn_1024_526).
    rewrite (Bid_eq piu_zz_inPn_1024_525).
    rewrite (Bid_eq piu_zz_inPn_1024_524).
    rewrite (Bid_eq piu_zz_inPn_1024_523).
    rewrite (Bid_eq piu_zz_inPn_1024_522).
    rewrite (Bid_eq piu_zz_inPn_1024_521).
    rewrite (Bid_eq piu_zz_inPn_1024_520).
    rewrite (Bid_eq piu_zz_inPn_1024_519).
    rewrite (Bid_eq piu_zz_inPn_1024_518).
    rewrite (Bid_eq piu_zz_inPn_1024_517).
    rewrite (Bid_eq piu_zz_inPn_1024_516).
    rewrite (Bid_eq piu_zz_inPn_1024_515).
    rewrite (Bid_eq piu_zz_inPn_1024_514).
    rewrite (Bid_eq piu_zz_inPn_1024_513).
    apply BidRefl.
Defined.
