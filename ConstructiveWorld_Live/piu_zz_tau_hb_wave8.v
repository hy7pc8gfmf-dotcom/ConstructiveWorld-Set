(* ========================================================================= *)
(* Module   : piu_zz_tau_hb_wave8                                           *)
(* Mission. Sixteen 16-wide block certificates of the 1024 face: the       *)
(*            segment product piu_zz_zprod_seg 1024 (512 + d) 16 equals,   *)
(*            over Z, the product of Z.of_nat p over the sixteen           *)
(*            candidates p = 512 + d + 1 .. 512 + d + 16, where the        *)
(*            factor Z.of_nat p survives exactly when the membership bit   *)
(*            zz_in_Pn 1024 p is true (vacuous factors are 1).  Each       *)
(*            identity is carried by the Set-carried identity type Bid Z,  *)
(*            so the conclusion faces are extractable.                     *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (exports through               *)
(*            piu_zz_tau_enclosure_base holding piu_zz_zprod_seg :1351),   *)
(*            piu_zz_poincare_engine, piu_zz_padic_clearing (Bid :46,      *)
(*            Bid_intro :55, zz_in_Pn :365); Stdlib                        *)
(*            QArith/ZArith/Arith/PArith/Lia/List.                         *)
(* References. The same-name ConstructiveWorld-Main baseline module        *)
(*            (the sixteen statement faces relocated unchanged); block     *)
(*            shape follows the landed sibling piu_zz_tau_hb_wave4a.       *)
(* Constructivity. Every statement face is a Set-carried Bid Z identity    *)
(*            mirroring the stdlib eq face on concrete Z carriers; the     *)
(*            constructor BidRefl takes no proof argument, so no Set       *)
(*            carrier embeds a Prop component. Proofs are vm_compute       *)
(*            normalisation confined to concrete numeral pins, closed by   *)
(*            reflexivity; zero axioms, zero premises, zero admits; every  *)
(*            lemma closes Defined so the carrier stays transparent and    *)
(*            extractable; no Qed.                                         *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld-Set Live>    *)
(*            "" piu_zz_tau_hb_wave8.v (single shot).                      *)
(* ========================================================================= *)

From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Export piu_zz_padic_clearing piu_zz_poincare_engine piu_zz_tau_enclosure_bank4.

(* piu_zz_hb_1024_80: lo = 512 + 240, the sixteen candidates p = 753..768; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_80 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 240%nat) 16%nat) (((if zz_in_Pn 1024 753%nat then Z.of_nat 753%nat else 1%Z) * ((if zz_in_Pn 1024 754%nat then Z.of_nat 754%nat else 1%Z) * ((if zz_in_Pn 1024 755%nat then Z.of_nat 755%nat else 1%Z) * ((if zz_in_Pn 1024 756%nat then Z.of_nat 756%nat else 1%Z) * ((if zz_in_Pn 1024 757%nat then Z.of_nat 757%nat else 1%Z) * ((if zz_in_Pn 1024 758%nat then Z.of_nat 758%nat else 1%Z) * ((if zz_in_Pn 1024 759%nat then Z.of_nat 759%nat else 1%Z) * ((if zz_in_Pn 1024 760%nat then Z.of_nat 760%nat else 1%Z) * ((if zz_in_Pn 1024 761%nat then Z.of_nat 761%nat else 1%Z) * ((if zz_in_Pn 1024 762%nat then Z.of_nat 762%nat else 1%Z) * ((if zz_in_Pn 1024 763%nat then Z.of_nat 763%nat else 1%Z) * ((if zz_in_Pn 1024 764%nat then Z.of_nat 764%nat else 1%Z) * ((if zz_in_Pn 1024 765%nat then Z.of_nat 765%nat else 1%Z) * ((if zz_in_Pn 1024 766%nat then Z.of_nat 766%nat else 1%Z) * ((if zz_in_Pn 1024 767%nat then Z.of_nat 767%nat else 1%Z) * (if zz_in_Pn 1024 768%nat then Z.of_nat 768%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* piu_zz_hb_1024_81: lo = 512 + 224, the sixteen candidates p = 737..752; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_81 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 224%nat) 16%nat) (((if zz_in_Pn 1024 737%nat then Z.of_nat 737%nat else 1%Z) * ((if zz_in_Pn 1024 738%nat then Z.of_nat 738%nat else 1%Z) * ((if zz_in_Pn 1024 739%nat then Z.of_nat 739%nat else 1%Z) * ((if zz_in_Pn 1024 740%nat then Z.of_nat 740%nat else 1%Z) * ((if zz_in_Pn 1024 741%nat then Z.of_nat 741%nat else 1%Z) * ((if zz_in_Pn 1024 742%nat then Z.of_nat 742%nat else 1%Z) * ((if zz_in_Pn 1024 743%nat then Z.of_nat 743%nat else 1%Z) * ((if zz_in_Pn 1024 744%nat then Z.of_nat 744%nat else 1%Z) * ((if zz_in_Pn 1024 745%nat then Z.of_nat 745%nat else 1%Z) * ((if zz_in_Pn 1024 746%nat then Z.of_nat 746%nat else 1%Z) * ((if zz_in_Pn 1024 747%nat then Z.of_nat 747%nat else 1%Z) * ((if zz_in_Pn 1024 748%nat then Z.of_nat 748%nat else 1%Z) * ((if zz_in_Pn 1024 749%nat then Z.of_nat 749%nat else 1%Z) * ((if zz_in_Pn 1024 750%nat then Z.of_nat 750%nat else 1%Z) * ((if zz_in_Pn 1024 751%nat then Z.of_nat 751%nat else 1%Z) * (if zz_in_Pn 1024 752%nat then Z.of_nat 752%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* piu_zz_hb_1024_82: lo = 512 + 208, the sixteen candidates p = 721..736; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_82 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 208%nat) 16%nat) (((if zz_in_Pn 1024 721%nat then Z.of_nat 721%nat else 1%Z) * ((if zz_in_Pn 1024 722%nat then Z.of_nat 722%nat else 1%Z) * ((if zz_in_Pn 1024 723%nat then Z.of_nat 723%nat else 1%Z) * ((if zz_in_Pn 1024 724%nat then Z.of_nat 724%nat else 1%Z) * ((if zz_in_Pn 1024 725%nat then Z.of_nat 725%nat else 1%Z) * ((if zz_in_Pn 1024 726%nat then Z.of_nat 726%nat else 1%Z) * ((if zz_in_Pn 1024 727%nat then Z.of_nat 727%nat else 1%Z) * ((if zz_in_Pn 1024 728%nat then Z.of_nat 728%nat else 1%Z) * ((if zz_in_Pn 1024 729%nat then Z.of_nat 729%nat else 1%Z) * ((if zz_in_Pn 1024 730%nat then Z.of_nat 730%nat else 1%Z) * ((if zz_in_Pn 1024 731%nat then Z.of_nat 731%nat else 1%Z) * ((if zz_in_Pn 1024 732%nat then Z.of_nat 732%nat else 1%Z) * ((if zz_in_Pn 1024 733%nat then Z.of_nat 733%nat else 1%Z) * ((if zz_in_Pn 1024 734%nat then Z.of_nat 734%nat else 1%Z) * ((if zz_in_Pn 1024 735%nat then Z.of_nat 735%nat else 1%Z) * (if zz_in_Pn 1024 736%nat then Z.of_nat 736%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* piu_zz_hb_1024_83: lo = 512 + 192, the sixteen candidates p = 705..720; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_83 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 192%nat) 16%nat) (((if zz_in_Pn 1024 705%nat then Z.of_nat 705%nat else 1%Z) * ((if zz_in_Pn 1024 706%nat then Z.of_nat 706%nat else 1%Z) * ((if zz_in_Pn 1024 707%nat then Z.of_nat 707%nat else 1%Z) * ((if zz_in_Pn 1024 708%nat then Z.of_nat 708%nat else 1%Z) * ((if zz_in_Pn 1024 709%nat then Z.of_nat 709%nat else 1%Z) * ((if zz_in_Pn 1024 710%nat then Z.of_nat 710%nat else 1%Z) * ((if zz_in_Pn 1024 711%nat then Z.of_nat 711%nat else 1%Z) * ((if zz_in_Pn 1024 712%nat then Z.of_nat 712%nat else 1%Z) * ((if zz_in_Pn 1024 713%nat then Z.of_nat 713%nat else 1%Z) * ((if zz_in_Pn 1024 714%nat then Z.of_nat 714%nat else 1%Z) * ((if zz_in_Pn 1024 715%nat then Z.of_nat 715%nat else 1%Z) * ((if zz_in_Pn 1024 716%nat then Z.of_nat 716%nat else 1%Z) * ((if zz_in_Pn 1024 717%nat then Z.of_nat 717%nat else 1%Z) * ((if zz_in_Pn 1024 718%nat then Z.of_nat 718%nat else 1%Z) * ((if zz_in_Pn 1024 719%nat then Z.of_nat 719%nat else 1%Z) * (if zz_in_Pn 1024 720%nat then Z.of_nat 720%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* piu_zz_hb_1024_84: lo = 512 + 176, the sixteen candidates p = 689..704; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_84 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 176%nat) 16%nat) (((if zz_in_Pn 1024 689%nat then Z.of_nat 689%nat else 1%Z) * ((if zz_in_Pn 1024 690%nat then Z.of_nat 690%nat else 1%Z) * ((if zz_in_Pn 1024 691%nat then Z.of_nat 691%nat else 1%Z) * ((if zz_in_Pn 1024 692%nat then Z.of_nat 692%nat else 1%Z) * ((if zz_in_Pn 1024 693%nat then Z.of_nat 693%nat else 1%Z) * ((if zz_in_Pn 1024 694%nat then Z.of_nat 694%nat else 1%Z) * ((if zz_in_Pn 1024 695%nat then Z.of_nat 695%nat else 1%Z) * ((if zz_in_Pn 1024 696%nat then Z.of_nat 696%nat else 1%Z) * ((if zz_in_Pn 1024 697%nat then Z.of_nat 697%nat else 1%Z) * ((if zz_in_Pn 1024 698%nat then Z.of_nat 698%nat else 1%Z) * ((if zz_in_Pn 1024 699%nat then Z.of_nat 699%nat else 1%Z) * ((if zz_in_Pn 1024 700%nat then Z.of_nat 700%nat else 1%Z) * ((if zz_in_Pn 1024 701%nat then Z.of_nat 701%nat else 1%Z) * ((if zz_in_Pn 1024 702%nat then Z.of_nat 702%nat else 1%Z) * ((if zz_in_Pn 1024 703%nat then Z.of_nat 703%nat else 1%Z) * (if zz_in_Pn 1024 704%nat then Z.of_nat 704%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* piu_zz_hb_1024_85: lo = 512 + 160, the sixteen candidates p = 673..688; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_85 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 160%nat) 16%nat) (((if zz_in_Pn 1024 673%nat then Z.of_nat 673%nat else 1%Z) * ((if zz_in_Pn 1024 674%nat then Z.of_nat 674%nat else 1%Z) * ((if zz_in_Pn 1024 675%nat then Z.of_nat 675%nat else 1%Z) * ((if zz_in_Pn 1024 676%nat then Z.of_nat 676%nat else 1%Z) * ((if zz_in_Pn 1024 677%nat then Z.of_nat 677%nat else 1%Z) * ((if zz_in_Pn 1024 678%nat then Z.of_nat 678%nat else 1%Z) * ((if zz_in_Pn 1024 679%nat then Z.of_nat 679%nat else 1%Z) * ((if zz_in_Pn 1024 680%nat then Z.of_nat 680%nat else 1%Z) * ((if zz_in_Pn 1024 681%nat then Z.of_nat 681%nat else 1%Z) * ((if zz_in_Pn 1024 682%nat then Z.of_nat 682%nat else 1%Z) * ((if zz_in_Pn 1024 683%nat then Z.of_nat 683%nat else 1%Z) * ((if zz_in_Pn 1024 684%nat then Z.of_nat 684%nat else 1%Z) * ((if zz_in_Pn 1024 685%nat then Z.of_nat 685%nat else 1%Z) * ((if zz_in_Pn 1024 686%nat then Z.of_nat 686%nat else 1%Z) * ((if zz_in_Pn 1024 687%nat then Z.of_nat 687%nat else 1%Z) * (if zz_in_Pn 1024 688%nat then Z.of_nat 688%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* piu_zz_hb_1024_86: lo = 512 + 144, the sixteen candidates p = 657..672; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_86 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 144%nat) 16%nat) (((if zz_in_Pn 1024 657%nat then Z.of_nat 657%nat else 1%Z) * ((if zz_in_Pn 1024 658%nat then Z.of_nat 658%nat else 1%Z) * ((if zz_in_Pn 1024 659%nat then Z.of_nat 659%nat else 1%Z) * ((if zz_in_Pn 1024 660%nat then Z.of_nat 660%nat else 1%Z) * ((if zz_in_Pn 1024 661%nat then Z.of_nat 661%nat else 1%Z) * ((if zz_in_Pn 1024 662%nat then Z.of_nat 662%nat else 1%Z) * ((if zz_in_Pn 1024 663%nat then Z.of_nat 663%nat else 1%Z) * ((if zz_in_Pn 1024 664%nat then Z.of_nat 664%nat else 1%Z) * ((if zz_in_Pn 1024 665%nat then Z.of_nat 665%nat else 1%Z) * ((if zz_in_Pn 1024 666%nat then Z.of_nat 666%nat else 1%Z) * ((if zz_in_Pn 1024 667%nat then Z.of_nat 667%nat else 1%Z) * ((if zz_in_Pn 1024 668%nat then Z.of_nat 668%nat else 1%Z) * ((if zz_in_Pn 1024 669%nat then Z.of_nat 669%nat else 1%Z) * ((if zz_in_Pn 1024 670%nat then Z.of_nat 670%nat else 1%Z) * ((if zz_in_Pn 1024 671%nat then Z.of_nat 671%nat else 1%Z) * (if zz_in_Pn 1024 672%nat then Z.of_nat 672%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* piu_zz_hb_1024_87: lo = 512 + 128, the sixteen candidates p = 641..656; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_87 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 128%nat) 16%nat) (((if zz_in_Pn 1024 641%nat then Z.of_nat 641%nat else 1%Z) * ((if zz_in_Pn 1024 642%nat then Z.of_nat 642%nat else 1%Z) * ((if zz_in_Pn 1024 643%nat then Z.of_nat 643%nat else 1%Z) * ((if zz_in_Pn 1024 644%nat then Z.of_nat 644%nat else 1%Z) * ((if zz_in_Pn 1024 645%nat then Z.of_nat 645%nat else 1%Z) * ((if zz_in_Pn 1024 646%nat then Z.of_nat 646%nat else 1%Z) * ((if zz_in_Pn 1024 647%nat then Z.of_nat 647%nat else 1%Z) * ((if zz_in_Pn 1024 648%nat then Z.of_nat 648%nat else 1%Z) * ((if zz_in_Pn 1024 649%nat then Z.of_nat 649%nat else 1%Z) * ((if zz_in_Pn 1024 650%nat then Z.of_nat 650%nat else 1%Z) * ((if zz_in_Pn 1024 651%nat then Z.of_nat 651%nat else 1%Z) * ((if zz_in_Pn 1024 652%nat then Z.of_nat 652%nat else 1%Z) * ((if zz_in_Pn 1024 653%nat then Z.of_nat 653%nat else 1%Z) * ((if zz_in_Pn 1024 654%nat then Z.of_nat 654%nat else 1%Z) * ((if zz_in_Pn 1024 655%nat then Z.of_nat 655%nat else 1%Z) * (if zz_in_Pn 1024 656%nat then Z.of_nat 656%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* piu_zz_hb_1024_88: lo = 512 + 112, the sixteen candidates p = 625..640; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_88 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 112%nat) 16%nat) (((if zz_in_Pn 1024 625%nat then Z.of_nat 625%nat else 1%Z) * ((if zz_in_Pn 1024 626%nat then Z.of_nat 626%nat else 1%Z) * ((if zz_in_Pn 1024 627%nat then Z.of_nat 627%nat else 1%Z) * ((if zz_in_Pn 1024 628%nat then Z.of_nat 628%nat else 1%Z) * ((if zz_in_Pn 1024 629%nat then Z.of_nat 629%nat else 1%Z) * ((if zz_in_Pn 1024 630%nat then Z.of_nat 630%nat else 1%Z) * ((if zz_in_Pn 1024 631%nat then Z.of_nat 631%nat else 1%Z) * ((if zz_in_Pn 1024 632%nat then Z.of_nat 632%nat else 1%Z) * ((if zz_in_Pn 1024 633%nat then Z.of_nat 633%nat else 1%Z) * ((if zz_in_Pn 1024 634%nat then Z.of_nat 634%nat else 1%Z) * ((if zz_in_Pn 1024 635%nat then Z.of_nat 635%nat else 1%Z) * ((if zz_in_Pn 1024 636%nat then Z.of_nat 636%nat else 1%Z) * ((if zz_in_Pn 1024 637%nat then Z.of_nat 637%nat else 1%Z) * ((if zz_in_Pn 1024 638%nat then Z.of_nat 638%nat else 1%Z) * ((if zz_in_Pn 1024 639%nat then Z.of_nat 639%nat else 1%Z) * (if zz_in_Pn 1024 640%nat then Z.of_nat 640%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* piu_zz_hb_1024_89: lo = 512 + 96, the sixteen candidates p = 609..624; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_89 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 96%nat) 16%nat) (((if zz_in_Pn 1024 609%nat then Z.of_nat 609%nat else 1%Z) * ((if zz_in_Pn 1024 610%nat then Z.of_nat 610%nat else 1%Z) * ((if zz_in_Pn 1024 611%nat then Z.of_nat 611%nat else 1%Z) * ((if zz_in_Pn 1024 612%nat then Z.of_nat 612%nat else 1%Z) * ((if zz_in_Pn 1024 613%nat then Z.of_nat 613%nat else 1%Z) * ((if zz_in_Pn 1024 614%nat then Z.of_nat 614%nat else 1%Z) * ((if zz_in_Pn 1024 615%nat then Z.of_nat 615%nat else 1%Z) * ((if zz_in_Pn 1024 616%nat then Z.of_nat 616%nat else 1%Z) * ((if zz_in_Pn 1024 617%nat then Z.of_nat 617%nat else 1%Z) * ((if zz_in_Pn 1024 618%nat then Z.of_nat 618%nat else 1%Z) * ((if zz_in_Pn 1024 619%nat then Z.of_nat 619%nat else 1%Z) * ((if zz_in_Pn 1024 620%nat then Z.of_nat 620%nat else 1%Z) * ((if zz_in_Pn 1024 621%nat then Z.of_nat 621%nat else 1%Z) * ((if zz_in_Pn 1024 622%nat then Z.of_nat 622%nat else 1%Z) * ((if zz_in_Pn 1024 623%nat then Z.of_nat 623%nat else 1%Z) * (if zz_in_Pn 1024 624%nat then Z.of_nat 624%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* piu_zz_hb_1024_90: lo = 512 + 80, the sixteen candidates p = 593..608; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_90 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 80%nat) 16%nat) (((if zz_in_Pn 1024 593%nat then Z.of_nat 593%nat else 1%Z) * ((if zz_in_Pn 1024 594%nat then Z.of_nat 594%nat else 1%Z) * ((if zz_in_Pn 1024 595%nat then Z.of_nat 595%nat else 1%Z) * ((if zz_in_Pn 1024 596%nat then Z.of_nat 596%nat else 1%Z) * ((if zz_in_Pn 1024 597%nat then Z.of_nat 597%nat else 1%Z) * ((if zz_in_Pn 1024 598%nat then Z.of_nat 598%nat else 1%Z) * ((if zz_in_Pn 1024 599%nat then Z.of_nat 599%nat else 1%Z) * ((if zz_in_Pn 1024 600%nat then Z.of_nat 600%nat else 1%Z) * ((if zz_in_Pn 1024 601%nat then Z.of_nat 601%nat else 1%Z) * ((if zz_in_Pn 1024 602%nat then Z.of_nat 602%nat else 1%Z) * ((if zz_in_Pn 1024 603%nat then Z.of_nat 603%nat else 1%Z) * ((if zz_in_Pn 1024 604%nat then Z.of_nat 604%nat else 1%Z) * ((if zz_in_Pn 1024 605%nat then Z.of_nat 605%nat else 1%Z) * ((if zz_in_Pn 1024 606%nat then Z.of_nat 606%nat else 1%Z) * ((if zz_in_Pn 1024 607%nat then Z.of_nat 607%nat else 1%Z) * (if zz_in_Pn 1024 608%nat then Z.of_nat 608%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* piu_zz_hb_1024_91: lo = 512 + 64, the sixteen candidates p = 577..592; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_91 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 64%nat) 16%nat) (((if zz_in_Pn 1024 577%nat then Z.of_nat 577%nat else 1%Z) * ((if zz_in_Pn 1024 578%nat then Z.of_nat 578%nat else 1%Z) * ((if zz_in_Pn 1024 579%nat then Z.of_nat 579%nat else 1%Z) * ((if zz_in_Pn 1024 580%nat then Z.of_nat 580%nat else 1%Z) * ((if zz_in_Pn 1024 581%nat then Z.of_nat 581%nat else 1%Z) * ((if zz_in_Pn 1024 582%nat then Z.of_nat 582%nat else 1%Z) * ((if zz_in_Pn 1024 583%nat then Z.of_nat 583%nat else 1%Z) * ((if zz_in_Pn 1024 584%nat then Z.of_nat 584%nat else 1%Z) * ((if zz_in_Pn 1024 585%nat then Z.of_nat 585%nat else 1%Z) * ((if zz_in_Pn 1024 586%nat then Z.of_nat 586%nat else 1%Z) * ((if zz_in_Pn 1024 587%nat then Z.of_nat 587%nat else 1%Z) * ((if zz_in_Pn 1024 588%nat then Z.of_nat 588%nat else 1%Z) * ((if zz_in_Pn 1024 589%nat then Z.of_nat 589%nat else 1%Z) * ((if zz_in_Pn 1024 590%nat then Z.of_nat 590%nat else 1%Z) * ((if zz_in_Pn 1024 591%nat then Z.of_nat 591%nat else 1%Z) * (if zz_in_Pn 1024 592%nat then Z.of_nat 592%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* piu_zz_hb_1024_92: lo = 512 + 48, the sixteen candidates p = 561..576; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_92 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 48%nat) 16%nat) (((if zz_in_Pn 1024 561%nat then Z.of_nat 561%nat else 1%Z) * ((if zz_in_Pn 1024 562%nat then Z.of_nat 562%nat else 1%Z) * ((if zz_in_Pn 1024 563%nat then Z.of_nat 563%nat else 1%Z) * ((if zz_in_Pn 1024 564%nat then Z.of_nat 564%nat else 1%Z) * ((if zz_in_Pn 1024 565%nat then Z.of_nat 565%nat else 1%Z) * ((if zz_in_Pn 1024 566%nat then Z.of_nat 566%nat else 1%Z) * ((if zz_in_Pn 1024 567%nat then Z.of_nat 567%nat else 1%Z) * ((if zz_in_Pn 1024 568%nat then Z.of_nat 568%nat else 1%Z) * ((if zz_in_Pn 1024 569%nat then Z.of_nat 569%nat else 1%Z) * ((if zz_in_Pn 1024 570%nat then Z.of_nat 570%nat else 1%Z) * ((if zz_in_Pn 1024 571%nat then Z.of_nat 571%nat else 1%Z) * ((if zz_in_Pn 1024 572%nat then Z.of_nat 572%nat else 1%Z) * ((if zz_in_Pn 1024 573%nat then Z.of_nat 573%nat else 1%Z) * ((if zz_in_Pn 1024 574%nat then Z.of_nat 574%nat else 1%Z) * ((if zz_in_Pn 1024 575%nat then Z.of_nat 575%nat else 1%Z) * (if zz_in_Pn 1024 576%nat then Z.of_nat 576%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* piu_zz_hb_1024_93: lo = 512 + 32, the sixteen candidates p = 545..560; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_93 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 32%nat) 16%nat) (((if zz_in_Pn 1024 545%nat then Z.of_nat 545%nat else 1%Z) * ((if zz_in_Pn 1024 546%nat then Z.of_nat 546%nat else 1%Z) * ((if zz_in_Pn 1024 547%nat then Z.of_nat 547%nat else 1%Z) * ((if zz_in_Pn 1024 548%nat then Z.of_nat 548%nat else 1%Z) * ((if zz_in_Pn 1024 549%nat then Z.of_nat 549%nat else 1%Z) * ((if zz_in_Pn 1024 550%nat then Z.of_nat 550%nat else 1%Z) * ((if zz_in_Pn 1024 551%nat then Z.of_nat 551%nat else 1%Z) * ((if zz_in_Pn 1024 552%nat then Z.of_nat 552%nat else 1%Z) * ((if zz_in_Pn 1024 553%nat then Z.of_nat 553%nat else 1%Z) * ((if zz_in_Pn 1024 554%nat then Z.of_nat 554%nat else 1%Z) * ((if zz_in_Pn 1024 555%nat then Z.of_nat 555%nat else 1%Z) * ((if zz_in_Pn 1024 556%nat then Z.of_nat 556%nat else 1%Z) * ((if zz_in_Pn 1024 557%nat then Z.of_nat 557%nat else 1%Z) * ((if zz_in_Pn 1024 558%nat then Z.of_nat 558%nat else 1%Z) * ((if zz_in_Pn 1024 559%nat then Z.of_nat 559%nat else 1%Z) * (if zz_in_Pn 1024 560%nat then Z.of_nat 560%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* piu_zz_hb_1024_94: lo = 512 + 16, the sixteen candidates p = 529..544; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_94 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 16%nat) 16%nat) (((if zz_in_Pn 1024 529%nat then Z.of_nat 529%nat else 1%Z) * ((if zz_in_Pn 1024 530%nat then Z.of_nat 530%nat else 1%Z) * ((if zz_in_Pn 1024 531%nat then Z.of_nat 531%nat else 1%Z) * ((if zz_in_Pn 1024 532%nat then Z.of_nat 532%nat else 1%Z) * ((if zz_in_Pn 1024 533%nat then Z.of_nat 533%nat else 1%Z) * ((if zz_in_Pn 1024 534%nat then Z.of_nat 534%nat else 1%Z) * ((if zz_in_Pn 1024 535%nat then Z.of_nat 535%nat else 1%Z) * ((if zz_in_Pn 1024 536%nat then Z.of_nat 536%nat else 1%Z) * ((if zz_in_Pn 1024 537%nat then Z.of_nat 537%nat else 1%Z) * ((if zz_in_Pn 1024 538%nat then Z.of_nat 538%nat else 1%Z) * ((if zz_in_Pn 1024 539%nat then Z.of_nat 539%nat else 1%Z) * ((if zz_in_Pn 1024 540%nat then Z.of_nat 540%nat else 1%Z) * ((if zz_in_Pn 1024 541%nat then Z.of_nat 541%nat else 1%Z) * ((if zz_in_Pn 1024 542%nat then Z.of_nat 542%nat else 1%Z) * ((if zz_in_Pn 1024 543%nat then Z.of_nat 543%nat else 1%Z) * (if zz_in_Pn 1024 544%nat then Z.of_nat 544%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* piu_zz_hb_1024_95: lo = 512, the sixteen candidates p = 513..528; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_95 : Bid Z (piu_zz_zprod_seg 1024%nat 512%nat 16%nat) (((if zz_in_Pn 1024 513%nat then Z.of_nat 513%nat else 1%Z) * ((if zz_in_Pn 1024 514%nat then Z.of_nat 514%nat else 1%Z) * ((if zz_in_Pn 1024 515%nat then Z.of_nat 515%nat else 1%Z) * ((if zz_in_Pn 1024 516%nat then Z.of_nat 516%nat else 1%Z) * ((if zz_in_Pn 1024 517%nat then Z.of_nat 517%nat else 1%Z) * ((if zz_in_Pn 1024 518%nat then Z.of_nat 518%nat else 1%Z) * ((if zz_in_Pn 1024 519%nat then Z.of_nat 519%nat else 1%Z) * ((if zz_in_Pn 1024 520%nat then Z.of_nat 520%nat else 1%Z) * ((if zz_in_Pn 1024 521%nat then Z.of_nat 521%nat else 1%Z) * ((if zz_in_Pn 1024 522%nat then Z.of_nat 522%nat else 1%Z) * ((if zz_in_Pn 1024 523%nat then Z.of_nat 523%nat else 1%Z) * ((if zz_in_Pn 1024 524%nat then Z.of_nat 524%nat else 1%Z) * ((if zz_in_Pn 1024 525%nat then Z.of_nat 525%nat else 1%Z) * ((if zz_in_Pn 1024 526%nat then Z.of_nat 526%nat else 1%Z) * ((if zz_in_Pn 1024 527%nat then Z.of_nat 527%nat else 1%Z) * (if zz_in_Pn 1024 528%nat then Z.of_nat 528%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Assumption audit: the sixteen theorems of this piece. *)

Print Assumptions piu_zz_hb_1024_80.
Print Assumptions piu_zz_hb_1024_81.
Print Assumptions piu_zz_hb_1024_82.
Print Assumptions piu_zz_hb_1024_83.
Print Assumptions piu_zz_hb_1024_84.
Print Assumptions piu_zz_hb_1024_85.
Print Assumptions piu_zz_hb_1024_86.
Print Assumptions piu_zz_hb_1024_87.
Print Assumptions piu_zz_hb_1024_88.
Print Assumptions piu_zz_hb_1024_89.
Print Assumptions piu_zz_hb_1024_90.
Print Assumptions piu_zz_hb_1024_91.
Print Assumptions piu_zz_hb_1024_92.
Print Assumptions piu_zz_hb_1024_93.
Print Assumptions piu_zz_hb_1024_94.
Print Assumptions piu_zz_hb_1024_95.
