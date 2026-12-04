(* ========================================================================= *)
(* Module   : piu_zz_tau_hb_wave1                                           *)
(* Mission. Sixteen closed equalities over Z pinning, one by one, the      *)
(*            sixteen consecutive 16-factor product segments of the         *)
(*            n = 512 auxiliary product: each asserts                       *)
(*            piu_zz_zprod_seg 512 (512 + k) 16 = written product over      *)
(*            p = start .. start + 15, where each factor is                 *)
(*            Z.of_nat p when the boolean primality-window predicate        *)
(*            zz_in_Pn 512 p : bool evaluates to true, and 1%Z otherwise.   *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (Export chain down to           *)
(*            piu_zz_tau_enclosure_base for the fixpoint piu_zz_zprod_seg   *)
(*            and to piu_zz_tau_enclosure_bank1 for the evaluated           *)
(*            piu_zz_inPn_512_* boolean pins), piu_zz_padic_clearing        *)
(*            (boolean zz_in_Pn), piu_zz_poincare_engine; Stdlib            *)
(*            QArith/ZArith/Arith/PArith/Lia/List.                          *)
(* References. The sixteen statement faces are relocated byte-for-byte      *)
(*            from the source module piu_zz_tau_enclosure.v, zzPhi_512      *)
(*            section (there L103-L438), one lemma per segment identity.    *)
(* Constructivity. Every statement face is an equality between two closed   *)
(*            Z-valued terms; eq over Z is the only Prop occurrence and is  *)
(*            proof-irrelevant for extraction, so all sixteen conclusions   *)
(*            are Set-carrier extractable. The only in-carrier predicate,   *)
(*            zz_in_Pn, is boolean-valued (Set-carried decidable form), so  *)
(*            no Prop component sits inside the Set carrier. Each proof     *)
(*            discharges by vm_compute on the concrete numeric pin of its   *)
(*            segment; Qed closes only these pure Prop equality bridges;    *)
(*            no axioms, no admits, no classical logic in this module.      *)
(* Build. rocq c -native-compiler no -q -Q <tree root> ""                  *)
(*            piu_zz_tau_hb_wave1.v                                         *)
(* ========================================================================= *)
Require Export piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Lemma piu_zz_hb_512_0 : piu_zz_zprod_seg 512%nat (512%nat + 496%nat) 16%nat = ((if zz_in_Pn 512 1009%nat then Z.of_nat 1009%nat else 1%Z) * ((if zz_in_Pn 512 1010%nat then Z.of_nat 1010%nat else 1%Z) * ((if zz_in_Pn 512 1011%nat then Z.of_nat 1011%nat else 1%Z) * ((if zz_in_Pn 512 1012%nat then Z.of_nat 1012%nat else 1%Z) * ((if zz_in_Pn 512 1013%nat then Z.of_nat 1013%nat else 1%Z) * ((if zz_in_Pn 512 1014%nat then Z.of_nat 1014%nat else 1%Z) * ((if zz_in_Pn 512 1015%nat then Z.of_nat 1015%nat else 1%Z) * ((if zz_in_Pn 512 1016%nat then Z.of_nat 1016%nat else 1%Z) * ((if zz_in_Pn 512 1017%nat then Z.of_nat 1017%nat else 1%Z) * ((if zz_in_Pn 512 1018%nat then Z.of_nat 1018%nat else 1%Z) * ((if zz_in_Pn 512 1019%nat then Z.of_nat 1019%nat else 1%Z) * ((if zz_in_Pn 512 1020%nat then Z.of_nat 1020%nat else 1%Z) * ((if zz_in_Pn 512 1021%nat then Z.of_nat 1021%nat else 1%Z) * ((if zz_in_Pn 512 1022%nat then Z.of_nat 1022%nat else 1%Z) * ((if zz_in_Pn 512 1023%nat then Z.of_nat 1023%nat else 1%Z) * (if zz_in_Pn 512 1024%nat then Z.of_nat 1024%nat else 1%Z)))))))))))))))).
Proof.
  vm_compute. reflexivity.
Qed.

Lemma piu_zz_hb_512_1 : piu_zz_zprod_seg 512%nat (512%nat + 480%nat) 16%nat = ((if zz_in_Pn 512 993%nat then Z.of_nat 993%nat else 1%Z) * ((if zz_in_Pn 512 994%nat then Z.of_nat 994%nat else 1%Z) * ((if zz_in_Pn 512 995%nat then Z.of_nat 995%nat else 1%Z) * ((if zz_in_Pn 512 996%nat then Z.of_nat 996%nat else 1%Z) * ((if zz_in_Pn 512 997%nat then Z.of_nat 997%nat else 1%Z) * ((if zz_in_Pn 512 998%nat then Z.of_nat 998%nat else 1%Z) * ((if zz_in_Pn 512 999%nat then Z.of_nat 999%nat else 1%Z) * ((if zz_in_Pn 512 1000%nat then Z.of_nat 1000%nat else 1%Z) * ((if zz_in_Pn 512 1001%nat then Z.of_nat 1001%nat else 1%Z) * ((if zz_in_Pn 512 1002%nat then Z.of_nat 1002%nat else 1%Z) * ((if zz_in_Pn 512 1003%nat then Z.of_nat 1003%nat else 1%Z) * ((if zz_in_Pn 512 1004%nat then Z.of_nat 1004%nat else 1%Z) * ((if zz_in_Pn 512 1005%nat then Z.of_nat 1005%nat else 1%Z) * ((if zz_in_Pn 512 1006%nat then Z.of_nat 1006%nat else 1%Z) * ((if zz_in_Pn 512 1007%nat then Z.of_nat 1007%nat else 1%Z) * (if zz_in_Pn 512 1008%nat then Z.of_nat 1008%nat else 1%Z)))))))))))))))).
Proof.
  vm_compute. reflexivity.
Qed.

Lemma piu_zz_hb_512_2 : piu_zz_zprod_seg 512%nat (512%nat + 464%nat) 16%nat = ((if zz_in_Pn 512 977%nat then Z.of_nat 977%nat else 1%Z) * ((if zz_in_Pn 512 978%nat then Z.of_nat 978%nat else 1%Z) * ((if zz_in_Pn 512 979%nat then Z.of_nat 979%nat else 1%Z) * ((if zz_in_Pn 512 980%nat then Z.of_nat 980%nat else 1%Z) * ((if zz_in_Pn 512 981%nat then Z.of_nat 981%nat else 1%Z) * ((if zz_in_Pn 512 982%nat then Z.of_nat 982%nat else 1%Z) * ((if zz_in_Pn 512 983%nat then Z.of_nat 983%nat else 1%Z) * ((if zz_in_Pn 512 984%nat then Z.of_nat 984%nat else 1%Z) * ((if zz_in_Pn 512 985%nat then Z.of_nat 985%nat else 1%Z) * ((if zz_in_Pn 512 986%nat then Z.of_nat 986%nat else 1%Z) * ((if zz_in_Pn 512 987%nat then Z.of_nat 987%nat else 1%Z) * ((if zz_in_Pn 512 988%nat then Z.of_nat 988%nat else 1%Z) * ((if zz_in_Pn 512 989%nat then Z.of_nat 989%nat else 1%Z) * ((if zz_in_Pn 512 990%nat then Z.of_nat 990%nat else 1%Z) * ((if zz_in_Pn 512 991%nat then Z.of_nat 991%nat else 1%Z) * (if zz_in_Pn 512 992%nat then Z.of_nat 992%nat else 1%Z)))))))))))))))).
Proof.
  vm_compute. reflexivity.
Qed.

Lemma piu_zz_hb_512_3 : piu_zz_zprod_seg 512%nat (512%nat + 448%nat) 16%nat = ((if zz_in_Pn 512 961%nat then Z.of_nat 961%nat else 1%Z) * ((if zz_in_Pn 512 962%nat then Z.of_nat 962%nat else 1%Z) * ((if zz_in_Pn 512 963%nat then Z.of_nat 963%nat else 1%Z) * ((if zz_in_Pn 512 964%nat then Z.of_nat 964%nat else 1%Z) * ((if zz_in_Pn 512 965%nat then Z.of_nat 965%nat else 1%Z) * ((if zz_in_Pn 512 966%nat then Z.of_nat 966%nat else 1%Z) * ((if zz_in_Pn 512 967%nat then Z.of_nat 967%nat else 1%Z) * ((if zz_in_Pn 512 968%nat then Z.of_nat 968%nat else 1%Z) * ((if zz_in_Pn 512 969%nat then Z.of_nat 969%nat else 1%Z) * ((if zz_in_Pn 512 970%nat then Z.of_nat 970%nat else 1%Z) * ((if zz_in_Pn 512 971%nat then Z.of_nat 971%nat else 1%Z) * ((if zz_in_Pn 512 972%nat then Z.of_nat 972%nat else 1%Z) * ((if zz_in_Pn 512 973%nat then Z.of_nat 973%nat else 1%Z) * ((if zz_in_Pn 512 974%nat then Z.of_nat 974%nat else 1%Z) * ((if zz_in_Pn 512 975%nat then Z.of_nat 975%nat else 1%Z) * (if zz_in_Pn 512 976%nat then Z.of_nat 976%nat else 1%Z)))))))))))))))).
Proof.
  vm_compute. reflexivity.
Qed.

Lemma piu_zz_hb_512_4 : piu_zz_zprod_seg 512%nat (512%nat + 432%nat) 16%nat = ((if zz_in_Pn 512 945%nat then Z.of_nat 945%nat else 1%Z) * ((if zz_in_Pn 512 946%nat then Z.of_nat 946%nat else 1%Z) * ((if zz_in_Pn 512 947%nat then Z.of_nat 947%nat else 1%Z) * ((if zz_in_Pn 512 948%nat then Z.of_nat 948%nat else 1%Z) * ((if zz_in_Pn 512 949%nat then Z.of_nat 949%nat else 1%Z) * ((if zz_in_Pn 512 950%nat then Z.of_nat 950%nat else 1%Z) * ((if zz_in_Pn 512 951%nat then Z.of_nat 951%nat else 1%Z) * ((if zz_in_Pn 512 952%nat then Z.of_nat 952%nat else 1%Z) * ((if zz_in_Pn 512 953%nat then Z.of_nat 953%nat else 1%Z) * ((if zz_in_Pn 512 954%nat then Z.of_nat 954%nat else 1%Z) * ((if zz_in_Pn 512 955%nat then Z.of_nat 955%nat else 1%Z) * ((if zz_in_Pn 512 956%nat then Z.of_nat 956%nat else 1%Z) * ((if zz_in_Pn 512 957%nat then Z.of_nat 957%nat else 1%Z) * ((if zz_in_Pn 512 958%nat then Z.of_nat 958%nat else 1%Z) * ((if zz_in_Pn 512 959%nat then Z.of_nat 959%nat else 1%Z) * (if zz_in_Pn 512 960%nat then Z.of_nat 960%nat else 1%Z)))))))))))))))).
Proof.
  vm_compute. reflexivity.
Qed.

Lemma piu_zz_hb_512_5 : piu_zz_zprod_seg 512%nat (512%nat + 416%nat) 16%nat = ((if zz_in_Pn 512 929%nat then Z.of_nat 929%nat else 1%Z) * ((if zz_in_Pn 512 930%nat then Z.of_nat 930%nat else 1%Z) * ((if zz_in_Pn 512 931%nat then Z.of_nat 931%nat else 1%Z) * ((if zz_in_Pn 512 932%nat then Z.of_nat 932%nat else 1%Z) * ((if zz_in_Pn 512 933%nat then Z.of_nat 933%nat else 1%Z) * ((if zz_in_Pn 512 934%nat then Z.of_nat 934%nat else 1%Z) * ((if zz_in_Pn 512 935%nat then Z.of_nat 935%nat else 1%Z) * ((if zz_in_Pn 512 936%nat then Z.of_nat 936%nat else 1%Z) * ((if zz_in_Pn 512 937%nat then Z.of_nat 937%nat else 1%Z) * ((if zz_in_Pn 512 938%nat then Z.of_nat 938%nat else 1%Z) * ((if zz_in_Pn 512 939%nat then Z.of_nat 939%nat else 1%Z) * ((if zz_in_Pn 512 940%nat then Z.of_nat 940%nat else 1%Z) * ((if zz_in_Pn 512 941%nat then Z.of_nat 941%nat else 1%Z) * ((if zz_in_Pn 512 942%nat then Z.of_nat 942%nat else 1%Z) * ((if zz_in_Pn 512 943%nat then Z.of_nat 943%nat else 1%Z) * (if zz_in_Pn 512 944%nat then Z.of_nat 944%nat else 1%Z)))))))))))))))).
Proof.
  vm_compute. reflexivity.
Qed.

Lemma piu_zz_hb_512_6 : piu_zz_zprod_seg 512%nat (512%nat + 400%nat) 16%nat = ((if zz_in_Pn 512 913%nat then Z.of_nat 913%nat else 1%Z) * ((if zz_in_Pn 512 914%nat then Z.of_nat 914%nat else 1%Z) * ((if zz_in_Pn 512 915%nat then Z.of_nat 915%nat else 1%Z) * ((if zz_in_Pn 512 916%nat then Z.of_nat 916%nat else 1%Z) * ((if zz_in_Pn 512 917%nat then Z.of_nat 917%nat else 1%Z) * ((if zz_in_Pn 512 918%nat then Z.of_nat 918%nat else 1%Z) * ((if zz_in_Pn 512 919%nat then Z.of_nat 919%nat else 1%Z) * ((if zz_in_Pn 512 920%nat then Z.of_nat 920%nat else 1%Z) * ((if zz_in_Pn 512 921%nat then Z.of_nat 921%nat else 1%Z) * ((if zz_in_Pn 512 922%nat then Z.of_nat 922%nat else 1%Z) * ((if zz_in_Pn 512 923%nat then Z.of_nat 923%nat else 1%Z) * ((if zz_in_Pn 512 924%nat then Z.of_nat 924%nat else 1%Z) * ((if zz_in_Pn 512 925%nat then Z.of_nat 925%nat else 1%Z) * ((if zz_in_Pn 512 926%nat then Z.of_nat 926%nat else 1%Z) * ((if zz_in_Pn 512 927%nat then Z.of_nat 927%nat else 1%Z) * (if zz_in_Pn 512 928%nat then Z.of_nat 928%nat else 1%Z)))))))))))))))).
Proof.
  vm_compute. reflexivity.
Qed.

Lemma piu_zz_hb_512_7 : piu_zz_zprod_seg 512%nat (512%nat + 384%nat) 16%nat = ((if zz_in_Pn 512 897%nat then Z.of_nat 897%nat else 1%Z) * ((if zz_in_Pn 512 898%nat then Z.of_nat 898%nat else 1%Z) * ((if zz_in_Pn 512 899%nat then Z.of_nat 899%nat else 1%Z) * ((if zz_in_Pn 512 900%nat then Z.of_nat 900%nat else 1%Z) * ((if zz_in_Pn 512 901%nat then Z.of_nat 901%nat else 1%Z) * ((if zz_in_Pn 512 902%nat then Z.of_nat 902%nat else 1%Z) * ((if zz_in_Pn 512 903%nat then Z.of_nat 903%nat else 1%Z) * ((if zz_in_Pn 512 904%nat then Z.of_nat 904%nat else 1%Z) * ((if zz_in_Pn 512 905%nat then Z.of_nat 905%nat else 1%Z) * ((if zz_in_Pn 512 906%nat then Z.of_nat 906%nat else 1%Z) * ((if zz_in_Pn 512 907%nat then Z.of_nat 907%nat else 1%Z) * ((if zz_in_Pn 512 908%nat then Z.of_nat 908%nat else 1%Z) * ((if zz_in_Pn 512 909%nat then Z.of_nat 909%nat else 1%Z) * ((if zz_in_Pn 512 910%nat then Z.of_nat 910%nat else 1%Z) * ((if zz_in_Pn 512 911%nat then Z.of_nat 911%nat else 1%Z) * (if zz_in_Pn 512 912%nat then Z.of_nat 912%nat else 1%Z)))))))))))))))).
Proof.
  vm_compute. reflexivity.
Qed.

Lemma piu_zz_hb_512_8 : piu_zz_zprod_seg 512%nat (512%nat + 368%nat) 16%nat = ((if zz_in_Pn 512 881%nat then Z.of_nat 881%nat else 1%Z) * ((if zz_in_Pn 512 882%nat then Z.of_nat 882%nat else 1%Z) * ((if zz_in_Pn 512 883%nat then Z.of_nat 883%nat else 1%Z) * ((if zz_in_Pn 512 884%nat then Z.of_nat 884%nat else 1%Z) * ((if zz_in_Pn 512 885%nat then Z.of_nat 885%nat else 1%Z) * ((if zz_in_Pn 512 886%nat then Z.of_nat 886%nat else 1%Z) * ((if zz_in_Pn 512 887%nat then Z.of_nat 887%nat else 1%Z) * ((if zz_in_Pn 512 888%nat then Z.of_nat 888%nat else 1%Z) * ((if zz_in_Pn 512 889%nat then Z.of_nat 889%nat else 1%Z) * ((if zz_in_Pn 512 890%nat then Z.of_nat 890%nat else 1%Z) * ((if zz_in_Pn 512 891%nat then Z.of_nat 891%nat else 1%Z) * ((if zz_in_Pn 512 892%nat then Z.of_nat 892%nat else 1%Z) * ((if zz_in_Pn 512 893%nat then Z.of_nat 893%nat else 1%Z) * ((if zz_in_Pn 512 894%nat then Z.of_nat 894%nat else 1%Z) * ((if zz_in_Pn 512 895%nat then Z.of_nat 895%nat else 1%Z) * (if zz_in_Pn 512 896%nat then Z.of_nat 896%nat else 1%Z)))))))))))))))).
Proof.
  vm_compute. reflexivity.
Qed.

Lemma piu_zz_hb_512_9 : piu_zz_zprod_seg 512%nat (512%nat + 352%nat) 16%nat = ((if zz_in_Pn 512 865%nat then Z.of_nat 865%nat else 1%Z) * ((if zz_in_Pn 512 866%nat then Z.of_nat 866%nat else 1%Z) * ((if zz_in_Pn 512 867%nat then Z.of_nat 867%nat else 1%Z) * ((if zz_in_Pn 512 868%nat then Z.of_nat 868%nat else 1%Z) * ((if zz_in_Pn 512 869%nat then Z.of_nat 869%nat else 1%Z) * ((if zz_in_Pn 512 870%nat then Z.of_nat 870%nat else 1%Z) * ((if zz_in_Pn 512 871%nat then Z.of_nat 871%nat else 1%Z) * ((if zz_in_Pn 512 872%nat then Z.of_nat 872%nat else 1%Z) * ((if zz_in_Pn 512 873%nat then Z.of_nat 873%nat else 1%Z) * ((if zz_in_Pn 512 874%nat then Z.of_nat 874%nat else 1%Z) * ((if zz_in_Pn 512 875%nat then Z.of_nat 875%nat else 1%Z) * ((if zz_in_Pn 512 876%nat then Z.of_nat 876%nat else 1%Z) * ((if zz_in_Pn 512 877%nat then Z.of_nat 877%nat else 1%Z) * ((if zz_in_Pn 512 878%nat then Z.of_nat 878%nat else 1%Z) * ((if zz_in_Pn 512 879%nat then Z.of_nat 879%nat else 1%Z) * (if zz_in_Pn 512 880%nat then Z.of_nat 880%nat else 1%Z)))))))))))))))).
Proof.
  vm_compute. reflexivity.
Qed.

Lemma piu_zz_hb_512_10 : piu_zz_zprod_seg 512%nat (512%nat + 336%nat) 16%nat = ((if zz_in_Pn 512 849%nat then Z.of_nat 849%nat else 1%Z) * ((if zz_in_Pn 512 850%nat then Z.of_nat 850%nat else 1%Z) * ((if zz_in_Pn 512 851%nat then Z.of_nat 851%nat else 1%Z) * ((if zz_in_Pn 512 852%nat then Z.of_nat 852%nat else 1%Z) * ((if zz_in_Pn 512 853%nat then Z.of_nat 853%nat else 1%Z) * ((if zz_in_Pn 512 854%nat then Z.of_nat 854%nat else 1%Z) * ((if zz_in_Pn 512 855%nat then Z.of_nat 855%nat else 1%Z) * ((if zz_in_Pn 512 856%nat then Z.of_nat 856%nat else 1%Z) * ((if zz_in_Pn 512 857%nat then Z.of_nat 857%nat else 1%Z) * ((if zz_in_Pn 512 858%nat then Z.of_nat 858%nat else 1%Z) * ((if zz_in_Pn 512 859%nat then Z.of_nat 859%nat else 1%Z) * ((if zz_in_Pn 512 860%nat then Z.of_nat 860%nat else 1%Z) * ((if zz_in_Pn 512 861%nat then Z.of_nat 861%nat else 1%Z) * ((if zz_in_Pn 512 862%nat then Z.of_nat 862%nat else 1%Z) * ((if zz_in_Pn 512 863%nat then Z.of_nat 863%nat else 1%Z) * (if zz_in_Pn 512 864%nat then Z.of_nat 864%nat else 1%Z)))))))))))))))).
Proof.
  vm_compute. reflexivity.
Qed.

Lemma piu_zz_hb_512_11 : piu_zz_zprod_seg 512%nat (512%nat + 320%nat) 16%nat = ((if zz_in_Pn 512 833%nat then Z.of_nat 833%nat else 1%Z) * ((if zz_in_Pn 512 834%nat then Z.of_nat 834%nat else 1%Z) * ((if zz_in_Pn 512 835%nat then Z.of_nat 835%nat else 1%Z) * ((if zz_in_Pn 512 836%nat then Z.of_nat 836%nat else 1%Z) * ((if zz_in_Pn 512 837%nat then Z.of_nat 837%nat else 1%Z) * ((if zz_in_Pn 512 838%nat then Z.of_nat 838%nat else 1%Z) * ((if zz_in_Pn 512 839%nat then Z.of_nat 839%nat else 1%Z) * ((if zz_in_Pn 512 840%nat then Z.of_nat 840%nat else 1%Z) * ((if zz_in_Pn 512 841%nat then Z.of_nat 841%nat else 1%Z) * ((if zz_in_Pn 512 842%nat then Z.of_nat 842%nat else 1%Z) * ((if zz_in_Pn 512 843%nat then Z.of_nat 843%nat else 1%Z) * ((if zz_in_Pn 512 844%nat then Z.of_nat 844%nat else 1%Z) * ((if zz_in_Pn 512 845%nat then Z.of_nat 845%nat else 1%Z) * ((if zz_in_Pn 512 846%nat then Z.of_nat 846%nat else 1%Z) * ((if zz_in_Pn 512 847%nat then Z.of_nat 847%nat else 1%Z) * (if zz_in_Pn 512 848%nat then Z.of_nat 848%nat else 1%Z)))))))))))))))).
Proof.
  vm_compute. reflexivity.
Qed.

Lemma piu_zz_hb_512_12 : piu_zz_zprod_seg 512%nat (512%nat + 304%nat) 16%nat = ((if zz_in_Pn 512 817%nat then Z.of_nat 817%nat else 1%Z) * ((if zz_in_Pn 512 818%nat then Z.of_nat 818%nat else 1%Z) * ((if zz_in_Pn 512 819%nat then Z.of_nat 819%nat else 1%Z) * ((if zz_in_Pn 512 820%nat then Z.of_nat 820%nat else 1%Z) * ((if zz_in_Pn 512 821%nat then Z.of_nat 821%nat else 1%Z) * ((if zz_in_Pn 512 822%nat then Z.of_nat 822%nat else 1%Z) * ((if zz_in_Pn 512 823%nat then Z.of_nat 823%nat else 1%Z) * ((if zz_in_Pn 512 824%nat then Z.of_nat 824%nat else 1%Z) * ((if zz_in_Pn 512 825%nat then Z.of_nat 825%nat else 1%Z) * ((if zz_in_Pn 512 826%nat then Z.of_nat 826%nat else 1%Z) * ((if zz_in_Pn 512 827%nat then Z.of_nat 827%nat else 1%Z) * ((if zz_in_Pn 512 828%nat then Z.of_nat 828%nat else 1%Z) * ((if zz_in_Pn 512 829%nat then Z.of_nat 829%nat else 1%Z) * ((if zz_in_Pn 512 830%nat then Z.of_nat 830%nat else 1%Z) * ((if zz_in_Pn 512 831%nat then Z.of_nat 831%nat else 1%Z) * (if zz_in_Pn 512 832%nat then Z.of_nat 832%nat else 1%Z)))))))))))))))).
Proof.
  vm_compute. reflexivity.
Qed.

Lemma piu_zz_hb_512_13 : piu_zz_zprod_seg 512%nat (512%nat + 288%nat) 16%nat = ((if zz_in_Pn 512 801%nat then Z.of_nat 801%nat else 1%Z) * ((if zz_in_Pn 512 802%nat then Z.of_nat 802%nat else 1%Z) * ((if zz_in_Pn 512 803%nat then Z.of_nat 803%nat else 1%Z) * ((if zz_in_Pn 512 804%nat then Z.of_nat 804%nat else 1%Z) * ((if zz_in_Pn 512 805%nat then Z.of_nat 805%nat else 1%Z) * ((if zz_in_Pn 512 806%nat then Z.of_nat 806%nat else 1%Z) * ((if zz_in_Pn 512 807%nat then Z.of_nat 807%nat else 1%Z) * ((if zz_in_Pn 512 808%nat then Z.of_nat 808%nat else 1%Z) * ((if zz_in_Pn 512 809%nat then Z.of_nat 809%nat else 1%Z) * ((if zz_in_Pn 512 810%nat then Z.of_nat 810%nat else 1%Z) * ((if zz_in_Pn 512 811%nat then Z.of_nat 811%nat else 1%Z) * ((if zz_in_Pn 512 812%nat then Z.of_nat 812%nat else 1%Z) * ((if zz_in_Pn 512 813%nat then Z.of_nat 813%nat else 1%Z) * ((if zz_in_Pn 512 814%nat then Z.of_nat 814%nat else 1%Z) * ((if zz_in_Pn 512 815%nat then Z.of_nat 815%nat else 1%Z) * (if zz_in_Pn 512 816%nat then Z.of_nat 816%nat else 1%Z)))))))))))))))).
Proof.
  vm_compute. reflexivity.
Qed.

Lemma piu_zz_hb_512_14 : piu_zz_zprod_seg 512%nat (512%nat + 272%nat) 16%nat = ((if zz_in_Pn 512 785%nat then Z.of_nat 785%nat else 1%Z) * ((if zz_in_Pn 512 786%nat then Z.of_nat 786%nat else 1%Z) * ((if zz_in_Pn 512 787%nat then Z.of_nat 787%nat else 1%Z) * ((if zz_in_Pn 512 788%nat then Z.of_nat 788%nat else 1%Z) * ((if zz_in_Pn 512 789%nat then Z.of_nat 789%nat else 1%Z) * ((if zz_in_Pn 512 790%nat then Z.of_nat 790%nat else 1%Z) * ((if zz_in_Pn 512 791%nat then Z.of_nat 791%nat else 1%Z) * ((if zz_in_Pn 512 792%nat then Z.of_nat 792%nat else 1%Z) * ((if zz_in_Pn 512 793%nat then Z.of_nat 793%nat else 1%Z) * ((if zz_in_Pn 512 794%nat then Z.of_nat 794%nat else 1%Z) * ((if zz_in_Pn 512 795%nat then Z.of_nat 795%nat else 1%Z) * ((if zz_in_Pn 512 796%nat then Z.of_nat 796%nat else 1%Z) * ((if zz_in_Pn 512 797%nat then Z.of_nat 797%nat else 1%Z) * ((if zz_in_Pn 512 798%nat then Z.of_nat 798%nat else 1%Z) * ((if zz_in_Pn 512 799%nat then Z.of_nat 799%nat else 1%Z) * (if zz_in_Pn 512 800%nat then Z.of_nat 800%nat else 1%Z)))))))))))))))).
Proof.
  vm_compute. reflexivity.
Qed.

Lemma piu_zz_hb_512_15 : piu_zz_zprod_seg 512%nat (512%nat + 256%nat) 16%nat = ((if zz_in_Pn 512 769%nat then Z.of_nat 769%nat else 1%Z) * ((if zz_in_Pn 512 770%nat then Z.of_nat 770%nat else 1%Z) * ((if zz_in_Pn 512 771%nat then Z.of_nat 771%nat else 1%Z) * ((if zz_in_Pn 512 772%nat then Z.of_nat 772%nat else 1%Z) * ((if zz_in_Pn 512 773%nat then Z.of_nat 773%nat else 1%Z) * ((if zz_in_Pn 512 774%nat then Z.of_nat 774%nat else 1%Z) * ((if zz_in_Pn 512 775%nat then Z.of_nat 775%nat else 1%Z) * ((if zz_in_Pn 512 776%nat then Z.of_nat 776%nat else 1%Z) * ((if zz_in_Pn 512 777%nat then Z.of_nat 777%nat else 1%Z) * ((if zz_in_Pn 512 778%nat then Z.of_nat 778%nat else 1%Z) * ((if zz_in_Pn 512 779%nat then Z.of_nat 779%nat else 1%Z) * ((if zz_in_Pn 512 780%nat then Z.of_nat 780%nat else 1%Z) * ((if zz_in_Pn 512 781%nat then Z.of_nat 781%nat else 1%Z) * ((if zz_in_Pn 512 782%nat then Z.of_nat 782%nat else 1%Z) * ((if zz_in_Pn 512 783%nat then Z.of_nat 783%nat else 1%Z) * (if zz_in_Pn 512 784%nat then Z.of_nat 784%nat else 1%Z)))))))))))))))).
Proof.
  vm_compute. reflexivity.
Qed.

(* Assumption audit: one line per theorem of this module. *)

Print Assumptions piu_zz_hb_512_0.
Print Assumptions piu_zz_hb_512_1.
Print Assumptions piu_zz_hb_512_2.
Print Assumptions piu_zz_hb_512_3.
Print Assumptions piu_zz_hb_512_4.
Print Assumptions piu_zz_hb_512_5.
Print Assumptions piu_zz_hb_512_6.
Print Assumptions piu_zz_hb_512_7.
Print Assumptions piu_zz_hb_512_8.
Print Assumptions piu_zz_hb_512_9.
Print Assumptions piu_zz_hb_512_10.
Print Assumptions piu_zz_hb_512_11.
Print Assumptions piu_zz_hb_512_12.
Print Assumptions piu_zz_hb_512_13.
Print Assumptions piu_zz_hb_512_14.
Print Assumptions piu_zz_hb_512_15.
