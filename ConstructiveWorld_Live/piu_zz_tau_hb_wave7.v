(* ========================================================================= *)
(* Module   : piu_zz_tau_hb_wave7                                            *)
(* Mission. Sixteen closed integer identities for the 1024-section product  *)
(*   table of the phi enclosure: for each block start lo in                 *)
(*   {1008, 992, 976, 960, 944, 928, 912, 896, 880, 864, 848, 832, 816,     *)
(*   800, 784, 768} the segment product piu_zz_zprod_seg 1024 lo 16 equals  *)
(*   the product of the sixteen membership-weighted factors                 *)
(*   (if zz_in_Pn 1024 k then Z.of_nat k else 1); every indicator over      *)
(*   k = 769..1024 is false, so each block evaluates to 1.                  *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (export chain over banks 1-3    *)
(*   and the base), piu_zz_poincare_engine, piu_zz_padic_clearing, and      *)
(*   Stdlib QArith ZArith Arith PArith Lia List.                            *)
(* References. piu_zz_tau_enclosure.v, segment rows Hb64-Hb79 of the        *)
(*   1024-section product table (source lines L2363-L2698).                 *)
(* Constructivity. All conclusions live in Set as Bid on Z; proofs are      *)
(*   constructive, ending Defined; zero axioms, zero admits, no classical   *)
(*   extensions.                                                            *)
(* Build. rocq c -native-compiler no -q -Q <Set Live root> "" <stem>.v     *)
(* ========================================================================= *)
Require Export piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
(* Section 1. Rows Hb64-Hb67: block starts 1008, 992, 976, 960. *)
(* Row Hb64 | piu_zz_tau_enclosure.v L2363-L2383 | block lo = 1008, k = 1009..1024. *)
Lemma piu_zz_hb_1024_64 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 496%nat) 16%nat)
      ((if zz_in_Pn 1024 1009%nat then Z.of_nat 1009%nat else 1%Z) * ((if zz_in_Pn 1024 1010%nat then Z.of_nat 1010%nat else 1%Z) * ((if zz_in_Pn 1024 1011%nat then Z.of_nat 1011%nat else 1%Z) * ((if zz_in_Pn 1024 1012%nat then Z.of_nat 1012%nat else 1%Z) * ((if zz_in_Pn 1024 1013%nat then Z.of_nat 1013%nat else 1%Z) * ((if zz_in_Pn 1024 1014%nat then Z.of_nat 1014%nat else 1%Z) * ((if zz_in_Pn 1024 1015%nat then Z.of_nat 1015%nat else 1%Z) * ((if zz_in_Pn 1024 1016%nat then Z.of_nat 1016%nat else 1%Z) * ((if zz_in_Pn 1024 1017%nat then Z.of_nat 1017%nat else 1%Z) * ((if zz_in_Pn 1024 1018%nat then Z.of_nat 1018%nat else 1%Z) * ((if zz_in_Pn 1024 1019%nat then Z.of_nat 1019%nat else 1%Z) * ((if zz_in_Pn 1024 1020%nat then Z.of_nat 1020%nat else 1%Z) * ((if zz_in_Pn 1024 1021%nat then Z.of_nat 1021%nat else 1%Z) * ((if zz_in_Pn 1024 1022%nat then Z.of_nat 1022%nat else 1%Z) * ((if zz_in_Pn 1024 1023%nat then Z.of_nat 1023%nat else 1%Z) * (if zz_in_Pn 1024 1024%nat then Z.of_nat 1024%nat else 1%Z)))))))))))))))).
Proof.
  cbv beta iota zeta delta [piu_zz_zprod_seg Nat.add].
  pose proof (match piu_zz_inPn_1024_1024 in Bid _ _ y return zz_in_Pn 1024 1024 = y with | BidRefl _ _ => eq_refl end) as E1024.
  rewrite E1024.
  pose proof (match piu_zz_inPn_1024_1023 in Bid _ _ y return zz_in_Pn 1024 1023 = y with | BidRefl _ _ => eq_refl end) as E1023.
  rewrite E1023.
  pose proof (match piu_zz_inPn_1024_1022 in Bid _ _ y return zz_in_Pn 1024 1022 = y with | BidRefl _ _ => eq_refl end) as E1022.
  rewrite E1022.
  pose proof (match piu_zz_inPn_1024_1021 in Bid _ _ y return zz_in_Pn 1024 1021 = y with | BidRefl _ _ => eq_refl end) as E1021.
  rewrite E1021.
  pose proof (match piu_zz_inPn_1024_1020 in Bid _ _ y return zz_in_Pn 1024 1020 = y with | BidRefl _ _ => eq_refl end) as E1020.
  rewrite E1020.
  pose proof (match piu_zz_inPn_1024_1019 in Bid _ _ y return zz_in_Pn 1024 1019 = y with | BidRefl _ _ => eq_refl end) as E1019.
  rewrite E1019.
  pose proof (match piu_zz_inPn_1024_1018 in Bid _ _ y return zz_in_Pn 1024 1018 = y with | BidRefl _ _ => eq_refl end) as E1018.
  rewrite E1018.
  pose proof (match piu_zz_inPn_1024_1017 in Bid _ _ y return zz_in_Pn 1024 1017 = y with | BidRefl _ _ => eq_refl end) as E1017.
  rewrite E1017.
  pose proof (match piu_zz_inPn_1024_1016 in Bid _ _ y return zz_in_Pn 1024 1016 = y with | BidRefl _ _ => eq_refl end) as E1016.
  rewrite E1016.
  pose proof (match piu_zz_inPn_1024_1015 in Bid _ _ y return zz_in_Pn 1024 1015 = y with | BidRefl _ _ => eq_refl end) as E1015.
  rewrite E1015.
  pose proof (match piu_zz_inPn_1024_1014 in Bid _ _ y return zz_in_Pn 1024 1014 = y with | BidRefl _ _ => eq_refl end) as E1014.
  rewrite E1014.
  pose proof (match piu_zz_inPn_1024_1013 in Bid _ _ y return zz_in_Pn 1024 1013 = y with | BidRefl _ _ => eq_refl end) as E1013.
  rewrite E1013.
  pose proof (match piu_zz_inPn_1024_1012 in Bid _ _ y return zz_in_Pn 1024 1012 = y with | BidRefl _ _ => eq_refl end) as E1012.
  rewrite E1012.
  pose proof (match piu_zz_inPn_1024_1011 in Bid _ _ y return zz_in_Pn 1024 1011 = y with | BidRefl _ _ => eq_refl end) as E1011.
  rewrite E1011.
  pose proof (match piu_zz_inPn_1024_1010 in Bid _ _ y return zz_in_Pn 1024 1010 = y with | BidRefl _ _ => eq_refl end) as E1010.
  rewrite E1010.
  pose proof (match piu_zz_inPn_1024_1009 in Bid _ _ y return zz_in_Pn 1024 1009 = y with | BidRefl _ _ => eq_refl end) as E1009.
  rewrite E1009.
  apply BidRefl.
Defined.

(* Row Hb65 | piu_zz_tau_enclosure.v L2384-L2404 | block lo = 992, k = 993..1008. *)
Lemma piu_zz_hb_1024_65 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 480%nat) 16%nat)
      ((if zz_in_Pn 1024 993%nat then Z.of_nat 993%nat else 1%Z) * ((if zz_in_Pn 1024 994%nat then Z.of_nat 994%nat else 1%Z) * ((if zz_in_Pn 1024 995%nat then Z.of_nat 995%nat else 1%Z) * ((if zz_in_Pn 1024 996%nat then Z.of_nat 996%nat else 1%Z) * ((if zz_in_Pn 1024 997%nat then Z.of_nat 997%nat else 1%Z) * ((if zz_in_Pn 1024 998%nat then Z.of_nat 998%nat else 1%Z) * ((if zz_in_Pn 1024 999%nat then Z.of_nat 999%nat else 1%Z) * ((if zz_in_Pn 1024 1000%nat then Z.of_nat 1000%nat else 1%Z) * ((if zz_in_Pn 1024 1001%nat then Z.of_nat 1001%nat else 1%Z) * ((if zz_in_Pn 1024 1002%nat then Z.of_nat 1002%nat else 1%Z) * ((if zz_in_Pn 1024 1003%nat then Z.of_nat 1003%nat else 1%Z) * ((if zz_in_Pn 1024 1004%nat then Z.of_nat 1004%nat else 1%Z) * ((if zz_in_Pn 1024 1005%nat then Z.of_nat 1005%nat else 1%Z) * ((if zz_in_Pn 1024 1006%nat then Z.of_nat 1006%nat else 1%Z) * ((if zz_in_Pn 1024 1007%nat then Z.of_nat 1007%nat else 1%Z) * (if zz_in_Pn 1024 1008%nat then Z.of_nat 1008%nat else 1%Z)))))))))))))))).
Proof.
  cbv beta iota zeta delta [piu_zz_zprod_seg Nat.add].
  pose proof (match piu_zz_inPn_1024_1008 in Bid _ _ y return zz_in_Pn 1024 1008 = y with | BidRefl _ _ => eq_refl end) as E1008.
  rewrite E1008.
  pose proof (match piu_zz_inPn_1024_1007 in Bid _ _ y return zz_in_Pn 1024 1007 = y with | BidRefl _ _ => eq_refl end) as E1007.
  rewrite E1007.
  pose proof (match piu_zz_inPn_1024_1006 in Bid _ _ y return zz_in_Pn 1024 1006 = y with | BidRefl _ _ => eq_refl end) as E1006.
  rewrite E1006.
  pose proof (match piu_zz_inPn_1024_1005 in Bid _ _ y return zz_in_Pn 1024 1005 = y with | BidRefl _ _ => eq_refl end) as E1005.
  rewrite E1005.
  pose proof (match piu_zz_inPn_1024_1004 in Bid _ _ y return zz_in_Pn 1024 1004 = y with | BidRefl _ _ => eq_refl end) as E1004.
  rewrite E1004.
  pose proof (match piu_zz_inPn_1024_1003 in Bid _ _ y return zz_in_Pn 1024 1003 = y with | BidRefl _ _ => eq_refl end) as E1003.
  rewrite E1003.
  pose proof (match piu_zz_inPn_1024_1002 in Bid _ _ y return zz_in_Pn 1024 1002 = y with | BidRefl _ _ => eq_refl end) as E1002.
  rewrite E1002.
  pose proof (match piu_zz_inPn_1024_1001 in Bid _ _ y return zz_in_Pn 1024 1001 = y with | BidRefl _ _ => eq_refl end) as E1001.
  rewrite E1001.
  pose proof (match piu_zz_inPn_1024_1000 in Bid _ _ y return zz_in_Pn 1024 1000 = y with | BidRefl _ _ => eq_refl end) as E1000.
  rewrite E1000.
  pose proof (match piu_zz_inPn_1024_999 in Bid _ _ y return zz_in_Pn 1024 999 = y with | BidRefl _ _ => eq_refl end) as E999.
  rewrite E999.
  pose proof (match piu_zz_inPn_1024_998 in Bid _ _ y return zz_in_Pn 1024 998 = y with | BidRefl _ _ => eq_refl end) as E998.
  rewrite E998.
  pose proof (match piu_zz_inPn_1024_997 in Bid _ _ y return zz_in_Pn 1024 997 = y with | BidRefl _ _ => eq_refl end) as E997.
  rewrite E997.
  pose proof (match piu_zz_inPn_1024_996 in Bid _ _ y return zz_in_Pn 1024 996 = y with | BidRefl _ _ => eq_refl end) as E996.
  rewrite E996.
  pose proof (match piu_zz_inPn_1024_995 in Bid _ _ y return zz_in_Pn 1024 995 = y with | BidRefl _ _ => eq_refl end) as E995.
  rewrite E995.
  pose proof (match piu_zz_inPn_1024_994 in Bid _ _ y return zz_in_Pn 1024 994 = y with | BidRefl _ _ => eq_refl end) as E994.
  rewrite E994.
  pose proof (match piu_zz_inPn_1024_993 in Bid _ _ y return zz_in_Pn 1024 993 = y with | BidRefl _ _ => eq_refl end) as E993.
  rewrite E993.
  apply BidRefl.
Defined.

(* Row Hb66 | piu_zz_tau_enclosure.v L2405-L2425 | block lo = 976, k = 977..992. *)
Lemma piu_zz_hb_1024_66 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 464%nat) 16%nat)
      ((if zz_in_Pn 1024 977%nat then Z.of_nat 977%nat else 1%Z) * ((if zz_in_Pn 1024 978%nat then Z.of_nat 978%nat else 1%Z) * ((if zz_in_Pn 1024 979%nat then Z.of_nat 979%nat else 1%Z) * ((if zz_in_Pn 1024 980%nat then Z.of_nat 980%nat else 1%Z) * ((if zz_in_Pn 1024 981%nat then Z.of_nat 981%nat else 1%Z) * ((if zz_in_Pn 1024 982%nat then Z.of_nat 982%nat else 1%Z) * ((if zz_in_Pn 1024 983%nat then Z.of_nat 983%nat else 1%Z) * ((if zz_in_Pn 1024 984%nat then Z.of_nat 984%nat else 1%Z) * ((if zz_in_Pn 1024 985%nat then Z.of_nat 985%nat else 1%Z) * ((if zz_in_Pn 1024 986%nat then Z.of_nat 986%nat else 1%Z) * ((if zz_in_Pn 1024 987%nat then Z.of_nat 987%nat else 1%Z) * ((if zz_in_Pn 1024 988%nat then Z.of_nat 988%nat else 1%Z) * ((if zz_in_Pn 1024 989%nat then Z.of_nat 989%nat else 1%Z) * ((if zz_in_Pn 1024 990%nat then Z.of_nat 990%nat else 1%Z) * ((if zz_in_Pn 1024 991%nat then Z.of_nat 991%nat else 1%Z) * (if zz_in_Pn 1024 992%nat then Z.of_nat 992%nat else 1%Z)))))))))))))))).
Proof.
  cbv beta iota zeta delta [piu_zz_zprod_seg Nat.add].
  pose proof (match piu_zz_inPn_1024_992 in Bid _ _ y return zz_in_Pn 1024 992 = y with | BidRefl _ _ => eq_refl end) as E992.
  rewrite E992.
  pose proof (match piu_zz_inPn_1024_991 in Bid _ _ y return zz_in_Pn 1024 991 = y with | BidRefl _ _ => eq_refl end) as E991.
  rewrite E991.
  pose proof (match piu_zz_inPn_1024_990 in Bid _ _ y return zz_in_Pn 1024 990 = y with | BidRefl _ _ => eq_refl end) as E990.
  rewrite E990.
  pose proof (match piu_zz_inPn_1024_989 in Bid _ _ y return zz_in_Pn 1024 989 = y with | BidRefl _ _ => eq_refl end) as E989.
  rewrite E989.
  pose proof (match piu_zz_inPn_1024_988 in Bid _ _ y return zz_in_Pn 1024 988 = y with | BidRefl _ _ => eq_refl end) as E988.
  rewrite E988.
  pose proof (match piu_zz_inPn_1024_987 in Bid _ _ y return zz_in_Pn 1024 987 = y with | BidRefl _ _ => eq_refl end) as E987.
  rewrite E987.
  pose proof (match piu_zz_inPn_1024_986 in Bid _ _ y return zz_in_Pn 1024 986 = y with | BidRefl _ _ => eq_refl end) as E986.
  rewrite E986.
  pose proof (match piu_zz_inPn_1024_985 in Bid _ _ y return zz_in_Pn 1024 985 = y with | BidRefl _ _ => eq_refl end) as E985.
  rewrite E985.
  pose proof (match piu_zz_inPn_1024_984 in Bid _ _ y return zz_in_Pn 1024 984 = y with | BidRefl _ _ => eq_refl end) as E984.
  rewrite E984.
  pose proof (match piu_zz_inPn_1024_983 in Bid _ _ y return zz_in_Pn 1024 983 = y with | BidRefl _ _ => eq_refl end) as E983.
  rewrite E983.
  pose proof (match piu_zz_inPn_1024_982 in Bid _ _ y return zz_in_Pn 1024 982 = y with | BidRefl _ _ => eq_refl end) as E982.
  rewrite E982.
  pose proof (match piu_zz_inPn_1024_981 in Bid _ _ y return zz_in_Pn 1024 981 = y with | BidRefl _ _ => eq_refl end) as E981.
  rewrite E981.
  pose proof (match piu_zz_inPn_1024_980 in Bid _ _ y return zz_in_Pn 1024 980 = y with | BidRefl _ _ => eq_refl end) as E980.
  rewrite E980.
  pose proof (match piu_zz_inPn_1024_979 in Bid _ _ y return zz_in_Pn 1024 979 = y with | BidRefl _ _ => eq_refl end) as E979.
  rewrite E979.
  pose proof (match piu_zz_inPn_1024_978 in Bid _ _ y return zz_in_Pn 1024 978 = y with | BidRefl _ _ => eq_refl end) as E978.
  rewrite E978.
  pose proof (match piu_zz_inPn_1024_977 in Bid _ _ y return zz_in_Pn 1024 977 = y with | BidRefl _ _ => eq_refl end) as E977.
  rewrite E977.
  apply BidRefl.
Defined.

(* Row Hb67 | piu_zz_tau_enclosure.v L2426-L2446 | block lo = 960, k = 961..976. *)
Lemma piu_zz_hb_1024_67 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 448%nat) 16%nat)
      ((if zz_in_Pn 1024 961%nat then Z.of_nat 961%nat else 1%Z) * ((if zz_in_Pn 1024 962%nat then Z.of_nat 962%nat else 1%Z) * ((if zz_in_Pn 1024 963%nat then Z.of_nat 963%nat else 1%Z) * ((if zz_in_Pn 1024 964%nat then Z.of_nat 964%nat else 1%Z) * ((if zz_in_Pn 1024 965%nat then Z.of_nat 965%nat else 1%Z) * ((if zz_in_Pn 1024 966%nat then Z.of_nat 966%nat else 1%Z) * ((if zz_in_Pn 1024 967%nat then Z.of_nat 967%nat else 1%Z) * ((if zz_in_Pn 1024 968%nat then Z.of_nat 968%nat else 1%Z) * ((if zz_in_Pn 1024 969%nat then Z.of_nat 969%nat else 1%Z) * ((if zz_in_Pn 1024 970%nat then Z.of_nat 970%nat else 1%Z) * ((if zz_in_Pn 1024 971%nat then Z.of_nat 971%nat else 1%Z) * ((if zz_in_Pn 1024 972%nat then Z.of_nat 972%nat else 1%Z) * ((if zz_in_Pn 1024 973%nat then Z.of_nat 973%nat else 1%Z) * ((if zz_in_Pn 1024 974%nat then Z.of_nat 974%nat else 1%Z) * ((if zz_in_Pn 1024 975%nat then Z.of_nat 975%nat else 1%Z) * (if zz_in_Pn 1024 976%nat then Z.of_nat 976%nat else 1%Z)))))))))))))))).
Proof.
  cbv beta iota zeta delta [piu_zz_zprod_seg Nat.add].
  pose proof (match piu_zz_inPn_1024_976 in Bid _ _ y return zz_in_Pn 1024 976 = y with | BidRefl _ _ => eq_refl end) as E976.
  rewrite E976.
  pose proof (match piu_zz_inPn_1024_975 in Bid _ _ y return zz_in_Pn 1024 975 = y with | BidRefl _ _ => eq_refl end) as E975.
  rewrite E975.
  pose proof (match piu_zz_inPn_1024_974 in Bid _ _ y return zz_in_Pn 1024 974 = y with | BidRefl _ _ => eq_refl end) as E974.
  rewrite E974.
  pose proof (match piu_zz_inPn_1024_973 in Bid _ _ y return zz_in_Pn 1024 973 = y with | BidRefl _ _ => eq_refl end) as E973.
  rewrite E973.
  pose proof (match piu_zz_inPn_1024_972 in Bid _ _ y return zz_in_Pn 1024 972 = y with | BidRefl _ _ => eq_refl end) as E972.
  rewrite E972.
  pose proof (match piu_zz_inPn_1024_971 in Bid _ _ y return zz_in_Pn 1024 971 = y with | BidRefl _ _ => eq_refl end) as E971.
  rewrite E971.
  pose proof (match piu_zz_inPn_1024_970 in Bid _ _ y return zz_in_Pn 1024 970 = y with | BidRefl _ _ => eq_refl end) as E970.
  rewrite E970.
  pose proof (match piu_zz_inPn_1024_969 in Bid _ _ y return zz_in_Pn 1024 969 = y with | BidRefl _ _ => eq_refl end) as E969.
  rewrite E969.
  pose proof (match piu_zz_inPn_1024_968 in Bid _ _ y return zz_in_Pn 1024 968 = y with | BidRefl _ _ => eq_refl end) as E968.
  rewrite E968.
  pose proof (match piu_zz_inPn_1024_967 in Bid _ _ y return zz_in_Pn 1024 967 = y with | BidRefl _ _ => eq_refl end) as E967.
  rewrite E967.
  pose proof (match piu_zz_inPn_1024_966 in Bid _ _ y return zz_in_Pn 1024 966 = y with | BidRefl _ _ => eq_refl end) as E966.
  rewrite E966.
  pose proof (match piu_zz_inPn_1024_965 in Bid _ _ y return zz_in_Pn 1024 965 = y with | BidRefl _ _ => eq_refl end) as E965.
  rewrite E965.
  pose proof (match piu_zz_inPn_1024_964 in Bid _ _ y return zz_in_Pn 1024 964 = y with | BidRefl _ _ => eq_refl end) as E964.
  rewrite E964.
  pose proof (match piu_zz_inPn_1024_963 in Bid _ _ y return zz_in_Pn 1024 963 = y with | BidRefl _ _ => eq_refl end) as E963.
  rewrite E963.
  pose proof (match piu_zz_inPn_1024_962 in Bid _ _ y return zz_in_Pn 1024 962 = y with | BidRefl _ _ => eq_refl end) as E962.
  rewrite E962.
  pose proof (match piu_zz_inPn_1024_961 in Bid _ _ y return zz_in_Pn 1024 961 = y with | BidRefl _ _ => eq_refl end) as E961.
  rewrite E961.
  apply BidRefl.
Defined.

(* Section 2. Rows Hb68-Hb71: block starts 944, 928, 912, 896. *)
(* Row Hb68 | piu_zz_tau_enclosure.v L2447-L2467 | block lo = 944, k = 945..960. *)
Lemma piu_zz_hb_1024_68 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 432%nat) 16%nat)
      ((if zz_in_Pn 1024 945%nat then Z.of_nat 945%nat else 1%Z) * ((if zz_in_Pn 1024 946%nat then Z.of_nat 946%nat else 1%Z) * ((if zz_in_Pn 1024 947%nat then Z.of_nat 947%nat else 1%Z) * ((if zz_in_Pn 1024 948%nat then Z.of_nat 948%nat else 1%Z) * ((if zz_in_Pn 1024 949%nat then Z.of_nat 949%nat else 1%Z) * ((if zz_in_Pn 1024 950%nat then Z.of_nat 950%nat else 1%Z) * ((if zz_in_Pn 1024 951%nat then Z.of_nat 951%nat else 1%Z) * ((if zz_in_Pn 1024 952%nat then Z.of_nat 952%nat else 1%Z) * ((if zz_in_Pn 1024 953%nat then Z.of_nat 953%nat else 1%Z) * ((if zz_in_Pn 1024 954%nat then Z.of_nat 954%nat else 1%Z) * ((if zz_in_Pn 1024 955%nat then Z.of_nat 955%nat else 1%Z) * ((if zz_in_Pn 1024 956%nat then Z.of_nat 956%nat else 1%Z) * ((if zz_in_Pn 1024 957%nat then Z.of_nat 957%nat else 1%Z) * ((if zz_in_Pn 1024 958%nat then Z.of_nat 958%nat else 1%Z) * ((if zz_in_Pn 1024 959%nat then Z.of_nat 959%nat else 1%Z) * (if zz_in_Pn 1024 960%nat then Z.of_nat 960%nat else 1%Z)))))))))))))))).
Proof.
  cbv beta iota zeta delta [piu_zz_zprod_seg Nat.add].
  pose proof (match piu_zz_inPn_1024_960 in Bid _ _ y return zz_in_Pn 1024 960 = y with | BidRefl _ _ => eq_refl end) as E960.
  rewrite E960.
  pose proof (match piu_zz_inPn_1024_959 in Bid _ _ y return zz_in_Pn 1024 959 = y with | BidRefl _ _ => eq_refl end) as E959.
  rewrite E959.
  pose proof (match piu_zz_inPn_1024_958 in Bid _ _ y return zz_in_Pn 1024 958 = y with | BidRefl _ _ => eq_refl end) as E958.
  rewrite E958.
  pose proof (match piu_zz_inPn_1024_957 in Bid _ _ y return zz_in_Pn 1024 957 = y with | BidRefl _ _ => eq_refl end) as E957.
  rewrite E957.
  pose proof (match piu_zz_inPn_1024_956 in Bid _ _ y return zz_in_Pn 1024 956 = y with | BidRefl _ _ => eq_refl end) as E956.
  rewrite E956.
  pose proof (match piu_zz_inPn_1024_955 in Bid _ _ y return zz_in_Pn 1024 955 = y with | BidRefl _ _ => eq_refl end) as E955.
  rewrite E955.
  pose proof (match piu_zz_inPn_1024_954 in Bid _ _ y return zz_in_Pn 1024 954 = y with | BidRefl _ _ => eq_refl end) as E954.
  rewrite E954.
  pose proof (match piu_zz_inPn_1024_953 in Bid _ _ y return zz_in_Pn 1024 953 = y with | BidRefl _ _ => eq_refl end) as E953.
  rewrite E953.
  pose proof (match piu_zz_inPn_1024_952 in Bid _ _ y return zz_in_Pn 1024 952 = y with | BidRefl _ _ => eq_refl end) as E952.
  rewrite E952.
  pose proof (match piu_zz_inPn_1024_951 in Bid _ _ y return zz_in_Pn 1024 951 = y with | BidRefl _ _ => eq_refl end) as E951.
  rewrite E951.
  pose proof (match piu_zz_inPn_1024_950 in Bid _ _ y return zz_in_Pn 1024 950 = y with | BidRefl _ _ => eq_refl end) as E950.
  rewrite E950.
  pose proof (match piu_zz_inPn_1024_949 in Bid _ _ y return zz_in_Pn 1024 949 = y with | BidRefl _ _ => eq_refl end) as E949.
  rewrite E949.
  pose proof (match piu_zz_inPn_1024_948 in Bid _ _ y return zz_in_Pn 1024 948 = y with | BidRefl _ _ => eq_refl end) as E948.
  rewrite E948.
  pose proof (match piu_zz_inPn_1024_947 in Bid _ _ y return zz_in_Pn 1024 947 = y with | BidRefl _ _ => eq_refl end) as E947.
  rewrite E947.
  pose proof (match piu_zz_inPn_1024_946 in Bid _ _ y return zz_in_Pn 1024 946 = y with | BidRefl _ _ => eq_refl end) as E946.
  rewrite E946.
  pose proof (match piu_zz_inPn_1024_945 in Bid _ _ y return zz_in_Pn 1024 945 = y with | BidRefl _ _ => eq_refl end) as E945.
  rewrite E945.
  apply BidRefl.
Defined.

(* Row Hb69 | piu_zz_tau_enclosure.v L2468-L2488 | block lo = 928, k = 929..944. *)
Lemma piu_zz_hb_1024_69 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 416%nat) 16%nat)
      ((if zz_in_Pn 1024 929%nat then Z.of_nat 929%nat else 1%Z) * ((if zz_in_Pn 1024 930%nat then Z.of_nat 930%nat else 1%Z) * ((if zz_in_Pn 1024 931%nat then Z.of_nat 931%nat else 1%Z) * ((if zz_in_Pn 1024 932%nat then Z.of_nat 932%nat else 1%Z) * ((if zz_in_Pn 1024 933%nat then Z.of_nat 933%nat else 1%Z) * ((if zz_in_Pn 1024 934%nat then Z.of_nat 934%nat else 1%Z) * ((if zz_in_Pn 1024 935%nat then Z.of_nat 935%nat else 1%Z) * ((if zz_in_Pn 1024 936%nat then Z.of_nat 936%nat else 1%Z) * ((if zz_in_Pn 1024 937%nat then Z.of_nat 937%nat else 1%Z) * ((if zz_in_Pn 1024 938%nat then Z.of_nat 938%nat else 1%Z) * ((if zz_in_Pn 1024 939%nat then Z.of_nat 939%nat else 1%Z) * ((if zz_in_Pn 1024 940%nat then Z.of_nat 940%nat else 1%Z) * ((if zz_in_Pn 1024 941%nat then Z.of_nat 941%nat else 1%Z) * ((if zz_in_Pn 1024 942%nat then Z.of_nat 942%nat else 1%Z) * ((if zz_in_Pn 1024 943%nat then Z.of_nat 943%nat else 1%Z) * (if zz_in_Pn 1024 944%nat then Z.of_nat 944%nat else 1%Z)))))))))))))))).
Proof.
  cbv beta iota zeta delta [piu_zz_zprod_seg Nat.add].
  pose proof (match piu_zz_inPn_1024_944 in Bid _ _ y return zz_in_Pn 1024 944 = y with | BidRefl _ _ => eq_refl end) as E944.
  rewrite E944.
  pose proof (match piu_zz_inPn_1024_943 in Bid _ _ y return zz_in_Pn 1024 943 = y with | BidRefl _ _ => eq_refl end) as E943.
  rewrite E943.
  pose proof (match piu_zz_inPn_1024_942 in Bid _ _ y return zz_in_Pn 1024 942 = y with | BidRefl _ _ => eq_refl end) as E942.
  rewrite E942.
  pose proof (match piu_zz_inPn_1024_941 in Bid _ _ y return zz_in_Pn 1024 941 = y with | BidRefl _ _ => eq_refl end) as E941.
  rewrite E941.
  pose proof (match piu_zz_inPn_1024_940 in Bid _ _ y return zz_in_Pn 1024 940 = y with | BidRefl _ _ => eq_refl end) as E940.
  rewrite E940.
  pose proof (match piu_zz_inPn_1024_939 in Bid _ _ y return zz_in_Pn 1024 939 = y with | BidRefl _ _ => eq_refl end) as E939.
  rewrite E939.
  pose proof (match piu_zz_inPn_1024_938 in Bid _ _ y return zz_in_Pn 1024 938 = y with | BidRefl _ _ => eq_refl end) as E938.
  rewrite E938.
  pose proof (match piu_zz_inPn_1024_937 in Bid _ _ y return zz_in_Pn 1024 937 = y with | BidRefl _ _ => eq_refl end) as E937.
  rewrite E937.
  pose proof (match piu_zz_inPn_1024_936 in Bid _ _ y return zz_in_Pn 1024 936 = y with | BidRefl _ _ => eq_refl end) as E936.
  rewrite E936.
  pose proof (match piu_zz_inPn_1024_935 in Bid _ _ y return zz_in_Pn 1024 935 = y with | BidRefl _ _ => eq_refl end) as E935.
  rewrite E935.
  pose proof (match piu_zz_inPn_1024_934 in Bid _ _ y return zz_in_Pn 1024 934 = y with | BidRefl _ _ => eq_refl end) as E934.
  rewrite E934.
  pose proof (match piu_zz_inPn_1024_933 in Bid _ _ y return zz_in_Pn 1024 933 = y with | BidRefl _ _ => eq_refl end) as E933.
  rewrite E933.
  pose proof (match piu_zz_inPn_1024_932 in Bid _ _ y return zz_in_Pn 1024 932 = y with | BidRefl _ _ => eq_refl end) as E932.
  rewrite E932.
  pose proof (match piu_zz_inPn_1024_931 in Bid _ _ y return zz_in_Pn 1024 931 = y with | BidRefl _ _ => eq_refl end) as E931.
  rewrite E931.
  pose proof (match piu_zz_inPn_1024_930 in Bid _ _ y return zz_in_Pn 1024 930 = y with | BidRefl _ _ => eq_refl end) as E930.
  rewrite E930.
  pose proof (match piu_zz_inPn_1024_929 in Bid _ _ y return zz_in_Pn 1024 929 = y with | BidRefl _ _ => eq_refl end) as E929.
  rewrite E929.
  apply BidRefl.
Defined.

(* Row Hb70 | piu_zz_tau_enclosure.v L2489-L2509 | block lo = 912, k = 913..928. *)
Lemma piu_zz_hb_1024_70 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 400%nat) 16%nat)
      ((if zz_in_Pn 1024 913%nat then Z.of_nat 913%nat else 1%Z) * ((if zz_in_Pn 1024 914%nat then Z.of_nat 914%nat else 1%Z) * ((if zz_in_Pn 1024 915%nat then Z.of_nat 915%nat else 1%Z) * ((if zz_in_Pn 1024 916%nat then Z.of_nat 916%nat else 1%Z) * ((if zz_in_Pn 1024 917%nat then Z.of_nat 917%nat else 1%Z) * ((if zz_in_Pn 1024 918%nat then Z.of_nat 918%nat else 1%Z) * ((if zz_in_Pn 1024 919%nat then Z.of_nat 919%nat else 1%Z) * ((if zz_in_Pn 1024 920%nat then Z.of_nat 920%nat else 1%Z) * ((if zz_in_Pn 1024 921%nat then Z.of_nat 921%nat else 1%Z) * ((if zz_in_Pn 1024 922%nat then Z.of_nat 922%nat else 1%Z) * ((if zz_in_Pn 1024 923%nat then Z.of_nat 923%nat else 1%Z) * ((if zz_in_Pn 1024 924%nat then Z.of_nat 924%nat else 1%Z) * ((if zz_in_Pn 1024 925%nat then Z.of_nat 925%nat else 1%Z) * ((if zz_in_Pn 1024 926%nat then Z.of_nat 926%nat else 1%Z) * ((if zz_in_Pn 1024 927%nat then Z.of_nat 927%nat else 1%Z) * (if zz_in_Pn 1024 928%nat then Z.of_nat 928%nat else 1%Z)))))))))))))))).
Proof.
  cbv beta iota zeta delta [piu_zz_zprod_seg Nat.add].
  pose proof (match piu_zz_inPn_1024_928 in Bid _ _ y return zz_in_Pn 1024 928 = y with | BidRefl _ _ => eq_refl end) as E928.
  rewrite E928.
  pose proof (match piu_zz_inPn_1024_927 in Bid _ _ y return zz_in_Pn 1024 927 = y with | BidRefl _ _ => eq_refl end) as E927.
  rewrite E927.
  pose proof (match piu_zz_inPn_1024_926 in Bid _ _ y return zz_in_Pn 1024 926 = y with | BidRefl _ _ => eq_refl end) as E926.
  rewrite E926.
  pose proof (match piu_zz_inPn_1024_925 in Bid _ _ y return zz_in_Pn 1024 925 = y with | BidRefl _ _ => eq_refl end) as E925.
  rewrite E925.
  pose proof (match piu_zz_inPn_1024_924 in Bid _ _ y return zz_in_Pn 1024 924 = y with | BidRefl _ _ => eq_refl end) as E924.
  rewrite E924.
  pose proof (match piu_zz_inPn_1024_923 in Bid _ _ y return zz_in_Pn 1024 923 = y with | BidRefl _ _ => eq_refl end) as E923.
  rewrite E923.
  pose proof (match piu_zz_inPn_1024_922 in Bid _ _ y return zz_in_Pn 1024 922 = y with | BidRefl _ _ => eq_refl end) as E922.
  rewrite E922.
  pose proof (match piu_zz_inPn_1024_921 in Bid _ _ y return zz_in_Pn 1024 921 = y with | BidRefl _ _ => eq_refl end) as E921.
  rewrite E921.
  pose proof (match piu_zz_inPn_1024_920 in Bid _ _ y return zz_in_Pn 1024 920 = y with | BidRefl _ _ => eq_refl end) as E920.
  rewrite E920.
  pose proof (match piu_zz_inPn_1024_919 in Bid _ _ y return zz_in_Pn 1024 919 = y with | BidRefl _ _ => eq_refl end) as E919.
  rewrite E919.
  pose proof (match piu_zz_inPn_1024_918 in Bid _ _ y return zz_in_Pn 1024 918 = y with | BidRefl _ _ => eq_refl end) as E918.
  rewrite E918.
  pose proof (match piu_zz_inPn_1024_917 in Bid _ _ y return zz_in_Pn 1024 917 = y with | BidRefl _ _ => eq_refl end) as E917.
  rewrite E917.
  pose proof (match piu_zz_inPn_1024_916 in Bid _ _ y return zz_in_Pn 1024 916 = y with | BidRefl _ _ => eq_refl end) as E916.
  rewrite E916.
  pose proof (match piu_zz_inPn_1024_915 in Bid _ _ y return zz_in_Pn 1024 915 = y with | BidRefl _ _ => eq_refl end) as E915.
  rewrite E915.
  pose proof (match piu_zz_inPn_1024_914 in Bid _ _ y return zz_in_Pn 1024 914 = y with | BidRefl _ _ => eq_refl end) as E914.
  rewrite E914.
  pose proof (match piu_zz_inPn_1024_913 in Bid _ _ y return zz_in_Pn 1024 913 = y with | BidRefl _ _ => eq_refl end) as E913.
  rewrite E913.
  apply BidRefl.
Defined.

(* Row Hb71 | piu_zz_tau_enclosure.v L2510-L2530 | block lo = 896, k = 897..912. *)
Lemma piu_zz_hb_1024_71 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 384%nat) 16%nat)
      ((if zz_in_Pn 1024 897%nat then Z.of_nat 897%nat else 1%Z) * ((if zz_in_Pn 1024 898%nat then Z.of_nat 898%nat else 1%Z) * ((if zz_in_Pn 1024 899%nat then Z.of_nat 899%nat else 1%Z) * ((if zz_in_Pn 1024 900%nat then Z.of_nat 900%nat else 1%Z) * ((if zz_in_Pn 1024 901%nat then Z.of_nat 901%nat else 1%Z) * ((if zz_in_Pn 1024 902%nat then Z.of_nat 902%nat else 1%Z) * ((if zz_in_Pn 1024 903%nat then Z.of_nat 903%nat else 1%Z) * ((if zz_in_Pn 1024 904%nat then Z.of_nat 904%nat else 1%Z) * ((if zz_in_Pn 1024 905%nat then Z.of_nat 905%nat else 1%Z) * ((if zz_in_Pn 1024 906%nat then Z.of_nat 906%nat else 1%Z) * ((if zz_in_Pn 1024 907%nat then Z.of_nat 907%nat else 1%Z) * ((if zz_in_Pn 1024 908%nat then Z.of_nat 908%nat else 1%Z) * ((if zz_in_Pn 1024 909%nat then Z.of_nat 909%nat else 1%Z) * ((if zz_in_Pn 1024 910%nat then Z.of_nat 910%nat else 1%Z) * ((if zz_in_Pn 1024 911%nat then Z.of_nat 911%nat else 1%Z) * (if zz_in_Pn 1024 912%nat then Z.of_nat 912%nat else 1%Z)))))))))))))))).
Proof.
  cbv beta iota zeta delta [piu_zz_zprod_seg Nat.add].
  pose proof (match piu_zz_inPn_1024_912 in Bid _ _ y return zz_in_Pn 1024 912 = y with | BidRefl _ _ => eq_refl end) as E912.
  rewrite E912.
  pose proof (match piu_zz_inPn_1024_911 in Bid _ _ y return zz_in_Pn 1024 911 = y with | BidRefl _ _ => eq_refl end) as E911.
  rewrite E911.
  pose proof (match piu_zz_inPn_1024_910 in Bid _ _ y return zz_in_Pn 1024 910 = y with | BidRefl _ _ => eq_refl end) as E910.
  rewrite E910.
  pose proof (match piu_zz_inPn_1024_909 in Bid _ _ y return zz_in_Pn 1024 909 = y with | BidRefl _ _ => eq_refl end) as E909.
  rewrite E909.
  pose proof (match piu_zz_inPn_1024_908 in Bid _ _ y return zz_in_Pn 1024 908 = y with | BidRefl _ _ => eq_refl end) as E908.
  rewrite E908.
  pose proof (match piu_zz_inPn_1024_907 in Bid _ _ y return zz_in_Pn 1024 907 = y with | BidRefl _ _ => eq_refl end) as E907.
  rewrite E907.
  pose proof (match piu_zz_inPn_1024_906 in Bid _ _ y return zz_in_Pn 1024 906 = y with | BidRefl _ _ => eq_refl end) as E906.
  rewrite E906.
  pose proof (match piu_zz_inPn_1024_905 in Bid _ _ y return zz_in_Pn 1024 905 = y with | BidRefl _ _ => eq_refl end) as E905.
  rewrite E905.
  pose proof (match piu_zz_inPn_1024_904 in Bid _ _ y return zz_in_Pn 1024 904 = y with | BidRefl _ _ => eq_refl end) as E904.
  rewrite E904.
  pose proof (match piu_zz_inPn_1024_903 in Bid _ _ y return zz_in_Pn 1024 903 = y with | BidRefl _ _ => eq_refl end) as E903.
  rewrite E903.
  pose proof (match piu_zz_inPn_1024_902 in Bid _ _ y return zz_in_Pn 1024 902 = y with | BidRefl _ _ => eq_refl end) as E902.
  rewrite E902.
  pose proof (match piu_zz_inPn_1024_901 in Bid _ _ y return zz_in_Pn 1024 901 = y with | BidRefl _ _ => eq_refl end) as E901.
  rewrite E901.
  pose proof (match piu_zz_inPn_1024_900 in Bid _ _ y return zz_in_Pn 1024 900 = y with | BidRefl _ _ => eq_refl end) as E900.
  rewrite E900.
  pose proof (match piu_zz_inPn_1024_899 in Bid _ _ y return zz_in_Pn 1024 899 = y with | BidRefl _ _ => eq_refl end) as E899.
  rewrite E899.
  pose proof (match piu_zz_inPn_1024_898 in Bid _ _ y return zz_in_Pn 1024 898 = y with | BidRefl _ _ => eq_refl end) as E898.
  rewrite E898.
  pose proof (match piu_zz_inPn_1024_897 in Bid _ _ y return zz_in_Pn 1024 897 = y with | BidRefl _ _ => eq_refl end) as E897.
  rewrite E897.
  apply BidRefl.
Defined.

(* Section 3. Rows Hb72-Hb75: block starts 880, 864, 848, 832. *)
(* Row Hb72 | piu_zz_tau_enclosure.v L2531-L2551 | block lo = 880, k = 881..896. *)
Lemma piu_zz_hb_1024_72 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 368%nat) 16%nat)
      ((if zz_in_Pn 1024 881%nat then Z.of_nat 881%nat else 1%Z) * ((if zz_in_Pn 1024 882%nat then Z.of_nat 882%nat else 1%Z) * ((if zz_in_Pn 1024 883%nat then Z.of_nat 883%nat else 1%Z) * ((if zz_in_Pn 1024 884%nat then Z.of_nat 884%nat else 1%Z) * ((if zz_in_Pn 1024 885%nat then Z.of_nat 885%nat else 1%Z) * ((if zz_in_Pn 1024 886%nat then Z.of_nat 886%nat else 1%Z) * ((if zz_in_Pn 1024 887%nat then Z.of_nat 887%nat else 1%Z) * ((if zz_in_Pn 1024 888%nat then Z.of_nat 888%nat else 1%Z) * ((if zz_in_Pn 1024 889%nat then Z.of_nat 889%nat else 1%Z) * ((if zz_in_Pn 1024 890%nat then Z.of_nat 890%nat else 1%Z) * ((if zz_in_Pn 1024 891%nat then Z.of_nat 891%nat else 1%Z) * ((if zz_in_Pn 1024 892%nat then Z.of_nat 892%nat else 1%Z) * ((if zz_in_Pn 1024 893%nat then Z.of_nat 893%nat else 1%Z) * ((if zz_in_Pn 1024 894%nat then Z.of_nat 894%nat else 1%Z) * ((if zz_in_Pn 1024 895%nat then Z.of_nat 895%nat else 1%Z) * (if zz_in_Pn 1024 896%nat then Z.of_nat 896%nat else 1%Z)))))))))))))))).
Proof.
  cbv beta iota zeta delta [piu_zz_zprod_seg Nat.add].
  pose proof (match piu_zz_inPn_1024_896 in Bid _ _ y return zz_in_Pn 1024 896 = y with | BidRefl _ _ => eq_refl end) as E896.
  rewrite E896.
  pose proof (match piu_zz_inPn_1024_895 in Bid _ _ y return zz_in_Pn 1024 895 = y with | BidRefl _ _ => eq_refl end) as E895.
  rewrite E895.
  pose proof (match piu_zz_inPn_1024_894 in Bid _ _ y return zz_in_Pn 1024 894 = y with | BidRefl _ _ => eq_refl end) as E894.
  rewrite E894.
  pose proof (match piu_zz_inPn_1024_893 in Bid _ _ y return zz_in_Pn 1024 893 = y with | BidRefl _ _ => eq_refl end) as E893.
  rewrite E893.
  pose proof (match piu_zz_inPn_1024_892 in Bid _ _ y return zz_in_Pn 1024 892 = y with | BidRefl _ _ => eq_refl end) as E892.
  rewrite E892.
  pose proof (match piu_zz_inPn_1024_891 in Bid _ _ y return zz_in_Pn 1024 891 = y with | BidRefl _ _ => eq_refl end) as E891.
  rewrite E891.
  pose proof (match piu_zz_inPn_1024_890 in Bid _ _ y return zz_in_Pn 1024 890 = y with | BidRefl _ _ => eq_refl end) as E890.
  rewrite E890.
  pose proof (match piu_zz_inPn_1024_889 in Bid _ _ y return zz_in_Pn 1024 889 = y with | BidRefl _ _ => eq_refl end) as E889.
  rewrite E889.
  pose proof (match piu_zz_inPn_1024_888 in Bid _ _ y return zz_in_Pn 1024 888 = y with | BidRefl _ _ => eq_refl end) as E888.
  rewrite E888.
  pose proof (match piu_zz_inPn_1024_887 in Bid _ _ y return zz_in_Pn 1024 887 = y with | BidRefl _ _ => eq_refl end) as E887.
  rewrite E887.
  pose proof (match piu_zz_inPn_1024_886 in Bid _ _ y return zz_in_Pn 1024 886 = y with | BidRefl _ _ => eq_refl end) as E886.
  rewrite E886.
  pose proof (match piu_zz_inPn_1024_885 in Bid _ _ y return zz_in_Pn 1024 885 = y with | BidRefl _ _ => eq_refl end) as E885.
  rewrite E885.
  pose proof (match piu_zz_inPn_1024_884 in Bid _ _ y return zz_in_Pn 1024 884 = y with | BidRefl _ _ => eq_refl end) as E884.
  rewrite E884.
  pose proof (match piu_zz_inPn_1024_883 in Bid _ _ y return zz_in_Pn 1024 883 = y with | BidRefl _ _ => eq_refl end) as E883.
  rewrite E883.
  pose proof (match piu_zz_inPn_1024_882 in Bid _ _ y return zz_in_Pn 1024 882 = y with | BidRefl _ _ => eq_refl end) as E882.
  rewrite E882.
  pose proof (match piu_zz_inPn_1024_881 in Bid _ _ y return zz_in_Pn 1024 881 = y with | BidRefl _ _ => eq_refl end) as E881.
  rewrite E881.
  apply BidRefl.
Defined.

(* Row Hb73 | piu_zz_tau_enclosure.v L2552-L2572 | block lo = 864, k = 865..880. *)
Lemma piu_zz_hb_1024_73 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 352%nat) 16%nat)
      ((if zz_in_Pn 1024 865%nat then Z.of_nat 865%nat else 1%Z) * ((if zz_in_Pn 1024 866%nat then Z.of_nat 866%nat else 1%Z) * ((if zz_in_Pn 1024 867%nat then Z.of_nat 867%nat else 1%Z) * ((if zz_in_Pn 1024 868%nat then Z.of_nat 868%nat else 1%Z) * ((if zz_in_Pn 1024 869%nat then Z.of_nat 869%nat else 1%Z) * ((if zz_in_Pn 1024 870%nat then Z.of_nat 870%nat else 1%Z) * ((if zz_in_Pn 1024 871%nat then Z.of_nat 871%nat else 1%Z) * ((if zz_in_Pn 1024 872%nat then Z.of_nat 872%nat else 1%Z) * ((if zz_in_Pn 1024 873%nat then Z.of_nat 873%nat else 1%Z) * ((if zz_in_Pn 1024 874%nat then Z.of_nat 874%nat else 1%Z) * ((if zz_in_Pn 1024 875%nat then Z.of_nat 875%nat else 1%Z) * ((if zz_in_Pn 1024 876%nat then Z.of_nat 876%nat else 1%Z) * ((if zz_in_Pn 1024 877%nat then Z.of_nat 877%nat else 1%Z) * ((if zz_in_Pn 1024 878%nat then Z.of_nat 878%nat else 1%Z) * ((if zz_in_Pn 1024 879%nat then Z.of_nat 879%nat else 1%Z) * (if zz_in_Pn 1024 880%nat then Z.of_nat 880%nat else 1%Z)))))))))))))))).
Proof.
  cbv beta iota zeta delta [piu_zz_zprod_seg Nat.add].
  pose proof (match piu_zz_inPn_1024_880 in Bid _ _ y return zz_in_Pn 1024 880 = y with | BidRefl _ _ => eq_refl end) as E880.
  rewrite E880.
  pose proof (match piu_zz_inPn_1024_879 in Bid _ _ y return zz_in_Pn 1024 879 = y with | BidRefl _ _ => eq_refl end) as E879.
  rewrite E879.
  pose proof (match piu_zz_inPn_1024_878 in Bid _ _ y return zz_in_Pn 1024 878 = y with | BidRefl _ _ => eq_refl end) as E878.
  rewrite E878.
  pose proof (match piu_zz_inPn_1024_877 in Bid _ _ y return zz_in_Pn 1024 877 = y with | BidRefl _ _ => eq_refl end) as E877.
  rewrite E877.
  pose proof (match piu_zz_inPn_1024_876 in Bid _ _ y return zz_in_Pn 1024 876 = y with | BidRefl _ _ => eq_refl end) as E876.
  rewrite E876.
  pose proof (match piu_zz_inPn_1024_875 in Bid _ _ y return zz_in_Pn 1024 875 = y with | BidRefl _ _ => eq_refl end) as E875.
  rewrite E875.
  pose proof (match piu_zz_inPn_1024_874 in Bid _ _ y return zz_in_Pn 1024 874 = y with | BidRefl _ _ => eq_refl end) as E874.
  rewrite E874.
  pose proof (match piu_zz_inPn_1024_873 in Bid _ _ y return zz_in_Pn 1024 873 = y with | BidRefl _ _ => eq_refl end) as E873.
  rewrite E873.
  pose proof (match piu_zz_inPn_1024_872 in Bid _ _ y return zz_in_Pn 1024 872 = y with | BidRefl _ _ => eq_refl end) as E872.
  rewrite E872.
  pose proof (match piu_zz_inPn_1024_871 in Bid _ _ y return zz_in_Pn 1024 871 = y with | BidRefl _ _ => eq_refl end) as E871.
  rewrite E871.
  pose proof (match piu_zz_inPn_1024_870 in Bid _ _ y return zz_in_Pn 1024 870 = y with | BidRefl _ _ => eq_refl end) as E870.
  rewrite E870.
  pose proof (match piu_zz_inPn_1024_869 in Bid _ _ y return zz_in_Pn 1024 869 = y with | BidRefl _ _ => eq_refl end) as E869.
  rewrite E869.
  pose proof (match piu_zz_inPn_1024_868 in Bid _ _ y return zz_in_Pn 1024 868 = y with | BidRefl _ _ => eq_refl end) as E868.
  rewrite E868.
  pose proof (match piu_zz_inPn_1024_867 in Bid _ _ y return zz_in_Pn 1024 867 = y with | BidRefl _ _ => eq_refl end) as E867.
  rewrite E867.
  pose proof (match piu_zz_inPn_1024_866 in Bid _ _ y return zz_in_Pn 1024 866 = y with | BidRefl _ _ => eq_refl end) as E866.
  rewrite E866.
  pose proof (match piu_zz_inPn_1024_865 in Bid _ _ y return zz_in_Pn 1024 865 = y with | BidRefl _ _ => eq_refl end) as E865.
  rewrite E865.
  apply BidRefl.
Defined.

(* Row Hb74 | piu_zz_tau_enclosure.v L2573-L2593 | block lo = 848, k = 849..864. *)
Lemma piu_zz_hb_1024_74 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 336%nat) 16%nat)
      ((if zz_in_Pn 1024 849%nat then Z.of_nat 849%nat else 1%Z) * ((if zz_in_Pn 1024 850%nat then Z.of_nat 850%nat else 1%Z) * ((if zz_in_Pn 1024 851%nat then Z.of_nat 851%nat else 1%Z) * ((if zz_in_Pn 1024 852%nat then Z.of_nat 852%nat else 1%Z) * ((if zz_in_Pn 1024 853%nat then Z.of_nat 853%nat else 1%Z) * ((if zz_in_Pn 1024 854%nat then Z.of_nat 854%nat else 1%Z) * ((if zz_in_Pn 1024 855%nat then Z.of_nat 855%nat else 1%Z) * ((if zz_in_Pn 1024 856%nat then Z.of_nat 856%nat else 1%Z) * ((if zz_in_Pn 1024 857%nat then Z.of_nat 857%nat else 1%Z) * ((if zz_in_Pn 1024 858%nat then Z.of_nat 858%nat else 1%Z) * ((if zz_in_Pn 1024 859%nat then Z.of_nat 859%nat else 1%Z) * ((if zz_in_Pn 1024 860%nat then Z.of_nat 860%nat else 1%Z) * ((if zz_in_Pn 1024 861%nat then Z.of_nat 861%nat else 1%Z) * ((if zz_in_Pn 1024 862%nat then Z.of_nat 862%nat else 1%Z) * ((if zz_in_Pn 1024 863%nat then Z.of_nat 863%nat else 1%Z) * (if zz_in_Pn 1024 864%nat then Z.of_nat 864%nat else 1%Z)))))))))))))))).
Proof.
  cbv beta iota zeta delta [piu_zz_zprod_seg Nat.add].
  pose proof (match piu_zz_inPn_1024_864 in Bid _ _ y return zz_in_Pn 1024 864 = y with | BidRefl _ _ => eq_refl end) as E864.
  rewrite E864.
  pose proof (match piu_zz_inPn_1024_863 in Bid _ _ y return zz_in_Pn 1024 863 = y with | BidRefl _ _ => eq_refl end) as E863.
  rewrite E863.
  pose proof (match piu_zz_inPn_1024_862 in Bid _ _ y return zz_in_Pn 1024 862 = y with | BidRefl _ _ => eq_refl end) as E862.
  rewrite E862.
  pose proof (match piu_zz_inPn_1024_861 in Bid _ _ y return zz_in_Pn 1024 861 = y with | BidRefl _ _ => eq_refl end) as E861.
  rewrite E861.
  pose proof (match piu_zz_inPn_1024_860 in Bid _ _ y return zz_in_Pn 1024 860 = y with | BidRefl _ _ => eq_refl end) as E860.
  rewrite E860.
  pose proof (match piu_zz_inPn_1024_859 in Bid _ _ y return zz_in_Pn 1024 859 = y with | BidRefl _ _ => eq_refl end) as E859.
  rewrite E859.
  pose proof (match piu_zz_inPn_1024_858 in Bid _ _ y return zz_in_Pn 1024 858 = y with | BidRefl _ _ => eq_refl end) as E858.
  rewrite E858.
  pose proof (match piu_zz_inPn_1024_857 in Bid _ _ y return zz_in_Pn 1024 857 = y with | BidRefl _ _ => eq_refl end) as E857.
  rewrite E857.
  pose proof (match piu_zz_inPn_1024_856 in Bid _ _ y return zz_in_Pn 1024 856 = y with | BidRefl _ _ => eq_refl end) as E856.
  rewrite E856.
  pose proof (match piu_zz_inPn_1024_855 in Bid _ _ y return zz_in_Pn 1024 855 = y with | BidRefl _ _ => eq_refl end) as E855.
  rewrite E855.
  pose proof (match piu_zz_inPn_1024_854 in Bid _ _ y return zz_in_Pn 1024 854 = y with | BidRefl _ _ => eq_refl end) as E854.
  rewrite E854.
  pose proof (match piu_zz_inPn_1024_853 in Bid _ _ y return zz_in_Pn 1024 853 = y with | BidRefl _ _ => eq_refl end) as E853.
  rewrite E853.
  pose proof (match piu_zz_inPn_1024_852 in Bid _ _ y return zz_in_Pn 1024 852 = y with | BidRefl _ _ => eq_refl end) as E852.
  rewrite E852.
  pose proof (match piu_zz_inPn_1024_851 in Bid _ _ y return zz_in_Pn 1024 851 = y with | BidRefl _ _ => eq_refl end) as E851.
  rewrite E851.
  pose proof (match piu_zz_inPn_1024_850 in Bid _ _ y return zz_in_Pn 1024 850 = y with | BidRefl _ _ => eq_refl end) as E850.
  rewrite E850.
  pose proof (match piu_zz_inPn_1024_849 in Bid _ _ y return zz_in_Pn 1024 849 = y with | BidRefl _ _ => eq_refl end) as E849.
  rewrite E849.
  apply BidRefl.
Defined.

(* Row Hb75 | piu_zz_tau_enclosure.v L2594-L2614 | block lo = 832, k = 833..848. *)
Lemma piu_zz_hb_1024_75 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 320%nat) 16%nat)
      ((if zz_in_Pn 1024 833%nat then Z.of_nat 833%nat else 1%Z) * ((if zz_in_Pn 1024 834%nat then Z.of_nat 834%nat else 1%Z) * ((if zz_in_Pn 1024 835%nat then Z.of_nat 835%nat else 1%Z) * ((if zz_in_Pn 1024 836%nat then Z.of_nat 836%nat else 1%Z) * ((if zz_in_Pn 1024 837%nat then Z.of_nat 837%nat else 1%Z) * ((if zz_in_Pn 1024 838%nat then Z.of_nat 838%nat else 1%Z) * ((if zz_in_Pn 1024 839%nat then Z.of_nat 839%nat else 1%Z) * ((if zz_in_Pn 1024 840%nat then Z.of_nat 840%nat else 1%Z) * ((if zz_in_Pn 1024 841%nat then Z.of_nat 841%nat else 1%Z) * ((if zz_in_Pn 1024 842%nat then Z.of_nat 842%nat else 1%Z) * ((if zz_in_Pn 1024 843%nat then Z.of_nat 843%nat else 1%Z) * ((if zz_in_Pn 1024 844%nat then Z.of_nat 844%nat else 1%Z) * ((if zz_in_Pn 1024 845%nat then Z.of_nat 845%nat else 1%Z) * ((if zz_in_Pn 1024 846%nat then Z.of_nat 846%nat else 1%Z) * ((if zz_in_Pn 1024 847%nat then Z.of_nat 847%nat else 1%Z) * (if zz_in_Pn 1024 848%nat then Z.of_nat 848%nat else 1%Z)))))))))))))))).
Proof.
  cbv beta iota zeta delta [piu_zz_zprod_seg Nat.add].
  pose proof (match piu_zz_inPn_1024_848 in Bid _ _ y return zz_in_Pn 1024 848 = y with | BidRefl _ _ => eq_refl end) as E848.
  rewrite E848.
  pose proof (match piu_zz_inPn_1024_847 in Bid _ _ y return zz_in_Pn 1024 847 = y with | BidRefl _ _ => eq_refl end) as E847.
  rewrite E847.
  pose proof (match piu_zz_inPn_1024_846 in Bid _ _ y return zz_in_Pn 1024 846 = y with | BidRefl _ _ => eq_refl end) as E846.
  rewrite E846.
  pose proof (match piu_zz_inPn_1024_845 in Bid _ _ y return zz_in_Pn 1024 845 = y with | BidRefl _ _ => eq_refl end) as E845.
  rewrite E845.
  pose proof (match piu_zz_inPn_1024_844 in Bid _ _ y return zz_in_Pn 1024 844 = y with | BidRefl _ _ => eq_refl end) as E844.
  rewrite E844.
  pose proof (match piu_zz_inPn_1024_843 in Bid _ _ y return zz_in_Pn 1024 843 = y with | BidRefl _ _ => eq_refl end) as E843.
  rewrite E843.
  pose proof (match piu_zz_inPn_1024_842 in Bid _ _ y return zz_in_Pn 1024 842 = y with | BidRefl _ _ => eq_refl end) as E842.
  rewrite E842.
  pose proof (match piu_zz_inPn_1024_841 in Bid _ _ y return zz_in_Pn 1024 841 = y with | BidRefl _ _ => eq_refl end) as E841.
  rewrite E841.
  pose proof (match piu_zz_inPn_1024_840 in Bid _ _ y return zz_in_Pn 1024 840 = y with | BidRefl _ _ => eq_refl end) as E840.
  rewrite E840.
  pose proof (match piu_zz_inPn_1024_839 in Bid _ _ y return zz_in_Pn 1024 839 = y with | BidRefl _ _ => eq_refl end) as E839.
  rewrite E839.
  pose proof (match piu_zz_inPn_1024_838 in Bid _ _ y return zz_in_Pn 1024 838 = y with | BidRefl _ _ => eq_refl end) as E838.
  rewrite E838.
  pose proof (match piu_zz_inPn_1024_837 in Bid _ _ y return zz_in_Pn 1024 837 = y with | BidRefl _ _ => eq_refl end) as E837.
  rewrite E837.
  pose proof (match piu_zz_inPn_1024_836 in Bid _ _ y return zz_in_Pn 1024 836 = y with | BidRefl _ _ => eq_refl end) as E836.
  rewrite E836.
  pose proof (match piu_zz_inPn_1024_835 in Bid _ _ y return zz_in_Pn 1024 835 = y with | BidRefl _ _ => eq_refl end) as E835.
  rewrite E835.
  pose proof (match piu_zz_inPn_1024_834 in Bid _ _ y return zz_in_Pn 1024 834 = y with | BidRefl _ _ => eq_refl end) as E834.
  rewrite E834.
  pose proof (match piu_zz_inPn_1024_833 in Bid _ _ y return zz_in_Pn 1024 833 = y with | BidRefl _ _ => eq_refl end) as E833.
  rewrite E833.
  apply BidRefl.
Defined.

(* Section 4. Rows Hb76-Hb79: block starts 816, 800, 784, 768. *)
(* Row Hb76 | piu_zz_tau_enclosure.v L2615-L2635 | block lo = 816, k = 817..832. *)
Lemma piu_zz_hb_1024_76 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 304%nat) 16%nat)
      ((if zz_in_Pn 1024 817%nat then Z.of_nat 817%nat else 1%Z) * ((if zz_in_Pn 1024 818%nat then Z.of_nat 818%nat else 1%Z) * ((if zz_in_Pn 1024 819%nat then Z.of_nat 819%nat else 1%Z) * ((if zz_in_Pn 1024 820%nat then Z.of_nat 820%nat else 1%Z) * ((if zz_in_Pn 1024 821%nat then Z.of_nat 821%nat else 1%Z) * ((if zz_in_Pn 1024 822%nat then Z.of_nat 822%nat else 1%Z) * ((if zz_in_Pn 1024 823%nat then Z.of_nat 823%nat else 1%Z) * ((if zz_in_Pn 1024 824%nat then Z.of_nat 824%nat else 1%Z) * ((if zz_in_Pn 1024 825%nat then Z.of_nat 825%nat else 1%Z) * ((if zz_in_Pn 1024 826%nat then Z.of_nat 826%nat else 1%Z) * ((if zz_in_Pn 1024 827%nat then Z.of_nat 827%nat else 1%Z) * ((if zz_in_Pn 1024 828%nat then Z.of_nat 828%nat else 1%Z) * ((if zz_in_Pn 1024 829%nat then Z.of_nat 829%nat else 1%Z) * ((if zz_in_Pn 1024 830%nat then Z.of_nat 830%nat else 1%Z) * ((if zz_in_Pn 1024 831%nat then Z.of_nat 831%nat else 1%Z) * (if zz_in_Pn 1024 832%nat then Z.of_nat 832%nat else 1%Z)))))))))))))))).
Proof.
  cbv beta iota zeta delta [piu_zz_zprod_seg Nat.add].
  pose proof (match piu_zz_inPn_1024_832 in Bid _ _ y return zz_in_Pn 1024 832 = y with | BidRefl _ _ => eq_refl end) as E832.
  rewrite E832.
  pose proof (match piu_zz_inPn_1024_831 in Bid _ _ y return zz_in_Pn 1024 831 = y with | BidRefl _ _ => eq_refl end) as E831.
  rewrite E831.
  pose proof (match piu_zz_inPn_1024_830 in Bid _ _ y return zz_in_Pn 1024 830 = y with | BidRefl _ _ => eq_refl end) as E830.
  rewrite E830.
  pose proof (match piu_zz_inPn_1024_829 in Bid _ _ y return zz_in_Pn 1024 829 = y with | BidRefl _ _ => eq_refl end) as E829.
  rewrite E829.
  pose proof (match piu_zz_inPn_1024_828 in Bid _ _ y return zz_in_Pn 1024 828 = y with | BidRefl _ _ => eq_refl end) as E828.
  rewrite E828.
  pose proof (match piu_zz_inPn_1024_827 in Bid _ _ y return zz_in_Pn 1024 827 = y with | BidRefl _ _ => eq_refl end) as E827.
  rewrite E827.
  pose proof (match piu_zz_inPn_1024_826 in Bid _ _ y return zz_in_Pn 1024 826 = y with | BidRefl _ _ => eq_refl end) as E826.
  rewrite E826.
  pose proof (match piu_zz_inPn_1024_825 in Bid _ _ y return zz_in_Pn 1024 825 = y with | BidRefl _ _ => eq_refl end) as E825.
  rewrite E825.
  pose proof (match piu_zz_inPn_1024_824 in Bid _ _ y return zz_in_Pn 1024 824 = y with | BidRefl _ _ => eq_refl end) as E824.
  rewrite E824.
  pose proof (match piu_zz_inPn_1024_823 in Bid _ _ y return zz_in_Pn 1024 823 = y with | BidRefl _ _ => eq_refl end) as E823.
  rewrite E823.
  pose proof (match piu_zz_inPn_1024_822 in Bid _ _ y return zz_in_Pn 1024 822 = y with | BidRefl _ _ => eq_refl end) as E822.
  rewrite E822.
  pose proof (match piu_zz_inPn_1024_821 in Bid _ _ y return zz_in_Pn 1024 821 = y with | BidRefl _ _ => eq_refl end) as E821.
  rewrite E821.
  pose proof (match piu_zz_inPn_1024_820 in Bid _ _ y return zz_in_Pn 1024 820 = y with | BidRefl _ _ => eq_refl end) as E820.
  rewrite E820.
  pose proof (match piu_zz_inPn_1024_819 in Bid _ _ y return zz_in_Pn 1024 819 = y with | BidRefl _ _ => eq_refl end) as E819.
  rewrite E819.
  pose proof (match piu_zz_inPn_1024_818 in Bid _ _ y return zz_in_Pn 1024 818 = y with | BidRefl _ _ => eq_refl end) as E818.
  rewrite E818.
  pose proof (match piu_zz_inPn_1024_817 in Bid _ _ y return zz_in_Pn 1024 817 = y with | BidRefl _ _ => eq_refl end) as E817.
  rewrite E817.
  apply BidRefl.
Defined.

(* Row Hb77 | piu_zz_tau_enclosure.v L2636-L2656 | block lo = 800, k = 801..816. *)
Lemma piu_zz_hb_1024_77 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 288%nat) 16%nat)
      ((if zz_in_Pn 1024 801%nat then Z.of_nat 801%nat else 1%Z) * ((if zz_in_Pn 1024 802%nat then Z.of_nat 802%nat else 1%Z) * ((if zz_in_Pn 1024 803%nat then Z.of_nat 803%nat else 1%Z) * ((if zz_in_Pn 1024 804%nat then Z.of_nat 804%nat else 1%Z) * ((if zz_in_Pn 1024 805%nat then Z.of_nat 805%nat else 1%Z) * ((if zz_in_Pn 1024 806%nat then Z.of_nat 806%nat else 1%Z) * ((if zz_in_Pn 1024 807%nat then Z.of_nat 807%nat else 1%Z) * ((if zz_in_Pn 1024 808%nat then Z.of_nat 808%nat else 1%Z) * ((if zz_in_Pn 1024 809%nat then Z.of_nat 809%nat else 1%Z) * ((if zz_in_Pn 1024 810%nat then Z.of_nat 810%nat else 1%Z) * ((if zz_in_Pn 1024 811%nat then Z.of_nat 811%nat else 1%Z) * ((if zz_in_Pn 1024 812%nat then Z.of_nat 812%nat else 1%Z) * ((if zz_in_Pn 1024 813%nat then Z.of_nat 813%nat else 1%Z) * ((if zz_in_Pn 1024 814%nat then Z.of_nat 814%nat else 1%Z) * ((if zz_in_Pn 1024 815%nat then Z.of_nat 815%nat else 1%Z) * (if zz_in_Pn 1024 816%nat then Z.of_nat 816%nat else 1%Z)))))))))))))))).
Proof.
  cbv beta iota zeta delta [piu_zz_zprod_seg Nat.add].
  pose proof (match piu_zz_inPn_1024_816 in Bid _ _ y return zz_in_Pn 1024 816 = y with | BidRefl _ _ => eq_refl end) as E816.
  rewrite E816.
  pose proof (match piu_zz_inPn_1024_815 in Bid _ _ y return zz_in_Pn 1024 815 = y with | BidRefl _ _ => eq_refl end) as E815.
  rewrite E815.
  pose proof (match piu_zz_inPn_1024_814 in Bid _ _ y return zz_in_Pn 1024 814 = y with | BidRefl _ _ => eq_refl end) as E814.
  rewrite E814.
  pose proof (match piu_zz_inPn_1024_813 in Bid _ _ y return zz_in_Pn 1024 813 = y with | BidRefl _ _ => eq_refl end) as E813.
  rewrite E813.
  pose proof (match piu_zz_inPn_1024_812 in Bid _ _ y return zz_in_Pn 1024 812 = y with | BidRefl _ _ => eq_refl end) as E812.
  rewrite E812.
  pose proof (match piu_zz_inPn_1024_811 in Bid _ _ y return zz_in_Pn 1024 811 = y with | BidRefl _ _ => eq_refl end) as E811.
  rewrite E811.
  pose proof (match piu_zz_inPn_1024_810 in Bid _ _ y return zz_in_Pn 1024 810 = y with | BidRefl _ _ => eq_refl end) as E810.
  rewrite E810.
  pose proof (match piu_zz_inPn_1024_809 in Bid _ _ y return zz_in_Pn 1024 809 = y with | BidRefl _ _ => eq_refl end) as E809.
  rewrite E809.
  pose proof (match piu_zz_inPn_1024_808 in Bid _ _ y return zz_in_Pn 1024 808 = y with | BidRefl _ _ => eq_refl end) as E808.
  rewrite E808.
  pose proof (match piu_zz_inPn_1024_807 in Bid _ _ y return zz_in_Pn 1024 807 = y with | BidRefl _ _ => eq_refl end) as E807.
  rewrite E807.
  pose proof (match piu_zz_inPn_1024_806 in Bid _ _ y return zz_in_Pn 1024 806 = y with | BidRefl _ _ => eq_refl end) as E806.
  rewrite E806.
  pose proof (match piu_zz_inPn_1024_805 in Bid _ _ y return zz_in_Pn 1024 805 = y with | BidRefl _ _ => eq_refl end) as E805.
  rewrite E805.
  pose proof (match piu_zz_inPn_1024_804 in Bid _ _ y return zz_in_Pn 1024 804 = y with | BidRefl _ _ => eq_refl end) as E804.
  rewrite E804.
  pose proof (match piu_zz_inPn_1024_803 in Bid _ _ y return zz_in_Pn 1024 803 = y with | BidRefl _ _ => eq_refl end) as E803.
  rewrite E803.
  pose proof (match piu_zz_inPn_1024_802 in Bid _ _ y return zz_in_Pn 1024 802 = y with | BidRefl _ _ => eq_refl end) as E802.
  rewrite E802.
  pose proof (match piu_zz_inPn_1024_801 in Bid _ _ y return zz_in_Pn 1024 801 = y with | BidRefl _ _ => eq_refl end) as E801.
  rewrite E801.
  apply BidRefl.
Defined.

(* Row Hb78 | piu_zz_tau_enclosure.v L2657-L2677 | block lo = 784, k = 785..800. *)
Lemma piu_zz_hb_1024_78 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 272%nat) 16%nat)
      ((if zz_in_Pn 1024 785%nat then Z.of_nat 785%nat else 1%Z) * ((if zz_in_Pn 1024 786%nat then Z.of_nat 786%nat else 1%Z) * ((if zz_in_Pn 1024 787%nat then Z.of_nat 787%nat else 1%Z) * ((if zz_in_Pn 1024 788%nat then Z.of_nat 788%nat else 1%Z) * ((if zz_in_Pn 1024 789%nat then Z.of_nat 789%nat else 1%Z) * ((if zz_in_Pn 1024 790%nat then Z.of_nat 790%nat else 1%Z) * ((if zz_in_Pn 1024 791%nat then Z.of_nat 791%nat else 1%Z) * ((if zz_in_Pn 1024 792%nat then Z.of_nat 792%nat else 1%Z) * ((if zz_in_Pn 1024 793%nat then Z.of_nat 793%nat else 1%Z) * ((if zz_in_Pn 1024 794%nat then Z.of_nat 794%nat else 1%Z) * ((if zz_in_Pn 1024 795%nat then Z.of_nat 795%nat else 1%Z) * ((if zz_in_Pn 1024 796%nat then Z.of_nat 796%nat else 1%Z) * ((if zz_in_Pn 1024 797%nat then Z.of_nat 797%nat else 1%Z) * ((if zz_in_Pn 1024 798%nat then Z.of_nat 798%nat else 1%Z) * ((if zz_in_Pn 1024 799%nat then Z.of_nat 799%nat else 1%Z) * (if zz_in_Pn 1024 800%nat then Z.of_nat 800%nat else 1%Z)))))))))))))))).
Proof.
  cbv beta iota zeta delta [piu_zz_zprod_seg Nat.add].
  pose proof (match piu_zz_inPn_1024_800 in Bid _ _ y return zz_in_Pn 1024 800 = y with | BidRefl _ _ => eq_refl end) as E800.
  rewrite E800.
  pose proof (match piu_zz_inPn_1024_799 in Bid _ _ y return zz_in_Pn 1024 799 = y with | BidRefl _ _ => eq_refl end) as E799.
  rewrite E799.
  pose proof (match piu_zz_inPn_1024_798 in Bid _ _ y return zz_in_Pn 1024 798 = y with | BidRefl _ _ => eq_refl end) as E798.
  rewrite E798.
  pose proof (match piu_zz_inPn_1024_797 in Bid _ _ y return zz_in_Pn 1024 797 = y with | BidRefl _ _ => eq_refl end) as E797.
  rewrite E797.
  pose proof (match piu_zz_inPn_1024_796 in Bid _ _ y return zz_in_Pn 1024 796 = y with | BidRefl _ _ => eq_refl end) as E796.
  rewrite E796.
  pose proof (match piu_zz_inPn_1024_795 in Bid _ _ y return zz_in_Pn 1024 795 = y with | BidRefl _ _ => eq_refl end) as E795.
  rewrite E795.
  pose proof (match piu_zz_inPn_1024_794 in Bid _ _ y return zz_in_Pn 1024 794 = y with | BidRefl _ _ => eq_refl end) as E794.
  rewrite E794.
  pose proof (match piu_zz_inPn_1024_793 in Bid _ _ y return zz_in_Pn 1024 793 = y with | BidRefl _ _ => eq_refl end) as E793.
  rewrite E793.
  pose proof (match piu_zz_inPn_1024_792 in Bid _ _ y return zz_in_Pn 1024 792 = y with | BidRefl _ _ => eq_refl end) as E792.
  rewrite E792.
  pose proof (match piu_zz_inPn_1024_791 in Bid _ _ y return zz_in_Pn 1024 791 = y with | BidRefl _ _ => eq_refl end) as E791.
  rewrite E791.
  pose proof (match piu_zz_inPn_1024_790 in Bid _ _ y return zz_in_Pn 1024 790 = y with | BidRefl _ _ => eq_refl end) as E790.
  rewrite E790.
  pose proof (match piu_zz_inPn_1024_789 in Bid _ _ y return zz_in_Pn 1024 789 = y with | BidRefl _ _ => eq_refl end) as E789.
  rewrite E789.
  pose proof (match piu_zz_inPn_1024_788 in Bid _ _ y return zz_in_Pn 1024 788 = y with | BidRefl _ _ => eq_refl end) as E788.
  rewrite E788.
  pose proof (match piu_zz_inPn_1024_787 in Bid _ _ y return zz_in_Pn 1024 787 = y with | BidRefl _ _ => eq_refl end) as E787.
  rewrite E787.
  pose proof (match piu_zz_inPn_1024_786 in Bid _ _ y return zz_in_Pn 1024 786 = y with | BidRefl _ _ => eq_refl end) as E786.
  rewrite E786.
  pose proof (match piu_zz_inPn_1024_785 in Bid _ _ y return zz_in_Pn 1024 785 = y with | BidRefl _ _ => eq_refl end) as E785.
  rewrite E785.
  apply BidRefl.
Defined.

(* Row Hb79 | piu_zz_tau_enclosure.v L2678-L2698 | block lo = 768, k = 769..784. *)
Lemma piu_zz_hb_1024_79 :
  Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 256%nat) 16%nat)
      ((if zz_in_Pn 1024 769%nat then Z.of_nat 769%nat else 1%Z) * ((if zz_in_Pn 1024 770%nat then Z.of_nat 770%nat else 1%Z) * ((if zz_in_Pn 1024 771%nat then Z.of_nat 771%nat else 1%Z) * ((if zz_in_Pn 1024 772%nat then Z.of_nat 772%nat else 1%Z) * ((if zz_in_Pn 1024 773%nat then Z.of_nat 773%nat else 1%Z) * ((if zz_in_Pn 1024 774%nat then Z.of_nat 774%nat else 1%Z) * ((if zz_in_Pn 1024 775%nat then Z.of_nat 775%nat else 1%Z) * ((if zz_in_Pn 1024 776%nat then Z.of_nat 776%nat else 1%Z) * ((if zz_in_Pn 1024 777%nat then Z.of_nat 777%nat else 1%Z) * ((if zz_in_Pn 1024 778%nat then Z.of_nat 778%nat else 1%Z) * ((if zz_in_Pn 1024 779%nat then Z.of_nat 779%nat else 1%Z) * ((if zz_in_Pn 1024 780%nat then Z.of_nat 780%nat else 1%Z) * ((if zz_in_Pn 1024 781%nat then Z.of_nat 781%nat else 1%Z) * ((if zz_in_Pn 1024 782%nat then Z.of_nat 782%nat else 1%Z) * ((if zz_in_Pn 1024 783%nat then Z.of_nat 783%nat else 1%Z) * (if zz_in_Pn 1024 784%nat then Z.of_nat 784%nat else 1%Z)))))))))))))))).
Proof.
  cbv beta iota zeta delta [piu_zz_zprod_seg Nat.add].
  pose proof (match piu_zz_inPn_1024_784 in Bid _ _ y return zz_in_Pn 1024 784 = y with | BidRefl _ _ => eq_refl end) as E784.
  rewrite E784.
  pose proof (match piu_zz_inPn_1024_783 in Bid _ _ y return zz_in_Pn 1024 783 = y with | BidRefl _ _ => eq_refl end) as E783.
  rewrite E783.
  pose proof (match piu_zz_inPn_1024_782 in Bid _ _ y return zz_in_Pn 1024 782 = y with | BidRefl _ _ => eq_refl end) as E782.
  rewrite E782.
  pose proof (match piu_zz_inPn_1024_781 in Bid _ _ y return zz_in_Pn 1024 781 = y with | BidRefl _ _ => eq_refl end) as E781.
  rewrite E781.
  pose proof (match piu_zz_inPn_1024_780 in Bid _ _ y return zz_in_Pn 1024 780 = y with | BidRefl _ _ => eq_refl end) as E780.
  rewrite E780.
  pose proof (match piu_zz_inPn_1024_779 in Bid _ _ y return zz_in_Pn 1024 779 = y with | BidRefl _ _ => eq_refl end) as E779.
  rewrite E779.
  pose proof (match piu_zz_inPn_1024_778 in Bid _ _ y return zz_in_Pn 1024 778 = y with | BidRefl _ _ => eq_refl end) as E778.
  rewrite E778.
  pose proof (match piu_zz_inPn_1024_777 in Bid _ _ y return zz_in_Pn 1024 777 = y with | BidRefl _ _ => eq_refl end) as E777.
  rewrite E777.
  pose proof (match piu_zz_inPn_1024_776 in Bid _ _ y return zz_in_Pn 1024 776 = y with | BidRefl _ _ => eq_refl end) as E776.
  rewrite E776.
  pose proof (match piu_zz_inPn_1024_775 in Bid _ _ y return zz_in_Pn 1024 775 = y with | BidRefl _ _ => eq_refl end) as E775.
  rewrite E775.
  pose proof (match piu_zz_inPn_1024_774 in Bid _ _ y return zz_in_Pn 1024 774 = y with | BidRefl _ _ => eq_refl end) as E774.
  rewrite E774.
  pose proof (match piu_zz_inPn_1024_773 in Bid _ _ y return zz_in_Pn 1024 773 = y with | BidRefl _ _ => eq_refl end) as E773.
  rewrite E773.
  pose proof (match piu_zz_inPn_1024_772 in Bid _ _ y return zz_in_Pn 1024 772 = y with | BidRefl _ _ => eq_refl end) as E772.
  rewrite E772.
  pose proof (match piu_zz_inPn_1024_771 in Bid _ _ y return zz_in_Pn 1024 771 = y with | BidRefl _ _ => eq_refl end) as E771.
  rewrite E771.
  pose proof (match piu_zz_inPn_1024_770 in Bid _ _ y return zz_in_Pn 1024 770 = y with | BidRefl _ _ => eq_refl end) as E770.
  rewrite E770.
  pose proof (match piu_zz_inPn_1024_769 in Bid _ _ y return zz_in_Pn 1024 769 = y with | BidRefl _ _ => eq_refl end) as E769.
  rewrite E769.
  apply BidRefl.
Defined.

