(* ========================================================================= *)
(* Module   : piu_zz_tau_enclosure_bank3                                     *)
(* Mission.  Pointwise evaluation table of zz_in_Pn 1024 k for k in          *)
(*            1025..1536 (piu_zz_inPn_1024_1025 through                      *)
(*            piu_zz_inPn_1024_1536), supporting the zz_Phi chain.           *)
(* Dependencies. piu_zz_tau_enclosure_bank2 (re-exported);                   *)
(*            piu_zz_poincare_engine; piu_zz_padic_clearing (Bid, BidRefl,   *)
(*            Bid_elim, zz_in_Pn); Stdlib QArith, ZArith, Arith, PArith,     *)
(*            Lia, List.                                                     *)
(* References. Zeilberger-Zudilin arXiv:1912.06345 (discrete prime window    *)
(*            P_n for the pi irrationality measure); piu_zz_tau_enclosure    *)
(*            third pointwise bank.                                          *)
(* Constructivity. Purely constructive, zero axioms, zero hypotheses, zero   *)
(*            Prop leakage. Every named statement is carried in Set via Bid  *)
(*            over bool and closes by a shared binary-indexed range bound    *)
(*            without per-entry unary reduction; all theorems end Defined.   *)
(* Build.    coqc -native-compiler no -q -Q . ""                             *)
(*            piu_zz_tau_enclosure_bank3.v                                   *)
(* ========================================================================= *)
Require Export piu_zz_tau_enclosure_bank2.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* ========================================================================= *)
(* Section 0. Shared Set-carried binary-indexed range refutation helper for  *)
(*            n = 1024 and 1025 <= k <= 1536.                                *)
(* ========================================================================= *)

Lemma piu_zz_inPn_1024_bank3_range : forall p : positive,
  Bid bool (Pos.ltb 1024 p && Pos.leb p 1536) true ->
  Bid bool (zz_in_Pn 1024 (Pos.to_nat p)) false.
Proof.
  intros p H.
  apply piu_zz_inPn_1024_low_window.
  assert (Heq :
    Nat.ltb (3 * (1024 mod Pos.to_nat p)) (2 * Pos.to_nat p) = false).
  { apply Bid_elim in H.
    destruct (Pos.ltb 1024 p) eqn:Hlt;
      destruct (Pos.leb p 1536) eqn:Hle;
      simpl in H; try discriminate.
    apply Pos.ltb_lt in Hlt.
    apply Pos.leb_le in Hle.
    apply Pos2Nat.inj_lt in Hlt.
    apply Pos2Nat.inj_le in Hle.
    assert (H1 : (1024 < Pos.to_nat p)%nat) by lia.
    assert (H2 : (Pos.to_nat p <= 1536)%nat) by lia.
    rewrite Nat.mod_small by exact H1.
    apply Nat.ltb_ge. lia. }
  exact (match Heq in (_ = z) return
           Bid bool
             (Nat.ltb (3 * (1024 mod Pos.to_nat p)) (2 * Pos.to_nat p)) z
         with
         | eq_refl =>
           BidRefl bool
             (Nat.ltb (3 * (1024 mod Pos.to_nat p)) (2 * Pos.to_nat p))
         end).
Defined.

(* ========================================================================= *)
(* Section 1. Pointwise zz_in_Pn 1024 k table for k = 1025..1536.            *)
(* ========================================================================= *)

Lemma piu_zz_inPn_1024_1025 : Bid bool (zz_in_Pn 1024 1025) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1025%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1026 : Bid bool (zz_in_Pn 1024 1026) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1026%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1027 : Bid bool (zz_in_Pn 1024 1027) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1027%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1028 : Bid bool (zz_in_Pn 1024 1028) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1028%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1029 : Bid bool (zz_in_Pn 1024 1029) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1029%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1030 : Bid bool (zz_in_Pn 1024 1030) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1030%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1031 : Bid bool (zz_in_Pn 1024 1031) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1031%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1032 : Bid bool (zz_in_Pn 1024 1032) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1032%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1033 : Bid bool (zz_in_Pn 1024 1033) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1033%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1034 : Bid bool (zz_in_Pn 1024 1034) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1034%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1035 : Bid bool (zz_in_Pn 1024 1035) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1035%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1036 : Bid bool (zz_in_Pn 1024 1036) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1036%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1037 : Bid bool (zz_in_Pn 1024 1037) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1037%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1038 : Bid bool (zz_in_Pn 1024 1038) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1038%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1039 : Bid bool (zz_in_Pn 1024 1039) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1039%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1040 : Bid bool (zz_in_Pn 1024 1040) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1040%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1041 : Bid bool (zz_in_Pn 1024 1041) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1041%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1042 : Bid bool (zz_in_Pn 1024 1042) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1042%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1043 : Bid bool (zz_in_Pn 1024 1043) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1043%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1044 : Bid bool (zz_in_Pn 1024 1044) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1044%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1045 : Bid bool (zz_in_Pn 1024 1045) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1045%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1046 : Bid bool (zz_in_Pn 1024 1046) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1046%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1047 : Bid bool (zz_in_Pn 1024 1047) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1047%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1048 : Bid bool (zz_in_Pn 1024 1048) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1048%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1049 : Bid bool (zz_in_Pn 1024 1049) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1049%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1050 : Bid bool (zz_in_Pn 1024 1050) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1050%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1051 : Bid bool (zz_in_Pn 1024 1051) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1051%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1052 : Bid bool (zz_in_Pn 1024 1052) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1052%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1053 : Bid bool (zz_in_Pn 1024 1053) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1053%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1054 : Bid bool (zz_in_Pn 1024 1054) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1054%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1055 : Bid bool (zz_in_Pn 1024 1055) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1055%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1056 : Bid bool (zz_in_Pn 1024 1056) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1056%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1057 : Bid bool (zz_in_Pn 1024 1057) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1057%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1058 : Bid bool (zz_in_Pn 1024 1058) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1058%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1059 : Bid bool (zz_in_Pn 1024 1059) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1059%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1060 : Bid bool (zz_in_Pn 1024 1060) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1060%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1061 : Bid bool (zz_in_Pn 1024 1061) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1061%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1062 : Bid bool (zz_in_Pn 1024 1062) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1062%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1063 : Bid bool (zz_in_Pn 1024 1063) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1063%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1064 : Bid bool (zz_in_Pn 1024 1064) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1064%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1065 : Bid bool (zz_in_Pn 1024 1065) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1065%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1066 : Bid bool (zz_in_Pn 1024 1066) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1066%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1067 : Bid bool (zz_in_Pn 1024 1067) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1067%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1068 : Bid bool (zz_in_Pn 1024 1068) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1068%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1069 : Bid bool (zz_in_Pn 1024 1069) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1069%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1070 : Bid bool (zz_in_Pn 1024 1070) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1070%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1071 : Bid bool (zz_in_Pn 1024 1071) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1071%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1072 : Bid bool (zz_in_Pn 1024 1072) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1072%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1073 : Bid bool (zz_in_Pn 1024 1073) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1073%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1074 : Bid bool (zz_in_Pn 1024 1074) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1074%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1075 : Bid bool (zz_in_Pn 1024 1075) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1075%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1076 : Bid bool (zz_in_Pn 1024 1076) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1076%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1077 : Bid bool (zz_in_Pn 1024 1077) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1077%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1078 : Bid bool (zz_in_Pn 1024 1078) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1078%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1079 : Bid bool (zz_in_Pn 1024 1079) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1079%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1080 : Bid bool (zz_in_Pn 1024 1080) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1080%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1081 : Bid bool (zz_in_Pn 1024 1081) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1081%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1082 : Bid bool (zz_in_Pn 1024 1082) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1082%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1083 : Bid bool (zz_in_Pn 1024 1083) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1083%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1084 : Bid bool (zz_in_Pn 1024 1084) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1084%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1085 : Bid bool (zz_in_Pn 1024 1085) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1085%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1086 : Bid bool (zz_in_Pn 1024 1086) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1086%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1087 : Bid bool (zz_in_Pn 1024 1087) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1087%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1088 : Bid bool (zz_in_Pn 1024 1088) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1088%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1089 : Bid bool (zz_in_Pn 1024 1089) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1089%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1090 : Bid bool (zz_in_Pn 1024 1090) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1090%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1091 : Bid bool (zz_in_Pn 1024 1091) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1091%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1092 : Bid bool (zz_in_Pn 1024 1092) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1092%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1093 : Bid bool (zz_in_Pn 1024 1093) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1093%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1094 : Bid bool (zz_in_Pn 1024 1094) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1094%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1095 : Bid bool (zz_in_Pn 1024 1095) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1095%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1096 : Bid bool (zz_in_Pn 1024 1096) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1096%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1097 : Bid bool (zz_in_Pn 1024 1097) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1097%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1098 : Bid bool (zz_in_Pn 1024 1098) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1098%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1099 : Bid bool (zz_in_Pn 1024 1099) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1099%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1100 : Bid bool (zz_in_Pn 1024 1100) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1100%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1101 : Bid bool (zz_in_Pn 1024 1101) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1101%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1102 : Bid bool (zz_in_Pn 1024 1102) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1102%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1103 : Bid bool (zz_in_Pn 1024 1103) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1103%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1104 : Bid bool (zz_in_Pn 1024 1104) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1104%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1105 : Bid bool (zz_in_Pn 1024 1105) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1105%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1106 : Bid bool (zz_in_Pn 1024 1106) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1106%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1107 : Bid bool (zz_in_Pn 1024 1107) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1107%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1108 : Bid bool (zz_in_Pn 1024 1108) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1108%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1109 : Bid bool (zz_in_Pn 1024 1109) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1109%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1110 : Bid bool (zz_in_Pn 1024 1110) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1110%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1111 : Bid bool (zz_in_Pn 1024 1111) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1111%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1112 : Bid bool (zz_in_Pn 1024 1112) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1112%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1113 : Bid bool (zz_in_Pn 1024 1113) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1113%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1114 : Bid bool (zz_in_Pn 1024 1114) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1114%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1115 : Bid bool (zz_in_Pn 1024 1115) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1115%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1116 : Bid bool (zz_in_Pn 1024 1116) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1116%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1117 : Bid bool (zz_in_Pn 1024 1117) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1117%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1118 : Bid bool (zz_in_Pn 1024 1118) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1118%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1119 : Bid bool (zz_in_Pn 1024 1119) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1119%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1120 : Bid bool (zz_in_Pn 1024 1120) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1120%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1121 : Bid bool (zz_in_Pn 1024 1121) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1121%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1122 : Bid bool (zz_in_Pn 1024 1122) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1122%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1123 : Bid bool (zz_in_Pn 1024 1123) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1123%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1124 : Bid bool (zz_in_Pn 1024 1124) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1124%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1125 : Bid bool (zz_in_Pn 1024 1125) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1125%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1126 : Bid bool (zz_in_Pn 1024 1126) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1126%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1127 : Bid bool (zz_in_Pn 1024 1127) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1127%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1128 : Bid bool (zz_in_Pn 1024 1128) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1128%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1129 : Bid bool (zz_in_Pn 1024 1129) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1129%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1130 : Bid bool (zz_in_Pn 1024 1130) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1130%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1131 : Bid bool (zz_in_Pn 1024 1131) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1131%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1132 : Bid bool (zz_in_Pn 1024 1132) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1132%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1133 : Bid bool (zz_in_Pn 1024 1133) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1133%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1134 : Bid bool (zz_in_Pn 1024 1134) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1134%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1135 : Bid bool (zz_in_Pn 1024 1135) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1135%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1136 : Bid bool (zz_in_Pn 1024 1136) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1136%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1137 : Bid bool (zz_in_Pn 1024 1137) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1137%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1138 : Bid bool (zz_in_Pn 1024 1138) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1138%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1139 : Bid bool (zz_in_Pn 1024 1139) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1139%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1140 : Bid bool (zz_in_Pn 1024 1140) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1140%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1141 : Bid bool (zz_in_Pn 1024 1141) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1141%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1142 : Bid bool (zz_in_Pn 1024 1142) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1142%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1143 : Bid bool (zz_in_Pn 1024 1143) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1143%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1144 : Bid bool (zz_in_Pn 1024 1144) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1144%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1145 : Bid bool (zz_in_Pn 1024 1145) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1145%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1146 : Bid bool (zz_in_Pn 1024 1146) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1146%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1147 : Bid bool (zz_in_Pn 1024 1147) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1147%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1148 : Bid bool (zz_in_Pn 1024 1148) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1148%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1149 : Bid bool (zz_in_Pn 1024 1149) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1149%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1150 : Bid bool (zz_in_Pn 1024 1150) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1150%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1151 : Bid bool (zz_in_Pn 1024 1151) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1151%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1152 : Bid bool (zz_in_Pn 1024 1152) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1152%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1153 : Bid bool (zz_in_Pn 1024 1153) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1153%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1154 : Bid bool (zz_in_Pn 1024 1154) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1154%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1155 : Bid bool (zz_in_Pn 1024 1155) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1155%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1156 : Bid bool (zz_in_Pn 1024 1156) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1156%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1157 : Bid bool (zz_in_Pn 1024 1157) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1157%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1158 : Bid bool (zz_in_Pn 1024 1158) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1158%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1159 : Bid bool (zz_in_Pn 1024 1159) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1159%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1160 : Bid bool (zz_in_Pn 1024 1160) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1160%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1161 : Bid bool (zz_in_Pn 1024 1161) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1161%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1162 : Bid bool (zz_in_Pn 1024 1162) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1162%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1163 : Bid bool (zz_in_Pn 1024 1163) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1163%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1164 : Bid bool (zz_in_Pn 1024 1164) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1164%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1165 : Bid bool (zz_in_Pn 1024 1165) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1165%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1166 : Bid bool (zz_in_Pn 1024 1166) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1166%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1167 : Bid bool (zz_in_Pn 1024 1167) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1167%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1168 : Bid bool (zz_in_Pn 1024 1168) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1168%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1169 : Bid bool (zz_in_Pn 1024 1169) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1169%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1170 : Bid bool (zz_in_Pn 1024 1170) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1170%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1171 : Bid bool (zz_in_Pn 1024 1171) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1171%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1172 : Bid bool (zz_in_Pn 1024 1172) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1172%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1173 : Bid bool (zz_in_Pn 1024 1173) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1173%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1174 : Bid bool (zz_in_Pn 1024 1174) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1174%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1175 : Bid bool (zz_in_Pn 1024 1175) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1175%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1176 : Bid bool (zz_in_Pn 1024 1176) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1176%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1177 : Bid bool (zz_in_Pn 1024 1177) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1177%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1178 : Bid bool (zz_in_Pn 1024 1178) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1178%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1179 : Bid bool (zz_in_Pn 1024 1179) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1179%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1180 : Bid bool (zz_in_Pn 1024 1180) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1180%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1181 : Bid bool (zz_in_Pn 1024 1181) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1181%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1182 : Bid bool (zz_in_Pn 1024 1182) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1182%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1183 : Bid bool (zz_in_Pn 1024 1183) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1183%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1184 : Bid bool (zz_in_Pn 1024 1184) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1184%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1185 : Bid bool (zz_in_Pn 1024 1185) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1185%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1186 : Bid bool (zz_in_Pn 1024 1186) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1186%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1187 : Bid bool (zz_in_Pn 1024 1187) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1187%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1188 : Bid bool (zz_in_Pn 1024 1188) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1188%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1189 : Bid bool (zz_in_Pn 1024 1189) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1189%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1190 : Bid bool (zz_in_Pn 1024 1190) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1190%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1191 : Bid bool (zz_in_Pn 1024 1191) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1191%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1192 : Bid bool (zz_in_Pn 1024 1192) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1192%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1193 : Bid bool (zz_in_Pn 1024 1193) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1193%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1194 : Bid bool (zz_in_Pn 1024 1194) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1194%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1195 : Bid bool (zz_in_Pn 1024 1195) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1195%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1196 : Bid bool (zz_in_Pn 1024 1196) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1196%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1197 : Bid bool (zz_in_Pn 1024 1197) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1197%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1198 : Bid bool (zz_in_Pn 1024 1198) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1198%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1199 : Bid bool (zz_in_Pn 1024 1199) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1199%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1200 : Bid bool (zz_in_Pn 1024 1200) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1200%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1201 : Bid bool (zz_in_Pn 1024 1201) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1201%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1202 : Bid bool (zz_in_Pn 1024 1202) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1202%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1203 : Bid bool (zz_in_Pn 1024 1203) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1203%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1204 : Bid bool (zz_in_Pn 1024 1204) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1204%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1205 : Bid bool (zz_in_Pn 1024 1205) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1205%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1206 : Bid bool (zz_in_Pn 1024 1206) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1206%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1207 : Bid bool (zz_in_Pn 1024 1207) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1207%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1208 : Bid bool (zz_in_Pn 1024 1208) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1208%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1209 : Bid bool (zz_in_Pn 1024 1209) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1209%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1210 : Bid bool (zz_in_Pn 1024 1210) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1210%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1211 : Bid bool (zz_in_Pn 1024 1211) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1211%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1212 : Bid bool (zz_in_Pn 1024 1212) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1212%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1213 : Bid bool (zz_in_Pn 1024 1213) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1213%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1214 : Bid bool (zz_in_Pn 1024 1214) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1214%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1215 : Bid bool (zz_in_Pn 1024 1215) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1215%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1216 : Bid bool (zz_in_Pn 1024 1216) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1216%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1217 : Bid bool (zz_in_Pn 1024 1217) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1217%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1218 : Bid bool (zz_in_Pn 1024 1218) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1218%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1219 : Bid bool (zz_in_Pn 1024 1219) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1219%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1220 : Bid bool (zz_in_Pn 1024 1220) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1220%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1221 : Bid bool (zz_in_Pn 1024 1221) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1221%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1222 : Bid bool (zz_in_Pn 1024 1222) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1222%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1223 : Bid bool (zz_in_Pn 1024 1223) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1223%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1224 : Bid bool (zz_in_Pn 1024 1224) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1224%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1225 : Bid bool (zz_in_Pn 1024 1225) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1225%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1226 : Bid bool (zz_in_Pn 1024 1226) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1226%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1227 : Bid bool (zz_in_Pn 1024 1227) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1227%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1228 : Bid bool (zz_in_Pn 1024 1228) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1228%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1229 : Bid bool (zz_in_Pn 1024 1229) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1229%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1230 : Bid bool (zz_in_Pn 1024 1230) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1230%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1231 : Bid bool (zz_in_Pn 1024 1231) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1231%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1232 : Bid bool (zz_in_Pn 1024 1232) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1232%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1233 : Bid bool (zz_in_Pn 1024 1233) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1233%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1234 : Bid bool (zz_in_Pn 1024 1234) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1234%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1235 : Bid bool (zz_in_Pn 1024 1235) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1235%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1236 : Bid bool (zz_in_Pn 1024 1236) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1236%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1237 : Bid bool (zz_in_Pn 1024 1237) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1237%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1238 : Bid bool (zz_in_Pn 1024 1238) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1238%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1239 : Bid bool (zz_in_Pn 1024 1239) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1239%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1240 : Bid bool (zz_in_Pn 1024 1240) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1240%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1241 : Bid bool (zz_in_Pn 1024 1241) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1241%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1242 : Bid bool (zz_in_Pn 1024 1242) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1242%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1243 : Bid bool (zz_in_Pn 1024 1243) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1243%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1244 : Bid bool (zz_in_Pn 1024 1244) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1244%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1245 : Bid bool (zz_in_Pn 1024 1245) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1245%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1246 : Bid bool (zz_in_Pn 1024 1246) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1246%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1247 : Bid bool (zz_in_Pn 1024 1247) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1247%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1248 : Bid bool (zz_in_Pn 1024 1248) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1248%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1249 : Bid bool (zz_in_Pn 1024 1249) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1249%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1250 : Bid bool (zz_in_Pn 1024 1250) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1250%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1251 : Bid bool (zz_in_Pn 1024 1251) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1251%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1252 : Bid bool (zz_in_Pn 1024 1252) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1252%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1253 : Bid bool (zz_in_Pn 1024 1253) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1253%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1254 : Bid bool (zz_in_Pn 1024 1254) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1254%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1255 : Bid bool (zz_in_Pn 1024 1255) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1255%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1256 : Bid bool (zz_in_Pn 1024 1256) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1256%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1257 : Bid bool (zz_in_Pn 1024 1257) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1257%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1258 : Bid bool (zz_in_Pn 1024 1258) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1258%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1259 : Bid bool (zz_in_Pn 1024 1259) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1259%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1260 : Bid bool (zz_in_Pn 1024 1260) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1260%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1261 : Bid bool (zz_in_Pn 1024 1261) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1261%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1262 : Bid bool (zz_in_Pn 1024 1262) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1262%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1263 : Bid bool (zz_in_Pn 1024 1263) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1263%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1264 : Bid bool (zz_in_Pn 1024 1264) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1264%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1265 : Bid bool (zz_in_Pn 1024 1265) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1265%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1266 : Bid bool (zz_in_Pn 1024 1266) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1266%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1267 : Bid bool (zz_in_Pn 1024 1267) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1267%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1268 : Bid bool (zz_in_Pn 1024 1268) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1268%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1269 : Bid bool (zz_in_Pn 1024 1269) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1269%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1270 : Bid bool (zz_in_Pn 1024 1270) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1270%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1271 : Bid bool (zz_in_Pn 1024 1271) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1271%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1272 : Bid bool (zz_in_Pn 1024 1272) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1272%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1273 : Bid bool (zz_in_Pn 1024 1273) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1273%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1274 : Bid bool (zz_in_Pn 1024 1274) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1274%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1275 : Bid bool (zz_in_Pn 1024 1275) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1275%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1276 : Bid bool (zz_in_Pn 1024 1276) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1276%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1277 : Bid bool (zz_in_Pn 1024 1277) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1277%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1278 : Bid bool (zz_in_Pn 1024 1278) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1278%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1279 : Bid bool (zz_in_Pn 1024 1279) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1279%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1280 : Bid bool (zz_in_Pn 1024 1280) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1280%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1281 : Bid bool (zz_in_Pn 1024 1281) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1281%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1282 : Bid bool (zz_in_Pn 1024 1282) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1282%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1283 : Bid bool (zz_in_Pn 1024 1283) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1283%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1284 : Bid bool (zz_in_Pn 1024 1284) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1284%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1285 : Bid bool (zz_in_Pn 1024 1285) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1285%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1286 : Bid bool (zz_in_Pn 1024 1286) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1286%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1287 : Bid bool (zz_in_Pn 1024 1287) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1287%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1288 : Bid bool (zz_in_Pn 1024 1288) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1288%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1289 : Bid bool (zz_in_Pn 1024 1289) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1289%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1290 : Bid bool (zz_in_Pn 1024 1290) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1290%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1291 : Bid bool (zz_in_Pn 1024 1291) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1291%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1292 : Bid bool (zz_in_Pn 1024 1292) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1292%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1293 : Bid bool (zz_in_Pn 1024 1293) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1293%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1294 : Bid bool (zz_in_Pn 1024 1294) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1294%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1295 : Bid bool (zz_in_Pn 1024 1295) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1295%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1296 : Bid bool (zz_in_Pn 1024 1296) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1296%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1297 : Bid bool (zz_in_Pn 1024 1297) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1297%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1298 : Bid bool (zz_in_Pn 1024 1298) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1298%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1299 : Bid bool (zz_in_Pn 1024 1299) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1299%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1300 : Bid bool (zz_in_Pn 1024 1300) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1300%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1301 : Bid bool (zz_in_Pn 1024 1301) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1301%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1302 : Bid bool (zz_in_Pn 1024 1302) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1302%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1303 : Bid bool (zz_in_Pn 1024 1303) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1303%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1304 : Bid bool (zz_in_Pn 1024 1304) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1304%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1305 : Bid bool (zz_in_Pn 1024 1305) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1305%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1306 : Bid bool (zz_in_Pn 1024 1306) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1306%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1307 : Bid bool (zz_in_Pn 1024 1307) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1307%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1308 : Bid bool (zz_in_Pn 1024 1308) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1308%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1309 : Bid bool (zz_in_Pn 1024 1309) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1309%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1310 : Bid bool (zz_in_Pn 1024 1310) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1310%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1311 : Bid bool (zz_in_Pn 1024 1311) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1311%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1312 : Bid bool (zz_in_Pn 1024 1312) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1312%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1313 : Bid bool (zz_in_Pn 1024 1313) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1313%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1314 : Bid bool (zz_in_Pn 1024 1314) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1314%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1315 : Bid bool (zz_in_Pn 1024 1315) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1315%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1316 : Bid bool (zz_in_Pn 1024 1316) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1316%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1317 : Bid bool (zz_in_Pn 1024 1317) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1317%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1318 : Bid bool (zz_in_Pn 1024 1318) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1318%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1319 : Bid bool (zz_in_Pn 1024 1319) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1319%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1320 : Bid bool (zz_in_Pn 1024 1320) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1320%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1321 : Bid bool (zz_in_Pn 1024 1321) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1321%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1322 : Bid bool (zz_in_Pn 1024 1322) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1322%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1323 : Bid bool (zz_in_Pn 1024 1323) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1323%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1324 : Bid bool (zz_in_Pn 1024 1324) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1324%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1325 : Bid bool (zz_in_Pn 1024 1325) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1325%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1326 : Bid bool (zz_in_Pn 1024 1326) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1326%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1327 : Bid bool (zz_in_Pn 1024 1327) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1327%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1328 : Bid bool (zz_in_Pn 1024 1328) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1328%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1329 : Bid bool (zz_in_Pn 1024 1329) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1329%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1330 : Bid bool (zz_in_Pn 1024 1330) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1330%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1331 : Bid bool (zz_in_Pn 1024 1331) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1331%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1332 : Bid bool (zz_in_Pn 1024 1332) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1332%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1333 : Bid bool (zz_in_Pn 1024 1333) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1333%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1334 : Bid bool (zz_in_Pn 1024 1334) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1334%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1335 : Bid bool (zz_in_Pn 1024 1335) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1335%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1336 : Bid bool (zz_in_Pn 1024 1336) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1336%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1337 : Bid bool (zz_in_Pn 1024 1337) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1337%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1338 : Bid bool (zz_in_Pn 1024 1338) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1338%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1339 : Bid bool (zz_in_Pn 1024 1339) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1339%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1340 : Bid bool (zz_in_Pn 1024 1340) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1340%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1341 : Bid bool (zz_in_Pn 1024 1341) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1341%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1342 : Bid bool (zz_in_Pn 1024 1342) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1342%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1343 : Bid bool (zz_in_Pn 1024 1343) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1343%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1344 : Bid bool (zz_in_Pn 1024 1344) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1344%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1345 : Bid bool (zz_in_Pn 1024 1345) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1345%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1346 : Bid bool (zz_in_Pn 1024 1346) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1346%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1347 : Bid bool (zz_in_Pn 1024 1347) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1347%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1348 : Bid bool (zz_in_Pn 1024 1348) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1348%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1349 : Bid bool (zz_in_Pn 1024 1349) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1349%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1350 : Bid bool (zz_in_Pn 1024 1350) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1350%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1351 : Bid bool (zz_in_Pn 1024 1351) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1351%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1352 : Bid bool (zz_in_Pn 1024 1352) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1352%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1353 : Bid bool (zz_in_Pn 1024 1353) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1353%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1354 : Bid bool (zz_in_Pn 1024 1354) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1354%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1355 : Bid bool (zz_in_Pn 1024 1355) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1355%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1356 : Bid bool (zz_in_Pn 1024 1356) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1356%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1357 : Bid bool (zz_in_Pn 1024 1357) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1357%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1358 : Bid bool (zz_in_Pn 1024 1358) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1358%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1359 : Bid bool (zz_in_Pn 1024 1359) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1359%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1360 : Bid bool (zz_in_Pn 1024 1360) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1360%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1361 : Bid bool (zz_in_Pn 1024 1361) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1361%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1362 : Bid bool (zz_in_Pn 1024 1362) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1362%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1363 : Bid bool (zz_in_Pn 1024 1363) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1363%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1364 : Bid bool (zz_in_Pn 1024 1364) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1364%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1365 : Bid bool (zz_in_Pn 1024 1365) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1365%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1366 : Bid bool (zz_in_Pn 1024 1366) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1366%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1367 : Bid bool (zz_in_Pn 1024 1367) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1367%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1368 : Bid bool (zz_in_Pn 1024 1368) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1368%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1369 : Bid bool (zz_in_Pn 1024 1369) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1369%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1370 : Bid bool (zz_in_Pn 1024 1370) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1370%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1371 : Bid bool (zz_in_Pn 1024 1371) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1371%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1372 : Bid bool (zz_in_Pn 1024 1372) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1372%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1373 : Bid bool (zz_in_Pn 1024 1373) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1373%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1374 : Bid bool (zz_in_Pn 1024 1374) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1374%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1375 : Bid bool (zz_in_Pn 1024 1375) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1375%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1376 : Bid bool (zz_in_Pn 1024 1376) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1376%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1377 : Bid bool (zz_in_Pn 1024 1377) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1377%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1378 : Bid bool (zz_in_Pn 1024 1378) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1378%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1379 : Bid bool (zz_in_Pn 1024 1379) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1379%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1380 : Bid bool (zz_in_Pn 1024 1380) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1380%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1381 : Bid bool (zz_in_Pn 1024 1381) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1381%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1382 : Bid bool (zz_in_Pn 1024 1382) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1382%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1383 : Bid bool (zz_in_Pn 1024 1383) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1383%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1384 : Bid bool (zz_in_Pn 1024 1384) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1384%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1385 : Bid bool (zz_in_Pn 1024 1385) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1385%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1386 : Bid bool (zz_in_Pn 1024 1386) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1386%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1387 : Bid bool (zz_in_Pn 1024 1387) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1387%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1388 : Bid bool (zz_in_Pn 1024 1388) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1388%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1389 : Bid bool (zz_in_Pn 1024 1389) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1389%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1390 : Bid bool (zz_in_Pn 1024 1390) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1390%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1391 : Bid bool (zz_in_Pn 1024 1391) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1391%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1392 : Bid bool (zz_in_Pn 1024 1392) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1392%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1393 : Bid bool (zz_in_Pn 1024 1393) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1393%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1394 : Bid bool (zz_in_Pn 1024 1394) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1394%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1395 : Bid bool (zz_in_Pn 1024 1395) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1395%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1396 : Bid bool (zz_in_Pn 1024 1396) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1396%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1397 : Bid bool (zz_in_Pn 1024 1397) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1397%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1398 : Bid bool (zz_in_Pn 1024 1398) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1398%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1399 : Bid bool (zz_in_Pn 1024 1399) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1399%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1400 : Bid bool (zz_in_Pn 1024 1400) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1400%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1401 : Bid bool (zz_in_Pn 1024 1401) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1401%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1402 : Bid bool (zz_in_Pn 1024 1402) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1402%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1403 : Bid bool (zz_in_Pn 1024 1403) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1403%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1404 : Bid bool (zz_in_Pn 1024 1404) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1404%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1405 : Bid bool (zz_in_Pn 1024 1405) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1405%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1406 : Bid bool (zz_in_Pn 1024 1406) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1406%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1407 : Bid bool (zz_in_Pn 1024 1407) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1407%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1408 : Bid bool (zz_in_Pn 1024 1408) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1408%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1409 : Bid bool (zz_in_Pn 1024 1409) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1409%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1410 : Bid bool (zz_in_Pn 1024 1410) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1410%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1411 : Bid bool (zz_in_Pn 1024 1411) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1411%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1412 : Bid bool (zz_in_Pn 1024 1412) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1412%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1413 : Bid bool (zz_in_Pn 1024 1413) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1413%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1414 : Bid bool (zz_in_Pn 1024 1414) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1414%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1415 : Bid bool (zz_in_Pn 1024 1415) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1415%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1416 : Bid bool (zz_in_Pn 1024 1416) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1416%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1417 : Bid bool (zz_in_Pn 1024 1417) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1417%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1418 : Bid bool (zz_in_Pn 1024 1418) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1418%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1419 : Bid bool (zz_in_Pn 1024 1419) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1419%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1420 : Bid bool (zz_in_Pn 1024 1420) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1420%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1421 : Bid bool (zz_in_Pn 1024 1421) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1421%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1422 : Bid bool (zz_in_Pn 1024 1422) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1422%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1423 : Bid bool (zz_in_Pn 1024 1423) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1423%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1424 : Bid bool (zz_in_Pn 1024 1424) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1424%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1425 : Bid bool (zz_in_Pn 1024 1425) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1425%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1426 : Bid bool (zz_in_Pn 1024 1426) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1426%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1427 : Bid bool (zz_in_Pn 1024 1427) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1427%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1428 : Bid bool (zz_in_Pn 1024 1428) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1428%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1429 : Bid bool (zz_in_Pn 1024 1429) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1429%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1430 : Bid bool (zz_in_Pn 1024 1430) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1430%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1431 : Bid bool (zz_in_Pn 1024 1431) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1431%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1432 : Bid bool (zz_in_Pn 1024 1432) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1432%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1433 : Bid bool (zz_in_Pn 1024 1433) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1433%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1434 : Bid bool (zz_in_Pn 1024 1434) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1434%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1435 : Bid bool (zz_in_Pn 1024 1435) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1435%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1436 : Bid bool (zz_in_Pn 1024 1436) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1436%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1437 : Bid bool (zz_in_Pn 1024 1437) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1437%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1438 : Bid bool (zz_in_Pn 1024 1438) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1438%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1439 : Bid bool (zz_in_Pn 1024 1439) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1439%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1440 : Bid bool (zz_in_Pn 1024 1440) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1440%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1441 : Bid bool (zz_in_Pn 1024 1441) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1441%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1442 : Bid bool (zz_in_Pn 1024 1442) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1442%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1443 : Bid bool (zz_in_Pn 1024 1443) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1443%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1444 : Bid bool (zz_in_Pn 1024 1444) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1444%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1445 : Bid bool (zz_in_Pn 1024 1445) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1445%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1446 : Bid bool (zz_in_Pn 1024 1446) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1446%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1447 : Bid bool (zz_in_Pn 1024 1447) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1447%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1448 : Bid bool (zz_in_Pn 1024 1448) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1448%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1449 : Bid bool (zz_in_Pn 1024 1449) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1449%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1450 : Bid bool (zz_in_Pn 1024 1450) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1450%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1451 : Bid bool (zz_in_Pn 1024 1451) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1451%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1452 : Bid bool (zz_in_Pn 1024 1452) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1452%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1453 : Bid bool (zz_in_Pn 1024 1453) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1453%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1454 : Bid bool (zz_in_Pn 1024 1454) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1454%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1455 : Bid bool (zz_in_Pn 1024 1455) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1455%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1456 : Bid bool (zz_in_Pn 1024 1456) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1456%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1457 : Bid bool (zz_in_Pn 1024 1457) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1457%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1458 : Bid bool (zz_in_Pn 1024 1458) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1458%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1459 : Bid bool (zz_in_Pn 1024 1459) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1459%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1460 : Bid bool (zz_in_Pn 1024 1460) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1460%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1461 : Bid bool (zz_in_Pn 1024 1461) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1461%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1462 : Bid bool (zz_in_Pn 1024 1462) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1462%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1463 : Bid bool (zz_in_Pn 1024 1463) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1463%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1464 : Bid bool (zz_in_Pn 1024 1464) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1464%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1465 : Bid bool (zz_in_Pn 1024 1465) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1465%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1466 : Bid bool (zz_in_Pn 1024 1466) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1466%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1467 : Bid bool (zz_in_Pn 1024 1467) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1467%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1468 : Bid bool (zz_in_Pn 1024 1468) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1468%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1469 : Bid bool (zz_in_Pn 1024 1469) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1469%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1470 : Bid bool (zz_in_Pn 1024 1470) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1470%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1471 : Bid bool (zz_in_Pn 1024 1471) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1471%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1472 : Bid bool (zz_in_Pn 1024 1472) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1472%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1473 : Bid bool (zz_in_Pn 1024 1473) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1473%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1474 : Bid bool (zz_in_Pn 1024 1474) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1474%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1475 : Bid bool (zz_in_Pn 1024 1475) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1475%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1476 : Bid bool (zz_in_Pn 1024 1476) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1476%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1477 : Bid bool (zz_in_Pn 1024 1477) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1477%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1478 : Bid bool (zz_in_Pn 1024 1478) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1478%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1479 : Bid bool (zz_in_Pn 1024 1479) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1479%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1480 : Bid bool (zz_in_Pn 1024 1480) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1480%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1481 : Bid bool (zz_in_Pn 1024 1481) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1481%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1482 : Bid bool (zz_in_Pn 1024 1482) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1482%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1483 : Bid bool (zz_in_Pn 1024 1483) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1483%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1484 : Bid bool (zz_in_Pn 1024 1484) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1484%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1485 : Bid bool (zz_in_Pn 1024 1485) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1485%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1486 : Bid bool (zz_in_Pn 1024 1486) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1486%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1487 : Bid bool (zz_in_Pn 1024 1487) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1487%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1488 : Bid bool (zz_in_Pn 1024 1488) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1488%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1489 : Bid bool (zz_in_Pn 1024 1489) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1489%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1490 : Bid bool (zz_in_Pn 1024 1490) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1490%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1491 : Bid bool (zz_in_Pn 1024 1491) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1491%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1492 : Bid bool (zz_in_Pn 1024 1492) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1492%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1493 : Bid bool (zz_in_Pn 1024 1493) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1493%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1494 : Bid bool (zz_in_Pn 1024 1494) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1494%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1495 : Bid bool (zz_in_Pn 1024 1495) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1495%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1496 : Bid bool (zz_in_Pn 1024 1496) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1496%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1497 : Bid bool (zz_in_Pn 1024 1497) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1497%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1498 : Bid bool (zz_in_Pn 1024 1498) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1498%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1499 : Bid bool (zz_in_Pn 1024 1499) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1499%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1500 : Bid bool (zz_in_Pn 1024 1500) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1500%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1501 : Bid bool (zz_in_Pn 1024 1501) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1501%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1502 : Bid bool (zz_in_Pn 1024 1502) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1502%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1503 : Bid bool (zz_in_Pn 1024 1503) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1503%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1504 : Bid bool (zz_in_Pn 1024 1504) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1504%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1505 : Bid bool (zz_in_Pn 1024 1505) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1505%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1506 : Bid bool (zz_in_Pn 1024 1506) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1506%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1507 : Bid bool (zz_in_Pn 1024 1507) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1507%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1508 : Bid bool (zz_in_Pn 1024 1508) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1508%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1509 : Bid bool (zz_in_Pn 1024 1509) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1509%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1510 : Bid bool (zz_in_Pn 1024 1510) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1510%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1511 : Bid bool (zz_in_Pn 1024 1511) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1511%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1512 : Bid bool (zz_in_Pn 1024 1512) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1512%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1513 : Bid bool (zz_in_Pn 1024 1513) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1513%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1514 : Bid bool (zz_in_Pn 1024 1514) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1514%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1515 : Bid bool (zz_in_Pn 1024 1515) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1515%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1516 : Bid bool (zz_in_Pn 1024 1516) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1516%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1517 : Bid bool (zz_in_Pn 1024 1517) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1517%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1518 : Bid bool (zz_in_Pn 1024 1518) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1518%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1519 : Bid bool (zz_in_Pn 1024 1519) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1519%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1520 : Bid bool (zz_in_Pn 1024 1520) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1520%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1521 : Bid bool (zz_in_Pn 1024 1521) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1521%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1522 : Bid bool (zz_in_Pn 1024 1522) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1522%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1523 : Bid bool (zz_in_Pn 1024 1523) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1523%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1524 : Bid bool (zz_in_Pn 1024 1524) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1524%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1525 : Bid bool (zz_in_Pn 1024 1525) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1525%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1526 : Bid bool (zz_in_Pn 1024 1526) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1526%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1527 : Bid bool (zz_in_Pn 1024 1527) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1527%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1528 : Bid bool (zz_in_Pn 1024 1528) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1528%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1529 : Bid bool (zz_in_Pn 1024 1529) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1529%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1530 : Bid bool (zz_in_Pn 1024 1530) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1530%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1531 : Bid bool (zz_in_Pn 1024 1531) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1531%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1532 : Bid bool (zz_in_Pn 1024 1532) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1532%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1533 : Bid bool (zz_in_Pn 1024 1533) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1533%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1534 : Bid bool (zz_in_Pn 1024 1534) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1534%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1535 : Bid bool (zz_in_Pn 1024 1535) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1535%positive (BidRefl bool true)).
Defined.

Lemma piu_zz_inPn_1024_1536 : Bid bool (zz_in_Pn 1024 1536) false.
Proof.
  exact (piu_zz_inPn_1024_bank3_range 1536%positive (BidRefl bool true)).
Defined.
