(* ========================================================================= *)
(* Module   : piu_zz_tau_hb_wave6                                           *)
(* Mission. Sixteen 16-wide block certificates of the 1024 face: for        *)
(*            offset d in {752,736,720,704,688,672,656,640,624,608,592,     *)
(*            576,560,544,528,512}, piu_zz_zprod_seg 1024 (512 + d) 16      *)
(*            equals, over Z, the product of Z.of_nat p over the sixteen    *)
(*            candidates p = 513 + d .. 528 + d, where the factor survives  *)
(*            exactly when zz_in_Pn 1024 p is true (vacuous factors are 1); *)
(*            each identity is carried by the Set-carried type Bid Z, so    *)
(*            the conclusion faces are extractable.                         *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (Export chain through bank3     *)
(*            holding the zz_in_Pn 1024 p decision table, p = 1025..2048;   *)
(*            through base holding piu_zz_zprod_seg :1351),                 *)
(*            piu_zz_poincare_engine, piu_zz_padic_clearing (Bid :46,       *)
(*            Bid_intro :55); Stdlib QArith/ZArith/Arith/PArith/Lia/List.  *)
(* References. The same-named baseline module of the companion source tree  *)
(*            (the sixteen statement faces relocated unchanged); the block  *)
(*            shape follows the landed sibling piu_zz_tau_hb_wave4a.        *)
(* Constructivity. Every statement face is a Set-carried Bid Z identity     *)
(*            mirroring the stdlib eq face on concrete Z carriers; the      *)
(*            constructor BidRefl :46 takes no proof argument, so no Set    *)
(*            carrier embeds a Prop component; the premise a = b of         *)
(*            Bid_intro :55 is consumed inside the proof body only. Proofs  *)
(*            are vm_compute normalisation confined to closed concrete      *)
(*            numeral pins, closed by reflexivity; zero axioms, zero        *)
(*            premises, zero admits; every lemma closes Defined so the      *)
(*            carrier stays transparent and extractable; no Qed anywhere.   *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld-Set Live>     *)
(*            "" piu_zz_tau_hb_wave6.v (single shot).                       *)
(* ========================================================================= *)

From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Export piu_zz_padic_clearing piu_zz_poincare_engine piu_zz_tau_enclosure_bank4.

(* Block 48: lo = 512 + 752, the sixteen candidates p = 1265..1280; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_48 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 752%nat) 16%nat) ((if zz_in_Pn 1024 1265%nat then Z.of_nat 1265%nat else 1%Z) * ((if zz_in_Pn 1024 1266%nat then Z.of_nat 1266%nat else 1%Z) * ((if zz_in_Pn 1024 1267%nat then Z.of_nat 1267%nat else 1%Z) * ((if zz_in_Pn 1024 1268%nat then Z.of_nat 1268%nat else 1%Z) * ((if zz_in_Pn 1024 1269%nat then Z.of_nat 1269%nat else 1%Z) * ((if zz_in_Pn 1024 1270%nat then Z.of_nat 1270%nat else 1%Z) * ((if zz_in_Pn 1024 1271%nat then Z.of_nat 1271%nat else 1%Z) * ((if zz_in_Pn 1024 1272%nat then Z.of_nat 1272%nat else 1%Z) * ((if zz_in_Pn 1024 1273%nat then Z.of_nat 1273%nat else 1%Z) * ((if zz_in_Pn 1024 1274%nat then Z.of_nat 1274%nat else 1%Z) * ((if zz_in_Pn 1024 1275%nat then Z.of_nat 1275%nat else 1%Z) * ((if zz_in_Pn 1024 1276%nat then Z.of_nat 1276%nat else 1%Z) * ((if zz_in_Pn 1024 1277%nat then Z.of_nat 1277%nat else 1%Z) * ((if zz_in_Pn 1024 1278%nat then Z.of_nat 1278%nat else 1%Z) * ((if zz_in_Pn 1024 1279%nat then Z.of_nat 1279%nat else 1%Z) * (if zz_in_Pn 1024 1280%nat then Z.of_nat 1280%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 49: lo = 512 + 736, the sixteen candidates p = 1249..1264; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_49 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 736%nat) 16%nat) ((if zz_in_Pn 1024 1249%nat then Z.of_nat 1249%nat else 1%Z) * ((if zz_in_Pn 1024 1250%nat then Z.of_nat 1250%nat else 1%Z) * ((if zz_in_Pn 1024 1251%nat then Z.of_nat 1251%nat else 1%Z) * ((if zz_in_Pn 1024 1252%nat then Z.of_nat 1252%nat else 1%Z) * ((if zz_in_Pn 1024 1253%nat then Z.of_nat 1253%nat else 1%Z) * ((if zz_in_Pn 1024 1254%nat then Z.of_nat 1254%nat else 1%Z) * ((if zz_in_Pn 1024 1255%nat then Z.of_nat 1255%nat else 1%Z) * ((if zz_in_Pn 1024 1256%nat then Z.of_nat 1256%nat else 1%Z) * ((if zz_in_Pn 1024 1257%nat then Z.of_nat 1257%nat else 1%Z) * ((if zz_in_Pn 1024 1258%nat then Z.of_nat 1258%nat else 1%Z) * ((if zz_in_Pn 1024 1259%nat then Z.of_nat 1259%nat else 1%Z) * ((if zz_in_Pn 1024 1260%nat then Z.of_nat 1260%nat else 1%Z) * ((if zz_in_Pn 1024 1261%nat then Z.of_nat 1261%nat else 1%Z) * ((if zz_in_Pn 1024 1262%nat then Z.of_nat 1262%nat else 1%Z) * ((if zz_in_Pn 1024 1263%nat then Z.of_nat 1263%nat else 1%Z) * (if zz_in_Pn 1024 1264%nat then Z.of_nat 1264%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 50: lo = 512 + 720, the sixteen candidates p = 1233..1248; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_50 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 720%nat) 16%nat) ((if zz_in_Pn 1024 1233%nat then Z.of_nat 1233%nat else 1%Z) * ((if zz_in_Pn 1024 1234%nat then Z.of_nat 1234%nat else 1%Z) * ((if zz_in_Pn 1024 1235%nat then Z.of_nat 1235%nat else 1%Z) * ((if zz_in_Pn 1024 1236%nat then Z.of_nat 1236%nat else 1%Z) * ((if zz_in_Pn 1024 1237%nat then Z.of_nat 1237%nat else 1%Z) * ((if zz_in_Pn 1024 1238%nat then Z.of_nat 1238%nat else 1%Z) * ((if zz_in_Pn 1024 1239%nat then Z.of_nat 1239%nat else 1%Z) * ((if zz_in_Pn 1024 1240%nat then Z.of_nat 1240%nat else 1%Z) * ((if zz_in_Pn 1024 1241%nat then Z.of_nat 1241%nat else 1%Z) * ((if zz_in_Pn 1024 1242%nat then Z.of_nat 1242%nat else 1%Z) * ((if zz_in_Pn 1024 1243%nat then Z.of_nat 1243%nat else 1%Z) * ((if zz_in_Pn 1024 1244%nat then Z.of_nat 1244%nat else 1%Z) * ((if zz_in_Pn 1024 1245%nat then Z.of_nat 1245%nat else 1%Z) * ((if zz_in_Pn 1024 1246%nat then Z.of_nat 1246%nat else 1%Z) * ((if zz_in_Pn 1024 1247%nat then Z.of_nat 1247%nat else 1%Z) * (if zz_in_Pn 1024 1248%nat then Z.of_nat 1248%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 51: lo = 512 + 704, the sixteen candidates p = 1217..1232; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_51 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 704%nat) 16%nat) ((if zz_in_Pn 1024 1217%nat then Z.of_nat 1217%nat else 1%Z) * ((if zz_in_Pn 1024 1218%nat then Z.of_nat 1218%nat else 1%Z) * ((if zz_in_Pn 1024 1219%nat then Z.of_nat 1219%nat else 1%Z) * ((if zz_in_Pn 1024 1220%nat then Z.of_nat 1220%nat else 1%Z) * ((if zz_in_Pn 1024 1221%nat then Z.of_nat 1221%nat else 1%Z) * ((if zz_in_Pn 1024 1222%nat then Z.of_nat 1222%nat else 1%Z) * ((if zz_in_Pn 1024 1223%nat then Z.of_nat 1223%nat else 1%Z) * ((if zz_in_Pn 1024 1224%nat then Z.of_nat 1224%nat else 1%Z) * ((if zz_in_Pn 1024 1225%nat then Z.of_nat 1225%nat else 1%Z) * ((if zz_in_Pn 1024 1226%nat then Z.of_nat 1226%nat else 1%Z) * ((if zz_in_Pn 1024 1227%nat then Z.of_nat 1227%nat else 1%Z) * ((if zz_in_Pn 1024 1228%nat then Z.of_nat 1228%nat else 1%Z) * ((if zz_in_Pn 1024 1229%nat then Z.of_nat 1229%nat else 1%Z) * ((if zz_in_Pn 1024 1230%nat then Z.of_nat 1230%nat else 1%Z) * ((if zz_in_Pn 1024 1231%nat then Z.of_nat 1231%nat else 1%Z) * (if zz_in_Pn 1024 1232%nat then Z.of_nat 1232%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 52: lo = 512 + 688, the sixteen candidates p = 1201..1216; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_52 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 688%nat) 16%nat) ((if zz_in_Pn 1024 1201%nat then Z.of_nat 1201%nat else 1%Z) * ((if zz_in_Pn 1024 1202%nat then Z.of_nat 1202%nat else 1%Z) * ((if zz_in_Pn 1024 1203%nat then Z.of_nat 1203%nat else 1%Z) * ((if zz_in_Pn 1024 1204%nat then Z.of_nat 1204%nat else 1%Z) * ((if zz_in_Pn 1024 1205%nat then Z.of_nat 1205%nat else 1%Z) * ((if zz_in_Pn 1024 1206%nat then Z.of_nat 1206%nat else 1%Z) * ((if zz_in_Pn 1024 1207%nat then Z.of_nat 1207%nat else 1%Z) * ((if zz_in_Pn 1024 1208%nat then Z.of_nat 1208%nat else 1%Z) * ((if zz_in_Pn 1024 1209%nat then Z.of_nat 1209%nat else 1%Z) * ((if zz_in_Pn 1024 1210%nat then Z.of_nat 1210%nat else 1%Z) * ((if zz_in_Pn 1024 1211%nat then Z.of_nat 1211%nat else 1%Z) * ((if zz_in_Pn 1024 1212%nat then Z.of_nat 1212%nat else 1%Z) * ((if zz_in_Pn 1024 1213%nat then Z.of_nat 1213%nat else 1%Z) * ((if zz_in_Pn 1024 1214%nat then Z.of_nat 1214%nat else 1%Z) * ((if zz_in_Pn 1024 1215%nat then Z.of_nat 1215%nat else 1%Z) * (if zz_in_Pn 1024 1216%nat then Z.of_nat 1216%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 53: lo = 512 + 672, the sixteen candidates p = 1185..1200; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_53 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 672%nat) 16%nat) ((if zz_in_Pn 1024 1185%nat then Z.of_nat 1185%nat else 1%Z) * ((if zz_in_Pn 1024 1186%nat then Z.of_nat 1186%nat else 1%Z) * ((if zz_in_Pn 1024 1187%nat then Z.of_nat 1187%nat else 1%Z) * ((if zz_in_Pn 1024 1188%nat then Z.of_nat 1188%nat else 1%Z) * ((if zz_in_Pn 1024 1189%nat then Z.of_nat 1189%nat else 1%Z) * ((if zz_in_Pn 1024 1190%nat then Z.of_nat 1190%nat else 1%Z) * ((if zz_in_Pn 1024 1191%nat then Z.of_nat 1191%nat else 1%Z) * ((if zz_in_Pn 1024 1192%nat then Z.of_nat 1192%nat else 1%Z) * ((if zz_in_Pn 1024 1193%nat then Z.of_nat 1193%nat else 1%Z) * ((if zz_in_Pn 1024 1194%nat then Z.of_nat 1194%nat else 1%Z) * ((if zz_in_Pn 1024 1195%nat then Z.of_nat 1195%nat else 1%Z) * ((if zz_in_Pn 1024 1196%nat then Z.of_nat 1196%nat else 1%Z) * ((if zz_in_Pn 1024 1197%nat then Z.of_nat 1197%nat else 1%Z) * ((if zz_in_Pn 1024 1198%nat then Z.of_nat 1198%nat else 1%Z) * ((if zz_in_Pn 1024 1199%nat then Z.of_nat 1199%nat else 1%Z) * (if zz_in_Pn 1024 1200%nat then Z.of_nat 1200%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 54: lo = 512 + 656, the sixteen candidates p = 1169..1184; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_54 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 656%nat) 16%nat) ((if zz_in_Pn 1024 1169%nat then Z.of_nat 1169%nat else 1%Z) * ((if zz_in_Pn 1024 1170%nat then Z.of_nat 1170%nat else 1%Z) * ((if zz_in_Pn 1024 1171%nat then Z.of_nat 1171%nat else 1%Z) * ((if zz_in_Pn 1024 1172%nat then Z.of_nat 1172%nat else 1%Z) * ((if zz_in_Pn 1024 1173%nat then Z.of_nat 1173%nat else 1%Z) * ((if zz_in_Pn 1024 1174%nat then Z.of_nat 1174%nat else 1%Z) * ((if zz_in_Pn 1024 1175%nat then Z.of_nat 1175%nat else 1%Z) * ((if zz_in_Pn 1024 1176%nat then Z.of_nat 1176%nat else 1%Z) * ((if zz_in_Pn 1024 1177%nat then Z.of_nat 1177%nat else 1%Z) * ((if zz_in_Pn 1024 1178%nat then Z.of_nat 1178%nat else 1%Z) * ((if zz_in_Pn 1024 1179%nat then Z.of_nat 1179%nat else 1%Z) * ((if zz_in_Pn 1024 1180%nat then Z.of_nat 1180%nat else 1%Z) * ((if zz_in_Pn 1024 1181%nat then Z.of_nat 1181%nat else 1%Z) * ((if zz_in_Pn 1024 1182%nat then Z.of_nat 1182%nat else 1%Z) * ((if zz_in_Pn 1024 1183%nat then Z.of_nat 1183%nat else 1%Z) * (if zz_in_Pn 1024 1184%nat then Z.of_nat 1184%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 55: lo = 512 + 640, the sixteen candidates p = 1153..1168; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_55 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 640%nat) 16%nat) ((if zz_in_Pn 1024 1153%nat then Z.of_nat 1153%nat else 1%Z) * ((if zz_in_Pn 1024 1154%nat then Z.of_nat 1154%nat else 1%Z) * ((if zz_in_Pn 1024 1155%nat then Z.of_nat 1155%nat else 1%Z) * ((if zz_in_Pn 1024 1156%nat then Z.of_nat 1156%nat else 1%Z) * ((if zz_in_Pn 1024 1157%nat then Z.of_nat 1157%nat else 1%Z) * ((if zz_in_Pn 1024 1158%nat then Z.of_nat 1158%nat else 1%Z) * ((if zz_in_Pn 1024 1159%nat then Z.of_nat 1159%nat else 1%Z) * ((if zz_in_Pn 1024 1160%nat then Z.of_nat 1160%nat else 1%Z) * ((if zz_in_Pn 1024 1161%nat then Z.of_nat 1161%nat else 1%Z) * ((if zz_in_Pn 1024 1162%nat then Z.of_nat 1162%nat else 1%Z) * ((if zz_in_Pn 1024 1163%nat then Z.of_nat 1163%nat else 1%Z) * ((if zz_in_Pn 1024 1164%nat then Z.of_nat 1164%nat else 1%Z) * ((if zz_in_Pn 1024 1165%nat then Z.of_nat 1165%nat else 1%Z) * ((if zz_in_Pn 1024 1166%nat then Z.of_nat 1166%nat else 1%Z) * ((if zz_in_Pn 1024 1167%nat then Z.of_nat 1167%nat else 1%Z) * (if zz_in_Pn 1024 1168%nat then Z.of_nat 1168%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 56: lo = 512 + 624, the sixteen candidates p = 1137..1152; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_56 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 624%nat) 16%nat) ((if zz_in_Pn 1024 1137%nat then Z.of_nat 1137%nat else 1%Z) * ((if zz_in_Pn 1024 1138%nat then Z.of_nat 1138%nat else 1%Z) * ((if zz_in_Pn 1024 1139%nat then Z.of_nat 1139%nat else 1%Z) * ((if zz_in_Pn 1024 1140%nat then Z.of_nat 1140%nat else 1%Z) * ((if zz_in_Pn 1024 1141%nat then Z.of_nat 1141%nat else 1%Z) * ((if zz_in_Pn 1024 1142%nat then Z.of_nat 1142%nat else 1%Z) * ((if zz_in_Pn 1024 1143%nat then Z.of_nat 1143%nat else 1%Z) * ((if zz_in_Pn 1024 1144%nat then Z.of_nat 1144%nat else 1%Z) * ((if zz_in_Pn 1024 1145%nat then Z.of_nat 1145%nat else 1%Z) * ((if zz_in_Pn 1024 1146%nat then Z.of_nat 1146%nat else 1%Z) * ((if zz_in_Pn 1024 1147%nat then Z.of_nat 1147%nat else 1%Z) * ((if zz_in_Pn 1024 1148%nat then Z.of_nat 1148%nat else 1%Z) * ((if zz_in_Pn 1024 1149%nat then Z.of_nat 1149%nat else 1%Z) * ((if zz_in_Pn 1024 1150%nat then Z.of_nat 1150%nat else 1%Z) * ((if zz_in_Pn 1024 1151%nat then Z.of_nat 1151%nat else 1%Z) * (if zz_in_Pn 1024 1152%nat then Z.of_nat 1152%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 57: lo = 512 + 608, the sixteen candidates p = 1121..1136; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_57 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 608%nat) 16%nat) ((if zz_in_Pn 1024 1121%nat then Z.of_nat 1121%nat else 1%Z) * ((if zz_in_Pn 1024 1122%nat then Z.of_nat 1122%nat else 1%Z) * ((if zz_in_Pn 1024 1123%nat then Z.of_nat 1123%nat else 1%Z) * ((if zz_in_Pn 1024 1124%nat then Z.of_nat 1124%nat else 1%Z) * ((if zz_in_Pn 1024 1125%nat then Z.of_nat 1125%nat else 1%Z) * ((if zz_in_Pn 1024 1126%nat then Z.of_nat 1126%nat else 1%Z) * ((if zz_in_Pn 1024 1127%nat then Z.of_nat 1127%nat else 1%Z) * ((if zz_in_Pn 1024 1128%nat then Z.of_nat 1128%nat else 1%Z) * ((if zz_in_Pn 1024 1129%nat then Z.of_nat 1129%nat else 1%Z) * ((if zz_in_Pn 1024 1130%nat then Z.of_nat 1130%nat else 1%Z) * ((if zz_in_Pn 1024 1131%nat then Z.of_nat 1131%nat else 1%Z) * ((if zz_in_Pn 1024 1132%nat then Z.of_nat 1132%nat else 1%Z) * ((if zz_in_Pn 1024 1133%nat then Z.of_nat 1133%nat else 1%Z) * ((if zz_in_Pn 1024 1134%nat then Z.of_nat 1134%nat else 1%Z) * ((if zz_in_Pn 1024 1135%nat then Z.of_nat 1135%nat else 1%Z) * (if zz_in_Pn 1024 1136%nat then Z.of_nat 1136%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 58: lo = 512 + 592, the sixteen candidates p = 1105..1120; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_58 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 592%nat) 16%nat) ((if zz_in_Pn 1024 1105%nat then Z.of_nat 1105%nat else 1%Z) * ((if zz_in_Pn 1024 1106%nat then Z.of_nat 1106%nat else 1%Z) * ((if zz_in_Pn 1024 1107%nat then Z.of_nat 1107%nat else 1%Z) * ((if zz_in_Pn 1024 1108%nat then Z.of_nat 1108%nat else 1%Z) * ((if zz_in_Pn 1024 1109%nat then Z.of_nat 1109%nat else 1%Z) * ((if zz_in_Pn 1024 1110%nat then Z.of_nat 1110%nat else 1%Z) * ((if zz_in_Pn 1024 1111%nat then Z.of_nat 1111%nat else 1%Z) * ((if zz_in_Pn 1024 1112%nat then Z.of_nat 1112%nat else 1%Z) * ((if zz_in_Pn 1024 1113%nat then Z.of_nat 1113%nat else 1%Z) * ((if zz_in_Pn 1024 1114%nat then Z.of_nat 1114%nat else 1%Z) * ((if zz_in_Pn 1024 1115%nat then Z.of_nat 1115%nat else 1%Z) * ((if zz_in_Pn 1024 1116%nat then Z.of_nat 1116%nat else 1%Z) * ((if zz_in_Pn 1024 1117%nat then Z.of_nat 1117%nat else 1%Z) * ((if zz_in_Pn 1024 1118%nat then Z.of_nat 1118%nat else 1%Z) * ((if zz_in_Pn 1024 1119%nat then Z.of_nat 1119%nat else 1%Z) * (if zz_in_Pn 1024 1120%nat then Z.of_nat 1120%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 59: lo = 512 + 576, the sixteen candidates p = 1089..1104; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_59 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 576%nat) 16%nat) ((if zz_in_Pn 1024 1089%nat then Z.of_nat 1089%nat else 1%Z) * ((if zz_in_Pn 1024 1090%nat then Z.of_nat 1090%nat else 1%Z) * ((if zz_in_Pn 1024 1091%nat then Z.of_nat 1091%nat else 1%Z) * ((if zz_in_Pn 1024 1092%nat then Z.of_nat 1092%nat else 1%Z) * ((if zz_in_Pn 1024 1093%nat then Z.of_nat 1093%nat else 1%Z) * ((if zz_in_Pn 1024 1094%nat then Z.of_nat 1094%nat else 1%Z) * ((if zz_in_Pn 1024 1095%nat then Z.of_nat 1095%nat else 1%Z) * ((if zz_in_Pn 1024 1096%nat then Z.of_nat 1096%nat else 1%Z) * ((if zz_in_Pn 1024 1097%nat then Z.of_nat 1097%nat else 1%Z) * ((if zz_in_Pn 1024 1098%nat then Z.of_nat 1098%nat else 1%Z) * ((if zz_in_Pn 1024 1099%nat then Z.of_nat 1099%nat else 1%Z) * ((if zz_in_Pn 1024 1100%nat then Z.of_nat 1100%nat else 1%Z) * ((if zz_in_Pn 1024 1101%nat then Z.of_nat 1101%nat else 1%Z) * ((if zz_in_Pn 1024 1102%nat then Z.of_nat 1102%nat else 1%Z) * ((if zz_in_Pn 1024 1103%nat then Z.of_nat 1103%nat else 1%Z) * (if zz_in_Pn 1024 1104%nat then Z.of_nat 1104%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 60: lo = 512 + 560, the sixteen candidates p = 1073..1088; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_60 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 560%nat) 16%nat) ((if zz_in_Pn 1024 1073%nat then Z.of_nat 1073%nat else 1%Z) * ((if zz_in_Pn 1024 1074%nat then Z.of_nat 1074%nat else 1%Z) * ((if zz_in_Pn 1024 1075%nat then Z.of_nat 1075%nat else 1%Z) * ((if zz_in_Pn 1024 1076%nat then Z.of_nat 1076%nat else 1%Z) * ((if zz_in_Pn 1024 1077%nat then Z.of_nat 1077%nat else 1%Z) * ((if zz_in_Pn 1024 1078%nat then Z.of_nat 1078%nat else 1%Z) * ((if zz_in_Pn 1024 1079%nat then Z.of_nat 1079%nat else 1%Z) * ((if zz_in_Pn 1024 1080%nat then Z.of_nat 1080%nat else 1%Z) * ((if zz_in_Pn 1024 1081%nat then Z.of_nat 1081%nat else 1%Z) * ((if zz_in_Pn 1024 1082%nat then Z.of_nat 1082%nat else 1%Z) * ((if zz_in_Pn 1024 1083%nat then Z.of_nat 1083%nat else 1%Z) * ((if zz_in_Pn 1024 1084%nat then Z.of_nat 1084%nat else 1%Z) * ((if zz_in_Pn 1024 1085%nat then Z.of_nat 1085%nat else 1%Z) * ((if zz_in_Pn 1024 1086%nat then Z.of_nat 1086%nat else 1%Z) * ((if zz_in_Pn 1024 1087%nat then Z.of_nat 1087%nat else 1%Z) * (if zz_in_Pn 1024 1088%nat then Z.of_nat 1088%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 61: lo = 512 + 544, the sixteen candidates p = 1057..1072; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_61 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 544%nat) 16%nat) ((if zz_in_Pn 1024 1057%nat then Z.of_nat 1057%nat else 1%Z) * ((if zz_in_Pn 1024 1058%nat then Z.of_nat 1058%nat else 1%Z) * ((if zz_in_Pn 1024 1059%nat then Z.of_nat 1059%nat else 1%Z) * ((if zz_in_Pn 1024 1060%nat then Z.of_nat 1060%nat else 1%Z) * ((if zz_in_Pn 1024 1061%nat then Z.of_nat 1061%nat else 1%Z) * ((if zz_in_Pn 1024 1062%nat then Z.of_nat 1062%nat else 1%Z) * ((if zz_in_Pn 1024 1063%nat then Z.of_nat 1063%nat else 1%Z) * ((if zz_in_Pn 1024 1064%nat then Z.of_nat 1064%nat else 1%Z) * ((if zz_in_Pn 1024 1065%nat then Z.of_nat 1065%nat else 1%Z) * ((if zz_in_Pn 1024 1066%nat then Z.of_nat 1066%nat else 1%Z) * ((if zz_in_Pn 1024 1067%nat then Z.of_nat 1067%nat else 1%Z) * ((if zz_in_Pn 1024 1068%nat then Z.of_nat 1068%nat else 1%Z) * ((if zz_in_Pn 1024 1069%nat then Z.of_nat 1069%nat else 1%Z) * ((if zz_in_Pn 1024 1070%nat then Z.of_nat 1070%nat else 1%Z) * ((if zz_in_Pn 1024 1071%nat then Z.of_nat 1071%nat else 1%Z) * (if zz_in_Pn 1024 1072%nat then Z.of_nat 1072%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 62: lo = 512 + 528, the sixteen candidates p = 1041..1056; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_62 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 528%nat) 16%nat) ((if zz_in_Pn 1024 1041%nat then Z.of_nat 1041%nat else 1%Z) * ((if zz_in_Pn 1024 1042%nat then Z.of_nat 1042%nat else 1%Z) * ((if zz_in_Pn 1024 1043%nat then Z.of_nat 1043%nat else 1%Z) * ((if zz_in_Pn 1024 1044%nat then Z.of_nat 1044%nat else 1%Z) * ((if zz_in_Pn 1024 1045%nat then Z.of_nat 1045%nat else 1%Z) * ((if zz_in_Pn 1024 1046%nat then Z.of_nat 1046%nat else 1%Z) * ((if zz_in_Pn 1024 1047%nat then Z.of_nat 1047%nat else 1%Z) * ((if zz_in_Pn 1024 1048%nat then Z.of_nat 1048%nat else 1%Z) * ((if zz_in_Pn 1024 1049%nat then Z.of_nat 1049%nat else 1%Z) * ((if zz_in_Pn 1024 1050%nat then Z.of_nat 1050%nat else 1%Z) * ((if zz_in_Pn 1024 1051%nat then Z.of_nat 1051%nat else 1%Z) * ((if zz_in_Pn 1024 1052%nat then Z.of_nat 1052%nat else 1%Z) * ((if zz_in_Pn 1024 1053%nat then Z.of_nat 1053%nat else 1%Z) * ((if zz_in_Pn 1024 1054%nat then Z.of_nat 1054%nat else 1%Z) * ((if zz_in_Pn 1024 1055%nat then Z.of_nat 1055%nat else 1%Z) * (if zz_in_Pn 1024 1056%nat then Z.of_nat 1056%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 63: lo = 512 + 512, the sixteen candidates p = 1025..1040; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_63 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 512%nat) 16%nat) ((if zz_in_Pn 1024 1025%nat then Z.of_nat 1025%nat else 1%Z) * ((if zz_in_Pn 1024 1026%nat then Z.of_nat 1026%nat else 1%Z) * ((if zz_in_Pn 1024 1027%nat then Z.of_nat 1027%nat else 1%Z) * ((if zz_in_Pn 1024 1028%nat then Z.of_nat 1028%nat else 1%Z) * ((if zz_in_Pn 1024 1029%nat then Z.of_nat 1029%nat else 1%Z) * ((if zz_in_Pn 1024 1030%nat then Z.of_nat 1030%nat else 1%Z) * ((if zz_in_Pn 1024 1031%nat then Z.of_nat 1031%nat else 1%Z) * ((if zz_in_Pn 1024 1032%nat then Z.of_nat 1032%nat else 1%Z) * ((if zz_in_Pn 1024 1033%nat then Z.of_nat 1033%nat else 1%Z) * ((if zz_in_Pn 1024 1034%nat then Z.of_nat 1034%nat else 1%Z) * ((if zz_in_Pn 1024 1035%nat then Z.of_nat 1035%nat else 1%Z) * ((if zz_in_Pn 1024 1036%nat then Z.of_nat 1036%nat else 1%Z) * ((if zz_in_Pn 1024 1037%nat then Z.of_nat 1037%nat else 1%Z) * ((if zz_in_Pn 1024 1038%nat then Z.of_nat 1038%nat else 1%Z) * ((if zz_in_Pn 1024 1039%nat then Z.of_nat 1039%nat else 1%Z) * (if zz_in_Pn 1024 1040%nat then Z.of_nat 1040%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Assumption audit: the sixteen theorems of this piece. *)

Print Assumptions piu_zz_hb_1024_48.
Print Assumptions piu_zz_hb_1024_49.
Print Assumptions piu_zz_hb_1024_50.
Print Assumptions piu_zz_hb_1024_51.
Print Assumptions piu_zz_hb_1024_52.
Print Assumptions piu_zz_hb_1024_53.
Print Assumptions piu_zz_hb_1024_54.
Print Assumptions piu_zz_hb_1024_55.
Print Assumptions piu_zz_hb_1024_56.
Print Assumptions piu_zz_hb_1024_57.
Print Assumptions piu_zz_hb_1024_58.
Print Assumptions piu_zz_hb_1024_59.
Print Assumptions piu_zz_hb_1024_60.
Print Assumptions piu_zz_hb_1024_61.
Print Assumptions piu_zz_hb_1024_62.
Print Assumptions piu_zz_hb_1024_63.
