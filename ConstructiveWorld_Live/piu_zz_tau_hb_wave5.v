(* ========================================================================= *)
(* Module   : piu_zz_tau_hb_wave5                                          *)
(* Mission. Sixteen 16-wide block certificates of the 1024 face: for        *)
(*            offset d in {1008, 992, 976, 960, 944, 928, 912, 896, 880, 864, *)
(*            848, 832, 816, 800, 784, 768}, the segment product               *)
(*            piu_zz_zprod_seg 1024 (512 + d) 16 equals, over Z, the product   *)
(*            of Z.of_nat p over the sixteen candidates p = 512 + d + 1 ..    *)
(*            512 + d + 16, where the factor Z.of_nat p survives exactly when *)
(*            the discretised membership bit zz_in_Pn 1024 p is true (vacuous *)
(*            factors are 1); each identity is carried by the Set-carried     *)
(*            identity type Bid Z, so the conclusion faces are extractable.   *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (exports through bank3 and      *)
(*            piu_zz_tau_enclosure_base holding piu_zz_zprod_seg :1351),    *)
(*            piu_zz_poincare_engine, piu_zz_padic_clearing (Bid :46,       *)
(*            Bid_intro :55, zz_in_Pn :365); Stdlib QArith/ZArith/          *)
(*            Arith/PArith/Lia/List.                                       *)
(* References. The same-name ConstructiveWorld-Main baseline module         *)
(*            (the sixteen statement faces relocated, the Prop eq face      *)
(*            re-carried by Bid Z); the block shape follows the landed      *)
(*            sibling piu_zz_tau_hb_wave4a.                                *)
(* Constructivity. Every statement face is a Set-carried Bid Z identity     *)
(*            mirroring the stdlib eq face on concrete Z carriers; the     *)
(*            constructor BidRefl takes no proof argument, so no Set       *)
(*            carrier embeds a Prop component.  Proofs are vm_compute      *)
(*            normalisation confined to concrete numeral pins; zero        *)
(*            axioms, zero premises, zero admits; every lemma closes       *)
(*            Defined, no Qed in this piece; the sole Prop bridge          *)
(*            consumed, Bid_intro, is opaque in its home module.           *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld-Set Live> "" piu_zz_tau_hb_wave5.v (single shot). *)
(* ========================================================================= *)

From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Export piu_zz_padic_clearing piu_zz_poincare_engine piu_zz_tau_enclosure_bank4.

(* Block 32: lo = 512 + 1008, the sixteen candidates p = 1521..1536; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_32 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1008%nat) 16%nat) (((if zz_in_Pn 1024 1521%nat then Z.of_nat 1521%nat else 1%Z) * ((if zz_in_Pn 1024 1522%nat then Z.of_nat 1522%nat else 1%Z) * ((if zz_in_Pn 1024 1523%nat then Z.of_nat 1523%nat else 1%Z) * ((if zz_in_Pn 1024 1524%nat then Z.of_nat 1524%nat else 1%Z) * ((if zz_in_Pn 1024 1525%nat then Z.of_nat 1525%nat else 1%Z) * ((if zz_in_Pn 1024 1526%nat then Z.of_nat 1526%nat else 1%Z) * ((if zz_in_Pn 1024 1527%nat then Z.of_nat 1527%nat else 1%Z) * ((if zz_in_Pn 1024 1528%nat then Z.of_nat 1528%nat else 1%Z) * ((if zz_in_Pn 1024 1529%nat then Z.of_nat 1529%nat else 1%Z) * ((if zz_in_Pn 1024 1530%nat then Z.of_nat 1530%nat else 1%Z) * ((if zz_in_Pn 1024 1531%nat then Z.of_nat 1531%nat else 1%Z) * ((if zz_in_Pn 1024 1532%nat then Z.of_nat 1532%nat else 1%Z) * ((if zz_in_Pn 1024 1533%nat then Z.of_nat 1533%nat else 1%Z) * ((if zz_in_Pn 1024 1534%nat then Z.of_nat 1534%nat else 1%Z) * ((if zz_in_Pn 1024 1535%nat then Z.of_nat 1535%nat else 1%Z) * (if zz_in_Pn 1024 1536%nat then Z.of_nat 1536%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 33: lo = 512 + 992, the sixteen candidates p = 1505..1520; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_33 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 992%nat) 16%nat) (((if zz_in_Pn 1024 1505%nat then Z.of_nat 1505%nat else 1%Z) * ((if zz_in_Pn 1024 1506%nat then Z.of_nat 1506%nat else 1%Z) * ((if zz_in_Pn 1024 1507%nat then Z.of_nat 1507%nat else 1%Z) * ((if zz_in_Pn 1024 1508%nat then Z.of_nat 1508%nat else 1%Z) * ((if zz_in_Pn 1024 1509%nat then Z.of_nat 1509%nat else 1%Z) * ((if zz_in_Pn 1024 1510%nat then Z.of_nat 1510%nat else 1%Z) * ((if zz_in_Pn 1024 1511%nat then Z.of_nat 1511%nat else 1%Z) * ((if zz_in_Pn 1024 1512%nat then Z.of_nat 1512%nat else 1%Z) * ((if zz_in_Pn 1024 1513%nat then Z.of_nat 1513%nat else 1%Z) * ((if zz_in_Pn 1024 1514%nat then Z.of_nat 1514%nat else 1%Z) * ((if zz_in_Pn 1024 1515%nat then Z.of_nat 1515%nat else 1%Z) * ((if zz_in_Pn 1024 1516%nat then Z.of_nat 1516%nat else 1%Z) * ((if zz_in_Pn 1024 1517%nat then Z.of_nat 1517%nat else 1%Z) * ((if zz_in_Pn 1024 1518%nat then Z.of_nat 1518%nat else 1%Z) * ((if zz_in_Pn 1024 1519%nat then Z.of_nat 1519%nat else 1%Z) * (if zz_in_Pn 1024 1520%nat then Z.of_nat 1520%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 34: lo = 512 + 976, the sixteen candidates p = 1489..1504; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_34 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 976%nat) 16%nat) (((if zz_in_Pn 1024 1489%nat then Z.of_nat 1489%nat else 1%Z) * ((if zz_in_Pn 1024 1490%nat then Z.of_nat 1490%nat else 1%Z) * ((if zz_in_Pn 1024 1491%nat then Z.of_nat 1491%nat else 1%Z) * ((if zz_in_Pn 1024 1492%nat then Z.of_nat 1492%nat else 1%Z) * ((if zz_in_Pn 1024 1493%nat then Z.of_nat 1493%nat else 1%Z) * ((if zz_in_Pn 1024 1494%nat then Z.of_nat 1494%nat else 1%Z) * ((if zz_in_Pn 1024 1495%nat then Z.of_nat 1495%nat else 1%Z) * ((if zz_in_Pn 1024 1496%nat then Z.of_nat 1496%nat else 1%Z) * ((if zz_in_Pn 1024 1497%nat then Z.of_nat 1497%nat else 1%Z) * ((if zz_in_Pn 1024 1498%nat then Z.of_nat 1498%nat else 1%Z) * ((if zz_in_Pn 1024 1499%nat then Z.of_nat 1499%nat else 1%Z) * ((if zz_in_Pn 1024 1500%nat then Z.of_nat 1500%nat else 1%Z) * ((if zz_in_Pn 1024 1501%nat then Z.of_nat 1501%nat else 1%Z) * ((if zz_in_Pn 1024 1502%nat then Z.of_nat 1502%nat else 1%Z) * ((if zz_in_Pn 1024 1503%nat then Z.of_nat 1503%nat else 1%Z) * (if zz_in_Pn 1024 1504%nat then Z.of_nat 1504%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 35: lo = 512 + 960, the sixteen candidates p = 1473..1488; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_35 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 960%nat) 16%nat) (((if zz_in_Pn 1024 1473%nat then Z.of_nat 1473%nat else 1%Z) * ((if zz_in_Pn 1024 1474%nat then Z.of_nat 1474%nat else 1%Z) * ((if zz_in_Pn 1024 1475%nat then Z.of_nat 1475%nat else 1%Z) * ((if zz_in_Pn 1024 1476%nat then Z.of_nat 1476%nat else 1%Z) * ((if zz_in_Pn 1024 1477%nat then Z.of_nat 1477%nat else 1%Z) * ((if zz_in_Pn 1024 1478%nat then Z.of_nat 1478%nat else 1%Z) * ((if zz_in_Pn 1024 1479%nat then Z.of_nat 1479%nat else 1%Z) * ((if zz_in_Pn 1024 1480%nat then Z.of_nat 1480%nat else 1%Z) * ((if zz_in_Pn 1024 1481%nat then Z.of_nat 1481%nat else 1%Z) * ((if zz_in_Pn 1024 1482%nat then Z.of_nat 1482%nat else 1%Z) * ((if zz_in_Pn 1024 1483%nat then Z.of_nat 1483%nat else 1%Z) * ((if zz_in_Pn 1024 1484%nat then Z.of_nat 1484%nat else 1%Z) * ((if zz_in_Pn 1024 1485%nat then Z.of_nat 1485%nat else 1%Z) * ((if zz_in_Pn 1024 1486%nat then Z.of_nat 1486%nat else 1%Z) * ((if zz_in_Pn 1024 1487%nat then Z.of_nat 1487%nat else 1%Z) * (if zz_in_Pn 1024 1488%nat then Z.of_nat 1488%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 36: lo = 512 + 944, the sixteen candidates p = 1457..1472; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_36 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 944%nat) 16%nat) (((if zz_in_Pn 1024 1457%nat then Z.of_nat 1457%nat else 1%Z) * ((if zz_in_Pn 1024 1458%nat then Z.of_nat 1458%nat else 1%Z) * ((if zz_in_Pn 1024 1459%nat then Z.of_nat 1459%nat else 1%Z) * ((if zz_in_Pn 1024 1460%nat then Z.of_nat 1460%nat else 1%Z) * ((if zz_in_Pn 1024 1461%nat then Z.of_nat 1461%nat else 1%Z) * ((if zz_in_Pn 1024 1462%nat then Z.of_nat 1462%nat else 1%Z) * ((if zz_in_Pn 1024 1463%nat then Z.of_nat 1463%nat else 1%Z) * ((if zz_in_Pn 1024 1464%nat then Z.of_nat 1464%nat else 1%Z) * ((if zz_in_Pn 1024 1465%nat then Z.of_nat 1465%nat else 1%Z) * ((if zz_in_Pn 1024 1466%nat then Z.of_nat 1466%nat else 1%Z) * ((if zz_in_Pn 1024 1467%nat then Z.of_nat 1467%nat else 1%Z) * ((if zz_in_Pn 1024 1468%nat then Z.of_nat 1468%nat else 1%Z) * ((if zz_in_Pn 1024 1469%nat then Z.of_nat 1469%nat else 1%Z) * ((if zz_in_Pn 1024 1470%nat then Z.of_nat 1470%nat else 1%Z) * ((if zz_in_Pn 1024 1471%nat then Z.of_nat 1471%nat else 1%Z) * (if zz_in_Pn 1024 1472%nat then Z.of_nat 1472%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 37: lo = 512 + 928, the sixteen candidates p = 1441..1456; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_37 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 928%nat) 16%nat) (((if zz_in_Pn 1024 1441%nat then Z.of_nat 1441%nat else 1%Z) * ((if zz_in_Pn 1024 1442%nat then Z.of_nat 1442%nat else 1%Z) * ((if zz_in_Pn 1024 1443%nat then Z.of_nat 1443%nat else 1%Z) * ((if zz_in_Pn 1024 1444%nat then Z.of_nat 1444%nat else 1%Z) * ((if zz_in_Pn 1024 1445%nat then Z.of_nat 1445%nat else 1%Z) * ((if zz_in_Pn 1024 1446%nat then Z.of_nat 1446%nat else 1%Z) * ((if zz_in_Pn 1024 1447%nat then Z.of_nat 1447%nat else 1%Z) * ((if zz_in_Pn 1024 1448%nat then Z.of_nat 1448%nat else 1%Z) * ((if zz_in_Pn 1024 1449%nat then Z.of_nat 1449%nat else 1%Z) * ((if zz_in_Pn 1024 1450%nat then Z.of_nat 1450%nat else 1%Z) * ((if zz_in_Pn 1024 1451%nat then Z.of_nat 1451%nat else 1%Z) * ((if zz_in_Pn 1024 1452%nat then Z.of_nat 1452%nat else 1%Z) * ((if zz_in_Pn 1024 1453%nat then Z.of_nat 1453%nat else 1%Z) * ((if zz_in_Pn 1024 1454%nat then Z.of_nat 1454%nat else 1%Z) * ((if zz_in_Pn 1024 1455%nat then Z.of_nat 1455%nat else 1%Z) * (if zz_in_Pn 1024 1456%nat then Z.of_nat 1456%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 38: lo = 512 + 912, the sixteen candidates p = 1425..1440; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_38 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 912%nat) 16%nat) (((if zz_in_Pn 1024 1425%nat then Z.of_nat 1425%nat else 1%Z) * ((if zz_in_Pn 1024 1426%nat then Z.of_nat 1426%nat else 1%Z) * ((if zz_in_Pn 1024 1427%nat then Z.of_nat 1427%nat else 1%Z) * ((if zz_in_Pn 1024 1428%nat then Z.of_nat 1428%nat else 1%Z) * ((if zz_in_Pn 1024 1429%nat then Z.of_nat 1429%nat else 1%Z) * ((if zz_in_Pn 1024 1430%nat then Z.of_nat 1430%nat else 1%Z) * ((if zz_in_Pn 1024 1431%nat then Z.of_nat 1431%nat else 1%Z) * ((if zz_in_Pn 1024 1432%nat then Z.of_nat 1432%nat else 1%Z) * ((if zz_in_Pn 1024 1433%nat then Z.of_nat 1433%nat else 1%Z) * ((if zz_in_Pn 1024 1434%nat then Z.of_nat 1434%nat else 1%Z) * ((if zz_in_Pn 1024 1435%nat then Z.of_nat 1435%nat else 1%Z) * ((if zz_in_Pn 1024 1436%nat then Z.of_nat 1436%nat else 1%Z) * ((if zz_in_Pn 1024 1437%nat then Z.of_nat 1437%nat else 1%Z) * ((if zz_in_Pn 1024 1438%nat then Z.of_nat 1438%nat else 1%Z) * ((if zz_in_Pn 1024 1439%nat then Z.of_nat 1439%nat else 1%Z) * (if zz_in_Pn 1024 1440%nat then Z.of_nat 1440%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 39: lo = 512 + 896, the sixteen candidates p = 1409..1424; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_39 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 896%nat) 16%nat) (((if zz_in_Pn 1024 1409%nat then Z.of_nat 1409%nat else 1%Z) * ((if zz_in_Pn 1024 1410%nat then Z.of_nat 1410%nat else 1%Z) * ((if zz_in_Pn 1024 1411%nat then Z.of_nat 1411%nat else 1%Z) * ((if zz_in_Pn 1024 1412%nat then Z.of_nat 1412%nat else 1%Z) * ((if zz_in_Pn 1024 1413%nat then Z.of_nat 1413%nat else 1%Z) * ((if zz_in_Pn 1024 1414%nat then Z.of_nat 1414%nat else 1%Z) * ((if zz_in_Pn 1024 1415%nat then Z.of_nat 1415%nat else 1%Z) * ((if zz_in_Pn 1024 1416%nat then Z.of_nat 1416%nat else 1%Z) * ((if zz_in_Pn 1024 1417%nat then Z.of_nat 1417%nat else 1%Z) * ((if zz_in_Pn 1024 1418%nat then Z.of_nat 1418%nat else 1%Z) * ((if zz_in_Pn 1024 1419%nat then Z.of_nat 1419%nat else 1%Z) * ((if zz_in_Pn 1024 1420%nat then Z.of_nat 1420%nat else 1%Z) * ((if zz_in_Pn 1024 1421%nat then Z.of_nat 1421%nat else 1%Z) * ((if zz_in_Pn 1024 1422%nat then Z.of_nat 1422%nat else 1%Z) * ((if zz_in_Pn 1024 1423%nat then Z.of_nat 1423%nat else 1%Z) * (if zz_in_Pn 1024 1424%nat then Z.of_nat 1424%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 40: lo = 512 + 880, the sixteen candidates p = 1393..1408; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_40 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 880%nat) 16%nat) (((if zz_in_Pn 1024 1393%nat then Z.of_nat 1393%nat else 1%Z) * ((if zz_in_Pn 1024 1394%nat then Z.of_nat 1394%nat else 1%Z) * ((if zz_in_Pn 1024 1395%nat then Z.of_nat 1395%nat else 1%Z) * ((if zz_in_Pn 1024 1396%nat then Z.of_nat 1396%nat else 1%Z) * ((if zz_in_Pn 1024 1397%nat then Z.of_nat 1397%nat else 1%Z) * ((if zz_in_Pn 1024 1398%nat then Z.of_nat 1398%nat else 1%Z) * ((if zz_in_Pn 1024 1399%nat then Z.of_nat 1399%nat else 1%Z) * ((if zz_in_Pn 1024 1400%nat then Z.of_nat 1400%nat else 1%Z) * ((if zz_in_Pn 1024 1401%nat then Z.of_nat 1401%nat else 1%Z) * ((if zz_in_Pn 1024 1402%nat then Z.of_nat 1402%nat else 1%Z) * ((if zz_in_Pn 1024 1403%nat then Z.of_nat 1403%nat else 1%Z) * ((if zz_in_Pn 1024 1404%nat then Z.of_nat 1404%nat else 1%Z) * ((if zz_in_Pn 1024 1405%nat then Z.of_nat 1405%nat else 1%Z) * ((if zz_in_Pn 1024 1406%nat then Z.of_nat 1406%nat else 1%Z) * ((if zz_in_Pn 1024 1407%nat then Z.of_nat 1407%nat else 1%Z) * (if zz_in_Pn 1024 1408%nat then Z.of_nat 1408%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 41: lo = 512 + 864, the sixteen candidates p = 1377..1392; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_41 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 864%nat) 16%nat) (((if zz_in_Pn 1024 1377%nat then Z.of_nat 1377%nat else 1%Z) * ((if zz_in_Pn 1024 1378%nat then Z.of_nat 1378%nat else 1%Z) * ((if zz_in_Pn 1024 1379%nat then Z.of_nat 1379%nat else 1%Z) * ((if zz_in_Pn 1024 1380%nat then Z.of_nat 1380%nat else 1%Z) * ((if zz_in_Pn 1024 1381%nat then Z.of_nat 1381%nat else 1%Z) * ((if zz_in_Pn 1024 1382%nat then Z.of_nat 1382%nat else 1%Z) * ((if zz_in_Pn 1024 1383%nat then Z.of_nat 1383%nat else 1%Z) * ((if zz_in_Pn 1024 1384%nat then Z.of_nat 1384%nat else 1%Z) * ((if zz_in_Pn 1024 1385%nat then Z.of_nat 1385%nat else 1%Z) * ((if zz_in_Pn 1024 1386%nat then Z.of_nat 1386%nat else 1%Z) * ((if zz_in_Pn 1024 1387%nat then Z.of_nat 1387%nat else 1%Z) * ((if zz_in_Pn 1024 1388%nat then Z.of_nat 1388%nat else 1%Z) * ((if zz_in_Pn 1024 1389%nat then Z.of_nat 1389%nat else 1%Z) * ((if zz_in_Pn 1024 1390%nat then Z.of_nat 1390%nat else 1%Z) * ((if zz_in_Pn 1024 1391%nat then Z.of_nat 1391%nat else 1%Z) * (if zz_in_Pn 1024 1392%nat then Z.of_nat 1392%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 42: lo = 512 + 848, the sixteen candidates p = 1361..1376; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_42 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 848%nat) 16%nat) (((if zz_in_Pn 1024 1361%nat then Z.of_nat 1361%nat else 1%Z) * ((if zz_in_Pn 1024 1362%nat then Z.of_nat 1362%nat else 1%Z) * ((if zz_in_Pn 1024 1363%nat then Z.of_nat 1363%nat else 1%Z) * ((if zz_in_Pn 1024 1364%nat then Z.of_nat 1364%nat else 1%Z) * ((if zz_in_Pn 1024 1365%nat then Z.of_nat 1365%nat else 1%Z) * ((if zz_in_Pn 1024 1366%nat then Z.of_nat 1366%nat else 1%Z) * ((if zz_in_Pn 1024 1367%nat then Z.of_nat 1367%nat else 1%Z) * ((if zz_in_Pn 1024 1368%nat then Z.of_nat 1368%nat else 1%Z) * ((if zz_in_Pn 1024 1369%nat then Z.of_nat 1369%nat else 1%Z) * ((if zz_in_Pn 1024 1370%nat then Z.of_nat 1370%nat else 1%Z) * ((if zz_in_Pn 1024 1371%nat then Z.of_nat 1371%nat else 1%Z) * ((if zz_in_Pn 1024 1372%nat then Z.of_nat 1372%nat else 1%Z) * ((if zz_in_Pn 1024 1373%nat then Z.of_nat 1373%nat else 1%Z) * ((if zz_in_Pn 1024 1374%nat then Z.of_nat 1374%nat else 1%Z) * ((if zz_in_Pn 1024 1375%nat then Z.of_nat 1375%nat else 1%Z) * (if zz_in_Pn 1024 1376%nat then Z.of_nat 1376%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 43: lo = 512 + 832, the sixteen candidates p = 1345..1360; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_43 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 832%nat) 16%nat) (((if zz_in_Pn 1024 1345%nat then Z.of_nat 1345%nat else 1%Z) * ((if zz_in_Pn 1024 1346%nat then Z.of_nat 1346%nat else 1%Z) * ((if zz_in_Pn 1024 1347%nat then Z.of_nat 1347%nat else 1%Z) * ((if zz_in_Pn 1024 1348%nat then Z.of_nat 1348%nat else 1%Z) * ((if zz_in_Pn 1024 1349%nat then Z.of_nat 1349%nat else 1%Z) * ((if zz_in_Pn 1024 1350%nat then Z.of_nat 1350%nat else 1%Z) * ((if zz_in_Pn 1024 1351%nat then Z.of_nat 1351%nat else 1%Z) * ((if zz_in_Pn 1024 1352%nat then Z.of_nat 1352%nat else 1%Z) * ((if zz_in_Pn 1024 1353%nat then Z.of_nat 1353%nat else 1%Z) * ((if zz_in_Pn 1024 1354%nat then Z.of_nat 1354%nat else 1%Z) * ((if zz_in_Pn 1024 1355%nat then Z.of_nat 1355%nat else 1%Z) * ((if zz_in_Pn 1024 1356%nat then Z.of_nat 1356%nat else 1%Z) * ((if zz_in_Pn 1024 1357%nat then Z.of_nat 1357%nat else 1%Z) * ((if zz_in_Pn 1024 1358%nat then Z.of_nat 1358%nat else 1%Z) * ((if zz_in_Pn 1024 1359%nat then Z.of_nat 1359%nat else 1%Z) * (if zz_in_Pn 1024 1360%nat then Z.of_nat 1360%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 44: lo = 512 + 816, the sixteen candidates p = 1329..1344; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_44 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 816%nat) 16%nat) (((if zz_in_Pn 1024 1329%nat then Z.of_nat 1329%nat else 1%Z) * ((if zz_in_Pn 1024 1330%nat then Z.of_nat 1330%nat else 1%Z) * ((if zz_in_Pn 1024 1331%nat then Z.of_nat 1331%nat else 1%Z) * ((if zz_in_Pn 1024 1332%nat then Z.of_nat 1332%nat else 1%Z) * ((if zz_in_Pn 1024 1333%nat then Z.of_nat 1333%nat else 1%Z) * ((if zz_in_Pn 1024 1334%nat then Z.of_nat 1334%nat else 1%Z) * ((if zz_in_Pn 1024 1335%nat then Z.of_nat 1335%nat else 1%Z) * ((if zz_in_Pn 1024 1336%nat then Z.of_nat 1336%nat else 1%Z) * ((if zz_in_Pn 1024 1337%nat then Z.of_nat 1337%nat else 1%Z) * ((if zz_in_Pn 1024 1338%nat then Z.of_nat 1338%nat else 1%Z) * ((if zz_in_Pn 1024 1339%nat then Z.of_nat 1339%nat else 1%Z) * ((if zz_in_Pn 1024 1340%nat then Z.of_nat 1340%nat else 1%Z) * ((if zz_in_Pn 1024 1341%nat then Z.of_nat 1341%nat else 1%Z) * ((if zz_in_Pn 1024 1342%nat then Z.of_nat 1342%nat else 1%Z) * ((if zz_in_Pn 1024 1343%nat then Z.of_nat 1343%nat else 1%Z) * (if zz_in_Pn 1024 1344%nat then Z.of_nat 1344%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 45: lo = 512 + 800, the sixteen candidates p = 1313..1328; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_45 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 800%nat) 16%nat) (((if zz_in_Pn 1024 1313%nat then Z.of_nat 1313%nat else 1%Z) * ((if zz_in_Pn 1024 1314%nat then Z.of_nat 1314%nat else 1%Z) * ((if zz_in_Pn 1024 1315%nat then Z.of_nat 1315%nat else 1%Z) * ((if zz_in_Pn 1024 1316%nat then Z.of_nat 1316%nat else 1%Z) * ((if zz_in_Pn 1024 1317%nat then Z.of_nat 1317%nat else 1%Z) * ((if zz_in_Pn 1024 1318%nat then Z.of_nat 1318%nat else 1%Z) * ((if zz_in_Pn 1024 1319%nat then Z.of_nat 1319%nat else 1%Z) * ((if zz_in_Pn 1024 1320%nat then Z.of_nat 1320%nat else 1%Z) * ((if zz_in_Pn 1024 1321%nat then Z.of_nat 1321%nat else 1%Z) * ((if zz_in_Pn 1024 1322%nat then Z.of_nat 1322%nat else 1%Z) * ((if zz_in_Pn 1024 1323%nat then Z.of_nat 1323%nat else 1%Z) * ((if zz_in_Pn 1024 1324%nat then Z.of_nat 1324%nat else 1%Z) * ((if zz_in_Pn 1024 1325%nat then Z.of_nat 1325%nat else 1%Z) * ((if zz_in_Pn 1024 1326%nat then Z.of_nat 1326%nat else 1%Z) * ((if zz_in_Pn 1024 1327%nat then Z.of_nat 1327%nat else 1%Z) * (if zz_in_Pn 1024 1328%nat then Z.of_nat 1328%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 46: lo = 512 + 784, the sixteen candidates p = 1297..1312; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_46 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 784%nat) 16%nat) (((if zz_in_Pn 1024 1297%nat then Z.of_nat 1297%nat else 1%Z) * ((if zz_in_Pn 1024 1298%nat then Z.of_nat 1298%nat else 1%Z) * ((if zz_in_Pn 1024 1299%nat then Z.of_nat 1299%nat else 1%Z) * ((if zz_in_Pn 1024 1300%nat then Z.of_nat 1300%nat else 1%Z) * ((if zz_in_Pn 1024 1301%nat then Z.of_nat 1301%nat else 1%Z) * ((if zz_in_Pn 1024 1302%nat then Z.of_nat 1302%nat else 1%Z) * ((if zz_in_Pn 1024 1303%nat then Z.of_nat 1303%nat else 1%Z) * ((if zz_in_Pn 1024 1304%nat then Z.of_nat 1304%nat else 1%Z) * ((if zz_in_Pn 1024 1305%nat then Z.of_nat 1305%nat else 1%Z) * ((if zz_in_Pn 1024 1306%nat then Z.of_nat 1306%nat else 1%Z) * ((if zz_in_Pn 1024 1307%nat then Z.of_nat 1307%nat else 1%Z) * ((if zz_in_Pn 1024 1308%nat then Z.of_nat 1308%nat else 1%Z) * ((if zz_in_Pn 1024 1309%nat then Z.of_nat 1309%nat else 1%Z) * ((if zz_in_Pn 1024 1310%nat then Z.of_nat 1310%nat else 1%Z) * ((if zz_in_Pn 1024 1311%nat then Z.of_nat 1311%nat else 1%Z) * (if zz_in_Pn 1024 1312%nat then Z.of_nat 1312%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 47: lo = 512 + 768, the sixteen candidates p = 1281..1296; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_47 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 768%nat) 16%nat) (((if zz_in_Pn 1024 1281%nat then Z.of_nat 1281%nat else 1%Z) * ((if zz_in_Pn 1024 1282%nat then Z.of_nat 1282%nat else 1%Z) * ((if zz_in_Pn 1024 1283%nat then Z.of_nat 1283%nat else 1%Z) * ((if zz_in_Pn 1024 1284%nat then Z.of_nat 1284%nat else 1%Z) * ((if zz_in_Pn 1024 1285%nat then Z.of_nat 1285%nat else 1%Z) * ((if zz_in_Pn 1024 1286%nat then Z.of_nat 1286%nat else 1%Z) * ((if zz_in_Pn 1024 1287%nat then Z.of_nat 1287%nat else 1%Z) * ((if zz_in_Pn 1024 1288%nat then Z.of_nat 1288%nat else 1%Z) * ((if zz_in_Pn 1024 1289%nat then Z.of_nat 1289%nat else 1%Z) * ((if zz_in_Pn 1024 1290%nat then Z.of_nat 1290%nat else 1%Z) * ((if zz_in_Pn 1024 1291%nat then Z.of_nat 1291%nat else 1%Z) * ((if zz_in_Pn 1024 1292%nat then Z.of_nat 1292%nat else 1%Z) * ((if zz_in_Pn 1024 1293%nat then Z.of_nat 1293%nat else 1%Z) * ((if zz_in_Pn 1024 1294%nat then Z.of_nat 1294%nat else 1%Z) * ((if zz_in_Pn 1024 1295%nat then Z.of_nat 1295%nat else 1%Z) * (if zz_in_Pn 1024 1296%nat then Z.of_nat 1296%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Assumption audit: the sixteen theorems of this piece. *)

Print Assumptions piu_zz_hb_1024_32.
Print Assumptions piu_zz_hb_1024_33.
Print Assumptions piu_zz_hb_1024_34.
Print Assumptions piu_zz_hb_1024_35.
Print Assumptions piu_zz_hb_1024_36.
Print Assumptions piu_zz_hb_1024_37.
Print Assumptions piu_zz_hb_1024_38.
Print Assumptions piu_zz_hb_1024_39.
Print Assumptions piu_zz_hb_1024_40.
Print Assumptions piu_zz_hb_1024_41.
Print Assumptions piu_zz_hb_1024_42.
Print Assumptions piu_zz_hb_1024_43.
Print Assumptions piu_zz_hb_1024_44.
Print Assumptions piu_zz_hb_1024_45.
Print Assumptions piu_zz_hb_1024_46.
Print Assumptions piu_zz_hb_1024_47.
