(* ========================================================================= *)
(* Module   : piu_zz_tau_hb_wave4d                                          *)
(* Mission. Four 16-wide block certificates of the 1024 face: for offset    *)
(*            d in {1072, 1056, 1040, 1024}, the segment product            *)
(*            piu_zz_zprod_seg 1024 (512 + d) 16 equals, over Z, the        *)
(*            product of Z.of_nat p over the sixteen candidates            *)
(*            p = 512 + d + 1 .. 512 + d + 16, where the factor Z.of_nat p *)
(*            survives exactly when the discretised membership bit          *)
(*            zz_in_Pn 1024 p is true (vacuous factors are 1).  Each of    *)
(*            the four identities is carried by the Set-carried identity   *)
(*            type Bid Z, so the conclusion faces are extractable.         *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (decision table for            *)
(*            zz_in_Pn 1024 p, p = 1537..2048; exports through             *)
(*            piu_zz_tau_enclosure_base holding piu_zz_zprod_seg :1351),   *)
(*            piu_zz_poincare_engine, piu_zz_padic_clearing (Bid :46,      *)
(*            Bid_intro :55); Stdlib QArith/ZArith/Arith/PArith/Lia/List. *)
(* References. The same-name ConstructiveWorld-Main baseline module        *)
(*            (the four statement faces relocated unchanged); the sibling  *)
(*            landed carrier piu_zz_tau_hb_wave4a of the same block shape. *)
(* Constructivity. Every statement face is a Set-carried Bid Z identity    *)
(*            mirroring the stdlib eq face on concrete Z carriers; the   *)
(*            constructor BidRefl takes no proof argument, so no Set     *)
(*            carrier embeds a Prop component; the Prop face a = b appears *)
(*            only in proof bodies via Bid_intro.  Proofs are vm_compute   *)
(*            normalisations confined to fully concrete numeral pins,      *)
(*            closed by reflexivity; zero axioms, zero premises, zero      *)
(*            admits; every lemma closes Defined; transparent, no Qed.     *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld-Set Live>    *)
(*            "" piu_zz_tau_hb_wave4d.v (single shot).                     *)
(* ========================================================================= *)
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Export piu_zz_padic_clearing piu_zz_poincare_engine piu_zz_tau_enclosure_bank4.
(* Block 28: lo = 512 + 1072, the sixteen candidates p = 1585..1600; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_28 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1072%nat) 16%nat) (((if zz_in_Pn 1024 1585%nat then Z.of_nat 1585%nat else 1%Z) * ((if zz_in_Pn 1024 1586%nat then Z.of_nat 1586%nat else 1%Z) * ((if zz_in_Pn 1024 1587%nat then Z.of_nat 1587%nat else 1%Z) * ((if zz_in_Pn 1024 1588%nat then Z.of_nat 1588%nat else 1%Z) * ((if zz_in_Pn 1024 1589%nat then Z.of_nat 1589%nat else 1%Z) * ((if zz_in_Pn 1024 1590%nat then Z.of_nat 1590%nat else 1%Z) * ((if zz_in_Pn 1024 1591%nat then Z.of_nat 1591%nat else 1%Z) * ((if zz_in_Pn 1024 1592%nat then Z.of_nat 1592%nat else 1%Z) * ((if zz_in_Pn 1024 1593%nat then Z.of_nat 1593%nat else 1%Z) * ((if zz_in_Pn 1024 1594%nat then Z.of_nat 1594%nat else 1%Z) * ((if zz_in_Pn 1024 1595%nat then Z.of_nat 1595%nat else 1%Z) * ((if zz_in_Pn 1024 1596%nat then Z.of_nat 1596%nat else 1%Z) * ((if zz_in_Pn 1024 1597%nat then Z.of_nat 1597%nat else 1%Z) * ((if zz_in_Pn 1024 1598%nat then Z.of_nat 1598%nat else 1%Z) * ((if zz_in_Pn 1024 1599%nat then Z.of_nat 1599%nat else 1%Z) * (if zz_in_Pn 1024 1600%nat then Z.of_nat 1600%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 29: lo = 512 + 1056, the sixteen candidates p = 1569..1584; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_29 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1056%nat) 16%nat) (((if zz_in_Pn 1024 1569%nat then Z.of_nat 1569%nat else 1%Z) * ((if zz_in_Pn 1024 1570%nat then Z.of_nat 1570%nat else 1%Z) * ((if zz_in_Pn 1024 1571%nat then Z.of_nat 1571%nat else 1%Z) * ((if zz_in_Pn 1024 1572%nat then Z.of_nat 1572%nat else 1%Z) * ((if zz_in_Pn 1024 1573%nat then Z.of_nat 1573%nat else 1%Z) * ((if zz_in_Pn 1024 1574%nat then Z.of_nat 1574%nat else 1%Z) * ((if zz_in_Pn 1024 1575%nat then Z.of_nat 1575%nat else 1%Z) * ((if zz_in_Pn 1024 1576%nat then Z.of_nat 1576%nat else 1%Z) * ((if zz_in_Pn 1024 1577%nat then Z.of_nat 1577%nat else 1%Z) * ((if zz_in_Pn 1024 1578%nat then Z.of_nat 1578%nat else 1%Z) * ((if zz_in_Pn 1024 1579%nat then Z.of_nat 1579%nat else 1%Z) * ((if zz_in_Pn 1024 1580%nat then Z.of_nat 1580%nat else 1%Z) * ((if zz_in_Pn 1024 1581%nat then Z.of_nat 1581%nat else 1%Z) * ((if zz_in_Pn 1024 1582%nat then Z.of_nat 1582%nat else 1%Z) * ((if zz_in_Pn 1024 1583%nat then Z.of_nat 1583%nat else 1%Z) * (if zz_in_Pn 1024 1584%nat then Z.of_nat 1584%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 30: lo = 512 + 1040, the sixteen candidates p = 1553..1568; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_30 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1040%nat) 16%nat) (((if zz_in_Pn 1024 1553%nat then Z.of_nat 1553%nat else 1%Z) * ((if zz_in_Pn 1024 1554%nat then Z.of_nat 1554%nat else 1%Z) * ((if zz_in_Pn 1024 1555%nat then Z.of_nat 1555%nat else 1%Z) * ((if zz_in_Pn 1024 1556%nat then Z.of_nat 1556%nat else 1%Z) * ((if zz_in_Pn 1024 1557%nat then Z.of_nat 1557%nat else 1%Z) * ((if zz_in_Pn 1024 1558%nat then Z.of_nat 1558%nat else 1%Z) * ((if zz_in_Pn 1024 1559%nat then Z.of_nat 1559%nat else 1%Z) * ((if zz_in_Pn 1024 1560%nat then Z.of_nat 1560%nat else 1%Z) * ((if zz_in_Pn 1024 1561%nat then Z.of_nat 1561%nat else 1%Z) * ((if zz_in_Pn 1024 1562%nat then Z.of_nat 1562%nat else 1%Z) * ((if zz_in_Pn 1024 1563%nat then Z.of_nat 1563%nat else 1%Z) * ((if zz_in_Pn 1024 1564%nat then Z.of_nat 1564%nat else 1%Z) * ((if zz_in_Pn 1024 1565%nat then Z.of_nat 1565%nat else 1%Z) * ((if zz_in_Pn 1024 1566%nat then Z.of_nat 1566%nat else 1%Z) * ((if zz_in_Pn 1024 1567%nat then Z.of_nat 1567%nat else 1%Z) * (if zz_in_Pn 1024 1568%nat then Z.of_nat 1568%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Block 31: lo = 512 + 1024, the sixteen candidates p = 1537..1552; *)
(* the surviving factor is Z.of_nat p exactly when zz_in_Pn 1024 p holds. *)
Lemma piu_zz_hb_1024_31 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1024%nat) 16%nat) (((if zz_in_Pn 1024 1537%nat then Z.of_nat 1537%nat else 1%Z) * ((if zz_in_Pn 1024 1538%nat then Z.of_nat 1538%nat else 1%Z) * ((if zz_in_Pn 1024 1539%nat then Z.of_nat 1539%nat else 1%Z) * ((if zz_in_Pn 1024 1540%nat then Z.of_nat 1540%nat else 1%Z) * ((if zz_in_Pn 1024 1541%nat then Z.of_nat 1541%nat else 1%Z) * ((if zz_in_Pn 1024 1542%nat then Z.of_nat 1542%nat else 1%Z) * ((if zz_in_Pn 1024 1543%nat then Z.of_nat 1543%nat else 1%Z) * ((if zz_in_Pn 1024 1544%nat then Z.of_nat 1544%nat else 1%Z) * ((if zz_in_Pn 1024 1545%nat then Z.of_nat 1545%nat else 1%Z) * ((if zz_in_Pn 1024 1546%nat then Z.of_nat 1546%nat else 1%Z) * ((if zz_in_Pn 1024 1547%nat then Z.of_nat 1547%nat else 1%Z) * ((if zz_in_Pn 1024 1548%nat then Z.of_nat 1548%nat else 1%Z) * ((if zz_in_Pn 1024 1549%nat then Z.of_nat 1549%nat else 1%Z) * ((if zz_in_Pn 1024 1550%nat then Z.of_nat 1550%nat else 1%Z) * ((if zz_in_Pn 1024 1551%nat then Z.of_nat 1551%nat else 1%Z) * (if zz_in_Pn 1024 1552%nat then Z.of_nat 1552%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  vm_compute.
  reflexivity.
Defined.

(* Assumption audit: the four theorems of this piece. *)

Print Assumptions piu_zz_hb_1024_28.
Print Assumptions piu_zz_hb_1024_29.
Print Assumptions piu_zz_hb_1024_30.
Print Assumptions piu_zz_hb_1024_31.
