(* ========================================================================= *)
(* Module   : piu_zz_tau_hb_wave3d                                          *)
(* Mission. Four closed integer identities for the 1024 face: for           *)
(*            k = 12..15 each states that the 16-wide block product         *)
(*            piu_zz_zprod_seg 1024 (512 + 16*k) 16 equals the explicit     *)
(*            product of Z.of_nat p over the block indices p whose          *)
(*            discretised membership test zz_in_Pn 1024 p holds, with       *)
(*            factor 1 elsewhere; the four blocks cover indices             *)
(*            1793..1856 (pinned starts 512+1280 .. 512+1343).              *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (transitively exports banks     *)
(*            1-3 and piu_zz_tau_enclosure_base: piu_zz_zprod_seg),         *)
(*            piu_zz_poincare_engine, piu_zz_padic_clearing (zz_in_Pn),     *)
(*            Stdlib QArith/ZArith/Arith/Lia/List.                          *)
(* References. Statement faces are taken verbatim from the source face      *)
(*            piu_zz_tau_hb_wave3d; certificate shape follows the sibling   *)
(*            literal modules piu_zz_tau_segtree_1024_leaf_a..h.            *)
(* Constructivity. Every statement is a decidable equality between concrete *)
(*            Z carriers: the if-then-else branches are selected by the     *)
(*            boolean-valued zz_in_Pn, so all conclusion faces are          *)
(*            Set-carried and extraction-safe. Each proof is a vm_compute   *)
(*            normalisation closed by reflexivity on the pinned numerals;   *)
(*            zero axioms, zero classical logic, zero admits; Qed appears   *)
(*            only on these pure Prop computation bridges.                  *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld-Set Live>    *)
(*            "" piu_zz_tau_hb_wave3d.v (single shot).                      *)
(* ========================================================================= *)
From Stdlib Require Import QArith ZArith Arith Lia List.
Require Export piu_zz_padic_clearing piu_zz_poincare_engine piu_zz_tau_enclosure_bank4.

(* Block 12: indices 1841..1856, pinned start 512 + 1328. *)
Lemma piu_zz_hb_1024_12 : piu_zz_zprod_seg 1024%nat (512%nat + 1328%nat) 16%nat = ((if zz_in_Pn 1024 1841%nat then Z.of_nat 1841%nat else 1%Z) * ((if zz_in_Pn 1024 1842%nat then Z.of_nat 1842%nat else 1%Z) * ((if zz_in_Pn 1024 1843%nat then Z.of_nat 1843%nat else 1%Z) * ((if zz_in_Pn 1024 1844%nat then Z.of_nat 1844%nat else 1%Z) * ((if zz_in_Pn 1024 1845%nat then Z.of_nat 1845%nat else 1%Z) * ((if zz_in_Pn 1024 1846%nat then Z.of_nat 1846%nat else 1%Z) * ((if zz_in_Pn 1024 1847%nat then Z.of_nat 1847%nat else 1%Z) * ((if zz_in_Pn 1024 1848%nat then Z.of_nat 1848%nat else 1%Z) * ((if zz_in_Pn 1024 1849%nat then Z.of_nat 1849%nat else 1%Z) * ((if zz_in_Pn 1024 1850%nat then Z.of_nat 1850%nat else 1%Z) * ((if zz_in_Pn 1024 1851%nat then Z.of_nat 1851%nat else 1%Z) * ((if zz_in_Pn 1024 1852%nat then Z.of_nat 1852%nat else 1%Z) * ((if zz_in_Pn 1024 1853%nat then Z.of_nat 1853%nat else 1%Z) * ((if zz_in_Pn 1024 1854%nat then Z.of_nat 1854%nat else 1%Z) * ((if zz_in_Pn 1024 1855%nat then Z.of_nat 1855%nat else 1%Z) * (if zz_in_Pn 1024 1856%nat then Z.of_nat 1856%nat else 1%Z)))))))))))))))).
Proof. vm_compute. reflexivity. Qed.

(* Block 13: indices 1825..1840, pinned start 512 + 1312. *)
Lemma piu_zz_hb_1024_13 : piu_zz_zprod_seg 1024%nat (512%nat + 1312%nat) 16%nat = ((if zz_in_Pn 1024 1825%nat then Z.of_nat 1825%nat else 1%Z) * ((if zz_in_Pn 1024 1826%nat then Z.of_nat 1826%nat else 1%Z) * ((if zz_in_Pn 1024 1827%nat then Z.of_nat 1827%nat else 1%Z) * ((if zz_in_Pn 1024 1828%nat then Z.of_nat 1828%nat else 1%Z) * ((if zz_in_Pn 1024 1829%nat then Z.of_nat 1829%nat else 1%Z) * ((if zz_in_Pn 1024 1830%nat then Z.of_nat 1830%nat else 1%Z) * ((if zz_in_Pn 1024 1831%nat then Z.of_nat 1831%nat else 1%Z) * ((if zz_in_Pn 1024 1832%nat then Z.of_nat 1832%nat else 1%Z) * ((if zz_in_Pn 1024 1833%nat then Z.of_nat 1833%nat else 1%Z) * ((if zz_in_Pn 1024 1834%nat then Z.of_nat 1834%nat else 1%Z) * ((if zz_in_Pn 1024 1835%nat then Z.of_nat 1835%nat else 1%Z) * ((if zz_in_Pn 1024 1836%nat then Z.of_nat 1836%nat else 1%Z) * ((if zz_in_Pn 1024 1837%nat then Z.of_nat 1837%nat else 1%Z) * ((if zz_in_Pn 1024 1838%nat then Z.of_nat 1838%nat else 1%Z) * ((if zz_in_Pn 1024 1839%nat then Z.of_nat 1839%nat else 1%Z) * (if zz_in_Pn 1024 1840%nat then Z.of_nat 1840%nat else 1%Z)))))))))))))))).
Proof. vm_compute. reflexivity. Qed.

(* Block 14: indices 1809..1824, pinned start 512 + 1296. *)
Lemma piu_zz_hb_1024_14 : piu_zz_zprod_seg 1024%nat (512%nat + 1296%nat) 16%nat = ((if zz_in_Pn 1024 1809%nat then Z.of_nat 1809%nat else 1%Z) * ((if zz_in_Pn 1024 1810%nat then Z.of_nat 1810%nat else 1%Z) * ((if zz_in_Pn 1024 1811%nat then Z.of_nat 1811%nat else 1%Z) * ((if zz_in_Pn 1024 1812%nat then Z.of_nat 1812%nat else 1%Z) * ((if zz_in_Pn 1024 1813%nat then Z.of_nat 1813%nat else 1%Z) * ((if zz_in_Pn 1024 1814%nat then Z.of_nat 1814%nat else 1%Z) * ((if zz_in_Pn 1024 1815%nat then Z.of_nat 1815%nat else 1%Z) * ((if zz_in_Pn 1024 1816%nat then Z.of_nat 1816%nat else 1%Z) * ((if zz_in_Pn 1024 1817%nat then Z.of_nat 1817%nat else 1%Z) * ((if zz_in_Pn 1024 1818%nat then Z.of_nat 1818%nat else 1%Z) * ((if zz_in_Pn 1024 1819%nat then Z.of_nat 1819%nat else 1%Z) * ((if zz_in_Pn 1024 1820%nat then Z.of_nat 1820%nat else 1%Z) * ((if zz_in_Pn 1024 1821%nat then Z.of_nat 1821%nat else 1%Z) * ((if zz_in_Pn 1024 1822%nat then Z.of_nat 1822%nat else 1%Z) * ((if zz_in_Pn 1024 1823%nat then Z.of_nat 1823%nat else 1%Z) * (if zz_in_Pn 1024 1824%nat then Z.of_nat 1824%nat else 1%Z)))))))))))))))).
Proof. vm_compute. reflexivity. Qed.

(* Block 15: indices 1793..1808, pinned start 512 + 1280. *)
Lemma piu_zz_hb_1024_15 : piu_zz_zprod_seg 1024%nat (512%nat + 1280%nat) 16%nat = ((if zz_in_Pn 1024 1793%nat then Z.of_nat 1793%nat else 1%Z) * ((if zz_in_Pn 1024 1794%nat then Z.of_nat 1794%nat else 1%Z) * ((if zz_in_Pn 1024 1795%nat then Z.of_nat 1795%nat else 1%Z) * ((if zz_in_Pn 1024 1796%nat then Z.of_nat 1796%nat else 1%Z) * ((if zz_in_Pn 1024 1797%nat then Z.of_nat 1797%nat else 1%Z) * ((if zz_in_Pn 1024 1798%nat then Z.of_nat 1798%nat else 1%Z) * ((if zz_in_Pn 1024 1799%nat then Z.of_nat 1799%nat else 1%Z) * ((if zz_in_Pn 1024 1800%nat then Z.of_nat 1800%nat else 1%Z) * ((if zz_in_Pn 1024 1801%nat then Z.of_nat 1801%nat else 1%Z) * ((if zz_in_Pn 1024 1802%nat then Z.of_nat 1802%nat else 1%Z) * ((if zz_in_Pn 1024 1803%nat then Z.of_nat 1803%nat else 1%Z) * ((if zz_in_Pn 1024 1804%nat then Z.of_nat 1804%nat else 1%Z) * ((if zz_in_Pn 1024 1805%nat then Z.of_nat 1805%nat else 1%Z) * ((if zz_in_Pn 1024 1806%nat then Z.of_nat 1806%nat else 1%Z) * ((if zz_in_Pn 1024 1807%nat then Z.of_nat 1807%nat else 1%Z) * (if zz_in_Pn 1024 1808%nat then Z.of_nat 1808%nat else 1%Z)))))))))))))))).
Proof. vm_compute. reflexivity. Qed.

(* Assumption audit: one line per certificate of this module. *)
Print Assumptions piu_zz_hb_1024_12.
Print Assumptions piu_zz_hb_1024_13.
Print Assumptions piu_zz_hb_1024_14.
Print Assumptions piu_zz_hb_1024_15.

(* Computation spot checks. *)
Eval vm_compute in (piu_zz_zprod_seg 1024%nat (512%nat + 1280%nat) 16%nat).
Eval vm_compute in (piu_zz_zprod_seg 1024%nat (512%nat + 1328%nat) 16%nat).
