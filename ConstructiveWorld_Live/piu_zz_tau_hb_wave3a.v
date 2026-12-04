(* ========================================================================= *)
(* Module   : piu_zz_tau_hb_wave3a                                          *)
(* Mission. Integer product certificates for four 16-wide blocks of the    *)
(*          1024 segment face: each block states the identity              *)
(*          piu_zz_zprod_seg 1024 (512 + 16*j) 16 = the closed product of  *)
(*          the integers p passing the membership test zz_in_Pn 1024 p;    *)
(*          the four factor windows cover p = 2033..2048, 2017..2032,     *)
(*          2001..2016, 1985..2000.  Every conclusion face is the          *)
(*          Set-carried identity [Bid Z _ _], extractable as a Z value.    *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (exports the Require chain     *)
(*          piu_zz_tau_enclosure_base: piu_zz_zprod_seg :1351, and         *)
(*          piu_zz_padic_clearing: zz_in_Pn :365, zz_primeb :303, Bid :46, *)
(*          Bid_intro :55); piu_zz_poincare_engine; piu_zz_padic_clearing; *)
(*          Stdlib QArith/ZArith/Arith/PArith/Lia/List.                    *)
(* References. piu_zz_tau_segtree_1024_leaf_a (identical certificate       *)
(*          shape over twelve earlier blocks, vm_compute closure);         *)
(*          piu_zz_tau_enclosure_bank4 (per-entry decision table for       *)
(*          zz_in_Pn 1024 p over p = 1537..2048).                          *)
(* Constructivity. Every statement face is a decidable identity between    *)
(*          concrete Z carriers in the [Bid] form (the stdlib-eq-mirror    *)
(*          Set identity of piu_zz_padic_clearing :46); no statement       *)
(*          carries a Prop predicate and no Set carrier embeds a Prop      *)
(*          component.  All four lemmas close Defined so the carriers      *)
(*          stay transparent and extractable; vm_compute is confined to    *)
(*          the pinned concrete numerals; zero axioms, zero classical      *)
(*          logic, zero admits; the tail section audits every theorem.     *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld-Set Live>    *)
(*          "" piu_zz_tau_hb_wave3a.v (single shot, that directory as      *)
(*          workdir).                                                      *)
(* ========================================================================= *)

Require Export piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

Lemma piu_zz_hb_1024_0 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1520%nat) 16%nat) ((if zz_in_Pn 1024 2033%nat then Z.of_nat 2033%nat else 1%Z) * ((if zz_in_Pn 1024 2034%nat then Z.of_nat 2034%nat else 1%Z) * ((if zz_in_Pn 1024 2035%nat then Z.of_nat 2035%nat else 1%Z) * ((if zz_in_Pn 1024 2036%nat then Z.of_nat 2036%nat else 1%Z) * ((if zz_in_Pn 1024 2037%nat then Z.of_nat 2037%nat else 1%Z) * ((if zz_in_Pn 1024 2038%nat then Z.of_nat 2038%nat else 1%Z) * ((if zz_in_Pn 1024 2039%nat then Z.of_nat 2039%nat else 1%Z) * ((if zz_in_Pn 1024 2040%nat then Z.of_nat 2040%nat else 1%Z) * ((if zz_in_Pn 1024 2041%nat then Z.of_nat 2041%nat else 1%Z) * ((if zz_in_Pn 1024 2042%nat then Z.of_nat 2042%nat else 1%Z) * ((if zz_in_Pn 1024 2043%nat then Z.of_nat 2043%nat else 1%Z) * ((if zz_in_Pn 1024 2044%nat then Z.of_nat 2044%nat else 1%Z) * ((if zz_in_Pn 1024 2045%nat then Z.of_nat 2045%nat else 1%Z) * ((if zz_in_Pn 1024 2046%nat then Z.of_nat 2046%nat else 1%Z) * ((if zz_in_Pn 1024 2047%nat then Z.of_nat 2047%nat else 1%Z) * (if zz_in_Pn 1024 2048%nat then Z.of_nat 2048%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro. vm_compute. reflexivity.
Defined.

Lemma piu_zz_hb_1024_1 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1504%nat) 16%nat) ((if zz_in_Pn 1024 2017%nat then Z.of_nat 2017%nat else 1%Z) * ((if zz_in_Pn 1024 2018%nat then Z.of_nat 2018%nat else 1%Z) * ((if zz_in_Pn 1024 2019%nat then Z.of_nat 2019%nat else 1%Z) * ((if zz_in_Pn 1024 2020%nat then Z.of_nat 2020%nat else 1%Z) * ((if zz_in_Pn 1024 2021%nat then Z.of_nat 2021%nat else 1%Z) * ((if zz_in_Pn 1024 2022%nat then Z.of_nat 2022%nat else 1%Z) * ((if zz_in_Pn 1024 2023%nat then Z.of_nat 2023%nat else 1%Z) * ((if zz_in_Pn 1024 2024%nat then Z.of_nat 2024%nat else 1%Z) * ((if zz_in_Pn 1024 2025%nat then Z.of_nat 2025%nat else 1%Z) * ((if zz_in_Pn 1024 2026%nat then Z.of_nat 2026%nat else 1%Z) * ((if zz_in_Pn 1024 2027%nat then Z.of_nat 2027%nat else 1%Z) * ((if zz_in_Pn 1024 2028%nat then Z.of_nat 2028%nat else 1%Z) * ((if zz_in_Pn 1024 2029%nat then Z.of_nat 2029%nat else 1%Z) * ((if zz_in_Pn 1024 2030%nat then Z.of_nat 2030%nat else 1%Z) * ((if zz_in_Pn 1024 2031%nat then Z.of_nat 2031%nat else 1%Z) * (if zz_in_Pn 1024 2032%nat then Z.of_nat 2032%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro. vm_compute. reflexivity.
Defined.

Lemma piu_zz_hb_1024_2 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1488%nat) 16%nat) ((if zz_in_Pn 1024 2001%nat then Z.of_nat 2001%nat else 1%Z) * ((if zz_in_Pn 1024 2002%nat then Z.of_nat 2002%nat else 1%Z) * ((if zz_in_Pn 1024 2003%nat then Z.of_nat 2003%nat else 1%Z) * ((if zz_in_Pn 1024 2004%nat then Z.of_nat 2004%nat else 1%Z) * ((if zz_in_Pn 1024 2005%nat then Z.of_nat 2005%nat else 1%Z) * ((if zz_in_Pn 1024 2006%nat then Z.of_nat 2006%nat else 1%Z) * ((if zz_in_Pn 1024 2007%nat then Z.of_nat 2007%nat else 1%Z) * ((if zz_in_Pn 1024 2008%nat then Z.of_nat 2008%nat else 1%Z) * ((if zz_in_Pn 1024 2009%nat then Z.of_nat 2009%nat else 1%Z) * ((if zz_in_Pn 1024 2010%nat then Z.of_nat 2010%nat else 1%Z) * ((if zz_in_Pn 1024 2011%nat then Z.of_nat 2011%nat else 1%Z) * ((if zz_in_Pn 1024 2012%nat then Z.of_nat 2012%nat else 1%Z) * ((if zz_in_Pn 1024 2013%nat then Z.of_nat 2013%nat else 1%Z) * ((if zz_in_Pn 1024 2014%nat then Z.of_nat 2014%nat else 1%Z) * ((if zz_in_Pn 1024 2015%nat then Z.of_nat 2015%nat else 1%Z) * (if zz_in_Pn 1024 2016%nat then Z.of_nat 2016%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro. vm_compute. reflexivity.
Defined.

Lemma piu_zz_hb_1024_3 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1472%nat) 16%nat) ((if zz_in_Pn 1024 1985%nat then Z.of_nat 1985%nat else 1%Z) * ((if zz_in_Pn 1024 1986%nat then Z.of_nat 1986%nat else 1%Z) * ((if zz_in_Pn 1024 1987%nat then Z.of_nat 1987%nat else 1%Z) * ((if zz_in_Pn 1024 1988%nat then Z.of_nat 1988%nat else 1%Z) * ((if zz_in_Pn 1024 1989%nat then Z.of_nat 1989%nat else 1%Z) * ((if zz_in_Pn 1024 1990%nat then Z.of_nat 1990%nat else 1%Z) * ((if zz_in_Pn 1024 1991%nat then Z.of_nat 1991%nat else 1%Z) * ((if zz_in_Pn 1024 1992%nat then Z.of_nat 1992%nat else 1%Z) * ((if zz_in_Pn 1024 1993%nat then Z.of_nat 1993%nat else 1%Z) * ((if zz_in_Pn 1024 1994%nat then Z.of_nat 1994%nat else 1%Z) * ((if zz_in_Pn 1024 1995%nat then Z.of_nat 1995%nat else 1%Z) * ((if zz_in_Pn 1024 1996%nat then Z.of_nat 1996%nat else 1%Z) * ((if zz_in_Pn 1024 1997%nat then Z.of_nat 1997%nat else 1%Z) * ((if zz_in_Pn 1024 1998%nat then Z.of_nat 1998%nat else 1%Z) * ((if zz_in_Pn 1024 1999%nat then Z.of_nat 1999%nat else 1%Z) * (if zz_in_Pn 1024 2000%nat then Z.of_nat 2000%nat else 1%Z)))))))))))))))).
Proof.
  apply Bid_intro. vm_compute. reflexivity.
Defined.

(* Assumption audit: one line per certificate of this module. *)
Print Assumptions piu_zz_hb_1024_0.
Print Assumptions piu_zz_hb_1024_1.
Print Assumptions piu_zz_hb_1024_2.
Print Assumptions piu_zz_hb_1024_3.
