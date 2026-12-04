(* ========================================================================= *)
(* Module   : piu_zz_tau_hb_wave3c                                          *)
(* Mission. Closed evaluation of four consecutive 16-wide segments of the  *)
(*           window product piu_zz_zprod_seg at n = 1024, covering the     *)
(*           integers 1857..1920: each lemma pins one segment product      *)
(*           (origin 1856, 1872, 1888, 1904) to its literal expansion,     *)
(*           the factor at p being p if p lies in the prime set P_1024     *)
(*           and 1 otherwise; verdicts zz_in_Pn 1024 p are consumed from   *)
(*           the pointwise decision table of piu_zz_tau_enclosure_bank4.   *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (verdicts piu_zz_inPn_1024_k,  *)
(*           exports piu_zz_tau_enclosure_base with piu_zz_zprod_seg :1351  *)
(*           and zz_in_Pn :365), piu_zz_poincare_engine,                    *)
(*           piu_zz_padic_clearing (Bid :46, BidT :48, Bid_elim :52,        *)
(*           Bid_intro :55, BidT_elim :61); Stdlib QArith/ZArith/Arith/     *)
(*           PArith/Lia/List.                                               *)
(* References. piu_zz_tau_enclosure_bank4 (same verdict regime and Bid    *)
(*           conventions); piu_zz_tau_enclosure_base (zprod_merge :1359). *)
(* Constructivity. Every conclusion face is Set-carried as Bid Z (the      *)
(*           family identity mirror of stdlib equality); no statement      *)
(*           carries a Prop predicate and no Set carrier embeds a Prop     *)
(*           component. The only Prop proof bridges consumed               *)
(*           (Bid_intro/Bid_elim/BidT_elim, opaque in their home module,   *)
(*           mirroring stdlib identity forms) act inside proof bodies      *)
(*           only; all lemmas close Defined so carriers stay transparent   *)
(*           and extractable; vm_compute confined to concrete pins; zero   *)
(*           classical logic, zero admits; the tail audits assumptions.    *)
(* Build. rocq c -native-compiler no -q -Q <module root> "" on this file,  *)
(*           single shot, this directory as workdir.                        *)
(* ========================================================================= *)

Require Export piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Segment 1905..1920: sixteen membership verdicts consumed pointwise. *)
Lemma piu_zz_hb_1024_8 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1392%nat) 16%nat) ((if zz_in_Pn 1024 1905%nat then Z.of_nat 1905%nat else 1%Z) * ((if zz_in_Pn 1024 1906%nat then Z.of_nat 1906%nat else 1%Z) * ((if zz_in_Pn 1024 1907%nat then Z.of_nat 1907%nat else 1%Z) * ((if zz_in_Pn 1024 1908%nat then Z.of_nat 1908%nat else 1%Z) * ((if zz_in_Pn 1024 1909%nat then Z.of_nat 1909%nat else 1%Z) * ((if zz_in_Pn 1024 1910%nat then Z.of_nat 1910%nat else 1%Z) * ((if zz_in_Pn 1024 1911%nat then Z.of_nat 1911%nat else 1%Z) * ((if zz_in_Pn 1024 1912%nat then Z.of_nat 1912%nat else 1%Z) * ((if zz_in_Pn 1024 1913%nat then Z.of_nat 1913%nat else 1%Z) * ((if zz_in_Pn 1024 1914%nat then Z.of_nat 1914%nat else 1%Z) * ((if zz_in_Pn 1024 1915%nat then Z.of_nat 1915%nat else 1%Z) * ((if zz_in_Pn 1024 1916%nat then Z.of_nat 1916%nat else 1%Z) * ((if zz_in_Pn 1024 1917%nat then Z.of_nat 1917%nat else 1%Z) * ((if zz_in_Pn 1024 1918%nat then Z.of_nat 1918%nat else 1%Z) * ((if zz_in_Pn 1024 1919%nat then Z.of_nat 1919%nat else 1%Z) * (if zz_in_Pn 1024 1920%nat then Z.of_nat 1920%nat else 1%Z)))))))))))))))).
Proof.
    apply Bid_intro.
    rewrite (Bid_elim bool (zz_in_Pn 1024 1920) false piu_zz_inPn_1024_1920).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1919) false piu_zz_inPn_1024_1919).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1918) false piu_zz_inPn_1024_1918).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1917) false piu_zz_inPn_1024_1917).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1916) false piu_zz_inPn_1024_1916).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1915) false piu_zz_inPn_1024_1915).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1914) false piu_zz_inPn_1024_1914).
    rewrite (BidT_elim (zz_in_Pn 1024 1913) piu_zz_inPn_1024_1913).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1912) false piu_zz_inPn_1024_1912).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1911) false piu_zz_inPn_1024_1911).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1910) false piu_zz_inPn_1024_1910).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1909) false piu_zz_inPn_1024_1909).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1908) false piu_zz_inPn_1024_1908).
    rewrite (BidT_elim (zz_in_Pn 1024 1907) piu_zz_inPn_1024_1907).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1906) false piu_zz_inPn_1024_1906).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1905) false piu_zz_inPn_1024_1905).
    vm_compute. reflexivity.
Defined.

(* Segment 1889..1904: sixteen membership verdicts consumed pointwise. *)
Lemma piu_zz_hb_1024_9 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1376%nat) 16%nat) ((if zz_in_Pn 1024 1889%nat then Z.of_nat 1889%nat else 1%Z) * ((if zz_in_Pn 1024 1890%nat then Z.of_nat 1890%nat else 1%Z) * ((if zz_in_Pn 1024 1891%nat then Z.of_nat 1891%nat else 1%Z) * ((if zz_in_Pn 1024 1892%nat then Z.of_nat 1892%nat else 1%Z) * ((if zz_in_Pn 1024 1893%nat then Z.of_nat 1893%nat else 1%Z) * ((if zz_in_Pn 1024 1894%nat then Z.of_nat 1894%nat else 1%Z) * ((if zz_in_Pn 1024 1895%nat then Z.of_nat 1895%nat else 1%Z) * ((if zz_in_Pn 1024 1896%nat then Z.of_nat 1896%nat else 1%Z) * ((if zz_in_Pn 1024 1897%nat then Z.of_nat 1897%nat else 1%Z) * ((if zz_in_Pn 1024 1898%nat then Z.of_nat 1898%nat else 1%Z) * ((if zz_in_Pn 1024 1899%nat then Z.of_nat 1899%nat else 1%Z) * ((if zz_in_Pn 1024 1900%nat then Z.of_nat 1900%nat else 1%Z) * ((if zz_in_Pn 1024 1901%nat then Z.of_nat 1901%nat else 1%Z) * ((if zz_in_Pn 1024 1902%nat then Z.of_nat 1902%nat else 1%Z) * ((if zz_in_Pn 1024 1903%nat then Z.of_nat 1903%nat else 1%Z) * (if zz_in_Pn 1024 1904%nat then Z.of_nat 1904%nat else 1%Z)))))))))))))))).
Proof.
    apply Bid_intro.
    rewrite (Bid_elim bool (zz_in_Pn 1024 1904) false piu_zz_inPn_1024_1904).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1903) false piu_zz_inPn_1024_1903).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1902) false piu_zz_inPn_1024_1902).
    rewrite (BidT_elim (zz_in_Pn 1024 1901) piu_zz_inPn_1024_1901).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1900) false piu_zz_inPn_1024_1900).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1899) false piu_zz_inPn_1024_1899).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1898) false piu_zz_inPn_1024_1898).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1897) false piu_zz_inPn_1024_1897).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1896) false piu_zz_inPn_1024_1896).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1895) false piu_zz_inPn_1024_1895).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1894) false piu_zz_inPn_1024_1894).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1893) false piu_zz_inPn_1024_1893).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1892) false piu_zz_inPn_1024_1892).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1891) false piu_zz_inPn_1024_1891).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1890) false piu_zz_inPn_1024_1890).
    rewrite (BidT_elim (zz_in_Pn 1024 1889) piu_zz_inPn_1024_1889).
    vm_compute. reflexivity.
Defined.

(* Segment 1873..1888: sixteen membership verdicts consumed pointwise. *)
Lemma piu_zz_hb_1024_10 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1360%nat) 16%nat) ((if zz_in_Pn 1024 1873%nat then Z.of_nat 1873%nat else 1%Z) * ((if zz_in_Pn 1024 1874%nat then Z.of_nat 1874%nat else 1%Z) * ((if zz_in_Pn 1024 1875%nat then Z.of_nat 1875%nat else 1%Z) * ((if zz_in_Pn 1024 1876%nat then Z.of_nat 1876%nat else 1%Z) * ((if zz_in_Pn 1024 1877%nat then Z.of_nat 1877%nat else 1%Z) * ((if zz_in_Pn 1024 1878%nat then Z.of_nat 1878%nat else 1%Z) * ((if zz_in_Pn 1024 1879%nat then Z.of_nat 1879%nat else 1%Z) * ((if zz_in_Pn 1024 1880%nat then Z.of_nat 1880%nat else 1%Z) * ((if zz_in_Pn 1024 1881%nat then Z.of_nat 1881%nat else 1%Z) * ((if zz_in_Pn 1024 1882%nat then Z.of_nat 1882%nat else 1%Z) * ((if zz_in_Pn 1024 1883%nat then Z.of_nat 1883%nat else 1%Z) * ((if zz_in_Pn 1024 1884%nat then Z.of_nat 1884%nat else 1%Z) * ((if zz_in_Pn 1024 1885%nat then Z.of_nat 1885%nat else 1%Z) * ((if zz_in_Pn 1024 1886%nat then Z.of_nat 1886%nat else 1%Z) * ((if zz_in_Pn 1024 1887%nat then Z.of_nat 1887%nat else 1%Z) * (if zz_in_Pn 1024 1888%nat then Z.of_nat 1888%nat else 1%Z)))))))))))))))).
Proof.
    apply Bid_intro.
    rewrite (Bid_elim bool (zz_in_Pn 1024 1888) false piu_zz_inPn_1024_1888).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1887) false piu_zz_inPn_1024_1887).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1886) false piu_zz_inPn_1024_1886).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1885) false piu_zz_inPn_1024_1885).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1884) false piu_zz_inPn_1024_1884).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1883) false piu_zz_inPn_1024_1883).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1882) false piu_zz_inPn_1024_1882).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1881) false piu_zz_inPn_1024_1881).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1880) false piu_zz_inPn_1024_1880).
    rewrite (BidT_elim (zz_in_Pn 1024 1879) piu_zz_inPn_1024_1879).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1878) false piu_zz_inPn_1024_1878).
    rewrite (BidT_elim (zz_in_Pn 1024 1877) piu_zz_inPn_1024_1877).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1876) false piu_zz_inPn_1024_1876).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1875) false piu_zz_inPn_1024_1875).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1874) false piu_zz_inPn_1024_1874).
    rewrite (BidT_elim (zz_in_Pn 1024 1873) piu_zz_inPn_1024_1873).
    vm_compute. reflexivity.
Defined.

(* Segment 1857..1872: sixteen membership verdicts consumed pointwise. *)
Lemma piu_zz_hb_1024_11 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1344%nat) 16%nat) ((if zz_in_Pn 1024 1857%nat then Z.of_nat 1857%nat else 1%Z) * ((if zz_in_Pn 1024 1858%nat then Z.of_nat 1858%nat else 1%Z) * ((if zz_in_Pn 1024 1859%nat then Z.of_nat 1859%nat else 1%Z) * ((if zz_in_Pn 1024 1860%nat then Z.of_nat 1860%nat else 1%Z) * ((if zz_in_Pn 1024 1861%nat then Z.of_nat 1861%nat else 1%Z) * ((if zz_in_Pn 1024 1862%nat then Z.of_nat 1862%nat else 1%Z) * ((if zz_in_Pn 1024 1863%nat then Z.of_nat 1863%nat else 1%Z) * ((if zz_in_Pn 1024 1864%nat then Z.of_nat 1864%nat else 1%Z) * ((if zz_in_Pn 1024 1865%nat then Z.of_nat 1865%nat else 1%Z) * ((if zz_in_Pn 1024 1866%nat then Z.of_nat 1866%nat else 1%Z) * ((if zz_in_Pn 1024 1867%nat then Z.of_nat 1867%nat else 1%Z) * ((if zz_in_Pn 1024 1868%nat then Z.of_nat 1868%nat else 1%Z) * ((if zz_in_Pn 1024 1869%nat then Z.of_nat 1869%nat else 1%Z) * ((if zz_in_Pn 1024 1870%nat then Z.of_nat 1870%nat else 1%Z) * ((if zz_in_Pn 1024 1871%nat then Z.of_nat 1871%nat else 1%Z) * (if zz_in_Pn 1024 1872%nat then Z.of_nat 1872%nat else 1%Z)))))))))))))))).
Proof.
    apply Bid_intro.
    rewrite (Bid_elim bool (zz_in_Pn 1024 1872) false piu_zz_inPn_1024_1872).
    rewrite (BidT_elim (zz_in_Pn 1024 1871) piu_zz_inPn_1024_1871).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1870) false piu_zz_inPn_1024_1870).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1869) false piu_zz_inPn_1024_1869).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1868) false piu_zz_inPn_1024_1868).
    rewrite (BidT_elim (zz_in_Pn 1024 1867) piu_zz_inPn_1024_1867).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1866) false piu_zz_inPn_1024_1866).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1865) false piu_zz_inPn_1024_1865).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1864) false piu_zz_inPn_1024_1864).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1863) false piu_zz_inPn_1024_1863).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1862) false piu_zz_inPn_1024_1862).
    rewrite (BidT_elim (zz_in_Pn 1024 1861) piu_zz_inPn_1024_1861).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1860) false piu_zz_inPn_1024_1860).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1859) false piu_zz_inPn_1024_1859).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1858) false piu_zz_inPn_1024_1858).
    rewrite (Bid_elim bool (zz_in_Pn 1024 1857) false piu_zz_inPn_1024_1857).
    vm_compute. reflexivity.
Defined.

(* Assumption audit: one line per lemma. *)
Print Assumptions piu_zz_hb_1024_8.
Print Assumptions piu_zz_hb_1024_9.
Print Assumptions piu_zz_hb_1024_10.
Print Assumptions piu_zz_hb_1024_11.
