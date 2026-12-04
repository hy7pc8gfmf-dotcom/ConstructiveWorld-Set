(* ========================================================================= *)
(* Module   : piu_zz_tau_hb_wave3b                                          *)
(* Mission. Integer segment certificates for four 16-wide blocks of the    *)
(*            discretised 1024 face: for the starting offsets 1921, 1937,   *)
(*            1953, 1969 each block pins the segment product                *)
(*            piu_zz_zprod_seg 1024 (512 + 16*j) 16 to the product of the   *)
(*            integers p of the block that pass the decidable membership    *)
(*            test zz_in_Pn 1024 p (empty factors contribute 1); every      *)
(*            statement face is the Set-carried identity form [Bid Z].      *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (the membership-bit            *)
(*            certificates piu_zz_inPn_1024_1921..1984 and the exported     *)
(*            chain bank3..base defining piu_zz_zprod_seg),                 *)
(*            piu_zz_padic_clearing (Bid/BidT with Bid_elim/BidT_elim,      *)
(*            zz_in_Pn), piu_zz_poincare_engine; Stdlib                     *)
(*            QArith/ZArith/Arith/PArith/Lia/List.                          *)
(* References. piu_zz_tau_enclosure (segment certificate shape); the four   *)
(*            statement expressions and lemma names mirror the referenced   *)
(*            segment blocks verbatim, restated on the Set carrier.         *)
(* Constructivity. All four statement faces are Set-carried [Bid Z] forms   *)
(*            (the landed identity type of piu_zz_padic_clearing), hence    *)
(*            extraction-safe; the membership bits are consumed through the *)
(*            landed bank certificates via Bid_elim/BidT_elim; the Prop     *)
(*            equality appears only inside proof bodies under Bid_intro     *)
(*            (constructive Prop derivation on decidable data, no classical *)
(*            step); vm_compute is confined to closed numeral equations     *)
(*            after the bank bits are pinned; zero axioms, zero             *)
(*            assumptions, zero admits; every carrier is closed Defined.    *)
(* Build. rocq c -native-compiler no -q -Q <ConstructiveWorld-Set Live> ""  *)
(*            piu_zz_tau_hb_wave3b.v (single shot).                         *)
(* ========================================================================= *)

Require Export piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* Block 1969-1984 of the 1024 face: prime members 1973, 1979. *)
Lemma piu_zz_hb_1024_4 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1456%nat) 16%nat) (((if zz_in_Pn 1024 1969%nat then Z.of_nat 1969%nat else 1%Z) * ((if zz_in_Pn 1024 1970%nat then Z.of_nat 1970%nat else 1%Z) * ((if zz_in_Pn 1024 1971%nat then Z.of_nat 1971%nat else 1%Z) * ((if zz_in_Pn 1024 1972%nat then Z.of_nat 1972%nat else 1%Z) * ((if zz_in_Pn 1024 1973%nat then Z.of_nat 1973%nat else 1%Z) * ((if zz_in_Pn 1024 1974%nat then Z.of_nat 1974%nat else 1%Z) * ((if zz_in_Pn 1024 1975%nat then Z.of_nat 1975%nat else 1%Z) * ((if zz_in_Pn 1024 1976%nat then Z.of_nat 1976%nat else 1%Z) * ((if zz_in_Pn 1024 1977%nat then Z.of_nat 1977%nat else 1%Z) * ((if zz_in_Pn 1024 1978%nat then Z.of_nat 1978%nat else 1%Z) * ((if zz_in_Pn 1024 1979%nat then Z.of_nat 1979%nat else 1%Z) * ((if zz_in_Pn 1024 1980%nat then Z.of_nat 1980%nat else 1%Z) * ((if zz_in_Pn 1024 1981%nat then Z.of_nat 1981%nat else 1%Z) * ((if zz_in_Pn 1024 1982%nat then Z.of_nat 1982%nat else 1%Z) * ((if zz_in_Pn 1024 1983%nat then Z.of_nat 1983%nat else 1%Z) * (if zz_in_Pn 1024 1984%nat then Z.of_nat 1984%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  rewrite (Bid_elim bool (zz_in_Pn 1024 1969%nat) false piu_zz_inPn_1024_1969).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1970%nat) false piu_zz_inPn_1024_1970).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1971%nat) false piu_zz_inPn_1024_1971).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1972%nat) false piu_zz_inPn_1024_1972).
  rewrite (BidT_elim (zz_in_Pn 1024 1973%nat) piu_zz_inPn_1024_1973).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1974%nat) false piu_zz_inPn_1024_1974).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1975%nat) false piu_zz_inPn_1024_1975).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1976%nat) false piu_zz_inPn_1024_1976).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1977%nat) false piu_zz_inPn_1024_1977).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1978%nat) false piu_zz_inPn_1024_1978).
  rewrite (BidT_elim (zz_in_Pn 1024 1979%nat) piu_zz_inPn_1024_1979).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1980%nat) false piu_zz_inPn_1024_1980).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1981%nat) false piu_zz_inPn_1024_1981).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1982%nat) false piu_zz_inPn_1024_1982).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1983%nat) false piu_zz_inPn_1024_1983).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1984%nat) false piu_zz_inPn_1024_1984).
  vm_compute.
  reflexivity.
Defined.

(* Block 1953-1968 of the 1024 face: prime members none. *)
Lemma piu_zz_hb_1024_5 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1440%nat) 16%nat) (((if zz_in_Pn 1024 1953%nat then Z.of_nat 1953%nat else 1%Z) * ((if zz_in_Pn 1024 1954%nat then Z.of_nat 1954%nat else 1%Z) * ((if zz_in_Pn 1024 1955%nat then Z.of_nat 1955%nat else 1%Z) * ((if zz_in_Pn 1024 1956%nat then Z.of_nat 1956%nat else 1%Z) * ((if zz_in_Pn 1024 1957%nat then Z.of_nat 1957%nat else 1%Z) * ((if zz_in_Pn 1024 1958%nat then Z.of_nat 1958%nat else 1%Z) * ((if zz_in_Pn 1024 1959%nat then Z.of_nat 1959%nat else 1%Z) * ((if zz_in_Pn 1024 1960%nat then Z.of_nat 1960%nat else 1%Z) * ((if zz_in_Pn 1024 1961%nat then Z.of_nat 1961%nat else 1%Z) * ((if zz_in_Pn 1024 1962%nat then Z.of_nat 1962%nat else 1%Z) * ((if zz_in_Pn 1024 1963%nat then Z.of_nat 1963%nat else 1%Z) * ((if zz_in_Pn 1024 1964%nat then Z.of_nat 1964%nat else 1%Z) * ((if zz_in_Pn 1024 1965%nat then Z.of_nat 1965%nat else 1%Z) * ((if zz_in_Pn 1024 1966%nat then Z.of_nat 1966%nat else 1%Z) * ((if zz_in_Pn 1024 1967%nat then Z.of_nat 1967%nat else 1%Z) * (if zz_in_Pn 1024 1968%nat then Z.of_nat 1968%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  rewrite (Bid_elim bool (zz_in_Pn 1024 1953%nat) false piu_zz_inPn_1024_1953).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1954%nat) false piu_zz_inPn_1024_1954).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1955%nat) false piu_zz_inPn_1024_1955).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1956%nat) false piu_zz_inPn_1024_1956).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1957%nat) false piu_zz_inPn_1024_1957).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1958%nat) false piu_zz_inPn_1024_1958).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1959%nat) false piu_zz_inPn_1024_1959).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1960%nat) false piu_zz_inPn_1024_1960).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1961%nat) false piu_zz_inPn_1024_1961).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1962%nat) false piu_zz_inPn_1024_1962).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1963%nat) false piu_zz_inPn_1024_1963).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1964%nat) false piu_zz_inPn_1024_1964).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1965%nat) false piu_zz_inPn_1024_1965).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1966%nat) false piu_zz_inPn_1024_1966).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1967%nat) false piu_zz_inPn_1024_1967).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1968%nat) false piu_zz_inPn_1024_1968).
  vm_compute.
  reflexivity.
Defined.

(* Block 1937-1952 of the 1024 face: prime members 1949, 1951. *)
Lemma piu_zz_hb_1024_6 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1424%nat) 16%nat) (((if zz_in_Pn 1024 1937%nat then Z.of_nat 1937%nat else 1%Z) * ((if zz_in_Pn 1024 1938%nat then Z.of_nat 1938%nat else 1%Z) * ((if zz_in_Pn 1024 1939%nat then Z.of_nat 1939%nat else 1%Z) * ((if zz_in_Pn 1024 1940%nat then Z.of_nat 1940%nat else 1%Z) * ((if zz_in_Pn 1024 1941%nat then Z.of_nat 1941%nat else 1%Z) * ((if zz_in_Pn 1024 1942%nat then Z.of_nat 1942%nat else 1%Z) * ((if zz_in_Pn 1024 1943%nat then Z.of_nat 1943%nat else 1%Z) * ((if zz_in_Pn 1024 1944%nat then Z.of_nat 1944%nat else 1%Z) * ((if zz_in_Pn 1024 1945%nat then Z.of_nat 1945%nat else 1%Z) * ((if zz_in_Pn 1024 1946%nat then Z.of_nat 1946%nat else 1%Z) * ((if zz_in_Pn 1024 1947%nat then Z.of_nat 1947%nat else 1%Z) * ((if zz_in_Pn 1024 1948%nat then Z.of_nat 1948%nat else 1%Z) * ((if zz_in_Pn 1024 1949%nat then Z.of_nat 1949%nat else 1%Z) * ((if zz_in_Pn 1024 1950%nat then Z.of_nat 1950%nat else 1%Z) * ((if zz_in_Pn 1024 1951%nat then Z.of_nat 1951%nat else 1%Z) * (if zz_in_Pn 1024 1952%nat then Z.of_nat 1952%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  rewrite (Bid_elim bool (zz_in_Pn 1024 1937%nat) false piu_zz_inPn_1024_1937).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1938%nat) false piu_zz_inPn_1024_1938).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1939%nat) false piu_zz_inPn_1024_1939).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1940%nat) false piu_zz_inPn_1024_1940).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1941%nat) false piu_zz_inPn_1024_1941).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1942%nat) false piu_zz_inPn_1024_1942).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1943%nat) false piu_zz_inPn_1024_1943).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1944%nat) false piu_zz_inPn_1024_1944).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1945%nat) false piu_zz_inPn_1024_1945).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1946%nat) false piu_zz_inPn_1024_1946).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1947%nat) false piu_zz_inPn_1024_1947).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1948%nat) false piu_zz_inPn_1024_1948).
  rewrite (BidT_elim (zz_in_Pn 1024 1949%nat) piu_zz_inPn_1024_1949).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1950%nat) false piu_zz_inPn_1024_1950).
  rewrite (BidT_elim (zz_in_Pn 1024 1951%nat) piu_zz_inPn_1024_1951).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1952%nat) false piu_zz_inPn_1024_1952).
  vm_compute.
  reflexivity.
Defined.

(* Block 1921-1936 of the 1024 face: prime members 1931, 1933. *)
Lemma piu_zz_hb_1024_7 : Bid Z (piu_zz_zprod_seg 1024%nat (512%nat + 1408%nat) 16%nat) (((if zz_in_Pn 1024 1921%nat then Z.of_nat 1921%nat else 1%Z) * ((if zz_in_Pn 1024 1922%nat then Z.of_nat 1922%nat else 1%Z) * ((if zz_in_Pn 1024 1923%nat then Z.of_nat 1923%nat else 1%Z) * ((if zz_in_Pn 1024 1924%nat then Z.of_nat 1924%nat else 1%Z) * ((if zz_in_Pn 1024 1925%nat then Z.of_nat 1925%nat else 1%Z) * ((if zz_in_Pn 1024 1926%nat then Z.of_nat 1926%nat else 1%Z) * ((if zz_in_Pn 1024 1927%nat then Z.of_nat 1927%nat else 1%Z) * ((if zz_in_Pn 1024 1928%nat then Z.of_nat 1928%nat else 1%Z) * ((if zz_in_Pn 1024 1929%nat then Z.of_nat 1929%nat else 1%Z) * ((if zz_in_Pn 1024 1930%nat then Z.of_nat 1930%nat else 1%Z) * ((if zz_in_Pn 1024 1931%nat then Z.of_nat 1931%nat else 1%Z) * ((if zz_in_Pn 1024 1932%nat then Z.of_nat 1932%nat else 1%Z) * ((if zz_in_Pn 1024 1933%nat then Z.of_nat 1933%nat else 1%Z) * ((if zz_in_Pn 1024 1934%nat then Z.of_nat 1934%nat else 1%Z) * ((if zz_in_Pn 1024 1935%nat then Z.of_nat 1935%nat else 1%Z) * (if zz_in_Pn 1024 1936%nat then Z.of_nat 1936%nat else 1%Z))))))))))))))))).
Proof.
  apply Bid_intro.
  rewrite (Bid_elim bool (zz_in_Pn 1024 1921%nat) false piu_zz_inPn_1024_1921).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1922%nat) false piu_zz_inPn_1024_1922).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1923%nat) false piu_zz_inPn_1024_1923).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1924%nat) false piu_zz_inPn_1024_1924).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1925%nat) false piu_zz_inPn_1024_1925).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1926%nat) false piu_zz_inPn_1024_1926).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1927%nat) false piu_zz_inPn_1024_1927).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1928%nat) false piu_zz_inPn_1024_1928).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1929%nat) false piu_zz_inPn_1024_1929).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1930%nat) false piu_zz_inPn_1024_1930).
  rewrite (BidT_elim (zz_in_Pn 1024 1931%nat) piu_zz_inPn_1024_1931).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1932%nat) false piu_zz_inPn_1024_1932).
  rewrite (BidT_elim (zz_in_Pn 1024 1933%nat) piu_zz_inPn_1024_1933).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1934%nat) false piu_zz_inPn_1024_1934).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1935%nat) false piu_zz_inPn_1024_1935).
  rewrite (Bid_elim bool (zz_in_Pn 1024 1936%nat) false piu_zz_inPn_1024_1936).
  vm_compute.
  reflexivity.
Defined.

(* Assumption audit: every theorem of this module, one line each. *)
Print Assumptions piu_zz_hb_1024_4.
Print Assumptions piu_zz_hb_1024_5.
Print Assumptions piu_zz_hb_1024_6.
Print Assumptions piu_zz_hb_1024_7.
