(* ========================================================================= *)
(* Module   : zzphi_e_slim_equiv                                            *)
(* Mission. Phi_1024 literal pins of the Zeilberger-Zudilin discrete         *)
(* product family, statement-identical to twin                               *)
(* piu_zz_tau_enclosure_phi1024_slim: base product zz_prodf 1024 512 and     *)
(* full product zz_Phi 1024, each evaluated and pinned to a decimal literal  *)
(* as Set-carried identity data; full product = base product + balanced      *)
(* segtree root over 512<p<=2048 certified in piu_zz_tau_segtree_1024_merge. *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (re-exports bank3 and            *)
(* piu_zz_tau_enclosure_base: piu_zz_zprod_merge :1359),                     *)
(* piu_zz_poincare_engine, piu_zz_padic_clearing (Bid :46, Bid_elim :52,     *)
(* Bid_intro :55, zz_prodf :565, zz_Phi :573), piu_zz_tau_segtree_1024_merge *)
(* (piu_zz_segroot_1024 :1516); Stdlib QArith/ZArith/Arith/PArith/Lia/List.  *)
(* References. piu_zz_tau_enclosure_phi1024_slim.v (statement-identical      *)
(* twin); Zeilberger-Zudilin arXiv:1912.06345 (Lemma 2: the set P_n whose    *)
(* product is Phi_n).                                                        *)
(* Constructivity. Both conclusion faces are Set-carried identity data       *)
(* [Bid Z _ _], the single-constructor form mirroring stdlib equality (zero  *)
(* Prop components). Internal Prop identity bridge Bid_intro/Bid_elim (Qed   *)
(* in piu_zz_padic_clearing) consumed inside proofs only; both faces close   *)
(* Defined. vm_compute confined to the two concrete numeric pins; lia        *)
(* discharges one nat goal only; no axioms, no classical logic, no admits.   *)
(* Build. rocq c -native-compiler no -q -Q <library root> ""                 *)
(* zzphi_e_slim_equiv.v (single shot).                                       *)
(* ========================================================================= *)
Require Import piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.
Require Import piu_zz_tau_segtree_1024_merge.

(* The base product zz_prodf 1024 512: literal pin, evaluation by vm_compute. *)
Definition piu_zz_lit_Phibase_1024 : Z := 2676424583214047812886498025277%Z.

Lemma piu_zz_Phibase_1024 : Bid Z (zz_prodf 1024 512) piu_zz_lit_Phibase_1024.
Proof.
  apply Bid_intro.
  vm_compute. reflexivity.
Defined.

(* zz_Phi 1024: the product literal pin, assembled from the base product and *)
(* the segment-tree root over 512 < p <= 2048; the final step is the concrete *)
(* numeric pin multiplying the two literals.                                 *)
Definition piu_zz_lit_Phi_1024 : Z := 1247265667207878743564411746639630465837680150403967205716038259439454683881228755169778368855472723728093086558056377142445765017511506443750179754482867083617905365271468235023582470869802861523534438052014857889150368227303863291555158486883485396025660116039962900929732129927%Z.

Lemma piu_zz_zzPhi_1024 : Bid Z (zz_Phi 1024) piu_zz_lit_Phi_1024.
Proof.
  apply Bid_intro.
  unfold zz_Phi.
  replace (2 * 1024)%nat with (512 + 1536)%nat by lia.
  rewrite (Bid_elim Z _ _ (piu_zz_zprod_merge 1024%nat 512%nat 1536%nat)).
  rewrite (Bid_elim Z _ _ piu_zz_Phibase_1024).
  rewrite (Bid_elim Z _ _ piu_zz_segroot_1024).
  vm_compute. reflexivity.
Defined.

(* ============================================================ *)
(* Assumption audit: one Print Assumptions line per theorem.    *)
(* ============================================================ *)

Print Assumptions piu_zz_Phibase_1024.
Print Assumptions piu_zz_zzPhi_1024.
