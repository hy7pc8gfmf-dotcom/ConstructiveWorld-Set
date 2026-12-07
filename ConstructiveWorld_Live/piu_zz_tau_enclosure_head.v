(* ========================================================================= *)
(* Module   : piu_zz_tau_enclosure_head                                     *)
(* Mission. Exact integer literal chain for the discrete products Phi_n =   *)
(*           prod_{p in P_n} p of the ZZ (2020) pi family: pins for         *)
(*           Phi_256 and Phi_512 plus the base product zz_prodf 512 512,    *)
(*           each carrying its evaluation as Set-level identity data and    *)
(*           pinning it to a decimal literal; first of the four             *)
(*           literal-chain slices, inherited downstream through the         *)
(*           Export chain.                                                  *)
(* Dependencies. piu_zz_tau_enclosure_bank4 (exports bank3, bank2 and      *)
(*           piu_zz_tau_enclosure_base with piu_zz_zprod_merge and          *)
(*           piu_zz_zprod_seg), piu_zz_poincare_engine,                     *)
(*           piu_zz_padic_clearing (Bid :46, Bid_elim :52, Bid_intro :55,   *)
(*           zz_in_Pn :365, zz_prodf :565, zz_Phi :569); Stdlib             *)
(*           QArith/ZArith/Arith/PArith/Lia/List.                           *)
(* References. piu_zz_padic_clearing (the P_n window and product            *)
(*           definitions pinned here); piu_zz_tau_enclosure_base (zprod     *)
(*           segment algebra over the same products).                       *)
(* Constructivity. All three conclusion faces are Set-carried identity      *)
(*           data [Bid Z _ _]; no statement face carries a Prop predicate   *)
(*           and no Set carrier embeds a Prop component.  The only Prop     *)
(*           bridges consumed (Bid_intro/Bid_elim, opaque in their home     *)
(*           module) mirror the stdlib identity constructor and its         *)
(*           elimination, inside proofs only.  vm_compute is confined to    *)
(*           the three concrete numeric pins and each face re-checks by     *)
(*           kernel conversion at Defined; lia only on nat/Z goals; zero    *)
(*           axioms, zero classical logic.                                  *)
(* Build. rocq c -native-compiler no -q -Q <this directory> ""              *)
(*           piu_zz_tau_enclosure_head.v (single shot).                     *)
(* ========================================================================= *)

Require Export piu_zz_tau_enclosure_bank4.
From Stdlib Require Import QArith ZArith Arith PArith Lia List.
Require Import piu_zz_poincare_engine piu_zz_padic_clearing.

(* zz_Phi 256: the product literal pin, evaluation by vm_compute. *)
Definition piu_zz_lit_Phi_256 : Z := 10531954717205949017997279253314421329492748083002717783603484345653957%Z.

Lemma piu_zz_zzPhi_256 : Bid Z (zz_Phi 256) piu_zz_lit_Phi_256.
Proof.
  apply Bid_intro.
  unfold zz_Phi.
  replace (2 * 256)%nat with 512%nat by lia.
  vm_compute. reflexivity.
Defined.

(* The base product zz_prodf 512 512: literal pin. *)
Definition piu_zz_lit_Phibase_512 : Z := 10450272394096255644816989%Z.

Lemma piu_zz_Phibase_512 : Bid Z (zz_prodf 512 512) piu_zz_lit_Phibase_512.
Proof.
  apply Bid_intro.
  vm_compute. reflexivity.
Defined.

(* zz_Phi 512: the product literal pin, evaluation by vm_compute. *)
Definition piu_zz_lit_Phi_512 : Z := 173295236299308448593556905083609058155631866250228657065711436893134800997337914581124422241893724245071046206461595926053757363611401%Z.

Lemma piu_zz_zzPhi_512 : Bid Z (zz_Phi 512) piu_zz_lit_Phi_512.
Proof.
  apply Bid_intro.
  unfold zz_Phi.
  replace (2 * 512)%nat with (512 + 512)%nat by lia.
  vm_compute. reflexivity.
Defined.

(* ============================================================ *)
(* Audit section: one Print Assumptions line per theorem of this piece. *)
(* ============================================================ *)

Print Assumptions piu_zz_zzPhi_256.
Print Assumptions piu_zz_Phibase_512.
Print Assumptions piu_zz_zzPhi_512.
