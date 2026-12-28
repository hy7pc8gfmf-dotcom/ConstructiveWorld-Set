(* Mission. stats_u1 module (Zeng-side pi-normality return batch SETCI-RSI-MINT2-PI-ZENG).
   Dependencies. the standard library.
   References. pi-norm return packs of batch SETCI-RSI-MINT2-PI-ZENG;
     provenance: Zeng-side archive directory of that batch.
   Constructivity. scan-clean: admission-free and postulate-free; statements
     carried on Set-compatible faces; conditional carriers marked in-body.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)
(* ========================================================================= *)
(* stats_u1.v                                                                *)
(* Mission.        U3 anchor-fraction materialization trio, derived from     *)
(*                 wave2-stats-bbp/verdict.md section 5 face U3 and the      *)
(*                 upgrade triage volume topics.md section 2 (U3 draft).     *)
(*                 Three closed Z equations: Z.div (num * 16^16) den is      *)
(*                 pinned for each anchor fraction of the BBP bracket        *)
(*                 family, each closed by vm_compute in one step.            *)
(* Scope lock (E-a honesty anchor).  These theorems materialize the         *)
(*                 fractions' OWN 16-nibble hex prefixes.  They are NOT      *)
(*                 digits of pi and they carry NO normality statement of     *)
(*                 any kind.  The three fractions are cited in their         *)
(*                 value-layer-downgraded classical reduced form             *)
(*                 (SHARED-COMMON-pi-zeng.md :23; downgrade                  *)
(*                 wording :109; materialization rows wave2-stats-bbp/       *)
(*                 fire1.out:99-101, kept unchanged).  Pi normality          *)
(*                 remains an open problem; this file is a machine           *)
(*                 verifiable step in front of that wall, nothing more.      *)
(* Data face.      Every numeric literal below is one explicit constant      *)
(*                 tied to a reference line; no digit table is transcribed.  *)
(*                 Fractions and prefixes: fire1.out:99-101 and SHARED :23.  *)
(*                 Weight w16 = 16^16 = 2^64.                                *)
(* Dependencies.   Stdlib ZArith only.  Zero project dependencies.           *)
(* Build.          coqc -Q <LIVE root> ConstructiveWorld_Live stats_u1.v     *)
(*                 run from this directory; the .vo is written here and      *)
(*                 never inside the LIVE tree, which stays read only.        *)
(* ========================================================================= *)

From Stdlib Require Import ZArith.
Open Scope Z_scope.

(* 16^16 = 18446744073709551616, the weight whose floor division turns a *)
(* fraction into its leading 16-nibble hex prefix. *)
Definition w16 : Z := 18446744073709551616.

(* ------------------------------------------------------------------ *)
(* Anchor 1: 1486/1133055                                             *)
(* carrier rows: SHARED :23; fire1.out:99 (ZB126 fire1.out:77)        *)
(* ------------------------------------------------------------------ *)

(* Base-10 pin of the 16-nibble prefix quotient. *)
Lemma anchor1486_hex16 :
  Z.div (1486 * w16) 1133055 = 24192878274693102.
Proof. vm_compute. reflexivity. Qed.

(* Same pin, stated against the hex constant of fire1.out:99. *)
Lemma anchor1486_hex16_prefix :
  Z.div (1486 * w16) 1133055 = 0x0055F34B6BA847EE.
Proof. vm_compute. reflexivity. Qed.

(* Prefix-fit guards: the fraction is a proper value in (0,1) and its   *)
(* quotient fits inside 16 nibbles, so the quotient reads as a prefix.  *)
Lemma anchor1486_prefix_fit :
  Z.ltb (Z.div (1486 * w16) 1133055) w16 = true /\
  Z.ltb 1486 1133055 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Anchor 2: 25681/22621131                                           *)
(* carrier rows: SHARED :23; fire1.out:100 (ZB126 fire1.out:79)       *)
(* ------------------------------------------------------------------ *)

Lemma anchor25681_hex16 :
  Z.div (25681 * w16) 22621131 = 20941960618898099.
Proof. vm_compute. reflexivity. Qed.

Lemma anchor25681_hex16_prefix :
  Z.div (25681 * w16) 22621131 = 0x004A669A2B96F2B3.
Proof. vm_compute. reflexivity. Qed.

Lemma anchor25681_prefix_fit :
  Z.ltb (Z.div (25681 * w16) 22621131) w16 = true /\
  Z.ltb 25681 22621131 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Anchor 3: 51067/90400695                                           *)
(* carrier rows: SHARED :23; fire1.out:101 (ZB126 fire1.out:81)       *)
(* ------------------------------------------------------------------ *)

Lemma anchor51067_hex16 :
  Z.div (51067 * w16) 90400695 = 10420493776205212.
Proof. vm_compute. reflexivity. Qed.

Lemma anchor51067_hex16_prefix :
  Z.div (51067 * w16) 90400695 = 0x0025056245EA359C.
Proof. vm_compute. reflexivity. Qed.

Lemma anchor51067_prefix_fit :
  Z.ltb (Z.div (51067 * w16) 90400695) w16 = true /\
  Z.ltb 51067 90400695 = true.
Proof. split; vm_compute; reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Trio consumer face: the three pins as one statement.               *)
(* ------------------------------------------------------------------ *)

Lemma stats_u1_trio :
  Z.div (1486 * w16) 1133055 = 24192878274693102 /\
  Z.div (25681 * w16) 22621131 = 20941960618898099 /\
  Z.div (51067 * w16) 90400695 = 10420493776205212.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Zero-axis attestation: each main pin must print                     *)
(* "Closed under the global context".                                  *)
Print Assumptions anchor1486_hex16.
Print Assumptions anchor1486_hex16_prefix.
Print Assumptions anchor1486_prefix_fit.
Print Assumptions anchor25681_hex16.
Print Assumptions anchor25681_hex16_prefix.
Print Assumptions anchor25681_prefix_fit.
Print Assumptions anchor51067_hex16.
Print Assumptions anchor51067_hex16_prefix.
Print Assumptions anchor51067_prefix_fit.
Print Assumptions stats_u1_trio.
