(* ========================================================================= *)
(* Module   : planb5_p7_mach_assembly                                        *)
(* Mission. Aggregation root for the three Machin-form exit statements:      *)
(*   (1) p7_assembly_bridge_amplify, the strong cross-index bridge           *)
(*       |mdot k - xL j| <= w k + 4*pie_mag (2j+2);                          *)
(*   (2) p7_assembly_modulus_k_of_b, the depth function k(b), the least      *)
(*       k with w k <= c0/(4*max(|b|,1)^11), c0 = 1/71663616, delivered      *)
(*       with its budget face and its minimality face;                       *)
(*   (3) p7_assembly_parity_interleave, the j = 0 parity-interleave bundle:  *)
(*       four ordering faces plus the exact value mdot 0 - mdot 1 =          *)
(*       16*arctan(1/5) - 4*arctan(1/239).  Each statement face is a         *)
(*       verbatim transcription of its upstream canonical form and each      *)
(*       proof forwards the upstream witness term; no new mathematics.       *)
(* Dependencies. cast_bridge (mach_mdot, mach_own_modulus,                   *)
(*   mach_edge_bridge_amplify), cast_modulus (mach_modulus_target,           *)
(*   mach_modulus_k_of_b), cast_parity (parity_interleave_mdot),             *)
(*   S01_BaseRing (NatLe, And as the Set-level product), S02_CauchyComplete  *)
(*   (QleT'/QltT/QeqT Id-bool carriers), S11_TP3B5 (atan_mag),               *)
(*   LW0MLicBridge (lw0m_xL), PiEnvelope (pie_mag); Stdlib QArith.           *)
(* References. mach_edge_bridge_amplify in cast_bridge (limit elimination    *)
(*   of the Machin tail via atan_tail_bound and pie_mag);                    *)
(*   mach_modulus_k_of_b in cast_modulus (least-index search over the        *)
(*   decidable Q order); parity_interleave_mdot in cast_parity.              *)
(* Constructivity. All three statement faces are Set-carried (Id-bool        *)
(*   decision carriers QleT'/QltT/QeqT, sigT, and And as the Set-level       *)
(*   product); zero axioms, zero admitted goals; each proof term is the      *)
(*   upstream witness itself, closed transparently with Defined so every     *)
(*   conclusion face extracts (no Qed and no Prop face in this file).        *)
(* Build. rocq c -native-compiler no -q -Q <Set world root> "" this file.  *)
(* ========================================================================= *)

From Stdlib Require Import QArith.QArith QArith.Qabs.
Require Import S01_BaseRing S02_CauchyComplete S11_TP3B5
               LW0MLicBridge PiEnvelope.
Require Import cast_bridge cast_modulus cast_parity.

(* Statement 1, verbatim from the upstream strong bridge. *)
Theorem p7_assembly_bridge_amplify : forall (k j : nat),
  QleT' (Qabs (mach_mdot k - lw0m_xL j))
        (mach_own_modulus k + 4 * pie_mag (2 * j + 2)).
Proof.
  intros k j. exact (mach_edge_bridge_amplify k j).
Defined.

(* Statement 2, verbatim from the upstream modulus function. *)
Definition p7_assembly_modulus_k_of_b (b : Q) :
  sigT (fun k : nat => And
    (QleT' (mach_own_modulus k) (mach_modulus_target b))
    (forall m : nat, NatLe (Datatypes.S m) k ->
      QltT (mach_modulus_target b) (mach_own_modulus m)))
  := mach_modulus_k_of_b b.

(* Statement 3, verbatim from the upstream parity-interleave bundle. *)
Theorem p7_assembly_parity_interleave :
  And (QltT (mach_mdot 40) (mach_mdot 0 - mach_own_modulus 40))
  (And (QltT (mach_mdot 1 + mach_own_modulus 40) (mach_mdot 40))
  (And (And (QltT (mach_mdot 2) (mach_mdot 0))
            (QltT (mach_mdot 1) (mach_mdot 3)))
  (And (QltT (mach_mdot 1) (mach_mdot 0))
       (QeqT (mach_mdot 0 - mach_mdot 1)
             (16 * atan_mag 1 (1 # 5)%Q
              - 4 * atan_mag 1 (1 # 239)%Q))))).
Proof.
  exact parity_interleave_mdot.
Defined.

(* Assumption audit: one line per named statement. *)
Print Assumptions p7_assembly_bridge_amplify.
Print Assumptions p7_assembly_modulus_k_of_b.
Print Assumptions p7_assembly_parity_interleave.
