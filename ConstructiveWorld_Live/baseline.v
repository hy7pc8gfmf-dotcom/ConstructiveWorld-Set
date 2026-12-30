(* ========================================================================= *)
(* baseline.v - the battery baseline module of batch SETCI-RSI-W4CLEAN-001. *)
(*                                                                          *)
(* Mission. One Set-carried sanity face: probe_trivial proves QeqS 1 1 (the *)
(*   equality 1 = 1 over Q, decided by vm_compute), so the import closure   *)
(*   and the Q comparator layer are exercised before any real leaf runs.    *)
(* Dependencies. C0_SetOrderQ and pn3_atan_series (local closure), plus the *)
(*   Stdlib surface Bool PeanoNat NArith ZArith QArith Qabs Qminmax Lia     *)
(*   Lqa List.                                                              *)
(* Constructivity. Zero axioms: the face rides a Set carrier (the QeqS      *)
(*   boolean comparator) and closes under vm_compute; the in-file           *)
(*   Print Assumptions line must read Closed under the global context.      *)
(* Build. rocq compile (Rocq 9.3) -Q <sandbox root> "" in dependency order: *)
(*   C0_SetOrderQ, pn3_atan_series, then this file; the assumption audit    *)
(*   rides the in-file Print Assumptions line.                              *)
(* References. Battery baseline leaf of the W4 cleaning batch; sibling      *)
(*   leaves of the same batch share this import closure.                    *)
(* ========================================================================= *)

Require Import C0_SetOrderQ.
Require Import pn3_atan_series.
From Stdlib Require Import Bool PeanoNat NArith ZArith QArith Qabs Qminmax Lia Lqa List.

Open Scope Q_scope.

Lemma probe_trivial : QeqS 1 1.
Proof. apply qeqS_intro. vm_compute. reflexivity. Defined.

Print Assumptions probe_trivial.
