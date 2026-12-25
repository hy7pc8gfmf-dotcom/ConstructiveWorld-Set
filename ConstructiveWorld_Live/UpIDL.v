(* Mission. alias shim so `Require Import UpIDL` resolves to the canonical
   UpIDL_P2 face (set93 lineage) without touching any statement.
   Dependencies. UpIDL_P2 (same directory, registered leaf).
   References. the set93 workspace lineage and the MAINONLY pack supply note.
   Constructivity. pure re-export; no statements, no axioms, no classical
     imports.
   Build. coqc (Rocq 9.3.0) in topological leaf order. *)
(* UpIDL alias shim: canonical face lives in UpIDL_P2 (set93 lineage). *)
Require Export UpIDL_P2.
