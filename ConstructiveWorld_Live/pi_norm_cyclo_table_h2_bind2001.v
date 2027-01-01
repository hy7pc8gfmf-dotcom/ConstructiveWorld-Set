(* Mission. pi_norm_cyclo_table_h2_bind2001 module (pi-norm campaign mint
   wave SETCI-RSI-PRBATCH-20270101-W2, ticket T4, seat cyclo-h2): the
   mandated heavy 2001-slot byte-same binding of the h=2 phase machine
   against the stored transcription face, isolated from
   pi_norm_cyclo_table_h2_n10000 as its own compile unit (the E6
   heavy-cast precedent; same-shape sibling of
   pi_norm_cyclo_table_h1_bind2001, EXP-20261227-0002).
   Window-boundary declaration (recon ADJUST resolution, made explicit
   before minting). The numeral 2001 in this module's name is declared
   here to be a NEW window bound: this module binds machine slots
   0..2000, i.e. the first 2001 slots of the h=2 table, whose new
   boundary slot 2000 (pi digit 2001 under the slot n = digit n+1
   convention of comp_orbit_bind_p2000) lies one step past every
   occupied window. The occupied near-name family is distinct:
   comp_orbit_bind_p2000 enumerates pinned slots 0..1999 (pi digits
   1..2000, cob_shot_upto 1999) and stops there; h2_pibind_cast
   discharges the H2 numeric agreement leaf at K0 = 25 on the Q level
   and binds no table-slot prefix at all; the in-module binds of
   pi_norm_cyclo_table_h2_n10000 stop at 256 slots and the stored-vs-
   stored reconcile covers the h=1 table only. No family overlap.
   Dependencies. the standard library; local: pi_norm_cyclo_h2_data
     (the stored transcription face cy2_h2_ledger, read-only),
     pi_norm_cyclo_table_h2_n10000 (the h=2 bite machine cy2_shot_upto
     and its 256-slot kernel anchors).
   References. pi_norm_cyclo_table_h1_bind2001.v (h1 same-shape heavy
     binding, EXP-20261227-0002, rocqchk about 20 minutes); ticket T4
     of batch SETCI-RSI-PRBATCH-20270101-W2; comp_orbit_bind_p2000.v
     and h2_pibind_cast.v headers (occupied-window evidence for the
     ADJUST resolution); comp_orbit_bind E6 precedent (heavy casts
     isolated from the fast tree).  E-a anchor: pi normality is
     unproven; this binding certifies value-layer byte agreement of two
     independent computation paths at reading level only; it carries no
     uniformity or normality language anywhere.
   Constructivity. scan-clean: no Axiom, no Admitted, no sorry, no
     vm_cast_no_check; exactly one heavy vm_compute cast, cost declared
     in-body (one machine evaluation of about 2.0e6 head terms over
     2001 slots, quadratic in slot count; the kernel checker re-runs
     the cast once; the compared stored side is literal data, so the
     cast is half the work of the h1 bind2001 whose checker pass
     measured about 20 minutes; single-shot heavy verdict, cap 900
     seconds, no second compile on cap overrun).
   Build. taskpolicy -c utility nice -n 10 coqc (Rocq 9.3.0)
     -native-compiler no -q -Q <sbx> "" <this file>; then
     /Users/zuguangzhao/.opam/rocq93/bin/rocqchk -o
     -bytecode-compiler yes -Q <sbx> "" pi_norm_cyclo_table_h2_bind2001. *)
(* ======================================================================== *)
From Stdlib Require Import Bool PArith NArith ZArith List.
Import ListNotations.
Open Scope Z_scope.
Require Import pi_norm_cyclo_h2_data.
Require Import pi_norm_cyclo_table_h2_n10000.

(* The mandated 2001-slot byte-same reconciliation: the h=2 machine face
   over slots 0..2000 equals the stored transcription face's first 2001
   entries, byte for byte.  Two independent computation paths (the
   in-kernel BBP bite machine vs the transcribed double-Python-leg data
   leaf), one table prefix.  The cast evaluates the machine once; an
   unexpected mismatch fails the compile loud. *)
Theorem cy2_bind_2001 :
  cy2_shot_upto 2 2000%nat = map Some (firstn 2001%nat cy2_h2_ledger).
Proof.
  vm_compute.
  reflexivity.
(* GRADE: C *)
Qed.

Print Assumptions cy2_bind_2001.
