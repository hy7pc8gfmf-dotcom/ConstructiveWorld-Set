(* Mission. j_hya_cross41_int: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Lia, Stdlib, ZArith, none, outside.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
(* ========================================================================= *)
(* comment normalized: non-ASCII face removed per register hygiene (GAP-[W3]-[6]; original in
  clean-backup). *)
(* Mission.  Machine-check anchors for the l41 sweep readings reported by    *)
(*           wave-red32-041/s3: the t41 zero rows {31, 33}, the FLAT2 pair   *)
(*           {195, 238} with exact v41 = 2 and non-multiple quotients, the   *)
(*           deep-window point n = 1919 with exact v41 = 3, and the radical  *)
(*           axis data delta = 15424 with its six-mod chain and QR witnesses. *)
(* Status.   Read-level engineering (E-a honest anchor): every head is a     *)
(*           closed integer identity discharged by vm_compute.  No claim     *)
(*           about normality, no distribution theorem, no criterion theorem. *)
(*           The criterion itself stays an open reading at ledger rank C1.   *)
(* Independence.  Anchors restated from the BBP numerator combination        *)
(*           B = 4*S1 - 2*S4 - S5 - S6 (pn3_bbp_formula.v:3-5), whose term   *)
(*           numerator expands to 960*n^2 + 1208*n + 376 (bc_delta anchor    *)
(*           pins the discriminant 15424).  This module is standalone:       *)
(*           Stdlib-only Require, zero dependency on the l41 module.         *)
(* Zero faces. Zero assumption, zero open head, zero Section carrier,       *)
(*           zero float, zero classical logic, Require outside Stdlib = none.*)
(* Build.    coqc -Q <LIVE> "" -o hya_cross41_int.vo hya_cross41_int.v       *)
(* ========================================================================= *)

From Stdlib Require Import ZArith Lia.

Open Scope Z_scope.

Definition p_bbp (n : Z) : Z := 960 * n * n + 1208 * n + 376.

(* -- Part 1.  t41 zero rows and neighbour readings (roots mod 41) -- *)

Example bc_t41_r31_zero : p_bbp 31 mod 41 = 0.
Proof. vm_compute. reflexivity. Qed.

Example bc_t41_r33_zero : p_bbp 33 mod 41 = 0.
Proof. vm_compute. reflexivity. Qed.

Example bc_t41_r32_read24 : p_bbp 32 mod 41 = 24.
Proof. vm_compute. reflexivity. Qed.

Example bc_t41_r30_read10 : p_bbp 30 mod 41 = 10.
Proof. vm_compute. reflexivity. Qed.

(* -- Part 2.  FLAT2 anchors {195, 238}: 1681 divides, quotient not x41 -- *)

Example bc_p195 : p_bbp 195 = 36739936.
Proof. vm_compute. reflexivity. Qed.

Example bc_p195_div1681 : p_bbp 195 / 1681 = 21856.
Proof. vm_compute. reflexivity. Qed.

Example bc_q195_mod41 : p_bbp 195 / 1681 mod 41 = 3.
Proof. vm_compute. reflexivity. Qed.

Example bc_p238 : p_bbp 238 = 54666120.
Proof. vm_compute. reflexivity. Qed.

Example bc_p238_div1681 : p_bbp 238 / 1681 = 32520.
Proof. vm_compute. reflexivity. Qed.

Example bc_q238_mod41 : p_bbp 238 / 1681 mod 41 = 7.
Proof. vm_compute. reflexivity. Qed.

(* -- Part 3.  Deep-window anchor n = 1919 = 1681 + 238, exact v41 = 3 -- *)

Example bc_p1919 : p_bbp 1919 = 3537577088.
Proof. vm_compute. reflexivity. Qed.

Example bc_pow41_3 : 68921 = 41 * 41 * 41.
Proof. vm_compute. reflexivity. Qed.

Example bc_p1919_div41_3 : p_bbp 1919 / 68921 = 51328.
Proof. vm_compute. reflexivity. Qed.

Example bc_q1919_mod41 : p_bbp 1919 / 68921 mod 41 = 37.
Proof. vm_compute. reflexivity. Qed.

Example bc_1919_class : 1919 mod 1681 = 238.
Proof. vm_compute. reflexivity. Qed.

(* window-boundary companion: 1876 = 195 + 1681 (195 branch lift at t = 1)
   still has exact v41 = 2, so the 195 branch does not lift inside the
   deep window; only the 238 branch lifts (t = 1 gives 1919, v41 = 3). *)

Example bc_p1876 : p_bbp 1876 = 3380867544.
Proof. vm_compute. reflexivity. Qed.

Example bc_p1876_mod1681 : p_bbp 1876 mod 1681 = 0.
Proof. vm_compute. reflexivity. Qed.

Example bc_q1876 : p_bbp 1876 / 1681 = 2011224.
Proof. vm_compute. reflexivity. Qed.

Example bc_q1876_mod41 : p_bbp 1876 / 1681 mod 41 = 10.
Proof. vm_compute. reflexivity. Qed.

(* -- Part 4.  Radical-axis data: delta = 15424, six-mod chain, QR witnesses -- *)

Example bc_delta : 1208 * 1208 - 4 * 376 * 960 = 15424.
Proof. vm_compute. reflexivity. Qed.

Example bc_delta_mods : (15424 mod 23, 15424 mod 29, 15424 mod 31,
                         15424 mod 37, 15424 mod 41, 15424 mod 43)
                      = (14, 25, 17, 32, 8, 30).
Proof. vm_compute. reflexivity. Qed.

Example bc_qr41_witness7 : 7 * 7 mod 41 = 8.
Proof. vm_compute. reflexivity. Qed.

Example bc_qr41_witness34 : 34 * 34 mod 41 = 8.
Proof. vm_compute. reflexivity. Qed.

Example bc_qr29_witness5 : 5 * 5 mod 29 = 25.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions bc_t41_r31_zero.
Print Assumptions bc_t41_r33_zero.
Print Assumptions bc_t41_r32_read24.
Print Assumptions bc_t41_r30_read10.
Print Assumptions bc_p195.
Print Assumptions bc_p195_div1681.
Print Assumptions bc_q195_mod41.
Print Assumptions bc_p238.
Print Assumptions bc_p238_div1681.
Print Assumptions bc_q238_mod41.
Print Assumptions bc_p1919.
Print Assumptions bc_pow41_3.
Print Assumptions bc_p1919_div41_3.
Print Assumptions bc_q1919_mod41.
Print Assumptions bc_1919_class.
Print Assumptions bc_p1876.
Print Assumptions bc_p1876_mod1681.
Print Assumptions bc_q1876.
Print Assumptions bc_q1876_mod41.
Print Assumptions bc_delta.
Print Assumptions bc_delta_mods.
Print Assumptions bc_qr41_witness7.
Print Assumptions bc_qr41_witness34.
Print Assumptions bc_qr29_witness5.
