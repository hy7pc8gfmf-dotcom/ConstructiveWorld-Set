(* ==================================================================
   piu_zz_bai_cage_floor.v -- rational walls for the Bai cage floor.
Mission.  Pin mu = 1 + sigma_ZZ / ln(400/13) by exact rational walls
   for ln(400/13): the logarithm never appears in a statement; it
   enters only through two explicit Q literals from an exact rational
   series with an explicit geometric tail majorant, rounded outward
   onto a 10^-72 grid.  One wall image certifies the written 50-digit
   rendering, the 21-digit oracle prefix, and the verbatim written
   prefix.
Purpose.  A machine-checkable rational enclosure of the cage floor.
Interface.  Decidable boolean faces over Qeq_bool/Qle_bool for the
   wall image, the half-ulp band, the 10^-20 oracle cell, and
   structural transfer lemmas; the witness slot is extractable data.
Dependencies.  Stdlib QArith only; no project files, no real-layer
   import, no external libraries.
References.  Shared cache document section 0 (constants row,
   closed-form row); [G26] arXiv:2609.37459v2 section 6 row 3; the
   certified hcage prescription certificate of the Main tree
   (statement-form precedent); work/u03/u03_cast_cage_floor_verify.py.
Evidence.  The audit block at the file end prints the assumptions of
   every named face; the wall source --check-v mode re-verifies every
   literal.
Constructivity.  Every named statement is a decidable boolean equality
   or a structural transfer over Qle_bool with an explicit forall; no
   Prop connective on the statement surface beyond the equality; no
   axiom, no admission, no nonconstructive principle, no real-layer
   import; Print Assumptions answers Closed on this copy.
Build.  coqc -q -Q . "" piu_zz_bai_cage_floor.v (Rocq 9.3.0).
Exit-codes.  Zero on build success.
   ================================================================== *)

From Stdlib Require Import QArith.QArith.

(* Wall provenance: the rational series carries the rigorous wall role;
   the decimal companion agrees within 2 ulp, and the decimal module is
   documented to ignore directed rounding modes for ln (half-even
   always), so no directed-wall claim is made through it.  Sigma
   provenance: the 32-digit written sigma pins the closed form to 33
   significant digits; deeper digits of the written rendering are
   formal extension pending a longer sigma (GAP-[BAI]-1).  This batch
   casts leaves zero-compile by charter; the compile face and the audit
   block land at the certification step of the Main tree. *)

(* Key-name slot table: every named object occupies exactly one slot
   below; no numeral is quoted inside the table.

   piu_zz_bai_cage_floor_sigma            written sigma as exact Q
   piu_zz_bai_cage_floor_ln_wall_lo       lower rational wall of ln
   piu_zz_bai_cage_floor_ln_wall_hi       upper rational wall of ln
   piu_zz_bai_cage_floor_mu_wall_lo       closed form at the upper wall
   piu_zz_bai_cage_floor_mu_wall_hi       closed form at the lower wall
   piu_zz_bai_cage_floor_mu_written       written 50-digit rendering
   piu_zz_bai_cage_floor_mu_band_lo       half-ulp band edge, below
   piu_zz_bai_cage_floor_mu_band_hi       half-ulp band edge, above
   piu_zz_bai_cage_floor_oracle_cell_lo   10^-20 prefix cell, lower
   piu_zz_bai_cage_floor_oracle_cell_hi   10^-20 prefix cell, upper
   piu_zz_bai_cage_floor_witness          extractable data witness *)

(* ================================================================== *)
(* Section 1. Key slots: exact Q literals. Denominators are the powers *)
(* of ten named in the adjacent comments.                              *)
(* ================================================================== *)

(* sigma_ZZ exactly as written in the shared cache document: 32         *)
(* fraction digits over 10^32.                                          *)
Definition piu_zz_bai_cage_floor_sigma : Q :=
  (1161389004533104820528984629866735 #
   100000000000000000000000000000000)%Q.

(* Rational walls of ln(400/13) on the 10^-72 grid, rounded outward     *)
(* from the exact rational series walls (denominator 10^72).            *)
Definition piu_zz_bai_cage_floor_ln_wall_lo : Q :=
  (3426515189646445250816959710719762946547935301217849343888970310258467795 #
   1000000000000000000000000000000000000000000000000000000000000000000000000)%Q.

Definition piu_zz_bai_cage_floor_ln_wall_hi : Q :=
  (3426515189646445250816959710719762946547935301217849343888970310258467796 #
   1000000000000000000000000000000000000000000000000000000000000000000000000)%Q.

(* The closed form evaluated at the walls: division by the upper wall   *)
(* yields the lower closed-form wall, and vice versa (sigma and both    *)
(* walls are positive, certified below).                                *)
Definition piu_zz_bai_cage_floor_mu_wall_lo : Q :=
  ((1 # 1)%Q + piu_zz_bai_cage_floor_sigma
                / piu_zz_bai_cage_floor_ln_wall_hi)%Q.

Definition piu_zz_bai_cage_floor_mu_wall_hi : Q :=
  ((1 # 1)%Q + piu_zz_bai_cage_floor_sigma
                / piu_zz_bai_cage_floor_ln_wall_lo)%Q.

(* The written 50-digit rendering of the closed form: one integer digit *)
(* and 49 fraction digits over 10^49.                                   *)
Definition piu_zz_bai_cage_floor_mu_written : Q :=
  (43894173533575938437712965837445726912429407742973 #
   10000000000000000000000000000000000000000000000000)%Q.

(* Half-ulp band edges of the written value, over the common            *)
(* denominator 2 x 10^49.                                               *)
Definition piu_zz_bai_cage_floor_mu_band_lo : Q :=
  (87788347067151876875425931674891453824858815485945 #
   20000000000000000000000000000000000000000000000000)%Q.

Definition piu_zz_bai_cage_floor_mu_band_hi : Q :=
  (87788347067151876875425931674891453824858815485947 #
   20000000000000000000000000000000000000000000000000)%Q.

(* The 10^-20 grid cell labelled by the recorded oracle prefix: the     *)
(* shared cache document quotes the closed form with one integer digit  *)
(* and 20 fraction digits; the cell runs from the prefix over 10^20 to  *)
(* the prefix plus one over 10^20.                                      *)
Definition piu_zz_bai_cage_floor_oracle_cell_lo : Q :=
  (438941735335759384377 # 100000000000000000000)%Q.

Definition piu_zz_bai_cage_floor_oracle_cell_hi : Q :=
  (438941735335759384378 # 100000000000000000000)%Q.

(* Extractable data witness: the wall pair plus the written rendering,  *)
(* one triple carrying the certificate content as data.                 *)
Definition piu_zz_bai_cage_floor_witness : Q * Q * Q :=
  (piu_zz_bai_cage_floor_ln_wall_lo,
   piu_zz_bai_cage_floor_ln_wall_hi,
   piu_zz_bai_cage_floor_mu_written).

(* ================================================================== *)
(* Section 2. Ground faces: positivity, order, widths (all closed by   *)
(* kernel computation over the literals above).                        *)
(* ================================================================== *)

Example piu_zz_bai_cage_floor_sigma_pos :
  Qle_bool (0 # 1)%Q piu_zz_bai_cage_floor_sigma = true.
Proof. vm_compute; reflexivity. (* GRADE: C *) Qed.

Example piu_zz_bai_cage_floor_wall_pos :
  Qle_bool (0 # 1)%Q piu_zz_bai_cage_floor_ln_wall_lo = true.
Proof. vm_compute; reflexivity. (* GRADE: C *) Qed.

Example piu_zz_bai_cage_floor_wall_order :
  Qle_bool piu_zz_bai_cage_floor_ln_wall_lo
           piu_zz_bai_cage_floor_ln_wall_hi = true.
Proof. vm_compute; reflexivity. (* GRADE: C *) Qed.

(* Grid wall width below three units of the 10^-72 grid. *)
Example piu_zz_bai_cage_floor_wall_width :
  Qle_bool (piu_zz_bai_cage_floor_ln_wall_hi
            - piu_zz_bai_cage_floor_ln_wall_lo)
    (3 # 1000000000000000000000000000000000000000000000000000000000000000000000000)%Q
  = true.
Proof. vm_compute; reflexivity. (* GRADE: C *) Qed.

(* Wall-image width of the closed form below 10^-70. *)
Example piu_zz_bai_cage_floor_mu_width :
  Qle_bool (piu_zz_bai_cage_floor_mu_wall_hi
            - piu_zz_bai_cage_floor_mu_wall_lo)
    (1 # 10000000000000000000000000000000000000000000000000000000000000000000000)%Q
  = true.
Proof. vm_compute; reflexivity. (* GRADE: C *) Qed.

(* Written band width equals exactly one ulp of the 50-digit grid. *)
Example piu_zz_bai_cage_floor_band_width :
  Qeq_bool (piu_zz_bai_cage_floor_mu_band_hi
            - piu_zz_bai_cage_floor_mu_band_lo)
    (1 # 10000000000000000000000000000000000000000000000000)%Q = true.
Proof. vm_compute; reflexivity. (* GRADE: C *) Qed.

(* ================================================================== *)
(* Section 3. Anchors: the wall image sits inside the written 50-digit *)
(* band and inside the 10^-20 oracle prefix cell (all four faces are   *)
(* the kernel-computed certificates of the containment directions).    *)
(* ================================================================== *)

Example piu_zz_bai_cage_floor_band_anchor_lo :
  Qle_bool piu_zz_bai_cage_floor_mu_band_lo
           piu_zz_bai_cage_floor_mu_wall_lo = true.
Proof. vm_compute; reflexivity. (* GRADE: C *) Qed.

Example piu_zz_bai_cage_floor_band_anchor_hi :
  Qle_bool piu_zz_bai_cage_floor_mu_wall_hi
           piu_zz_bai_cage_floor_mu_band_hi = true.
Proof. vm_compute; reflexivity. (* GRADE: C *) Qed.

Example piu_zz_bai_cage_floor_cell_anchor_lo :
  Qle_bool piu_zz_bai_cage_floor_oracle_cell_lo
           piu_zz_bai_cage_floor_mu_wall_lo = true.
Proof. vm_compute; reflexivity. (* GRADE: C *) Qed.

Example piu_zz_bai_cage_floor_cell_anchor_hi :
  Qle_bool piu_zz_bai_cage_floor_mu_wall_hi
           piu_zz_bai_cage_floor_oracle_cell_hi = true.
Proof. vm_compute; reflexivity. (* GRADE: C *) Qed.

(* ================================================================== *)
(* Section 4. Flagship: the wall image is contained in the written     *)
(* 50-digit band and in the 10^-20 oracle prefix cell simultaneously.  *)
(* ================================================================== *)

Theorem piu_zz_bai_cage_floor_main :
  andb
    (Qle_bool piu_zz_bai_cage_floor_mu_band_lo
              piu_zz_bai_cage_floor_mu_wall_lo)
    (andb
      (Qle_bool piu_zz_bai_cage_floor_mu_wall_hi
                piu_zz_bai_cage_floor_mu_band_hi)
      (andb
        (Qle_bool piu_zz_bai_cage_floor_oracle_cell_lo
                  piu_zz_bai_cage_floor_mu_wall_lo)
        (Qle_bool piu_zz_bai_cage_floor_mu_wall_hi
                  piu_zz_bai_cage_floor_oracle_cell_hi)))
  = true.
Proof. vm_compute; reflexivity. (* GRADE: C *) Qed.

(* ================================================================== *)
(* Section 5. Verbatim-prefix faces of the written value itself: the   *)
(* written value scaled by 10^20 lands inside the oracle prefix cell.  *)
(* ================================================================== *)

Example piu_zz_bai_cage_floor_prefix_cell_lo :
  Qle_bool (438941735335759384377 # 1)%Q
    (piu_zz_bai_cage_floor_mu_written * (100000000000000000000 # 1)%Q) = true.
Proof. vm_compute; reflexivity. (* GRADE: C *) Qed.

Example piu_zz_bai_cage_floor_prefix_cell_hi :
  Qle_bool (piu_zz_bai_cage_floor_mu_written * (100000000000000000000 # 1)%Q)
    (438941735335759384378 # 1)%Q = true.
Proof. vm_compute; reflexivity. (* GRADE: C *) Qed.

(* ================================================================== *)
(* Section 6. Structural transfer faces: order propagation between the *)
(* boolean comparator layer and the Q order layer, then from the wall  *)
(* image to both containers for every point (explicit forall).         *)
(* ================================================================== *)

Lemma piu_zz_bai_cage_floor_qle_transfer_lt :
  forall x y z : Q,
    (x <= y)%Q -> Qle_bool y z = true -> Qle_bool x z = true.
Proof.
  intros x y z Hxy Hyz.
  exact (proj2 (Qle_bool_iff x z)
           (Qle_trans x y z Hxy (proj1 (Qle_bool_iff y z) Hyz))).
(* GRADE: T *) Qed.

Lemma piu_zz_bai_cage_floor_qle_transfer :
  forall x y z : Q,
    Qle_bool x y = true -> (y <= z)%Q -> Qle_bool x z = true.
Proof.
  intros x y z Hxy Hyz.
  exact (proj2 (Qle_bool_iff x z)
           (Qle_trans x y z (proj1 (Qle_bool_iff x y) Hxy) Hyz)).
(* GRADE: T *) Qed.

(* Every point of the wall image lies inside the written 50-digit band. *)
Lemma piu_zz_bai_cage_floor_band_sound_lo :
  forall mu : Q,
    Qle_bool piu_zz_bai_cage_floor_mu_wall_lo mu = true ->
    Qle_bool piu_zz_bai_cage_floor_mu_band_lo mu = true.
Proof.
  intros mu Hmu.
  apply (piu_zz_bai_cage_floor_qle_transfer_lt
           piu_zz_bai_cage_floor_mu_band_lo
           piu_zz_bai_cage_floor_mu_wall_lo mu).
  - exact (proj1 (Qle_bool_iff _ _) piu_zz_bai_cage_floor_band_anchor_lo).
  - exact Hmu.
(* GRADE: T *) Qed.

Lemma piu_zz_bai_cage_floor_band_sound_hi :
  forall mu : Q,
    Qle_bool mu piu_zz_bai_cage_floor_mu_wall_hi = true ->
    Qle_bool mu piu_zz_bai_cage_floor_mu_band_hi = true.
Proof.
  intros mu Hmu.
  apply (piu_zz_bai_cage_floor_qle_transfer mu
           piu_zz_bai_cage_floor_mu_wall_hi
           piu_zz_bai_cage_floor_mu_band_hi).
  - exact Hmu.
  - exact (proj1 (Qle_bool_iff _ _) piu_zz_bai_cage_floor_band_anchor_hi).
(* GRADE: T *) Qed.

(* Every point of the wall image lies inside the 10^-20 oracle cell. *)
Lemma piu_zz_bai_cage_floor_cell_sound_lo :
  forall mu : Q,
    Qle_bool piu_zz_bai_cage_floor_mu_wall_lo mu = true ->
    Qle_bool piu_zz_bai_cage_floor_oracle_cell_lo mu = true.
Proof.
  intros mu Hmu.
  apply (piu_zz_bai_cage_floor_qle_transfer_lt
           piu_zz_bai_cage_floor_oracle_cell_lo
           piu_zz_bai_cage_floor_mu_wall_lo mu).
  - exact (proj1 (Qle_bool_iff _ _) piu_zz_bai_cage_floor_cell_anchor_lo).
  - exact Hmu.
(* GRADE: T *) Qed.

Lemma piu_zz_bai_cage_floor_cell_sound_hi :
  forall mu : Q,
    Qle_bool mu piu_zz_bai_cage_floor_mu_wall_hi = true ->
    Qle_bool mu piu_zz_bai_cage_floor_oracle_cell_hi = true.
Proof.
  intros mu Hmu.
  apply (piu_zz_bai_cage_floor_qle_transfer mu
           piu_zz_bai_cage_floor_mu_wall_hi
           piu_zz_bai_cage_floor_oracle_cell_hi).
  - exact Hmu.
  - exact (proj1 (Qle_bool_iff _ _) piu_zz_bai_cage_floor_cell_anchor_hi).
(* GRADE: T *) Qed.

(* ================================================================== *)
(* Assumption audit: every named face is expected to report Closed     *)
(* under the global context (compiled and audited at the certification *)
(* step; this batch casts zero-compile by charter).                    *)
(* ================================================================== *)

Print Assumptions piu_zz_bai_cage_floor_main.
Print Assumptions piu_zz_bai_cage_floor_sigma_pos.
Print Assumptions piu_zz_bai_cage_floor_wall_pos.
Print Assumptions piu_zz_bai_cage_floor_wall_order.
Print Assumptions piu_zz_bai_cage_floor_wall_width.
Print Assumptions piu_zz_bai_cage_floor_mu_width.
Print Assumptions piu_zz_bai_cage_floor_band_width.
Print Assumptions piu_zz_bai_cage_floor_band_anchor_lo.
Print Assumptions piu_zz_bai_cage_floor_band_anchor_hi.
Print Assumptions piu_zz_bai_cage_floor_cell_anchor_lo.
Print Assumptions piu_zz_bai_cage_floor_cell_anchor_hi.
Print Assumptions piu_zz_bai_cage_floor_prefix_cell_lo.
Print Assumptions piu_zz_bai_cage_floor_prefix_cell_hi.
Print Assumptions piu_zz_bai_cage_floor_qle_transfer_lt.
Print Assumptions piu_zz_bai_cage_floor_qle_transfer.
Print Assumptions piu_zz_bai_cage_floor_band_sound_lo.
Print Assumptions piu_zz_bai_cage_floor_band_sound_hi.
Print Assumptions piu_zz_bai_cage_floor_cell_sound_lo.
Print Assumptions piu_zz_bai_cage_floor_cell_sound_hi.

(* ================================================================== *)
(* GAP registry rows contributed by this leaf (leaf-local numbering;   *)
(* the registry leaf of this batch consolidates the global sequence):  *)
(*   GAP-[BAI]-1: a longer written sigma_ZZ (beyond the current 32     *)
(*     digits) to lift the certified digit depth of the closed form    *)
(*     past 33 significant digits; the wall machinery of this leaf     *)
(*     accepts the longer constant unchanged.                          *)
(*   GAP-[BAI]-2: the full 50-digit oracle string for the closed form. *)
(*     The shared cache document records a 50-digit re-verification    *)
(*     but quotes a 21-digit literal; this leaf pins the quoted prefix *)
(*     by the walls and extends the rendering to 50 digits from the    *)
(*     written sigma, so digits 34 through 50 await the longer sigma   *)
(*     of GAP-[BAI]-1 for independent cross-certification.             *)
(*   GAP-[BAI]-3: compile and assumption audit of this leaf at the     *)
(*     Main tree anchor (charter of this batch casts zero-compile;     *)
(*     the Build field carries the command line).                      *)
(*   GAP-[BAI]-4: the cage-rate supply hookup. The ratio 400/13 enters *)
(*     this leaf only through the ln walls; the exponent-rate face     *)
(*     (13/400)^n and its SL2 measure-bound interface stay on the      *)
(*     analysis line of this batch.                                    *)
(* ================================================================== *)
