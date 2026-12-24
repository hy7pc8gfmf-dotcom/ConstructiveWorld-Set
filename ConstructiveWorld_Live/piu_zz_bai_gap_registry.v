(*
   piu_zz_bai_gap_registry.v -- ordered certification gap registry.
Mission.  Encode the ordered gap sequence GAP-[BAI]-[1] through
   GAP-[BAI]-[13] as exact Set-carried data and close the registry
   total-count assertion by exact computation.
Purpose.  Turn the certification boundary into rows a consumer can
   enumerate, sum, and audit mechanically.
Interface.  gap_row records under chain keys GAP-[BAI]-[n], the
   counting, effort, edge, and checker functions over them, and the
   total-count assertion bai_gap_registry_total.
Dependencies.  None outside the Rocq prelude: file-local inductive
   lists and rows over nat and bool; no Require line in this file.
Evidence.  G26 section 9 knowledge face through the shared brief
   (face map, acceptance caps, notation canon); zero network access.
   Rows carry chain keys as data; totals and effort sums are named
   extractable values.
Constructivity.  Every construction is Set-carried; every field is
   nat, bool, or a file-local inductive; every predicate is a
   decidable bool function; no global assumption, no proof
   abandonment, no weakened kernel check, no excluded-middle or
   choice principle, and no real-number face.
Build.  coqc -q piu_zz_bai_gap_registry.v; this casting pass runs
   zero coqc, the certification pass owns the compile face.
Exit-codes.  Zero on build success; the assumption audit lines at
   the file end cover every theorem and lemma in it.
   ================================================================== *)

(* Topic classes.  One row opens exactly one certification face: four
   leaf faces, four verification legs, four document faces, and one
   compile gate, matching the shared-brief mapping. *)
Inductive gap_topic : Set :=
| TopicLeafDirectional   : gap_topic
| TopicLeafConstants     : gap_topic
| TopicLeafCageFloor     : gap_topic
| TopicLeafRegistry      : gap_topic
| TopicVerifyDirectional : gap_topic
| TopicVerifyConstants   : gap_topic
| TopicVerifyCageFloor   : gap_topic
| TopicVerifyClosedForm  : gap_topic
| TopicDocGapSpectrum    : gap_topic
| TopicDocPortingMap     : gap_topic
| TopicDocCageInterface  : gap_topic
| TopicDocDoorB          : gap_topic
| TopicGateCompile       : gap_topic.

(* External precondition classes for a gap row. *)
Inductive gap_precond : Set :=
| PrecNone         : gap_precond
| PrecMainAnchor   : gap_precond
| PrecConstantFace : gap_precond
| PrecLeafFace     : gap_precond
| PrecVerifyLeg    : gap_precond.

(* Deliverable classes for a gap row. *)
Inductive gap_deliver : Set :=
| DelivVFile        : gap_deliver
| DelivVerifyScript : gap_deliver
| DelivDoc          : gap_deliver
| DelivCompileGate  : gap_deliver.

(* File-local dependency list: registry keys a row depends on. *)
Inductive gap_deps : Set :=
| deps_nil : gap_deps
| deps_cons : nat -> gap_deps -> gap_deps.

(* One registry row: seven fields, all Set-carried.
   gap_key           chain slot n of the key GAP-[BAI]-[n]
   row_topic         certification face the gap opens
   gap_dep           prerequisite keys inside this registry
   gap_effort_hours  planning estimate in working hours
   row_precond       external precondition class
   row_deliver       deliverable class
   gap_closed        certification flag; false while the gap stays open
   Naming note: the three projection slots are named row_topic,
   row_precond, and row_deliver because a projection name must differ
   from the inductive type name it carries under Rocq 9.3; the field
   types are unchanged.                                        *)
Record gap_row : Set := mk_gap_row {
  gap_key : nat;
  row_topic : gap_topic;
  gap_dep : gap_deps;
  gap_effort_hours : nat;
  row_precond : gap_precond;
  row_deliver : gap_deliver;
  gap_closed : bool
}.

(* File-local row list. *)
Inductive gap_rows : Set :=
| rows_nil : gap_rows
| rows_cons : gap_row -> gap_rows -> gap_rows.

(* ------------------------------------------------------------------------ *)
(* Registry functions.  All are transparent and structurally recursive.      *)
(* ------------------------------------------------------------------------ *)

Fixpoint deps_len (d : gap_deps) : nat :=
  match d with
  | deps_nil => 0
  | deps_cons _ t => S (deps_len t)
  end.

Fixpoint deps_mem (k : nat) (d : gap_deps) : bool :=
  match d with
  | deps_nil => false
  | deps_cons h t => orb (Nat.eqb h k) (deps_mem k t)
  end.

(* A dependency list is well placed when every key on it is below k; the     *)
(* chain checker uses this to make the key order a topological order.       *)
Fixpoint deps_all_lt (k : nat) (d : gap_deps) : bool :=
  match d with
  | deps_nil => true
  | deps_cons h t => andb (Nat.ltb h k) (deps_all_lt k t)
  end.

Definition row_dag_ok (r : gap_row) : bool :=
  deps_all_lt (gap_key r) (gap_dep r).

Fixpoint rows_dag_ok (rs : gap_rows) : bool :=
  match rs with
  | rows_nil => true
  | rows_cons r t => andb (row_dag_ok r) (rows_dag_ok t)
  end.

(* Chain keys must read 1, 2, 3, ... from the head of the row list. *)
Fixpoint rows_chain_from (expect : nat) (rs : gap_rows) : bool :=
  match rs with
  | rows_nil => true
  | rows_cons r t =>
      andb (Nat.eqb (gap_key r) expect) (rows_chain_from (S expect) t)
  end.

Definition rows_chain_ok (rs : gap_rows) : bool := rows_chain_from 1 rs.

Fixpoint rows_len (rs : gap_rows) : nat :=
  match rs with
  | rows_nil => 0
  | rows_cons _ t => S (rows_len t)
  end.

Fixpoint rows_effort (rs : gap_rows) : nat :=
  match rs with
  | rows_nil => 0
  | rows_cons r t => Nat.add (gap_effort_hours r) (rows_effort t)
  end.

(* Effort restricted to a key range, both bounds included. *)
Fixpoint rows_effort_in (lo hi : nat) (rs : gap_rows) : nat :=
  match rs with
  | rows_nil => 0
  | rows_cons r t =>
      if andb (Nat.leb lo (gap_key r)) (Nat.leb (gap_key r) hi)
      then Nat.add (gap_effort_hours r) (rows_effort_in lo hi t)
      else rows_effort_in lo hi t
  end.

Fixpoint rows_dep_edges (rs : gap_rows) : nat :=
  match rs with
  | rows_nil => 0
  | rows_cons r t => Nat.add (deps_len (gap_dep r)) (rows_dep_edges t)
  end.

(* True when no row in the list is marked closed. *)
Fixpoint rows_all_open (rs : gap_rows) : bool :=
  match rs with
  | rows_nil => true
  | rows_cons r t => andb (negb (gap_closed r)) (rows_all_open t)
  end.

Fixpoint rows_app (a b : gap_rows) : gap_rows :=
  match a with
  | rows_nil => b
  | rows_cons r t => rows_cons r (rows_app t b)
  end.

(* ------------------------------------------------------------------------ *)
(* Registry rows.  Order matters: the chain checker reads keys 1 to 13 from  *)
(* the head, and every dependency key must stay below the owning key so the  *)
(* key order is a topological order of the dependency chain.  Effort values  *)
(* are planning estimates in working hours, not measured quantities.  The    *)
(* closed flag is false on every row: inside a zero-compile casting work stream no  *)
(* row is certified, and the terminal compile gate is the only row that can  *)
(* close the registry later.                                                 *)
(* ------------------------------------------------------------------------ *)

(* GAP-[BAI]-[1] Leaf face U01: directional inequality mu(Bai) < mu(ZZ) by
   exact Q cross-multiplication; shared brief section 1, leaf one. *)
Definition row_leaf_directional : gap_row :=
  mk_gap_row 1 TopicLeafDirectional deps_nil 6 PrecMainAnchor DelivVFile false.

(* GAP-[BAI]-[2] Leaf face U02: the four Bai constants as exact Q values
   plus the ZZ2020 difference face; shared brief section 1, leaf two. *)
Definition row_leaf_constants : gap_row :=
  mk_gap_row 2 TopicLeafConstants deps_nil 4 PrecMainAnchor DelivVFile false.

(* GAP-[BAI]-[3] Leaf face U03: cage floor closed form against the 50-digit
   oracle; consumes the constant face for sigma; shared brief section 1,
   leaf three. *)
Definition row_leaf_cage_floor : gap_row :=
  mk_gap_row 3 TopicLeafCageFloor (deps_cons 2 deps_nil) 8
    PrecConstantFace DelivVFile false.

(* GAP-[BAI]-[4] Leaf face U04: this gap registry leaf; it registers the
   chain opened by the three leaf faces above; shared brief section 1,
   leaf four. *)
Definition row_leaf_registry : gap_row :=
  mk_gap_row 4 TopicLeafRegistry
    (deps_cons 1 (deps_cons 2 (deps_cons 3 deps_nil))) 3
    PrecLeafFace DelivVFile false.

(* GAP-[BAI]-[5] Verification leg U05: independent Fraction recheck of the
   directional inequality as a second implementation; shared brief
   section 2. *)
Definition row_verify_directional : gap_row :=
  mk_gap_row 5 TopicVerifyDirectional (deps_cons 1 deps_nil) 2
    PrecLeafFace DelivVerifyScript false.

(* GAP-[BAI]-[6] Verification leg U06: independent Q cross-check of the
   constants; shared brief section 2. *)
Definition row_verify_constants : gap_row :=
  mk_gap_row 6 TopicVerifyConstants (deps_cons 2 deps_nil) 2
    PrecLeafFace DelivVerifyScript false.

(* GAP-[BAI]-[7] Verification leg U07: independent 50-digit recheck of the
   cage floor as a third implementation; shared brief section 2. *)
Definition row_verify_cage_floor : gap_row :=
  mk_gap_row 7 TopicVerifyCageFloor (deps_cons 3 deps_nil) 3
    PrecLeafFace DelivVerifyScript false.

(* GAP-[BAI]-[8] Verification leg U08: closed-form extension probe held at
   the data-consistency level; shared brief section 2. *)
Definition row_verify_closed_form : gap_row :=
  mk_gap_row 8 TopicVerifyClosedForm
    (deps_cons 2 (deps_cons 3 deps_nil)) 2
    PrecLeafFace DelivVerifyScript false.

(* GAP-[BAI]-[9] Document face U09: full certification gap spectrum with a
   dependency graph and effort estimates; shared brief section 3. *)
Definition row_doc_gap_spectrum : gap_row :=
  mk_gap_row 9 TopicDocGapSpectrum
    (deps_cons 1 (deps_cons 2 (deps_cons 3 (deps_cons 4 deps_nil)))) 4
    PrecLeafFace DelivDoc false.

(* GAP-[BAI]-[10] Document face U10: porting map from the ZZ2020 tree to
   the Bai family, keyed by constant swap; shared brief section 3. *)
Definition row_doc_porting_map : gap_row :=
  mk_gap_row 10 TopicDocPortingMap (deps_cons 2 deps_nil) 5
    PrecConstantFace DelivDoc false.

(* GAP-[BAI]-[11] Document face U11: cage ratio against the SL2 measure
   interface around ln(400/13); shared brief section 3. *)
Definition row_doc_cage_interface : gap_row :=
  mk_gap_row 11 TopicDocCageInterface (deps_cons 3 deps_nil) 4
    PrecLeafFace DelivDoc false.

(* GAP-[BAI]-[12] Document face U12: door-B analogy, structural deduction
   of the prize face for the Bai family; shared brief section 3. *)
Definition row_doc_door_b : gap_row :=
  mk_gap_row 12 TopicDocDoorB
    (deps_cons 1 (deps_cons 2 deps_nil)) 4
    PrecLeafFace DelivDoc false.

(* GAP-[BAI]-[13] Terminal compile gate: every leaf face compiled with its
   assumption audit closing, every verification leg green.  This row moves
   the registry from cast to certified; the shared brief section 5
   zero-compile casting rule makes this gate the certification boundary. *)
Definition row_gate_compile : gap_row :=
  mk_gap_row 13 TopicGateCompile
    (deps_cons 1
      (deps_cons 2
        (deps_cons 3
          (deps_cons 4
            (deps_cons 5
              (deps_cons 6
                (deps_cons 7 deps_nil))))))) 3
    PrecVerifyLeg DelivCompileGate false.

(* Derivation note for the total count.  The registry total 13 is derived
   from the shared-brief agent mapping alone: four leaf faces (its section 1),
   four independent verification legs (its section 2), four document faces
   (its section 3), plus the one terminal compile gate that its section 5
   makes the certification boundary of a zero-compile casting work stream.  The
   agent ask also names a bc2 gap-map knowledge face as a derivation basis;
   a recursive name search over the work-stream root found no such artifact, so the
   bc2 face is registered absent here and the count rests on the shared
   brief alone. *)

(* Phase blocks: rows 1-4 leaf faces, rows 5-8 verification legs,
   rows 9-12 document faces, row 13 the compile gate. *)
Definition bai_gap_registry_leaf_block : gap_rows :=
  rows_cons row_leaf_directional
    (rows_cons row_leaf_constants
      (rows_cons row_leaf_cage_floor
        (rows_cons row_leaf_registry rows_nil))).

Definition bai_gap_registry_verify_block : gap_rows :=
  rows_cons row_verify_directional
    (rows_cons row_verify_constants
      (rows_cons row_verify_cage_floor
        (rows_cons row_verify_closed_form rows_nil))).

Definition bai_gap_registry_doc_block : gap_rows :=
  rows_cons row_doc_gap_spectrum
    (rows_cons row_doc_porting_map
      (rows_cons row_doc_cage_interface
        (rows_cons row_doc_door_b rows_nil))).

Definition bai_gap_registry_gate_block : gap_rows :=
  rows_cons row_gate_compile rows_nil.

(* The full registry, assembled from the four phase blocks. *)
Definition bai_gap_registry : gap_rows :=
  rows_app
    (rows_app
      (rows_app bai_gap_registry_leaf_block bai_gap_registry_verify_block)
      bai_gap_registry_doc_block)
    bai_gap_registry_gate_block.

(* Named audit witnesses for the extraction face.  Each witness is tied to
   the registry by a theorem below, so an extracted registry exposes its
   audit numbers as values that cannot drift from the rows. *)
Definition bai_gap_total_witness : nat := 13.
Definition bai_gap_effort_total_witness : nat := 50.
Definition bai_gap_edge_witness : nat := 24.
Definition bai_gap_leaf_phase_witness : nat := 21.
Definition bai_gap_verify_phase_witness : nat := 9.
Definition bai_gap_doc_phase_witness : nat := 17.
Definition bai_gap_gate_phase_witness : nat := 3.

(* ------------------------------------------------------------------------ *)
(* General list lemmas consumed by the phase-partition theorem.             *)
(* ------------------------------------------------------------------------ *)

Lemma add_assoc_local :
  forall (x y z : nat), Nat.add (Nat.add x y) z = Nat.add x (Nat.add y z).
Proof.
  intros x y z.
  induction x as [| p IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
(* GRADE: M *)
Qed.

Lemma rows_len_app :
  forall (a b : gap_rows),
    rows_len (rows_app a b) = Nat.add (rows_len a) (rows_len b).
Proof.
  intros a b.
  induction a as [| r a' IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
(* GRADE: M *)
Qed.

Lemma rows_effort_app :
  forall (a b : gap_rows),
    rows_effort (rows_app a b) = Nat.add (rows_effort a) (rows_effort b).
Proof.
  intros a b.
  induction a as [| r a' IH].
  - reflexivity.
  - simpl. rewrite IH. rewrite add_assoc_local. reflexivity.
(* GRADE: M *)
Qed.

(* ------------------------------------------------------------------------ *)
(* Registry assertions.  Every statement is an equality over Set data and    *)
(* closes by exact computation or by the lemmas above; the count assertion  *)
(* is the mission assertion of this leaf.                                   *)
(* ------------------------------------------------------------------------ *)

(* Mission assertion, GAP total count: the registry holds exactly 13 rows. *)
Theorem bai_gap_registry_total :
  rows_len bai_gap_registry = bai_gap_total_witness.
Proof.
  vm_compute.
  reflexivity.
(* GRADE: T *)
Qed.

(* Effort total over all thirteen rows. *)
Theorem bai_gap_registry_effort :
  rows_effort bai_gap_registry = bai_gap_effort_total_witness.
Proof.
  vm_compute.
  reflexivity.
(* GRADE: T *)
Qed.

(* Dependency edge count over all thirteen rows. *)
Theorem bai_gap_registry_edges :
  rows_dep_edges bai_gap_registry = bai_gap_edge_witness.
Proof.
  vm_compute.
  reflexivity.
(* GRADE: T *)
Qed.

(* Every dependency key stays below its owning key, so the key order is a
   topological order of the dependency chain. *)
Theorem bai_gap_registry_dag_ok :
  rows_dag_ok bai_gap_registry = true.
Proof.
  vm_compute.
  reflexivity.
(* GRADE: T *)
Qed.

(* Chain keys read 1, 2, 3, ... in registry order. *)
Theorem bai_gap_registry_chain_ok :
  rows_chain_ok bai_gap_registry = true.
Proof.
  vm_compute.
  reflexivity.
(* GRADE: T *)
Qed.

(* Honesty assertion: in a zero-compile casting work stream no row is certified,
   so no row is marked closed here. *)
Theorem bai_gap_registry_all_open :
  rows_all_open bai_gap_registry = true.
Proof.
  vm_compute.
  reflexivity.
(* GRADE: T *)
Qed.

(* Per-phase effort sums, each tied to its named witness. *)
Theorem bai_gap_leaf_phase :
  rows_effort_in 1 4 bai_gap_registry = bai_gap_leaf_phase_witness.
Proof.
  vm_compute.
  reflexivity.
(* GRADE: T *)
Qed.

Theorem bai_gap_verify_phase :
  rows_effort_in 5 8 bai_gap_registry = bai_gap_verify_phase_witness.
Proof.
  vm_compute.
  reflexivity.
(* GRADE: T *)
Qed.

Theorem bai_gap_doc_phase :
  rows_effort_in 9 12 bai_gap_registry = bai_gap_doc_phase_witness.
Proof.
  vm_compute.
  reflexivity.
(* GRADE: T *)
Qed.

Theorem bai_gap_gate_phase :
  rows_effort_in 13 13 bai_gap_registry = bai_gap_gate_phase_witness.
Proof.
  vm_compute.
  reflexivity.
(* GRADE: T *)
Qed.

(* Phase partition: the four per-block effort sums recombine into the
   registry total through the append lemma, three rewrites plus exact
   computation. *)
Theorem bai_gap_registry_phase_partition :
  Nat.add (rows_effort bai_gap_registry_leaf_block)
    (Nat.add (rows_effort bai_gap_registry_verify_block)
      (Nat.add (rows_effort bai_gap_registry_doc_block)
               (rows_effort bai_gap_registry_gate_block)))
  = rows_effort bai_gap_registry.
Proof.
  unfold bai_gap_registry.
  rewrite rows_effort_app.
  rewrite rows_effort_app.
  rewrite rows_effort_app.
  vm_compute.
  reflexivity.
(* GRADE: M *)
Qed.

(* ------------------------------------------------------------------------ *)
(* Assumption audit faces for the certification gate.  When the gate         *)
(* compiles this file, each line below must print the closed-under-global-  *)
(* context verdict; fourteen audit lines cover every theorem and lemma.     *)
(* ------------------------------------------------------------------------ *)

Print Assumptions bai_gap_registry_total.
Print Assumptions bai_gap_registry_effort.
Print Assumptions bai_gap_registry_edges.
Print Assumptions bai_gap_registry_dag_ok.
Print Assumptions bai_gap_registry_chain_ok.
Print Assumptions bai_gap_registry_all_open.
Print Assumptions bai_gap_leaf_phase.
Print Assumptions bai_gap_verify_phase.
Print Assumptions bai_gap_doc_phase.
Print Assumptions bai_gap_gate_phase.
Print Assumptions bai_gap_registry_phase_partition.
Print Assumptions add_assoc_local.
Print Assumptions rows_len_app.
Print Assumptions rows_effort_app.
