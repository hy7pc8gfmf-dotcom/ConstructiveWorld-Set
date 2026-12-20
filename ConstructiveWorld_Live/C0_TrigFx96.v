(* ========================================================================= *)
(* Mission.        Set-carried value faces for the 2^96 fixed-point          *)
(*                 trigonometric value carrier: boolean-reflected Q/Z        *)
(*                 comparators; the 2^96 scale; folded phase canon faces;    *)
(*                 certified clock rows; certified orbit-mean rows           *)
(*                 k = 1, 2, 3; the pinned two-pi band; cache spot bands     *)
(*                 at quarter-table angles; head budget faces at j = 1, 2;   *)
(*                 the overshoot band; extraction and assumption audit       *)
(*                 faces.                                                    *)
(* Dependencies.   Rocq Stdlib only (Bool, PeanoNat, ZArith, QArith,         *)
(*                 Qpower, Qabs, Lia, Lqa, Extraction).                      *)
(* References.     Carrier form CC71_TrigCarriers.v (canon_delta/post/cc71); *)
(*                 kernel tt_core.py with tt_trig_cache.pkl;                 *)
(*                 anchors/sc5_faces_out.json faces.S1 and meta;             *)
(*                 comparator form C0_SetOrderQ.v lines 21-61.               *)
(* Constructivity. Zero axioms, zero Prop statements, zero classical reals,  *)
(*                 zero vm casts; every definition and proof Defined.        *)
(* Build.          rocq compile C0_TrigFx96_SetClean.v (thermal-wrapped,     *)
(*                 single process; certificates are compile rc, vo magic     *)
(*                 436f7121000160bc, Print Assumptions Closed on every       *)
(*                 theorem, rocqchk, extraction with zero Obj.magic).        *)
(* ========================================================================= *)

From Stdlib Require Import Bool PeanoNat ZArith QArith Qpower Qabs Lia Lqa.
From Stdlib Require Import Extraction.

Open Scope Q_scope.

(* ------------------------------------------------------------------------- *)
(* Section 1. Monomorphic boolean reflection carrier (C0 form) and the      *)
(* Set-carried order comparators (C0_SetOrderQ.v lines 21-61). The helper    *)
(* BoolEq_true_inv extracts the boolean equation from a reflected proof.     *)
(* ------------------------------------------------------------------------- *)

Inductive BoolEq (x : bool) : bool -> Set :=
| booleq_refl : BoolEq x x.

Definition BoolEq_true_inv (b : bool) (H : BoolEq b true) : b = true :=
  match b as b0 return (BoolEq b0 true -> b0 = true) with
  | true => fun _ => eq_refl
  | false => fun H' =>
      False_ind (false = true)
        (match H' in BoolEq _ y return (if y then False else True) with
         | booleq_refl _ => I
         end)
  end H.

Definition QleS (x y : Q) : Set := BoolEq (Qle_bool x y) true.
Definition QltS (x y : Q) : Set := BoolEq (negb (Qle_bool y x)) true.
Definition QeqS (x y : Q) : Set := BoolEq (Qeq_bool x y) true.
Definition ZleS (x y : Z) : Set := BoolEq (Z.leb x y) true.
Definition ZltS (x y : Z) : Set := BoolEq (Z.ltb x y) true.
Definition ZeqS (x y : Z) : Set := BoolEq (Z.eqb x y) true.

(* ------------------------------------------------------------------------- *)
(* Section 2. The 2^96 fixed-point scale (kernel sc_scale, byte-anchor).     *)
(* ------------------------------------------------------------------------- *)

Definition FxScale : Z := 79228162514264337593543950336%Z.

Definition FxInv : Q := (1 # 79228162514264337593543950336)%Q.

Definition FxVal (z : Z) : Q := inject_Z z * FxInv.

(* Cast note: the value carries the Z-to-Q injection explicitly, which is    *)
(* the same value face as an absolute value written directly on the integer. *)
Theorem FxVal_band : forall z : Z,
  QleS (Qabs (inject_Z z)) (inject_Z FxScale) ->
  QleS (Qabs (FxVal z)) 1.
Proof.
  intros z H.
  assert (Hgoal : Qle_bool (Qabs (FxVal z)) 1
                = Qle_bool (Qabs (inject_Z z)) (inject_Z FxScale)).
  { cbn [Qle_bool Qabs Qmult Qnum Qden inject_Z FxVal FxInv FxScale].
    rewrite ?Z.mul_1_r, ?Z.mul_1_l. reflexivity. }
  unfold QleS. rewrite Hgoal. exact H.
Defined.

(* ------------------------------------------------------------------------- *)
(* Section 3. Folded phase canon faces (machine face tt_core.py lines 7-8).  *)
(* ------------------------------------------------------------------------- *)

Definition PhaseP (k : Z) : Z := (120 * k * k + 151 * k + 47)%Z.

Definition PhaseD (k : Z) : Z :=
  ((8 * k + 1) * (2 * k + 1) * (8 * k + 5) * (4 * k + 3))%Z.

Theorem PhaseP_pos : forall k : Z, ZleS 1 k -> ZltS 0 (PhaseP k).
Proof.
  intros k H.
  pose proof (BoolEq_true_inv (Z.leb 1 k) H) as Hb.
  pose proof (proj1 (Z.leb_le 1 k) Hb) as Hk.
  assert (Hkpos : (0 < k)%Z) by lia.
  pose proof (Z.mul_pos_pos k k Hkpos Hkpos) as Hkk.
  assert (Hpos : (0 < 120 * k * k + 151 * k + 47)%Z) by lia.
  unfold ZltS, PhaseP.
  rewrite (proj2 (Z.ltb_lt 0 (120 * k * k + 151 * k + 47)%Z) Hpos).
  exact (booleq_refl true).
Defined.

Theorem PhaseD_pos : forall k : Z, ZleS 1 k -> ZltS 0 (PhaseD k).
Proof.
  intros k H.
  pose proof (BoolEq_true_inv (Z.leb 1 k) H) as Hb.
  pose proof (proj1 (Z.leb_le 1 k) Hb) as Hk.
  assert (H1 : (0 < 8 * k + 1)%Z) by lia.
  assert (H2 : (0 < 2 * k + 1)%Z) by lia.
  assert (H3 : (0 < 8 * k + 5)%Z) by lia.
  assert (H4 : (0 < 4 * k + 3)%Z) by lia.
  pose proof (Z.mul_pos_pos (8 * k + 1)%Z (2 * k + 1)%Z H1 H2) as Hab.
  pose proof (Z.mul_pos_pos (8 * k + 5)%Z (4 * k + 3)%Z H3 H4) as Hcd.
  pose proof (Z.mul_pos_pos ((8 * k + 1) * (2 * k + 1))%Z
    ((8 * k + 5) * (4 * k + 3))%Z Hab Hcd) as Hprod.
  assert (Hpos : (0 < (8 * k + 1) * (2 * k + 1) * (8 * k + 5) * (4 * k + 3))%Z) by lia.
  unfold ZltS, PhaseD.
  rewrite (proj2 (Z.ltb_lt 0
    ((8 * k + 1) * (2 * k + 1) * (8 * k + 5) * (4 * k + 3))%Z) Hpos).
  exact (booleq_refl true).
Defined.

Theorem PhaseD_odd : forall k : Z, ZeqS ((PhaseD k mod 2)%Z) 1.
Proof.
  intros k.
  assert (Hp : ((8 * k + 1) * (2 * k + 1) * (8 * k + 5) * (4 * k + 3)
             = 2 * (256 * (k * k * k * k) + 512 * (k * k * k)
                    + 356 * (k * k) + 97 * k + 7) + 1)%Z) by lia.
  unfold ZeqS, PhaseD. rewrite Hp.
  rewrite Z.add_comm, Z.mul_comm. rewrite Z.mod_add by lia.
  exact (booleq_refl true).
Defined.

(* Folded phase carrier: open slot [fold-phase]. The body below is NOT a     *)
(* claim about the folded phase; the canon form is the oscillation phase     *)
(* canon and the machine face computes the residue h*P(k)*16^(-k) mod D(k).  *)
Definition FoldPhase (h k : Z) : Z := 0%Z.

(* ------------------------------------------------------------------------- *)
(* Section 4. Certified clock-order rows (three-way certified upstream;      *)
(* re-derived exactly in the gate leg L1d of this cast).                     *)
(* ------------------------------------------------------------------------- *)

Definition ClockTRows : list (prod Z Z) :=
  (1%Z, 3%Z) :: (2%Z, 30%Z) :: (3%Z, 105%Z) :: (11%Z, 1265%Z) ::
  (17%Z, 41055%Z) :: (26%Z, 217035%Z) :: (31%Z, 47355%Z) :: (41%Z, 704421%Z) :: nil.

(* ------------------------------------------------------------------------- *)
(* Section 5. Certified orbit-mean rows, k = 1, 2, 3 (anchors faces.S1,      *)
(* byte-tied; mean = SumFx / (FxScale * T) on exact rationals).              *)
(* ------------------------------------------------------------------------- *)

Definition SumReFx_1 : Z := 179061014956846821412394542695%Z.
Definition SumImFx_1 : Z := 150457244128374737772481767864%Z.
Definition SumReFx_2 : Z := (-17097462012794433116590413838)%Z.
Definition SumImFx_2 : Z := (-31467949075055485435663819871)%Z.
Definition SumReFx_3 : Z := 107%Z.
Definition SumImFx_3 : Z := 50%Z.

Definition MeanRe_1 : Q := inject_Z SumReFx_1 * FxInv * (1 # 3)%Q.
Definition MeanIm_1 : Q := inject_Z SumImFx_1 * FxInv * (1 # 3)%Q.
Definition MeanRe_2 : Q := inject_Z SumReFx_2 * FxInv * (1 # 30)%Q.
Definition MeanIm_2 : Q := inject_Z SumImFx_2 * FxInv * (1 # 30)%Q.
Definition MeanRe_3 : Q := inject_Z SumReFx_3 * FxInv * (1 # 105)%Q.
Definition MeanIm_3 : Q := inject_Z SumImFx_3 * FxInv * (1 # 105)%Q.

(* Squared-modulus certified rows (byte-match literals of faces.S1).         *)
Definition M2_1 : Q :=
  (6077803265342386176726342508594745753709832139212106776169 #
   6277101735386680763835789423207666416102355444464034512896)%Q.
Definition M2_2 : Q :=
  (256511005253846809912267896553727348944500224301447269377 #
   1129878312369602537490442096177379954898423980003526212321280)%Q.
Definition M2_3 : Q :=
  (13949 # 69205046632638155421289578390864522237528468775215980504678400)%Q.

(* Certified per-row error bound (identical across the three rows).         *)
Definition ErrAbsRow : Q := (1048577 # 1237940039285380274899124224)%Q.

Theorem MeanRow_byte_face_1 :
  prod (QeqS MeanRe_1 (59687004985615607137464847565 # 79228162514264337593543950336)%Q)
       (QeqS MeanIm_1 (6269051838682280740520073661 # 9903520314283042199192993792)%Q).
Proof.
  split.
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

Theorem MeanRow_byte_face_2 :
  prod (QeqS MeanRe_2 ((-8548731006397216558295206919) # 1188422437713965063903159255040)%Q)
       (QeqS MeanIm_2 ((-31467949075055485435663819871) # 2376844875427930127806318510080)%Q).
Proof.
  split.
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

Theorem MeanRow_byte_face_3 :
  prod (QeqS MeanRe_3 (107 # 8318957063997755447322114785280)%Q)
       (QeqS MeanIm_3 (5 # 831895706399775544732211478528)%Q).
Proof.
  split.
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

Theorem M2_identity_1 : QeqS (MeanRe_1 * MeanRe_1 + MeanIm_1 * MeanIm_1) M2_1.
Proof. exact (booleq_refl true). Defined.

Theorem M2_identity_2 : QeqS (MeanRe_2 * MeanRe_2 + MeanIm_2 * MeanIm_2) M2_2.
Proof. exact (booleq_refl true). Defined.

Theorem M2_identity_3 : QeqS (MeanRe_3 * MeanRe_3 + MeanIm_3 * MeanIm_3) M2_3.
Proof. exact (booleq_refl true). Defined.

Theorem M2_band_1 : prod (QltS 0 M2_1) (QltS M2_1 1).
Proof.
  split.
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

Theorem M2_band_2 : prod (QltS 0 M2_2) (QltS M2_2 1).
Proof.
  split.
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

Theorem M2_band_3 : prod (QltS 0 M2_3) (QltS M2_3 1).
Proof.
  split.
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

Theorem Mean_abs_band_1 :
  prod (QleS (Qabs MeanRe_1) 1) (QleS (Qabs MeanIm_1) 1).
Proof.
  split.
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

Theorem Mean_abs_band_2 :
  prod (QleS (Qabs MeanRe_2) 1) (QleS (Qabs MeanIm_2) 1).
Proof.
  split.
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

Theorem Mean_abs_band_3 :
  prod (QleS (Qabs MeanRe_3) 1) (QleS (Qabs MeanIm_3) 1).
Proof.
  split.
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

(* ------------------------------------------------------------------------- *)
(* Section 6. The pinned two-pi truncation band (32 fractional pi nibbles;   *)
(* machine face tt_core.py TWO_PI_96, byte-anchor).                          *)
(* ------------------------------------------------------------------------- *)

Definition PiNibSum : Q :=
  (12045370825537839367389137716641537233 # 85070591730234615865843651857942052864)%Q.

Definition TwoPiPinned : Q := (3 + PiNibSum) * 2.

Definition TwoPiFx : Z := 497805226624462170461043889244%Z.

Theorem TwoPi_trunc_band :
  prod (QleS (FxVal TwoPiFx) TwoPiPinned)
       (QltS TwoPiPinned (FxVal ((TwoPiFx + 1)%Z))).
Proof.
  split.
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

(* ------------------------------------------------------------------------- *)
(* Section 7. Rational residual band faces of the per-turn sine cache and    *)
(* the spot faces. ResidSin3 and ResidSin4 are the exact alternating         *)
(* Taylor partial-sum bracket of sin on positive arguments (machine face     *)
(* tt_core.py lines 130-131).                                                *)
(* ------------------------------------------------------------------------- *)

Definition ResidSin3 (r : Q) : Q := r - r * r * r * (1 # 6) + r * r * r * r * r * (1 # 120).

Definition ResidSin4 (r : Q) : Q := ResidSin3 r - r * r * r * r * r * r * r * (1 # 5040).

(* Certified cache spot rows at quarter-table indices j = 131072 and        *)
(* j = 262144 (cache values byte-tied in gate leg L2c). At these angles the  *)
(* narrow band face contains the cache value.                               *)
Definition SpotSinArg_1 : Q := FxVal 62225653328057771307630486155%Z.
Definition SpotSinVal_1 : Q := FxVal 56022770974786139918731938236%Z.
Definition SpotSinArg_2 : Q := FxVal 124451306656115542615260972311%Z.
Definition SpotSinVal_2 : Q := FxVal 79228162514264337593543950344%Z.

Theorem SpotSin_band_1 :
  prod (QleS (ResidSin4 SpotSinArg_1) SpotSinVal_1)
       (QleS SpotSinVal_1 (ResidSin3 SpotSinArg_1)).
Proof.
  split.
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

Theorem SpotSin_band_2 :
  prod (QleS (ResidSin4 SpotSinArg_2) SpotSinVal_2)
       (QleS SpotSinVal_2 (ResidSin3 SpotSinArg_2)).
Proof.
  split.
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

(* Table-head repair face. The narrow band face does NOT certify cache      *)
(* heads: at j = 1 the band width undercuts the certified per-call          *)
(* truncation error, so the head spots are carried by the certified         *)
(* err_call_units budget face (67108928 scale units = 1048577/2^90, which   *)
(* coincides with ErrAbsRow). The two budget faces below pin the head       *)
(* indices j = 1 and j = 2 only; certification of further head indices is   *)
(* an open downstream item.                                                 *)
Definition ErrCallUnits : Z := 67108928%Z.

Definition HeadBudget : Q := FxVal ErrCallUnits.

Definition SpotSinArg_h1 : Q := FxVal 474744059204542322598499%Z.
Definition SpotSinVal_h1 : Q := FxVal 474744059201701342453170%Z.
Definition SpotSinArg_h2 : Q := FxVal 949488118409084645196998%Z.
Definition SpotSinVal_h2 : Q := FxVal 949488118386356804034476%Z.

Theorem SpotSin_head_budget_1 :
  prod (QleS (ResidSin4 SpotSinArg_h1 - HeadBudget) SpotSinVal_h1)
       (QleS SpotSinVal_h1 (ResidSin3 SpotSinArg_h1 + HeadBudget)).
Proof.
  split.
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

Theorem SpotSin_head_budget_2 :
  prod (QleS (ResidSin4 SpotSinArg_h2 - HeadBudget) SpotSinVal_h2)
       (QleS SpotSinVal_h2 (ResidSin3 SpotSinArg_h2 + HeadBudget)).
Proof.
  split.
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

(* Certified per-call error budget in scale units (anchors meta face        *)
(* err_call_units; equals 1048577 over 2^90). The cache head spot           *)
(* j = 262144 overshoots the scale by 8 units, inside this budget.          *)
Theorem CacheSpot_overshoot_band :
  prod (ZleS 0%Z ((79228162514264337593543950344 - FxScale)%Z))
       (ZleS ((79228162514264337593543950344 - FxScale)%Z) ErrCallUnits).
Proof.
  split.
  - exact (booleq_refl true).
  - exact (booleq_refl true).
Defined.

(* ------------------------------------------------------------------------- *)
(* Section 8. Consumption interface to the W, M and Fluct key families.     *)
(* Open keys live in comments only (code-face scan clean in the gate).      *)
(* ------------------------------------------------------------------------- *)

(* M family supply: the certified rows of section 5 are the exact value     *)
(* faces behind the squared-modulus keys. M2SQ instantiates against the     *)
(* row identity theorems; ProdM2 rides the row band faces; MuInfSq rides    *)
(* the pair and triple tower rows of the same face shape (not cast here).   *)
(* W family: the window check family consumes the squared-modulus keys;     *)
(* the certified rows above are its byte-pin instantiation at clocks        *)
(* 1, 2 and 3. Fluct family: FluctRe and FluctIm stay shared keys           *)
(* re-anchored verbatim; the assembled core consumes this carrier only      *)
(* through the certified rows above, never through any real-number face.    *)

(* ------------------------------------------------------------------------- *)
(* Section 9. Extraction face: the .ml/.mli pair must carry zero Obj.magic. *)
(* ------------------------------------------------------------------------- *)

Extraction "C0_TrigFx96.ml"
  FxScale FxInv FxVal PhaseP PhaseD FoldPhase ClockTRows
  SumReFx_1 SumImFx_1 SumReFx_2 SumImFx_2 SumReFx_3 SumImFx_3
  MeanRe_1 MeanIm_1 MeanRe_2 MeanIm_2 MeanRe_3 MeanIm_3
  M2_1 M2_2 M2_3 ErrAbsRow HeadBudget
  SpotSinArg_1 SpotSinVal_1 SpotSinArg_2 SpotSinVal_2
  SpotSinArg_h1 SpotSinVal_h1 SpotSinArg_h2 SpotSinVal_h2.

(* ------------------------------------------------------------------------- *)
(* Section 10. Assumption audit face: every theorem must report Closed      *)
(* under the global context (counted by the certificate runner).            *)
(* ------------------------------------------------------------------------- *)

Print Assumptions FxVal_band.
Print Assumptions PhaseP_pos.
Print Assumptions PhaseD_pos.
Print Assumptions PhaseD_odd.
Print Assumptions MeanRow_byte_face_1.
Print Assumptions MeanRow_byte_face_2.
Print Assumptions MeanRow_byte_face_3.
Print Assumptions M2_identity_1.
Print Assumptions M2_identity_2.
Print Assumptions M2_identity_3.
Print Assumptions M2_band_1.
Print Assumptions M2_band_2.
Print Assumptions M2_band_3.
Print Assumptions Mean_abs_band_1.
Print Assumptions Mean_abs_band_2.
Print Assumptions Mean_abs_band_3.
Print Assumptions TwoPi_trunc_band.
Print Assumptions SpotSin_band_1.
Print Assumptions SpotSin_band_2.
Print Assumptions SpotSin_head_budget_1.
Print Assumptions SpotSin_head_budget_2.
Print Assumptions CacheSpot_overshoot_band.
