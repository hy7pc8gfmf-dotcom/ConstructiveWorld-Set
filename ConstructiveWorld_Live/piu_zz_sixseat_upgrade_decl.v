(* ========================================================================= *)
(* Module   : piu_zz_sixseat_upgrade_decl                                    *)
(* Mission. Six-seat ledger upgrade declaration for the uncond_close        *)
(*           conditional assembly (uncond_close.v:47-60).  The honest       *)
(*           pre-M4 state is 2/6 born-closed seats (l2_dv_hp,               *)
(*           planb4_l4_htri_mirror; uncond_close.v:7-11) with four          *)
(*           explicit Set-typed slot premises; this face declares the       *)
(*           post-M4 state seat by seat from the M4 castings and the        *)
(*           assembly verdict ledger row EXP-20270101-0024.  Per-seat       *)
(*           coverage verdict, one line each: seat 1 Hp - born closure      *)
(*           stands plus M4 channel anchor READY (piu_zz_cd_channel_hp,     *)
(*           cd_clearing.v:495-501); seat 2 Htri - born closure stands      *)
(*           plus M4 channel bridge READY (piu_zz_cd_dval_htri,             *)
(*           cd_clearing.v:506-514); seat 3 Hcoef - explicit premise,      *)
(*           M4 supplies the integer-typing half only (piu_zz_bcoef_is_Z,   *)
(*           bcoef_zz.v:935-952, n0 double pin :959-968), the growth-band  *)
(*           body is open (GAP-[M5]-[2]) and the 12-slot pinning forbids   *)
(*           direct 18-band supply; seat 4 Hesc - explicit premise, zero    *)
(*           M4 supply (GAP-[M5]-[3]); seat 5 Hcage - vacant by design:     *)
(*           the M5 channel is the cage-free zerotouch five-premise face    *)
(*           (planb1:427-448) and the canonical pinning is already vm-red  *)
(*           at n = 1 (uncond_close.v:94-97), so the seat keeps its        *)
(*           explicit premise unsupplied; seat 6 Hexit - explicit premise, *)
(*           anchor half READY (piu_zz_cd_D cd_clearing.v:96, three        *)
(*           machine pins :127-134, unconditional Dsol recursion           *)
(*           :364-376), K-existence body open (GAP-[M3C]-[2], forall-n      *)
(*           rides GAP-[M4]-[2]).  Headline read: the born-closed count    *)
(*           stays 2/6 - the upgrade adds zero born closures because the   *)
(*           M5 channel twin is uncast (GAP-[M5]-[1]) - plus one M4        *)
(*           supply layer touching four seats.  Standing mismatch rule:    *)
(*           the six-seat verbatim pinning tuple (planb4_g1_A,             *)
(*           planb4_g1_B, l2_dv, sigma = 12) differs from the M4 supply    *)
(*           channel (cleared C, cleared D, sl12_dval_pi xpi, sigma = 18); *)
(*           the assembly landing is a new twin in the uncond_close_cond   *)
(*           shape or the zerotouch five-premise shape with the tuple       *)
(*           swapped - never a direct insertion into the six seats.        *)
(* Dependencies. Stdlib ZArith + Arith + List only; self-contained         *)
(*           declaration census face: zero in-tree Requires and zero       *)
(*           M4-casting Requires - every M4 face is cited by path:line,    *)
(*           none re-declared or re-proved here.                            *)
(* References. uncond_close.v:47-60/:86-97; planb4_l4_fourslots.v:52-84    *)
(*           (four verbatim slots)/:94-129 (three mirror bridges);          *)
(*           planb1_hcage_zerotouch_prescription.v:48/:58/:399-448;         *)
(*           piu_zz_e_carrier.v:55-57/:637-672; sl2_anchor_carrier.v       *)
(*           :126-134 (Hp born)/:137 (Htri born)/:256 (xpi bracket);       *)
(*           sl3_d1_sigma_lift.v:103-105 (downward band ban);              *)
(*           piu_zz_kernel_face_gd2p01.v:648-668 (b_nonzero, its           *)
(*           A_{n,0} nonzero premise itself open); M4 castings under       *)
(*           D:/M4casting-20270101/clean/: bcoef_zz.v:935-968,             *)
(*           cd_clearing.v:96/:127-134/:318-352/:364-376/:479-514,         *)
(*           sigma18_unified_pin.v:52-72/:127-147; VERDICT-M4-20270101.md  *)
(*           sections 4-8; rocqwash ledger EXP-20270101-0024 (six-seat     *)
(*           assembly spec, the authority of this declaration).             *)
(* Constructivity. Every face Set-carried (an inductive seat_state, bool   *)
(*           census comparators, Z numeral shells); zero axioms, zero      *)
(*           admits, zero postulates, zero fabricated A,B instances; the   *)
(*           open obligations stay explicit in a keyed register and are    *)
(*           never discharged by declaration; all exports Qed-sealed;      *)
(*           vm_compute on census numerals only.                            *)
(* Build. coqc -native-compiler no -q -Q <this dir> ""                     *)
(*           piu_zz_sixseat_upgrade_decl.v (Rocq 9.3.0, single lane;       *)
(*           self-contained, no tree vo closure needed).  This piece is a  *)
(*           declaration face only: it certifies the census it states,     *)
(*           not any supply it cites.                                       *)
(* ========================================================================= *)

From Stdlib Require Import ZArith.ZArith Arith.Arith.
From Stdlib Require Import List.
Import ListNotations.

(* ================================================================== *)
(* Section 1. Seat states and the census comparators.                 *)
(* ================================================================== *)

Inductive seat_state : Set :=
  | born_closed                   (* a born proof stands in the tree       *)
  | born_closed_m4_anchored       (* born proof stands + M4 channel anchor *)
  | open_m4_partial               (* explicit premise + M4 partial anchor  *)
  | open_explicit                 (* explicit Set-typed premise, no supply *)
  | vacant_by_design.             (* bypassed by the cage-free M5 channel  *)

Definition seat_eqb (a b : seat_state) : bool :=
  match a, b with
  | born_closed, born_closed => true
  | born_closed_m4_anchored, born_closed_m4_anchored => true
  | open_m4_partial, open_m4_partial => true
  | open_explicit, open_explicit => true
  | vacant_by_design, vacant_by_design => true
  | _, _ => false
  end.

Fixpoint seat_count (s : seat_state) (l : list seat_state) : nat :=
  match l with
  | [] => 0%nat
  | x :: t => if seat_eqb x s then S (seat_count s t) else seat_count s t
  end.

Fixpoint seat_ledger_eqb (a b : list seat_state) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => andb (seat_eqb x y) (seat_ledger_eqb a' b')
  | _, _ => false
  end.

(* ================================================================== *)
(* Section 2. The pre-M4 ledger (v1): verbatim the uncond_close       *)
(*            honest position - two born closures, four explicit      *)
(*            premises, none claimed.                                 *)
(* ================================================================== *)

Definition sixseat_ledger_v1 : list seat_state :=
  [born_closed; born_closed; open_explicit; open_explicit;
   open_explicit; open_explicit].

Theorem v1_born_count : seat_count born_closed sixseat_ledger_v1 = 2%nat.
Proof. reflexivity. Qed.

Theorem v1_open_count : seat_count open_explicit sixseat_ledger_v1 = 4%nat.
Proof. reflexivity. Qed.

(* ================================================================== *)
(* Section 3. The post-M4 ledger (v2): one declaration per seat,      *)
(*            each with its citation line.                            *)
(* ================================================================== *)

(* Seat 1 Hp. The born closure l2_dv_hp (sl2_anchor_carrier.v:128-134) *)
(* stands; the M4 channel face piu_zz_cd_channel_hp (cd_clearing.v:    *)
(* 495-501) relays it verbatim at the M4 carrier (sl12_dval_pi xpi,    *)
(* the xpi bracket sl2_anchor_carrier.v:256) - one exact line in the   *)
(* M5 twin.                                                            *)
Definition seat1_hp_v2 : seat_state := born_closed_m4_anchored.

(* Seat 2 Htri. The born mirror planb4_l4_htri_mirror (fourslots:104-  *)
(* 114, itself relaying the born sl12_dval_pi_htri sl2:137) stands;    *)
(* the M4 channel bridge piu_zz_cd_dval_htri (cd_clearing.v:506-514)   *)
(* is the same relay at the M4 carrier - the (1 <= q)%nat versus       *)
(* piu_mu_NleT 1 q premise gap is one destruct.                        *)
Definition seat2_htri_v2 : seat_state := born_closed_m4_anchored.

(* Seat 3 Hcoef. The slot planb4_l4_hcoef_slot (fourslots:52-56) is    *)
(* pinned at piu_zz_ec_sigma = 12 (e_carrier.v:56) and stays vm-red    *)
(* at n = 1 at the canonical pinning (uncond_close.v:86-89).  M4       *)
(* supplies the integer-typing half only: piu_zz_bcoef_is_Z            *)
(* (bcoef_zz.v:935-952, sigT integer witness for every n >= 1) plus    *)
(* the n = 0 double pin (:959-968: b_0 = 1/4 pinned positively and     *)
(* excluded from Z, fallback banned).  The growth-band body            *)
(* (forall n, |A n|,|B n| <= 2^(sigma*n)) is uncast: GAP-[M5]-[2];     *)
(* the 14.2 bit/n reading stays reading-level and enters no proof.     *)
(* Pinning red line: the 18-band supply does not discharge a 12-slot   *)
(* (upward_only_band, sigma18_unified_pin.v:127-132) - direct          *)
(* insertion is banned.                                                *)
Definition seat3_hcoef_v2 : seat_state := open_m4_partial.

(* Seat 4 Hesc. The slot planb4_l4_hesc_slot (fourslots:60-68).  M4    *)
(* casts nothing for it.  Component faces exist in the tree (escape    *)
(* witnesses planb1:176-272 and the E3 exponent chain planb1:285-389;  *)
(* the b_nonzero transferer kernel_face:648-668 carries an             *)
(* A_{n,0} nonzero premise that is itself open), but the assembly is   *)
(* uncast: GAP-[M5]-[3].                                               *)
Definition seat4_hesc_v2 : seat_state := open_explicit.

(* Seat 5 Hcage. The slot planb4_l4_hcage_slot (fourslots:72-75) is    *)
(* vm-red at the canonical pinning, n = 1 (uncond_close.v:94-97, four  *)
(* orders over).  The M5 channel is the cage-free zerotouch            *)
(* five-premise face planb_b_mubound_zerotouch (planb1:427-448): the   *)
(* cage premise is bypassed wholesale, so this seat is declared        *)
(* vacant by design - the explicit premise is kept, no supply claimed. *)
Definition seat5_hcage_v2 : seat_state := vacant_by_design.

(* Seat 6 Hexit. The slot planb4_l4_hexit_slot (fourslots:80-84, the   *)
(* forall a b K-existence exit face) is open: GAP-[M3C]-[2], with the  *)
(* forall-n shape conditioned on GAP-[M4]-[2] - the blimb identity is  *)
(* the single explicit premise of piu_zz_cd_D_main_attack              *)
(* (cd_clearing.v:420-437), and its three-point anchors (:127-134) are *)
(* machine pins at n = 0,1,2 only, declared reading-level at :378-390. *)
(* The anchor half is READY: piu_zz_cd_D (:96), the unconditional      *)
(* Dsol recursion face (:364-376), the xpi bracket (sl2:256).  The     *)
(* first debt is the ties closed form GAP-[M4]-[3]: piu_zz_cd_ties     *)
(* (cd_clearing.v:479-485) is parameterized, and without a closed      *)
(* clearing form the pair (A, B) has no Z instance - every             *)
(* A,B-parameterized slot face then has no fillable object.            *)
Definition seat6_hexit_v2 : seat_state := open_m4_partial.

Definition sixseat_ledger_v2 : list seat_state :=
  [seat1_hp_v2; seat2_htri_v2; seat3_hcoef_v2; seat4_hesc_v2;
   seat5_hcage_v2; seat6_hexit_v2].

(* the per-seat declarations are pinned against drift by the pointwise *)
(* census: v2 is exactly the declared state vector.                    *)
Theorem seat_pins_v2 :
  seat_ledger_eqb sixseat_ledger_v2
    [born_closed_m4_anchored; born_closed_m4_anchored;
     open_m4_partial; open_explicit; vacant_by_design;
     open_m4_partial] = true.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(* Section 4. The upgrade census: what changed and what did not.      *)
(* ================================================================== *)

(* HONESTY HEADLINE. The upgrade adds zero born closures: the M5       *)
(* channel twin is uncast (GAP-[M5]-[1]), so no new Theorem over the   *)
(* six-seat interface exists.  The two born closures of v1 carry       *)
(* unchanged into v2 (seats 1-2), now with M4 channel anchors riding   *)
(* beside them.                                                        *)
Theorem v2_born_stands_count :
  seat_count born_closed sixseat_ledger_v2
    + seat_count born_closed_m4_anchored sixseat_ledger_v2 = 2%nat.
Proof. reflexivity. Qed.

(* the M4 supply layer touches exactly four seats: two born seats      *)
(* gain channel anchors (1-2) and two open seats gain partial anchors  *)
(* (3: integer typing; 6: exit anchor face).                           *)
Theorem v2_m4_touched_count :
  seat_count born_closed_m4_anchored sixseat_ledger_v2
    + seat_count open_m4_partial sixseat_ledger_v2 = 4%nat.
Proof. reflexivity. Qed.

(* one seat stays fully open-explicit (seat 4 Hesc) and one is         *)
(* vacant by design (seat 5 Hcage).                                    *)
Theorem v2_open_explicit_count :
  seat_count open_explicit sixseat_ledger_v2 = 1%nat.
Proof. reflexivity. Qed.

Theorem v2_vacant_count :
  seat_count vacant_by_design sixseat_ledger_v2 = 1%nat.
Proof. reflexivity. Qed.

(* the upgrade is a genuine state change, not a relabeling: the two    *)
(* ledgers differ pointwise from seat 1 on.                            *)
Theorem v2_differs_v1 :
  seat_ledger_eqb sixseat_ledger_v1 sixseat_ledger_v2 = false.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(* Section 5. The sigma pin census: three records, one value pin.      *)
(* ================================================================== *)

(* Three exponent records coexist in the tree and only one is the      *)
(* value pin: the slot pin 12 (piu_zz_ec_sigma, e_carrier.v:56) is     *)
(* the fourslots consumption shape; the template 17 (the               *)
(* planb1_hcoef17 and planb1_hesc17 literals, planb1:404-408/:413-420/ *)
(* :437) is the zerotouch consumption text awaiting the one-edit       *)
(* re-pin GAP-[M2C]-[3]; 18 (planb_b_sigma, planb1:48/:58) is the      *)
(* unified single declaration (sigma18_unified_pin.v:52-64).           *)
Definition decl_sigma_slot12 : nat := 12%nat.
Definition decl_sigma_template17 : nat := 17%nat.
Definition decl_sigma_unified : nat := 18%nat.

Theorem decl_sigma_unified_pin : decl_sigma_unified = 18%nat.
Proof. reflexivity. Qed.

(* the template-to-unified move is a single step (17 + 1 = 18), the    *)
(* one-edit shape declared at sigma18_unified_pin.v:112-115.           *)
Theorem decl_sigma_single_step :
  decl_sigma_template17 + 1%nat = decl_sigma_unified.
Proof. reflexivity. Qed.

(* band direction shell (band arithmetic only, after the honest shell  *)
(* declaration sigma18_unified_pin.v:134-139): a 12-slot demand is     *)
(* stronger than an 18-band supply, so 18-band supply discharges no    *)
(* 12-slot - the downward bridge is banned (sl3_d1_sigma_lift.v:       *)
(* 103-105).                                                           *)
Theorem decl_band_upward_shell :
  (Z.pow 2 12 <=? Z.pow 2 18)%Z = true.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(* Section 6. The open-obligation register: GAP-[M5]-[n] explicit,    *)
(*            inherited keys carried without aliasing.                *)
(* ================================================================== *)

Inductive gap_key : Set :=
  | GAP_M5_1                       (* M5 channel twin uncast               *)
  | GAP_M5_2                       (* growth band forall-n: seat 3 body    *)
  | GAP_M5_3                       (* escape assembly: seat 4              *)
  | GAP_M4_2                       (* blimb identity forall-n: seat 6 body *)
  | GAP_M4_3                       (* clearing closed form: the first debt *)
  | GAP_M4_6                       (* locator erratum debt                 *)
  | GAP_M4_7                       (* cd_clearing re-cert after the wedge  *)
  | GAP_M3C_8                      (* Hval forall-n                        *)
  | GAP_M3C_2                      (* L6 rebind + xpi <= pi Machin face    *)
  | GAP_M2C_3                      (* planb1 17 to planb_b_sigma one-edit  *)
  | GAP_N0_GATE.                   (* n = 0 single-value gate decision     *)

Definition gap_code (k : gap_key) : nat :=
  match k with
  | GAP_M5_1 => 1%nat
  | GAP_M5_2 => 2%nat
  | GAP_M5_3 => 3%nat
  | GAP_M4_2 => 4%nat
  | GAP_M4_3 => 5%nat
  | GAP_M4_6 => 6%nat
  | GAP_M4_7 => 7%nat
  | GAP_M3C_8 => 8%nat
  | GAP_M3C_2 => 9%nat
  | GAP_M2C_3 => 10%nat
  | GAP_N0_GATE => 11%nat
  end.

Definition open_gap_register : list gap_key :=
  [GAP_M5_1; GAP_M5_2; GAP_M5_3; GAP_M4_2; GAP_M4_3; GAP_M4_6;
   GAP_M4_7; GAP_M3C_8; GAP_M3C_2; GAP_M2C_3; GAP_N0_GATE].

Definition gap_registered (k : gap_key) : bool :=
  existsb (fun k' => Nat.eqb (gap_code k') (gap_code k))
    open_gap_register.

Theorem register_size : length open_gap_register = 11%nat.
Proof. reflexivity. Qed.

(* the three new M5 keys are registered explicitly.                    *)
Theorem m5_keys_registered :
  andb (gap_registered GAP_M5_1)
    (andb (gap_registered GAP_M5_2) (gap_registered GAP_M5_3)) = true.
Proof. vm_compute. reflexivity. Qed.

(* the first debt and the body-conditioning key are registered.        *)
Theorem body_keys_registered :
  andb (gap_registered GAP_M4_3) (gap_registered GAP_M4_2) = true.
Proof. vm_compute. reflexivity. Qed.

(* the inherited keys ride without new aliases.                        *)
Theorem inherited_keys_registered :
  andb (gap_registered GAP_M4_7)
    (andb (gap_registered GAP_M4_6)
      (andb (gap_registered GAP_M3C_8)
        (andb (gap_registered GAP_M3C_2)
          (andb (gap_registered GAP_M2C_3)
            (gap_registered GAP_N0_GATE))))) = true.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================== *)
(* Section 7. Assumption audit (per-statement, tail).                 *)
(* ================================================================== *)

Print Assumptions v1_born_count.
Print Assumptions v1_open_count.
Print Assumptions seat_pins_v2.
Print Assumptions v2_born_stands_count.
Print Assumptions v2_m4_touched_count.
Print Assumptions v2_open_explicit_count.
Print Assumptions v2_vacant_count.
Print Assumptions v2_differs_v1.
Print Assumptions decl_sigma_unified_pin.
Print Assumptions decl_sigma_single_step.
Print Assumptions decl_band_upward_shell.
Print Assumptions register_size.
Print Assumptions m5_keys_registered.
Print Assumptions body_keys_registered.
Print Assumptions inherited_keys_registered.

(* ================================================================== *)
(* Section 8. UNRUN declaration.  This piece casts no twin, certifies  *)
(*            no supply face, and runs no battery of its own: the     *)
(*            single-lane compile above is its whole machine record.   *)
(*            The M5 twin (GAP-M5-1), the growth band (GAP-M5-2), the  *)
(*            escape assembly (GAP-M5-3), the blimb identity forall-n  *)
(*            (GAP-M4-2), the clearing closed form (GAP-M4-3), the     *)
(*            cd_clearing re-certification (GAP-M4-7) and the one-edit *)
(*            re-pin (GAP-M2C-3) all stay open at declaration date.    *)
(* ================================================================== *)
