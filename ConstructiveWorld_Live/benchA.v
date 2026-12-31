(* Mission. benchA: W3 cleaned certification unit; statements are proven by
   constructive tactics (vm_compute / reflexivity) with Qed closure.
 Dependencies. Bool, Lia, List, ZArith.
 Constructivity. No classical axioms; PA closure verified by coqchk (Axioms: none).
 Build. coqc 9.3.0 (vo magic 60bc), single-root sandbox topo compile.
 References. W3 cleaned package [batch]; receipts in cert.json / VERDICT-W3-[batch].md. *)
From Stdlib Require Import ZArith Lia.
From Stdlib Require Import List Bool.
Open Scope Z_scope.
Import ListNotations.
Fixpoint zseq (lo : Z) (cnt : nat) : list Z :=
  match cnt with
  | O => nil
  | S c' => lo :: zseq (lo + 1) c'
  end.
Definition batt : list Z := zseq 1 1681.
Definition cls41 (r : Z) : list Z :=
  filter (fun n => Z.eqb (Z.modulo n 1681) r) batt.
Definition mbr (r : Z) : Z := if r =? 0 then 1681 else r.

Lemma cls_singleton : forall r : Z, 0 <= r -> r < 1681 -> cls41 r = mbr r :: nil.
Proof.
  intros r Hr0 Hr1.
  destruct (Z.eq_dec r 0) as [Er0 | Er0].
  - subst r.
    assert (Hmv : mbr 0 = 1681) by (unfold mbr; cbn; reflexivity).
    rewrite Hmv. unfold cls41, batt.
    assert (Hmod0 : Z.modulo 1681 1681 = 0) by reflexivity.
    (* class 0: the only battery member with residue 0 is 1681 itself *)
    assert (Hgen : forall cnt : nat, forall lo : Z,
      1 <= lo -> lo + Z.of_nat cnt <= 1682 ->
      filter (fun n => Z.eqb (Z.modulo n 1681) 0) (zseq lo cnt)
      = (if andb (Z.leb lo 1681) (Z.ltb 1681 (lo + Z.of_nat cnt))
         then 1681 :: nil else nil)).
    { induction cnt as [| c IH]; intros lo Hlo1 Hlo2.
      - cbn [zseq filter Z.of_nat].
        destruct (andb (Z.leb lo 1681) (Z.ltb 1681 (lo + 0))) eqn:E.
        + apply andb_true_iff in E. destruct E as [E1 E2].
          apply Z.leb_le in E1. apply Z.ltb_lt in E2. exfalso. lia.
        + reflexivity.
      - assert (Eos : Z.of_nat (S c) = Z.of_nat c + 1) by (cbn; lia).
        rewrite Eos.
        cbn [zseq filter].
        destruct (Z.eq_dec lo 1681) as [Elo | NElo].
        + subst lo.
          assert (Hb : (Z.modulo 1681 1681 =? 0) = true)
            by reflexivity.
          rewrite Hb.
          assert (Hrhs : andb (Z.leb 1681 1681) (Z.ltb 1681 (1681 + (Z.of_nat c + 1))) = true).
          { apply andb_true_iff. split; [apply Z.leb_refl | apply Z.ltb_lt; lia]. }
          rewrite Hrhs.
          rewrite (IH (1681 + 1) ltac:(lia) ltac:(lia)).
          assert (Htail : andb (Z.leb (1681 + 1) 1681) (Z.ltb 1681 (1681 + 1 + Z.of_nat c)) = false).
          { apply andb_false_iff. left. apply Z.leb_gt. lia. }
          rewrite Htail. reflexivity.
        + assert (Hb : (Z.modulo lo 1681 =? 0) = false).
          { destruct (Z.eq_dec (Z.modulo lo 1681) 0) as [Hm | Hm].
            - exfalso.
              assert (Hlo1681 : lo = 1681).
              { destruct (Z.eq_dec lo 1681) as [E | E].
                - exact E.
                - rewrite (Z.mod_small lo 1681) in Hm by lia. lia. }
              exact (NElo Hlo1681).
            - apply Z.eqb_neq. exact Hm. }
          rewrite Hb.
          rewrite (IH (lo + 1) ltac:(lia) ltac:(lia)).
          assert (Hle : (Z.leb lo 1681) = (Z.leb (lo + 1) 1681)).
          { destruct (Z.leb lo 1681) eqn:E1.
            - symmetry. apply Z.leb_le. apply Z.leb_le in E1. lia.
            - symmetry. apply Z.leb_gt. apply Z.leb_gt in E1. lia. }
          assert (Hlt : (Z.ltb 1681 (lo + (Z.of_nat c + 1)))
                        = (Z.ltb 1681 (lo + 1 + Z.of_nat c))).
          { replace (lo + (Z.of_nat c + 1)) with (lo + 1 + Z.of_nat c) by lia. reflexivity. }
          rewrite Hle, Hlt. reflexivity. }
    specialize (Hgen 1681%nat 1 ltac:(lia) ltac:(lia)).
    rewrite Hgen.
    assert (Hcond : andb (Z.leb 1 1681) (Z.ltb 1681 (1 + Z.of_nat 1681)) = true).
    { apply andb_true_iff. split; [apply Z.leb_le; lia | apply Z.ltb_lt; lia]. }
    rewrite Hcond. reflexivity.
  - assert (Hmv : mbr r = r) by (unfold mbr; rewrite (proj2 (Z.eqb_neq r 0) Er0); reflexivity).
    rewrite Hmv. unfold cls41, batt.
    assert (Hmodr : Z.modulo r 1681 = r) by (apply Z.mod_small; lia).
    assert (Hgen : forall cnt : nat, forall lo : Z,
      1 <= lo -> lo + Z.of_nat cnt <= 1682 ->
      filter (fun n => Z.eqb (Z.modulo n 1681) r) (zseq lo cnt)
      = (if andb (Z.leb lo r) (Z.ltb r (lo + Z.of_nat cnt))
         then r :: nil else nil)).
    { induction cnt as [| c IH]; intros lo Hlo1 Hlo2.
      - cbn [zseq filter Z.of_nat].
        destruct (andb (Z.leb lo r) (Z.ltb r (lo + 0))) eqn:E.
        + apply andb_true_iff in E. destruct E as [E1 E2].
          apply Z.leb_le in E1. apply Z.ltb_lt in E2. exfalso. lia.
        + reflexivity.
      - assert (Eos : Z.of_nat (S c) = Z.of_nat c + 1) by (cbn; lia).
        rewrite Eos.
        cbn [zseq filter].
        destruct (Z.eq_dec lo r) as [Elo | NElo].
        + subst lo.
          assert (Hb : (Z.modulo r 1681 =? r) = true)
            by (rewrite Hmodr; apply Z.eqb_refl).
          rewrite Hb.
          assert (Hrhs : andb (Z.leb r r) (Z.ltb r (r + (Z.of_nat c + 1))) = true).
          { apply andb_true_iff. split; [apply Z.leb_le; lia | apply Z.ltb_lt; lia]. }
          rewrite Hrhs.
          rewrite (IH (r + 1) ltac:(lia) ltac:(lia)).
          assert (Htail : andb (Z.leb (r + 1) r) (Z.ltb r (r + 1 + Z.of_nat c)) = false).
          { apply andb_false_iff. left. apply Z.leb_gt. lia. }
          rewrite Htail. reflexivity.
        + assert (Hinj : Z.modulo lo 1681 = r -> lo = r).
          { intro Hm.
            destruct (Z.eq_dec lo 1681) as [E1681 | NE1681].
            - rewrite E1681 in Hm. rewrite Z.mod_same in Hm by lia. lia.
            - rewrite (Z.mod_small lo 1681) in Hm by lia. exact Hm. }
          assert (Hb : (Z.modulo lo 1681 =? r) = false).
          { destruct (Z.eq_dec (Z.modulo lo 1681) r) as [Hm | Hm].
            - exfalso. apply NElo. apply Hinj. exact Hm.
            - apply Z.eqb_neq. exact Hm. }
          rewrite Hb.
          rewrite (IH (lo + 1) ltac:(lia) ltac:(lia)).
          assert (Hle : (Z.leb lo r) = (Z.leb (lo + 1) r)).
          { destruct (Z.leb lo r) eqn:E1.
            - symmetry. apply Z.leb_le. apply Z.leb_le in E1. lia.
            - symmetry. apply Z.leb_gt. apply Z.leb_gt in E1. lia. }
          assert (Hlt : (Z.ltb r (lo + (Z.of_nat c + 1)))
                        = (Z.ltb r (lo + 1 + Z.of_nat c))).
          { replace (lo + (Z.of_nat c + 1)) with (lo + 1 + Z.of_nat c) by lia. reflexivity. }
          rewrite Hle, Hlt. reflexivity. }
    specialize (Hgen 1681%nat 1 ltac:(lia) ltac:(lia)).
    rewrite Hgen.
    assert (Hcond : andb (Z.leb 1 r) (Z.ltb r (1 + Z.of_nat 1681)) = true).
    { apply andb_true_iff. split; [apply Z.leb_le; lia | apply Z.ltb_lt; lia]. }
    rewrite Hcond. reflexivity.
Qed.

Example cls_len_0 : length (cls41 0) = 1%nat.
Proof. rewrite (cls_singleton 0 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_0.
Example cls_len_1 : length (cls41 1) = 1%nat.
Proof. rewrite (cls_singleton 1 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_1.
Example cls_len_2 : length (cls41 2) = 1%nat.
Proof. rewrite (cls_singleton 2 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_2.
Example cls_len_3 : length (cls41 3) = 1%nat.
Proof. rewrite (cls_singleton 3 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_3.
Example cls_len_4 : length (cls41 4) = 1%nat.
Proof. rewrite (cls_singleton 4 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_4.
Example cls_len_5 : length (cls41 5) = 1%nat.
Proof. rewrite (cls_singleton 5 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_5.
Example cls_len_6 : length (cls41 6) = 1%nat.
Proof. rewrite (cls_singleton 6 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_6.
Example cls_len_7 : length (cls41 7) = 1%nat.
Proof. rewrite (cls_singleton 7 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_7.
Example cls_len_8 : length (cls41 8) = 1%nat.
Proof. rewrite (cls_singleton 8 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_8.
Example cls_len_9 : length (cls41 9) = 1%nat.
Proof. rewrite (cls_singleton 9 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_9.
Example cls_len_10 : length (cls41 10) = 1%nat.
Proof. rewrite (cls_singleton 10 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_10.
Example cls_len_11 : length (cls41 11) = 1%nat.
Proof. rewrite (cls_singleton 11 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_11.
Example cls_len_12 : length (cls41 12) = 1%nat.
Proof. rewrite (cls_singleton 12 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_12.
Example cls_len_13 : length (cls41 13) = 1%nat.
Proof. rewrite (cls_singleton 13 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_13.
Example cls_len_14 : length (cls41 14) = 1%nat.
Proof. rewrite (cls_singleton 14 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_14.
Example cls_len_15 : length (cls41 15) = 1%nat.
Proof. rewrite (cls_singleton 15 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_15.
Example cls_len_16 : length (cls41 16) = 1%nat.
Proof. rewrite (cls_singleton 16 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_16.
Example cls_len_17 : length (cls41 17) = 1%nat.
Proof. rewrite (cls_singleton 17 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_17.
Example cls_len_18 : length (cls41 18) = 1%nat.
Proof. rewrite (cls_singleton 18 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_18.
Example cls_len_19 : length (cls41 19) = 1%nat.
Proof. rewrite (cls_singleton 19 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_19.
Example cls_len_20 : length (cls41 20) = 1%nat.
Proof. rewrite (cls_singleton 20 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_20.
Example cls_len_21 : length (cls41 21) = 1%nat.
Proof. rewrite (cls_singleton 21 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_21.
Example cls_len_22 : length (cls41 22) = 1%nat.
Proof. rewrite (cls_singleton 22 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_22.
Example cls_len_23 : length (cls41 23) = 1%nat.
Proof. rewrite (cls_singleton 23 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_23.
Example cls_len_24 : length (cls41 24) = 1%nat.
Proof. rewrite (cls_singleton 24 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_24.
Example cls_len_25 : length (cls41 25) = 1%nat.
Proof. rewrite (cls_singleton 25 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_25.
Example cls_len_26 : length (cls41 26) = 1%nat.
Proof. rewrite (cls_singleton 26 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_26.
Example cls_len_27 : length (cls41 27) = 1%nat.
Proof. rewrite (cls_singleton 27 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_27.
Example cls_len_28 : length (cls41 28) = 1%nat.
Proof. rewrite (cls_singleton 28 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_28.
Example cls_len_29 : length (cls41 29) = 1%nat.
Proof. rewrite (cls_singleton 29 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_29.
Example cls_len_30 : length (cls41 30) = 1%nat.
Proof. rewrite (cls_singleton 30 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_30.
Example cls_len_31 : length (cls41 31) = 1%nat.
Proof. rewrite (cls_singleton 31 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_31.
Example cls_len_32 : length (cls41 32) = 1%nat.
Proof. rewrite (cls_singleton 32 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_32.
Example cls_len_33 : length (cls41 33) = 1%nat.
Proof. rewrite (cls_singleton 33 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_33.
Example cls_len_34 : length (cls41 34) = 1%nat.
Proof. rewrite (cls_singleton 34 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_34.
Example cls_len_35 : length (cls41 35) = 1%nat.
Proof. rewrite (cls_singleton 35 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_35.
Example cls_len_36 : length (cls41 36) = 1%nat.
Proof. rewrite (cls_singleton 36 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_36.
Example cls_len_37 : length (cls41 37) = 1%nat.
Proof. rewrite (cls_singleton 37 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_37.
Example cls_len_38 : length (cls41 38) = 1%nat.
Proof. rewrite (cls_singleton 38 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_38.
Example cls_len_39 : length (cls41 39) = 1%nat.
Proof. rewrite (cls_singleton 39 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_39.
Example cls_len_40 : length (cls41 40) = 1%nat.
Proof. rewrite (cls_singleton 40 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_40.
Example cls_len_41 : length (cls41 41) = 1%nat.
Proof. rewrite (cls_singleton 41 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_41.
Example cls_len_42 : length (cls41 42) = 1%nat.
Proof. rewrite (cls_singleton 42 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_42.
Example cls_len_43 : length (cls41 43) = 1%nat.
Proof. rewrite (cls_singleton 43 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_43.
Example cls_len_44 : length (cls41 44) = 1%nat.
Proof. rewrite (cls_singleton 44 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_44.
Example cls_len_45 : length (cls41 45) = 1%nat.
Proof. rewrite (cls_singleton 45 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_45.
Example cls_len_46 : length (cls41 46) = 1%nat.
Proof. rewrite (cls_singleton 46 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_46.
Example cls_len_47 : length (cls41 47) = 1%nat.
Proof. rewrite (cls_singleton 47 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_47.
Example cls_len_48 : length (cls41 48) = 1%nat.
Proof. rewrite (cls_singleton 48 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_48.
Example cls_len_49 : length (cls41 49) = 1%nat.
Proof. rewrite (cls_singleton 49 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_49.
Example cls_len_50 : length (cls41 50) = 1%nat.
Proof. rewrite (cls_singleton 50 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_50.
Example cls_len_51 : length (cls41 51) = 1%nat.
Proof. rewrite (cls_singleton 51 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_51.
Example cls_len_52 : length (cls41 52) = 1%nat.
Proof. rewrite (cls_singleton 52 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_52.
Example cls_len_53 : length (cls41 53) = 1%nat.
Proof. rewrite (cls_singleton 53 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_53.
Example cls_len_54 : length (cls41 54) = 1%nat.
Proof. rewrite (cls_singleton 54 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_54.
Example cls_len_55 : length (cls41 55) = 1%nat.
Proof. rewrite (cls_singleton 55 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_55.
Example cls_len_56 : length (cls41 56) = 1%nat.
Proof. rewrite (cls_singleton 56 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_56.
Example cls_len_57 : length (cls41 57) = 1%nat.
Proof. rewrite (cls_singleton 57 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_57.
Example cls_len_58 : length (cls41 58) = 1%nat.
Proof. rewrite (cls_singleton 58 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_58.
Example cls_len_59 : length (cls41 59) = 1%nat.
Proof. rewrite (cls_singleton 59 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_59.
Example cls_len_60 : length (cls41 60) = 1%nat.
Proof. rewrite (cls_singleton 60 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_60.
Example cls_len_61 : length (cls41 61) = 1%nat.
Proof. rewrite (cls_singleton 61 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_61.
Example cls_len_62 : length (cls41 62) = 1%nat.
Proof. rewrite (cls_singleton 62 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_62.
Example cls_len_63 : length (cls41 63) = 1%nat.
Proof. rewrite (cls_singleton 63 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_63.
Example cls_len_64 : length (cls41 64) = 1%nat.
Proof. rewrite (cls_singleton 64 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_64.
Example cls_len_65 : length (cls41 65) = 1%nat.
Proof. rewrite (cls_singleton 65 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_65.
Example cls_len_66 : length (cls41 66) = 1%nat.
Proof. rewrite (cls_singleton 66 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_66.
Example cls_len_67 : length (cls41 67) = 1%nat.
Proof. rewrite (cls_singleton 67 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_67.
Example cls_len_68 : length (cls41 68) = 1%nat.
Proof. rewrite (cls_singleton 68 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_68.
Example cls_len_69 : length (cls41 69) = 1%nat.
Proof. rewrite (cls_singleton 69 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_69.
Example cls_len_70 : length (cls41 70) = 1%nat.
Proof. rewrite (cls_singleton 70 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_70.
Example cls_len_71 : length (cls41 71) = 1%nat.
Proof. rewrite (cls_singleton 71 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_71.
Example cls_len_72 : length (cls41 72) = 1%nat.
Proof. rewrite (cls_singleton 72 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_72.
Example cls_len_73 : length (cls41 73) = 1%nat.
Proof. rewrite (cls_singleton 73 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_73.
Example cls_len_74 : length (cls41 74) = 1%nat.
Proof. rewrite (cls_singleton 74 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_74.
Example cls_len_75 : length (cls41 75) = 1%nat.
Proof. rewrite (cls_singleton 75 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_75.
Example cls_len_76 : length (cls41 76) = 1%nat.
Proof. rewrite (cls_singleton 76 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_76.
Example cls_len_77 : length (cls41 77) = 1%nat.
Proof. rewrite (cls_singleton 77 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_77.
Example cls_len_78 : length (cls41 78) = 1%nat.
Proof. rewrite (cls_singleton 78 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_78.
Example cls_len_79 : length (cls41 79) = 1%nat.
Proof. rewrite (cls_singleton 79 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_79.
Example cls_len_80 : length (cls41 80) = 1%nat.
Proof. rewrite (cls_singleton 80 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_80.
Example cls_len_81 : length (cls41 81) = 1%nat.
Proof. rewrite (cls_singleton 81 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_81.
Example cls_len_82 : length (cls41 82) = 1%nat.
Proof. rewrite (cls_singleton 82 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_82.
Example cls_len_83 : length (cls41 83) = 1%nat.
Proof. rewrite (cls_singleton 83 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_83.
Example cls_len_84 : length (cls41 84) = 1%nat.
Proof. rewrite (cls_singleton 84 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_84.
Example cls_len_85 : length (cls41 85) = 1%nat.
Proof. rewrite (cls_singleton 85 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_85.
Example cls_len_86 : length (cls41 86) = 1%nat.
Proof. rewrite (cls_singleton 86 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_86.
Example cls_len_87 : length (cls41 87) = 1%nat.
Proof. rewrite (cls_singleton 87 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_87.
Example cls_len_88 : length (cls41 88) = 1%nat.
Proof. rewrite (cls_singleton 88 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_88.
Example cls_len_89 : length (cls41 89) = 1%nat.
Proof. rewrite (cls_singleton 89 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_89.
Example cls_len_90 : length (cls41 90) = 1%nat.
Proof. rewrite (cls_singleton 90 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_90.
Example cls_len_91 : length (cls41 91) = 1%nat.
Proof. rewrite (cls_singleton 91 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_91.
Example cls_len_92 : length (cls41 92) = 1%nat.
Proof. rewrite (cls_singleton 92 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_92.
Example cls_len_93 : length (cls41 93) = 1%nat.
Proof. rewrite (cls_singleton 93 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_93.
Example cls_len_94 : length (cls41 94) = 1%nat.
Proof. rewrite (cls_singleton 94 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_94.
Example cls_len_95 : length (cls41 95) = 1%nat.
Proof. rewrite (cls_singleton 95 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_95.
Example cls_len_96 : length (cls41 96) = 1%nat.
Proof. rewrite (cls_singleton 96 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_96.
Example cls_len_97 : length (cls41 97) = 1%nat.
Proof. rewrite (cls_singleton 97 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_97.
Example cls_len_98 : length (cls41 98) = 1%nat.
Proof. rewrite (cls_singleton 98 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_98.
Example cls_len_99 : length (cls41 99) = 1%nat.
Proof. rewrite (cls_singleton 99 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_99.
Example cls_len_100 : length (cls41 100) = 1%nat.
Proof. rewrite (cls_singleton 100 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_100.
Example cls_len_101 : length (cls41 101) = 1%nat.
Proof. rewrite (cls_singleton 101 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_101.
Example cls_len_102 : length (cls41 102) = 1%nat.
Proof. rewrite (cls_singleton 102 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_102.
Example cls_len_103 : length (cls41 103) = 1%nat.
Proof. rewrite (cls_singleton 103 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_103.
Example cls_len_104 : length (cls41 104) = 1%nat.
Proof. rewrite (cls_singleton 104 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_104.
Example cls_len_105 : length (cls41 105) = 1%nat.
Proof. rewrite (cls_singleton 105 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_105.
Example cls_len_106 : length (cls41 106) = 1%nat.
Proof. rewrite (cls_singleton 106 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_106.
Example cls_len_107 : length (cls41 107) = 1%nat.
Proof. rewrite (cls_singleton 107 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_107.
Example cls_len_108 : length (cls41 108) = 1%nat.
Proof. rewrite (cls_singleton 108 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_108.
Example cls_len_109 : length (cls41 109) = 1%nat.
Proof. rewrite (cls_singleton 109 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_109.
Example cls_len_110 : length (cls41 110) = 1%nat.
Proof. rewrite (cls_singleton 110 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_110.
Example cls_len_111 : length (cls41 111) = 1%nat.
Proof. rewrite (cls_singleton 111 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_111.
Example cls_len_112 : length (cls41 112) = 1%nat.
Proof. rewrite (cls_singleton 112 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_112.
Example cls_len_113 : length (cls41 113) = 1%nat.
Proof. rewrite (cls_singleton 113 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_113.
Example cls_len_114 : length (cls41 114) = 1%nat.
Proof. rewrite (cls_singleton 114 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_114.
Example cls_len_115 : length (cls41 115) = 1%nat.
Proof. rewrite (cls_singleton 115 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_115.
Example cls_len_116 : length (cls41 116) = 1%nat.
Proof. rewrite (cls_singleton 116 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_116.
Example cls_len_117 : length (cls41 117) = 1%nat.
Proof. rewrite (cls_singleton 117 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_117.
Example cls_len_118 : length (cls41 118) = 1%nat.
Proof. rewrite (cls_singleton 118 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_118.
Example cls_len_119 : length (cls41 119) = 1%nat.
Proof. rewrite (cls_singleton 119 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_119.
Example cls_len_120 : length (cls41 120) = 1%nat.
Proof. rewrite (cls_singleton 120 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_120.
Example cls_len_121 : length (cls41 121) = 1%nat.
Proof. rewrite (cls_singleton 121 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_121.
Example cls_len_122 : length (cls41 122) = 1%nat.
Proof. rewrite (cls_singleton 122 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_122.
Example cls_len_123 : length (cls41 123) = 1%nat.
Proof. rewrite (cls_singleton 123 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_123.
Example cls_len_124 : length (cls41 124) = 1%nat.
Proof. rewrite (cls_singleton 124 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_124.
Example cls_len_125 : length (cls41 125) = 1%nat.
Proof. rewrite (cls_singleton 125 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_125.
Example cls_len_126 : length (cls41 126) = 1%nat.
Proof. rewrite (cls_singleton 126 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_126.
Example cls_len_127 : length (cls41 127) = 1%nat.
Proof. rewrite (cls_singleton 127 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_127.
Example cls_len_128 : length (cls41 128) = 1%nat.
Proof. rewrite (cls_singleton 128 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_128.
Example cls_len_129 : length (cls41 129) = 1%nat.
Proof. rewrite (cls_singleton 129 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_129.
Example cls_len_130 : length (cls41 130) = 1%nat.
Proof. rewrite (cls_singleton 130 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_130.
Example cls_len_131 : length (cls41 131) = 1%nat.
Proof. rewrite (cls_singleton 131 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_131.
Example cls_len_132 : length (cls41 132) = 1%nat.
Proof. rewrite (cls_singleton 132 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_132.
Example cls_len_133 : length (cls41 133) = 1%nat.
Proof. rewrite (cls_singleton 133 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_133.
Example cls_len_134 : length (cls41 134) = 1%nat.
Proof. rewrite (cls_singleton 134 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_134.
Example cls_len_135 : length (cls41 135) = 1%nat.
Proof. rewrite (cls_singleton 135 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_135.
Example cls_len_136 : length (cls41 136) = 1%nat.
Proof. rewrite (cls_singleton 136 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_136.
Example cls_len_137 : length (cls41 137) = 1%nat.
Proof. rewrite (cls_singleton 137 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_137.
Example cls_len_138 : length (cls41 138) = 1%nat.
Proof. rewrite (cls_singleton 138 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_138.
Example cls_len_139 : length (cls41 139) = 1%nat.
Proof. rewrite (cls_singleton 139 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_139.
Example cls_len_140 : length (cls41 140) = 1%nat.
Proof. rewrite (cls_singleton 140 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_140.
Example cls_len_141 : length (cls41 141) = 1%nat.
Proof. rewrite (cls_singleton 141 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_141.
Example cls_len_142 : length (cls41 142) = 1%nat.
Proof. rewrite (cls_singleton 142 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_142.
Example cls_len_143 : length (cls41 143) = 1%nat.
Proof. rewrite (cls_singleton 143 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_143.
Example cls_len_144 : length (cls41 144) = 1%nat.
Proof. rewrite (cls_singleton 144 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_144.
Example cls_len_145 : length (cls41 145) = 1%nat.
Proof. rewrite (cls_singleton 145 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_145.
Example cls_len_146 : length (cls41 146) = 1%nat.
Proof. rewrite (cls_singleton 146 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_146.
Example cls_len_147 : length (cls41 147) = 1%nat.
Proof. rewrite (cls_singleton 147 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_147.
Example cls_len_148 : length (cls41 148) = 1%nat.
Proof. rewrite (cls_singleton 148 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_148.
Example cls_len_149 : length (cls41 149) = 1%nat.
Proof. rewrite (cls_singleton 149 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_149.
Example cls_len_150 : length (cls41 150) = 1%nat.
Proof. rewrite (cls_singleton 150 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_150.
Example cls_len_151 : length (cls41 151) = 1%nat.
Proof. rewrite (cls_singleton 151 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_151.
Example cls_len_152 : length (cls41 152) = 1%nat.
Proof. rewrite (cls_singleton 152 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_152.
Example cls_len_153 : length (cls41 153) = 1%nat.
Proof. rewrite (cls_singleton 153 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_153.
Example cls_len_154 : length (cls41 154) = 1%nat.
Proof. rewrite (cls_singleton 154 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_154.
Example cls_len_155 : length (cls41 155) = 1%nat.
Proof. rewrite (cls_singleton 155 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_155.
Example cls_len_156 : length (cls41 156) = 1%nat.
Proof. rewrite (cls_singleton 156 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_156.
Example cls_len_157 : length (cls41 157) = 1%nat.
Proof. rewrite (cls_singleton 157 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_157.
Example cls_len_158 : length (cls41 158) = 1%nat.
Proof. rewrite (cls_singleton 158 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_158.
Example cls_len_159 : length (cls41 159) = 1%nat.
Proof. rewrite (cls_singleton 159 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_159.
Example cls_len_160 : length (cls41 160) = 1%nat.
Proof. rewrite (cls_singleton 160 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_160.
Example cls_len_161 : length (cls41 161) = 1%nat.
Proof. rewrite (cls_singleton 161 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_161.
Example cls_len_162 : length (cls41 162) = 1%nat.
Proof. rewrite (cls_singleton 162 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_162.
Example cls_len_163 : length (cls41 163) = 1%nat.
Proof. rewrite (cls_singleton 163 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_163.
Example cls_len_164 : length (cls41 164) = 1%nat.
Proof. rewrite (cls_singleton 164 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_164.
Example cls_len_165 : length (cls41 165) = 1%nat.
Proof. rewrite (cls_singleton 165 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_165.
Example cls_len_166 : length (cls41 166) = 1%nat.
Proof. rewrite (cls_singleton 166 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_166.
Example cls_len_167 : length (cls41 167) = 1%nat.
Proof. rewrite (cls_singleton 167 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_167.
Example cls_len_168 : length (cls41 168) = 1%nat.
Proof. rewrite (cls_singleton 168 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_168.
Example cls_len_169 : length (cls41 169) = 1%nat.
Proof. rewrite (cls_singleton 169 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_169.
Example cls_len_170 : length (cls41 170) = 1%nat.
Proof. rewrite (cls_singleton 170 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_170.
Example cls_len_171 : length (cls41 171) = 1%nat.
Proof. rewrite (cls_singleton 171 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_171.
Example cls_len_172 : length (cls41 172) = 1%nat.
Proof. rewrite (cls_singleton 172 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_172.
Example cls_len_173 : length (cls41 173) = 1%nat.
Proof. rewrite (cls_singleton 173 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_173.
Example cls_len_174 : length (cls41 174) = 1%nat.
Proof. rewrite (cls_singleton 174 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_174.
Example cls_len_175 : length (cls41 175) = 1%nat.
Proof. rewrite (cls_singleton 175 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_175.
Example cls_len_176 : length (cls41 176) = 1%nat.
Proof. rewrite (cls_singleton 176 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_176.
Example cls_len_177 : length (cls41 177) = 1%nat.
Proof. rewrite (cls_singleton 177 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_177.
Example cls_len_178 : length (cls41 178) = 1%nat.
Proof. rewrite (cls_singleton 178 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_178.
Example cls_len_179 : length (cls41 179) = 1%nat.
Proof. rewrite (cls_singleton 179 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_179.
Example cls_len_180 : length (cls41 180) = 1%nat.
Proof. rewrite (cls_singleton 180 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_180.
Example cls_len_181 : length (cls41 181) = 1%nat.
Proof. rewrite (cls_singleton 181 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_181.
Example cls_len_182 : length (cls41 182) = 1%nat.
Proof. rewrite (cls_singleton 182 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_182.
Example cls_len_183 : length (cls41 183) = 1%nat.
Proof. rewrite (cls_singleton 183 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_183.
Example cls_len_184 : length (cls41 184) = 1%nat.
Proof. rewrite (cls_singleton 184 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_184.
Example cls_len_185 : length (cls41 185) = 1%nat.
Proof. rewrite (cls_singleton 185 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_185.
Example cls_len_186 : length (cls41 186) = 1%nat.
Proof. rewrite (cls_singleton 186 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_186.
Example cls_len_187 : length (cls41 187) = 1%nat.
Proof. rewrite (cls_singleton 187 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_187.
Example cls_len_188 : length (cls41 188) = 1%nat.
Proof. rewrite (cls_singleton 188 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_188.
Example cls_len_189 : length (cls41 189) = 1%nat.
Proof. rewrite (cls_singleton 189 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_189.
Example cls_len_190 : length (cls41 190) = 1%nat.
Proof. rewrite (cls_singleton 190 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_190.
Example cls_len_191 : length (cls41 191) = 1%nat.
Proof. rewrite (cls_singleton 191 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_191.
Example cls_len_192 : length (cls41 192) = 1%nat.
Proof. rewrite (cls_singleton 192 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_192.
Example cls_len_193 : length (cls41 193) = 1%nat.
Proof. rewrite (cls_singleton 193 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_193.
Example cls_len_194 : length (cls41 194) = 1%nat.
Proof. rewrite (cls_singleton 194 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_194.
Example cls_len_195 : length (cls41 195) = 1%nat.
Proof. rewrite (cls_singleton 195 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_195.
Example cls_len_196 : length (cls41 196) = 1%nat.
Proof. rewrite (cls_singleton 196 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_196.
Example cls_len_197 : length (cls41 197) = 1%nat.
Proof. rewrite (cls_singleton 197 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_197.
Example cls_len_198 : length (cls41 198) = 1%nat.
Proof. rewrite (cls_singleton 198 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_198.
Example cls_len_199 : length (cls41 199) = 1%nat.
Proof. rewrite (cls_singleton 199 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_199.
Example cls_len_200 : length (cls41 200) = 1%nat.
Proof. rewrite (cls_singleton 200 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_200.
Example cls_len_201 : length (cls41 201) = 1%nat.
Proof. rewrite (cls_singleton 201 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_201.
Example cls_len_202 : length (cls41 202) = 1%nat.
Proof. rewrite (cls_singleton 202 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_202.
Example cls_len_203 : length (cls41 203) = 1%nat.
Proof. rewrite (cls_singleton 203 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_203.
Example cls_len_204 : length (cls41 204) = 1%nat.
Proof. rewrite (cls_singleton 204 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_204.
Example cls_len_205 : length (cls41 205) = 1%nat.
Proof. rewrite (cls_singleton 205 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_205.
Example cls_len_206 : length (cls41 206) = 1%nat.
Proof. rewrite (cls_singleton 206 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_206.
Example cls_len_207 : length (cls41 207) = 1%nat.
Proof. rewrite (cls_singleton 207 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_207.
Example cls_len_208 : length (cls41 208) = 1%nat.
Proof. rewrite (cls_singleton 208 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_208.
Example cls_len_209 : length (cls41 209) = 1%nat.
Proof. rewrite (cls_singleton 209 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_209.
Example cls_len_210 : length (cls41 210) = 1%nat.
Proof. rewrite (cls_singleton 210 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_210.
Example cls_len_211 : length (cls41 211) = 1%nat.
Proof. rewrite (cls_singleton 211 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_211.
Example cls_len_212 : length (cls41 212) = 1%nat.
Proof. rewrite (cls_singleton 212 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_212.
Example cls_len_213 : length (cls41 213) = 1%nat.
Proof. rewrite (cls_singleton 213 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_213.
Example cls_len_214 : length (cls41 214) = 1%nat.
Proof. rewrite (cls_singleton 214 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_214.
Example cls_len_215 : length (cls41 215) = 1%nat.
Proof. rewrite (cls_singleton 215 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_215.
Example cls_len_216 : length (cls41 216) = 1%nat.
Proof. rewrite (cls_singleton 216 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_216.
Example cls_len_217 : length (cls41 217) = 1%nat.
Proof. rewrite (cls_singleton 217 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_217.
Example cls_len_218 : length (cls41 218) = 1%nat.
Proof. rewrite (cls_singleton 218 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_218.
Example cls_len_219 : length (cls41 219) = 1%nat.
Proof. rewrite (cls_singleton 219 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_219.
Example cls_len_220 : length (cls41 220) = 1%nat.
Proof. rewrite (cls_singleton 220 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_220.
Example cls_len_221 : length (cls41 221) = 1%nat.
Proof. rewrite (cls_singleton 221 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_221.
Example cls_len_222 : length (cls41 222) = 1%nat.
Proof. rewrite (cls_singleton 222 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_222.
Example cls_len_223 : length (cls41 223) = 1%nat.
Proof. rewrite (cls_singleton 223 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_223.
Example cls_len_224 : length (cls41 224) = 1%nat.
Proof. rewrite (cls_singleton 224 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_224.
Example cls_len_225 : length (cls41 225) = 1%nat.
Proof. rewrite (cls_singleton 225 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_225.
Example cls_len_226 : length (cls41 226) = 1%nat.
Proof. rewrite (cls_singleton 226 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_226.
Example cls_len_227 : length (cls41 227) = 1%nat.
Proof. rewrite (cls_singleton 227 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_227.
Example cls_len_228 : length (cls41 228) = 1%nat.
Proof. rewrite (cls_singleton 228 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_228.
Example cls_len_229 : length (cls41 229) = 1%nat.
Proof. rewrite (cls_singleton 229 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_229.
Example cls_len_230 : length (cls41 230) = 1%nat.
Proof. rewrite (cls_singleton 230 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_230.
Example cls_len_231 : length (cls41 231) = 1%nat.
Proof. rewrite (cls_singleton 231 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_231.
Example cls_len_232 : length (cls41 232) = 1%nat.
Proof. rewrite (cls_singleton 232 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_232.
Example cls_len_233 : length (cls41 233) = 1%nat.
Proof. rewrite (cls_singleton 233 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_233.
Example cls_len_234 : length (cls41 234) = 1%nat.
Proof. rewrite (cls_singleton 234 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_234.
Example cls_len_235 : length (cls41 235) = 1%nat.
Proof. rewrite (cls_singleton 235 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_235.
Example cls_len_236 : length (cls41 236) = 1%nat.
Proof. rewrite (cls_singleton 236 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_236.
Example cls_len_237 : length (cls41 237) = 1%nat.
Proof. rewrite (cls_singleton 237 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_237.
Example cls_len_238 : length (cls41 238) = 1%nat.
Proof. rewrite (cls_singleton 238 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_238.
Example cls_len_239 : length (cls41 239) = 1%nat.
Proof. rewrite (cls_singleton 239 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_239.
Example cls_len_240 : length (cls41 240) = 1%nat.
Proof. rewrite (cls_singleton 240 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_240.
Example cls_len_241 : length (cls41 241) = 1%nat.
Proof. rewrite (cls_singleton 241 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_241.
Example cls_len_242 : length (cls41 242) = 1%nat.
Proof. rewrite (cls_singleton 242 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_242.
Example cls_len_243 : length (cls41 243) = 1%nat.
Proof. rewrite (cls_singleton 243 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_243.
Example cls_len_244 : length (cls41 244) = 1%nat.
Proof. rewrite (cls_singleton 244 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_244.
Example cls_len_245 : length (cls41 245) = 1%nat.
Proof. rewrite (cls_singleton 245 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_245.
Example cls_len_246 : length (cls41 246) = 1%nat.
Proof. rewrite (cls_singleton 246 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_246.
Example cls_len_247 : length (cls41 247) = 1%nat.
Proof. rewrite (cls_singleton 247 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_247.
Example cls_len_248 : length (cls41 248) = 1%nat.
Proof. rewrite (cls_singleton 248 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_248.
Example cls_len_249 : length (cls41 249) = 1%nat.
Proof. rewrite (cls_singleton 249 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_249.
Example cls_len_250 : length (cls41 250) = 1%nat.
Proof. rewrite (cls_singleton 250 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_250.
Example cls_len_251 : length (cls41 251) = 1%nat.
Proof. rewrite (cls_singleton 251 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_251.
Example cls_len_252 : length (cls41 252) = 1%nat.
Proof. rewrite (cls_singleton 252 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_252.
Example cls_len_253 : length (cls41 253) = 1%nat.
Proof. rewrite (cls_singleton 253 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_253.
Example cls_len_254 : length (cls41 254) = 1%nat.
Proof. rewrite (cls_singleton 254 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_254.
Example cls_len_255 : length (cls41 255) = 1%nat.
Proof. rewrite (cls_singleton 255 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_255.
Example cls_len_256 : length (cls41 256) = 1%nat.
Proof. rewrite (cls_singleton 256 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_256.
Example cls_len_257 : length (cls41 257) = 1%nat.
Proof. rewrite (cls_singleton 257 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_257.
Example cls_len_258 : length (cls41 258) = 1%nat.
Proof. rewrite (cls_singleton 258 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_258.
Example cls_len_259 : length (cls41 259) = 1%nat.
Proof. rewrite (cls_singleton 259 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_259.
Example cls_len_260 : length (cls41 260) = 1%nat.
Proof. rewrite (cls_singleton 260 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_260.
Example cls_len_261 : length (cls41 261) = 1%nat.
Proof. rewrite (cls_singleton 261 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_261.
Example cls_len_262 : length (cls41 262) = 1%nat.
Proof. rewrite (cls_singleton 262 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_262.
Example cls_len_263 : length (cls41 263) = 1%nat.
Proof. rewrite (cls_singleton 263 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_263.
Example cls_len_264 : length (cls41 264) = 1%nat.
Proof. rewrite (cls_singleton 264 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_264.
Example cls_len_265 : length (cls41 265) = 1%nat.
Proof. rewrite (cls_singleton 265 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_265.
Example cls_len_266 : length (cls41 266) = 1%nat.
Proof. rewrite (cls_singleton 266 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_266.
Example cls_len_267 : length (cls41 267) = 1%nat.
Proof. rewrite (cls_singleton 267 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_267.
Example cls_len_268 : length (cls41 268) = 1%nat.
Proof. rewrite (cls_singleton 268 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_268.
Example cls_len_269 : length (cls41 269) = 1%nat.
Proof. rewrite (cls_singleton 269 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_269.
Example cls_len_270 : length (cls41 270) = 1%nat.
Proof. rewrite (cls_singleton 270 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_270.
Example cls_len_271 : length (cls41 271) = 1%nat.
Proof. rewrite (cls_singleton 271 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_271.
Example cls_len_272 : length (cls41 272) = 1%nat.
Proof. rewrite (cls_singleton 272 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_272.
Example cls_len_273 : length (cls41 273) = 1%nat.
Proof. rewrite (cls_singleton 273 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_273.
Example cls_len_274 : length (cls41 274) = 1%nat.
Proof. rewrite (cls_singleton 274 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_274.
Example cls_len_275 : length (cls41 275) = 1%nat.
Proof. rewrite (cls_singleton 275 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_275.
Example cls_len_276 : length (cls41 276) = 1%nat.
Proof. rewrite (cls_singleton 276 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_276.
Example cls_len_277 : length (cls41 277) = 1%nat.
Proof. rewrite (cls_singleton 277 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_277.
Example cls_len_278 : length (cls41 278) = 1%nat.
Proof. rewrite (cls_singleton 278 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_278.
Example cls_len_279 : length (cls41 279) = 1%nat.
Proof. rewrite (cls_singleton 279 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_279.
Example cls_len_280 : length (cls41 280) = 1%nat.
Proof. rewrite (cls_singleton 280 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_280.
Example cls_len_281 : length (cls41 281) = 1%nat.
Proof. rewrite (cls_singleton 281 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_281.
Example cls_len_282 : length (cls41 282) = 1%nat.
Proof. rewrite (cls_singleton 282 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_282.
Example cls_len_283 : length (cls41 283) = 1%nat.
Proof. rewrite (cls_singleton 283 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_283.
Example cls_len_284 : length (cls41 284) = 1%nat.
Proof. rewrite (cls_singleton 284 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_284.
Example cls_len_285 : length (cls41 285) = 1%nat.
Proof. rewrite (cls_singleton 285 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_285.
Example cls_len_286 : length (cls41 286) = 1%nat.
Proof. rewrite (cls_singleton 286 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_286.
Example cls_len_287 : length (cls41 287) = 1%nat.
Proof. rewrite (cls_singleton 287 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_287.
Example cls_len_288 : length (cls41 288) = 1%nat.
Proof. rewrite (cls_singleton 288 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_288.
Example cls_len_289 : length (cls41 289) = 1%nat.
Proof. rewrite (cls_singleton 289 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_289.
Example cls_len_290 : length (cls41 290) = 1%nat.
Proof. rewrite (cls_singleton 290 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_290.
Example cls_len_291 : length (cls41 291) = 1%nat.
Proof. rewrite (cls_singleton 291 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_291.
Example cls_len_292 : length (cls41 292) = 1%nat.
Proof. rewrite (cls_singleton 292 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_292.
Example cls_len_293 : length (cls41 293) = 1%nat.
Proof. rewrite (cls_singleton 293 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_293.
Example cls_len_294 : length (cls41 294) = 1%nat.
Proof. rewrite (cls_singleton 294 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_294.
Example cls_len_295 : length (cls41 295) = 1%nat.
Proof. rewrite (cls_singleton 295 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_295.
Example cls_len_296 : length (cls41 296) = 1%nat.
Proof. rewrite (cls_singleton 296 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_296.
Example cls_len_297 : length (cls41 297) = 1%nat.
Proof. rewrite (cls_singleton 297 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_297.
Example cls_len_298 : length (cls41 298) = 1%nat.
Proof. rewrite (cls_singleton 298 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_298.
Example cls_len_299 : length (cls41 299) = 1%nat.
Proof. rewrite (cls_singleton 299 ltac:(lia) ltac:(lia)). reflexivity. Qed.
Print Assumptions cls_len_299.
