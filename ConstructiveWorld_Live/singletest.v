(* Mission. singletest: W3 cleaned certification unit; statements are proven by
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
Definition p_bbp (j : Z) : Z := 960 * (j * j) + 1208 * j + 376.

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

Example cls_len_5 : length (cls41 5) = 1%nat.
Proof. rewrite (cls_singleton 5 ltac:(lia) ltac:(lia)). reflexivity. Qed.

Example cls_len_0 : length (cls41 0) = 1%nat.
Proof. rewrite (cls_singleton 0 ltac:(lia) ltac:(lia)). reflexivity. Qed.

Example f0_test : forallb (fun n => negb (Z.eqb (Z.modulo (p_bbp n) 41) 0)) (cls41 42) = true.
Proof. rewrite (cls_singleton 42 ltac:(lia) ltac:(lia)). vm_compute. reflexivity. Qed.
