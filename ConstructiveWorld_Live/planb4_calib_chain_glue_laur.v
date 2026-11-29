(* ===================================================================== *)
(*  planb4_calib_chain_glue_laur.v - split composition law for the         *)
(*  Laurent power-series readout stepper, on the zzId Set-level carrier.   *)
(*                                                                         *)
(*  Mission.  The (k1+k2)-step readout of the Laurent long-division       *)
(*            stepper planb4_g1_laur_go splits into the k1-step prefix    *)
(*            followed by the k2-step readout taken from the k1-step      *)
(*            remainder state; pb4cwin_rem iterates the one-step tail     *)
(*            update planb4_g1_laur_sub and carries the state.            *)
(*                                                                         *)
(*  Dependencies.  zzm1_gauss (zzId carrier, constructor zzIdR);          *)
(*            planb4_g1_laur_extract (planb4_g1_laur_go,                  *)
(*            planb4_g1_laur_sub); stdlib QArith, Qcanon, ZArith, List,   *)
(*            Arith.PeanoNat.                                             *)
(*                                                                         *)
(*  References.  planb4_g1_laur_extract.v:73-81 stepper; :55-68 update.   *)
(*                                                                         *)
(*  Constructivity.  Statement faces are Set-borne: pb4cwin_rem returns   *)
(*            list Q and the lemma concludes on the zzId carrier; no      *)
(*            predicate positions occur.  Proof: one induction on k1      *)
(*            whose step transports the carrier premise under list      *)
(*            cons by the single-constructor match, a pure Set proof      *)
(*            term with no Prop component.  Definitions and lemma close   *)
(*            with Defined (Set-valued, extractable); no Qed used, so     *)
(*            no Qed exemption to declare.  Axiom-free; Print             *)
(*            Assumptions reports Closed.                                 *)
(*                                                                         *)
(*  Build.  coqc -native-compiler no -q -Q <module tree root> ""          *)
(*            planb4_calib_chain_glue_laur.v (Rocq 9.3.0).                *)
(* ===================================================================== *)

From Stdlib Require Import QArith.QArith QArith.Qcanon ZArith.ZArith List.
From Stdlib Require Import Arith.PeanoNat.
Import ListNotations.
Require Import zzm1_gauss.
Require Import planb4_g1_laur_extract.

Open Scope Q_scope.

(* Remainder state after k steps of the Laurent stepper: the quotient
   coefficient is recomputed from the current state head at every step,
   exactly as in planb4_g1_laur_go. *)
Fixpoint pb4cwin_rem (den : list Q) (d0 : Q) (k : nat) (rem : list Q)
  : list Q :=
  match k with
  | O => rem
  | S k' =>
      pb4cwin_rem den d0 k'
        (planb4_g1_laur_sub (Qred (hd 0%Q rem / d0)) (tl rem) (tl den))
  end.

(* Split composition: the readout over k1 + k2 steps is the k1 prefix
   followed by the k2 readout from the k1 remainder state. *)
Lemma pb4cwin_laur_go_split :
  forall (k1 k2 : nat) (den : list Q) (d0 : Q) (rem : list Q),
    zzId (planb4_g1_laur_go den d0 (k1 + k2)%nat rem)
         (planb4_g1_laur_go den d0 k1 rem
          ++ planb4_g1_laur_go den d0 k2
               (pb4cwin_rem den d0 k1 rem)).
Proof.
  induction k1 as [| k1 IH]; intros k2 den d0 rem;
    cbn [Nat.add planb4_g1_laur_go app pb4cwin_rem].
  - apply zzIdR.
  - exact (match IH k2 den d0
              (planb4_g1_laur_sub (Qred (hd 0%Q rem / d0)) (tl rem) (tl den))
           in zzId _ y'
           return zzId
                    (Qred (hd 0%Q rem / d0) ::
                     planb4_g1_laur_go den d0 (k1 + k2)%nat
                       (planb4_g1_laur_sub (Qred (hd 0%Q rem / d0)) (tl rem)
                        (tl den)))
                    (Qred (hd 0%Q rem / d0) :: y')
           with
           | zzIdR => zzIdR
           end).
Defined.

Print Assumptions pb4cwin_laur_go_split.
