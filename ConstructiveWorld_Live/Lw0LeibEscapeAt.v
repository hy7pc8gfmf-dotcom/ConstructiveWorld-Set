(* ========================================================================= *)
(* Module   : Lw0LeibEscapeAt                                               *)
(* Mission. Landing face for the inner-branch companion three of the pi     *)
(*            Leibniz separation block: for every rational point a/b with   *)
(*            b nonzero, an explicit escape index n >= 1 whose uniform      *)
(*            window distance lw0m_e n is strictly below the point distance *)
(*            |a/b - lw0m_xL n|. The witness is assembled by confluence of   *)
(*            the positive distance c from the unconditional Q kernel       *)
(*            (leibsep_q_kernel) with the vanishing window lw0m_vanish_pi   *)
(*            sampled at eps := c/8 and index N1 := max N (max N0 1); the    *)
(*            point-distance symmetry is one Qabs step.                     *)
(* Dependencies. S01_BaseRing (And/NatLe/NatLe_lift), S02_CauchyComplete    *)
(*            (QltT/QltT_to_Qlt/Qlt_to_QltT), LW0MLicBridge (lw0m_e/        *)
(*            lw0m_xL/lw0m_vanish_pi), Local.LW0LeibSeparation              *)
(*            (leibsep_q_kernel); Stdlib QArith/Qabs/ZArith/Arith/Bool/     *)
(*            Lia/Lqa/Extraction.                                           *)
(* References. UpReqIrrationalCriterion.v :234 (lic_escape_window, the      *)
(*            window-shape interface); the family Set form of the escape    *)
(*            guard (NatLe-carried index guard instead of the nat-le Prop   *)
(*            slot of the source face); LW0LeibWindow.v (QeqT/QltT bridge   *)
(*            family).                                                      *)
(* Constructivity. Statement face fully Set-carried: sigT over nat, And the *)
(*            Set A-times-B form, the index guard NatLe 1 n (the Set        *)
(*            boolean-identity face of S01), order faces QltT; zero axioms, *)
(*            zero admits; in-proof Qlt/ring/lra use is scaffolding and     *)
(*            every exit crosses Qlt_to_QltT back to the Set face; the      *)
(*            theorem closes Defined since it carries the witness data.     *)
(* Build. python3 -I r237_fastcheck.py Lw0LeibEscapeAt.v against the Set    *)
(*            Live tree (single shot, deps seeded).                         *)
(* ========================================================================= *)
From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith.
From Stdlib Require Import Arith.Arith Bool.Bool Lia.
From Stdlib Require Import Lqa.
From Stdlib Require Import Extraction.
Require Import S01_BaseRing.
Require Import S02_CauchyComplete.
Require Import LW0MLicBridge.
Require Import Local.LW0LeibSeparation.

Lemma leibsep_escape_window_at :
  forall a b : Q,
    QltT 0 (Qabs b) ->
    sigT (fun n : nat => And (NatLe 1 n)
            (QltT (lw0m_e n) (Qabs ((a / b - lw0m_xL n)%Q)))).
Proof.
  intros a b Hb.
  destruct (leibsep_q_kernel (a / b)%Q) as [c [Hc0 [N HN]]].
  pose proof (QltT_to_Qlt _ _ Hc0) as Hc0'.
  assert (Hc8 : QltT 0 (c * (1 # 8))%Q) by (apply Qlt_to_QltT; lra).
  destruct (lw0m_vanish_pi (c * (1 # 8))%Q Hc8) as [N0 HN0].
  set (N1 := Nat.max N (Nat.max N0 1)).
  assert (HN01 : NatLe 1 N1).
  { apply NatLe_lift. apply (Nat.le_trans 1 (Nat.max N0 1) N1).
    - apply Nat.le_max_r.
    - apply Nat.le_max_r. }
  assert (HN0N1 : QltT (lw0m_e N1) (c * (1 # 8))%Q).
  { apply (HN0 N1). apply (Nat.max_lub_l N0 1). apply Nat.le_max_r. }
  pose proof (QltT_to_Qlt _ _ HN0N1) as HN0N1'.
  pose proof (QltT_to_Qlt _ _
    (HN N1 (NatLe_lift _ _ (Nat.le_max_l N (Nat.max N0 1))))) as HkN1.
  exists N1.
  split.
  - exact HN01.
  - assert (Hs1 : (a / b - lw0m_xL N1)%Q == (-(lw0m_xL N1 - a / b)%Q)) by ring.
    assert (Hsym : Qabs ((a / b - lw0m_xL N1)%Q)
                   == Qabs ((lw0m_xL N1 - a / b)%Q)).
    { rewrite Hs1. apply Qabs_opp. }
    apply Qlt_to_QltT. rewrite Hsym. lra.
Defined.

(* Assumption audit: the single theorem face of this piece. *)
Print Assumptions leibsep_escape_window_at.

Separate Extraction leibsep_escape_window_at.
