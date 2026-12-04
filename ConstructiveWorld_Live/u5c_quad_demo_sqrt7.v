(* Module   : u5c_quad_demo_sqrt7
   Mission. One-application demonstration of the uniform quadratic escape
            theorem quadratic_uniform_escape at d = 7: with the boolean
            non-square certificate u5c_nonsq7 (Z.sqrt 7 = 2, 4 <> 7) the
            escape statement is inherited whole; the new content is the
            certificate plus a certified numeric table at the window index
            n0 = 3 (x_7(3) = 977/368, e_7(3) = 6561/270848, c = 1/36,
            sample points q = 3, 2).
   Dependencies. S01_BaseRing (Id/id_refl); S02_CauchyComplete (QltT,
            QleT', QeqT, Qseq, cauchy, real_lt, real_const); S03_QExp
            (real_metric); UpReqIrrationalCriterion (lic_seq_cauchy);
            u5c_quad_uniform_escape (quadratic_uniform_escape,
            u5c_quad_nonsq/x/e/K/margin_closed); Stdlib QArith, ZArith,
            Arith, Bool, Extraction; all require-only.
   References. u5c_quad_uniform_escape.v quadratic_uniform_escape (S7);
            NsepBudgetVerify.v (header and audit-tail form).
   Constructivity. All conclusion faces are Set-carried (Id / sigT / And /
            QltT / QleT' / QeqT), axiom-free; u5c_nonsq7 is id_refl up to
            conversion; every numeric pin is an Id-true fact over Qle_bool /
            Qlt_bool / Qeq_bool / exact Q arithmetic, closed by conversion.
            The margin core's Prop nat premise is consumed inline (proj1
            (Nat.succ_le_mono 0 2) (Nat.le_0_l 2)); no top-level statement
            is a Prop.  No Qed: every face is a transparent Definition.
   Build. rocq c -native-compiler no -q -Q <Set Live root> ""
            u5c_quad_demo_sqrt7.v (workdir = this file's directory). *)

Require Import S01_BaseRing S02_CauchyComplete S03_QExp
  UpReqIrrationalCriterion u5c_quad_uniform_escape.
From Stdlib Require Import QArith.QArith QArith.Qabs ZArith.ZArith
  Arith.Arith Bool.Bool Extraction.

(* S1. Non-square certificate for d = 7, closed by id_refl up to conversion
   (Z.sqrt 7 computes to 2 and Z.eqb 4 7 to false). *)
Definition u5c_nonsq7 : u5c_quad_nonsq 7%positive := id_refl.

(* S2. The one-application escape statement for sqrt 7, inherited whole from
   the uniform theorem: for every rational q there is a positive rational c
   with 0 < c strictly below |sqrt(7) - q|. *)
Definition u5c_demo7_escape : forall q : Q,
  sigT (fun c : Q => And (QltT 0 c)
    (real_lt (real_const c)
       (real_metric (existT (fun u : Qseq => cauchy u)
          (u5c_quad_x 7%positive)
          (lic_seq_cauchy (u5c_quad_x 7%positive) (u5c_quad_e 7%positive)
             (u5c_quad_tail 7%positive u5c_nonsq7)
             (u5c_quad_vanish 7%positive u5c_nonsq7)))
          (real_const q))))
  := quadratic_uniform_escape 7%positive u5c_nonsq7.

(* S3. Certified numeric table at the feasible window index n0 = 3.
   The uniform window index for d = 7, b = 1 is 52 (infeasible for exact
   rational evaluation); the margin core u5c_quad_margin_closed holds at
   every n0 >= 1 once the error-bound premise QleT' (e 7 n0) (1/(K_7 b^2))
   is supplied.  At n0 = 3 the error bound holds by pure conversion:
   e_7(3) = 6561/270848 <= 1/36 since 6561 * 36 = 236196 <= 270848, with
   K_7 = 4*7 + 8 = 36. *)

Definition u5c_demo7_b1 : positive := 1%positive.

(* Error-bound premise at the sample index, discharged by conversion. *)
Definition u5c_demo7_e3_cbound :
  QleT' (u5c_quad_e 7%positive 3)
        ((1 # (u5c_quad_K 7%positive * (u5c_demo7_b1 * u5c_demo7_b1)))%Q)
  := id_refl.

(* Sample point q = 3 = 3/1 (branch 3): the certified margin 2c + e_7(3)
   lies below |x_7(3) - 3|.  The nat premise of the margin core is supplied
   inline as a proof-internal term; the conclusion face stays Set-carried. *)
Definition u5c_demo7_q3_cert :
  QleT' (((1 # (u5c_quad_K 7%positive * (u5c_demo7_b1 * u5c_demo7_b1)))%Q
          + (1 # (u5c_quad_K 7%positive * (u5c_demo7_b1 * u5c_demo7_b1)))%Q
          + u5c_quad_e 7%positive 3)%Q)
        (Qabs (((3 # 1)%Q - u5c_quad_x 7%positive 3)%Q))
  := u5c_quad_margin_closed 7%positive u5c_nonsq7 3%Z u5c_demo7_b1 3
       (proj1 (Nat.succ_le_mono 0 2) (Nat.le_0_l 2)) u5c_demo7_e3_cbound.

(* Sample point q = 2 = 2/1 (branch 2): the same margin below
   |x_7(3) - 2|. *)
Definition u5c_demo7_q2_cert :
  QleT' (((1 # (u5c_quad_K 7%positive * (u5c_demo7_b1 * u5c_demo7_b1)))%Q
          + (1 # (u5c_quad_K 7%positive * (u5c_demo7_b1 * u5c_demo7_b1)))%Q
          + u5c_quad_e 7%positive 3)%Q)
        (Qabs (((2 # 1)%Q - u5c_quad_x 7%positive 3)%Q))
  := u5c_quad_margin_closed 7%positive u5c_nonsq7 2%Z u5c_demo7_b1 3
       (proj1 (Nat.succ_le_mono 0 2) (Nat.le_0_l 2)) u5c_demo7_e3_cbound.

(* S4. Exact value pins at the sample index (QeqT boolean-equality face,
   closed by conversion of the rational recurrences). *)
Definition u5c_demo7_x3_value : QeqT (u5c_quad_x 7%positive 3)
                                     (977 # 368)%Q
  := id_refl.

Definition u5c_demo7_e3_value : QeqT (u5c_quad_e 7%positive 3)
                                     (6561 # 270848)%Q
  := id_refl.

(* q = 3: certified margin 1/18 + e_7(3) = 388946/4875264 = 0.0797... is
   strictly below |x_7(3) - 3| = 127/368 = 0.3451...
   (true |sqrt 7 - 3| = 0.3542...). *)
Definition u5c_demo7_q3_margin :
  QltT ((1 # 18)%Q + u5c_quad_e 7%positive 3)%Q
       (Qabs (((3 # 1)%Q - u5c_quad_x 7%positive 3)%Q))
  := id_refl.

(* q = 2: the same certified margin strictly below
   |x_7(3) - 2| = 241/368 = 0.6548... (true |sqrt 7 - 2| = 0.6457...). *)
Definition u5c_demo7_q2_margin :
  QltT ((1 # 18)%Q + u5c_quad_e 7%positive 3)%Q
       (Qabs (((2 # 1)%Q - u5c_quad_x 7%positive 3)%Q))
  := id_refl.

(* Branch tags.  q = 3 sits in branch 3 (q^2 = 9 > 7 and q <= (7+1)/2 = 4);
   q = 2 sits in branch 2 (0 < q and q^2 = 4 < 7). *)
Definition u5c_demo7_q3_branch3 :
  Id (andb (Qlt_bool (7 # 1)%Q (((3 # 1)%Q * (3 # 1)%Q)%Q))
           (Qle_bool ((3 # 1)%Q) (((7 + 1) # 2)%Q))) true
  := id_refl.

Definition u5c_demo7_q2_branch2 :
  Id (andb (Qlt_bool 0%Q (2 # 1)%Q)
           (Qlt_bool (((2 # 1)%Q * (2 # 1)%Q)%Q) (7 # 1)%Q)) true
  := id_refl.

(* Extraction face: the demo constants as a standalone OCaml unit. *)
Separate Extraction u5c_demo7_escape u5c_nonsq7 u5c_demo7_e3_cbound
  u5c_demo7_q3_cert u5c_demo7_q2_cert u5c_demo7_x3_value
  u5c_demo7_e3_value u5c_demo7_q3_margin u5c_demo7_q2_margin
  u5c_demo7_q3_branch3 u5c_demo7_q2_branch2.

(* Assumption audit: one line per named face. *)
Print Assumptions u5c_nonsq7.
Print Assumptions u5c_demo7_escape.
Print Assumptions u5c_demo7_b1.
Print Assumptions u5c_demo7_e3_cbound.
Print Assumptions u5c_demo7_q3_cert.
Print Assumptions u5c_demo7_q2_cert.
Print Assumptions u5c_demo7_x3_value.
Print Assumptions u5c_demo7_e3_value.
Print Assumptions u5c_demo7_q3_margin.
Print Assumptions u5c_demo7_q2_margin.
Print Assumptions u5c_demo7_q3_branch3.
Print Assumptions u5c_demo7_q2_branch2.
