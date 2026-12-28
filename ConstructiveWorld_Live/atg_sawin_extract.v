(* Mission. atg_sawin_extract module: Separate Extraction driver listing the
   rank-counting witness symbols of atg_sawin_lemma (pi-norm development,
   batch SETCI-RSI-W2-001).
   Dependencies. Rocq standard library (ZArith, List, Extraction);
   local: atg_sawin_lemma, which defines every extracted symbol.
   References. pi-norm development, batch SETCI-RSI-W2-001.
   Constructivity. this file adds no statements: admission-free and
   postulate-free; it only lists symbols of atg_sawin_lemma for Separate Extraction.
   Build. coqc (Rocq 9.3.0) -Q ConstructiveWorld_Live "" <this file>. *)

(* ==================================================================== *)
(* Title  : ATG-1 extraction value gate driver                           *)
(* Status : Separate Extraction of rank-counting witness symbols         *)
(* Layer  : computational core only: integer sign, factorial,            *)
(*          submatrix construction, determinant chain, rank              *)
(*          decision by tuple enumeration, diagonal and                  *)
(*          nonzero-diagonal counts, matrix product,                     *)
(*          congruence and rectangularity predicates, and                *)
(*          power counts; the Prop-level claims (Smith normal            *)
(*          form existence over F_q[T]) are stated in                    *)
(*          atg_sawin_lemma and are not restated in this file            *)
(* Source : every extracted symbol is defined in atg_sawin_lemma.v       *)
(* Scope  : witness symbols: det chain, submatrix, has_rank tuples,      *)
(*          diag/nz_diag_count, congr_check, rect_check, vpow_count      *)
(* ==================================================================== *)

Require Import ZArith List.
From Stdlib Require Import Extraction.
Require Import atg_sawin_lemma.

Separate Extraction zsign fact remove_nth row_at val_at row_len
  pick_cols pick_rows submatrix det_aux det tuples has_rank
  diag nz_diag_count mat_mul congr_check rect_check vpow_count.
