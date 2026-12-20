(* ===================================================================== *)
(* Mission. outer-window band shard 2/4 (bands r in [256, 512)) of       *)
(*   WP-A2-2: every shard uses the A1 template's 32-bit                  *)
(*   squaring-certificate kit with FOUR single-vm_compute chunk verdicts *)
(*   and pure-logic transfers; the kit carries _q1-suffixed names so the *)
(*   four shards can be Required together collision-free.                *)
(* Data face. the 256-row triple table (r, N_r, t) with N_r =            *)
(*   floor(32768 * 2^(r/1024)) (exact integer-root regeneration;         *)
(*   N_r^1024 <= 2^(15360+r) holds by the floor criterion) and the exact *)
(*   rational t = (N_r - 32768) / (N_r + 32768); every row re-verified   *)
(*   in exact arithmetic against both conjuncts of outer_strip_row_ok,   *)
(*   the squaring certificate simulated true on all 256 rows.            *)
(* Statements. outer_row_okP_q1, outer_strips_tab_1_a/_b/_c/_d,          *)
(*   outer_strips_tab_1, the squaring-certificate kit (outer_div_bounds_ *)
(*   q1, outer_norm32_up/_dn_q1 + specs, outer_sq_up/_dn_q1 + specs,     *)
(*   outer_pow1024_check_q1 + _sound), outer_row_check_q1, the four      *)
(*   transfer lemmas, outer_strips_1_chunk_a_q/_b_q/_c_q/_d_q,           *)
(*   outer_row_ok_q1_000.._255, outer_Forall_app_q1,                     *)
(*   outer_strips_1_chunk_a/_b/_c/_d, outer_strips_1_check.              *)
(* Verdict protocol. exactly FOUR pure vm_compute; reflexivity kernel    *)
(*   verdicts over the cheap checker; no cast-check escape hatches       *)
(*   anywhere; no symbolic solver ever sees a 1024-exponent atom.        *)
(* Dependencies. cwb_wall_outer_strip_base + cwb_rs_induct (for rsi_QofZ *)
(*   / rsi_atanhQ_sum visibility) + Stdlib. No legacy bridge module.     *)
(* References. WP-A2-2; transplant template cwb_wall_hstep_strip.v.      *)
(* Constructivity. pure constructive Prop face; kernel-closed (Print     *)
(*   Assumptions clean).                                                 *)
(* Build. coqc 9.3.0 rc=0; header magic 436f7121 000160bc; mtime newer   *)
(*   than source.                                                        *)
(* ===================================================================== *)

From Stdlib Require Import Bool List PeanoNat Lia Lqa.
From Stdlib Require Import ZArith QArith.QArith.

Require Import cwb_rs_induct_close.
Require Import cwb_wall_outer_strip_base.

(* The row-passing face consumed downstream: the abstract predicate at   *)
(*   the row's own three projections. *)
Definition outer_row_okP_q1 (row : outer_row) : bool :=
  outer_strip_row_ok (outer_row_r row) (outer_row_Nr row) (outer_row_t row).

Definition outer_strips_tab_1_a : list outer_row :=
  MkOuterRow 256%Z 38967%Z (6199 # 71735)%Q ::
  MkOuterRow 257%Z 38994%Z (6226 # 71762)%Q ::
  MkOuterRow 258%Z 39020%Z (6252 # 71788)%Q ::
  MkOuterRow 259%Z 39047%Z (6279 # 71815)%Q ::
  MkOuterRow 260%Z 39073%Z (6305 # 71841)%Q ::
  MkOuterRow 261%Z 39100%Z (6332 # 71868)%Q ::
  MkOuterRow 262%Z 39126%Z (6358 # 71894)%Q ::
  MkOuterRow 263%Z 39153%Z (6385 # 71921)%Q ::
  MkOuterRow 264%Z 39179%Z (6411 # 71947)%Q ::
  MkOuterRow 265%Z 39206%Z (6438 # 71974)%Q ::
  MkOuterRow 266%Z 39232%Z (6464 # 72000)%Q ::
  MkOuterRow 267%Z 39259%Z (6491 # 72027)%Q ::
  MkOuterRow 268%Z 39285%Z (6517 # 72053)%Q ::
  MkOuterRow 269%Z 39312%Z (6544 # 72080)%Q ::
  MkOuterRow 270%Z 39338%Z (6570 # 72106)%Q ::
  MkOuterRow 271%Z 39365%Z (6597 # 72133)%Q ::
  MkOuterRow 272%Z 39392%Z (6624 # 72160)%Q ::
  MkOuterRow 273%Z 39418%Z (6650 # 72186)%Q ::
  MkOuterRow 274%Z 39445%Z (6677 # 72213)%Q ::
  MkOuterRow 275%Z 39472%Z (6704 # 72240)%Q ::
  MkOuterRow 276%Z 39499%Z (6731 # 72267)%Q ::
  MkOuterRow 277%Z 39525%Z (6757 # 72293)%Q ::
  MkOuterRow 278%Z 39552%Z (6784 # 72320)%Q ::
  MkOuterRow 279%Z 39579%Z (6811 # 72347)%Q ::
  MkOuterRow 280%Z 39606%Z (6838 # 72374)%Q ::
  MkOuterRow 281%Z 39632%Z (6864 # 72400)%Q ::
  MkOuterRow 282%Z 39659%Z (6891 # 72427)%Q ::
  MkOuterRow 283%Z 39686%Z (6918 # 72454)%Q ::
  MkOuterRow 284%Z 39713%Z (6945 # 72481)%Q ::
  MkOuterRow 285%Z 39740%Z (6972 # 72508)%Q ::
  MkOuterRow 286%Z 39767%Z (6999 # 72535)%Q ::
  MkOuterRow 287%Z 39794%Z (7026 # 72562)%Q ::
  MkOuterRow 288%Z 39821%Z (7053 # 72589)%Q ::
  MkOuterRow 289%Z 39848%Z (7080 # 72616)%Q ::
  MkOuterRow 290%Z 39875%Z (7107 # 72643)%Q ::
  MkOuterRow 291%Z 39902%Z (7134 # 72670)%Q ::
  MkOuterRow 292%Z 39929%Z (7161 # 72697)%Q ::
  MkOuterRow 293%Z 39956%Z (7188 # 72724)%Q ::
  MkOuterRow 294%Z 39983%Z (7215 # 72751)%Q ::
  MkOuterRow 295%Z 40010%Z (7242 # 72778)%Q ::
  MkOuterRow 296%Z 40037%Z (7269 # 72805)%Q ::
  MkOuterRow 297%Z 40064%Z (7296 # 72832)%Q ::
  MkOuterRow 298%Z 40091%Z (7323 # 72859)%Q ::
  MkOuterRow 299%Z 40118%Z (7350 # 72886)%Q ::
  MkOuterRow 300%Z 40146%Z (7378 # 72914)%Q ::
  MkOuterRow 301%Z 40173%Z (7405 # 72941)%Q ::
  MkOuterRow 302%Z 40200%Z (7432 # 72968)%Q ::
  MkOuterRow 303%Z 40227%Z (7459 # 72995)%Q ::
  MkOuterRow 304%Z 40254%Z (7486 # 73022)%Q ::
  MkOuterRow 305%Z 40282%Z (7514 # 73050)%Q ::
  MkOuterRow 306%Z 40309%Z (7541 # 73077)%Q ::
  MkOuterRow 307%Z 40336%Z (7568 # 73104)%Q ::
  MkOuterRow 308%Z 40363%Z (7595 # 73131)%Q ::
  MkOuterRow 309%Z 40391%Z (7623 # 73159)%Q ::
  MkOuterRow 310%Z 40418%Z (7650 # 73186)%Q ::
  MkOuterRow 311%Z 40446%Z (7678 # 73214)%Q ::
  MkOuterRow 312%Z 40473%Z (7705 # 73241)%Q ::
  MkOuterRow 313%Z 40500%Z (7732 # 73268)%Q ::
  MkOuterRow 314%Z 40528%Z (7760 # 73296)%Q ::
  MkOuterRow 315%Z 40555%Z (7787 # 73323)%Q ::
  MkOuterRow 316%Z 40583%Z (7815 # 73351)%Q ::
  MkOuterRow 317%Z 40610%Z (7842 # 73378)%Q ::
  MkOuterRow 318%Z 40638%Z (7870 # 73406)%Q ::
  MkOuterRow 319%Z 40665%Z (7897 # 73433)%Q ::
  nil.

Definition outer_strips_tab_1_b : list outer_row :=
  MkOuterRow 320%Z 40693%Z (7925 # 73461)%Q ::
  MkOuterRow 321%Z 40720%Z (7952 # 73488)%Q ::
  MkOuterRow 322%Z 40748%Z (7980 # 73516)%Q ::
  MkOuterRow 323%Z 40775%Z (8007 # 73543)%Q ::
  MkOuterRow 324%Z 40803%Z (8035 # 73571)%Q ::
  MkOuterRow 325%Z 40831%Z (8063 # 73599)%Q ::
  MkOuterRow 326%Z 40858%Z (8090 # 73626)%Q ::
  MkOuterRow 327%Z 40886%Z (8118 # 73654)%Q ::
  MkOuterRow 328%Z 40914%Z (8146 # 73682)%Q ::
  MkOuterRow 329%Z 40941%Z (8173 # 73709)%Q ::
  MkOuterRow 330%Z 40969%Z (8201 # 73737)%Q ::
  MkOuterRow 331%Z 40997%Z (8229 # 73765)%Q ::
  MkOuterRow 332%Z 41025%Z (8257 # 73793)%Q ::
  MkOuterRow 333%Z 41052%Z (8284 # 73820)%Q ::
  MkOuterRow 334%Z 41080%Z (8312 # 73848)%Q ::
  MkOuterRow 335%Z 41108%Z (8340 # 73876)%Q ::
  MkOuterRow 336%Z 41136%Z (8368 # 73904)%Q ::
  MkOuterRow 337%Z 41164%Z (8396 # 73932)%Q ::
  MkOuterRow 338%Z 41192%Z (8424 # 73960)%Q ::
  MkOuterRow 339%Z 41219%Z (8451 # 73987)%Q ::
  MkOuterRow 340%Z 41247%Z (8479 # 74015)%Q ::
  MkOuterRow 341%Z 41275%Z (8507 # 74043)%Q ::
  MkOuterRow 342%Z 41303%Z (8535 # 74071)%Q ::
  MkOuterRow 343%Z 41331%Z (8563 # 74099)%Q ::
  MkOuterRow 344%Z 41359%Z (8591 # 74127)%Q ::
  MkOuterRow 345%Z 41387%Z (8619 # 74155)%Q ::
  MkOuterRow 346%Z 41415%Z (8647 # 74183)%Q ::
  MkOuterRow 347%Z 41443%Z (8675 # 74211)%Q ::
  MkOuterRow 348%Z 41471%Z (8703 # 74239)%Q ::
  MkOuterRow 349%Z 41499%Z (8731 # 74267)%Q ::
  MkOuterRow 350%Z 41528%Z (8760 # 74296)%Q ::
  MkOuterRow 351%Z 41556%Z (8788 # 74324)%Q ::
  MkOuterRow 352%Z 41584%Z (8816 # 74352)%Q ::
  MkOuterRow 353%Z 41612%Z (8844 # 74380)%Q ::
  MkOuterRow 354%Z 41640%Z (8872 # 74408)%Q ::
  MkOuterRow 355%Z 41668%Z (8900 # 74436)%Q ::
  MkOuterRow 356%Z 41697%Z (8929 # 74465)%Q ::
  MkOuterRow 357%Z 41725%Z (8957 # 74493)%Q ::
  MkOuterRow 358%Z 41753%Z (8985 # 74521)%Q ::
  MkOuterRow 359%Z 41781%Z (9013 # 74549)%Q ::
  MkOuterRow 360%Z 41810%Z (9042 # 74578)%Q ::
  MkOuterRow 361%Z 41838%Z (9070 # 74606)%Q ::
  MkOuterRow 362%Z 41866%Z (9098 # 74634)%Q ::
  MkOuterRow 363%Z 41895%Z (9127 # 74663)%Q ::
  MkOuterRow 364%Z 41923%Z (9155 # 74691)%Q ::
  MkOuterRow 365%Z 41951%Z (9183 # 74719)%Q ::
  MkOuterRow 366%Z 41980%Z (9212 # 74748)%Q ::
  MkOuterRow 367%Z 42008%Z (9240 # 74776)%Q ::
  MkOuterRow 368%Z 42037%Z (9269 # 74805)%Q ::
  MkOuterRow 369%Z 42065%Z (9297 # 74833)%Q ::
  MkOuterRow 370%Z 42094%Z (9326 # 74862)%Q ::
  MkOuterRow 371%Z 42122%Z (9354 # 74890)%Q ::
  MkOuterRow 372%Z 42151%Z (9383 # 74919)%Q ::
  MkOuterRow 373%Z 42179%Z (9411 # 74947)%Q ::
  MkOuterRow 374%Z 42208%Z (9440 # 74976)%Q ::
  MkOuterRow 375%Z 42236%Z (9468 # 75004)%Q ::
  MkOuterRow 376%Z 42265%Z (9497 # 75033)%Q ::
  MkOuterRow 377%Z 42293%Z (9525 # 75061)%Q ::
  MkOuterRow 378%Z 42322%Z (9554 # 75090)%Q ::
  MkOuterRow 379%Z 42351%Z (9583 # 75119)%Q ::
  MkOuterRow 380%Z 42379%Z (9611 # 75147)%Q ::
  MkOuterRow 381%Z 42408%Z (9640 # 75176)%Q ::
  MkOuterRow 382%Z 42437%Z (9669 # 75205)%Q ::
  MkOuterRow 383%Z 42466%Z (9698 # 75234)%Q ::
  nil.

Definition outer_strips_tab_1_c : list outer_row :=
  MkOuterRow 384%Z 42494%Z (9726 # 75262)%Q ::
  MkOuterRow 385%Z 42523%Z (9755 # 75291)%Q ::
  MkOuterRow 386%Z 42552%Z (9784 # 75320)%Q ::
  MkOuterRow 387%Z 42581%Z (9813 # 75349)%Q ::
  MkOuterRow 388%Z 42610%Z (9842 # 75378)%Q ::
  MkOuterRow 389%Z 42638%Z (9870 # 75406)%Q ::
  MkOuterRow 390%Z 42667%Z (9899 # 75435)%Q ::
  MkOuterRow 391%Z 42696%Z (9928 # 75464)%Q ::
  MkOuterRow 392%Z 42725%Z (9957 # 75493)%Q ::
  MkOuterRow 393%Z 42754%Z (9986 # 75522)%Q ::
  MkOuterRow 394%Z 42783%Z (10015 # 75551)%Q ::
  MkOuterRow 395%Z 42812%Z (10044 # 75580)%Q ::
  MkOuterRow 396%Z 42841%Z (10073 # 75609)%Q ::
  MkOuterRow 397%Z 42870%Z (10102 # 75638)%Q ::
  MkOuterRow 398%Z 42899%Z (10131 # 75667)%Q ::
  MkOuterRow 399%Z 42928%Z (10160 # 75696)%Q ::
  MkOuterRow 400%Z 42957%Z (10189 # 75725)%Q ::
  MkOuterRow 401%Z 42986%Z (10218 # 75754)%Q ::
  MkOuterRow 402%Z 43015%Z (10247 # 75783)%Q ::
  MkOuterRow 403%Z 43044%Z (10276 # 75812)%Q ::
  MkOuterRow 404%Z 43074%Z (10306 # 75842)%Q ::
  MkOuterRow 405%Z 43103%Z (10335 # 75871)%Q ::
  MkOuterRow 406%Z 43132%Z (10364 # 75900)%Q ::
  MkOuterRow 407%Z 43161%Z (10393 # 75929)%Q ::
  MkOuterRow 408%Z 43190%Z (10422 # 75958)%Q ::
  MkOuterRow 409%Z 43220%Z (10452 # 75988)%Q ::
  MkOuterRow 410%Z 43249%Z (10481 # 76017)%Q ::
  MkOuterRow 411%Z 43278%Z (10510 # 76046)%Q ::
  MkOuterRow 412%Z 43307%Z (10539 # 76075)%Q ::
  MkOuterRow 413%Z 43337%Z (10569 # 76105)%Q ::
  MkOuterRow 414%Z 43366%Z (10598 # 76134)%Q ::
  MkOuterRow 415%Z 43395%Z (10627 # 76163)%Q ::
  MkOuterRow 416%Z 43425%Z (10657 # 76193)%Q ::
  MkOuterRow 417%Z 43454%Z (10686 # 76222)%Q ::
  MkOuterRow 418%Z 43484%Z (10716 # 76252)%Q ::
  MkOuterRow 419%Z 43513%Z (10745 # 76281)%Q ::
  MkOuterRow 420%Z 43543%Z (10775 # 76311)%Q ::
  MkOuterRow 421%Z 43572%Z (10804 # 76340)%Q ::
  MkOuterRow 422%Z 43602%Z (10834 # 76370)%Q ::
  MkOuterRow 423%Z 43631%Z (10863 # 76399)%Q ::
  MkOuterRow 424%Z 43661%Z (10893 # 76429)%Q ::
  MkOuterRow 425%Z 43690%Z (10922 # 76458)%Q ::
  MkOuterRow 426%Z 43720%Z (10952 # 76488)%Q ::
  MkOuterRow 427%Z 43749%Z (10981 # 76517)%Q ::
  MkOuterRow 428%Z 43779%Z (11011 # 76547)%Q ::
  MkOuterRow 429%Z 43809%Z (11041 # 76577)%Q ::
  MkOuterRow 430%Z 43838%Z (11070 # 76606)%Q ::
  MkOuterRow 431%Z 43868%Z (11100 # 76636)%Q ::
  MkOuterRow 432%Z 43898%Z (11130 # 76666)%Q ::
  MkOuterRow 433%Z 43927%Z (11159 # 76695)%Q ::
  MkOuterRow 434%Z 43957%Z (11189 # 76725)%Q ::
  MkOuterRow 435%Z 43987%Z (11219 # 76755)%Q ::
  MkOuterRow 436%Z 44017%Z (11249 # 76785)%Q ::
  MkOuterRow 437%Z 44047%Z (11279 # 76815)%Q ::
  MkOuterRow 438%Z 44076%Z (11308 # 76844)%Q ::
  MkOuterRow 439%Z 44106%Z (11338 # 76874)%Q ::
  MkOuterRow 440%Z 44136%Z (11368 # 76904)%Q ::
  MkOuterRow 441%Z 44166%Z (11398 # 76934)%Q ::
  MkOuterRow 442%Z 44196%Z (11428 # 76964)%Q ::
  MkOuterRow 443%Z 44226%Z (11458 # 76994)%Q ::
  MkOuterRow 444%Z 44256%Z (11488 # 77024)%Q ::
  MkOuterRow 445%Z 44286%Z (11518 # 77054)%Q ::
  MkOuterRow 446%Z 44316%Z (11548 # 77084)%Q ::
  MkOuterRow 447%Z 44346%Z (11578 # 77114)%Q ::
  nil.

Definition outer_strips_tab_1_d : list outer_row :=
  MkOuterRow 448%Z 44376%Z (11608 # 77144)%Q ::
  MkOuterRow 449%Z 44406%Z (11638 # 77174)%Q ::
  MkOuterRow 450%Z 44436%Z (11668 # 77204)%Q ::
  MkOuterRow 451%Z 44466%Z (11698 # 77234)%Q ::
  MkOuterRow 452%Z 44496%Z (11728 # 77264)%Q ::
  MkOuterRow 453%Z 44526%Z (11758 # 77294)%Q ::
  MkOuterRow 454%Z 44556%Z (11788 # 77324)%Q ::
  MkOuterRow 455%Z 44587%Z (11819 # 77355)%Q ::
  MkOuterRow 456%Z 44617%Z (11849 # 77385)%Q ::
  MkOuterRow 457%Z 44647%Z (11879 # 77415)%Q ::
  MkOuterRow 458%Z 44677%Z (11909 # 77445)%Q ::
  MkOuterRow 459%Z 44707%Z (11939 # 77475)%Q ::
  MkOuterRow 460%Z 44738%Z (11970 # 77506)%Q ::
  MkOuterRow 461%Z 44768%Z (12000 # 77536)%Q ::
  MkOuterRow 462%Z 44798%Z (12030 # 77566)%Q ::
  MkOuterRow 463%Z 44829%Z (12061 # 77597)%Q ::
  MkOuterRow 464%Z 44859%Z (12091 # 77627)%Q ::
  MkOuterRow 465%Z 44889%Z (12121 # 77657)%Q ::
  MkOuterRow 466%Z 44920%Z (12152 # 77688)%Q ::
  MkOuterRow 467%Z 44950%Z (12182 # 77718)%Q ::
  MkOuterRow 468%Z 44981%Z (12213 # 77749)%Q ::
  MkOuterRow 469%Z 45011%Z (12243 # 77779)%Q ::
  MkOuterRow 470%Z 45042%Z (12274 # 77810)%Q ::
  MkOuterRow 471%Z 45072%Z (12304 # 77840)%Q ::
  MkOuterRow 472%Z 45103%Z (12335 # 77871)%Q ::
  MkOuterRow 473%Z 45133%Z (12365 # 77901)%Q ::
  MkOuterRow 474%Z 45164%Z (12396 # 77932)%Q ::
  MkOuterRow 475%Z 45194%Z (12426 # 77962)%Q ::
  MkOuterRow 476%Z 45225%Z (12457 # 77993)%Q ::
  MkOuterRow 477%Z 45255%Z (12487 # 78023)%Q ::
  MkOuterRow 478%Z 45286%Z (12518 # 78054)%Q ::
  MkOuterRow 479%Z 45317%Z (12549 # 78085)%Q ::
  MkOuterRow 480%Z 45347%Z (12579 # 78115)%Q ::
  MkOuterRow 481%Z 45378%Z (12610 # 78146)%Q ::
  MkOuterRow 482%Z 45409%Z (12641 # 78177)%Q ::
  MkOuterRow 483%Z 45440%Z (12672 # 78208)%Q ::
  MkOuterRow 484%Z 45470%Z (12702 # 78238)%Q ::
  MkOuterRow 485%Z 45501%Z (12733 # 78269)%Q ::
  MkOuterRow 486%Z 45532%Z (12764 # 78300)%Q ::
  MkOuterRow 487%Z 45563%Z (12795 # 78331)%Q ::
  MkOuterRow 488%Z 45594%Z (12826 # 78362)%Q ::
  MkOuterRow 489%Z 45625%Z (12857 # 78393)%Q ::
  MkOuterRow 490%Z 45655%Z (12887 # 78423)%Q ::
  MkOuterRow 491%Z 45686%Z (12918 # 78454)%Q ::
  MkOuterRow 492%Z 45717%Z (12949 # 78485)%Q ::
  MkOuterRow 493%Z 45748%Z (12980 # 78516)%Q ::
  MkOuterRow 494%Z 45779%Z (13011 # 78547)%Q ::
  MkOuterRow 495%Z 45810%Z (13042 # 78578)%Q ::
  MkOuterRow 496%Z 45841%Z (13073 # 78609)%Q ::
  MkOuterRow 497%Z 45872%Z (13104 # 78640)%Q ::
  MkOuterRow 498%Z 45903%Z (13135 # 78671)%Q ::
  MkOuterRow 499%Z 45934%Z (13166 # 78702)%Q ::
  MkOuterRow 500%Z 45966%Z (13198 # 78734)%Q ::
  MkOuterRow 501%Z 45997%Z (13229 # 78765)%Q ::
  MkOuterRow 502%Z 46028%Z (13260 # 78796)%Q ::
  MkOuterRow 503%Z 46059%Z (13291 # 78827)%Q ::
  MkOuterRow 504%Z 46090%Z (13322 # 78858)%Q ::
  MkOuterRow 505%Z 46121%Z (13353 # 78889)%Q ::
  MkOuterRow 506%Z 46153%Z (13385 # 78921)%Q ::
  MkOuterRow 507%Z 46184%Z (13416 # 78952)%Q ::
  MkOuterRow 508%Z 46215%Z (13447 # 78983)%Q ::
  MkOuterRow 509%Z 46246%Z (13478 # 79014)%Q ::
  MkOuterRow 510%Z 46278%Z (13510 # 79046)%Q ::
  MkOuterRow 511%Z 46309%Z (13541 # 79077)%Q ::
  nil.

Definition outer_strips_tab_1 : list outer_row :=
  outer_strips_tab_1_a ++ outer_strips_tab_1_b ++
  outer_strips_tab_1_c ++ outer_strips_tab_1_d.

(* ==================== Section 1. 32-bit squaring certificates for x^1024 ==================== *)

(* Transplanted from the green A1 template cwb_wall_hstep_strip.v (renamed
   with the _q1 suffix so the four shards can be Required together without
   name collisions); the direction of the final comparison is flipped for
   the lower pin. *)

Lemma outer_div_bounds_q1 : forall x d : Z,
  (0 < d)%Z ->
  Id (andb (Z.leb ((x / d) * d) x) (Z.ltb x ((x / d + 1) * d))) true.
Proof.
  intros x d Hd. apply id_of_eq. apply (proj2 (Bool.andb_true_iff _ _)).
  split; [apply (proj2 (Z.leb_le _ _)) | apply (proj2 (Z.ltb_lt _ _))].
  { pose proof (Z.div_mod x d ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound x d Hd) as [Hm0 Hm1].
    rewrite Z.mul_comm. lia. }
  { pose proof (Z.div_mod x d ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound x d Hd) as [Hm0 Hm1].
    rewrite Z.mul_add_distr_r, Z.mul_1_l, Z.mul_comm. lia. }
(* GRADE: M *)
Qed.

Definition outer_norm32_up_q1 (m : Z) : Z * Z :=
  let b := Z.log2 m in
  if Z.leb b 31%Z then (m, 0%Z)
  else let sh := (b - 31)%Z in ((Z.shiftr m sh + 1)%Z, sh).

Definition outer_norm32_dn_q1 (m : Z) : Z * Z :=
  let b := Z.log2 m in
  if Z.leb b 31%Z then (m, 0%Z)
  else let sh := (b - 31)%Z in (Z.shiftr m sh, sh).

Lemma outer_norm32_up_spec_q1 : forall m : Z,
  (0 <= m)%Z ->
  match outer_norm32_up_q1 m with
  | (m', sh) => (0 <= m' /\ 0 <= sh /\ m <= m' * Z.pow 2 sh)%Z
  end.
Proof.
  intros m Hm. unfold outer_norm32_up_q1. cbv zeta.
  destruct (Z.leb (Z.log2 m) 31%Z) eqn:Hb.
  - change (Z.pow 2 0) with 1%Z. lia.
  - apply Z.leb_gt in Hb.
    set (sh := (Z.log2 m - 31)%Z).
    assert (Hsh : (0 <= sh)%Z) by (unfold sh; lia).
    rewrite Z.shiftr_div_pow2 by exact Hsh.
    assert (Hp2 : (0 < Z.pow 2 sh)%Z) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.div_pos m (Z.pow 2 sh) Hm Hp2) as Hq0.
    pose proof (outer_div_bounds_q1 m (Z.pow 2 sh) Hp2) as Hdiv.
    destruct ((proj1 (Bool.andb_true_iff _ _)) (eq_of_id Hdiv)) as [_ Hhi].
    apply (proj1 (Z.ltb_lt _ _)) in Hhi.
    lia.
(* GRADE: T *)
Qed.

Lemma outer_norm32_dn_spec_q1 : forall m : Z,
  (0 <= m)%Z ->
  match outer_norm32_dn_q1 m with
  | (m', sh) => (0 <= m' /\ 0 <= sh /\ m' * Z.pow 2 sh <= m)%Z
  end.
Proof.
  intros m Hm. unfold outer_norm32_dn_q1. cbv zeta.
  destruct (Z.leb (Z.log2 m) 31%Z) eqn:Hb.
  - change (Z.pow 2 0) with 1%Z. lia.
  - apply Z.leb_gt in Hb.
    set (sh := (Z.log2 m - 31)%Z).
    assert (Hsh : (0 <= sh)%Z) by (unfold sh; lia).
    rewrite Z.shiftr_div_pow2 by exact Hsh.
    assert (Hp2 : (0 < Z.pow 2 sh)%Z) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.div_pos m (Z.pow 2 sh) Hm Hp2) as Hq0.
    pose proof (outer_div_bounds_q1 m (Z.pow 2 sh) Hp2) as Hdiv.
    destruct ((proj1 (Bool.andb_true_iff _ _)) (eq_of_id Hdiv)) as [Hlo _].
    apply (proj1 (Z.leb_le _ _)) in Hlo.
    lia.
(* GRADE: T *)
Qed.

Fixpoint outer_sq_up_q1 (k : nat) (m s : Z) : Z * Z :=
  match k with
  | O => (m, s)
  | S k' =>
      match outer_norm32_up_q1 (m * m)%Z with
      | (m', sh) => outer_sq_up_q1 k' m' (2 * s + sh)%Z
      end
  end.

Fixpoint outer_sq_dn_q1 (k : nat) (m s : Z) : Z * Z :=
  match k with
  | O => (m, s)
  | S k' =>
      match outer_norm32_dn_q1 (m * m)%Z with
      | (m', sh) => outer_sq_dn_q1 k' m' (2 * s + sh)%Z
      end
  end.

Lemma outer_sq_up_spec_q1 : forall (k : nat) (x m s : Z),
  (0 <= x)%Z -> (0 <= m)%Z -> (0 <= s)%Z -> (x <= m * Z.pow 2 s)%Z ->
  match outer_sq_up_q1 k m s with
  | (mf, sf) => (0 <= mf /\ 0 <= sf /\ Z.pow x (Z.pow 2 (Z.of_nat k)) <= mf * Z.pow 2 sf)%Z
  end.
Proof.
  induction k as [| k' IH]; intros x m s Hx Hm Hs Hle.
  - cbn [outer_sq_up_q1].
    change (Z.of_nat 0) with 0%Z.
    change (Z.pow 2 0) with 1%Z.
    rewrite Z.pow_1_r.
    split; [exact Hm | split; [exact Hs | exact Hle]].
  - cbn [outer_sq_up_q1].
    pose proof (outer_norm32_up_spec_q1 (m * m)%Z ltac:(nia)) as Hn.
    destruct (outer_norm32_up_q1 (m * m)%Z) as [m' sh] eqn:En.
    try rewrite En in Hn.
    destruct Hn as [Hm' [Hsh Hmn]].
    assert (Hx2 : (x * x <= m' * Z.pow 2 (2 * s + sh))%Z).
    { assert (H1 : (x * x <= (m * m) * Z.pow 2 (2 * s))%Z).
      { replace (2 * s)%Z with (s + s)%Z by lia.
        rewrite Z.pow_add_r by lia.
        replace (m * m * (Z.pow 2 s * Z.pow 2 s))%Z
          with ((m * Z.pow 2 s) * (m * Z.pow 2 s))%Z by ring.
        apply Z.mul_le_mono_nonneg; assumption. }
      apply (Z.le_trans _ _ _ H1).
      rewrite (Z.pow_add_r 2 (2 * s)%Z sh) by lia.
      replace (m' * (Z.pow 2 (2 * s) * Z.pow 2 sh))%Z
        with ((m' * Z.pow 2 sh) * Z.pow 2 (2 * s))%Z by ring.
      pose proof (Z.pow_nonneg 2 (2 * s)%Z ltac:(lia)) as Hp2s.
      nia. }
    pose proof (IH (x * x)%Z m' (2 * s + sh)%Z ltac:(nia) Hm' ltac:(lia) Hx2) as Hrec.
    destruct (outer_sq_up_q1 k' m' (2 * s + sh)%Z) as [mf sf] eqn:Ef.
    try rewrite Ef in Hrec.
    destruct Hrec as [Hmf [Hsf Hfin]].
    split; [exact Hmf | split; [exact Hsf |]].
    assert (Hpow_eq : Z.pow x (Z.pow 2 (Z.of_nat (S k'))) = Z.pow (x * x) (Z.pow 2 (Z.of_nat k'))).
    { rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      set (e := Z.pow 2 (Z.of_nat k')).
      assert (He0 : (0 <= e)%Z) by (unfold e; apply Z.pow_nonneg; lia).
      replace (2 * e)%Z with (e + e)%Z by lia.
      rewrite Z.pow_add_r by exact He0.
      rewrite Z.pow_mul_l. reflexivity. }
    rewrite Hpow_eq. exact Hfin.
(* GRADE: T *)
Qed.

Lemma outer_sq_dn_spec_q1 : forall (k : nat) (x m s : Z),
  (0 <= x)%Z -> (0 <= m)%Z -> (0 <= s)%Z -> (m * Z.pow 2 s <= x)%Z ->
  match outer_sq_dn_q1 k m s with
  | (mf, sf) => (0 <= mf /\ 0 <= sf /\ mf * Z.pow 2 sf <= Z.pow x (Z.pow 2 (Z.of_nat k)))%Z
  end.
Proof.
  induction k as [| k' IH]; intros x m s Hx Hm Hs Hle.
  - cbn [outer_sq_dn_q1].
    change (Z.of_nat 0) with 0%Z.
    change (Z.pow 2 0) with 1%Z.
    rewrite Z.pow_1_r.
    split; [exact Hm | split; [exact Hs | exact Hle]].
  - cbn [outer_sq_dn_q1].
    pose proof (outer_norm32_dn_spec_q1 (m * m)%Z ltac:(nia)) as Hn.
    destruct (outer_norm32_dn_q1 (m * m)%Z) as [m' sh] eqn:En.
    try rewrite En in Hn.
    destruct Hn as [Hm' [Hsh Hmn]].
    assert (Hx2 : (m' * Z.pow 2 (2 * s + sh) <= x * x)%Z).
    { assert (H1 : (m' * Z.pow 2 (2 * s + sh) <= (m * m) * Z.pow 2 (2 * s))%Z).
      { rewrite (Z.pow_add_r 2 (2 * s)%Z sh) by lia.
        replace (m' * (Z.pow 2 (2 * s) * Z.pow 2 sh))%Z
          with ((m' * Z.pow 2 sh) * Z.pow 2 (2 * s))%Z by ring.
        pose proof (Z.pow_nonneg 2 (2 * s)%Z ltac:(lia)) as Hp2s.
        nia. }
      apply (Z.le_trans _ _ _ H1).
      replace (2 * s)%Z with (s + s)%Z by lia.
      rewrite Z.pow_add_r by lia.
      replace (m * m * (Z.pow 2 s * Z.pow 2 s))%Z
        with ((m * Z.pow 2 s) * (m * Z.pow 2 s))%Z by ring.
      pose proof (Z.pow_nonneg 2 s ltac:(lia)) as Hps.
      apply Z.mul_le_mono_nonneg; nia. }
    pose proof (IH (x * x)%Z m' (2 * s + sh)%Z ltac:(nia) Hm' ltac:(lia) Hx2) as Hrec.
    destruct (outer_sq_dn_q1 k' m' (2 * s + sh)%Z) as [mf sf] eqn:Ef.
    try rewrite Ef in Hrec.
    destruct Hrec as [Hmf [Hsf Hfin]].
    split; [exact Hmf | split; [exact Hsf |]].
    assert (Hpow_eq : Z.pow x (Z.pow 2 (Z.of_nat (S k'))) = Z.pow (x * x) (Z.pow 2 (Z.of_nat k'))).
    { rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      set (e := Z.pow 2 (Z.of_nat k')).
      assert (He0 : (0 <= e)%Z) by (unfold e; apply Z.pow_nonneg; lia).
      replace (2 * e)%Z with (e + e)%Z by lia.
      rewrite Z.pow_add_r by exact He0.
      rewrite Z.pow_mul_l. reflexivity. }
    rewrite Hpow_eq. exact Hfin.
(* GRADE: T *)
Qed.

(* The cheap giant-power comparison: 10 rounds of 32-bit rounded
   squarings on each side, then a pure shift comparison.  Every kernel
   number involved stays at or under ~64 bits. *)
Definition outer_pow1024_check_q1 (r N D : Z) : bool :=
  match outer_sq_up_q1 10%nat N 0%Z, outer_sq_dn_q1 10%nat D 0%Z with
  | (mN, sN), (mD, sD) =>
      let eL := (r + sD)%Z in
      if Z.leb sN eL then Z.leb mN (Z.shiftl mD (eL - sN)%Z)
      else Z.leb (Z.shiftl mN (sN - eL)%Z) mD
  end.

Lemma outer_pow1024_check_q1_sound : forall r N D : Z,
  (0 <= r)%Z -> (0 <= N)%Z -> (0 <= D)%Z ->
  outer_pow1024_check_q1 r N D = true ->
  Id (Z.leb (Z.pow N 1024%Z) (Z.pow 2%Z r * Z.pow D 1024%Z)) true.
Proof.
  intros r N D Hr HN HD Hchk. apply id_of_eq. apply (proj2 (Z.leb_le _ _)).
  unfold outer_pow1024_check_q1 in Hchk.
  assert (HN0 : (N <= N * Z.pow 2 0)%Z) by (change (Z.pow 2 0) with 1%Z; lia).
  assert (HD0 : (D * Z.pow 2 0 <= D)%Z) by (change (Z.pow 2 0) with 1%Z; lia).
  pose proof (outer_sq_up_spec_q1 10%nat N N 0%Z HN HN ltac:(lia) HN0) as Hup.
  pose proof (outer_sq_dn_spec_q1 10%nat D D 0%Z HD HD ltac:(lia) HD0) as Hdn.
  destruct (outer_sq_up_q1 10%nat N 0%Z) as [mN sN] eqn:Eup.
  try rewrite Eup in Hup. try rewrite Eup in Hchk.
  destruct (outer_sq_dn_q1 10%nat D 0%Z) as [mD sD] eqn:Edn.
  try rewrite Edn in Hdn. try rewrite Edn in Hchk.
  destruct Hup as [HmN [HsN HNle]].
  destruct Hdn as [HmD [HsD HDle]].
  change (Z.pow 2 (Z.of_nat 10)) with 1024%Z in HNle, HDle.
  cbv zeta in Hchk.
  set (eL := (r + sD)%Z) in *.
  assert (Hmid : (mN * Z.pow 2 sN <= mD * Z.pow 2 eL)%Z).
  { destruct (Z.leb sN eL) eqn:Ecmp.
    - apply Z.leb_le in Ecmp. apply Z.leb_le in Hchk.
      rewrite Z.shiftl_mul_pow2 in Hchk by lia.
      replace eL with ((eL - sN) + sN)%Z by lia.
      rewrite Z.pow_add_r by lia.
      rewrite Z.mul_assoc.
      pose proof (Z.pow_nonneg 2 sN ltac:(lia)) as Hp. nia.
    - apply Z.leb_gt in Ecmp. apply Z.leb_le in Hchk.
      rewrite Z.shiftl_mul_pow2 in Hchk by lia.
      replace sN with ((sN - eL) + eL)%Z by lia.
      rewrite Z.pow_add_r by lia.
      rewrite Z.mul_assoc.
      pose proof (Z.pow_nonneg 2 eL ltac:(unfold eL; lia)) as Hp. nia. }
  apply (Z.le_trans _ (mN * Z.pow 2 sN)%Z).
  - exact HNle.
  - apply (Z.le_trans _ (mD * Z.pow 2 eL)%Z).
    + exact Hmid.
    + assert (HeqL : (mD * Z.pow 2 eL = Z.pow 2 r * (mD * Z.pow 2 sD))%Z).
      { unfold eL. rewrite (Z.pow_add_r 2 r sD) by lia. ring. }
      rewrite HeqL.
      apply Z.mul_le_mono_nonneg_l.
      * apply Z.pow_nonneg. lia.
      * exact HDle.
(* GRADE: T *)
Qed.

(* ==================== Section 2. Cheap row checker and the transfers ==================== *)

(* The cheap boolean row checker: the giant-power conjunct of the base
   leaf's outer_row_check is replaced by outer_pow1024_check_q1 ORed with
   an exact-equality fallback (r = 0 and N_r = D) kept for structural
   uniformity with shard 1 (unused on this shard: every band r >= 256 has
   strictly positive slack); the remaining conjuncts (band nonnegativity,
   the scale floor D <= N_r, the tangent Qeq pin, and the log lower bound)
   are all small-number kernel comparisons. *)
Definition outer_row_check_q1 (row : outer_row) : bool :=
  andb (Z.leb 0%Z (outer_row_r row))
       (andb (orb (outer_pow1024_check_q1 (outer_row_r row) (outer_row_Nr row) outer_D)
                  (andb (Z.eqb (outer_row_r row) 0%Z)
                        (Z.eqb (outer_row_Nr row) outer_D)))
             (andb (Z.leb outer_D (outer_row_Nr row))
                   (andb (Qeq_bool (outer_row_t row)
                                   (rsi_QofZ (outer_row_Nr row - outer_D)%Z
                                    / rsi_QofZ (outer_row_Nr row + outer_D)%Z))
                         (Qle_bool (rsi_QofZ (outer_row_r row) * outer_c_lo)
                                   (1024 * (outer_c_mid - outer_c_lo)
                                    + 1024 * 2 * rsi_atanhQ_sum 5%nat
                                                   (outer_row_t row)))))).

Lemma outer_row_ok_of_q1_check : forall row : outer_row,
  outer_row_check_q1 row = true ->
  outer_strip_row_ok (outer_row_r row) (outer_row_Nr row) (outer_row_t row) = true.
Proof.
  intros row Hchk. unfold outer_row_check_q1 in Hchk.
  apply Bool.andb_true_iff in Hchk. destruct Hchk as [Hr_b Hrest].
  apply Bool.andb_true_iff in Hrest. destruct Hrest as [Hpow_orb Hchk2].
  apply Bool.andb_true_iff in Hchk2. destruct Hchk2 as [HDN_b Hchk3].
  apply Bool.andb_true_iff in Hchk3. destruct Hchk3 as [Heq_b Hle_b].
  apply (proj1 (Z.leb_le _ _)) in HDN_b.
  pose proof outer_D_pos as HDpos.
  pose proof (id_zlt HDpos) as HDposZ.
  assert (HN0 : (0 <= outer_row_Nr row)%Z) by lia.
  assert (HD0 : (0 <= outer_D)%Z) by (unfold outer_D; lia).
  apply (proj2 (Bool.andb_true_iff _ _)). split.
  - apply (proj2 (Z.leb_le _ _)).
    apply (proj1 (Z.leb_le _ _)) in Hr_b.
    apply orb_true_iff in Hpow_orb. destruct Hpow_orb as [Hpow_b | Hexact].
    + apply (proj1 (Z.leb_le _ _)).
      exact (eq_of_id (outer_pow1024_check_q1_sound (outer_row_r row) (outer_row_Nr row) outer_D
               Hr_b HN0 HD0 Hpow_b)).
    + apply andb_true_iff in Hexact. destruct Hexact as [Hr0_b HND_b].
      apply Z.eqb_eq in Hr0_b. apply Z.eqb_eq in HND_b.
      rewrite Hr0_b, HND_b.
      change (Z.pow 2%Z 0%Z) with 1%Z.
      rewrite Z.mul_1_l.
      apply Z.le_refl.
  - exact Hle_b.
(* GRADE: T *)
Qed.

Lemma outer_row_pass_of_q1_check : forall row : outer_row,
  outer_row_check_q1 row = true ->
  outer_row_pass (outer_row_r row) (outer_row_Nr row) (outer_row_t row) = true.
Proof.
  intros row Hchk. unfold outer_row_check_q1 in Hchk.
  destruct (proj1 (Bool.andb_true_iff _ _) Hchk) as [Hr_b Hrest].
  destruct (proj1 (Bool.andb_true_iff _ _) Hrest) as [Hpow_orb Hchk2].
  destruct (proj1 (Bool.andb_true_iff _ _) Hchk2) as [HDN_b Hchk3].
  destruct (proj1 (Bool.andb_true_iff _ _) Hchk3) as [Heq_b Hle_b].
  unfold outer_row_pass. apply (proj2 (Bool.andb_true_iff _ _)). split.
  - exact (outer_row_ok_of_q1_check row Hchk).
  - apply (proj2 (Bool.andb_true_iff _ _)). split; [exact HDN_b | exact Heq_b].
(* GRADE: T *)
Qed.

(* Generic nth-indexed derivations: one per target face, shared by all
   four chunks. *)
Lemma outer_row_ok_of_nth_q1 : forall (idx : Z) (tbl : list outer_row)
                                      (k : nat) (row : outer_row),
  outer_check_all outer_row_check_q1 idx tbl = true ->
  nth_error tbl k = Some row ->
  outer_strip_row_ok (outer_row_r row) (outer_row_Nr row) (outer_row_t row) = true.
Proof.
  intros idx tbl k row Hchk Hnth.
  pose proof (outer_check_all_nth outer_row_check_q1 tbl idx k row Hchk Hnth) as Hidx.
  destruct ((proj1 (Bool.andb_true_iff _ _)) (eq_of_id Hidx)) as [_ Hb].
  exact (outer_row_ok_of_q1_check row Hb).
(* GRADE: T *)
Qed.

Lemma outer_row_pass_of_nth_q1 : forall (idx : Z) (tbl : list outer_row)
                                        (k : nat) (row : outer_row),
  outer_check_all outer_row_check_q1 idx tbl = true ->
  nth_error tbl k = Some row ->
  outer_row_pass (outer_row_r row) (outer_row_Nr row) (outer_row_t row) = true.
Proof.
  intros idx tbl k row Hchk Hnth.
  pose proof (outer_check_all_nth outer_row_check_q1 tbl idx k row Hchk Hnth) as Hidx.
  destruct ((proj1 (Bool.andb_true_iff _ _)) (eq_of_id Hidx)) as [_ Hb].
  exact (outer_row_pass_of_q1_check row Hb).
(* GRADE: T *)
Qed.

(* ==================== Section 3. The four cheap chunk verdicts ==================== *)

Lemma outer_strips_1_chunk_a_q : outer_check_all outer_row_check_q1 256%Z outer_strips_tab_1_a = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Lemma outer_strips_1_chunk_b_q : outer_check_all outer_row_check_q1 320%Z outer_strips_tab_1_b = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Lemma outer_strips_1_chunk_c_q : outer_check_all outer_row_check_q1 384%Z outer_strips_tab_1_c = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Lemma outer_strips_1_chunk_d_q : outer_check_all outer_row_check_q1 448%Z outer_strips_tab_1_d = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* ==================== Section 4. The 256 named row lemmas (derived) ==================== *)

Lemma outer_row_ok_q1_000 : outer_strip_row_ok 256%Z 38967%Z (6199 # 71735)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 0%nat
           (MkOuterRow 256%Z 38967%Z (6199 # 71735)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_001 : outer_strip_row_ok 257%Z 38994%Z (6226 # 71762)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 1%nat
           (MkOuterRow 257%Z 38994%Z (6226 # 71762)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_002 : outer_strip_row_ok 258%Z 39020%Z (6252 # 71788)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 2%nat
           (MkOuterRow 258%Z 39020%Z (6252 # 71788)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_003 : outer_strip_row_ok 259%Z 39047%Z (6279 # 71815)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 3%nat
           (MkOuterRow 259%Z 39047%Z (6279 # 71815)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_004 : outer_strip_row_ok 260%Z 39073%Z (6305 # 71841)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 4%nat
           (MkOuterRow 260%Z 39073%Z (6305 # 71841)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_005 : outer_strip_row_ok 261%Z 39100%Z (6332 # 71868)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 5%nat
           (MkOuterRow 261%Z 39100%Z (6332 # 71868)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_006 : outer_strip_row_ok 262%Z 39126%Z (6358 # 71894)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 6%nat
           (MkOuterRow 262%Z 39126%Z (6358 # 71894)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_007 : outer_strip_row_ok 263%Z 39153%Z (6385 # 71921)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 7%nat
           (MkOuterRow 263%Z 39153%Z (6385 # 71921)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_008 : outer_strip_row_ok 264%Z 39179%Z (6411 # 71947)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 8%nat
           (MkOuterRow 264%Z 39179%Z (6411 # 71947)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_009 : outer_strip_row_ok 265%Z 39206%Z (6438 # 71974)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 9%nat
           (MkOuterRow 265%Z 39206%Z (6438 # 71974)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_010 : outer_strip_row_ok 266%Z 39232%Z (6464 # 72000)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 10%nat
           (MkOuterRow 266%Z 39232%Z (6464 # 72000)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_011 : outer_strip_row_ok 267%Z 39259%Z (6491 # 72027)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 11%nat
           (MkOuterRow 267%Z 39259%Z (6491 # 72027)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_012 : outer_strip_row_ok 268%Z 39285%Z (6517 # 72053)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 12%nat
           (MkOuterRow 268%Z 39285%Z (6517 # 72053)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_013 : outer_strip_row_ok 269%Z 39312%Z (6544 # 72080)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 13%nat
           (MkOuterRow 269%Z 39312%Z (6544 # 72080)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_014 : outer_strip_row_ok 270%Z 39338%Z (6570 # 72106)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 14%nat
           (MkOuterRow 270%Z 39338%Z (6570 # 72106)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_015 : outer_strip_row_ok 271%Z 39365%Z (6597 # 72133)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 15%nat
           (MkOuterRow 271%Z 39365%Z (6597 # 72133)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_016 : outer_strip_row_ok 272%Z 39392%Z (6624 # 72160)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 16%nat
           (MkOuterRow 272%Z 39392%Z (6624 # 72160)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_017 : outer_strip_row_ok 273%Z 39418%Z (6650 # 72186)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 17%nat
           (MkOuterRow 273%Z 39418%Z (6650 # 72186)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_018 : outer_strip_row_ok 274%Z 39445%Z (6677 # 72213)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 18%nat
           (MkOuterRow 274%Z 39445%Z (6677 # 72213)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_019 : outer_strip_row_ok 275%Z 39472%Z (6704 # 72240)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 19%nat
           (MkOuterRow 275%Z 39472%Z (6704 # 72240)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_020 : outer_strip_row_ok 276%Z 39499%Z (6731 # 72267)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 20%nat
           (MkOuterRow 276%Z 39499%Z (6731 # 72267)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_021 : outer_strip_row_ok 277%Z 39525%Z (6757 # 72293)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 21%nat
           (MkOuterRow 277%Z 39525%Z (6757 # 72293)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_022 : outer_strip_row_ok 278%Z 39552%Z (6784 # 72320)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 22%nat
           (MkOuterRow 278%Z 39552%Z (6784 # 72320)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_023 : outer_strip_row_ok 279%Z 39579%Z (6811 # 72347)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 23%nat
           (MkOuterRow 279%Z 39579%Z (6811 # 72347)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_024 : outer_strip_row_ok 280%Z 39606%Z (6838 # 72374)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 24%nat
           (MkOuterRow 280%Z 39606%Z (6838 # 72374)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_025 : outer_strip_row_ok 281%Z 39632%Z (6864 # 72400)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 25%nat
           (MkOuterRow 281%Z 39632%Z (6864 # 72400)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_026 : outer_strip_row_ok 282%Z 39659%Z (6891 # 72427)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 26%nat
           (MkOuterRow 282%Z 39659%Z (6891 # 72427)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_027 : outer_strip_row_ok 283%Z 39686%Z (6918 # 72454)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 27%nat
           (MkOuterRow 283%Z 39686%Z (6918 # 72454)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_028 : outer_strip_row_ok 284%Z 39713%Z (6945 # 72481)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 28%nat
           (MkOuterRow 284%Z 39713%Z (6945 # 72481)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_029 : outer_strip_row_ok 285%Z 39740%Z (6972 # 72508)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 29%nat
           (MkOuterRow 285%Z 39740%Z (6972 # 72508)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_030 : outer_strip_row_ok 286%Z 39767%Z (6999 # 72535)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 30%nat
           (MkOuterRow 286%Z 39767%Z (6999 # 72535)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_031 : outer_strip_row_ok 287%Z 39794%Z (7026 # 72562)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 31%nat
           (MkOuterRow 287%Z 39794%Z (7026 # 72562)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_032 : outer_strip_row_ok 288%Z 39821%Z (7053 # 72589)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 32%nat
           (MkOuterRow 288%Z 39821%Z (7053 # 72589)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_033 : outer_strip_row_ok 289%Z 39848%Z (7080 # 72616)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 33%nat
           (MkOuterRow 289%Z 39848%Z (7080 # 72616)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_034 : outer_strip_row_ok 290%Z 39875%Z (7107 # 72643)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 34%nat
           (MkOuterRow 290%Z 39875%Z (7107 # 72643)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_035 : outer_strip_row_ok 291%Z 39902%Z (7134 # 72670)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 35%nat
           (MkOuterRow 291%Z 39902%Z (7134 # 72670)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_036 : outer_strip_row_ok 292%Z 39929%Z (7161 # 72697)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 36%nat
           (MkOuterRow 292%Z 39929%Z (7161 # 72697)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_037 : outer_strip_row_ok 293%Z 39956%Z (7188 # 72724)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 37%nat
           (MkOuterRow 293%Z 39956%Z (7188 # 72724)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_038 : outer_strip_row_ok 294%Z 39983%Z (7215 # 72751)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 38%nat
           (MkOuterRow 294%Z 39983%Z (7215 # 72751)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_039 : outer_strip_row_ok 295%Z 40010%Z (7242 # 72778)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 39%nat
           (MkOuterRow 295%Z 40010%Z (7242 # 72778)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_040 : outer_strip_row_ok 296%Z 40037%Z (7269 # 72805)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 40%nat
           (MkOuterRow 296%Z 40037%Z (7269 # 72805)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_041 : outer_strip_row_ok 297%Z 40064%Z (7296 # 72832)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 41%nat
           (MkOuterRow 297%Z 40064%Z (7296 # 72832)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_042 : outer_strip_row_ok 298%Z 40091%Z (7323 # 72859)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 42%nat
           (MkOuterRow 298%Z 40091%Z (7323 # 72859)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_043 : outer_strip_row_ok 299%Z 40118%Z (7350 # 72886)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 43%nat
           (MkOuterRow 299%Z 40118%Z (7350 # 72886)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_044 : outer_strip_row_ok 300%Z 40146%Z (7378 # 72914)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 44%nat
           (MkOuterRow 300%Z 40146%Z (7378 # 72914)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_045 : outer_strip_row_ok 301%Z 40173%Z (7405 # 72941)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 45%nat
           (MkOuterRow 301%Z 40173%Z (7405 # 72941)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_046 : outer_strip_row_ok 302%Z 40200%Z (7432 # 72968)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 46%nat
           (MkOuterRow 302%Z 40200%Z (7432 # 72968)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_047 : outer_strip_row_ok 303%Z 40227%Z (7459 # 72995)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 47%nat
           (MkOuterRow 303%Z 40227%Z (7459 # 72995)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_048 : outer_strip_row_ok 304%Z 40254%Z (7486 # 73022)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 48%nat
           (MkOuterRow 304%Z 40254%Z (7486 # 73022)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_049 : outer_strip_row_ok 305%Z 40282%Z (7514 # 73050)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 49%nat
           (MkOuterRow 305%Z 40282%Z (7514 # 73050)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_050 : outer_strip_row_ok 306%Z 40309%Z (7541 # 73077)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 50%nat
           (MkOuterRow 306%Z 40309%Z (7541 # 73077)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_051 : outer_strip_row_ok 307%Z 40336%Z (7568 # 73104)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 51%nat
           (MkOuterRow 307%Z 40336%Z (7568 # 73104)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_052 : outer_strip_row_ok 308%Z 40363%Z (7595 # 73131)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 52%nat
           (MkOuterRow 308%Z 40363%Z (7595 # 73131)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_053 : outer_strip_row_ok 309%Z 40391%Z (7623 # 73159)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 53%nat
           (MkOuterRow 309%Z 40391%Z (7623 # 73159)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_054 : outer_strip_row_ok 310%Z 40418%Z (7650 # 73186)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 54%nat
           (MkOuterRow 310%Z 40418%Z (7650 # 73186)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_055 : outer_strip_row_ok 311%Z 40446%Z (7678 # 73214)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 55%nat
           (MkOuterRow 311%Z 40446%Z (7678 # 73214)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_056 : outer_strip_row_ok 312%Z 40473%Z (7705 # 73241)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 56%nat
           (MkOuterRow 312%Z 40473%Z (7705 # 73241)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_057 : outer_strip_row_ok 313%Z 40500%Z (7732 # 73268)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 57%nat
           (MkOuterRow 313%Z 40500%Z (7732 # 73268)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_058 : outer_strip_row_ok 314%Z 40528%Z (7760 # 73296)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 58%nat
           (MkOuterRow 314%Z 40528%Z (7760 # 73296)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_059 : outer_strip_row_ok 315%Z 40555%Z (7787 # 73323)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 59%nat
           (MkOuterRow 315%Z 40555%Z (7787 # 73323)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_060 : outer_strip_row_ok 316%Z 40583%Z (7815 # 73351)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 60%nat
           (MkOuterRow 316%Z 40583%Z (7815 # 73351)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_061 : outer_strip_row_ok 317%Z 40610%Z (7842 # 73378)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 61%nat
           (MkOuterRow 317%Z 40610%Z (7842 # 73378)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_062 : outer_strip_row_ok 318%Z 40638%Z (7870 # 73406)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 62%nat
           (MkOuterRow 318%Z 40638%Z (7870 # 73406)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_063 : outer_strip_row_ok 319%Z 40665%Z (7897 # 73433)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 256%Z outer_strips_tab_1_a 63%nat
           (MkOuterRow 319%Z 40665%Z (7897 # 73433)%Q)
           outer_strips_1_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_064 : outer_strip_row_ok 320%Z 40693%Z (7925 # 73461)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 0%nat
           (MkOuterRow 320%Z 40693%Z (7925 # 73461)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_065 : outer_strip_row_ok 321%Z 40720%Z (7952 # 73488)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 1%nat
           (MkOuterRow 321%Z 40720%Z (7952 # 73488)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_066 : outer_strip_row_ok 322%Z 40748%Z (7980 # 73516)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 2%nat
           (MkOuterRow 322%Z 40748%Z (7980 # 73516)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_067 : outer_strip_row_ok 323%Z 40775%Z (8007 # 73543)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 3%nat
           (MkOuterRow 323%Z 40775%Z (8007 # 73543)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_068 : outer_strip_row_ok 324%Z 40803%Z (8035 # 73571)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 4%nat
           (MkOuterRow 324%Z 40803%Z (8035 # 73571)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_069 : outer_strip_row_ok 325%Z 40831%Z (8063 # 73599)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 5%nat
           (MkOuterRow 325%Z 40831%Z (8063 # 73599)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_070 : outer_strip_row_ok 326%Z 40858%Z (8090 # 73626)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 6%nat
           (MkOuterRow 326%Z 40858%Z (8090 # 73626)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_071 : outer_strip_row_ok 327%Z 40886%Z (8118 # 73654)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 7%nat
           (MkOuterRow 327%Z 40886%Z (8118 # 73654)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_072 : outer_strip_row_ok 328%Z 40914%Z (8146 # 73682)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 8%nat
           (MkOuterRow 328%Z 40914%Z (8146 # 73682)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_073 : outer_strip_row_ok 329%Z 40941%Z (8173 # 73709)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 9%nat
           (MkOuterRow 329%Z 40941%Z (8173 # 73709)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_074 : outer_strip_row_ok 330%Z 40969%Z (8201 # 73737)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 10%nat
           (MkOuterRow 330%Z 40969%Z (8201 # 73737)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_075 : outer_strip_row_ok 331%Z 40997%Z (8229 # 73765)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 11%nat
           (MkOuterRow 331%Z 40997%Z (8229 # 73765)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_076 : outer_strip_row_ok 332%Z 41025%Z (8257 # 73793)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 12%nat
           (MkOuterRow 332%Z 41025%Z (8257 # 73793)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_077 : outer_strip_row_ok 333%Z 41052%Z (8284 # 73820)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 13%nat
           (MkOuterRow 333%Z 41052%Z (8284 # 73820)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_078 : outer_strip_row_ok 334%Z 41080%Z (8312 # 73848)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 14%nat
           (MkOuterRow 334%Z 41080%Z (8312 # 73848)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_079 : outer_strip_row_ok 335%Z 41108%Z (8340 # 73876)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 15%nat
           (MkOuterRow 335%Z 41108%Z (8340 # 73876)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_080 : outer_strip_row_ok 336%Z 41136%Z (8368 # 73904)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 16%nat
           (MkOuterRow 336%Z 41136%Z (8368 # 73904)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_081 : outer_strip_row_ok 337%Z 41164%Z (8396 # 73932)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 17%nat
           (MkOuterRow 337%Z 41164%Z (8396 # 73932)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_082 : outer_strip_row_ok 338%Z 41192%Z (8424 # 73960)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 18%nat
           (MkOuterRow 338%Z 41192%Z (8424 # 73960)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_083 : outer_strip_row_ok 339%Z 41219%Z (8451 # 73987)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 19%nat
           (MkOuterRow 339%Z 41219%Z (8451 # 73987)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_084 : outer_strip_row_ok 340%Z 41247%Z (8479 # 74015)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 20%nat
           (MkOuterRow 340%Z 41247%Z (8479 # 74015)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_085 : outer_strip_row_ok 341%Z 41275%Z (8507 # 74043)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 21%nat
           (MkOuterRow 341%Z 41275%Z (8507 # 74043)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_086 : outer_strip_row_ok 342%Z 41303%Z (8535 # 74071)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 22%nat
           (MkOuterRow 342%Z 41303%Z (8535 # 74071)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_087 : outer_strip_row_ok 343%Z 41331%Z (8563 # 74099)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 23%nat
           (MkOuterRow 343%Z 41331%Z (8563 # 74099)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_088 : outer_strip_row_ok 344%Z 41359%Z (8591 # 74127)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 24%nat
           (MkOuterRow 344%Z 41359%Z (8591 # 74127)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_089 : outer_strip_row_ok 345%Z 41387%Z (8619 # 74155)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 25%nat
           (MkOuterRow 345%Z 41387%Z (8619 # 74155)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_090 : outer_strip_row_ok 346%Z 41415%Z (8647 # 74183)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 26%nat
           (MkOuterRow 346%Z 41415%Z (8647 # 74183)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_091 : outer_strip_row_ok 347%Z 41443%Z (8675 # 74211)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 27%nat
           (MkOuterRow 347%Z 41443%Z (8675 # 74211)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_092 : outer_strip_row_ok 348%Z 41471%Z (8703 # 74239)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 28%nat
           (MkOuterRow 348%Z 41471%Z (8703 # 74239)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_093 : outer_strip_row_ok 349%Z 41499%Z (8731 # 74267)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 29%nat
           (MkOuterRow 349%Z 41499%Z (8731 # 74267)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_094 : outer_strip_row_ok 350%Z 41528%Z (8760 # 74296)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 30%nat
           (MkOuterRow 350%Z 41528%Z (8760 # 74296)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_095 : outer_strip_row_ok 351%Z 41556%Z (8788 # 74324)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 31%nat
           (MkOuterRow 351%Z 41556%Z (8788 # 74324)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_096 : outer_strip_row_ok 352%Z 41584%Z (8816 # 74352)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 32%nat
           (MkOuterRow 352%Z 41584%Z (8816 # 74352)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_097 : outer_strip_row_ok 353%Z 41612%Z (8844 # 74380)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 33%nat
           (MkOuterRow 353%Z 41612%Z (8844 # 74380)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_098 : outer_strip_row_ok 354%Z 41640%Z (8872 # 74408)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 34%nat
           (MkOuterRow 354%Z 41640%Z (8872 # 74408)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_099 : outer_strip_row_ok 355%Z 41668%Z (8900 # 74436)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 35%nat
           (MkOuterRow 355%Z 41668%Z (8900 # 74436)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_100 : outer_strip_row_ok 356%Z 41697%Z (8929 # 74465)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 36%nat
           (MkOuterRow 356%Z 41697%Z (8929 # 74465)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_101 : outer_strip_row_ok 357%Z 41725%Z (8957 # 74493)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 37%nat
           (MkOuterRow 357%Z 41725%Z (8957 # 74493)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_102 : outer_strip_row_ok 358%Z 41753%Z (8985 # 74521)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 38%nat
           (MkOuterRow 358%Z 41753%Z (8985 # 74521)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_103 : outer_strip_row_ok 359%Z 41781%Z (9013 # 74549)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 39%nat
           (MkOuterRow 359%Z 41781%Z (9013 # 74549)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_104 : outer_strip_row_ok 360%Z 41810%Z (9042 # 74578)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 40%nat
           (MkOuterRow 360%Z 41810%Z (9042 # 74578)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_105 : outer_strip_row_ok 361%Z 41838%Z (9070 # 74606)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 41%nat
           (MkOuterRow 361%Z 41838%Z (9070 # 74606)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_106 : outer_strip_row_ok 362%Z 41866%Z (9098 # 74634)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 42%nat
           (MkOuterRow 362%Z 41866%Z (9098 # 74634)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_107 : outer_strip_row_ok 363%Z 41895%Z (9127 # 74663)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 43%nat
           (MkOuterRow 363%Z 41895%Z (9127 # 74663)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_108 : outer_strip_row_ok 364%Z 41923%Z (9155 # 74691)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 44%nat
           (MkOuterRow 364%Z 41923%Z (9155 # 74691)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_109 : outer_strip_row_ok 365%Z 41951%Z (9183 # 74719)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 45%nat
           (MkOuterRow 365%Z 41951%Z (9183 # 74719)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_110 : outer_strip_row_ok 366%Z 41980%Z (9212 # 74748)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 46%nat
           (MkOuterRow 366%Z 41980%Z (9212 # 74748)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_111 : outer_strip_row_ok 367%Z 42008%Z (9240 # 74776)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 47%nat
           (MkOuterRow 367%Z 42008%Z (9240 # 74776)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_112 : outer_strip_row_ok 368%Z 42037%Z (9269 # 74805)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 48%nat
           (MkOuterRow 368%Z 42037%Z (9269 # 74805)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_113 : outer_strip_row_ok 369%Z 42065%Z (9297 # 74833)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 49%nat
           (MkOuterRow 369%Z 42065%Z (9297 # 74833)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_114 : outer_strip_row_ok 370%Z 42094%Z (9326 # 74862)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 50%nat
           (MkOuterRow 370%Z 42094%Z (9326 # 74862)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_115 : outer_strip_row_ok 371%Z 42122%Z (9354 # 74890)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 51%nat
           (MkOuterRow 371%Z 42122%Z (9354 # 74890)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_116 : outer_strip_row_ok 372%Z 42151%Z (9383 # 74919)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 52%nat
           (MkOuterRow 372%Z 42151%Z (9383 # 74919)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_117 : outer_strip_row_ok 373%Z 42179%Z (9411 # 74947)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 53%nat
           (MkOuterRow 373%Z 42179%Z (9411 # 74947)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_118 : outer_strip_row_ok 374%Z 42208%Z (9440 # 74976)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 54%nat
           (MkOuterRow 374%Z 42208%Z (9440 # 74976)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_119 : outer_strip_row_ok 375%Z 42236%Z (9468 # 75004)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 55%nat
           (MkOuterRow 375%Z 42236%Z (9468 # 75004)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_120 : outer_strip_row_ok 376%Z 42265%Z (9497 # 75033)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 56%nat
           (MkOuterRow 376%Z 42265%Z (9497 # 75033)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_121 : outer_strip_row_ok 377%Z 42293%Z (9525 # 75061)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 57%nat
           (MkOuterRow 377%Z 42293%Z (9525 # 75061)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_122 : outer_strip_row_ok 378%Z 42322%Z (9554 # 75090)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 58%nat
           (MkOuterRow 378%Z 42322%Z (9554 # 75090)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_123 : outer_strip_row_ok 379%Z 42351%Z (9583 # 75119)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 59%nat
           (MkOuterRow 379%Z 42351%Z (9583 # 75119)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_124 : outer_strip_row_ok 380%Z 42379%Z (9611 # 75147)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 60%nat
           (MkOuterRow 380%Z 42379%Z (9611 # 75147)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_125 : outer_strip_row_ok 381%Z 42408%Z (9640 # 75176)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 61%nat
           (MkOuterRow 381%Z 42408%Z (9640 # 75176)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_126 : outer_strip_row_ok 382%Z 42437%Z (9669 # 75205)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 62%nat
           (MkOuterRow 382%Z 42437%Z (9669 # 75205)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_127 : outer_strip_row_ok 383%Z 42466%Z (9698 # 75234)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 320%Z outer_strips_tab_1_b 63%nat
           (MkOuterRow 383%Z 42466%Z (9698 # 75234)%Q)
           outer_strips_1_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_128 : outer_strip_row_ok 384%Z 42494%Z (9726 # 75262)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 0%nat
           (MkOuterRow 384%Z 42494%Z (9726 # 75262)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_129 : outer_strip_row_ok 385%Z 42523%Z (9755 # 75291)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 1%nat
           (MkOuterRow 385%Z 42523%Z (9755 # 75291)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_130 : outer_strip_row_ok 386%Z 42552%Z (9784 # 75320)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 2%nat
           (MkOuterRow 386%Z 42552%Z (9784 # 75320)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_131 : outer_strip_row_ok 387%Z 42581%Z (9813 # 75349)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 3%nat
           (MkOuterRow 387%Z 42581%Z (9813 # 75349)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_132 : outer_strip_row_ok 388%Z 42610%Z (9842 # 75378)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 4%nat
           (MkOuterRow 388%Z 42610%Z (9842 # 75378)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_133 : outer_strip_row_ok 389%Z 42638%Z (9870 # 75406)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 5%nat
           (MkOuterRow 389%Z 42638%Z (9870 # 75406)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_134 : outer_strip_row_ok 390%Z 42667%Z (9899 # 75435)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 6%nat
           (MkOuterRow 390%Z 42667%Z (9899 # 75435)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_135 : outer_strip_row_ok 391%Z 42696%Z (9928 # 75464)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 7%nat
           (MkOuterRow 391%Z 42696%Z (9928 # 75464)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_136 : outer_strip_row_ok 392%Z 42725%Z (9957 # 75493)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 8%nat
           (MkOuterRow 392%Z 42725%Z (9957 # 75493)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_137 : outer_strip_row_ok 393%Z 42754%Z (9986 # 75522)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 9%nat
           (MkOuterRow 393%Z 42754%Z (9986 # 75522)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_138 : outer_strip_row_ok 394%Z 42783%Z (10015 # 75551)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 10%nat
           (MkOuterRow 394%Z 42783%Z (10015 # 75551)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_139 : outer_strip_row_ok 395%Z 42812%Z (10044 # 75580)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 11%nat
           (MkOuterRow 395%Z 42812%Z (10044 # 75580)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_140 : outer_strip_row_ok 396%Z 42841%Z (10073 # 75609)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 12%nat
           (MkOuterRow 396%Z 42841%Z (10073 # 75609)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_141 : outer_strip_row_ok 397%Z 42870%Z (10102 # 75638)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 13%nat
           (MkOuterRow 397%Z 42870%Z (10102 # 75638)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_142 : outer_strip_row_ok 398%Z 42899%Z (10131 # 75667)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 14%nat
           (MkOuterRow 398%Z 42899%Z (10131 # 75667)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_143 : outer_strip_row_ok 399%Z 42928%Z (10160 # 75696)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 15%nat
           (MkOuterRow 399%Z 42928%Z (10160 # 75696)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_144 : outer_strip_row_ok 400%Z 42957%Z (10189 # 75725)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 16%nat
           (MkOuterRow 400%Z 42957%Z (10189 # 75725)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_145 : outer_strip_row_ok 401%Z 42986%Z (10218 # 75754)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 17%nat
           (MkOuterRow 401%Z 42986%Z (10218 # 75754)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_146 : outer_strip_row_ok 402%Z 43015%Z (10247 # 75783)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 18%nat
           (MkOuterRow 402%Z 43015%Z (10247 # 75783)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_147 : outer_strip_row_ok 403%Z 43044%Z (10276 # 75812)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 19%nat
           (MkOuterRow 403%Z 43044%Z (10276 # 75812)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_148 : outer_strip_row_ok 404%Z 43074%Z (10306 # 75842)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 20%nat
           (MkOuterRow 404%Z 43074%Z (10306 # 75842)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_149 : outer_strip_row_ok 405%Z 43103%Z (10335 # 75871)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 21%nat
           (MkOuterRow 405%Z 43103%Z (10335 # 75871)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_150 : outer_strip_row_ok 406%Z 43132%Z (10364 # 75900)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 22%nat
           (MkOuterRow 406%Z 43132%Z (10364 # 75900)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_151 : outer_strip_row_ok 407%Z 43161%Z (10393 # 75929)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 23%nat
           (MkOuterRow 407%Z 43161%Z (10393 # 75929)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_152 : outer_strip_row_ok 408%Z 43190%Z (10422 # 75958)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 24%nat
           (MkOuterRow 408%Z 43190%Z (10422 # 75958)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_153 : outer_strip_row_ok 409%Z 43220%Z (10452 # 75988)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 25%nat
           (MkOuterRow 409%Z 43220%Z (10452 # 75988)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_154 : outer_strip_row_ok 410%Z 43249%Z (10481 # 76017)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 26%nat
           (MkOuterRow 410%Z 43249%Z (10481 # 76017)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_155 : outer_strip_row_ok 411%Z 43278%Z (10510 # 76046)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 27%nat
           (MkOuterRow 411%Z 43278%Z (10510 # 76046)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_156 : outer_strip_row_ok 412%Z 43307%Z (10539 # 76075)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 28%nat
           (MkOuterRow 412%Z 43307%Z (10539 # 76075)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_157 : outer_strip_row_ok 413%Z 43337%Z (10569 # 76105)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 29%nat
           (MkOuterRow 413%Z 43337%Z (10569 # 76105)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_158 : outer_strip_row_ok 414%Z 43366%Z (10598 # 76134)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 30%nat
           (MkOuterRow 414%Z 43366%Z (10598 # 76134)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_159 : outer_strip_row_ok 415%Z 43395%Z (10627 # 76163)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 31%nat
           (MkOuterRow 415%Z 43395%Z (10627 # 76163)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_160 : outer_strip_row_ok 416%Z 43425%Z (10657 # 76193)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 32%nat
           (MkOuterRow 416%Z 43425%Z (10657 # 76193)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_161 : outer_strip_row_ok 417%Z 43454%Z (10686 # 76222)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 33%nat
           (MkOuterRow 417%Z 43454%Z (10686 # 76222)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_162 : outer_strip_row_ok 418%Z 43484%Z (10716 # 76252)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 34%nat
           (MkOuterRow 418%Z 43484%Z (10716 # 76252)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_163 : outer_strip_row_ok 419%Z 43513%Z (10745 # 76281)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 35%nat
           (MkOuterRow 419%Z 43513%Z (10745 # 76281)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_164 : outer_strip_row_ok 420%Z 43543%Z (10775 # 76311)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 36%nat
           (MkOuterRow 420%Z 43543%Z (10775 # 76311)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_165 : outer_strip_row_ok 421%Z 43572%Z (10804 # 76340)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 37%nat
           (MkOuterRow 421%Z 43572%Z (10804 # 76340)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_166 : outer_strip_row_ok 422%Z 43602%Z (10834 # 76370)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 38%nat
           (MkOuterRow 422%Z 43602%Z (10834 # 76370)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_167 : outer_strip_row_ok 423%Z 43631%Z (10863 # 76399)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 39%nat
           (MkOuterRow 423%Z 43631%Z (10863 # 76399)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_168 : outer_strip_row_ok 424%Z 43661%Z (10893 # 76429)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 40%nat
           (MkOuterRow 424%Z 43661%Z (10893 # 76429)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_169 : outer_strip_row_ok 425%Z 43690%Z (10922 # 76458)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 41%nat
           (MkOuterRow 425%Z 43690%Z (10922 # 76458)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_170 : outer_strip_row_ok 426%Z 43720%Z (10952 # 76488)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 42%nat
           (MkOuterRow 426%Z 43720%Z (10952 # 76488)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_171 : outer_strip_row_ok 427%Z 43749%Z (10981 # 76517)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 43%nat
           (MkOuterRow 427%Z 43749%Z (10981 # 76517)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_172 : outer_strip_row_ok 428%Z 43779%Z (11011 # 76547)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 44%nat
           (MkOuterRow 428%Z 43779%Z (11011 # 76547)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_173 : outer_strip_row_ok 429%Z 43809%Z (11041 # 76577)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 45%nat
           (MkOuterRow 429%Z 43809%Z (11041 # 76577)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_174 : outer_strip_row_ok 430%Z 43838%Z (11070 # 76606)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 46%nat
           (MkOuterRow 430%Z 43838%Z (11070 # 76606)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_175 : outer_strip_row_ok 431%Z 43868%Z (11100 # 76636)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 47%nat
           (MkOuterRow 431%Z 43868%Z (11100 # 76636)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_176 : outer_strip_row_ok 432%Z 43898%Z (11130 # 76666)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 48%nat
           (MkOuterRow 432%Z 43898%Z (11130 # 76666)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_177 : outer_strip_row_ok 433%Z 43927%Z (11159 # 76695)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 49%nat
           (MkOuterRow 433%Z 43927%Z (11159 # 76695)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_178 : outer_strip_row_ok 434%Z 43957%Z (11189 # 76725)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 50%nat
           (MkOuterRow 434%Z 43957%Z (11189 # 76725)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_179 : outer_strip_row_ok 435%Z 43987%Z (11219 # 76755)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 51%nat
           (MkOuterRow 435%Z 43987%Z (11219 # 76755)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_180 : outer_strip_row_ok 436%Z 44017%Z (11249 # 76785)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 52%nat
           (MkOuterRow 436%Z 44017%Z (11249 # 76785)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_181 : outer_strip_row_ok 437%Z 44047%Z (11279 # 76815)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 53%nat
           (MkOuterRow 437%Z 44047%Z (11279 # 76815)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_182 : outer_strip_row_ok 438%Z 44076%Z (11308 # 76844)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 54%nat
           (MkOuterRow 438%Z 44076%Z (11308 # 76844)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_183 : outer_strip_row_ok 439%Z 44106%Z (11338 # 76874)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 55%nat
           (MkOuterRow 439%Z 44106%Z (11338 # 76874)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_184 : outer_strip_row_ok 440%Z 44136%Z (11368 # 76904)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 56%nat
           (MkOuterRow 440%Z 44136%Z (11368 # 76904)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_185 : outer_strip_row_ok 441%Z 44166%Z (11398 # 76934)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 57%nat
           (MkOuterRow 441%Z 44166%Z (11398 # 76934)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_186 : outer_strip_row_ok 442%Z 44196%Z (11428 # 76964)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 58%nat
           (MkOuterRow 442%Z 44196%Z (11428 # 76964)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_187 : outer_strip_row_ok 443%Z 44226%Z (11458 # 76994)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 59%nat
           (MkOuterRow 443%Z 44226%Z (11458 # 76994)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_188 : outer_strip_row_ok 444%Z 44256%Z (11488 # 77024)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 60%nat
           (MkOuterRow 444%Z 44256%Z (11488 # 77024)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_189 : outer_strip_row_ok 445%Z 44286%Z (11518 # 77054)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 61%nat
           (MkOuterRow 445%Z 44286%Z (11518 # 77054)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_190 : outer_strip_row_ok 446%Z 44316%Z (11548 # 77084)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 62%nat
           (MkOuterRow 446%Z 44316%Z (11548 # 77084)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_191 : outer_strip_row_ok 447%Z 44346%Z (11578 # 77114)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 384%Z outer_strips_tab_1_c 63%nat
           (MkOuterRow 447%Z 44346%Z (11578 # 77114)%Q)
           outer_strips_1_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_192 : outer_strip_row_ok 448%Z 44376%Z (11608 # 77144)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 0%nat
           (MkOuterRow 448%Z 44376%Z (11608 # 77144)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_193 : outer_strip_row_ok 449%Z 44406%Z (11638 # 77174)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 1%nat
           (MkOuterRow 449%Z 44406%Z (11638 # 77174)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_194 : outer_strip_row_ok 450%Z 44436%Z (11668 # 77204)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 2%nat
           (MkOuterRow 450%Z 44436%Z (11668 # 77204)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_195 : outer_strip_row_ok 451%Z 44466%Z (11698 # 77234)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 3%nat
           (MkOuterRow 451%Z 44466%Z (11698 # 77234)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_196 : outer_strip_row_ok 452%Z 44496%Z (11728 # 77264)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 4%nat
           (MkOuterRow 452%Z 44496%Z (11728 # 77264)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_197 : outer_strip_row_ok 453%Z 44526%Z (11758 # 77294)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 5%nat
           (MkOuterRow 453%Z 44526%Z (11758 # 77294)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_198 : outer_strip_row_ok 454%Z 44556%Z (11788 # 77324)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 6%nat
           (MkOuterRow 454%Z 44556%Z (11788 # 77324)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_199 : outer_strip_row_ok 455%Z 44587%Z (11819 # 77355)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 7%nat
           (MkOuterRow 455%Z 44587%Z (11819 # 77355)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_200 : outer_strip_row_ok 456%Z 44617%Z (11849 # 77385)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 8%nat
           (MkOuterRow 456%Z 44617%Z (11849 # 77385)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_201 : outer_strip_row_ok 457%Z 44647%Z (11879 # 77415)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 9%nat
           (MkOuterRow 457%Z 44647%Z (11879 # 77415)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_202 : outer_strip_row_ok 458%Z 44677%Z (11909 # 77445)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 10%nat
           (MkOuterRow 458%Z 44677%Z (11909 # 77445)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_203 : outer_strip_row_ok 459%Z 44707%Z (11939 # 77475)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 11%nat
           (MkOuterRow 459%Z 44707%Z (11939 # 77475)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_204 : outer_strip_row_ok 460%Z 44738%Z (11970 # 77506)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 12%nat
           (MkOuterRow 460%Z 44738%Z (11970 # 77506)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_205 : outer_strip_row_ok 461%Z 44768%Z (12000 # 77536)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 13%nat
           (MkOuterRow 461%Z 44768%Z (12000 # 77536)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_206 : outer_strip_row_ok 462%Z 44798%Z (12030 # 77566)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 14%nat
           (MkOuterRow 462%Z 44798%Z (12030 # 77566)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_207 : outer_strip_row_ok 463%Z 44829%Z (12061 # 77597)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 15%nat
           (MkOuterRow 463%Z 44829%Z (12061 # 77597)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_208 : outer_strip_row_ok 464%Z 44859%Z (12091 # 77627)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 16%nat
           (MkOuterRow 464%Z 44859%Z (12091 # 77627)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_209 : outer_strip_row_ok 465%Z 44889%Z (12121 # 77657)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 17%nat
           (MkOuterRow 465%Z 44889%Z (12121 # 77657)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_210 : outer_strip_row_ok 466%Z 44920%Z (12152 # 77688)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 18%nat
           (MkOuterRow 466%Z 44920%Z (12152 # 77688)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_211 : outer_strip_row_ok 467%Z 44950%Z (12182 # 77718)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 19%nat
           (MkOuterRow 467%Z 44950%Z (12182 # 77718)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_212 : outer_strip_row_ok 468%Z 44981%Z (12213 # 77749)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 20%nat
           (MkOuterRow 468%Z 44981%Z (12213 # 77749)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_213 : outer_strip_row_ok 469%Z 45011%Z (12243 # 77779)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 21%nat
           (MkOuterRow 469%Z 45011%Z (12243 # 77779)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_214 : outer_strip_row_ok 470%Z 45042%Z (12274 # 77810)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 22%nat
           (MkOuterRow 470%Z 45042%Z (12274 # 77810)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_215 : outer_strip_row_ok 471%Z 45072%Z (12304 # 77840)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 23%nat
           (MkOuterRow 471%Z 45072%Z (12304 # 77840)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_216 : outer_strip_row_ok 472%Z 45103%Z (12335 # 77871)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 24%nat
           (MkOuterRow 472%Z 45103%Z (12335 # 77871)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_217 : outer_strip_row_ok 473%Z 45133%Z (12365 # 77901)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 25%nat
           (MkOuterRow 473%Z 45133%Z (12365 # 77901)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_218 : outer_strip_row_ok 474%Z 45164%Z (12396 # 77932)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 26%nat
           (MkOuterRow 474%Z 45164%Z (12396 # 77932)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_219 : outer_strip_row_ok 475%Z 45194%Z (12426 # 77962)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 27%nat
           (MkOuterRow 475%Z 45194%Z (12426 # 77962)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_220 : outer_strip_row_ok 476%Z 45225%Z (12457 # 77993)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 28%nat
           (MkOuterRow 476%Z 45225%Z (12457 # 77993)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_221 : outer_strip_row_ok 477%Z 45255%Z (12487 # 78023)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 29%nat
           (MkOuterRow 477%Z 45255%Z (12487 # 78023)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_222 : outer_strip_row_ok 478%Z 45286%Z (12518 # 78054)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 30%nat
           (MkOuterRow 478%Z 45286%Z (12518 # 78054)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_223 : outer_strip_row_ok 479%Z 45317%Z (12549 # 78085)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 31%nat
           (MkOuterRow 479%Z 45317%Z (12549 # 78085)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_224 : outer_strip_row_ok 480%Z 45347%Z (12579 # 78115)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 32%nat
           (MkOuterRow 480%Z 45347%Z (12579 # 78115)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_225 : outer_strip_row_ok 481%Z 45378%Z (12610 # 78146)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 33%nat
           (MkOuterRow 481%Z 45378%Z (12610 # 78146)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_226 : outer_strip_row_ok 482%Z 45409%Z (12641 # 78177)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 34%nat
           (MkOuterRow 482%Z 45409%Z (12641 # 78177)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_227 : outer_strip_row_ok 483%Z 45440%Z (12672 # 78208)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 35%nat
           (MkOuterRow 483%Z 45440%Z (12672 # 78208)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_228 : outer_strip_row_ok 484%Z 45470%Z (12702 # 78238)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 36%nat
           (MkOuterRow 484%Z 45470%Z (12702 # 78238)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_229 : outer_strip_row_ok 485%Z 45501%Z (12733 # 78269)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 37%nat
           (MkOuterRow 485%Z 45501%Z (12733 # 78269)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_230 : outer_strip_row_ok 486%Z 45532%Z (12764 # 78300)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 38%nat
           (MkOuterRow 486%Z 45532%Z (12764 # 78300)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_231 : outer_strip_row_ok 487%Z 45563%Z (12795 # 78331)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 39%nat
           (MkOuterRow 487%Z 45563%Z (12795 # 78331)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_232 : outer_strip_row_ok 488%Z 45594%Z (12826 # 78362)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 40%nat
           (MkOuterRow 488%Z 45594%Z (12826 # 78362)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_233 : outer_strip_row_ok 489%Z 45625%Z (12857 # 78393)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 41%nat
           (MkOuterRow 489%Z 45625%Z (12857 # 78393)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_234 : outer_strip_row_ok 490%Z 45655%Z (12887 # 78423)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 42%nat
           (MkOuterRow 490%Z 45655%Z (12887 # 78423)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_235 : outer_strip_row_ok 491%Z 45686%Z (12918 # 78454)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 43%nat
           (MkOuterRow 491%Z 45686%Z (12918 # 78454)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_236 : outer_strip_row_ok 492%Z 45717%Z (12949 # 78485)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 44%nat
           (MkOuterRow 492%Z 45717%Z (12949 # 78485)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_237 : outer_strip_row_ok 493%Z 45748%Z (12980 # 78516)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 45%nat
           (MkOuterRow 493%Z 45748%Z (12980 # 78516)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_238 : outer_strip_row_ok 494%Z 45779%Z (13011 # 78547)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 46%nat
           (MkOuterRow 494%Z 45779%Z (13011 # 78547)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_239 : outer_strip_row_ok 495%Z 45810%Z (13042 # 78578)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 47%nat
           (MkOuterRow 495%Z 45810%Z (13042 # 78578)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_240 : outer_strip_row_ok 496%Z 45841%Z (13073 # 78609)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 48%nat
           (MkOuterRow 496%Z 45841%Z (13073 # 78609)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_241 : outer_strip_row_ok 497%Z 45872%Z (13104 # 78640)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 49%nat
           (MkOuterRow 497%Z 45872%Z (13104 # 78640)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_242 : outer_strip_row_ok 498%Z 45903%Z (13135 # 78671)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 50%nat
           (MkOuterRow 498%Z 45903%Z (13135 # 78671)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_243 : outer_strip_row_ok 499%Z 45934%Z (13166 # 78702)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 51%nat
           (MkOuterRow 499%Z 45934%Z (13166 # 78702)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_244 : outer_strip_row_ok 500%Z 45966%Z (13198 # 78734)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 52%nat
           (MkOuterRow 500%Z 45966%Z (13198 # 78734)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_245 : outer_strip_row_ok 501%Z 45997%Z (13229 # 78765)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 53%nat
           (MkOuterRow 501%Z 45997%Z (13229 # 78765)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_246 : outer_strip_row_ok 502%Z 46028%Z (13260 # 78796)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 54%nat
           (MkOuterRow 502%Z 46028%Z (13260 # 78796)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_247 : outer_strip_row_ok 503%Z 46059%Z (13291 # 78827)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 55%nat
           (MkOuterRow 503%Z 46059%Z (13291 # 78827)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_248 : outer_strip_row_ok 504%Z 46090%Z (13322 # 78858)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 56%nat
           (MkOuterRow 504%Z 46090%Z (13322 # 78858)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_249 : outer_strip_row_ok 505%Z 46121%Z (13353 # 78889)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 57%nat
           (MkOuterRow 505%Z 46121%Z (13353 # 78889)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_250 : outer_strip_row_ok 506%Z 46153%Z (13385 # 78921)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 58%nat
           (MkOuterRow 506%Z 46153%Z (13385 # 78921)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_251 : outer_strip_row_ok 507%Z 46184%Z (13416 # 78952)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 59%nat
           (MkOuterRow 507%Z 46184%Z (13416 # 78952)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_252 : outer_strip_row_ok 508%Z 46215%Z (13447 # 78983)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 60%nat
           (MkOuterRow 508%Z 46215%Z (13447 # 78983)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_253 : outer_strip_row_ok 509%Z 46246%Z (13478 # 79014)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 61%nat
           (MkOuterRow 509%Z 46246%Z (13478 # 79014)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_254 : outer_strip_row_ok 510%Z 46278%Z (13510 # 79046)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 62%nat
           (MkOuterRow 510%Z 46278%Z (13510 # 79046)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q1_255 : outer_strip_row_ok 511%Z 46309%Z (13541 # 79077)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q1 448%Z outer_strips_tab_1_d 63%nat
           (MkOuterRow 511%Z 46309%Z (13541 # 79077)%Q)
           outer_strips_1_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

(* ==================== Section 5. Forall assembly ==================== *)

Lemma outer_Forall_app_q1 : forall (P : outer_row -> bool) (l1 l2 : list outer_row),
  forallb P l1 = true -> forallb P l2 = true -> forallb P (l1 ++ l2) = true.
Proof.
  intros P l1. induction l1 as [| x rest IH]; intros l2 H1 H2; cbn [app forallb].
  - exact H2.
  - apply Bool.andb_true_iff in H1. destruct H1 as [Hx Hrest].
    apply (proj2 (Bool.andb_true_iff _ _)). split; [exact Hx |].
    apply IH; assumption.
(* GRADE: T *)
Qed.

Lemma outer_strips_1_chunk_a : forallb outer_row_okP_q1 outer_strips_tab_1_a = true.
Proof.
  exact (outer_check_all_forallb outer_row_check_q1 outer_row_okP_q1
           256%Z outer_strips_tab_1_a
           (fun row Hb => outer_row_ok_of_q1_check row Hb)
           outer_strips_1_chunk_a_q).
(* GRADE: C *)
Qed.

Lemma outer_strips_1_chunk_b : forallb outer_row_okP_q1 outer_strips_tab_1_b = true.
Proof.
  exact (outer_check_all_forallb outer_row_check_q1 outer_row_okP_q1
           320%Z outer_strips_tab_1_b
           (fun row Hb => outer_row_ok_of_q1_check row Hb)
           outer_strips_1_chunk_b_q).
(* GRADE: C *)
Qed.

Lemma outer_strips_1_chunk_c : forallb outer_row_okP_q1 outer_strips_tab_1_c = true.
Proof.
  exact (outer_check_all_forallb outer_row_check_q1 outer_row_okP_q1
           384%Z outer_strips_tab_1_c
           (fun row Hb => outer_row_ok_of_q1_check row Hb)
           outer_strips_1_chunk_c_q).
(* GRADE: C *)
Qed.

Lemma outer_strips_1_chunk_d : forallb outer_row_okP_q1 outer_strips_tab_1_d = true.
Proof.
  exact (outer_check_all_forallb outer_row_check_q1 outer_row_okP_q1
           448%Z outer_strips_tab_1_d
           (fun row Hb => outer_row_ok_of_q1_check row Hb)
           outer_strips_1_chunk_d_q).
(* GRADE: C *)
Qed.

Lemma outer_strips_1_check : forallb outer_row_okP_q1 outer_strips_tab_1 = true.
Proof.
  exact (outer_Forall_app_q1 outer_row_okP_q1
           ((outer_strips_tab_1_a ++ outer_strips_tab_1_b) ++ outer_strips_tab_1_c)
           outer_strips_tab_1_d
           (outer_Forall_app_q1 outer_row_okP_q1
              (outer_strips_tab_1_a ++ outer_strips_tab_1_b)
              outer_strips_tab_1_c
              (outer_Forall_app_q1 outer_row_okP_q1 outer_strips_tab_1_a
                 outer_strips_tab_1_b
                 outer_strips_1_chunk_a outer_strips_1_chunk_b)
              outer_strips_1_chunk_c)
           outer_strips_1_chunk_d).
(* GRADE: C *)
Qed.

(* ==================== Section 6. Assumption audit ==================== *)

Print Assumptions outer_div_bounds_q1.
Print Assumptions outer_norm32_up_spec_q1.
Print Assumptions outer_norm32_dn_spec_q1.
Print Assumptions outer_sq_up_spec_q1.
Print Assumptions outer_sq_dn_spec_q1.
Print Assumptions outer_pow1024_check_q1_sound.
Print Assumptions outer_row_ok_of_q1_check.
Print Assumptions outer_row_pass_of_q1_check.
Print Assumptions outer_row_ok_of_nth_q1.
Print Assumptions outer_row_pass_of_nth_q1.
Print Assumptions outer_strips_1_chunk_a_q.
Print Assumptions outer_strips_1_chunk_b_q.
Print Assumptions outer_strips_1_chunk_c_q.
Print Assumptions outer_strips_1_chunk_d_q.
Print Assumptions outer_Forall_app_q1.
Print Assumptions outer_strips_1_chunk_a.
Print Assumptions outer_strips_1_chunk_b.
Print Assumptions outer_strips_1_chunk_c.
Print Assumptions outer_strips_1_chunk_d.
Print Assumptions outer_strips_1_check.
