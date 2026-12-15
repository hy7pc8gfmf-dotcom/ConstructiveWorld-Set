(* ===================================================================== *)
(* Mission. outer-window band shard 3/4 (bands r in [512, 768)) of       *)
(*   WP-A2-2: every shard uses the A1 template's 32-bit                  *)
(*   squaring-certificate kit with FOUR single-vm_compute chunk verdicts *)
(*   and pure-logic transfers; the kit carries _q2-suffixed names so the *)
(*   four shards can be Required together collision-free.                *)
(* Data face. the 256-row triple table (r, N_r, t) with N_r =            *)
(*   floor(32768 * 2^(r/1024)) (exact integer-root regeneration;         *)
(*   N_r^1024 <= 2^(15360+r) holds by the floor criterion) and the exact *)
(*   rational t = (N_r - 32768) / (N_r + 32768); every row re-verified   *)
(*   in exact arithmetic against both conjuncts of outer_strip_row_ok,   *)
(*   the squaring certificate simulated true on all 256 rows.            *)
(* Statements. outer_row_okP_q2, outer_strips_tab_2_a/_b/_c/_d,          *)
(*   outer_strips_tab_2, the squaring-certificate kit (div_bounds_q2,    *)
(*   norm32_up/_dn_q2 + specs, sq_up/_dn_q2 + specs,                     *)
(*   outer_pow1024_check_q2 + _sound), outer_row_check_q2, the four      *)
(*   transfer lemmas, outer_strips_2_chunk_a_q/_b_q/_c_q/_d_q,           *)
(*   outer_row_ok_q2_000.._255, outer_Forall_app_q2,                     *)
(*   outer_strips_2_chunk_a/_b/_c/_d, outer_strips_2_check.              *)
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
Definition outer_row_okP_q2 (row : outer_row) : bool :=
  outer_strip_row_ok (outer_row_r row) (outer_row_Nr row) (outer_row_t row).

Definition outer_strips_tab_2_a : list outer_row :=
  MkOuterRow 512%Z 46340%Z (13572 # 79108)%Q ::
  MkOuterRow 513%Z 46372%Z (13604 # 79140)%Q ::
  MkOuterRow 514%Z 46403%Z (13635 # 79171)%Q ::
  MkOuterRow 515%Z 46435%Z (13667 # 79203)%Q ::
  MkOuterRow 516%Z 46466%Z (13698 # 79234)%Q ::
  MkOuterRow 517%Z 46498%Z (13730 # 79266)%Q ::
  MkOuterRow 518%Z 46529%Z (13761 # 79297)%Q ::
  MkOuterRow 519%Z 46561%Z (13793 # 79329)%Q ::
  MkOuterRow 520%Z 46592%Z (13824 # 79360)%Q ::
  MkOuterRow 521%Z 46624%Z (13856 # 79392)%Q ::
  MkOuterRow 522%Z 46655%Z (13887 # 79423)%Q ::
  MkOuterRow 523%Z 46687%Z (13919 # 79455)%Q ::
  MkOuterRow 524%Z 46718%Z (13950 # 79486)%Q ::
  MkOuterRow 525%Z 46750%Z (13982 # 79518)%Q ::
  MkOuterRow 526%Z 46782%Z (14014 # 79550)%Q ::
  MkOuterRow 527%Z 46813%Z (14045 # 79581)%Q ::
  MkOuterRow 528%Z 46845%Z (14077 # 79613)%Q ::
  MkOuterRow 529%Z 46877%Z (14109 # 79645)%Q ::
  MkOuterRow 530%Z 46909%Z (14141 # 79677)%Q ::
  MkOuterRow 531%Z 46940%Z (14172 # 79708)%Q ::
  MkOuterRow 532%Z 46972%Z (14204 # 79740)%Q ::
  MkOuterRow 533%Z 47004%Z (14236 # 79772)%Q ::
  MkOuterRow 534%Z 47036%Z (14268 # 79804)%Q ::
  MkOuterRow 535%Z 47068%Z (14300 # 79836)%Q ::
  MkOuterRow 536%Z 47099%Z (14331 # 79867)%Q ::
  MkOuterRow 537%Z 47131%Z (14363 # 79899)%Q ::
  MkOuterRow 538%Z 47163%Z (14395 # 79931)%Q ::
  MkOuterRow 539%Z 47195%Z (14427 # 79963)%Q ::
  MkOuterRow 540%Z 47227%Z (14459 # 79995)%Q ::
  MkOuterRow 541%Z 47259%Z (14491 # 80027)%Q ::
  MkOuterRow 542%Z 47291%Z (14523 # 80059)%Q ::
  MkOuterRow 543%Z 47323%Z (14555 # 80091)%Q ::
  MkOuterRow 544%Z 47355%Z (14587 # 80123)%Q ::
  MkOuterRow 545%Z 47387%Z (14619 # 80155)%Q ::
  MkOuterRow 546%Z 47419%Z (14651 # 80187)%Q ::
  MkOuterRow 547%Z 47451%Z (14683 # 80219)%Q ::
  MkOuterRow 548%Z 47484%Z (14716 # 80252)%Q ::
  MkOuterRow 549%Z 47516%Z (14748 # 80284)%Q ::
  MkOuterRow 550%Z 47548%Z (14780 # 80316)%Q ::
  MkOuterRow 551%Z 47580%Z (14812 # 80348)%Q ::
  MkOuterRow 552%Z 47612%Z (14844 # 80380)%Q ::
  MkOuterRow 553%Z 47645%Z (14877 # 80413)%Q ::
  MkOuterRow 554%Z 47677%Z (14909 # 80445)%Q ::
  MkOuterRow 555%Z 47709%Z (14941 # 80477)%Q ::
  MkOuterRow 556%Z 47741%Z (14973 # 80509)%Q ::
  MkOuterRow 557%Z 47774%Z (15006 # 80542)%Q ::
  MkOuterRow 558%Z 47806%Z (15038 # 80574)%Q ::
  MkOuterRow 559%Z 47838%Z (15070 # 80606)%Q ::
  MkOuterRow 560%Z 47871%Z (15103 # 80639)%Q ::
  MkOuterRow 561%Z 47903%Z (15135 # 80671)%Q ::
  MkOuterRow 562%Z 47936%Z (15168 # 80704)%Q ::
  MkOuterRow 563%Z 47968%Z (15200 # 80736)%Q ::
  MkOuterRow 564%Z 48001%Z (15233 # 80769)%Q ::
  MkOuterRow 565%Z 48033%Z (15265 # 80801)%Q ::
  MkOuterRow 566%Z 48066%Z (15298 # 80834)%Q ::
  MkOuterRow 567%Z 48098%Z (15330 # 80866)%Q ::
  MkOuterRow 568%Z 48131%Z (15363 # 80899)%Q ::
  MkOuterRow 569%Z 48163%Z (15395 # 80931)%Q ::
  MkOuterRow 570%Z 48196%Z (15428 # 80964)%Q ::
  MkOuterRow 571%Z 48229%Z (15461 # 80997)%Q ::
  MkOuterRow 572%Z 48261%Z (15493 # 81029)%Q ::
  MkOuterRow 573%Z 48294%Z (15526 # 81062)%Q ::
  MkOuterRow 574%Z 48327%Z (15559 # 81095)%Q ::
  MkOuterRow 575%Z 48359%Z (15591 # 81127)%Q ::
  nil.

Definition outer_strips_tab_2_b : list outer_row :=
  MkOuterRow 576%Z 48392%Z (15624 # 81160)%Q ::
  MkOuterRow 577%Z 48425%Z (15657 # 81193)%Q ::
  MkOuterRow 578%Z 48458%Z (15690 # 81226)%Q ::
  MkOuterRow 579%Z 48491%Z (15723 # 81259)%Q ::
  MkOuterRow 580%Z 48523%Z (15755 # 81291)%Q ::
  MkOuterRow 581%Z 48556%Z (15788 # 81324)%Q ::
  MkOuterRow 582%Z 48589%Z (15821 # 81357)%Q ::
  MkOuterRow 583%Z 48622%Z (15854 # 81390)%Q ::
  MkOuterRow 584%Z 48655%Z (15887 # 81423)%Q ::
  MkOuterRow 585%Z 48688%Z (15920 # 81456)%Q ::
  MkOuterRow 586%Z 48721%Z (15953 # 81489)%Q ::
  MkOuterRow 587%Z 48754%Z (15986 # 81522)%Q ::
  MkOuterRow 588%Z 48787%Z (16019 # 81555)%Q ::
  MkOuterRow 589%Z 48820%Z (16052 # 81588)%Q ::
  MkOuterRow 590%Z 48853%Z (16085 # 81621)%Q ::
  MkOuterRow 591%Z 48886%Z (16118 # 81654)%Q ::
  MkOuterRow 592%Z 48919%Z (16151 # 81687)%Q ::
  MkOuterRow 593%Z 48952%Z (16184 # 81720)%Q ::
  MkOuterRow 594%Z 48985%Z (16217 # 81753)%Q ::
  MkOuterRow 595%Z 49019%Z (16251 # 81787)%Q ::
  MkOuterRow 596%Z 49052%Z (16284 # 81820)%Q ::
  MkOuterRow 597%Z 49085%Z (16317 # 81853)%Q ::
  MkOuterRow 598%Z 49118%Z (16350 # 81886)%Q ::
  MkOuterRow 599%Z 49151%Z (16383 # 81919)%Q ::
  MkOuterRow 600%Z 49185%Z (16417 # 81953)%Q ::
  MkOuterRow 601%Z 49218%Z (16450 # 81986)%Q ::
  MkOuterRow 602%Z 49251%Z (16483 # 82019)%Q ::
  MkOuterRow 603%Z 49285%Z (16517 # 82053)%Q ::
  MkOuterRow 604%Z 49318%Z (16550 # 82086)%Q ::
  MkOuterRow 605%Z 49351%Z (16583 # 82119)%Q ::
  MkOuterRow 606%Z 49385%Z (16617 # 82153)%Q ::
  MkOuterRow 607%Z 49418%Z (16650 # 82186)%Q ::
  MkOuterRow 608%Z 49452%Z (16684 # 82220)%Q ::
  MkOuterRow 609%Z 49485%Z (16717 # 82253)%Q ::
  MkOuterRow 610%Z 49519%Z (16751 # 82287)%Q ::
  MkOuterRow 611%Z 49552%Z (16784 # 82320)%Q ::
  MkOuterRow 612%Z 49586%Z (16818 # 82354)%Q ::
  MkOuterRow 613%Z 49619%Z (16851 # 82387)%Q ::
  MkOuterRow 614%Z 49653%Z (16885 # 82421)%Q ::
  MkOuterRow 615%Z 49687%Z (16919 # 82455)%Q ::
  MkOuterRow 616%Z 49720%Z (16952 # 82488)%Q ::
  MkOuterRow 617%Z 49754%Z (16986 # 82522)%Q ::
  MkOuterRow 618%Z 49788%Z (17020 # 82556)%Q ::
  MkOuterRow 619%Z 49821%Z (17053 # 82589)%Q ::
  MkOuterRow 620%Z 49855%Z (17087 # 82623)%Q ::
  MkOuterRow 621%Z 49889%Z (17121 # 82657)%Q ::
  MkOuterRow 622%Z 49923%Z (17155 # 82691)%Q ::
  MkOuterRow 623%Z 49956%Z (17188 # 82724)%Q ::
  MkOuterRow 624%Z 49990%Z (17222 # 82758)%Q ::
  MkOuterRow 625%Z 50024%Z (17256 # 82792)%Q ::
  MkOuterRow 626%Z 50058%Z (17290 # 82826)%Q ::
  MkOuterRow 627%Z 50092%Z (17324 # 82860)%Q ::
  MkOuterRow 628%Z 50126%Z (17358 # 82894)%Q ::
  MkOuterRow 629%Z 50160%Z (17392 # 82928)%Q ::
  MkOuterRow 630%Z 50194%Z (17426 # 82962)%Q ::
  MkOuterRow 631%Z 50228%Z (17460 # 82996)%Q ::
  MkOuterRow 632%Z 50262%Z (17494 # 83030)%Q ::
  MkOuterRow 633%Z 50296%Z (17528 # 83064)%Q ::
  MkOuterRow 634%Z 50330%Z (17562 # 83098)%Q ::
  MkOuterRow 635%Z 50364%Z (17596 # 83132)%Q ::
  MkOuterRow 636%Z 50398%Z (17630 # 83166)%Q ::
  MkOuterRow 637%Z 50432%Z (17664 # 83200)%Q ::
  MkOuterRow 638%Z 50466%Z (17698 # 83234)%Q ::
  MkOuterRow 639%Z 50500%Z (17732 # 83268)%Q ::
  nil.

Definition outer_strips_tab_2_c : list outer_row :=
  MkOuterRow 640%Z 50535%Z (17767 # 83303)%Q ::
  MkOuterRow 641%Z 50569%Z (17801 # 83337)%Q ::
  MkOuterRow 642%Z 50603%Z (17835 # 83371)%Q ::
  MkOuterRow 643%Z 50637%Z (17869 # 83405)%Q ::
  MkOuterRow 644%Z 50672%Z (17904 # 83440)%Q ::
  MkOuterRow 645%Z 50706%Z (17938 # 83474)%Q ::
  MkOuterRow 646%Z 50740%Z (17972 # 83508)%Q ::
  MkOuterRow 647%Z 50775%Z (18007 # 83543)%Q ::
  MkOuterRow 648%Z 50809%Z (18041 # 83577)%Q ::
  MkOuterRow 649%Z 50843%Z (18075 # 83611)%Q ::
  MkOuterRow 650%Z 50878%Z (18110 # 83646)%Q ::
  MkOuterRow 651%Z 50912%Z (18144 # 83680)%Q ::
  MkOuterRow 652%Z 50947%Z (18179 # 83715)%Q ::
  MkOuterRow 653%Z 50981%Z (18213 # 83749)%Q ::
  MkOuterRow 654%Z 51016%Z (18248 # 83784)%Q ::
  MkOuterRow 655%Z 51050%Z (18282 # 83818)%Q ::
  MkOuterRow 656%Z 51085%Z (18317 # 83853)%Q ::
  MkOuterRow 657%Z 51120%Z (18352 # 83888)%Q ::
  MkOuterRow 658%Z 51154%Z (18386 # 83922)%Q ::
  MkOuterRow 659%Z 51189%Z (18421 # 83957)%Q ::
  MkOuterRow 660%Z 51223%Z (18455 # 83991)%Q ::
  MkOuterRow 661%Z 51258%Z (18490 # 84026)%Q ::
  MkOuterRow 662%Z 51293%Z (18525 # 84061)%Q ::
  MkOuterRow 663%Z 51328%Z (18560 # 84096)%Q ::
  MkOuterRow 664%Z 51362%Z (18594 # 84130)%Q ::
  MkOuterRow 665%Z 51397%Z (18629 # 84165)%Q ::
  MkOuterRow 666%Z 51432%Z (18664 # 84200)%Q ::
  MkOuterRow 667%Z 51467%Z (18699 # 84235)%Q ::
  MkOuterRow 668%Z 51502%Z (18734 # 84270)%Q ::
  MkOuterRow 669%Z 51536%Z (18768 # 84304)%Q ::
  MkOuterRow 670%Z 51571%Z (18803 # 84339)%Q ::
  MkOuterRow 671%Z 51606%Z (18838 # 84374)%Q ::
  MkOuterRow 672%Z 51641%Z (18873 # 84409)%Q ::
  MkOuterRow 673%Z 51676%Z (18908 # 84444)%Q ::
  MkOuterRow 674%Z 51711%Z (18943 # 84479)%Q ::
  MkOuterRow 675%Z 51746%Z (18978 # 84514)%Q ::
  MkOuterRow 676%Z 51781%Z (19013 # 84549)%Q ::
  MkOuterRow 677%Z 51816%Z (19048 # 84584)%Q ::
  MkOuterRow 678%Z 51851%Z (19083 # 84619)%Q ::
  MkOuterRow 679%Z 51887%Z (19119 # 84655)%Q ::
  MkOuterRow 680%Z 51922%Z (19154 # 84690)%Q ::
  MkOuterRow 681%Z 51957%Z (19189 # 84725)%Q ::
  MkOuterRow 682%Z 51992%Z (19224 # 84760)%Q ::
  MkOuterRow 683%Z 52027%Z (19259 # 84795)%Q ::
  MkOuterRow 684%Z 52062%Z (19294 # 84830)%Q ::
  MkOuterRow 685%Z 52098%Z (19330 # 84866)%Q ::
  MkOuterRow 686%Z 52133%Z (19365 # 84901)%Q ::
  MkOuterRow 687%Z 52168%Z (19400 # 84936)%Q ::
  MkOuterRow 688%Z 52204%Z (19436 # 84972)%Q ::
  MkOuterRow 689%Z 52239%Z (19471 # 85007)%Q ::
  MkOuterRow 690%Z 52274%Z (19506 # 85042)%Q ::
  MkOuterRow 691%Z 52310%Z (19542 # 85078)%Q ::
  MkOuterRow 692%Z 52345%Z (19577 # 85113)%Q ::
  MkOuterRow 693%Z 52381%Z (19613 # 85149)%Q ::
  MkOuterRow 694%Z 52416%Z (19648 # 85184)%Q ::
  MkOuterRow 695%Z 52452%Z (19684 # 85220)%Q ::
  MkOuterRow 696%Z 52487%Z (19719 # 85255)%Q ::
  MkOuterRow 697%Z 52523%Z (19755 # 85291)%Q ::
  MkOuterRow 698%Z 52558%Z (19790 # 85326)%Q ::
  MkOuterRow 699%Z 52594%Z (19826 # 85362)%Q ::
  MkOuterRow 700%Z 52629%Z (19861 # 85397)%Q ::
  MkOuterRow 701%Z 52665%Z (19897 # 85433)%Q ::
  MkOuterRow 702%Z 52701%Z (19933 # 85469)%Q ::
  MkOuterRow 703%Z 52736%Z (19968 # 85504)%Q ::
  nil.

Definition outer_strips_tab_2_d : list outer_row :=
  MkOuterRow 704%Z 52772%Z (20004 # 85540)%Q ::
  MkOuterRow 705%Z 52808%Z (20040 # 85576)%Q ::
  MkOuterRow 706%Z 52844%Z (20076 # 85612)%Q ::
  MkOuterRow 707%Z 52879%Z (20111 # 85647)%Q ::
  MkOuterRow 708%Z 52915%Z (20147 # 85683)%Q ::
  MkOuterRow 709%Z 52951%Z (20183 # 85719)%Q ::
  MkOuterRow 710%Z 52987%Z (20219 # 85755)%Q ::
  MkOuterRow 711%Z 53023%Z (20255 # 85791)%Q ::
  MkOuterRow 712%Z 53059%Z (20291 # 85827)%Q ::
  MkOuterRow 713%Z 53095%Z (20327 # 85863)%Q ::
  MkOuterRow 714%Z 53130%Z (20362 # 85898)%Q ::
  MkOuterRow 715%Z 53166%Z (20398 # 85934)%Q ::
  MkOuterRow 716%Z 53202%Z (20434 # 85970)%Q ::
  MkOuterRow 717%Z 53238%Z (20470 # 86006)%Q ::
  MkOuterRow 718%Z 53275%Z (20507 # 86043)%Q ::
  MkOuterRow 719%Z 53311%Z (20543 # 86079)%Q ::
  MkOuterRow 720%Z 53347%Z (20579 # 86115)%Q ::
  MkOuterRow 721%Z 53383%Z (20615 # 86151)%Q ::
  MkOuterRow 722%Z 53419%Z (20651 # 86187)%Q ::
  MkOuterRow 723%Z 53455%Z (20687 # 86223)%Q ::
  MkOuterRow 724%Z 53491%Z (20723 # 86259)%Q ::
  MkOuterRow 725%Z 53528%Z (20760 # 86296)%Q ::
  MkOuterRow 726%Z 53564%Z (20796 # 86332)%Q ::
  MkOuterRow 727%Z 53600%Z (20832 # 86368)%Q ::
  MkOuterRow 728%Z 53636%Z (20868 # 86404)%Q ::
  MkOuterRow 729%Z 53673%Z (20905 # 86441)%Q ::
  MkOuterRow 730%Z 53709%Z (20941 # 86477)%Q ::
  MkOuterRow 731%Z 53745%Z (20977 # 86513)%Q ::
  MkOuterRow 732%Z 53782%Z (21014 # 86550)%Q ::
  MkOuterRow 733%Z 53818%Z (21050 # 86586)%Q ::
  MkOuterRow 734%Z 53855%Z (21087 # 86623)%Q ::
  MkOuterRow 735%Z 53891%Z (21123 # 86659)%Q ::
  MkOuterRow 736%Z 53928%Z (21160 # 86696)%Q ::
  MkOuterRow 737%Z 53964%Z (21196 # 86732)%Q ::
  MkOuterRow 738%Z 54001%Z (21233 # 86769)%Q ::
  MkOuterRow 739%Z 54037%Z (21269 # 86805)%Q ::
  MkOuterRow 740%Z 54074%Z (21306 # 86842)%Q ::
  MkOuterRow 741%Z 54110%Z (21342 # 86878)%Q ::
  MkOuterRow 742%Z 54147%Z (21379 # 86915)%Q ::
  MkOuterRow 743%Z 54184%Z (21416 # 86952)%Q ::
  MkOuterRow 744%Z 54220%Z (21452 # 86988)%Q ::
  MkOuterRow 745%Z 54257%Z (21489 # 87025)%Q ::
  MkOuterRow 746%Z 54294%Z (21526 # 87062)%Q ::
  MkOuterRow 747%Z 54331%Z (21563 # 87099)%Q ::
  MkOuterRow 748%Z 54367%Z (21599 # 87135)%Q ::
  MkOuterRow 749%Z 54404%Z (21636 # 87172)%Q ::
  MkOuterRow 750%Z 54441%Z (21673 # 87209)%Q ::
  MkOuterRow 751%Z 54478%Z (21710 # 87246)%Q ::
  MkOuterRow 752%Z 54515%Z (21747 # 87283)%Q ::
  MkOuterRow 753%Z 54552%Z (21784 # 87320)%Q ::
  MkOuterRow 754%Z 54589%Z (21821 # 87357)%Q ::
  MkOuterRow 755%Z 54626%Z (21858 # 87394)%Q ::
  MkOuterRow 756%Z 54663%Z (21895 # 87431)%Q ::
  MkOuterRow 757%Z 54700%Z (21932 # 87468)%Q ::
  MkOuterRow 758%Z 54737%Z (21969 # 87505)%Q ::
  MkOuterRow 759%Z 54774%Z (22006 # 87542)%Q ::
  MkOuterRow 760%Z 54811%Z (22043 # 87579)%Q ::
  MkOuterRow 761%Z 54848%Z (22080 # 87616)%Q ::
  MkOuterRow 762%Z 54885%Z (22117 # 87653)%Q ::
  MkOuterRow 763%Z 54922%Z (22154 # 87690)%Q ::
  MkOuterRow 764%Z 54959%Z (22191 # 87727)%Q ::
  MkOuterRow 765%Z 54997%Z (22229 # 87765)%Q ::
  MkOuterRow 766%Z 55034%Z (22266 # 87802)%Q ::
  MkOuterRow 767%Z 55071%Z (22303 # 87839)%Q ::
  nil.

Definition outer_strips_tab_2 : list outer_row :=
  outer_strips_tab_2_a ++ outer_strips_tab_2_b ++
  outer_strips_tab_2_c ++ outer_strips_tab_2_d.

(* ==================== Section 1. 32-bit squaring certificates for x^1024 ==================== *)

(* Transplanted from the green A1 template cwb_wall_hstep_strip.v (renamed
   with the _q2 suffix so the four shards can be Required together without
   name collisions); the direction of the final comparison is flipped for
   the lower pin. *)

Lemma outer_div_bounds_q2 : forall x d : Z,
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

Definition outer_norm32_up_q2 (m : Z) : Z * Z :=
  let b := Z.log2 m in
  if Z.leb b 31%Z then (m, 0%Z)
  else let sh := (b - 31)%Z in ((Z.shiftr m sh + 1)%Z, sh).

Definition outer_norm32_dn_q2 (m : Z) : Z * Z :=
  let b := Z.log2 m in
  if Z.leb b 31%Z then (m, 0%Z)
  else let sh := (b - 31)%Z in (Z.shiftr m sh, sh).

Lemma outer_norm32_up_spec_q2 : forall m : Z,
  (0 <= m)%Z ->
  match outer_norm32_up_q2 m with
  | (m', sh) => (0 <= m' /\ 0 <= sh /\ m <= m' * Z.pow 2 sh)%Z
  end.
Proof.
  intros m Hm. unfold outer_norm32_up_q2. cbv zeta.
  destruct (Z.leb (Z.log2 m) 31%Z) eqn:Hb.
  - change (Z.pow 2 0) with 1%Z. lia.
  - apply Z.leb_gt in Hb.
    set (sh := (Z.log2 m - 31)%Z).
    assert (Hsh : (0 <= sh)%Z) by (unfold sh; lia).
    rewrite Z.shiftr_div_pow2 by exact Hsh.
    assert (Hp2 : (0 < Z.pow 2 sh)%Z) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.div_pos m (Z.pow 2 sh) Hm Hp2) as Hq0.
    pose proof (outer_div_bounds_q2 m (Z.pow 2 sh) Hp2) as Hdiv.
    destruct ((proj1 (Bool.andb_true_iff _ _)) (eq_of_id Hdiv)) as [_ Hhi].
    apply (proj1 (Z.ltb_lt _ _)) in Hhi.
    lia.
(* GRADE: T *)
Qed.

Lemma outer_norm32_dn_spec_q2 : forall m : Z,
  (0 <= m)%Z ->
  match outer_norm32_dn_q2 m with
  | (m', sh) => (0 <= m' /\ 0 <= sh /\ m' * Z.pow 2 sh <= m)%Z
  end.
Proof.
  intros m Hm. unfold outer_norm32_dn_q2. cbv zeta.
  destruct (Z.leb (Z.log2 m) 31%Z) eqn:Hb.
  - change (Z.pow 2 0) with 1%Z. lia.
  - apply Z.leb_gt in Hb.
    set (sh := (Z.log2 m - 31)%Z).
    assert (Hsh : (0 <= sh)%Z) by (unfold sh; lia).
    rewrite Z.shiftr_div_pow2 by exact Hsh.
    assert (Hp2 : (0 < Z.pow 2 sh)%Z) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.div_pos m (Z.pow 2 sh) Hm Hp2) as Hq0.
    pose proof (outer_div_bounds_q2 m (Z.pow 2 sh) Hp2) as Hdiv.
    destruct ((proj1 (Bool.andb_true_iff _ _)) (eq_of_id Hdiv)) as [Hlo _].
    apply (proj1 (Z.leb_le _ _)) in Hlo.
    lia.
(* GRADE: T *)
Qed.

Fixpoint outer_sq_up_q2 (k : nat) (m s : Z) : Z * Z :=
  match k with
  | O => (m, s)
  | S k' =>
      match outer_norm32_up_q2 (m * m)%Z with
      | (m', sh) => outer_sq_up_q2 k' m' (2 * s + sh)%Z
      end
  end.

Fixpoint outer_sq_dn_q2 (k : nat) (m s : Z) : Z * Z :=
  match k with
  | O => (m, s)
  | S k' =>
      match outer_norm32_dn_q2 (m * m)%Z with
      | (m', sh) => outer_sq_dn_q2 k' m' (2 * s + sh)%Z
      end
  end.

Lemma outer_sq_up_spec_q2 : forall (k : nat) (x m s : Z),
  (0 <= x)%Z -> (0 <= m)%Z -> (0 <= s)%Z -> (x <= m * Z.pow 2 s)%Z ->
  match outer_sq_up_q2 k m s with
  | (mf, sf) => (0 <= mf /\ 0 <= sf /\ Z.pow x (Z.pow 2 (Z.of_nat k)) <= mf * Z.pow 2 sf)%Z
  end.
Proof.
  induction k as [| k' IH]; intros x m s Hx Hm Hs Hle.
  - cbn [outer_sq_up_q2].
    change (Z.of_nat 0) with 0%Z.
    change (Z.pow 2 0) with 1%Z.
    rewrite Z.pow_1_r.
    split; [exact Hm | split; [exact Hs | exact Hle]].
  - cbn [outer_sq_up_q2].
    pose proof (outer_norm32_up_spec_q2 (m * m)%Z ltac:(nia)) as Hn.
    destruct (outer_norm32_up_q2 (m * m)%Z) as [m' sh] eqn:En.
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
    destruct (outer_sq_up_q2 k' m' (2 * s + sh)%Z) as [mf sf] eqn:Ef.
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

Lemma outer_sq_dn_spec_q2 : forall (k : nat) (x m s : Z),
  (0 <= x)%Z -> (0 <= m)%Z -> (0 <= s)%Z -> (m * Z.pow 2 s <= x)%Z ->
  match outer_sq_dn_q2 k m s with
  | (mf, sf) => (0 <= mf /\ 0 <= sf /\ mf * Z.pow 2 sf <= Z.pow x (Z.pow 2 (Z.of_nat k)))%Z
  end.
Proof.
  induction k as [| k' IH]; intros x m s Hx Hm Hs Hle.
  - cbn [outer_sq_dn_q2].
    change (Z.of_nat 0) with 0%Z.
    change (Z.pow 2 0) with 1%Z.
    rewrite Z.pow_1_r.
    split; [exact Hm | split; [exact Hs | exact Hle]].
  - cbn [outer_sq_dn_q2].
    pose proof (outer_norm32_dn_spec_q2 (m * m)%Z ltac:(nia)) as Hn.
    destruct (outer_norm32_dn_q2 (m * m)%Z) as [m' sh] eqn:En.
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
    destruct (outer_sq_dn_q2 k' m' (2 * s + sh)%Z) as [mf sf] eqn:Ef.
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
Definition outer_pow1024_check_q2 (r N D : Z) : bool :=
  match outer_sq_up_q2 10%nat N 0%Z, outer_sq_dn_q2 10%nat D 0%Z with
  | (mN, sN), (mD, sD) =>
      let eL := (r + sD)%Z in
      if Z.leb sN eL then Z.leb mN (Z.shiftl mD (eL - sN)%Z)
      else Z.leb (Z.shiftl mN (sN - eL)%Z) mD
  end.

Lemma outer_pow1024_check_q2_sound : forall r N D : Z,
  (0 <= r)%Z -> (0 <= N)%Z -> (0 <= D)%Z ->
  outer_pow1024_check_q2 r N D = true ->
  Id (Z.leb (Z.pow N 1024%Z) (Z.pow 2%Z r * Z.pow D 1024%Z)) true.
Proof.
  intros r N D Hr HN HD Hchk. apply id_of_eq. apply (proj2 (Z.leb_le _ _)).
  unfold outer_pow1024_check_q2 in Hchk.
  assert (HN0 : (N <= N * Z.pow 2 0)%Z) by (change (Z.pow 2 0) with 1%Z; lia).
  assert (HD0 : (D * Z.pow 2 0 <= D)%Z) by (change (Z.pow 2 0) with 1%Z; lia).
  pose proof (outer_sq_up_spec_q2 10%nat N N 0%Z HN HN ltac:(lia) HN0) as Hup.
  pose proof (outer_sq_dn_spec_q2 10%nat D D 0%Z HD HD ltac:(lia) HD0) as Hdn.
  destruct (outer_sq_up_q2 10%nat N 0%Z) as [mN sN] eqn:Eup.
  try rewrite Eup in Hup. try rewrite Eup in Hchk.
  destruct (outer_sq_dn_q2 10%nat D 0%Z) as [mD sD] eqn:Edn.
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
   leaf's outer_row_check is replaced by outer_pow1024_check_q2 ORed with
   an exact-equality fallback (r = 0 and N_r = D) kept for structural
   uniformity with shard 1 (unused on this shard: every band r >= 512 has
   strictly positive slack); the remaining conjuncts (band nonnegativity,
   the scale floor D <= N_r, the tangent Qeq pin, and the log lower bound)
   are all small-number kernel comparisons. *)
Definition outer_row_check_q2 (row : outer_row) : bool :=
  andb (Z.leb 0%Z (outer_row_r row))
       (andb (orb (outer_pow1024_check_q2 (outer_row_r row) (outer_row_Nr row) outer_D)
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

Lemma outer_row_ok_of_q2_check : forall row : outer_row,
  outer_row_check_q2 row = true ->
  outer_strip_row_ok (outer_row_r row) (outer_row_Nr row) (outer_row_t row) = true.
Proof.
  intros row Hchk. unfold outer_row_check_q2 in Hchk.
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
      exact (eq_of_id (outer_pow1024_check_q2_sound (outer_row_r row) (outer_row_Nr row) outer_D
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

Lemma outer_row_pass_of_q2_check : forall row : outer_row,
  outer_row_check_q2 row = true ->
  outer_row_pass (outer_row_r row) (outer_row_Nr row) (outer_row_t row) = true.
Proof.
  intros row Hchk. unfold outer_row_check_q2 in Hchk.
  destruct (proj1 (Bool.andb_true_iff _ _) Hchk) as [Hr_b Hrest].
  destruct (proj1 (Bool.andb_true_iff _ _) Hrest) as [Hpow_orb Hchk2].
  destruct (proj1 (Bool.andb_true_iff _ _) Hchk2) as [HDN_b Hchk3].
  destruct (proj1 (Bool.andb_true_iff _ _) Hchk3) as [Heq_b Hle_b].
  unfold outer_row_pass. apply (proj2 (Bool.andb_true_iff _ _)). split.
  - exact (outer_row_ok_of_q2_check row Hchk).
  - apply (proj2 (Bool.andb_true_iff _ _)). split; [exact HDN_b | exact Heq_b].
(* GRADE: T *)
Qed.

(* Generic nth-indexed derivations: one per target face, shared by all
   four chunks. *)
Lemma outer_row_ok_of_nth_q2 : forall (idx : Z) (tbl : list outer_row)
                                      (k : nat) (row : outer_row),
  outer_check_all outer_row_check_q2 idx tbl = true ->
  nth_error tbl k = Some row ->
  outer_strip_row_ok (outer_row_r row) (outer_row_Nr row) (outer_row_t row) = true.
Proof.
  intros idx tbl k row Hchk Hnth.
  pose proof (outer_check_all_nth outer_row_check_q2 tbl idx k row Hchk Hnth) as Hidx.
  destruct ((proj1 (Bool.andb_true_iff _ _)) (eq_of_id Hidx)) as [_ Hb].
  exact (outer_row_ok_of_q2_check row Hb).
(* GRADE: T *)
Qed.

Lemma outer_row_pass_of_nth_q2 : forall (idx : Z) (tbl : list outer_row)
                                        (k : nat) (row : outer_row),
  outer_check_all outer_row_check_q2 idx tbl = true ->
  nth_error tbl k = Some row ->
  outer_row_pass (outer_row_r row) (outer_row_Nr row) (outer_row_t row) = true.
Proof.
  intros idx tbl k row Hchk Hnth.
  pose proof (outer_check_all_nth outer_row_check_q2 tbl idx k row Hchk Hnth) as Hidx.
  destruct ((proj1 (Bool.andb_true_iff _ _)) (eq_of_id Hidx)) as [_ Hb].
  exact (outer_row_pass_of_q2_check row Hb).
(* GRADE: T *)
Qed.

(* ==================== Section 3. The four cheap chunk verdicts ==================== *)

Lemma outer_strips_2_chunk_a_q : outer_check_all outer_row_check_q2 512%Z outer_strips_tab_2_a = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Lemma outer_strips_2_chunk_b_q : outer_check_all outer_row_check_q2 576%Z outer_strips_tab_2_b = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Lemma outer_strips_2_chunk_c_q : outer_check_all outer_row_check_q2 640%Z outer_strips_tab_2_c = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Lemma outer_strips_2_chunk_d_q : outer_check_all outer_row_check_q2 704%Z outer_strips_tab_2_d = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* ==================== Section 4. The 256 named row lemmas (derived) ==================== *)

Lemma outer_row_ok_q2_000 : outer_strip_row_ok 512%Z 46340%Z (13572 # 79108)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 0%nat
           (MkOuterRow 512%Z 46340%Z (13572 # 79108)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_001 : outer_strip_row_ok 513%Z 46372%Z (13604 # 79140)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 1%nat
           (MkOuterRow 513%Z 46372%Z (13604 # 79140)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_002 : outer_strip_row_ok 514%Z 46403%Z (13635 # 79171)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 2%nat
           (MkOuterRow 514%Z 46403%Z (13635 # 79171)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_003 : outer_strip_row_ok 515%Z 46435%Z (13667 # 79203)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 3%nat
           (MkOuterRow 515%Z 46435%Z (13667 # 79203)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_004 : outer_strip_row_ok 516%Z 46466%Z (13698 # 79234)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 4%nat
           (MkOuterRow 516%Z 46466%Z (13698 # 79234)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_005 : outer_strip_row_ok 517%Z 46498%Z (13730 # 79266)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 5%nat
           (MkOuterRow 517%Z 46498%Z (13730 # 79266)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_006 : outer_strip_row_ok 518%Z 46529%Z (13761 # 79297)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 6%nat
           (MkOuterRow 518%Z 46529%Z (13761 # 79297)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_007 : outer_strip_row_ok 519%Z 46561%Z (13793 # 79329)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 7%nat
           (MkOuterRow 519%Z 46561%Z (13793 # 79329)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_008 : outer_strip_row_ok 520%Z 46592%Z (13824 # 79360)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 8%nat
           (MkOuterRow 520%Z 46592%Z (13824 # 79360)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_009 : outer_strip_row_ok 521%Z 46624%Z (13856 # 79392)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 9%nat
           (MkOuterRow 521%Z 46624%Z (13856 # 79392)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_010 : outer_strip_row_ok 522%Z 46655%Z (13887 # 79423)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 10%nat
           (MkOuterRow 522%Z 46655%Z (13887 # 79423)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_011 : outer_strip_row_ok 523%Z 46687%Z (13919 # 79455)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 11%nat
           (MkOuterRow 523%Z 46687%Z (13919 # 79455)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_012 : outer_strip_row_ok 524%Z 46718%Z (13950 # 79486)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 12%nat
           (MkOuterRow 524%Z 46718%Z (13950 # 79486)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_013 : outer_strip_row_ok 525%Z 46750%Z (13982 # 79518)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 13%nat
           (MkOuterRow 525%Z 46750%Z (13982 # 79518)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_014 : outer_strip_row_ok 526%Z 46782%Z (14014 # 79550)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 14%nat
           (MkOuterRow 526%Z 46782%Z (14014 # 79550)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_015 : outer_strip_row_ok 527%Z 46813%Z (14045 # 79581)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 15%nat
           (MkOuterRow 527%Z 46813%Z (14045 # 79581)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_016 : outer_strip_row_ok 528%Z 46845%Z (14077 # 79613)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 16%nat
           (MkOuterRow 528%Z 46845%Z (14077 # 79613)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_017 : outer_strip_row_ok 529%Z 46877%Z (14109 # 79645)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 17%nat
           (MkOuterRow 529%Z 46877%Z (14109 # 79645)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_018 : outer_strip_row_ok 530%Z 46909%Z (14141 # 79677)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 18%nat
           (MkOuterRow 530%Z 46909%Z (14141 # 79677)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_019 : outer_strip_row_ok 531%Z 46940%Z (14172 # 79708)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 19%nat
           (MkOuterRow 531%Z 46940%Z (14172 # 79708)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_020 : outer_strip_row_ok 532%Z 46972%Z (14204 # 79740)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 20%nat
           (MkOuterRow 532%Z 46972%Z (14204 # 79740)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_021 : outer_strip_row_ok 533%Z 47004%Z (14236 # 79772)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 21%nat
           (MkOuterRow 533%Z 47004%Z (14236 # 79772)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_022 : outer_strip_row_ok 534%Z 47036%Z (14268 # 79804)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 22%nat
           (MkOuterRow 534%Z 47036%Z (14268 # 79804)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_023 : outer_strip_row_ok 535%Z 47068%Z (14300 # 79836)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 23%nat
           (MkOuterRow 535%Z 47068%Z (14300 # 79836)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_024 : outer_strip_row_ok 536%Z 47099%Z (14331 # 79867)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 24%nat
           (MkOuterRow 536%Z 47099%Z (14331 # 79867)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_025 : outer_strip_row_ok 537%Z 47131%Z (14363 # 79899)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 25%nat
           (MkOuterRow 537%Z 47131%Z (14363 # 79899)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_026 : outer_strip_row_ok 538%Z 47163%Z (14395 # 79931)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 26%nat
           (MkOuterRow 538%Z 47163%Z (14395 # 79931)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_027 : outer_strip_row_ok 539%Z 47195%Z (14427 # 79963)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 27%nat
           (MkOuterRow 539%Z 47195%Z (14427 # 79963)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_028 : outer_strip_row_ok 540%Z 47227%Z (14459 # 79995)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 28%nat
           (MkOuterRow 540%Z 47227%Z (14459 # 79995)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_029 : outer_strip_row_ok 541%Z 47259%Z (14491 # 80027)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 29%nat
           (MkOuterRow 541%Z 47259%Z (14491 # 80027)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_030 : outer_strip_row_ok 542%Z 47291%Z (14523 # 80059)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 30%nat
           (MkOuterRow 542%Z 47291%Z (14523 # 80059)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_031 : outer_strip_row_ok 543%Z 47323%Z (14555 # 80091)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 31%nat
           (MkOuterRow 543%Z 47323%Z (14555 # 80091)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_032 : outer_strip_row_ok 544%Z 47355%Z (14587 # 80123)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 32%nat
           (MkOuterRow 544%Z 47355%Z (14587 # 80123)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_033 : outer_strip_row_ok 545%Z 47387%Z (14619 # 80155)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 33%nat
           (MkOuterRow 545%Z 47387%Z (14619 # 80155)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_034 : outer_strip_row_ok 546%Z 47419%Z (14651 # 80187)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 34%nat
           (MkOuterRow 546%Z 47419%Z (14651 # 80187)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_035 : outer_strip_row_ok 547%Z 47451%Z (14683 # 80219)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 35%nat
           (MkOuterRow 547%Z 47451%Z (14683 # 80219)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_036 : outer_strip_row_ok 548%Z 47484%Z (14716 # 80252)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 36%nat
           (MkOuterRow 548%Z 47484%Z (14716 # 80252)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_037 : outer_strip_row_ok 549%Z 47516%Z (14748 # 80284)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 37%nat
           (MkOuterRow 549%Z 47516%Z (14748 # 80284)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_038 : outer_strip_row_ok 550%Z 47548%Z (14780 # 80316)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 38%nat
           (MkOuterRow 550%Z 47548%Z (14780 # 80316)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_039 : outer_strip_row_ok 551%Z 47580%Z (14812 # 80348)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 39%nat
           (MkOuterRow 551%Z 47580%Z (14812 # 80348)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_040 : outer_strip_row_ok 552%Z 47612%Z (14844 # 80380)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 40%nat
           (MkOuterRow 552%Z 47612%Z (14844 # 80380)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_041 : outer_strip_row_ok 553%Z 47645%Z (14877 # 80413)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 41%nat
           (MkOuterRow 553%Z 47645%Z (14877 # 80413)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_042 : outer_strip_row_ok 554%Z 47677%Z (14909 # 80445)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 42%nat
           (MkOuterRow 554%Z 47677%Z (14909 # 80445)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_043 : outer_strip_row_ok 555%Z 47709%Z (14941 # 80477)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 43%nat
           (MkOuterRow 555%Z 47709%Z (14941 # 80477)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_044 : outer_strip_row_ok 556%Z 47741%Z (14973 # 80509)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 44%nat
           (MkOuterRow 556%Z 47741%Z (14973 # 80509)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_045 : outer_strip_row_ok 557%Z 47774%Z (15006 # 80542)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 45%nat
           (MkOuterRow 557%Z 47774%Z (15006 # 80542)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_046 : outer_strip_row_ok 558%Z 47806%Z (15038 # 80574)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 46%nat
           (MkOuterRow 558%Z 47806%Z (15038 # 80574)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_047 : outer_strip_row_ok 559%Z 47838%Z (15070 # 80606)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 47%nat
           (MkOuterRow 559%Z 47838%Z (15070 # 80606)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_048 : outer_strip_row_ok 560%Z 47871%Z (15103 # 80639)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 48%nat
           (MkOuterRow 560%Z 47871%Z (15103 # 80639)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_049 : outer_strip_row_ok 561%Z 47903%Z (15135 # 80671)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 49%nat
           (MkOuterRow 561%Z 47903%Z (15135 # 80671)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_050 : outer_strip_row_ok 562%Z 47936%Z (15168 # 80704)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 50%nat
           (MkOuterRow 562%Z 47936%Z (15168 # 80704)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_051 : outer_strip_row_ok 563%Z 47968%Z (15200 # 80736)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 51%nat
           (MkOuterRow 563%Z 47968%Z (15200 # 80736)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_052 : outer_strip_row_ok 564%Z 48001%Z (15233 # 80769)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 52%nat
           (MkOuterRow 564%Z 48001%Z (15233 # 80769)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_053 : outer_strip_row_ok 565%Z 48033%Z (15265 # 80801)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 53%nat
           (MkOuterRow 565%Z 48033%Z (15265 # 80801)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_054 : outer_strip_row_ok 566%Z 48066%Z (15298 # 80834)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 54%nat
           (MkOuterRow 566%Z 48066%Z (15298 # 80834)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_055 : outer_strip_row_ok 567%Z 48098%Z (15330 # 80866)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 55%nat
           (MkOuterRow 567%Z 48098%Z (15330 # 80866)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_056 : outer_strip_row_ok 568%Z 48131%Z (15363 # 80899)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 56%nat
           (MkOuterRow 568%Z 48131%Z (15363 # 80899)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_057 : outer_strip_row_ok 569%Z 48163%Z (15395 # 80931)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 57%nat
           (MkOuterRow 569%Z 48163%Z (15395 # 80931)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_058 : outer_strip_row_ok 570%Z 48196%Z (15428 # 80964)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 58%nat
           (MkOuterRow 570%Z 48196%Z (15428 # 80964)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_059 : outer_strip_row_ok 571%Z 48229%Z (15461 # 80997)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 59%nat
           (MkOuterRow 571%Z 48229%Z (15461 # 80997)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_060 : outer_strip_row_ok 572%Z 48261%Z (15493 # 81029)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 60%nat
           (MkOuterRow 572%Z 48261%Z (15493 # 81029)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_061 : outer_strip_row_ok 573%Z 48294%Z (15526 # 81062)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 61%nat
           (MkOuterRow 573%Z 48294%Z (15526 # 81062)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_062 : outer_strip_row_ok 574%Z 48327%Z (15559 # 81095)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 62%nat
           (MkOuterRow 574%Z 48327%Z (15559 # 81095)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_063 : outer_strip_row_ok 575%Z 48359%Z (15591 # 81127)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 512%Z outer_strips_tab_2_a 63%nat
           (MkOuterRow 575%Z 48359%Z (15591 # 81127)%Q)
           outer_strips_2_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_064 : outer_strip_row_ok 576%Z 48392%Z (15624 # 81160)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 0%nat
           (MkOuterRow 576%Z 48392%Z (15624 # 81160)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_065 : outer_strip_row_ok 577%Z 48425%Z (15657 # 81193)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 1%nat
           (MkOuterRow 577%Z 48425%Z (15657 # 81193)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_066 : outer_strip_row_ok 578%Z 48458%Z (15690 # 81226)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 2%nat
           (MkOuterRow 578%Z 48458%Z (15690 # 81226)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_067 : outer_strip_row_ok 579%Z 48491%Z (15723 # 81259)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 3%nat
           (MkOuterRow 579%Z 48491%Z (15723 # 81259)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_068 : outer_strip_row_ok 580%Z 48523%Z (15755 # 81291)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 4%nat
           (MkOuterRow 580%Z 48523%Z (15755 # 81291)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_069 : outer_strip_row_ok 581%Z 48556%Z (15788 # 81324)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 5%nat
           (MkOuterRow 581%Z 48556%Z (15788 # 81324)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_070 : outer_strip_row_ok 582%Z 48589%Z (15821 # 81357)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 6%nat
           (MkOuterRow 582%Z 48589%Z (15821 # 81357)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_071 : outer_strip_row_ok 583%Z 48622%Z (15854 # 81390)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 7%nat
           (MkOuterRow 583%Z 48622%Z (15854 # 81390)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_072 : outer_strip_row_ok 584%Z 48655%Z (15887 # 81423)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 8%nat
           (MkOuterRow 584%Z 48655%Z (15887 # 81423)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_073 : outer_strip_row_ok 585%Z 48688%Z (15920 # 81456)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 9%nat
           (MkOuterRow 585%Z 48688%Z (15920 # 81456)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_074 : outer_strip_row_ok 586%Z 48721%Z (15953 # 81489)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 10%nat
           (MkOuterRow 586%Z 48721%Z (15953 # 81489)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_075 : outer_strip_row_ok 587%Z 48754%Z (15986 # 81522)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 11%nat
           (MkOuterRow 587%Z 48754%Z (15986 # 81522)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_076 : outer_strip_row_ok 588%Z 48787%Z (16019 # 81555)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 12%nat
           (MkOuterRow 588%Z 48787%Z (16019 # 81555)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_077 : outer_strip_row_ok 589%Z 48820%Z (16052 # 81588)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 13%nat
           (MkOuterRow 589%Z 48820%Z (16052 # 81588)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_078 : outer_strip_row_ok 590%Z 48853%Z (16085 # 81621)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 14%nat
           (MkOuterRow 590%Z 48853%Z (16085 # 81621)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_079 : outer_strip_row_ok 591%Z 48886%Z (16118 # 81654)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 15%nat
           (MkOuterRow 591%Z 48886%Z (16118 # 81654)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_080 : outer_strip_row_ok 592%Z 48919%Z (16151 # 81687)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 16%nat
           (MkOuterRow 592%Z 48919%Z (16151 # 81687)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_081 : outer_strip_row_ok 593%Z 48952%Z (16184 # 81720)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 17%nat
           (MkOuterRow 593%Z 48952%Z (16184 # 81720)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_082 : outer_strip_row_ok 594%Z 48985%Z (16217 # 81753)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 18%nat
           (MkOuterRow 594%Z 48985%Z (16217 # 81753)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_083 : outer_strip_row_ok 595%Z 49019%Z (16251 # 81787)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 19%nat
           (MkOuterRow 595%Z 49019%Z (16251 # 81787)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_084 : outer_strip_row_ok 596%Z 49052%Z (16284 # 81820)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 20%nat
           (MkOuterRow 596%Z 49052%Z (16284 # 81820)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_085 : outer_strip_row_ok 597%Z 49085%Z (16317 # 81853)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 21%nat
           (MkOuterRow 597%Z 49085%Z (16317 # 81853)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_086 : outer_strip_row_ok 598%Z 49118%Z (16350 # 81886)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 22%nat
           (MkOuterRow 598%Z 49118%Z (16350 # 81886)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_087 : outer_strip_row_ok 599%Z 49151%Z (16383 # 81919)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 23%nat
           (MkOuterRow 599%Z 49151%Z (16383 # 81919)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_088 : outer_strip_row_ok 600%Z 49185%Z (16417 # 81953)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 24%nat
           (MkOuterRow 600%Z 49185%Z (16417 # 81953)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_089 : outer_strip_row_ok 601%Z 49218%Z (16450 # 81986)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 25%nat
           (MkOuterRow 601%Z 49218%Z (16450 # 81986)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_090 : outer_strip_row_ok 602%Z 49251%Z (16483 # 82019)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 26%nat
           (MkOuterRow 602%Z 49251%Z (16483 # 82019)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_091 : outer_strip_row_ok 603%Z 49285%Z (16517 # 82053)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 27%nat
           (MkOuterRow 603%Z 49285%Z (16517 # 82053)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_092 : outer_strip_row_ok 604%Z 49318%Z (16550 # 82086)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 28%nat
           (MkOuterRow 604%Z 49318%Z (16550 # 82086)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_093 : outer_strip_row_ok 605%Z 49351%Z (16583 # 82119)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 29%nat
           (MkOuterRow 605%Z 49351%Z (16583 # 82119)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_094 : outer_strip_row_ok 606%Z 49385%Z (16617 # 82153)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 30%nat
           (MkOuterRow 606%Z 49385%Z (16617 # 82153)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_095 : outer_strip_row_ok 607%Z 49418%Z (16650 # 82186)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 31%nat
           (MkOuterRow 607%Z 49418%Z (16650 # 82186)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_096 : outer_strip_row_ok 608%Z 49452%Z (16684 # 82220)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 32%nat
           (MkOuterRow 608%Z 49452%Z (16684 # 82220)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_097 : outer_strip_row_ok 609%Z 49485%Z (16717 # 82253)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 33%nat
           (MkOuterRow 609%Z 49485%Z (16717 # 82253)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_098 : outer_strip_row_ok 610%Z 49519%Z (16751 # 82287)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 34%nat
           (MkOuterRow 610%Z 49519%Z (16751 # 82287)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_099 : outer_strip_row_ok 611%Z 49552%Z (16784 # 82320)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 35%nat
           (MkOuterRow 611%Z 49552%Z (16784 # 82320)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_100 : outer_strip_row_ok 612%Z 49586%Z (16818 # 82354)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 36%nat
           (MkOuterRow 612%Z 49586%Z (16818 # 82354)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_101 : outer_strip_row_ok 613%Z 49619%Z (16851 # 82387)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 37%nat
           (MkOuterRow 613%Z 49619%Z (16851 # 82387)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_102 : outer_strip_row_ok 614%Z 49653%Z (16885 # 82421)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 38%nat
           (MkOuterRow 614%Z 49653%Z (16885 # 82421)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_103 : outer_strip_row_ok 615%Z 49687%Z (16919 # 82455)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 39%nat
           (MkOuterRow 615%Z 49687%Z (16919 # 82455)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_104 : outer_strip_row_ok 616%Z 49720%Z (16952 # 82488)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 40%nat
           (MkOuterRow 616%Z 49720%Z (16952 # 82488)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_105 : outer_strip_row_ok 617%Z 49754%Z (16986 # 82522)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 41%nat
           (MkOuterRow 617%Z 49754%Z (16986 # 82522)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_106 : outer_strip_row_ok 618%Z 49788%Z (17020 # 82556)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 42%nat
           (MkOuterRow 618%Z 49788%Z (17020 # 82556)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_107 : outer_strip_row_ok 619%Z 49821%Z (17053 # 82589)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 43%nat
           (MkOuterRow 619%Z 49821%Z (17053 # 82589)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_108 : outer_strip_row_ok 620%Z 49855%Z (17087 # 82623)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 44%nat
           (MkOuterRow 620%Z 49855%Z (17087 # 82623)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_109 : outer_strip_row_ok 621%Z 49889%Z (17121 # 82657)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 45%nat
           (MkOuterRow 621%Z 49889%Z (17121 # 82657)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_110 : outer_strip_row_ok 622%Z 49923%Z (17155 # 82691)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 46%nat
           (MkOuterRow 622%Z 49923%Z (17155 # 82691)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_111 : outer_strip_row_ok 623%Z 49956%Z (17188 # 82724)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 47%nat
           (MkOuterRow 623%Z 49956%Z (17188 # 82724)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_112 : outer_strip_row_ok 624%Z 49990%Z (17222 # 82758)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 48%nat
           (MkOuterRow 624%Z 49990%Z (17222 # 82758)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_113 : outer_strip_row_ok 625%Z 50024%Z (17256 # 82792)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 49%nat
           (MkOuterRow 625%Z 50024%Z (17256 # 82792)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_114 : outer_strip_row_ok 626%Z 50058%Z (17290 # 82826)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 50%nat
           (MkOuterRow 626%Z 50058%Z (17290 # 82826)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_115 : outer_strip_row_ok 627%Z 50092%Z (17324 # 82860)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 51%nat
           (MkOuterRow 627%Z 50092%Z (17324 # 82860)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_116 : outer_strip_row_ok 628%Z 50126%Z (17358 # 82894)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 52%nat
           (MkOuterRow 628%Z 50126%Z (17358 # 82894)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_117 : outer_strip_row_ok 629%Z 50160%Z (17392 # 82928)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 53%nat
           (MkOuterRow 629%Z 50160%Z (17392 # 82928)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_118 : outer_strip_row_ok 630%Z 50194%Z (17426 # 82962)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 54%nat
           (MkOuterRow 630%Z 50194%Z (17426 # 82962)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_119 : outer_strip_row_ok 631%Z 50228%Z (17460 # 82996)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 55%nat
           (MkOuterRow 631%Z 50228%Z (17460 # 82996)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_120 : outer_strip_row_ok 632%Z 50262%Z (17494 # 83030)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 56%nat
           (MkOuterRow 632%Z 50262%Z (17494 # 83030)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_121 : outer_strip_row_ok 633%Z 50296%Z (17528 # 83064)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 57%nat
           (MkOuterRow 633%Z 50296%Z (17528 # 83064)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_122 : outer_strip_row_ok 634%Z 50330%Z (17562 # 83098)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 58%nat
           (MkOuterRow 634%Z 50330%Z (17562 # 83098)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_123 : outer_strip_row_ok 635%Z 50364%Z (17596 # 83132)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 59%nat
           (MkOuterRow 635%Z 50364%Z (17596 # 83132)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_124 : outer_strip_row_ok 636%Z 50398%Z (17630 # 83166)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 60%nat
           (MkOuterRow 636%Z 50398%Z (17630 # 83166)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_125 : outer_strip_row_ok 637%Z 50432%Z (17664 # 83200)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 61%nat
           (MkOuterRow 637%Z 50432%Z (17664 # 83200)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_126 : outer_strip_row_ok 638%Z 50466%Z (17698 # 83234)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 62%nat
           (MkOuterRow 638%Z 50466%Z (17698 # 83234)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_127 : outer_strip_row_ok 639%Z 50500%Z (17732 # 83268)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 576%Z outer_strips_tab_2_b 63%nat
           (MkOuterRow 639%Z 50500%Z (17732 # 83268)%Q)
           outer_strips_2_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_128 : outer_strip_row_ok 640%Z 50535%Z (17767 # 83303)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 0%nat
           (MkOuterRow 640%Z 50535%Z (17767 # 83303)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_129 : outer_strip_row_ok 641%Z 50569%Z (17801 # 83337)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 1%nat
           (MkOuterRow 641%Z 50569%Z (17801 # 83337)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_130 : outer_strip_row_ok 642%Z 50603%Z (17835 # 83371)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 2%nat
           (MkOuterRow 642%Z 50603%Z (17835 # 83371)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_131 : outer_strip_row_ok 643%Z 50637%Z (17869 # 83405)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 3%nat
           (MkOuterRow 643%Z 50637%Z (17869 # 83405)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_132 : outer_strip_row_ok 644%Z 50672%Z (17904 # 83440)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 4%nat
           (MkOuterRow 644%Z 50672%Z (17904 # 83440)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_133 : outer_strip_row_ok 645%Z 50706%Z (17938 # 83474)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 5%nat
           (MkOuterRow 645%Z 50706%Z (17938 # 83474)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_134 : outer_strip_row_ok 646%Z 50740%Z (17972 # 83508)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 6%nat
           (MkOuterRow 646%Z 50740%Z (17972 # 83508)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_135 : outer_strip_row_ok 647%Z 50775%Z (18007 # 83543)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 7%nat
           (MkOuterRow 647%Z 50775%Z (18007 # 83543)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_136 : outer_strip_row_ok 648%Z 50809%Z (18041 # 83577)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 8%nat
           (MkOuterRow 648%Z 50809%Z (18041 # 83577)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_137 : outer_strip_row_ok 649%Z 50843%Z (18075 # 83611)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 9%nat
           (MkOuterRow 649%Z 50843%Z (18075 # 83611)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_138 : outer_strip_row_ok 650%Z 50878%Z (18110 # 83646)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 10%nat
           (MkOuterRow 650%Z 50878%Z (18110 # 83646)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_139 : outer_strip_row_ok 651%Z 50912%Z (18144 # 83680)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 11%nat
           (MkOuterRow 651%Z 50912%Z (18144 # 83680)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_140 : outer_strip_row_ok 652%Z 50947%Z (18179 # 83715)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 12%nat
           (MkOuterRow 652%Z 50947%Z (18179 # 83715)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_141 : outer_strip_row_ok 653%Z 50981%Z (18213 # 83749)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 13%nat
           (MkOuterRow 653%Z 50981%Z (18213 # 83749)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_142 : outer_strip_row_ok 654%Z 51016%Z (18248 # 83784)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 14%nat
           (MkOuterRow 654%Z 51016%Z (18248 # 83784)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_143 : outer_strip_row_ok 655%Z 51050%Z (18282 # 83818)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 15%nat
           (MkOuterRow 655%Z 51050%Z (18282 # 83818)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_144 : outer_strip_row_ok 656%Z 51085%Z (18317 # 83853)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 16%nat
           (MkOuterRow 656%Z 51085%Z (18317 # 83853)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_145 : outer_strip_row_ok 657%Z 51120%Z (18352 # 83888)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 17%nat
           (MkOuterRow 657%Z 51120%Z (18352 # 83888)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_146 : outer_strip_row_ok 658%Z 51154%Z (18386 # 83922)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 18%nat
           (MkOuterRow 658%Z 51154%Z (18386 # 83922)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_147 : outer_strip_row_ok 659%Z 51189%Z (18421 # 83957)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 19%nat
           (MkOuterRow 659%Z 51189%Z (18421 # 83957)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_148 : outer_strip_row_ok 660%Z 51223%Z (18455 # 83991)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 20%nat
           (MkOuterRow 660%Z 51223%Z (18455 # 83991)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_149 : outer_strip_row_ok 661%Z 51258%Z (18490 # 84026)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 21%nat
           (MkOuterRow 661%Z 51258%Z (18490 # 84026)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_150 : outer_strip_row_ok 662%Z 51293%Z (18525 # 84061)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 22%nat
           (MkOuterRow 662%Z 51293%Z (18525 # 84061)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_151 : outer_strip_row_ok 663%Z 51328%Z (18560 # 84096)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 23%nat
           (MkOuterRow 663%Z 51328%Z (18560 # 84096)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_152 : outer_strip_row_ok 664%Z 51362%Z (18594 # 84130)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 24%nat
           (MkOuterRow 664%Z 51362%Z (18594 # 84130)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_153 : outer_strip_row_ok 665%Z 51397%Z (18629 # 84165)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 25%nat
           (MkOuterRow 665%Z 51397%Z (18629 # 84165)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_154 : outer_strip_row_ok 666%Z 51432%Z (18664 # 84200)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 26%nat
           (MkOuterRow 666%Z 51432%Z (18664 # 84200)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_155 : outer_strip_row_ok 667%Z 51467%Z (18699 # 84235)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 27%nat
           (MkOuterRow 667%Z 51467%Z (18699 # 84235)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_156 : outer_strip_row_ok 668%Z 51502%Z (18734 # 84270)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 28%nat
           (MkOuterRow 668%Z 51502%Z (18734 # 84270)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_157 : outer_strip_row_ok 669%Z 51536%Z (18768 # 84304)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 29%nat
           (MkOuterRow 669%Z 51536%Z (18768 # 84304)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_158 : outer_strip_row_ok 670%Z 51571%Z (18803 # 84339)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 30%nat
           (MkOuterRow 670%Z 51571%Z (18803 # 84339)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_159 : outer_strip_row_ok 671%Z 51606%Z (18838 # 84374)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 31%nat
           (MkOuterRow 671%Z 51606%Z (18838 # 84374)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_160 : outer_strip_row_ok 672%Z 51641%Z (18873 # 84409)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 32%nat
           (MkOuterRow 672%Z 51641%Z (18873 # 84409)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_161 : outer_strip_row_ok 673%Z 51676%Z (18908 # 84444)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 33%nat
           (MkOuterRow 673%Z 51676%Z (18908 # 84444)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_162 : outer_strip_row_ok 674%Z 51711%Z (18943 # 84479)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 34%nat
           (MkOuterRow 674%Z 51711%Z (18943 # 84479)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_163 : outer_strip_row_ok 675%Z 51746%Z (18978 # 84514)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 35%nat
           (MkOuterRow 675%Z 51746%Z (18978 # 84514)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_164 : outer_strip_row_ok 676%Z 51781%Z (19013 # 84549)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 36%nat
           (MkOuterRow 676%Z 51781%Z (19013 # 84549)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_165 : outer_strip_row_ok 677%Z 51816%Z (19048 # 84584)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 37%nat
           (MkOuterRow 677%Z 51816%Z (19048 # 84584)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_166 : outer_strip_row_ok 678%Z 51851%Z (19083 # 84619)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 38%nat
           (MkOuterRow 678%Z 51851%Z (19083 # 84619)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_167 : outer_strip_row_ok 679%Z 51887%Z (19119 # 84655)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 39%nat
           (MkOuterRow 679%Z 51887%Z (19119 # 84655)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_168 : outer_strip_row_ok 680%Z 51922%Z (19154 # 84690)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 40%nat
           (MkOuterRow 680%Z 51922%Z (19154 # 84690)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_169 : outer_strip_row_ok 681%Z 51957%Z (19189 # 84725)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 41%nat
           (MkOuterRow 681%Z 51957%Z (19189 # 84725)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_170 : outer_strip_row_ok 682%Z 51992%Z (19224 # 84760)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 42%nat
           (MkOuterRow 682%Z 51992%Z (19224 # 84760)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_171 : outer_strip_row_ok 683%Z 52027%Z (19259 # 84795)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 43%nat
           (MkOuterRow 683%Z 52027%Z (19259 # 84795)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_172 : outer_strip_row_ok 684%Z 52062%Z (19294 # 84830)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 44%nat
           (MkOuterRow 684%Z 52062%Z (19294 # 84830)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_173 : outer_strip_row_ok 685%Z 52098%Z (19330 # 84866)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 45%nat
           (MkOuterRow 685%Z 52098%Z (19330 # 84866)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_174 : outer_strip_row_ok 686%Z 52133%Z (19365 # 84901)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 46%nat
           (MkOuterRow 686%Z 52133%Z (19365 # 84901)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_175 : outer_strip_row_ok 687%Z 52168%Z (19400 # 84936)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 47%nat
           (MkOuterRow 687%Z 52168%Z (19400 # 84936)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_176 : outer_strip_row_ok 688%Z 52204%Z (19436 # 84972)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 48%nat
           (MkOuterRow 688%Z 52204%Z (19436 # 84972)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_177 : outer_strip_row_ok 689%Z 52239%Z (19471 # 85007)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 49%nat
           (MkOuterRow 689%Z 52239%Z (19471 # 85007)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_178 : outer_strip_row_ok 690%Z 52274%Z (19506 # 85042)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 50%nat
           (MkOuterRow 690%Z 52274%Z (19506 # 85042)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_179 : outer_strip_row_ok 691%Z 52310%Z (19542 # 85078)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 51%nat
           (MkOuterRow 691%Z 52310%Z (19542 # 85078)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_180 : outer_strip_row_ok 692%Z 52345%Z (19577 # 85113)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 52%nat
           (MkOuterRow 692%Z 52345%Z (19577 # 85113)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_181 : outer_strip_row_ok 693%Z 52381%Z (19613 # 85149)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 53%nat
           (MkOuterRow 693%Z 52381%Z (19613 # 85149)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_182 : outer_strip_row_ok 694%Z 52416%Z (19648 # 85184)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 54%nat
           (MkOuterRow 694%Z 52416%Z (19648 # 85184)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_183 : outer_strip_row_ok 695%Z 52452%Z (19684 # 85220)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 55%nat
           (MkOuterRow 695%Z 52452%Z (19684 # 85220)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_184 : outer_strip_row_ok 696%Z 52487%Z (19719 # 85255)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 56%nat
           (MkOuterRow 696%Z 52487%Z (19719 # 85255)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_185 : outer_strip_row_ok 697%Z 52523%Z (19755 # 85291)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 57%nat
           (MkOuterRow 697%Z 52523%Z (19755 # 85291)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_186 : outer_strip_row_ok 698%Z 52558%Z (19790 # 85326)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 58%nat
           (MkOuterRow 698%Z 52558%Z (19790 # 85326)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_187 : outer_strip_row_ok 699%Z 52594%Z (19826 # 85362)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 59%nat
           (MkOuterRow 699%Z 52594%Z (19826 # 85362)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_188 : outer_strip_row_ok 700%Z 52629%Z (19861 # 85397)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 60%nat
           (MkOuterRow 700%Z 52629%Z (19861 # 85397)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_189 : outer_strip_row_ok 701%Z 52665%Z (19897 # 85433)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 61%nat
           (MkOuterRow 701%Z 52665%Z (19897 # 85433)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_190 : outer_strip_row_ok 702%Z 52701%Z (19933 # 85469)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 62%nat
           (MkOuterRow 702%Z 52701%Z (19933 # 85469)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_191 : outer_strip_row_ok 703%Z 52736%Z (19968 # 85504)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 640%Z outer_strips_tab_2_c 63%nat
           (MkOuterRow 703%Z 52736%Z (19968 # 85504)%Q)
           outer_strips_2_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_192 : outer_strip_row_ok 704%Z 52772%Z (20004 # 85540)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 0%nat
           (MkOuterRow 704%Z 52772%Z (20004 # 85540)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_193 : outer_strip_row_ok 705%Z 52808%Z (20040 # 85576)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 1%nat
           (MkOuterRow 705%Z 52808%Z (20040 # 85576)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_194 : outer_strip_row_ok 706%Z 52844%Z (20076 # 85612)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 2%nat
           (MkOuterRow 706%Z 52844%Z (20076 # 85612)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_195 : outer_strip_row_ok 707%Z 52879%Z (20111 # 85647)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 3%nat
           (MkOuterRow 707%Z 52879%Z (20111 # 85647)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_196 : outer_strip_row_ok 708%Z 52915%Z (20147 # 85683)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 4%nat
           (MkOuterRow 708%Z 52915%Z (20147 # 85683)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_197 : outer_strip_row_ok 709%Z 52951%Z (20183 # 85719)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 5%nat
           (MkOuterRow 709%Z 52951%Z (20183 # 85719)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_198 : outer_strip_row_ok 710%Z 52987%Z (20219 # 85755)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 6%nat
           (MkOuterRow 710%Z 52987%Z (20219 # 85755)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_199 : outer_strip_row_ok 711%Z 53023%Z (20255 # 85791)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 7%nat
           (MkOuterRow 711%Z 53023%Z (20255 # 85791)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_200 : outer_strip_row_ok 712%Z 53059%Z (20291 # 85827)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 8%nat
           (MkOuterRow 712%Z 53059%Z (20291 # 85827)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_201 : outer_strip_row_ok 713%Z 53095%Z (20327 # 85863)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 9%nat
           (MkOuterRow 713%Z 53095%Z (20327 # 85863)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_202 : outer_strip_row_ok 714%Z 53130%Z (20362 # 85898)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 10%nat
           (MkOuterRow 714%Z 53130%Z (20362 # 85898)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_203 : outer_strip_row_ok 715%Z 53166%Z (20398 # 85934)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 11%nat
           (MkOuterRow 715%Z 53166%Z (20398 # 85934)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_204 : outer_strip_row_ok 716%Z 53202%Z (20434 # 85970)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 12%nat
           (MkOuterRow 716%Z 53202%Z (20434 # 85970)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_205 : outer_strip_row_ok 717%Z 53238%Z (20470 # 86006)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 13%nat
           (MkOuterRow 717%Z 53238%Z (20470 # 86006)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_206 : outer_strip_row_ok 718%Z 53275%Z (20507 # 86043)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 14%nat
           (MkOuterRow 718%Z 53275%Z (20507 # 86043)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_207 : outer_strip_row_ok 719%Z 53311%Z (20543 # 86079)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 15%nat
           (MkOuterRow 719%Z 53311%Z (20543 # 86079)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_208 : outer_strip_row_ok 720%Z 53347%Z (20579 # 86115)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 16%nat
           (MkOuterRow 720%Z 53347%Z (20579 # 86115)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_209 : outer_strip_row_ok 721%Z 53383%Z (20615 # 86151)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 17%nat
           (MkOuterRow 721%Z 53383%Z (20615 # 86151)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_210 : outer_strip_row_ok 722%Z 53419%Z (20651 # 86187)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 18%nat
           (MkOuterRow 722%Z 53419%Z (20651 # 86187)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_211 : outer_strip_row_ok 723%Z 53455%Z (20687 # 86223)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 19%nat
           (MkOuterRow 723%Z 53455%Z (20687 # 86223)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_212 : outer_strip_row_ok 724%Z 53491%Z (20723 # 86259)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 20%nat
           (MkOuterRow 724%Z 53491%Z (20723 # 86259)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_213 : outer_strip_row_ok 725%Z 53528%Z (20760 # 86296)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 21%nat
           (MkOuterRow 725%Z 53528%Z (20760 # 86296)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_214 : outer_strip_row_ok 726%Z 53564%Z (20796 # 86332)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 22%nat
           (MkOuterRow 726%Z 53564%Z (20796 # 86332)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_215 : outer_strip_row_ok 727%Z 53600%Z (20832 # 86368)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 23%nat
           (MkOuterRow 727%Z 53600%Z (20832 # 86368)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_216 : outer_strip_row_ok 728%Z 53636%Z (20868 # 86404)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 24%nat
           (MkOuterRow 728%Z 53636%Z (20868 # 86404)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_217 : outer_strip_row_ok 729%Z 53673%Z (20905 # 86441)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 25%nat
           (MkOuterRow 729%Z 53673%Z (20905 # 86441)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_218 : outer_strip_row_ok 730%Z 53709%Z (20941 # 86477)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 26%nat
           (MkOuterRow 730%Z 53709%Z (20941 # 86477)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_219 : outer_strip_row_ok 731%Z 53745%Z (20977 # 86513)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 27%nat
           (MkOuterRow 731%Z 53745%Z (20977 # 86513)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_220 : outer_strip_row_ok 732%Z 53782%Z (21014 # 86550)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 28%nat
           (MkOuterRow 732%Z 53782%Z (21014 # 86550)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_221 : outer_strip_row_ok 733%Z 53818%Z (21050 # 86586)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 29%nat
           (MkOuterRow 733%Z 53818%Z (21050 # 86586)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_222 : outer_strip_row_ok 734%Z 53855%Z (21087 # 86623)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 30%nat
           (MkOuterRow 734%Z 53855%Z (21087 # 86623)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_223 : outer_strip_row_ok 735%Z 53891%Z (21123 # 86659)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 31%nat
           (MkOuterRow 735%Z 53891%Z (21123 # 86659)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_224 : outer_strip_row_ok 736%Z 53928%Z (21160 # 86696)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 32%nat
           (MkOuterRow 736%Z 53928%Z (21160 # 86696)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_225 : outer_strip_row_ok 737%Z 53964%Z (21196 # 86732)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 33%nat
           (MkOuterRow 737%Z 53964%Z (21196 # 86732)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_226 : outer_strip_row_ok 738%Z 54001%Z (21233 # 86769)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 34%nat
           (MkOuterRow 738%Z 54001%Z (21233 # 86769)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_227 : outer_strip_row_ok 739%Z 54037%Z (21269 # 86805)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 35%nat
           (MkOuterRow 739%Z 54037%Z (21269 # 86805)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_228 : outer_strip_row_ok 740%Z 54074%Z (21306 # 86842)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 36%nat
           (MkOuterRow 740%Z 54074%Z (21306 # 86842)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_229 : outer_strip_row_ok 741%Z 54110%Z (21342 # 86878)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 37%nat
           (MkOuterRow 741%Z 54110%Z (21342 # 86878)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_230 : outer_strip_row_ok 742%Z 54147%Z (21379 # 86915)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 38%nat
           (MkOuterRow 742%Z 54147%Z (21379 # 86915)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_231 : outer_strip_row_ok 743%Z 54184%Z (21416 # 86952)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 39%nat
           (MkOuterRow 743%Z 54184%Z (21416 # 86952)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_232 : outer_strip_row_ok 744%Z 54220%Z (21452 # 86988)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 40%nat
           (MkOuterRow 744%Z 54220%Z (21452 # 86988)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_233 : outer_strip_row_ok 745%Z 54257%Z (21489 # 87025)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 41%nat
           (MkOuterRow 745%Z 54257%Z (21489 # 87025)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_234 : outer_strip_row_ok 746%Z 54294%Z (21526 # 87062)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 42%nat
           (MkOuterRow 746%Z 54294%Z (21526 # 87062)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_235 : outer_strip_row_ok 747%Z 54331%Z (21563 # 87099)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 43%nat
           (MkOuterRow 747%Z 54331%Z (21563 # 87099)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_236 : outer_strip_row_ok 748%Z 54367%Z (21599 # 87135)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 44%nat
           (MkOuterRow 748%Z 54367%Z (21599 # 87135)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_237 : outer_strip_row_ok 749%Z 54404%Z (21636 # 87172)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 45%nat
           (MkOuterRow 749%Z 54404%Z (21636 # 87172)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_238 : outer_strip_row_ok 750%Z 54441%Z (21673 # 87209)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 46%nat
           (MkOuterRow 750%Z 54441%Z (21673 # 87209)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_239 : outer_strip_row_ok 751%Z 54478%Z (21710 # 87246)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 47%nat
           (MkOuterRow 751%Z 54478%Z (21710 # 87246)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_240 : outer_strip_row_ok 752%Z 54515%Z (21747 # 87283)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 48%nat
           (MkOuterRow 752%Z 54515%Z (21747 # 87283)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_241 : outer_strip_row_ok 753%Z 54552%Z (21784 # 87320)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 49%nat
           (MkOuterRow 753%Z 54552%Z (21784 # 87320)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_242 : outer_strip_row_ok 754%Z 54589%Z (21821 # 87357)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 50%nat
           (MkOuterRow 754%Z 54589%Z (21821 # 87357)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_243 : outer_strip_row_ok 755%Z 54626%Z (21858 # 87394)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 51%nat
           (MkOuterRow 755%Z 54626%Z (21858 # 87394)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_244 : outer_strip_row_ok 756%Z 54663%Z (21895 # 87431)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 52%nat
           (MkOuterRow 756%Z 54663%Z (21895 # 87431)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_245 : outer_strip_row_ok 757%Z 54700%Z (21932 # 87468)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 53%nat
           (MkOuterRow 757%Z 54700%Z (21932 # 87468)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_246 : outer_strip_row_ok 758%Z 54737%Z (21969 # 87505)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 54%nat
           (MkOuterRow 758%Z 54737%Z (21969 # 87505)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_247 : outer_strip_row_ok 759%Z 54774%Z (22006 # 87542)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 55%nat
           (MkOuterRow 759%Z 54774%Z (22006 # 87542)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_248 : outer_strip_row_ok 760%Z 54811%Z (22043 # 87579)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 56%nat
           (MkOuterRow 760%Z 54811%Z (22043 # 87579)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_249 : outer_strip_row_ok 761%Z 54848%Z (22080 # 87616)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 57%nat
           (MkOuterRow 761%Z 54848%Z (22080 # 87616)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_250 : outer_strip_row_ok 762%Z 54885%Z (22117 # 87653)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 58%nat
           (MkOuterRow 762%Z 54885%Z (22117 # 87653)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_251 : outer_strip_row_ok 763%Z 54922%Z (22154 # 87690)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 59%nat
           (MkOuterRow 763%Z 54922%Z (22154 # 87690)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_252 : outer_strip_row_ok 764%Z 54959%Z (22191 # 87727)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 60%nat
           (MkOuterRow 764%Z 54959%Z (22191 # 87727)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_253 : outer_strip_row_ok 765%Z 54997%Z (22229 # 87765)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 61%nat
           (MkOuterRow 765%Z 54997%Z (22229 # 87765)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_254 : outer_strip_row_ok 766%Z 55034%Z (22266 # 87802)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 62%nat
           (MkOuterRow 766%Z 55034%Z (22266 # 87802)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q2_255 : outer_strip_row_ok 767%Z 55071%Z (22303 # 87839)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q2 704%Z outer_strips_tab_2_d 63%nat
           (MkOuterRow 767%Z 55071%Z (22303 # 87839)%Q)
           outer_strips_2_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

(* ==================== Section 5. Forall assembly ==================== *)

Lemma outer_Forall_app_q2 : forall (P : outer_row -> bool) (l1 l2 : list outer_row),
  forallb P l1 = true -> forallb P l2 = true -> forallb P (l1 ++ l2) = true.
Proof.
  intros P l1. induction l1 as [| x rest IH]; intros l2 H1 H2; cbn [app forallb].
  - exact H2.
  - apply Bool.andb_true_iff in H1. destruct H1 as [Hx Hrest].
    apply (proj2 (Bool.andb_true_iff _ _)). split; [exact Hx |].
    apply IH; assumption.
(* GRADE: T *)
Qed.

Lemma outer_strips_2_chunk_a : forallb outer_row_okP_q2 outer_strips_tab_2_a = true.
Proof.
  exact (outer_check_all_forallb outer_row_check_q2 outer_row_okP_q2
           512%Z outer_strips_tab_2_a
           (fun row Hb => outer_row_ok_of_q2_check row Hb)
           outer_strips_2_chunk_a_q).
(* GRADE: C *)
Qed.

Lemma outer_strips_2_chunk_b : forallb outer_row_okP_q2 outer_strips_tab_2_b = true.
Proof.
  exact (outer_check_all_forallb outer_row_check_q2 outer_row_okP_q2
           576%Z outer_strips_tab_2_b
           (fun row Hb => outer_row_ok_of_q2_check row Hb)
           outer_strips_2_chunk_b_q).
(* GRADE: C *)
Qed.

Lemma outer_strips_2_chunk_c : forallb outer_row_okP_q2 outer_strips_tab_2_c = true.
Proof.
  exact (outer_check_all_forallb outer_row_check_q2 outer_row_okP_q2
           640%Z outer_strips_tab_2_c
           (fun row Hb => outer_row_ok_of_q2_check row Hb)
           outer_strips_2_chunk_c_q).
(* GRADE: C *)
Qed.

Lemma outer_strips_2_chunk_d : forallb outer_row_okP_q2 outer_strips_tab_2_d = true.
Proof.
  exact (outer_check_all_forallb outer_row_check_q2 outer_row_okP_q2
           704%Z outer_strips_tab_2_d
           (fun row Hb => outer_row_ok_of_q2_check row Hb)
           outer_strips_2_chunk_d_q).
(* GRADE: C *)
Qed.

Lemma outer_strips_2_check : forallb outer_row_okP_q2 outer_strips_tab_2 = true.
Proof.
  exact (outer_Forall_app_q2 outer_row_okP_q2
           ((outer_strips_tab_2_a ++ outer_strips_tab_2_b) ++ outer_strips_tab_2_c)
           outer_strips_tab_2_d
           (outer_Forall_app_q2 outer_row_okP_q2
              (outer_strips_tab_2_a ++ outer_strips_tab_2_b)
              outer_strips_tab_2_c
              (outer_Forall_app_q2 outer_row_okP_q2 outer_strips_tab_2_a
                 outer_strips_tab_2_b
                 outer_strips_2_chunk_a outer_strips_2_chunk_b)
              outer_strips_2_chunk_c)
           outer_strips_2_chunk_d).
(* GRADE: C *)
Qed.

(* ==================== Section 6. Assumption audit ==================== *)

Print Assumptions outer_div_bounds_q2.
Print Assumptions outer_norm32_up_spec_q2.
Print Assumptions outer_norm32_dn_spec_q2.
Print Assumptions outer_sq_up_spec_q2.
Print Assumptions outer_sq_dn_spec_q2.
Print Assumptions outer_pow1024_check_q2_sound.
Print Assumptions outer_row_ok_of_q2_check.
Print Assumptions outer_row_pass_of_q2_check.
Print Assumptions outer_row_ok_of_nth_q2.
Print Assumptions outer_row_pass_of_nth_q2.
Print Assumptions outer_strips_2_chunk_a_q.
Print Assumptions outer_strips_2_chunk_b_q.
Print Assumptions outer_strips_2_chunk_c_q.
Print Assumptions outer_strips_2_chunk_d_q.
Print Assumptions outer_Forall_app_q2.
Print Assumptions outer_strips_2_chunk_a.
Print Assumptions outer_strips_2_chunk_b.
Print Assumptions outer_strips_2_chunk_c.
Print Assumptions outer_strips_2_chunk_d.
Print Assumptions outer_strips_2_check.
