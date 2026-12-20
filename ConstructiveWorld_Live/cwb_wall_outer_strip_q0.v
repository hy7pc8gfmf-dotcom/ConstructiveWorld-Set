(* ===================================================================== *)
(* File        : cwb_wall_outer_strip_q0.v                               *)
(* Mission. outer-window band shard 1/4 (bands r in [0, 256)) of         *)
(*   WP-A2-2: every shard uses the A1 template's 32-bit                  *)
(*   squaring-certificate kit with FOUR single-vm_compute chunk verdicts *)
(*   and pure-logic transfers; the kit carries unsuffixed names so the   *)
(*   four shards can be Required together collision-free.                *)
(* Data face. the 256-row triple table (r, N_r, t) with N_r =            *)
(*   floor(32768 * 2^(r/1024)) (exact integer-root regeneration;         *)
(*   N_r^1024 <= 2^(15360+r) holds by the floor criterion) and the exact *)
(*   rational t = (N_r - 32768) / (N_r + 32768); every row re-verified   *)
(*   in exact arithmetic against both conjuncts of outer_strip_row_ok.   *)
(* Statements. outer_row_okP, outer_strips_tab_0_a/_b/_c/_d,             *)
(*   outer_strips_tab_0, the squaring-certificate kit (outer_div_bounds, *)
(*   outer_norm32_up/_dn + specs, outer_sq_up/_dn + specs,               *)
(*   outer_pow1024_check + _sound), outer_row_check_q0, the four         *)
(*   transfer lemmas, outer_strips_0_chunk_a_q/_b_q/_c_q/_d_q,           *)
(*   outer_row_ok_q0_000.._255, outer_Forall_app,                        *)
(*   outer_strips_0_chunk_a/_b/_c/_d, outer_strips_0_check.              *)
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
Definition outer_row_okP (row : outer_row) : bool :=
  outer_strip_row_ok (outer_row_r row) (outer_row_Nr row) (outer_row_t row).

Definition outer_strips_tab_0_a : list outer_row :=
  MkOuterRow 0%Z 32768%Z (0 # 65536)%Q ::
  MkOuterRow 1%Z 32790%Z (22 # 65558)%Q ::
  MkOuterRow 2%Z 32812%Z (44 # 65580)%Q ::
  MkOuterRow 3%Z 32834%Z (66 # 65602)%Q ::
  MkOuterRow 4%Z 32856%Z (88 # 65624)%Q ::
  MkOuterRow 5%Z 32879%Z (111 # 65647)%Q ::
  MkOuterRow 6%Z 32901%Z (133 # 65669)%Q ::
  MkOuterRow 7%Z 32923%Z (155 # 65691)%Q ::
  MkOuterRow 8%Z 32945%Z (177 # 65713)%Q ::
  MkOuterRow 9%Z 32968%Z (200 # 65736)%Q ::
  MkOuterRow 10%Z 32990%Z (222 # 65758)%Q ::
  MkOuterRow 11%Z 33012%Z (244 # 65780)%Q ::
  MkOuterRow 12%Z 33035%Z (267 # 65803)%Q ::
  MkOuterRow 13%Z 33057%Z (289 # 65825)%Q ::
  MkOuterRow 14%Z 33080%Z (312 # 65848)%Q ::
  MkOuterRow 15%Z 33102%Z (334 # 65870)%Q ::
  MkOuterRow 16%Z 33124%Z (356 # 65892)%Q ::
  MkOuterRow 17%Z 33147%Z (379 # 65915)%Q ::
  MkOuterRow 18%Z 33169%Z (401 # 65937)%Q ::
  MkOuterRow 19%Z 33192%Z (424 # 65960)%Q ::
  MkOuterRow 20%Z 33214%Z (446 # 65982)%Q ::
  MkOuterRow 21%Z 33237%Z (469 # 66005)%Q ::
  MkOuterRow 22%Z 33259%Z (491 # 66027)%Q ::
  MkOuterRow 23%Z 33282%Z (514 # 66050)%Q ::
  MkOuterRow 24%Z 33304%Z (536 # 66072)%Q ::
  MkOuterRow 25%Z 33327%Z (559 # 66095)%Q ::
  MkOuterRow 26%Z 33349%Z (581 # 66117)%Q ::
  MkOuterRow 27%Z 33372%Z (604 # 66140)%Q ::
  MkOuterRow 28%Z 33394%Z (626 # 66162)%Q ::
  MkOuterRow 29%Z 33417%Z (649 # 66185)%Q ::
  MkOuterRow 30%Z 33440%Z (672 # 66208)%Q ::
  MkOuterRow 31%Z 33462%Z (694 # 66230)%Q ::
  MkOuterRow 32%Z 33485%Z (717 # 66253)%Q ::
  MkOuterRow 33%Z 33508%Z (740 # 66276)%Q ::
  MkOuterRow 34%Z 33530%Z (762 # 66298)%Q ::
  MkOuterRow 35%Z 33553%Z (785 # 66321)%Q ::
  MkOuterRow 36%Z 33576%Z (808 # 66344)%Q ::
  MkOuterRow 37%Z 33599%Z (831 # 66367)%Q ::
  MkOuterRow 38%Z 33621%Z (853 # 66389)%Q ::
  MkOuterRow 39%Z 33644%Z (876 # 66412)%Q ::
  MkOuterRow 40%Z 33667%Z (899 # 66435)%Q ::
  MkOuterRow 41%Z 33690%Z (922 # 66458)%Q ::
  MkOuterRow 42%Z 33712%Z (944 # 66480)%Q ::
  MkOuterRow 43%Z 33735%Z (967 # 66503)%Q ::
  MkOuterRow 44%Z 33758%Z (990 # 66526)%Q ::
  MkOuterRow 45%Z 33781%Z (1013 # 66549)%Q ::
  MkOuterRow 46%Z 33804%Z (1036 # 66572)%Q ::
  MkOuterRow 47%Z 33827%Z (1059 # 66595)%Q ::
  MkOuterRow 48%Z 33850%Z (1082 # 66618)%Q ::
  MkOuterRow 49%Z 33873%Z (1105 # 66641)%Q ::
  MkOuterRow 50%Z 33896%Z (1128 # 66664)%Q ::
  MkOuterRow 51%Z 33918%Z (1150 # 66686)%Q ::
  MkOuterRow 52%Z 33941%Z (1173 # 66709)%Q ::
  MkOuterRow 53%Z 33964%Z (1196 # 66732)%Q ::
  MkOuterRow 54%Z 33987%Z (1219 # 66755)%Q ::
  MkOuterRow 55%Z 34010%Z (1242 # 66778)%Q ::
  MkOuterRow 56%Z 34033%Z (1265 # 66801)%Q ::
  MkOuterRow 57%Z 34057%Z (1289 # 66825)%Q ::
  MkOuterRow 58%Z 34080%Z (1312 # 66848)%Q ::
  MkOuterRow 59%Z 34103%Z (1335 # 66871)%Q ::
  MkOuterRow 60%Z 34126%Z (1358 # 66894)%Q ::
  MkOuterRow 61%Z 34149%Z (1381 # 66917)%Q ::
  MkOuterRow 62%Z 34172%Z (1404 # 66940)%Q ::
  MkOuterRow 63%Z 34195%Z (1427 # 66963)%Q ::
  nil.

Definition outer_strips_tab_0_b : list outer_row :=
  MkOuterRow 64%Z 34218%Z (1450 # 66986)%Q ::
  MkOuterRow 65%Z 34241%Z (1473 # 67009)%Q ::
  MkOuterRow 66%Z 34265%Z (1497 # 67033)%Q ::
  MkOuterRow 67%Z 34288%Z (1520 # 67056)%Q ::
  MkOuterRow 68%Z 34311%Z (1543 # 67079)%Q ::
  MkOuterRow 69%Z 34334%Z (1566 # 67102)%Q ::
  MkOuterRow 70%Z 34358%Z (1590 # 67126)%Q ::
  MkOuterRow 71%Z 34381%Z (1613 # 67149)%Q ::
  MkOuterRow 72%Z 34404%Z (1636 # 67172)%Q ::
  MkOuterRow 73%Z 34427%Z (1659 # 67195)%Q ::
  MkOuterRow 74%Z 34451%Z (1683 # 67219)%Q ::
  MkOuterRow 75%Z 34474%Z (1706 # 67242)%Q ::
  MkOuterRow 76%Z 34497%Z (1729 # 67265)%Q ::
  MkOuterRow 77%Z 34521%Z (1753 # 67289)%Q ::
  MkOuterRow 78%Z 34544%Z (1776 # 67312)%Q ::
  MkOuterRow 79%Z 34567%Z (1799 # 67335)%Q ::
  MkOuterRow 80%Z 34591%Z (1823 # 67359)%Q ::
  MkOuterRow 81%Z 34614%Z (1846 # 67382)%Q ::
  MkOuterRow 82%Z 34638%Z (1870 # 67406)%Q ::
  MkOuterRow 83%Z 34661%Z (1893 # 67429)%Q ::
  MkOuterRow 84%Z 34685%Z (1917 # 67453)%Q ::
  MkOuterRow 85%Z 34708%Z (1940 # 67476)%Q ::
  MkOuterRow 86%Z 34732%Z (1964 # 67500)%Q ::
  MkOuterRow 87%Z 34755%Z (1987 # 67523)%Q ::
  MkOuterRow 88%Z 34779%Z (2011 # 67547)%Q ::
  MkOuterRow 89%Z 34802%Z (2034 # 67570)%Q ::
  MkOuterRow 90%Z 34826%Z (2058 # 67594)%Q ::
  MkOuterRow 91%Z 34849%Z (2081 # 67617)%Q ::
  MkOuterRow 92%Z 34873%Z (2105 # 67641)%Q ::
  MkOuterRow 93%Z 34897%Z (2129 # 67665)%Q ::
  MkOuterRow 94%Z 34920%Z (2152 # 67688)%Q ::
  MkOuterRow 95%Z 34944%Z (2176 # 67712)%Q ::
  MkOuterRow 96%Z 34968%Z (2200 # 67736)%Q ::
  MkOuterRow 97%Z 34991%Z (2223 # 67759)%Q ::
  MkOuterRow 98%Z 35015%Z (2247 # 67783)%Q ::
  MkOuterRow 99%Z 35039%Z (2271 # 67807)%Q ::
  MkOuterRow 100%Z 35062%Z (2294 # 67830)%Q ::
  MkOuterRow 101%Z 35086%Z (2318 # 67854)%Q ::
  MkOuterRow 102%Z 35110%Z (2342 # 67878)%Q ::
  MkOuterRow 103%Z 35134%Z (2366 # 67902)%Q ::
  MkOuterRow 104%Z 35157%Z (2389 # 67925)%Q ::
  MkOuterRow 105%Z 35181%Z (2413 # 67949)%Q ::
  MkOuterRow 106%Z 35205%Z (2437 # 67973)%Q ::
  MkOuterRow 107%Z 35229%Z (2461 # 67997)%Q ::
  MkOuterRow 108%Z 35253%Z (2485 # 68021)%Q ::
  MkOuterRow 109%Z 35277%Z (2509 # 68045)%Q ::
  MkOuterRow 110%Z 35301%Z (2533 # 68069)%Q ::
  MkOuterRow 111%Z 35324%Z (2556 # 68092)%Q ::
  MkOuterRow 112%Z 35348%Z (2580 # 68116)%Q ::
  MkOuterRow 113%Z 35372%Z (2604 # 68140)%Q ::
  MkOuterRow 114%Z 35396%Z (2628 # 68164)%Q ::
  MkOuterRow 115%Z 35420%Z (2652 # 68188)%Q ::
  MkOuterRow 116%Z 35444%Z (2676 # 68212)%Q ::
  MkOuterRow 117%Z 35468%Z (2700 # 68236)%Q ::
  MkOuterRow 118%Z 35492%Z (2724 # 68260)%Q ::
  MkOuterRow 119%Z 35516%Z (2748 # 68284)%Q ::
  MkOuterRow 120%Z 35540%Z (2772 # 68308)%Q ::
  MkOuterRow 121%Z 35564%Z (2796 # 68332)%Q ::
  MkOuterRow 122%Z 35588%Z (2820 # 68356)%Q ::
  MkOuterRow 123%Z 35613%Z (2845 # 68381)%Q ::
  MkOuterRow 124%Z 35637%Z (2869 # 68405)%Q ::
  MkOuterRow 125%Z 35661%Z (2893 # 68429)%Q ::
  MkOuterRow 126%Z 35685%Z (2917 # 68453)%Q ::
  MkOuterRow 127%Z 35709%Z (2941 # 68477)%Q ::
  nil.

Definition outer_strips_tab_0_c : list outer_row :=
  MkOuterRow 128%Z 35733%Z (2965 # 68501)%Q ::
  MkOuterRow 129%Z 35757%Z (2989 # 68525)%Q ::
  MkOuterRow 130%Z 35782%Z (3014 # 68550)%Q ::
  MkOuterRow 131%Z 35806%Z (3038 # 68574)%Q ::
  MkOuterRow 132%Z 35830%Z (3062 # 68598)%Q ::
  MkOuterRow 133%Z 35854%Z (3086 # 68622)%Q ::
  MkOuterRow 134%Z 35879%Z (3111 # 68647)%Q ::
  MkOuterRow 135%Z 35903%Z (3135 # 68671)%Q ::
  MkOuterRow 136%Z 35927%Z (3159 # 68695)%Q ::
  MkOuterRow 137%Z 35952%Z (3184 # 68720)%Q ::
  MkOuterRow 138%Z 35976%Z (3208 # 68744)%Q ::
  MkOuterRow 139%Z 36000%Z (3232 # 68768)%Q ::
  MkOuterRow 140%Z 36025%Z (3257 # 68793)%Q ::
  MkOuterRow 141%Z 36049%Z (3281 # 68817)%Q ::
  MkOuterRow 142%Z 36074%Z (3306 # 68842)%Q ::
  MkOuterRow 143%Z 36098%Z (3330 # 68866)%Q ::
  MkOuterRow 144%Z 36122%Z (3354 # 68890)%Q ::
  MkOuterRow 145%Z 36147%Z (3379 # 68915)%Q ::
  MkOuterRow 146%Z 36171%Z (3403 # 68939)%Q ::
  MkOuterRow 147%Z 36196%Z (3428 # 68964)%Q ::
  MkOuterRow 148%Z 36220%Z (3452 # 68988)%Q ::
  MkOuterRow 149%Z 36245%Z (3477 # 69013)%Q ::
  MkOuterRow 150%Z 36269%Z (3501 # 69037)%Q ::
  MkOuterRow 151%Z 36294%Z (3526 # 69062)%Q ::
  MkOuterRow 152%Z 36319%Z (3551 # 69087)%Q ::
  MkOuterRow 153%Z 36343%Z (3575 # 69111)%Q ::
  MkOuterRow 154%Z 36368%Z (3600 # 69136)%Q ::
  MkOuterRow 155%Z 36392%Z (3624 # 69160)%Q ::
  MkOuterRow 156%Z 36417%Z (3649 # 69185)%Q ::
  MkOuterRow 157%Z 36442%Z (3674 # 69210)%Q ::
  MkOuterRow 158%Z 36466%Z (3698 # 69234)%Q ::
  MkOuterRow 159%Z 36491%Z (3723 # 69259)%Q ::
  MkOuterRow 160%Z 36516%Z (3748 # 69284)%Q ::
  MkOuterRow 161%Z 36540%Z (3772 # 69308)%Q ::
  MkOuterRow 162%Z 36565%Z (3797 # 69333)%Q ::
  MkOuterRow 163%Z 36590%Z (3822 # 69358)%Q ::
  MkOuterRow 164%Z 36615%Z (3847 # 69383)%Q ::
  MkOuterRow 165%Z 36640%Z (3872 # 69408)%Q ::
  MkOuterRow 166%Z 36664%Z (3896 # 69432)%Q ::
  MkOuterRow 167%Z 36689%Z (3921 # 69457)%Q ::
  MkOuterRow 168%Z 36714%Z (3946 # 69482)%Q ::
  MkOuterRow 169%Z 36739%Z (3971 # 69507)%Q ::
  MkOuterRow 170%Z 36764%Z (3996 # 69532)%Q ::
  MkOuterRow 171%Z 36789%Z (4021 # 69557)%Q ::
  MkOuterRow 172%Z 36814%Z (4046 # 69582)%Q ::
  MkOuterRow 173%Z 36838%Z (4070 # 69606)%Q ::
  MkOuterRow 174%Z 36863%Z (4095 # 69631)%Q ::
  MkOuterRow 175%Z 36888%Z (4120 # 69656)%Q ::
  MkOuterRow 176%Z 36913%Z (4145 # 69681)%Q ::
  MkOuterRow 177%Z 36938%Z (4170 # 69706)%Q ::
  MkOuterRow 178%Z 36963%Z (4195 # 69731)%Q ::
  MkOuterRow 179%Z 36988%Z (4220 # 69756)%Q ::
  MkOuterRow 180%Z 37013%Z (4245 # 69781)%Q ::
  MkOuterRow 181%Z 37039%Z (4271 # 69807)%Q ::
  MkOuterRow 182%Z 37064%Z (4296 # 69832)%Q ::
  MkOuterRow 183%Z 37089%Z (4321 # 69857)%Q ::
  MkOuterRow 184%Z 37114%Z (4346 # 69882)%Q ::
  MkOuterRow 185%Z 37139%Z (4371 # 69907)%Q ::
  MkOuterRow 186%Z 37164%Z (4396 # 69932)%Q ::
  MkOuterRow 187%Z 37189%Z (4421 # 69957)%Q ::
  MkOuterRow 188%Z 37214%Z (4446 # 69982)%Q ::
  MkOuterRow 189%Z 37240%Z (4472 # 70008)%Q ::
  MkOuterRow 190%Z 37265%Z (4497 # 70033)%Q ::
  MkOuterRow 191%Z 37290%Z (4522 # 70058)%Q ::
  nil.

Definition outer_strips_tab_0_d : list outer_row :=
  MkOuterRow 192%Z 37315%Z (4547 # 70083)%Q ::
  MkOuterRow 193%Z 37341%Z (4573 # 70109)%Q ::
  MkOuterRow 194%Z 37366%Z (4598 # 70134)%Q ::
  MkOuterRow 195%Z 37391%Z (4623 # 70159)%Q ::
  MkOuterRow 196%Z 37416%Z (4648 # 70184)%Q ::
  MkOuterRow 197%Z 37442%Z (4674 # 70210)%Q ::
  MkOuterRow 198%Z 37467%Z (4699 # 70235)%Q ::
  MkOuterRow 199%Z 37493%Z (4725 # 70261)%Q ::
  MkOuterRow 200%Z 37518%Z (4750 # 70286)%Q ::
  MkOuterRow 201%Z 37543%Z (4775 # 70311)%Q ::
  MkOuterRow 202%Z 37569%Z (4801 # 70337)%Q ::
  MkOuterRow 203%Z 37594%Z (4826 # 70362)%Q ::
  MkOuterRow 204%Z 37620%Z (4852 # 70388)%Q ::
  MkOuterRow 205%Z 37645%Z (4877 # 70413)%Q ::
  MkOuterRow 206%Z 37671%Z (4903 # 70439)%Q ::
  MkOuterRow 207%Z 37696%Z (4928 # 70464)%Q ::
  MkOuterRow 208%Z 37722%Z (4954 # 70490)%Q ::
  MkOuterRow 209%Z 37747%Z (4979 # 70515)%Q ::
  MkOuterRow 210%Z 37773%Z (5005 # 70541)%Q ::
  MkOuterRow 211%Z 37798%Z (5030 # 70566)%Q ::
  MkOuterRow 212%Z 37824%Z (5056 # 70592)%Q ::
  MkOuterRow 213%Z 37850%Z (5082 # 70618)%Q ::
  MkOuterRow 214%Z 37875%Z (5107 # 70643)%Q ::
  MkOuterRow 215%Z 37901%Z (5133 # 70669)%Q ::
  MkOuterRow 216%Z 37926%Z (5158 # 70694)%Q ::
  MkOuterRow 217%Z 37952%Z (5184 # 70720)%Q ::
  MkOuterRow 218%Z 37978%Z (5210 # 70746)%Q ::
  MkOuterRow 219%Z 38004%Z (5236 # 70772)%Q ::
  MkOuterRow 220%Z 38029%Z (5261 # 70797)%Q ::
  MkOuterRow 221%Z 38055%Z (5287 # 70823)%Q ::
  MkOuterRow 222%Z 38081%Z (5313 # 70849)%Q ::
  MkOuterRow 223%Z 38107%Z (5339 # 70875)%Q ::
  MkOuterRow 224%Z 38132%Z (5364 # 70900)%Q ::
  MkOuterRow 225%Z 38158%Z (5390 # 70926)%Q ::
  MkOuterRow 226%Z 38184%Z (5416 # 70952)%Q ::
  MkOuterRow 227%Z 38210%Z (5442 # 70978)%Q ::
  MkOuterRow 228%Z 38236%Z (5468 # 71004)%Q ::
  MkOuterRow 229%Z 38262%Z (5494 # 71030)%Q ::
  MkOuterRow 230%Z 38288%Z (5520 # 71056)%Q ::
  MkOuterRow 231%Z 38314%Z (5546 # 71082)%Q ::
  MkOuterRow 232%Z 38339%Z (5571 # 71107)%Q ::
  MkOuterRow 233%Z 38365%Z (5597 # 71133)%Q ::
  MkOuterRow 234%Z 38391%Z (5623 # 71159)%Q ::
  MkOuterRow 235%Z 38417%Z (5649 # 71185)%Q ::
  MkOuterRow 236%Z 38443%Z (5675 # 71211)%Q ::
  MkOuterRow 237%Z 38469%Z (5701 # 71237)%Q ::
  MkOuterRow 238%Z 38496%Z (5728 # 71264)%Q ::
  MkOuterRow 239%Z 38522%Z (5754 # 71290)%Q ::
  MkOuterRow 240%Z 38548%Z (5780 # 71316)%Q ::
  MkOuterRow 241%Z 38574%Z (5806 # 71342)%Q ::
  MkOuterRow 242%Z 38600%Z (5832 # 71368)%Q ::
  MkOuterRow 243%Z 38626%Z (5858 # 71394)%Q ::
  MkOuterRow 244%Z 38652%Z (5884 # 71420)%Q ::
  MkOuterRow 245%Z 38678%Z (5910 # 71446)%Q ::
  MkOuterRow 246%Z 38705%Z (5937 # 71473)%Q ::
  MkOuterRow 247%Z 38731%Z (5963 # 71499)%Q ::
  MkOuterRow 248%Z 38757%Z (5989 # 71525)%Q ::
  MkOuterRow 249%Z 38783%Z (6015 # 71551)%Q ::
  MkOuterRow 250%Z 38809%Z (6041 # 71577)%Q ::
  MkOuterRow 251%Z 38836%Z (6068 # 71604)%Q ::
  MkOuterRow 252%Z 38862%Z (6094 # 71630)%Q ::
  MkOuterRow 253%Z 38888%Z (6120 # 71656)%Q ::
  MkOuterRow 254%Z 38915%Z (6147 # 71683)%Q ::
  MkOuterRow 255%Z 38941%Z (6173 # 71709)%Q ::
  nil.

Definition outer_strips_tab_0 : list outer_row :=
  outer_strips_tab_0_a ++ outer_strips_tab_0_b ++
  outer_strips_tab_0_c ++ outer_strips_tab_0_d.

(* ==================== Section 1. 32-bit squaring certificates for x^1024 ==================== *)

(* Transplanted from the green A1 template cwb_wall_hstep_strip.v
   (hstep_strip_div_bounds / hstep_norm32_* / hstep_sq_* renamed; the
   direction of the final comparison is flipped for the lower pin). *)

Lemma outer_div_bounds : forall x d : Z,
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

Definition outer_norm32_up (m : Z) : Z * Z :=
  let b := Z.log2 m in
  if Z.leb b 31%Z then (m, 0%Z)
  else let sh := (b - 31)%Z in ((Z.shiftr m sh + 1)%Z, sh).

Definition outer_norm32_dn (m : Z) : Z * Z :=
  let b := Z.log2 m in
  if Z.leb b 31%Z then (m, 0%Z)
  else let sh := (b - 31)%Z in (Z.shiftr m sh, sh).

Lemma outer_norm32_up_spec : forall m : Z,
  (0 <= m)%Z ->
  match outer_norm32_up m with
  | (m', sh) => (0 <= m' /\ 0 <= sh /\ m <= m' * Z.pow 2 sh)%Z
  end.
Proof.
  intros m Hm. unfold outer_norm32_up. cbv zeta.
  destruct (Z.leb (Z.log2 m) 31%Z) eqn:Hb.
  - change (Z.pow 2 0) with 1%Z. lia.
  - apply Z.leb_gt in Hb.
    set (sh := (Z.log2 m - 31)%Z).
    assert (Hsh : (0 <= sh)%Z) by (unfold sh; lia).
    rewrite Z.shiftr_div_pow2 by exact Hsh.
    assert (Hp2 : (0 < Z.pow 2 sh)%Z) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.div_pos m (Z.pow 2 sh) Hm Hp2) as Hq0.
    pose proof (outer_div_bounds m (Z.pow 2 sh) Hp2) as Hdiv.
    destruct ((proj1 (Bool.andb_true_iff _ _)) (eq_of_id Hdiv)) as [_ Hhi].
    apply (proj1 (Z.ltb_lt _ _)) in Hhi.
    lia.
(* GRADE: T *)
Qed.

Lemma outer_norm32_dn_spec : forall m : Z,
  (0 <= m)%Z ->
  match outer_norm32_dn m with
  | (m', sh) => (0 <= m' /\ 0 <= sh /\ m' * Z.pow 2 sh <= m)%Z
  end.
Proof.
  intros m Hm. unfold outer_norm32_dn. cbv zeta.
  destruct (Z.leb (Z.log2 m) 31%Z) eqn:Hb.
  - change (Z.pow 2 0) with 1%Z. lia.
  - apply Z.leb_gt in Hb.
    set (sh := (Z.log2 m - 31)%Z).
    assert (Hsh : (0 <= sh)%Z) by (unfold sh; lia).
    rewrite Z.shiftr_div_pow2 by exact Hsh.
    assert (Hp2 : (0 < Z.pow 2 sh)%Z) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.div_pos m (Z.pow 2 sh) Hm Hp2) as Hq0.
    pose proof (outer_div_bounds m (Z.pow 2 sh) Hp2) as Hdiv.
    destruct ((proj1 (Bool.andb_true_iff _ _)) (eq_of_id Hdiv)) as [Hlo _].
    apply (proj1 (Z.leb_le _ _)) in Hlo.
    lia.
(* GRADE: T *)
Qed.

Fixpoint outer_sq_up (k : nat) (m s : Z) : Z * Z :=
  match k with
  | O => (m, s)
  | S k' =>
      match outer_norm32_up (m * m)%Z with
      | (m', sh) => outer_sq_up k' m' (2 * s + sh)%Z
      end
  end.

Fixpoint outer_sq_dn (k : nat) (m s : Z) : Z * Z :=
  match k with
  | O => (m, s)
  | S k' =>
      match outer_norm32_dn (m * m)%Z with
      | (m', sh) => outer_sq_dn k' m' (2 * s + sh)%Z
      end
  end.

Lemma outer_sq_up_spec : forall (k : nat) (x m s : Z),
  (0 <= x)%Z -> (0 <= m)%Z -> (0 <= s)%Z -> (x <= m * Z.pow 2 s)%Z ->
  match outer_sq_up k m s with
  | (mf, sf) => (0 <= mf /\ 0 <= sf /\ Z.pow x (Z.pow 2 (Z.of_nat k)) <= mf * Z.pow 2 sf)%Z
  end.
Proof.
  induction k as [| k' IH]; intros x m s Hx Hm Hs Hle.
  - cbn [outer_sq_up].
    change (Z.of_nat 0) with 0%Z.
    change (Z.pow 2 0) with 1%Z.
    rewrite Z.pow_1_r.
    split; [exact Hm | split; [exact Hs | exact Hle]].
  - cbn [outer_sq_up].
    pose proof (outer_norm32_up_spec (m * m)%Z ltac:(nia)) as Hn.
    destruct (outer_norm32_up (m * m)%Z) as [m' sh] eqn:En.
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
    destruct (outer_sq_up k' m' (2 * s + sh)%Z) as [mf sf] eqn:Ef.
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

Lemma outer_sq_dn_spec : forall (k : nat) (x m s : Z),
  (0 <= x)%Z -> (0 <= m)%Z -> (0 <= s)%Z -> (m * Z.pow 2 s <= x)%Z ->
  match outer_sq_dn k m s with
  | (mf, sf) => (0 <= mf /\ 0 <= sf /\ mf * Z.pow 2 sf <= Z.pow x (Z.pow 2 (Z.of_nat k)))%Z
  end.
Proof.
  induction k as [| k' IH]; intros x m s Hx Hm Hs Hle.
  - cbn [outer_sq_dn].
    change (Z.of_nat 0) with 0%Z.
    change (Z.pow 2 0) with 1%Z.
    rewrite Z.pow_1_r.
    split; [exact Hm | split; [exact Hs | exact Hle]].
  - cbn [outer_sq_dn].
    pose proof (outer_norm32_dn_spec (m * m)%Z ltac:(nia)) as Hn.
    destruct (outer_norm32_dn (m * m)%Z) as [m' sh] eqn:En.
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
    destruct (outer_sq_dn k' m' (2 * s + sh)%Z) as [mf sf] eqn:Ef.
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
Definition outer_pow1024_check (r N D : Z) : bool :=
  match outer_sq_up 10%nat N 0%Z, outer_sq_dn 10%nat D 0%Z with
  | (mN, sN), (mD, sD) =>
      let eL := (r + sD)%Z in
      if Z.leb sN eL then Z.leb mN (Z.shiftl mD (eL - sN)%Z)
      else Z.leb (Z.shiftl mN (sN - eL)%Z) mD
  end.

Lemma outer_pow1024_check_sound : forall r N D : Z,
  (0 <= r)%Z -> (0 <= N)%Z -> (0 <= D)%Z ->
  outer_pow1024_check r N D = true ->
  Id (Z.leb (Z.pow N 1024%Z) (Z.pow 2%Z r * Z.pow D 1024%Z)) true.
Proof.
  intros r N D Hr HN HD Hchk. apply id_of_eq. apply (proj2 (Z.leb_le _ _)).
  unfold outer_pow1024_check in Hchk.
  assert (HN0 : (N <= N * Z.pow 2 0)%Z) by (change (Z.pow 2 0) with 1%Z; lia).
  assert (HD0 : (D * Z.pow 2 0 <= D)%Z) by (change (Z.pow 2 0) with 1%Z; lia).
  pose proof (outer_sq_up_spec 10%nat N N 0%Z HN HN ltac:(lia) HN0) as Hup.
  pose proof (outer_sq_dn_spec 10%nat D D 0%Z HD HD ltac:(lia) HD0) as Hdn.
  destruct (outer_sq_up 10%nat N 0%Z) as [mN sN] eqn:Eup.
  try rewrite Eup in Hup. try rewrite Eup in Hchk.
  destruct (outer_sq_dn 10%nat D 0%Z) as [mD sD] eqn:Edn.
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
   leaf's outer_row_check is replaced by outer_pow1024_check ORed with an
   exact-equality fallback (r = 0 and N_r = D) that covers the zero-slack
   band-0 row where the true bound is tight and the rounding inflation of
   the squaring chain has no room; the remaining conjuncts (band
   nonnegativity, the scale floor D <= N_r, the tangent Qeq pin, and the
   log lower bound) are all small-number kernel comparisons.  The 0 <= r
   guard feeds the soundness premise. *)
Definition outer_row_check_q0 (row : outer_row) : bool :=
  andb (Z.leb 0%Z (outer_row_r row))
       (andb (orb (outer_pow1024_check (outer_row_r row) (outer_row_Nr row) outer_D)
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

Lemma outer_row_ok_of_q0_check : forall row : outer_row,
  outer_row_check_q0 row = true ->
  outer_strip_row_ok (outer_row_r row) (outer_row_Nr row) (outer_row_t row) = true.
Proof.
  intros row Hchk. unfold outer_row_check_q0 in Hchk.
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
      exact (eq_of_id (outer_pow1024_check_sound (outer_row_r row) (outer_row_Nr row) outer_D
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

Lemma outer_row_pass_of_q0_check : forall row : outer_row,
  outer_row_check_q0 row = true ->
  outer_row_pass (outer_row_r row) (outer_row_Nr row) (outer_row_t row) = true.
Proof.
  intros row Hchk. unfold outer_row_check_q0 in Hchk.
  destruct (proj1 (Bool.andb_true_iff _ _) Hchk) as [Hr_b Hrest].
  destruct (proj1 (Bool.andb_true_iff _ _) Hrest) as [Hpow_orb Hchk2].
  destruct (proj1 (Bool.andb_true_iff _ _) Hchk2) as [HDN_b Hchk3].
  destruct (proj1 (Bool.andb_true_iff _ _) Hchk3) as [Heq_b Hle_b].
  unfold outer_row_pass. apply (proj2 (Bool.andb_true_iff _ _)). split.
  - exact (outer_row_ok_of_q0_check row Hchk).
  - apply (proj2 (Bool.andb_true_iff _ _)). split; [exact HDN_b | exact Heq_b].
(* GRADE: T *)
Qed.

(* Generic nth-indexed derivations: one per target face, shared by all
   four chunks. *)
Lemma outer_row_ok_of_nth_q0 : forall (idx : Z) (tbl : list outer_row)
                                      (k : nat) (row : outer_row),
  outer_check_all outer_row_check_q0 idx tbl = true ->
  nth_error tbl k = Some row ->
  outer_strip_row_ok (outer_row_r row) (outer_row_Nr row) (outer_row_t row) = true.
Proof.
  intros idx tbl k row Hchk Hnth.
  pose proof (outer_check_all_nth outer_row_check_q0 tbl idx k row Hchk Hnth) as Hidx.
  destruct ((proj1 (Bool.andb_true_iff _ _)) (eq_of_id Hidx)) as [_ Hb].
  exact (outer_row_ok_of_q0_check row Hb).
(* GRADE: T *)
Qed.

Lemma outer_row_pass_of_nth_q0 : forall (idx : Z) (tbl : list outer_row)
                                        (k : nat) (row : outer_row),
  outer_check_all outer_row_check_q0 idx tbl = true ->
  nth_error tbl k = Some row ->
  outer_row_pass (outer_row_r row) (outer_row_Nr row) (outer_row_t row) = true.
Proof.
  intros idx tbl k row Hchk Hnth.
  pose proof (outer_check_all_nth outer_row_check_q0 tbl idx k row Hchk Hnth) as Hidx.
  destruct ((proj1 (Bool.andb_true_iff _ _)) (eq_of_id Hidx)) as [_ Hb].
  exact (outer_row_pass_of_q0_check row Hb).
(* GRADE: T *)
Qed.

(* ==================== Section 3. The four cheap chunk verdicts ==================== *)

Lemma outer_strips_0_chunk_a_q : outer_check_all outer_row_check_q0 0%Z outer_strips_tab_0_a = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Lemma outer_strips_0_chunk_b_q : outer_check_all outer_row_check_q0 64%Z outer_strips_tab_0_b = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Lemma outer_strips_0_chunk_c_q : outer_check_all outer_row_check_q0 128%Z outer_strips_tab_0_c = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

Lemma outer_strips_0_chunk_d_q : outer_check_all outer_row_check_q0 192%Z outer_strips_tab_0_d = true.
Proof. vm_compute. reflexivity. (* GRADE: C *) Qed.

(* ==================== Section 4. The 256 named row lemmas (derived) ==================== *)

Lemma outer_row_ok_q0_000 : outer_strip_row_ok 0%Z 32768%Z (0 # 65536)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 0%nat
           (MkOuterRow 0%Z 32768%Z (0 # 65536)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_001 : outer_strip_row_ok 1%Z 32790%Z (22 # 65558)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 1%nat
           (MkOuterRow 1%Z 32790%Z (22 # 65558)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_002 : outer_strip_row_ok 2%Z 32812%Z (44 # 65580)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 2%nat
           (MkOuterRow 2%Z 32812%Z (44 # 65580)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_003 : outer_strip_row_ok 3%Z 32834%Z (66 # 65602)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 3%nat
           (MkOuterRow 3%Z 32834%Z (66 # 65602)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_004 : outer_strip_row_ok 4%Z 32856%Z (88 # 65624)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 4%nat
           (MkOuterRow 4%Z 32856%Z (88 # 65624)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_005 : outer_strip_row_ok 5%Z 32879%Z (111 # 65647)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 5%nat
           (MkOuterRow 5%Z 32879%Z (111 # 65647)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_006 : outer_strip_row_ok 6%Z 32901%Z (133 # 65669)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 6%nat
           (MkOuterRow 6%Z 32901%Z (133 # 65669)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_007 : outer_strip_row_ok 7%Z 32923%Z (155 # 65691)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 7%nat
           (MkOuterRow 7%Z 32923%Z (155 # 65691)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_008 : outer_strip_row_ok 8%Z 32945%Z (177 # 65713)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 8%nat
           (MkOuterRow 8%Z 32945%Z (177 # 65713)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_009 : outer_strip_row_ok 9%Z 32968%Z (200 # 65736)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 9%nat
           (MkOuterRow 9%Z 32968%Z (200 # 65736)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_010 : outer_strip_row_ok 10%Z 32990%Z (222 # 65758)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 10%nat
           (MkOuterRow 10%Z 32990%Z (222 # 65758)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_011 : outer_strip_row_ok 11%Z 33012%Z (244 # 65780)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 11%nat
           (MkOuterRow 11%Z 33012%Z (244 # 65780)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_012 : outer_strip_row_ok 12%Z 33035%Z (267 # 65803)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 12%nat
           (MkOuterRow 12%Z 33035%Z (267 # 65803)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_013 : outer_strip_row_ok 13%Z 33057%Z (289 # 65825)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 13%nat
           (MkOuterRow 13%Z 33057%Z (289 # 65825)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_014 : outer_strip_row_ok 14%Z 33080%Z (312 # 65848)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 14%nat
           (MkOuterRow 14%Z 33080%Z (312 # 65848)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_015 : outer_strip_row_ok 15%Z 33102%Z (334 # 65870)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 15%nat
           (MkOuterRow 15%Z 33102%Z (334 # 65870)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_016 : outer_strip_row_ok 16%Z 33124%Z (356 # 65892)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 16%nat
           (MkOuterRow 16%Z 33124%Z (356 # 65892)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_017 : outer_strip_row_ok 17%Z 33147%Z (379 # 65915)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 17%nat
           (MkOuterRow 17%Z 33147%Z (379 # 65915)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_018 : outer_strip_row_ok 18%Z 33169%Z (401 # 65937)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 18%nat
           (MkOuterRow 18%Z 33169%Z (401 # 65937)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_019 : outer_strip_row_ok 19%Z 33192%Z (424 # 65960)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 19%nat
           (MkOuterRow 19%Z 33192%Z (424 # 65960)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_020 : outer_strip_row_ok 20%Z 33214%Z (446 # 65982)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 20%nat
           (MkOuterRow 20%Z 33214%Z (446 # 65982)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_021 : outer_strip_row_ok 21%Z 33237%Z (469 # 66005)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 21%nat
           (MkOuterRow 21%Z 33237%Z (469 # 66005)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_022 : outer_strip_row_ok 22%Z 33259%Z (491 # 66027)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 22%nat
           (MkOuterRow 22%Z 33259%Z (491 # 66027)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_023 : outer_strip_row_ok 23%Z 33282%Z (514 # 66050)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 23%nat
           (MkOuterRow 23%Z 33282%Z (514 # 66050)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_024 : outer_strip_row_ok 24%Z 33304%Z (536 # 66072)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 24%nat
           (MkOuterRow 24%Z 33304%Z (536 # 66072)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_025 : outer_strip_row_ok 25%Z 33327%Z (559 # 66095)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 25%nat
           (MkOuterRow 25%Z 33327%Z (559 # 66095)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_026 : outer_strip_row_ok 26%Z 33349%Z (581 # 66117)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 26%nat
           (MkOuterRow 26%Z 33349%Z (581 # 66117)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_027 : outer_strip_row_ok 27%Z 33372%Z (604 # 66140)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 27%nat
           (MkOuterRow 27%Z 33372%Z (604 # 66140)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_028 : outer_strip_row_ok 28%Z 33394%Z (626 # 66162)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 28%nat
           (MkOuterRow 28%Z 33394%Z (626 # 66162)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_029 : outer_strip_row_ok 29%Z 33417%Z (649 # 66185)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 29%nat
           (MkOuterRow 29%Z 33417%Z (649 # 66185)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_030 : outer_strip_row_ok 30%Z 33440%Z (672 # 66208)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 30%nat
           (MkOuterRow 30%Z 33440%Z (672 # 66208)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_031 : outer_strip_row_ok 31%Z 33462%Z (694 # 66230)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 31%nat
           (MkOuterRow 31%Z 33462%Z (694 # 66230)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_032 : outer_strip_row_ok 32%Z 33485%Z (717 # 66253)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 32%nat
           (MkOuterRow 32%Z 33485%Z (717 # 66253)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_033 : outer_strip_row_ok 33%Z 33508%Z (740 # 66276)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 33%nat
           (MkOuterRow 33%Z 33508%Z (740 # 66276)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_034 : outer_strip_row_ok 34%Z 33530%Z (762 # 66298)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 34%nat
           (MkOuterRow 34%Z 33530%Z (762 # 66298)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_035 : outer_strip_row_ok 35%Z 33553%Z (785 # 66321)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 35%nat
           (MkOuterRow 35%Z 33553%Z (785 # 66321)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_036 : outer_strip_row_ok 36%Z 33576%Z (808 # 66344)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 36%nat
           (MkOuterRow 36%Z 33576%Z (808 # 66344)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_037 : outer_strip_row_ok 37%Z 33599%Z (831 # 66367)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 37%nat
           (MkOuterRow 37%Z 33599%Z (831 # 66367)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_038 : outer_strip_row_ok 38%Z 33621%Z (853 # 66389)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 38%nat
           (MkOuterRow 38%Z 33621%Z (853 # 66389)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_039 : outer_strip_row_ok 39%Z 33644%Z (876 # 66412)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 39%nat
           (MkOuterRow 39%Z 33644%Z (876 # 66412)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_040 : outer_strip_row_ok 40%Z 33667%Z (899 # 66435)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 40%nat
           (MkOuterRow 40%Z 33667%Z (899 # 66435)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_041 : outer_strip_row_ok 41%Z 33690%Z (922 # 66458)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 41%nat
           (MkOuterRow 41%Z 33690%Z (922 # 66458)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_042 : outer_strip_row_ok 42%Z 33712%Z (944 # 66480)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 42%nat
           (MkOuterRow 42%Z 33712%Z (944 # 66480)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_043 : outer_strip_row_ok 43%Z 33735%Z (967 # 66503)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 43%nat
           (MkOuterRow 43%Z 33735%Z (967 # 66503)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_044 : outer_strip_row_ok 44%Z 33758%Z (990 # 66526)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 44%nat
           (MkOuterRow 44%Z 33758%Z (990 # 66526)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_045 : outer_strip_row_ok 45%Z 33781%Z (1013 # 66549)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 45%nat
           (MkOuterRow 45%Z 33781%Z (1013 # 66549)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_046 : outer_strip_row_ok 46%Z 33804%Z (1036 # 66572)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 46%nat
           (MkOuterRow 46%Z 33804%Z (1036 # 66572)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_047 : outer_strip_row_ok 47%Z 33827%Z (1059 # 66595)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 47%nat
           (MkOuterRow 47%Z 33827%Z (1059 # 66595)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_048 : outer_strip_row_ok 48%Z 33850%Z (1082 # 66618)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 48%nat
           (MkOuterRow 48%Z 33850%Z (1082 # 66618)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_049 : outer_strip_row_ok 49%Z 33873%Z (1105 # 66641)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 49%nat
           (MkOuterRow 49%Z 33873%Z (1105 # 66641)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_050 : outer_strip_row_ok 50%Z 33896%Z (1128 # 66664)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 50%nat
           (MkOuterRow 50%Z 33896%Z (1128 # 66664)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_051 : outer_strip_row_ok 51%Z 33918%Z (1150 # 66686)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 51%nat
           (MkOuterRow 51%Z 33918%Z (1150 # 66686)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_052 : outer_strip_row_ok 52%Z 33941%Z (1173 # 66709)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 52%nat
           (MkOuterRow 52%Z 33941%Z (1173 # 66709)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_053 : outer_strip_row_ok 53%Z 33964%Z (1196 # 66732)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 53%nat
           (MkOuterRow 53%Z 33964%Z (1196 # 66732)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_054 : outer_strip_row_ok 54%Z 33987%Z (1219 # 66755)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 54%nat
           (MkOuterRow 54%Z 33987%Z (1219 # 66755)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_055 : outer_strip_row_ok 55%Z 34010%Z (1242 # 66778)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 55%nat
           (MkOuterRow 55%Z 34010%Z (1242 # 66778)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_056 : outer_strip_row_ok 56%Z 34033%Z (1265 # 66801)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 56%nat
           (MkOuterRow 56%Z 34033%Z (1265 # 66801)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_057 : outer_strip_row_ok 57%Z 34057%Z (1289 # 66825)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 57%nat
           (MkOuterRow 57%Z 34057%Z (1289 # 66825)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_058 : outer_strip_row_ok 58%Z 34080%Z (1312 # 66848)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 58%nat
           (MkOuterRow 58%Z 34080%Z (1312 # 66848)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_059 : outer_strip_row_ok 59%Z 34103%Z (1335 # 66871)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 59%nat
           (MkOuterRow 59%Z 34103%Z (1335 # 66871)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_060 : outer_strip_row_ok 60%Z 34126%Z (1358 # 66894)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 60%nat
           (MkOuterRow 60%Z 34126%Z (1358 # 66894)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_061 : outer_strip_row_ok 61%Z 34149%Z (1381 # 66917)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 61%nat
           (MkOuterRow 61%Z 34149%Z (1381 # 66917)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_062 : outer_strip_row_ok 62%Z 34172%Z (1404 # 66940)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 62%nat
           (MkOuterRow 62%Z 34172%Z (1404 # 66940)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_063 : outer_strip_row_ok 63%Z 34195%Z (1427 # 66963)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 0%Z outer_strips_tab_0_a 63%nat
           (MkOuterRow 63%Z 34195%Z (1427 # 66963)%Q)
           outer_strips_0_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_064 : outer_strip_row_ok 64%Z 34218%Z (1450 # 66986)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 0%nat
           (MkOuterRow 64%Z 34218%Z (1450 # 66986)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_065 : outer_strip_row_ok 65%Z 34241%Z (1473 # 67009)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 1%nat
           (MkOuterRow 65%Z 34241%Z (1473 # 67009)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_066 : outer_strip_row_ok 66%Z 34265%Z (1497 # 67033)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 2%nat
           (MkOuterRow 66%Z 34265%Z (1497 # 67033)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_067 : outer_strip_row_ok 67%Z 34288%Z (1520 # 67056)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 3%nat
           (MkOuterRow 67%Z 34288%Z (1520 # 67056)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_068 : outer_strip_row_ok 68%Z 34311%Z (1543 # 67079)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 4%nat
           (MkOuterRow 68%Z 34311%Z (1543 # 67079)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_069 : outer_strip_row_ok 69%Z 34334%Z (1566 # 67102)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 5%nat
           (MkOuterRow 69%Z 34334%Z (1566 # 67102)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_070 : outer_strip_row_ok 70%Z 34358%Z (1590 # 67126)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 6%nat
           (MkOuterRow 70%Z 34358%Z (1590 # 67126)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_071 : outer_strip_row_ok 71%Z 34381%Z (1613 # 67149)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 7%nat
           (MkOuterRow 71%Z 34381%Z (1613 # 67149)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_072 : outer_strip_row_ok 72%Z 34404%Z (1636 # 67172)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 8%nat
           (MkOuterRow 72%Z 34404%Z (1636 # 67172)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_073 : outer_strip_row_ok 73%Z 34427%Z (1659 # 67195)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 9%nat
           (MkOuterRow 73%Z 34427%Z (1659 # 67195)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_074 : outer_strip_row_ok 74%Z 34451%Z (1683 # 67219)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 10%nat
           (MkOuterRow 74%Z 34451%Z (1683 # 67219)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_075 : outer_strip_row_ok 75%Z 34474%Z (1706 # 67242)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 11%nat
           (MkOuterRow 75%Z 34474%Z (1706 # 67242)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_076 : outer_strip_row_ok 76%Z 34497%Z (1729 # 67265)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 12%nat
           (MkOuterRow 76%Z 34497%Z (1729 # 67265)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_077 : outer_strip_row_ok 77%Z 34521%Z (1753 # 67289)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 13%nat
           (MkOuterRow 77%Z 34521%Z (1753 # 67289)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_078 : outer_strip_row_ok 78%Z 34544%Z (1776 # 67312)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 14%nat
           (MkOuterRow 78%Z 34544%Z (1776 # 67312)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_079 : outer_strip_row_ok 79%Z 34567%Z (1799 # 67335)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 15%nat
           (MkOuterRow 79%Z 34567%Z (1799 # 67335)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_080 : outer_strip_row_ok 80%Z 34591%Z (1823 # 67359)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 16%nat
           (MkOuterRow 80%Z 34591%Z (1823 # 67359)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_081 : outer_strip_row_ok 81%Z 34614%Z (1846 # 67382)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 17%nat
           (MkOuterRow 81%Z 34614%Z (1846 # 67382)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_082 : outer_strip_row_ok 82%Z 34638%Z (1870 # 67406)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 18%nat
           (MkOuterRow 82%Z 34638%Z (1870 # 67406)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_083 : outer_strip_row_ok 83%Z 34661%Z (1893 # 67429)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 19%nat
           (MkOuterRow 83%Z 34661%Z (1893 # 67429)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_084 : outer_strip_row_ok 84%Z 34685%Z (1917 # 67453)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 20%nat
           (MkOuterRow 84%Z 34685%Z (1917 # 67453)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_085 : outer_strip_row_ok 85%Z 34708%Z (1940 # 67476)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 21%nat
           (MkOuterRow 85%Z 34708%Z (1940 # 67476)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_086 : outer_strip_row_ok 86%Z 34732%Z (1964 # 67500)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 22%nat
           (MkOuterRow 86%Z 34732%Z (1964 # 67500)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_087 : outer_strip_row_ok 87%Z 34755%Z (1987 # 67523)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 23%nat
           (MkOuterRow 87%Z 34755%Z (1987 # 67523)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_088 : outer_strip_row_ok 88%Z 34779%Z (2011 # 67547)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 24%nat
           (MkOuterRow 88%Z 34779%Z (2011 # 67547)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_089 : outer_strip_row_ok 89%Z 34802%Z (2034 # 67570)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 25%nat
           (MkOuterRow 89%Z 34802%Z (2034 # 67570)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_090 : outer_strip_row_ok 90%Z 34826%Z (2058 # 67594)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 26%nat
           (MkOuterRow 90%Z 34826%Z (2058 # 67594)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_091 : outer_strip_row_ok 91%Z 34849%Z (2081 # 67617)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 27%nat
           (MkOuterRow 91%Z 34849%Z (2081 # 67617)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_092 : outer_strip_row_ok 92%Z 34873%Z (2105 # 67641)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 28%nat
           (MkOuterRow 92%Z 34873%Z (2105 # 67641)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_093 : outer_strip_row_ok 93%Z 34897%Z (2129 # 67665)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 29%nat
           (MkOuterRow 93%Z 34897%Z (2129 # 67665)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_094 : outer_strip_row_ok 94%Z 34920%Z (2152 # 67688)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 30%nat
           (MkOuterRow 94%Z 34920%Z (2152 # 67688)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_095 : outer_strip_row_ok 95%Z 34944%Z (2176 # 67712)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 31%nat
           (MkOuterRow 95%Z 34944%Z (2176 # 67712)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_096 : outer_strip_row_ok 96%Z 34968%Z (2200 # 67736)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 32%nat
           (MkOuterRow 96%Z 34968%Z (2200 # 67736)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_097 : outer_strip_row_ok 97%Z 34991%Z (2223 # 67759)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 33%nat
           (MkOuterRow 97%Z 34991%Z (2223 # 67759)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_098 : outer_strip_row_ok 98%Z 35015%Z (2247 # 67783)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 34%nat
           (MkOuterRow 98%Z 35015%Z (2247 # 67783)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_099 : outer_strip_row_ok 99%Z 35039%Z (2271 # 67807)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 35%nat
           (MkOuterRow 99%Z 35039%Z (2271 # 67807)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_100 : outer_strip_row_ok 100%Z 35062%Z (2294 # 67830)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 36%nat
           (MkOuterRow 100%Z 35062%Z (2294 # 67830)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_101 : outer_strip_row_ok 101%Z 35086%Z (2318 # 67854)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 37%nat
           (MkOuterRow 101%Z 35086%Z (2318 # 67854)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_102 : outer_strip_row_ok 102%Z 35110%Z (2342 # 67878)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 38%nat
           (MkOuterRow 102%Z 35110%Z (2342 # 67878)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_103 : outer_strip_row_ok 103%Z 35134%Z (2366 # 67902)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 39%nat
           (MkOuterRow 103%Z 35134%Z (2366 # 67902)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_104 : outer_strip_row_ok 104%Z 35157%Z (2389 # 67925)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 40%nat
           (MkOuterRow 104%Z 35157%Z (2389 # 67925)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_105 : outer_strip_row_ok 105%Z 35181%Z (2413 # 67949)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 41%nat
           (MkOuterRow 105%Z 35181%Z (2413 # 67949)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_106 : outer_strip_row_ok 106%Z 35205%Z (2437 # 67973)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 42%nat
           (MkOuterRow 106%Z 35205%Z (2437 # 67973)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_107 : outer_strip_row_ok 107%Z 35229%Z (2461 # 67997)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 43%nat
           (MkOuterRow 107%Z 35229%Z (2461 # 67997)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_108 : outer_strip_row_ok 108%Z 35253%Z (2485 # 68021)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 44%nat
           (MkOuterRow 108%Z 35253%Z (2485 # 68021)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_109 : outer_strip_row_ok 109%Z 35277%Z (2509 # 68045)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 45%nat
           (MkOuterRow 109%Z 35277%Z (2509 # 68045)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_110 : outer_strip_row_ok 110%Z 35301%Z (2533 # 68069)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 46%nat
           (MkOuterRow 110%Z 35301%Z (2533 # 68069)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_111 : outer_strip_row_ok 111%Z 35324%Z (2556 # 68092)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 47%nat
           (MkOuterRow 111%Z 35324%Z (2556 # 68092)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_112 : outer_strip_row_ok 112%Z 35348%Z (2580 # 68116)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 48%nat
           (MkOuterRow 112%Z 35348%Z (2580 # 68116)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_113 : outer_strip_row_ok 113%Z 35372%Z (2604 # 68140)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 49%nat
           (MkOuterRow 113%Z 35372%Z (2604 # 68140)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_114 : outer_strip_row_ok 114%Z 35396%Z (2628 # 68164)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 50%nat
           (MkOuterRow 114%Z 35396%Z (2628 # 68164)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_115 : outer_strip_row_ok 115%Z 35420%Z (2652 # 68188)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 51%nat
           (MkOuterRow 115%Z 35420%Z (2652 # 68188)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_116 : outer_strip_row_ok 116%Z 35444%Z (2676 # 68212)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 52%nat
           (MkOuterRow 116%Z 35444%Z (2676 # 68212)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_117 : outer_strip_row_ok 117%Z 35468%Z (2700 # 68236)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 53%nat
           (MkOuterRow 117%Z 35468%Z (2700 # 68236)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_118 : outer_strip_row_ok 118%Z 35492%Z (2724 # 68260)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 54%nat
           (MkOuterRow 118%Z 35492%Z (2724 # 68260)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_119 : outer_strip_row_ok 119%Z 35516%Z (2748 # 68284)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 55%nat
           (MkOuterRow 119%Z 35516%Z (2748 # 68284)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_120 : outer_strip_row_ok 120%Z 35540%Z (2772 # 68308)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 56%nat
           (MkOuterRow 120%Z 35540%Z (2772 # 68308)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_121 : outer_strip_row_ok 121%Z 35564%Z (2796 # 68332)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 57%nat
           (MkOuterRow 121%Z 35564%Z (2796 # 68332)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_122 : outer_strip_row_ok 122%Z 35588%Z (2820 # 68356)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 58%nat
           (MkOuterRow 122%Z 35588%Z (2820 # 68356)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_123 : outer_strip_row_ok 123%Z 35613%Z (2845 # 68381)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 59%nat
           (MkOuterRow 123%Z 35613%Z (2845 # 68381)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_124 : outer_strip_row_ok 124%Z 35637%Z (2869 # 68405)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 60%nat
           (MkOuterRow 124%Z 35637%Z (2869 # 68405)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_125 : outer_strip_row_ok 125%Z 35661%Z (2893 # 68429)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 61%nat
           (MkOuterRow 125%Z 35661%Z (2893 # 68429)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_126 : outer_strip_row_ok 126%Z 35685%Z (2917 # 68453)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 62%nat
           (MkOuterRow 126%Z 35685%Z (2917 # 68453)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_127 : outer_strip_row_ok 127%Z 35709%Z (2941 # 68477)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 64%Z outer_strips_tab_0_b 63%nat
           (MkOuterRow 127%Z 35709%Z (2941 # 68477)%Q)
           outer_strips_0_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_128 : outer_strip_row_ok 128%Z 35733%Z (2965 # 68501)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 0%nat
           (MkOuterRow 128%Z 35733%Z (2965 # 68501)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_129 : outer_strip_row_ok 129%Z 35757%Z (2989 # 68525)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 1%nat
           (MkOuterRow 129%Z 35757%Z (2989 # 68525)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_130 : outer_strip_row_ok 130%Z 35782%Z (3014 # 68550)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 2%nat
           (MkOuterRow 130%Z 35782%Z (3014 # 68550)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_131 : outer_strip_row_ok 131%Z 35806%Z (3038 # 68574)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 3%nat
           (MkOuterRow 131%Z 35806%Z (3038 # 68574)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_132 : outer_strip_row_ok 132%Z 35830%Z (3062 # 68598)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 4%nat
           (MkOuterRow 132%Z 35830%Z (3062 # 68598)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_133 : outer_strip_row_ok 133%Z 35854%Z (3086 # 68622)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 5%nat
           (MkOuterRow 133%Z 35854%Z (3086 # 68622)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_134 : outer_strip_row_ok 134%Z 35879%Z (3111 # 68647)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 6%nat
           (MkOuterRow 134%Z 35879%Z (3111 # 68647)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_135 : outer_strip_row_ok 135%Z 35903%Z (3135 # 68671)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 7%nat
           (MkOuterRow 135%Z 35903%Z (3135 # 68671)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_136 : outer_strip_row_ok 136%Z 35927%Z (3159 # 68695)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 8%nat
           (MkOuterRow 136%Z 35927%Z (3159 # 68695)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_137 : outer_strip_row_ok 137%Z 35952%Z (3184 # 68720)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 9%nat
           (MkOuterRow 137%Z 35952%Z (3184 # 68720)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_138 : outer_strip_row_ok 138%Z 35976%Z (3208 # 68744)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 10%nat
           (MkOuterRow 138%Z 35976%Z (3208 # 68744)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_139 : outer_strip_row_ok 139%Z 36000%Z (3232 # 68768)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 11%nat
           (MkOuterRow 139%Z 36000%Z (3232 # 68768)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_140 : outer_strip_row_ok 140%Z 36025%Z (3257 # 68793)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 12%nat
           (MkOuterRow 140%Z 36025%Z (3257 # 68793)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_141 : outer_strip_row_ok 141%Z 36049%Z (3281 # 68817)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 13%nat
           (MkOuterRow 141%Z 36049%Z (3281 # 68817)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_142 : outer_strip_row_ok 142%Z 36074%Z (3306 # 68842)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 14%nat
           (MkOuterRow 142%Z 36074%Z (3306 # 68842)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_143 : outer_strip_row_ok 143%Z 36098%Z (3330 # 68866)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 15%nat
           (MkOuterRow 143%Z 36098%Z (3330 # 68866)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_144 : outer_strip_row_ok 144%Z 36122%Z (3354 # 68890)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 16%nat
           (MkOuterRow 144%Z 36122%Z (3354 # 68890)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_145 : outer_strip_row_ok 145%Z 36147%Z (3379 # 68915)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 17%nat
           (MkOuterRow 145%Z 36147%Z (3379 # 68915)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_146 : outer_strip_row_ok 146%Z 36171%Z (3403 # 68939)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 18%nat
           (MkOuterRow 146%Z 36171%Z (3403 # 68939)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_147 : outer_strip_row_ok 147%Z 36196%Z (3428 # 68964)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 19%nat
           (MkOuterRow 147%Z 36196%Z (3428 # 68964)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_148 : outer_strip_row_ok 148%Z 36220%Z (3452 # 68988)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 20%nat
           (MkOuterRow 148%Z 36220%Z (3452 # 68988)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_149 : outer_strip_row_ok 149%Z 36245%Z (3477 # 69013)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 21%nat
           (MkOuterRow 149%Z 36245%Z (3477 # 69013)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_150 : outer_strip_row_ok 150%Z 36269%Z (3501 # 69037)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 22%nat
           (MkOuterRow 150%Z 36269%Z (3501 # 69037)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_151 : outer_strip_row_ok 151%Z 36294%Z (3526 # 69062)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 23%nat
           (MkOuterRow 151%Z 36294%Z (3526 # 69062)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_152 : outer_strip_row_ok 152%Z 36319%Z (3551 # 69087)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 24%nat
           (MkOuterRow 152%Z 36319%Z (3551 # 69087)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_153 : outer_strip_row_ok 153%Z 36343%Z (3575 # 69111)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 25%nat
           (MkOuterRow 153%Z 36343%Z (3575 # 69111)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_154 : outer_strip_row_ok 154%Z 36368%Z (3600 # 69136)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 26%nat
           (MkOuterRow 154%Z 36368%Z (3600 # 69136)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_155 : outer_strip_row_ok 155%Z 36392%Z (3624 # 69160)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 27%nat
           (MkOuterRow 155%Z 36392%Z (3624 # 69160)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_156 : outer_strip_row_ok 156%Z 36417%Z (3649 # 69185)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 28%nat
           (MkOuterRow 156%Z 36417%Z (3649 # 69185)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_157 : outer_strip_row_ok 157%Z 36442%Z (3674 # 69210)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 29%nat
           (MkOuterRow 157%Z 36442%Z (3674 # 69210)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_158 : outer_strip_row_ok 158%Z 36466%Z (3698 # 69234)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 30%nat
           (MkOuterRow 158%Z 36466%Z (3698 # 69234)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_159 : outer_strip_row_ok 159%Z 36491%Z (3723 # 69259)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 31%nat
           (MkOuterRow 159%Z 36491%Z (3723 # 69259)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_160 : outer_strip_row_ok 160%Z 36516%Z (3748 # 69284)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 32%nat
           (MkOuterRow 160%Z 36516%Z (3748 # 69284)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_161 : outer_strip_row_ok 161%Z 36540%Z (3772 # 69308)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 33%nat
           (MkOuterRow 161%Z 36540%Z (3772 # 69308)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_162 : outer_strip_row_ok 162%Z 36565%Z (3797 # 69333)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 34%nat
           (MkOuterRow 162%Z 36565%Z (3797 # 69333)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_163 : outer_strip_row_ok 163%Z 36590%Z (3822 # 69358)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 35%nat
           (MkOuterRow 163%Z 36590%Z (3822 # 69358)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_164 : outer_strip_row_ok 164%Z 36615%Z (3847 # 69383)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 36%nat
           (MkOuterRow 164%Z 36615%Z (3847 # 69383)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_165 : outer_strip_row_ok 165%Z 36640%Z (3872 # 69408)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 37%nat
           (MkOuterRow 165%Z 36640%Z (3872 # 69408)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_166 : outer_strip_row_ok 166%Z 36664%Z (3896 # 69432)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 38%nat
           (MkOuterRow 166%Z 36664%Z (3896 # 69432)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_167 : outer_strip_row_ok 167%Z 36689%Z (3921 # 69457)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 39%nat
           (MkOuterRow 167%Z 36689%Z (3921 # 69457)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_168 : outer_strip_row_ok 168%Z 36714%Z (3946 # 69482)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 40%nat
           (MkOuterRow 168%Z 36714%Z (3946 # 69482)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_169 : outer_strip_row_ok 169%Z 36739%Z (3971 # 69507)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 41%nat
           (MkOuterRow 169%Z 36739%Z (3971 # 69507)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_170 : outer_strip_row_ok 170%Z 36764%Z (3996 # 69532)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 42%nat
           (MkOuterRow 170%Z 36764%Z (3996 # 69532)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_171 : outer_strip_row_ok 171%Z 36789%Z (4021 # 69557)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 43%nat
           (MkOuterRow 171%Z 36789%Z (4021 # 69557)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_172 : outer_strip_row_ok 172%Z 36814%Z (4046 # 69582)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 44%nat
           (MkOuterRow 172%Z 36814%Z (4046 # 69582)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_173 : outer_strip_row_ok 173%Z 36838%Z (4070 # 69606)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 45%nat
           (MkOuterRow 173%Z 36838%Z (4070 # 69606)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_174 : outer_strip_row_ok 174%Z 36863%Z (4095 # 69631)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 46%nat
           (MkOuterRow 174%Z 36863%Z (4095 # 69631)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_175 : outer_strip_row_ok 175%Z 36888%Z (4120 # 69656)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 47%nat
           (MkOuterRow 175%Z 36888%Z (4120 # 69656)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_176 : outer_strip_row_ok 176%Z 36913%Z (4145 # 69681)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 48%nat
           (MkOuterRow 176%Z 36913%Z (4145 # 69681)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_177 : outer_strip_row_ok 177%Z 36938%Z (4170 # 69706)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 49%nat
           (MkOuterRow 177%Z 36938%Z (4170 # 69706)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_178 : outer_strip_row_ok 178%Z 36963%Z (4195 # 69731)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 50%nat
           (MkOuterRow 178%Z 36963%Z (4195 # 69731)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_179 : outer_strip_row_ok 179%Z 36988%Z (4220 # 69756)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 51%nat
           (MkOuterRow 179%Z 36988%Z (4220 # 69756)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_180 : outer_strip_row_ok 180%Z 37013%Z (4245 # 69781)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 52%nat
           (MkOuterRow 180%Z 37013%Z (4245 # 69781)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_181 : outer_strip_row_ok 181%Z 37039%Z (4271 # 69807)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 53%nat
           (MkOuterRow 181%Z 37039%Z (4271 # 69807)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_182 : outer_strip_row_ok 182%Z 37064%Z (4296 # 69832)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 54%nat
           (MkOuterRow 182%Z 37064%Z (4296 # 69832)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_183 : outer_strip_row_ok 183%Z 37089%Z (4321 # 69857)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 55%nat
           (MkOuterRow 183%Z 37089%Z (4321 # 69857)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_184 : outer_strip_row_ok 184%Z 37114%Z (4346 # 69882)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 56%nat
           (MkOuterRow 184%Z 37114%Z (4346 # 69882)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_185 : outer_strip_row_ok 185%Z 37139%Z (4371 # 69907)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 57%nat
           (MkOuterRow 185%Z 37139%Z (4371 # 69907)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_186 : outer_strip_row_ok 186%Z 37164%Z (4396 # 69932)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 58%nat
           (MkOuterRow 186%Z 37164%Z (4396 # 69932)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_187 : outer_strip_row_ok 187%Z 37189%Z (4421 # 69957)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 59%nat
           (MkOuterRow 187%Z 37189%Z (4421 # 69957)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_188 : outer_strip_row_ok 188%Z 37214%Z (4446 # 69982)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 60%nat
           (MkOuterRow 188%Z 37214%Z (4446 # 69982)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_189 : outer_strip_row_ok 189%Z 37240%Z (4472 # 70008)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 61%nat
           (MkOuterRow 189%Z 37240%Z (4472 # 70008)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_190 : outer_strip_row_ok 190%Z 37265%Z (4497 # 70033)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 62%nat
           (MkOuterRow 190%Z 37265%Z (4497 # 70033)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_191 : outer_strip_row_ok 191%Z 37290%Z (4522 # 70058)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 128%Z outer_strips_tab_0_c 63%nat
           (MkOuterRow 191%Z 37290%Z (4522 # 70058)%Q)
           outer_strips_0_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_192 : outer_strip_row_ok 192%Z 37315%Z (4547 # 70083)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 0%nat
           (MkOuterRow 192%Z 37315%Z (4547 # 70083)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_193 : outer_strip_row_ok 193%Z 37341%Z (4573 # 70109)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 1%nat
           (MkOuterRow 193%Z 37341%Z (4573 # 70109)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_194 : outer_strip_row_ok 194%Z 37366%Z (4598 # 70134)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 2%nat
           (MkOuterRow 194%Z 37366%Z (4598 # 70134)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_195 : outer_strip_row_ok 195%Z 37391%Z (4623 # 70159)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 3%nat
           (MkOuterRow 195%Z 37391%Z (4623 # 70159)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_196 : outer_strip_row_ok 196%Z 37416%Z (4648 # 70184)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 4%nat
           (MkOuterRow 196%Z 37416%Z (4648 # 70184)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_197 : outer_strip_row_ok 197%Z 37442%Z (4674 # 70210)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 5%nat
           (MkOuterRow 197%Z 37442%Z (4674 # 70210)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_198 : outer_strip_row_ok 198%Z 37467%Z (4699 # 70235)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 6%nat
           (MkOuterRow 198%Z 37467%Z (4699 # 70235)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_199 : outer_strip_row_ok 199%Z 37493%Z (4725 # 70261)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 7%nat
           (MkOuterRow 199%Z 37493%Z (4725 # 70261)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_200 : outer_strip_row_ok 200%Z 37518%Z (4750 # 70286)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 8%nat
           (MkOuterRow 200%Z 37518%Z (4750 # 70286)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_201 : outer_strip_row_ok 201%Z 37543%Z (4775 # 70311)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 9%nat
           (MkOuterRow 201%Z 37543%Z (4775 # 70311)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_202 : outer_strip_row_ok 202%Z 37569%Z (4801 # 70337)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 10%nat
           (MkOuterRow 202%Z 37569%Z (4801 # 70337)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_203 : outer_strip_row_ok 203%Z 37594%Z (4826 # 70362)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 11%nat
           (MkOuterRow 203%Z 37594%Z (4826 # 70362)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_204 : outer_strip_row_ok 204%Z 37620%Z (4852 # 70388)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 12%nat
           (MkOuterRow 204%Z 37620%Z (4852 # 70388)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_205 : outer_strip_row_ok 205%Z 37645%Z (4877 # 70413)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 13%nat
           (MkOuterRow 205%Z 37645%Z (4877 # 70413)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_206 : outer_strip_row_ok 206%Z 37671%Z (4903 # 70439)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 14%nat
           (MkOuterRow 206%Z 37671%Z (4903 # 70439)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_207 : outer_strip_row_ok 207%Z 37696%Z (4928 # 70464)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 15%nat
           (MkOuterRow 207%Z 37696%Z (4928 # 70464)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_208 : outer_strip_row_ok 208%Z 37722%Z (4954 # 70490)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 16%nat
           (MkOuterRow 208%Z 37722%Z (4954 # 70490)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_209 : outer_strip_row_ok 209%Z 37747%Z (4979 # 70515)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 17%nat
           (MkOuterRow 209%Z 37747%Z (4979 # 70515)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_210 : outer_strip_row_ok 210%Z 37773%Z (5005 # 70541)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 18%nat
           (MkOuterRow 210%Z 37773%Z (5005 # 70541)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_211 : outer_strip_row_ok 211%Z 37798%Z (5030 # 70566)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 19%nat
           (MkOuterRow 211%Z 37798%Z (5030 # 70566)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_212 : outer_strip_row_ok 212%Z 37824%Z (5056 # 70592)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 20%nat
           (MkOuterRow 212%Z 37824%Z (5056 # 70592)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_213 : outer_strip_row_ok 213%Z 37850%Z (5082 # 70618)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 21%nat
           (MkOuterRow 213%Z 37850%Z (5082 # 70618)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_214 : outer_strip_row_ok 214%Z 37875%Z (5107 # 70643)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 22%nat
           (MkOuterRow 214%Z 37875%Z (5107 # 70643)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_215 : outer_strip_row_ok 215%Z 37901%Z (5133 # 70669)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 23%nat
           (MkOuterRow 215%Z 37901%Z (5133 # 70669)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_216 : outer_strip_row_ok 216%Z 37926%Z (5158 # 70694)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 24%nat
           (MkOuterRow 216%Z 37926%Z (5158 # 70694)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_217 : outer_strip_row_ok 217%Z 37952%Z (5184 # 70720)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 25%nat
           (MkOuterRow 217%Z 37952%Z (5184 # 70720)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_218 : outer_strip_row_ok 218%Z 37978%Z (5210 # 70746)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 26%nat
           (MkOuterRow 218%Z 37978%Z (5210 # 70746)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_219 : outer_strip_row_ok 219%Z 38004%Z (5236 # 70772)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 27%nat
           (MkOuterRow 219%Z 38004%Z (5236 # 70772)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_220 : outer_strip_row_ok 220%Z 38029%Z (5261 # 70797)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 28%nat
           (MkOuterRow 220%Z 38029%Z (5261 # 70797)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_221 : outer_strip_row_ok 221%Z 38055%Z (5287 # 70823)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 29%nat
           (MkOuterRow 221%Z 38055%Z (5287 # 70823)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_222 : outer_strip_row_ok 222%Z 38081%Z (5313 # 70849)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 30%nat
           (MkOuterRow 222%Z 38081%Z (5313 # 70849)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_223 : outer_strip_row_ok 223%Z 38107%Z (5339 # 70875)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 31%nat
           (MkOuterRow 223%Z 38107%Z (5339 # 70875)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_224 : outer_strip_row_ok 224%Z 38132%Z (5364 # 70900)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 32%nat
           (MkOuterRow 224%Z 38132%Z (5364 # 70900)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_225 : outer_strip_row_ok 225%Z 38158%Z (5390 # 70926)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 33%nat
           (MkOuterRow 225%Z 38158%Z (5390 # 70926)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_226 : outer_strip_row_ok 226%Z 38184%Z (5416 # 70952)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 34%nat
           (MkOuterRow 226%Z 38184%Z (5416 # 70952)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_227 : outer_strip_row_ok 227%Z 38210%Z (5442 # 70978)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 35%nat
           (MkOuterRow 227%Z 38210%Z (5442 # 70978)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_228 : outer_strip_row_ok 228%Z 38236%Z (5468 # 71004)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 36%nat
           (MkOuterRow 228%Z 38236%Z (5468 # 71004)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_229 : outer_strip_row_ok 229%Z 38262%Z (5494 # 71030)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 37%nat
           (MkOuterRow 229%Z 38262%Z (5494 # 71030)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_230 : outer_strip_row_ok 230%Z 38288%Z (5520 # 71056)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 38%nat
           (MkOuterRow 230%Z 38288%Z (5520 # 71056)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_231 : outer_strip_row_ok 231%Z 38314%Z (5546 # 71082)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 39%nat
           (MkOuterRow 231%Z 38314%Z (5546 # 71082)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_232 : outer_strip_row_ok 232%Z 38339%Z (5571 # 71107)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 40%nat
           (MkOuterRow 232%Z 38339%Z (5571 # 71107)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_233 : outer_strip_row_ok 233%Z 38365%Z (5597 # 71133)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 41%nat
           (MkOuterRow 233%Z 38365%Z (5597 # 71133)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_234 : outer_strip_row_ok 234%Z 38391%Z (5623 # 71159)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 42%nat
           (MkOuterRow 234%Z 38391%Z (5623 # 71159)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_235 : outer_strip_row_ok 235%Z 38417%Z (5649 # 71185)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 43%nat
           (MkOuterRow 235%Z 38417%Z (5649 # 71185)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_236 : outer_strip_row_ok 236%Z 38443%Z (5675 # 71211)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 44%nat
           (MkOuterRow 236%Z 38443%Z (5675 # 71211)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_237 : outer_strip_row_ok 237%Z 38469%Z (5701 # 71237)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 45%nat
           (MkOuterRow 237%Z 38469%Z (5701 # 71237)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_238 : outer_strip_row_ok 238%Z 38496%Z (5728 # 71264)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 46%nat
           (MkOuterRow 238%Z 38496%Z (5728 # 71264)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_239 : outer_strip_row_ok 239%Z 38522%Z (5754 # 71290)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 47%nat
           (MkOuterRow 239%Z 38522%Z (5754 # 71290)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_240 : outer_strip_row_ok 240%Z 38548%Z (5780 # 71316)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 48%nat
           (MkOuterRow 240%Z 38548%Z (5780 # 71316)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_241 : outer_strip_row_ok 241%Z 38574%Z (5806 # 71342)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 49%nat
           (MkOuterRow 241%Z 38574%Z (5806 # 71342)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_242 : outer_strip_row_ok 242%Z 38600%Z (5832 # 71368)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 50%nat
           (MkOuterRow 242%Z 38600%Z (5832 # 71368)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_243 : outer_strip_row_ok 243%Z 38626%Z (5858 # 71394)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 51%nat
           (MkOuterRow 243%Z 38626%Z (5858 # 71394)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_244 : outer_strip_row_ok 244%Z 38652%Z (5884 # 71420)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 52%nat
           (MkOuterRow 244%Z 38652%Z (5884 # 71420)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_245 : outer_strip_row_ok 245%Z 38678%Z (5910 # 71446)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 53%nat
           (MkOuterRow 245%Z 38678%Z (5910 # 71446)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_246 : outer_strip_row_ok 246%Z 38705%Z (5937 # 71473)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 54%nat
           (MkOuterRow 246%Z 38705%Z (5937 # 71473)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_247 : outer_strip_row_ok 247%Z 38731%Z (5963 # 71499)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 55%nat
           (MkOuterRow 247%Z 38731%Z (5963 # 71499)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_248 : outer_strip_row_ok 248%Z 38757%Z (5989 # 71525)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 56%nat
           (MkOuterRow 248%Z 38757%Z (5989 # 71525)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_249 : outer_strip_row_ok 249%Z 38783%Z (6015 # 71551)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 57%nat
           (MkOuterRow 249%Z 38783%Z (6015 # 71551)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_250 : outer_strip_row_ok 250%Z 38809%Z (6041 # 71577)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 58%nat
           (MkOuterRow 250%Z 38809%Z (6041 # 71577)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_251 : outer_strip_row_ok 251%Z 38836%Z (6068 # 71604)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 59%nat
           (MkOuterRow 251%Z 38836%Z (6068 # 71604)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_252 : outer_strip_row_ok 252%Z 38862%Z (6094 # 71630)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 60%nat
           (MkOuterRow 252%Z 38862%Z (6094 # 71630)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_253 : outer_strip_row_ok 253%Z 38888%Z (6120 # 71656)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 61%nat
           (MkOuterRow 253%Z 38888%Z (6120 # 71656)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_254 : outer_strip_row_ok 254%Z 38915%Z (6147 # 71683)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 62%nat
           (MkOuterRow 254%Z 38915%Z (6147 # 71683)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

Lemma outer_row_ok_q0_255 : outer_strip_row_ok 255%Z 38941%Z (6173 # 71709)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q0 192%Z outer_strips_tab_0_d 63%nat
           (MkOuterRow 255%Z 38941%Z (6173 # 71709)%Q)
           outer_strips_0_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
(* GRADE: C *)
Qed.

(* ==================== Section 5. Forall assembly ==================== *)

Lemma outer_Forall_app : forall (P : outer_row -> bool) (l1 l2 : list outer_row),
  forallb P l1 = true -> forallb P l2 = true -> forallb P (l1 ++ l2) = true.
Proof.
  intros P l1. induction l1 as [| x rest IH]; intros l2 H1 H2; cbn [app forallb].
  - exact H2.
  - apply Bool.andb_true_iff in H1. destruct H1 as [Hx Hrest].
    apply (proj2 (Bool.andb_true_iff _ _)). split; [exact Hx |].
    apply IH; assumption.
(* GRADE: T *)
Qed.

Lemma outer_strips_0_chunk_a : forallb outer_row_okP outer_strips_tab_0_a = true.
Proof.
  exact (outer_check_all_forallb outer_row_check_q0 outer_row_okP
           0%Z outer_strips_tab_0_a
           (fun row Hb => outer_row_ok_of_q0_check row Hb)
           outer_strips_0_chunk_a_q).
(* GRADE: C *)
Qed.

Lemma outer_strips_0_chunk_b : forallb outer_row_okP outer_strips_tab_0_b = true.
Proof.
  exact (outer_check_all_forallb outer_row_check_q0 outer_row_okP
           64%Z outer_strips_tab_0_b
           (fun row Hb => outer_row_ok_of_q0_check row Hb)
           outer_strips_0_chunk_b_q).
(* GRADE: C *)
Qed.

Lemma outer_strips_0_chunk_c : forallb outer_row_okP outer_strips_tab_0_c = true.
Proof.
  exact (outer_check_all_forallb outer_row_check_q0 outer_row_okP
           128%Z outer_strips_tab_0_c
           (fun row Hb => outer_row_ok_of_q0_check row Hb)
           outer_strips_0_chunk_c_q).
(* GRADE: C *)
Qed.

Lemma outer_strips_0_chunk_d : forallb outer_row_okP outer_strips_tab_0_d = true.
Proof.
  exact (outer_check_all_forallb outer_row_check_q0 outer_row_okP
           192%Z outer_strips_tab_0_d
           (fun row Hb => outer_row_ok_of_q0_check row Hb)
           outer_strips_0_chunk_d_q).
(* GRADE: C *)
Qed.

Lemma outer_strips_0_check : forallb outer_row_okP outer_strips_tab_0 = true.
Proof.
  exact (outer_Forall_app outer_row_okP
           ((outer_strips_tab_0_a ++ outer_strips_tab_0_b) ++ outer_strips_tab_0_c)
           outer_strips_tab_0_d
           (outer_Forall_app outer_row_okP
              (outer_strips_tab_0_a ++ outer_strips_tab_0_b)
              outer_strips_tab_0_c
              (outer_Forall_app outer_row_okP outer_strips_tab_0_a
                 outer_strips_tab_0_b
                 outer_strips_0_chunk_a outer_strips_0_chunk_b)
              outer_strips_0_chunk_c)
           outer_strips_0_chunk_d).
(* GRADE: C *)
Qed.

(* ==================== Section 6. Assumption audit ==================== *)

Print Assumptions outer_div_bounds.
Print Assumptions outer_norm32_up_spec.
Print Assumptions outer_norm32_dn_spec.
Print Assumptions outer_sq_up_spec.
Print Assumptions outer_sq_dn_spec.
Print Assumptions outer_pow1024_check_sound.
Print Assumptions outer_row_ok_of_q0_check.
Print Assumptions outer_row_pass_of_q0_check.
Print Assumptions outer_row_ok_of_nth_q0.
Print Assumptions outer_row_pass_of_nth_q0.
Print Assumptions outer_strips_0_chunk_a_q.
Print Assumptions outer_strips_0_chunk_b_q.
Print Assumptions outer_strips_0_chunk_c_q.
Print Assumptions outer_strips_0_chunk_d_q.
Print Assumptions outer_Forall_app.
Print Assumptions outer_strips_0_chunk_a.
Print Assumptions outer_strips_0_chunk_b.
Print Assumptions outer_strips_0_chunk_c.
Print Assumptions outer_strips_0_chunk_d.
Print Assumptions outer_strips_0_check.
