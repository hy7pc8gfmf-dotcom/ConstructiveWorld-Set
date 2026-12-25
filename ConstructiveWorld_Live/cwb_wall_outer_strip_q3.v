(* ===================================================================== *)
(* File        : cwb_wall_outer_strip_q3.v                               *)
(* Mission. outer-window band shard 4/4 (bands r in [768, 1024)) of      *)
(*   WP-A2-2: every shard uses the A1 template's 32-bit                  *)
(*   squaring-certificate kit with FOUR single-vm_compute chunk verdicts *)
(*   and pure-logic transfers; the kit carries _q3-suffixed names so the *)
(*   four shards can be Required together collision-free.                *)
(* Data face. the 256-row triple table (r, N_r, t) with N_r =            *)
(*   floor(32768 * 2^(r/1024)) (exact integer-root regeneration;         *)
(*   N_r^1024 <= 2^(15360+r) holds by the floor criterion) and the exact *)
(*   rational t = (N_r - 32768) / (N_r + 32768); every row re-verified   *)
(*   in exact arithmetic against both conjuncts of outer_strip_row_ok,   *)
(*   the squaring certificate simulated true on all 256 rows.            *)
(* Statements. outer_row_okP_q3, outer_strips_tab_3_a/_b/_c/_d,          *)
(*   outer_strips_tab_3, the squaring-certificate kit (div_bounds_q3,    *)
(*   norm32_up/_dn_q3 + specs, sq_up/_dn_q3 + specs,                     *)
(*   outer_pow1024_check_q3 + _sound), outer_row_check_q3, the four      *)
(*   transfer lemmas, outer_strips_3_chunk_a_q/_b_q/_c_q/_d_q,           *)
(*   outer_row_ok_q3_000.._255, outer_Forall_app_q3,                     *)
(*   outer_strips_3_chunk_a/_b/_c/_d, outer_strips_3_check.              *)
(* Verdict protocol. exactly FOUR pure vm_compute; reflexivity kernel    *)
(*   verdicts over the cheap checker; no cast-check escape hatches       *)
(*   anywhere; no symbolic solver ever sees a 1024-exponent atom.        *)
(* Dependencies. cwb_wall_outer_strip_base + cwb_rs_induct (for rsi_QofZ *)
(*   / rsi_atanhQ_sum visibility) + Stdlib. No legacy bridge module.     *)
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
Definition outer_row_okP_q3 (row : outer_row) : bool :=
  outer_strip_row_ok (outer_row_r row) (outer_row_Nr row) (outer_row_t row).

Definition outer_strips_tab_3_a : list outer_row :=
  MkOuterRow 768%Z 55108%Z (22340 # 87876)%Q ::
  MkOuterRow 769%Z 55146%Z (22378 # 87914)%Q ::
  MkOuterRow 770%Z 55183%Z (22415 # 87951)%Q ::
  MkOuterRow 771%Z 55221%Z (22453 # 87989)%Q ::
  MkOuterRow 772%Z 55258%Z (22490 # 88026)%Q ::
  MkOuterRow 773%Z 55295%Z (22527 # 88063)%Q ::
  MkOuterRow 774%Z 55333%Z (22565 # 88101)%Q ::
  MkOuterRow 775%Z 55370%Z (22602 # 88138)%Q ::
  MkOuterRow 776%Z 55408%Z (22640 # 88176)%Q ::
  MkOuterRow 777%Z 55445%Z (22677 # 88213)%Q ::
  MkOuterRow 778%Z 55483%Z (22715 # 88251)%Q ::
  MkOuterRow 779%Z 55520%Z (22752 # 88288)%Q ::
  MkOuterRow 780%Z 55558%Z (22790 # 88326)%Q ::
  MkOuterRow 781%Z 55596%Z (22828 # 88364)%Q ::
  MkOuterRow 782%Z 55633%Z (22865 # 88401)%Q ::
  MkOuterRow 783%Z 55671%Z (22903 # 88439)%Q ::
  MkOuterRow 784%Z 55709%Z (22941 # 88477)%Q ::
  MkOuterRow 785%Z 55746%Z (22978 # 88514)%Q ::
  MkOuterRow 786%Z 55784%Z (23016 # 88552)%Q ::
  MkOuterRow 787%Z 55822%Z (23054 # 88590)%Q ::
  MkOuterRow 788%Z 55860%Z (23092 # 88628)%Q ::
  MkOuterRow 789%Z 55897%Z (23129 # 88665)%Q ::
  MkOuterRow 790%Z 55935%Z (23167 # 88703)%Q ::
  MkOuterRow 791%Z 55973%Z (23205 # 88741)%Q ::
  MkOuterRow 792%Z 56011%Z (23243 # 88779)%Q ::
  MkOuterRow 793%Z 56049%Z (23281 # 88817)%Q ::
  MkOuterRow 794%Z 56087%Z (23319 # 88855)%Q ::
  MkOuterRow 795%Z 56125%Z (23357 # 88893)%Q ::
  MkOuterRow 796%Z 56163%Z (23395 # 88931)%Q ::
  MkOuterRow 797%Z 56201%Z (23433 # 88969)%Q ::
  MkOuterRow 798%Z 56239%Z (23471 # 89007)%Q ::
  MkOuterRow 799%Z 56277%Z (23509 # 89045)%Q ::
  MkOuterRow 800%Z 56315%Z (23547 # 89083)%Q ::
  MkOuterRow 801%Z 56353%Z (23585 # 89121)%Q ::
  MkOuterRow 802%Z 56392%Z (23624 # 89160)%Q ::
  MkOuterRow 803%Z 56430%Z (23662 # 89198)%Q ::
  MkOuterRow 804%Z 56468%Z (23700 # 89236)%Q ::
  MkOuterRow 805%Z 56506%Z (23738 # 89274)%Q ::
  MkOuterRow 806%Z 56544%Z (23776 # 89312)%Q ::
  MkOuterRow 807%Z 56583%Z (23815 # 89351)%Q ::
  MkOuterRow 808%Z 56621%Z (23853 # 89389)%Q ::
  MkOuterRow 809%Z 56659%Z (23891 # 89427)%Q ::
  MkOuterRow 810%Z 56698%Z (23930 # 89466)%Q ::
  MkOuterRow 811%Z 56736%Z (23968 # 89504)%Q ::
  MkOuterRow 812%Z 56775%Z (24007 # 89543)%Q ::
  MkOuterRow 813%Z 56813%Z (24045 # 89581)%Q ::
  MkOuterRow 814%Z 56851%Z (24083 # 89619)%Q ::
  MkOuterRow 815%Z 56890%Z (24122 # 89658)%Q ::
  MkOuterRow 816%Z 56928%Z (24160 # 89696)%Q ::
  MkOuterRow 817%Z 56967%Z (24199 # 89735)%Q ::
  MkOuterRow 818%Z 57006%Z (24238 # 89774)%Q ::
  MkOuterRow 819%Z 57044%Z (24276 # 89812)%Q ::
  MkOuterRow 820%Z 57083%Z (24315 # 89851)%Q ::
  MkOuterRow 821%Z 57121%Z (24353 # 89889)%Q ::
  MkOuterRow 822%Z 57160%Z (24392 # 89928)%Q ::
  MkOuterRow 823%Z 57199%Z (24431 # 89967)%Q ::
  MkOuterRow 824%Z 57238%Z (24470 # 90006)%Q ::
  MkOuterRow 825%Z 57276%Z (24508 # 90044)%Q ::
  MkOuterRow 826%Z 57315%Z (24547 # 90083)%Q ::
  MkOuterRow 827%Z 57354%Z (24586 # 90122)%Q ::
  MkOuterRow 828%Z 57393%Z (24625 # 90161)%Q ::
  MkOuterRow 829%Z 57432%Z (24664 # 90200)%Q ::
  MkOuterRow 830%Z 57471%Z (24703 # 90239)%Q ::
  MkOuterRow 831%Z 57509%Z (24741 # 90277)%Q ::
  nil.

Definition outer_strips_tab_3_b : list outer_row :=
  MkOuterRow 832%Z 57548%Z (24780 # 90316)%Q ::
  MkOuterRow 833%Z 57587%Z (24819 # 90355)%Q ::
  MkOuterRow 834%Z 57626%Z (24858 # 90394)%Q ::
  MkOuterRow 835%Z 57665%Z (24897 # 90433)%Q ::
  MkOuterRow 836%Z 57704%Z (24936 # 90472)%Q ::
  MkOuterRow 837%Z 57743%Z (24975 # 90511)%Q ::
  MkOuterRow 838%Z 57783%Z (25015 # 90551)%Q ::
  MkOuterRow 839%Z 57822%Z (25054 # 90590)%Q ::
  MkOuterRow 840%Z 57861%Z (25093 # 90629)%Q ::
  MkOuterRow 841%Z 57900%Z (25132 # 90668)%Q ::
  MkOuterRow 842%Z 57939%Z (25171 # 90707)%Q ::
  MkOuterRow 843%Z 57978%Z (25210 # 90746)%Q ::
  MkOuterRow 844%Z 58018%Z (25250 # 90786)%Q ::
  MkOuterRow 845%Z 58057%Z (25289 # 90825)%Q ::
  MkOuterRow 846%Z 58096%Z (25328 # 90864)%Q ::
  MkOuterRow 847%Z 58136%Z (25368 # 90904)%Q ::
  MkOuterRow 848%Z 58175%Z (25407 # 90943)%Q ::
  MkOuterRow 849%Z 58214%Z (25446 # 90982)%Q ::
  MkOuterRow 850%Z 58254%Z (25486 # 91022)%Q ::
  MkOuterRow 851%Z 58293%Z (25525 # 91061)%Q ::
  MkOuterRow 852%Z 58333%Z (25565 # 91101)%Q ::
  MkOuterRow 853%Z 58372%Z (25604 # 91140)%Q ::
  MkOuterRow 854%Z 58412%Z (25644 # 91180)%Q ::
  MkOuterRow 855%Z 58451%Z (25683 # 91219)%Q ::
  MkOuterRow 856%Z 58491%Z (25723 # 91259)%Q ::
  MkOuterRow 857%Z 58531%Z (25763 # 91299)%Q ::
  MkOuterRow 858%Z 58570%Z (25802 # 91338)%Q ::
  MkOuterRow 859%Z 58610%Z (25842 # 91378)%Q ::
  MkOuterRow 860%Z 58650%Z (25882 # 91418)%Q ::
  MkOuterRow 861%Z 58689%Z (25921 # 91457)%Q ::
  MkOuterRow 862%Z 58729%Z (25961 # 91497)%Q ::
  MkOuterRow 863%Z 58769%Z (26001 # 91537)%Q ::
  MkOuterRow 864%Z 58809%Z (26041 # 91577)%Q ::
  MkOuterRow 865%Z 58848%Z (26080 # 91616)%Q ::
  MkOuterRow 866%Z 58888%Z (26120 # 91656)%Q ::
  MkOuterRow 867%Z 58928%Z (26160 # 91696)%Q ::
  MkOuterRow 868%Z 58968%Z (26200 # 91736)%Q ::
  MkOuterRow 869%Z 59008%Z (26240 # 91776)%Q ::
  MkOuterRow 870%Z 59048%Z (26280 # 91816)%Q ::
  MkOuterRow 871%Z 59088%Z (26320 # 91856)%Q ::
  MkOuterRow 872%Z 59128%Z (26360 # 91896)%Q ::
  MkOuterRow 873%Z 59168%Z (26400 # 91936)%Q ::
  MkOuterRow 874%Z 59208%Z (26440 # 91976)%Q ::
  MkOuterRow 875%Z 59248%Z (26480 # 92016)%Q ::
  MkOuterRow 876%Z 59288%Z (26520 # 92056)%Q ::
  MkOuterRow 877%Z 59328%Z (26560 # 92096)%Q ::
  MkOuterRow 878%Z 59368%Z (26600 # 92136)%Q ::
  MkOuterRow 879%Z 59409%Z (26641 # 92177)%Q ::
  MkOuterRow 880%Z 59449%Z (26681 # 92217)%Q ::
  MkOuterRow 881%Z 59489%Z (26721 # 92257)%Q ::
  MkOuterRow 882%Z 59529%Z (26761 # 92297)%Q ::
  MkOuterRow 883%Z 59570%Z (26802 # 92338)%Q ::
  MkOuterRow 884%Z 59610%Z (26842 # 92378)%Q ::
  MkOuterRow 885%Z 59650%Z (26882 # 92418)%Q ::
  MkOuterRow 886%Z 59691%Z (26923 # 92459)%Q ::
  MkOuterRow 887%Z 59731%Z (26963 # 92499)%Q ::
  MkOuterRow 888%Z 59772%Z (27004 # 92540)%Q ::
  MkOuterRow 889%Z 59812%Z (27044 # 92580)%Q ::
  MkOuterRow 890%Z 59853%Z (27085 # 92621)%Q ::
  MkOuterRow 891%Z 59893%Z (27125 # 92661)%Q ::
  MkOuterRow 892%Z 59934%Z (27166 # 92702)%Q ::
  MkOuterRow 893%Z 59974%Z (27206 # 92742)%Q ::
  MkOuterRow 894%Z 60015%Z (27247 # 92783)%Q ::
  MkOuterRow 895%Z 60056%Z (27288 # 92824)%Q ::
  nil.

Definition outer_strips_tab_3_c : list outer_row :=
  MkOuterRow 896%Z 60096%Z (27328 # 92864)%Q ::
  MkOuterRow 897%Z 60137%Z (27369 # 92905)%Q ::
  MkOuterRow 898%Z 60178%Z (27410 # 92946)%Q ::
  MkOuterRow 899%Z 60218%Z (27450 # 92986)%Q ::
  MkOuterRow 900%Z 60259%Z (27491 # 93027)%Q ::
  MkOuterRow 901%Z 60300%Z (27532 # 93068)%Q ::
  MkOuterRow 902%Z 60341%Z (27573 # 93109)%Q ::
  MkOuterRow 903%Z 60382%Z (27614 # 93150)%Q ::
  MkOuterRow 904%Z 60423%Z (27655 # 93191)%Q ::
  MkOuterRow 905%Z 60464%Z (27696 # 93232)%Q ::
  MkOuterRow 906%Z 60504%Z (27736 # 93272)%Q ::
  MkOuterRow 907%Z 60545%Z (27777 # 93313)%Q ::
  MkOuterRow 908%Z 60586%Z (27818 # 93354)%Q ::
  MkOuterRow 909%Z 60627%Z (27859 # 93395)%Q ::
  MkOuterRow 910%Z 60668%Z (27900 # 93436)%Q ::
  MkOuterRow 911%Z 60710%Z (27942 # 93478)%Q ::
  MkOuterRow 912%Z 60751%Z (27983 # 93519)%Q ::
  MkOuterRow 913%Z 60792%Z (28024 # 93560)%Q ::
  MkOuterRow 914%Z 60833%Z (28065 # 93601)%Q ::
  MkOuterRow 915%Z 60874%Z (28106 # 93642)%Q ::
  MkOuterRow 916%Z 60915%Z (28147 # 93683)%Q ::
  MkOuterRow 917%Z 60957%Z (28189 # 93725)%Q ::
  MkOuterRow 918%Z 60998%Z (28230 # 93766)%Q ::
  MkOuterRow 919%Z 61039%Z (28271 # 93807)%Q ::
  MkOuterRow 920%Z 61081%Z (28313 # 93849)%Q ::
  MkOuterRow 921%Z 61122%Z (28354 # 93890)%Q ::
  MkOuterRow 922%Z 61163%Z (28395 # 93931)%Q ::
  MkOuterRow 923%Z 61205%Z (28437 # 93973)%Q ::
  MkOuterRow 924%Z 61246%Z (28478 # 94014)%Q ::
  MkOuterRow 925%Z 61288%Z (28520 # 94056)%Q ::
  MkOuterRow 926%Z 61329%Z (28561 # 94097)%Q ::
  MkOuterRow 927%Z 61371%Z (28603 # 94139)%Q ::
  MkOuterRow 928%Z 61412%Z (28644 # 94180)%Q ::
  MkOuterRow 929%Z 61454%Z (28686 # 94222)%Q ::
  MkOuterRow 930%Z 61495%Z (28727 # 94263)%Q ::
  MkOuterRow 931%Z 61537%Z (28769 # 94305)%Q ::
  MkOuterRow 932%Z 61579%Z (28811 # 94347)%Q ::
  MkOuterRow 933%Z 61620%Z (28852 # 94388)%Q ::
  MkOuterRow 934%Z 61662%Z (28894 # 94430)%Q ::
  MkOuterRow 935%Z 61704%Z (28936 # 94472)%Q ::
  MkOuterRow 936%Z 61746%Z (28978 # 94514)%Q ::
  MkOuterRow 937%Z 61788%Z (29020 # 94556)%Q ::
  MkOuterRow 938%Z 61829%Z (29061 # 94597)%Q ::
  MkOuterRow 939%Z 61871%Z (29103 # 94639)%Q ::
  MkOuterRow 940%Z 61913%Z (29145 # 94681)%Q ::
  MkOuterRow 941%Z 61955%Z (29187 # 94723)%Q ::
  MkOuterRow 942%Z 61997%Z (29229 # 94765)%Q ::
  MkOuterRow 943%Z 62039%Z (29271 # 94807)%Q ::
  MkOuterRow 944%Z 62081%Z (29313 # 94849)%Q ::
  MkOuterRow 945%Z 62123%Z (29355 # 94891)%Q ::
  MkOuterRow 946%Z 62165%Z (29397 # 94933)%Q ::
  MkOuterRow 947%Z 62207%Z (29439 # 94975)%Q ::
  MkOuterRow 948%Z 62249%Z (29481 # 95017)%Q ::
  MkOuterRow 949%Z 62291%Z (29523 # 95059)%Q ::
  MkOuterRow 950%Z 62334%Z (29566 # 95102)%Q ::
  MkOuterRow 951%Z 62376%Z (29608 # 95144)%Q ::
  MkOuterRow 952%Z 62418%Z (29650 # 95186)%Q ::
  MkOuterRow 953%Z 62460%Z (29692 # 95228)%Q ::
  MkOuterRow 954%Z 62503%Z (29735 # 95271)%Q ::
  MkOuterRow 955%Z 62545%Z (29777 # 95313)%Q ::
  MkOuterRow 956%Z 62587%Z (29819 # 95355)%Q ::
  MkOuterRow 957%Z 62630%Z (29862 # 95398)%Q ::
  MkOuterRow 958%Z 62672%Z (29904 # 95440)%Q ::
  MkOuterRow 959%Z 62715%Z (29947 # 95483)%Q ::
  nil.

Definition outer_strips_tab_3_d : list outer_row :=
  MkOuterRow 960%Z 62757%Z (29989 # 95525)%Q ::
  MkOuterRow 961%Z 62799%Z (30031 # 95567)%Q ::
  MkOuterRow 962%Z 62842%Z (30074 # 95610)%Q ::
  MkOuterRow 963%Z 62885%Z (30117 # 95653)%Q ::
  MkOuterRow 964%Z 62927%Z (30159 # 95695)%Q ::
  MkOuterRow 965%Z 62970%Z (30202 # 95738)%Q ::
  MkOuterRow 966%Z 63012%Z (30244 # 95780)%Q ::
  MkOuterRow 967%Z 63055%Z (30287 # 95823)%Q ::
  MkOuterRow 968%Z 63098%Z (30330 # 95866)%Q ::
  MkOuterRow 969%Z 63140%Z (30372 # 95908)%Q ::
  MkOuterRow 970%Z 63183%Z (30415 # 95951)%Q ::
  MkOuterRow 971%Z 63226%Z (30458 # 95994)%Q ::
  MkOuterRow 972%Z 63269%Z (30501 # 96037)%Q ::
  MkOuterRow 973%Z 63312%Z (30544 # 96080)%Q ::
  MkOuterRow 974%Z 63355%Z (30587 # 96123)%Q ::
  MkOuterRow 975%Z 63397%Z (30629 # 96165)%Q ::
  MkOuterRow 976%Z 63440%Z (30672 # 96208)%Q ::
  MkOuterRow 977%Z 63483%Z (30715 # 96251)%Q ::
  MkOuterRow 978%Z 63526%Z (30758 # 96294)%Q ::
  MkOuterRow 979%Z 63569%Z (30801 # 96337)%Q ::
  MkOuterRow 980%Z 63612%Z (30844 # 96380)%Q ::
  MkOuterRow 981%Z 63655%Z (30887 # 96423)%Q ::
  MkOuterRow 982%Z 63699%Z (30931 # 96467)%Q ::
  MkOuterRow 983%Z 63742%Z (30974 # 96510)%Q ::
  MkOuterRow 984%Z 63785%Z (31017 # 96553)%Q ::
  MkOuterRow 985%Z 63828%Z (31060 # 96596)%Q ::
  MkOuterRow 986%Z 63871%Z (31103 # 96639)%Q ::
  MkOuterRow 987%Z 63915%Z (31147 # 96683)%Q ::
  MkOuterRow 988%Z 63958%Z (31190 # 96726)%Q ::
  MkOuterRow 989%Z 64001%Z (31233 # 96769)%Q ::
  MkOuterRow 990%Z 64044%Z (31276 # 96812)%Q ::
  MkOuterRow 991%Z 64088%Z (31320 # 96856)%Q ::
  MkOuterRow 992%Z 64131%Z (31363 # 96899)%Q ::
  MkOuterRow 993%Z 64175%Z (31407 # 96943)%Q ::
  MkOuterRow 994%Z 64218%Z (31450 # 96986)%Q ::
  MkOuterRow 995%Z 64262%Z (31494 # 97030)%Q ::
  MkOuterRow 996%Z 64305%Z (31537 # 97073)%Q ::
  MkOuterRow 997%Z 64349%Z (31581 # 97117)%Q ::
  MkOuterRow 998%Z 64392%Z (31624 # 97160)%Q ::
  MkOuterRow 999%Z 64436%Z (31668 # 97204)%Q ::
  MkOuterRow 1000%Z 64479%Z (31711 # 97247)%Q ::
  MkOuterRow 1001%Z 64523%Z (31755 # 97291)%Q ::
  MkOuterRow 1002%Z 64567%Z (31799 # 97335)%Q ::
  MkOuterRow 1003%Z 64611%Z (31843 # 97379)%Q ::
  MkOuterRow 1004%Z 64654%Z (31886 # 97422)%Q ::
  MkOuterRow 1005%Z 64698%Z (31930 # 97466)%Q ::
  MkOuterRow 1006%Z 64742%Z (31974 # 97510)%Q ::
  MkOuterRow 1007%Z 64786%Z (32018 # 97554)%Q ::
  MkOuterRow 1008%Z 64830%Z (32062 # 97598)%Q ::
  MkOuterRow 1009%Z 64873%Z (32105 # 97641)%Q ::
  MkOuterRow 1010%Z 64917%Z (32149 # 97685)%Q ::
  MkOuterRow 1011%Z 64961%Z (32193 # 97729)%Q ::
  MkOuterRow 1012%Z 65005%Z (32237 # 97773)%Q ::
  MkOuterRow 1013%Z 65049%Z (32281 # 97817)%Q ::
  MkOuterRow 1014%Z 65093%Z (32325 # 97861)%Q ::
  MkOuterRow 1015%Z 65137%Z (32369 # 97905)%Q ::
  MkOuterRow 1016%Z 65182%Z (32414 # 97950)%Q ::
  MkOuterRow 1017%Z 65226%Z (32458 # 97994)%Q ::
  MkOuterRow 1018%Z 65270%Z (32502 # 98038)%Q ::
  MkOuterRow 1019%Z 65314%Z (32546 # 98082)%Q ::
  MkOuterRow 1020%Z 65358%Z (32590 # 98126)%Q ::
  MkOuterRow 1021%Z 65403%Z (32635 # 98171)%Q ::
  MkOuterRow 1022%Z 65447%Z (32679 # 98215)%Q ::
  MkOuterRow 1023%Z 65491%Z (32723 # 98259)%Q ::
  nil.

Definition outer_strips_tab_3 : list outer_row :=
  outer_strips_tab_3_a ++ outer_strips_tab_3_b ++
  outer_strips_tab_3_c ++ outer_strips_tab_3_d.

(* ==================== Section 1. 32-bit squaring certificates for x^1024 ==================== *)

(* Transplanted from the green A1 template cwb_wall_hstep_strip.v (renamed
   with the _q3 suffix so the four shards can be Required together without
   name collisions); the direction of the final comparison is flipped for
   the lower pin. *)

Lemma outer_div_bounds_q3 : forall x d : Z,
  (0 < d)%Z -> ((x / d) * d <= x < (x / d + 1) * d)%Z.
Proof.
  intros x d Hd.
  pose proof (Z.div_mod x d ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound x d Hd) as [Hm0 Hm1].
  split.
  - rewrite Z.mul_comm. lia.
  - rewrite Z.mul_add_distr_r, Z.mul_1_l, Z.mul_comm. lia.
Qed.

Definition outer_norm32_up_q3 (m : Z) : Z * Z :=
  let b := Z.log2 m in
  if Z.leb b 31%Z then (m, 0%Z)
  else let sh := (b - 31)%Z in ((Z.shiftr m sh + 1)%Z, sh).

Definition outer_norm32_dn_q3 (m : Z) : Z * Z :=
  let b := Z.log2 m in
  if Z.leb b 31%Z then (m, 0%Z)
  else let sh := (b - 31)%Z in (Z.shiftr m sh, sh).

Lemma outer_norm32_up_spec_q3 : forall m : Z,
  (0 <= m)%Z ->
  match outer_norm32_up_q3 m with
  | (m', sh) => (0 <= m' /\ 0 <= sh /\ m <= m' * Z.pow 2 sh)%Z
  end.
Proof.
  intros m Hm. unfold outer_norm32_up_q3. cbv zeta.
  destruct (Z.leb (Z.log2 m) 31%Z) eqn:Hb.
  - change (Z.pow 2 0) with 1%Z. lia.
  - apply Z.leb_gt in Hb.
    set (sh := (Z.log2 m - 31)%Z).
    assert (Hsh : (0 <= sh)%Z) by (unfold sh; lia).
    rewrite Z.shiftr_div_pow2 by exact Hsh.
    assert (Hp2 : (0 < Z.pow 2 sh)%Z) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.div_pos m (Z.pow 2 sh) Hm Hp2) as Hq0.
    pose proof (outer_div_bounds_q3 m (Z.pow 2 sh) Hp2) as [_ Hhi].
    lia.
Qed.

Lemma outer_norm32_dn_spec_q3 : forall m : Z,
  (0 <= m)%Z ->
  match outer_norm32_dn_q3 m with
  | (m', sh) => (0 <= m' /\ 0 <= sh /\ m' * Z.pow 2 sh <= m)%Z
  end.
Proof.
  intros m Hm. unfold outer_norm32_dn_q3. cbv zeta.
  destruct (Z.leb (Z.log2 m) 31%Z) eqn:Hb.
  - change (Z.pow 2 0) with 1%Z. lia.
  - apply Z.leb_gt in Hb.
    set (sh := (Z.log2 m - 31)%Z).
    assert (Hsh : (0 <= sh)%Z) by (unfold sh; lia).
    rewrite Z.shiftr_div_pow2 by exact Hsh.
    assert (Hp2 : (0 < Z.pow 2 sh)%Z) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.div_pos m (Z.pow 2 sh) Hm Hp2) as Hq0.
    pose proof (outer_div_bounds_q3 m (Z.pow 2 sh) Hp2) as [Hlo _].
    lia.
Qed.

Fixpoint outer_sq_up_q3 (k : nat) (m s : Z) : Z * Z :=
  match k with
  | O => (m, s)
  | S k' =>
      match outer_norm32_up_q3 (m * m)%Z with
      | (m', sh) => outer_sq_up_q3 k' m' (2 * s + sh)%Z
      end
  end.

Fixpoint outer_sq_dn_q3 (k : nat) (m s : Z) : Z * Z :=
  match k with
  | O => (m, s)
  | S k' =>
      match outer_norm32_dn_q3 (m * m)%Z with
      | (m', sh) => outer_sq_dn_q3 k' m' (2 * s + sh)%Z
      end
  end.

Lemma outer_sq_up_spec_q3 : forall (k : nat) (x m s : Z),
  (0 <= x)%Z -> (0 <= m)%Z -> (0 <= s)%Z -> (x <= m * Z.pow 2 s)%Z ->
  match outer_sq_up_q3 k m s with
  | (mf, sf) => (0 <= mf /\ 0 <= sf /\ Z.pow x (Z.pow 2 (Z.of_nat k)) <= mf * Z.pow 2 sf)%Z
  end.
Proof.
  induction k as [| k' IH]; intros x m s Hx Hm Hs Hle.
  - cbn [outer_sq_up_q3].
    change (Z.of_nat 0) with 0%Z.
    change (Z.pow 2 0) with 1%Z.
    rewrite Z.pow_1_r.
    split; [exact Hm | split; [exact Hs | exact Hle]].
  - cbn [outer_sq_up_q3].
    pose proof (outer_norm32_up_spec_q3 (m * m)%Z ltac:(nia)) as Hn.
    destruct (outer_norm32_up_q3 (m * m)%Z) as [m' sh] eqn:En.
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
    destruct (outer_sq_up_q3 k' m' (2 * s + sh)%Z) as [mf sf] eqn:Ef.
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
Qed.

Lemma outer_sq_dn_spec_q3 : forall (k : nat) (x m s : Z),
  (0 <= x)%Z -> (0 <= m)%Z -> (0 <= s)%Z -> (m * Z.pow 2 s <= x)%Z ->
  match outer_sq_dn_q3 k m s with
  | (mf, sf) => (0 <= mf /\ 0 <= sf /\ mf * Z.pow 2 sf <= Z.pow x (Z.pow 2 (Z.of_nat k)))%Z
  end.
Proof.
  induction k as [| k' IH]; intros x m s Hx Hm Hs Hle.
  - cbn [outer_sq_dn_q3].
    change (Z.of_nat 0) with 0%Z.
    change (Z.pow 2 0) with 1%Z.
    rewrite Z.pow_1_r.
    split; [exact Hm | split; [exact Hs | exact Hle]].
  - cbn [outer_sq_dn_q3].
    pose proof (outer_norm32_dn_spec_q3 (m * m)%Z ltac:(nia)) as Hn.
    destruct (outer_norm32_dn_q3 (m * m)%Z) as [m' sh] eqn:En.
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
    destruct (outer_sq_dn_q3 k' m' (2 * s + sh)%Z) as [mf sf] eqn:Ef.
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
Qed.

(* The cheap giant-power comparison: 10 rounds of 32-bit rounded
   squarings on each side, then a pure shift comparison.  Every kernel
   number involved stays at or under ~64 bits. *)
Definition outer_pow1024_check_q3 (r N D : Z) : bool :=
  match outer_sq_up_q3 10%nat N 0%Z, outer_sq_dn_q3 10%nat D 0%Z with
  | (mN, sN), (mD, sD) =>
      let eL := (r + sD)%Z in
      if Z.leb sN eL then Z.leb mN (Z.shiftl mD (eL - sN)%Z)
      else Z.leb (Z.shiftl mN (sN - eL)%Z) mD
  end.

Lemma outer_pow1024_check_q3_sound : forall r N D : Z,
  (0 <= r)%Z -> (0 <= N)%Z -> (0 <= D)%Z ->
  outer_pow1024_check_q3 r N D = true ->
  (Z.pow N 1024%Z <= Z.pow 2%Z r * Z.pow D 1024%Z)%Z.
Proof.
  intros r N D Hr HN HD Hchk.
  unfold outer_pow1024_check_q3 in Hchk.
  assert (HN0 : (N <= N * Z.pow 2 0)%Z) by (change (Z.pow 2 0) with 1%Z; lia).
  assert (HD0 : (D * Z.pow 2 0 <= D)%Z) by (change (Z.pow 2 0) with 1%Z; lia).
  pose proof (outer_sq_up_spec_q3 10%nat N N 0%Z HN HN ltac:(lia) HN0) as Hup.
  pose proof (outer_sq_dn_spec_q3 10%nat D D 0%Z HD HD ltac:(lia) HD0) as Hdn.
  destruct (outer_sq_up_q3 10%nat N 0%Z) as [mN sN] eqn:Eup.
  try rewrite Eup in Hup. try rewrite Eup in Hchk.
  destruct (outer_sq_dn_q3 10%nat D 0%Z) as [mD sD] eqn:Edn.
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
Qed.

(* ==================== Section 2. Cheap row checker and the transfers ==================== *)

(* The cheap boolean row checker: the giant-power conjunct of the base
   leaf's outer_row_check is replaced by outer_pow1024_check_q3 ORed with
   an exact-equality fallback (r = 0 and N_r = D) kept for structural
   uniformity with shard 1 (unused on this shard: every band r >= 768 has
   strictly positive slack); the remaining conjuncts (band nonnegativity,
   the scale floor D <= N_r, the tangent Qeq pin, and the log lower bound)
   are all small-number kernel comparisons. *)
Definition outer_row_check_q3 (row : outer_row) : bool :=
  andb (Z.leb 0%Z (outer_row_r row))
       (andb (orb (outer_pow1024_check_q3 (outer_row_r row) (outer_row_Nr row) outer_D)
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

Lemma outer_row_ok_of_q3_check : forall row : outer_row,
  outer_row_check_q3 row = true ->
  outer_strip_row_ok (outer_row_r row) (outer_row_Nr row) (outer_row_t row) = true.
Proof.
  intros row Hchk. unfold outer_row_check_q3 in Hchk.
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
    + exact (outer_pow1024_check_q3_sound (outer_row_r row) (outer_row_Nr row) outer_D
               Hr_b HN0 HD0 Hpow_b).
    + apply andb_true_iff in Hexact. destruct Hexact as [Hr0_b HND_b].
      apply Z.eqb_eq in Hr0_b. apply Z.eqb_eq in HND_b.
      rewrite Hr0_b, HND_b.
      change (Z.pow 2%Z 0%Z) with 1%Z.
      rewrite Z.mul_1_l.
      apply Z.le_refl.
  - exact Hle_b.
Qed.

Lemma outer_row_pass_of_q3_check : forall row : outer_row,
  outer_row_check_q3 row = true ->
  outer_row_pass (outer_row_r row) (outer_row_Nr row) (outer_row_t row) = true.
Proof.
  intros row Hchk. unfold outer_row_check_q3 in Hchk.
  destruct (proj1 (Bool.andb_true_iff _ _) Hchk) as [Hr_b Hrest].
  destruct (proj1 (Bool.andb_true_iff _ _) Hrest) as [Hpow_orb Hchk2].
  destruct (proj1 (Bool.andb_true_iff _ _) Hchk2) as [HDN_b Hchk3].
  destruct (proj1 (Bool.andb_true_iff _ _) Hchk3) as [Heq_b Hle_b].
  unfold outer_row_pass. apply (proj2 (Bool.andb_true_iff _ _)). split.
  - exact (outer_row_ok_of_q3_check row Hchk).
  - apply (proj2 (Bool.andb_true_iff _ _)). split; [exact HDN_b | exact Heq_b].
Qed.

(* Generic nth-indexed derivations: one per target face, shared by all
   four chunks. *)
Lemma outer_row_ok_of_nth_q3 : forall (idx : Z) (tbl : list outer_row)
                                      (k : nat) (row : outer_row),
  outer_check_all outer_row_check_q3 idx tbl = true ->
  nth_error tbl k = Some row ->
  outer_strip_row_ok (outer_row_r row) (outer_row_Nr row) (outer_row_t row) = true.
Proof.
  intros idx tbl k row Hchk Hnth.
  pose proof (outer_check_all_nth outer_row_check_q3 tbl idx k row Hchk Hnth) as Hidx.
  destruct ((proj1 (Bool.andb_true_iff _ _)) (eq_of_id Hidx)) as [_ Hb].
  exact (outer_row_ok_of_q3_check row Hb).
Qed.

Lemma outer_row_pass_of_nth_q3 : forall (idx : Z) (tbl : list outer_row)
                                        (k : nat) (row : outer_row),
  outer_check_all outer_row_check_q3 idx tbl = true ->
  nth_error tbl k = Some row ->
  outer_row_pass (outer_row_r row) (outer_row_Nr row) (outer_row_t row) = true.
Proof.
  intros idx tbl k row Hchk Hnth.
  pose proof (outer_check_all_nth outer_row_check_q3 tbl idx k row Hchk Hnth) as Hidx.
  destruct ((proj1 (Bool.andb_true_iff _ _)) (eq_of_id Hidx)) as [_ Hb].
  exact (outer_row_pass_of_q3_check row Hb).
Qed.

(* ==================== Section 3. The four cheap chunk verdicts ==================== *)

Lemma outer_strips_3_chunk_a_q : outer_check_all outer_row_check_q3 768%Z outer_strips_tab_3_a = true.
Proof. vm_compute. reflexivity. Qed.

Lemma outer_strips_3_chunk_b_q : outer_check_all outer_row_check_q3 832%Z outer_strips_tab_3_b = true.
Proof. vm_compute. reflexivity. Qed.

Lemma outer_strips_3_chunk_c_q : outer_check_all outer_row_check_q3 896%Z outer_strips_tab_3_c = true.
Proof. vm_compute. reflexivity. Qed.

Lemma outer_strips_3_chunk_d_q : outer_check_all outer_row_check_q3 960%Z outer_strips_tab_3_d = true.
Proof. vm_compute. reflexivity. Qed.

(* ==================== Section 4. The 256 named row lemmas (derived) ==================== *)

Lemma outer_row_ok_q3_000 : outer_strip_row_ok 768%Z 55108%Z (22340 # 87876)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 0%nat
           (MkOuterRow 768%Z 55108%Z (22340 # 87876)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_001 : outer_strip_row_ok 769%Z 55146%Z (22378 # 87914)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 1%nat
           (MkOuterRow 769%Z 55146%Z (22378 # 87914)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_002 : outer_strip_row_ok 770%Z 55183%Z (22415 # 87951)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 2%nat
           (MkOuterRow 770%Z 55183%Z (22415 # 87951)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_003 : outer_strip_row_ok 771%Z 55221%Z (22453 # 87989)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 3%nat
           (MkOuterRow 771%Z 55221%Z (22453 # 87989)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_004 : outer_strip_row_ok 772%Z 55258%Z (22490 # 88026)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 4%nat
           (MkOuterRow 772%Z 55258%Z (22490 # 88026)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_005 : outer_strip_row_ok 773%Z 55295%Z (22527 # 88063)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 5%nat
           (MkOuterRow 773%Z 55295%Z (22527 # 88063)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_006 : outer_strip_row_ok 774%Z 55333%Z (22565 # 88101)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 6%nat
           (MkOuterRow 774%Z 55333%Z (22565 # 88101)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_007 : outer_strip_row_ok 775%Z 55370%Z (22602 # 88138)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 7%nat
           (MkOuterRow 775%Z 55370%Z (22602 # 88138)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_008 : outer_strip_row_ok 776%Z 55408%Z (22640 # 88176)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 8%nat
           (MkOuterRow 776%Z 55408%Z (22640 # 88176)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_009 : outer_strip_row_ok 777%Z 55445%Z (22677 # 88213)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 9%nat
           (MkOuterRow 777%Z 55445%Z (22677 # 88213)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_010 : outer_strip_row_ok 778%Z 55483%Z (22715 # 88251)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 10%nat
           (MkOuterRow 778%Z 55483%Z (22715 # 88251)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_011 : outer_strip_row_ok 779%Z 55520%Z (22752 # 88288)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 11%nat
           (MkOuterRow 779%Z 55520%Z (22752 # 88288)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_012 : outer_strip_row_ok 780%Z 55558%Z (22790 # 88326)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 12%nat
           (MkOuterRow 780%Z 55558%Z (22790 # 88326)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_013 : outer_strip_row_ok 781%Z 55596%Z (22828 # 88364)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 13%nat
           (MkOuterRow 781%Z 55596%Z (22828 # 88364)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_014 : outer_strip_row_ok 782%Z 55633%Z (22865 # 88401)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 14%nat
           (MkOuterRow 782%Z 55633%Z (22865 # 88401)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_015 : outer_strip_row_ok 783%Z 55671%Z (22903 # 88439)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 15%nat
           (MkOuterRow 783%Z 55671%Z (22903 # 88439)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_016 : outer_strip_row_ok 784%Z 55709%Z (22941 # 88477)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 16%nat
           (MkOuterRow 784%Z 55709%Z (22941 # 88477)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_017 : outer_strip_row_ok 785%Z 55746%Z (22978 # 88514)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 17%nat
           (MkOuterRow 785%Z 55746%Z (22978 # 88514)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_018 : outer_strip_row_ok 786%Z 55784%Z (23016 # 88552)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 18%nat
           (MkOuterRow 786%Z 55784%Z (23016 # 88552)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_019 : outer_strip_row_ok 787%Z 55822%Z (23054 # 88590)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 19%nat
           (MkOuterRow 787%Z 55822%Z (23054 # 88590)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_020 : outer_strip_row_ok 788%Z 55860%Z (23092 # 88628)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 20%nat
           (MkOuterRow 788%Z 55860%Z (23092 # 88628)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_021 : outer_strip_row_ok 789%Z 55897%Z (23129 # 88665)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 21%nat
           (MkOuterRow 789%Z 55897%Z (23129 # 88665)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_022 : outer_strip_row_ok 790%Z 55935%Z (23167 # 88703)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 22%nat
           (MkOuterRow 790%Z 55935%Z (23167 # 88703)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_023 : outer_strip_row_ok 791%Z 55973%Z (23205 # 88741)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 23%nat
           (MkOuterRow 791%Z 55973%Z (23205 # 88741)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_024 : outer_strip_row_ok 792%Z 56011%Z (23243 # 88779)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 24%nat
           (MkOuterRow 792%Z 56011%Z (23243 # 88779)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_025 : outer_strip_row_ok 793%Z 56049%Z (23281 # 88817)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 25%nat
           (MkOuterRow 793%Z 56049%Z (23281 # 88817)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_026 : outer_strip_row_ok 794%Z 56087%Z (23319 # 88855)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 26%nat
           (MkOuterRow 794%Z 56087%Z (23319 # 88855)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_027 : outer_strip_row_ok 795%Z 56125%Z (23357 # 88893)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 27%nat
           (MkOuterRow 795%Z 56125%Z (23357 # 88893)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_028 : outer_strip_row_ok 796%Z 56163%Z (23395 # 88931)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 28%nat
           (MkOuterRow 796%Z 56163%Z (23395 # 88931)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_029 : outer_strip_row_ok 797%Z 56201%Z (23433 # 88969)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 29%nat
           (MkOuterRow 797%Z 56201%Z (23433 # 88969)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_030 : outer_strip_row_ok 798%Z 56239%Z (23471 # 89007)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 30%nat
           (MkOuterRow 798%Z 56239%Z (23471 # 89007)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_031 : outer_strip_row_ok 799%Z 56277%Z (23509 # 89045)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 31%nat
           (MkOuterRow 799%Z 56277%Z (23509 # 89045)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_032 : outer_strip_row_ok 800%Z 56315%Z (23547 # 89083)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 32%nat
           (MkOuterRow 800%Z 56315%Z (23547 # 89083)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_033 : outer_strip_row_ok 801%Z 56353%Z (23585 # 89121)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 33%nat
           (MkOuterRow 801%Z 56353%Z (23585 # 89121)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_034 : outer_strip_row_ok 802%Z 56392%Z (23624 # 89160)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 34%nat
           (MkOuterRow 802%Z 56392%Z (23624 # 89160)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_035 : outer_strip_row_ok 803%Z 56430%Z (23662 # 89198)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 35%nat
           (MkOuterRow 803%Z 56430%Z (23662 # 89198)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_036 : outer_strip_row_ok 804%Z 56468%Z (23700 # 89236)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 36%nat
           (MkOuterRow 804%Z 56468%Z (23700 # 89236)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_037 : outer_strip_row_ok 805%Z 56506%Z (23738 # 89274)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 37%nat
           (MkOuterRow 805%Z 56506%Z (23738 # 89274)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_038 : outer_strip_row_ok 806%Z 56544%Z (23776 # 89312)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 38%nat
           (MkOuterRow 806%Z 56544%Z (23776 # 89312)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_039 : outer_strip_row_ok 807%Z 56583%Z (23815 # 89351)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 39%nat
           (MkOuterRow 807%Z 56583%Z (23815 # 89351)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_040 : outer_strip_row_ok 808%Z 56621%Z (23853 # 89389)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 40%nat
           (MkOuterRow 808%Z 56621%Z (23853 # 89389)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_041 : outer_strip_row_ok 809%Z 56659%Z (23891 # 89427)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 41%nat
           (MkOuterRow 809%Z 56659%Z (23891 # 89427)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_042 : outer_strip_row_ok 810%Z 56698%Z (23930 # 89466)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 42%nat
           (MkOuterRow 810%Z 56698%Z (23930 # 89466)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_043 : outer_strip_row_ok 811%Z 56736%Z (23968 # 89504)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 43%nat
           (MkOuterRow 811%Z 56736%Z (23968 # 89504)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_044 : outer_strip_row_ok 812%Z 56775%Z (24007 # 89543)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 44%nat
           (MkOuterRow 812%Z 56775%Z (24007 # 89543)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_045 : outer_strip_row_ok 813%Z 56813%Z (24045 # 89581)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 45%nat
           (MkOuterRow 813%Z 56813%Z (24045 # 89581)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_046 : outer_strip_row_ok 814%Z 56851%Z (24083 # 89619)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 46%nat
           (MkOuterRow 814%Z 56851%Z (24083 # 89619)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_047 : outer_strip_row_ok 815%Z 56890%Z (24122 # 89658)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 47%nat
           (MkOuterRow 815%Z 56890%Z (24122 # 89658)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_048 : outer_strip_row_ok 816%Z 56928%Z (24160 # 89696)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 48%nat
           (MkOuterRow 816%Z 56928%Z (24160 # 89696)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_049 : outer_strip_row_ok 817%Z 56967%Z (24199 # 89735)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 49%nat
           (MkOuterRow 817%Z 56967%Z (24199 # 89735)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_050 : outer_strip_row_ok 818%Z 57006%Z (24238 # 89774)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 50%nat
           (MkOuterRow 818%Z 57006%Z (24238 # 89774)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_051 : outer_strip_row_ok 819%Z 57044%Z (24276 # 89812)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 51%nat
           (MkOuterRow 819%Z 57044%Z (24276 # 89812)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_052 : outer_strip_row_ok 820%Z 57083%Z (24315 # 89851)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 52%nat
           (MkOuterRow 820%Z 57083%Z (24315 # 89851)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_053 : outer_strip_row_ok 821%Z 57121%Z (24353 # 89889)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 53%nat
           (MkOuterRow 821%Z 57121%Z (24353 # 89889)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_054 : outer_strip_row_ok 822%Z 57160%Z (24392 # 89928)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 54%nat
           (MkOuterRow 822%Z 57160%Z (24392 # 89928)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_055 : outer_strip_row_ok 823%Z 57199%Z (24431 # 89967)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 55%nat
           (MkOuterRow 823%Z 57199%Z (24431 # 89967)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_056 : outer_strip_row_ok 824%Z 57238%Z (24470 # 90006)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 56%nat
           (MkOuterRow 824%Z 57238%Z (24470 # 90006)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_057 : outer_strip_row_ok 825%Z 57276%Z (24508 # 90044)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 57%nat
           (MkOuterRow 825%Z 57276%Z (24508 # 90044)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_058 : outer_strip_row_ok 826%Z 57315%Z (24547 # 90083)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 58%nat
           (MkOuterRow 826%Z 57315%Z (24547 # 90083)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_059 : outer_strip_row_ok 827%Z 57354%Z (24586 # 90122)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 59%nat
           (MkOuterRow 827%Z 57354%Z (24586 # 90122)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_060 : outer_strip_row_ok 828%Z 57393%Z (24625 # 90161)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 60%nat
           (MkOuterRow 828%Z 57393%Z (24625 # 90161)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_061 : outer_strip_row_ok 829%Z 57432%Z (24664 # 90200)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 61%nat
           (MkOuterRow 829%Z 57432%Z (24664 # 90200)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_062 : outer_strip_row_ok 830%Z 57471%Z (24703 # 90239)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 62%nat
           (MkOuterRow 830%Z 57471%Z (24703 # 90239)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_063 : outer_strip_row_ok 831%Z 57509%Z (24741 # 90277)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 768%Z outer_strips_tab_3_a 63%nat
           (MkOuterRow 831%Z 57509%Z (24741 # 90277)%Q)
           outer_strips_3_chunk_a_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_064 : outer_strip_row_ok 832%Z 57548%Z (24780 # 90316)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 0%nat
           (MkOuterRow 832%Z 57548%Z (24780 # 90316)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_065 : outer_strip_row_ok 833%Z 57587%Z (24819 # 90355)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 1%nat
           (MkOuterRow 833%Z 57587%Z (24819 # 90355)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_066 : outer_strip_row_ok 834%Z 57626%Z (24858 # 90394)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 2%nat
           (MkOuterRow 834%Z 57626%Z (24858 # 90394)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_067 : outer_strip_row_ok 835%Z 57665%Z (24897 # 90433)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 3%nat
           (MkOuterRow 835%Z 57665%Z (24897 # 90433)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_068 : outer_strip_row_ok 836%Z 57704%Z (24936 # 90472)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 4%nat
           (MkOuterRow 836%Z 57704%Z (24936 # 90472)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_069 : outer_strip_row_ok 837%Z 57743%Z (24975 # 90511)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 5%nat
           (MkOuterRow 837%Z 57743%Z (24975 # 90511)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_070 : outer_strip_row_ok 838%Z 57783%Z (25015 # 90551)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 6%nat
           (MkOuterRow 838%Z 57783%Z (25015 # 90551)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_071 : outer_strip_row_ok 839%Z 57822%Z (25054 # 90590)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 7%nat
           (MkOuterRow 839%Z 57822%Z (25054 # 90590)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_072 : outer_strip_row_ok 840%Z 57861%Z (25093 # 90629)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 8%nat
           (MkOuterRow 840%Z 57861%Z (25093 # 90629)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_073 : outer_strip_row_ok 841%Z 57900%Z (25132 # 90668)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 9%nat
           (MkOuterRow 841%Z 57900%Z (25132 # 90668)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_074 : outer_strip_row_ok 842%Z 57939%Z (25171 # 90707)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 10%nat
           (MkOuterRow 842%Z 57939%Z (25171 # 90707)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_075 : outer_strip_row_ok 843%Z 57978%Z (25210 # 90746)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 11%nat
           (MkOuterRow 843%Z 57978%Z (25210 # 90746)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_076 : outer_strip_row_ok 844%Z 58018%Z (25250 # 90786)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 12%nat
           (MkOuterRow 844%Z 58018%Z (25250 # 90786)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_077 : outer_strip_row_ok 845%Z 58057%Z (25289 # 90825)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 13%nat
           (MkOuterRow 845%Z 58057%Z (25289 # 90825)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_078 : outer_strip_row_ok 846%Z 58096%Z (25328 # 90864)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 14%nat
           (MkOuterRow 846%Z 58096%Z (25328 # 90864)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_079 : outer_strip_row_ok 847%Z 58136%Z (25368 # 90904)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 15%nat
           (MkOuterRow 847%Z 58136%Z (25368 # 90904)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_080 : outer_strip_row_ok 848%Z 58175%Z (25407 # 90943)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 16%nat
           (MkOuterRow 848%Z 58175%Z (25407 # 90943)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_081 : outer_strip_row_ok 849%Z 58214%Z (25446 # 90982)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 17%nat
           (MkOuterRow 849%Z 58214%Z (25446 # 90982)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_082 : outer_strip_row_ok 850%Z 58254%Z (25486 # 91022)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 18%nat
           (MkOuterRow 850%Z 58254%Z (25486 # 91022)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_083 : outer_strip_row_ok 851%Z 58293%Z (25525 # 91061)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 19%nat
           (MkOuterRow 851%Z 58293%Z (25525 # 91061)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_084 : outer_strip_row_ok 852%Z 58333%Z (25565 # 91101)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 20%nat
           (MkOuterRow 852%Z 58333%Z (25565 # 91101)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_085 : outer_strip_row_ok 853%Z 58372%Z (25604 # 91140)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 21%nat
           (MkOuterRow 853%Z 58372%Z (25604 # 91140)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_086 : outer_strip_row_ok 854%Z 58412%Z (25644 # 91180)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 22%nat
           (MkOuterRow 854%Z 58412%Z (25644 # 91180)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_087 : outer_strip_row_ok 855%Z 58451%Z (25683 # 91219)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 23%nat
           (MkOuterRow 855%Z 58451%Z (25683 # 91219)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_088 : outer_strip_row_ok 856%Z 58491%Z (25723 # 91259)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 24%nat
           (MkOuterRow 856%Z 58491%Z (25723 # 91259)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_089 : outer_strip_row_ok 857%Z 58531%Z (25763 # 91299)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 25%nat
           (MkOuterRow 857%Z 58531%Z (25763 # 91299)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_090 : outer_strip_row_ok 858%Z 58570%Z (25802 # 91338)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 26%nat
           (MkOuterRow 858%Z 58570%Z (25802 # 91338)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_091 : outer_strip_row_ok 859%Z 58610%Z (25842 # 91378)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 27%nat
           (MkOuterRow 859%Z 58610%Z (25842 # 91378)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_092 : outer_strip_row_ok 860%Z 58650%Z (25882 # 91418)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 28%nat
           (MkOuterRow 860%Z 58650%Z (25882 # 91418)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_093 : outer_strip_row_ok 861%Z 58689%Z (25921 # 91457)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 29%nat
           (MkOuterRow 861%Z 58689%Z (25921 # 91457)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_094 : outer_strip_row_ok 862%Z 58729%Z (25961 # 91497)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 30%nat
           (MkOuterRow 862%Z 58729%Z (25961 # 91497)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_095 : outer_strip_row_ok 863%Z 58769%Z (26001 # 91537)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 31%nat
           (MkOuterRow 863%Z 58769%Z (26001 # 91537)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_096 : outer_strip_row_ok 864%Z 58809%Z (26041 # 91577)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 32%nat
           (MkOuterRow 864%Z 58809%Z (26041 # 91577)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_097 : outer_strip_row_ok 865%Z 58848%Z (26080 # 91616)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 33%nat
           (MkOuterRow 865%Z 58848%Z (26080 # 91616)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_098 : outer_strip_row_ok 866%Z 58888%Z (26120 # 91656)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 34%nat
           (MkOuterRow 866%Z 58888%Z (26120 # 91656)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_099 : outer_strip_row_ok 867%Z 58928%Z (26160 # 91696)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 35%nat
           (MkOuterRow 867%Z 58928%Z (26160 # 91696)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_100 : outer_strip_row_ok 868%Z 58968%Z (26200 # 91736)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 36%nat
           (MkOuterRow 868%Z 58968%Z (26200 # 91736)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_101 : outer_strip_row_ok 869%Z 59008%Z (26240 # 91776)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 37%nat
           (MkOuterRow 869%Z 59008%Z (26240 # 91776)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_102 : outer_strip_row_ok 870%Z 59048%Z (26280 # 91816)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 38%nat
           (MkOuterRow 870%Z 59048%Z (26280 # 91816)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_103 : outer_strip_row_ok 871%Z 59088%Z (26320 # 91856)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 39%nat
           (MkOuterRow 871%Z 59088%Z (26320 # 91856)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_104 : outer_strip_row_ok 872%Z 59128%Z (26360 # 91896)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 40%nat
           (MkOuterRow 872%Z 59128%Z (26360 # 91896)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_105 : outer_strip_row_ok 873%Z 59168%Z (26400 # 91936)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 41%nat
           (MkOuterRow 873%Z 59168%Z (26400 # 91936)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_106 : outer_strip_row_ok 874%Z 59208%Z (26440 # 91976)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 42%nat
           (MkOuterRow 874%Z 59208%Z (26440 # 91976)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_107 : outer_strip_row_ok 875%Z 59248%Z (26480 # 92016)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 43%nat
           (MkOuterRow 875%Z 59248%Z (26480 # 92016)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_108 : outer_strip_row_ok 876%Z 59288%Z (26520 # 92056)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 44%nat
           (MkOuterRow 876%Z 59288%Z (26520 # 92056)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_109 : outer_strip_row_ok 877%Z 59328%Z (26560 # 92096)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 45%nat
           (MkOuterRow 877%Z 59328%Z (26560 # 92096)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_110 : outer_strip_row_ok 878%Z 59368%Z (26600 # 92136)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 46%nat
           (MkOuterRow 878%Z 59368%Z (26600 # 92136)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_111 : outer_strip_row_ok 879%Z 59409%Z (26641 # 92177)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 47%nat
           (MkOuterRow 879%Z 59409%Z (26641 # 92177)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_112 : outer_strip_row_ok 880%Z 59449%Z (26681 # 92217)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 48%nat
           (MkOuterRow 880%Z 59449%Z (26681 # 92217)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_113 : outer_strip_row_ok 881%Z 59489%Z (26721 # 92257)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 49%nat
           (MkOuterRow 881%Z 59489%Z (26721 # 92257)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_114 : outer_strip_row_ok 882%Z 59529%Z (26761 # 92297)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 50%nat
           (MkOuterRow 882%Z 59529%Z (26761 # 92297)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_115 : outer_strip_row_ok 883%Z 59570%Z (26802 # 92338)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 51%nat
           (MkOuterRow 883%Z 59570%Z (26802 # 92338)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_116 : outer_strip_row_ok 884%Z 59610%Z (26842 # 92378)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 52%nat
           (MkOuterRow 884%Z 59610%Z (26842 # 92378)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_117 : outer_strip_row_ok 885%Z 59650%Z (26882 # 92418)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 53%nat
           (MkOuterRow 885%Z 59650%Z (26882 # 92418)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_118 : outer_strip_row_ok 886%Z 59691%Z (26923 # 92459)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 54%nat
           (MkOuterRow 886%Z 59691%Z (26923 # 92459)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_119 : outer_strip_row_ok 887%Z 59731%Z (26963 # 92499)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 55%nat
           (MkOuterRow 887%Z 59731%Z (26963 # 92499)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_120 : outer_strip_row_ok 888%Z 59772%Z (27004 # 92540)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 56%nat
           (MkOuterRow 888%Z 59772%Z (27004 # 92540)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_121 : outer_strip_row_ok 889%Z 59812%Z (27044 # 92580)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 57%nat
           (MkOuterRow 889%Z 59812%Z (27044 # 92580)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_122 : outer_strip_row_ok 890%Z 59853%Z (27085 # 92621)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 58%nat
           (MkOuterRow 890%Z 59853%Z (27085 # 92621)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_123 : outer_strip_row_ok 891%Z 59893%Z (27125 # 92661)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 59%nat
           (MkOuterRow 891%Z 59893%Z (27125 # 92661)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_124 : outer_strip_row_ok 892%Z 59934%Z (27166 # 92702)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 60%nat
           (MkOuterRow 892%Z 59934%Z (27166 # 92702)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_125 : outer_strip_row_ok 893%Z 59974%Z (27206 # 92742)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 61%nat
           (MkOuterRow 893%Z 59974%Z (27206 # 92742)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_126 : outer_strip_row_ok 894%Z 60015%Z (27247 # 92783)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 62%nat
           (MkOuterRow 894%Z 60015%Z (27247 # 92783)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_127 : outer_strip_row_ok 895%Z 60056%Z (27288 # 92824)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 832%Z outer_strips_tab_3_b 63%nat
           (MkOuterRow 895%Z 60056%Z (27288 # 92824)%Q)
           outer_strips_3_chunk_b_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_128 : outer_strip_row_ok 896%Z 60096%Z (27328 # 92864)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 0%nat
           (MkOuterRow 896%Z 60096%Z (27328 # 92864)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_129 : outer_strip_row_ok 897%Z 60137%Z (27369 # 92905)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 1%nat
           (MkOuterRow 897%Z 60137%Z (27369 # 92905)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_130 : outer_strip_row_ok 898%Z 60178%Z (27410 # 92946)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 2%nat
           (MkOuterRow 898%Z 60178%Z (27410 # 92946)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_131 : outer_strip_row_ok 899%Z 60218%Z (27450 # 92986)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 3%nat
           (MkOuterRow 899%Z 60218%Z (27450 # 92986)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_132 : outer_strip_row_ok 900%Z 60259%Z (27491 # 93027)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 4%nat
           (MkOuterRow 900%Z 60259%Z (27491 # 93027)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_133 : outer_strip_row_ok 901%Z 60300%Z (27532 # 93068)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 5%nat
           (MkOuterRow 901%Z 60300%Z (27532 # 93068)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_134 : outer_strip_row_ok 902%Z 60341%Z (27573 # 93109)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 6%nat
           (MkOuterRow 902%Z 60341%Z (27573 # 93109)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_135 : outer_strip_row_ok 903%Z 60382%Z (27614 # 93150)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 7%nat
           (MkOuterRow 903%Z 60382%Z (27614 # 93150)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_136 : outer_strip_row_ok 904%Z 60423%Z (27655 # 93191)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 8%nat
           (MkOuterRow 904%Z 60423%Z (27655 # 93191)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_137 : outer_strip_row_ok 905%Z 60464%Z (27696 # 93232)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 9%nat
           (MkOuterRow 905%Z 60464%Z (27696 # 93232)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_138 : outer_strip_row_ok 906%Z 60504%Z (27736 # 93272)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 10%nat
           (MkOuterRow 906%Z 60504%Z (27736 # 93272)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_139 : outer_strip_row_ok 907%Z 60545%Z (27777 # 93313)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 11%nat
           (MkOuterRow 907%Z 60545%Z (27777 # 93313)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_140 : outer_strip_row_ok 908%Z 60586%Z (27818 # 93354)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 12%nat
           (MkOuterRow 908%Z 60586%Z (27818 # 93354)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_141 : outer_strip_row_ok 909%Z 60627%Z (27859 # 93395)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 13%nat
           (MkOuterRow 909%Z 60627%Z (27859 # 93395)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_142 : outer_strip_row_ok 910%Z 60668%Z (27900 # 93436)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 14%nat
           (MkOuterRow 910%Z 60668%Z (27900 # 93436)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_143 : outer_strip_row_ok 911%Z 60710%Z (27942 # 93478)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 15%nat
           (MkOuterRow 911%Z 60710%Z (27942 # 93478)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_144 : outer_strip_row_ok 912%Z 60751%Z (27983 # 93519)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 16%nat
           (MkOuterRow 912%Z 60751%Z (27983 # 93519)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_145 : outer_strip_row_ok 913%Z 60792%Z (28024 # 93560)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 17%nat
           (MkOuterRow 913%Z 60792%Z (28024 # 93560)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_146 : outer_strip_row_ok 914%Z 60833%Z (28065 # 93601)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 18%nat
           (MkOuterRow 914%Z 60833%Z (28065 # 93601)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_147 : outer_strip_row_ok 915%Z 60874%Z (28106 # 93642)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 19%nat
           (MkOuterRow 915%Z 60874%Z (28106 # 93642)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_148 : outer_strip_row_ok 916%Z 60915%Z (28147 # 93683)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 20%nat
           (MkOuterRow 916%Z 60915%Z (28147 # 93683)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_149 : outer_strip_row_ok 917%Z 60957%Z (28189 # 93725)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 21%nat
           (MkOuterRow 917%Z 60957%Z (28189 # 93725)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_150 : outer_strip_row_ok 918%Z 60998%Z (28230 # 93766)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 22%nat
           (MkOuterRow 918%Z 60998%Z (28230 # 93766)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_151 : outer_strip_row_ok 919%Z 61039%Z (28271 # 93807)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 23%nat
           (MkOuterRow 919%Z 61039%Z (28271 # 93807)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_152 : outer_strip_row_ok 920%Z 61081%Z (28313 # 93849)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 24%nat
           (MkOuterRow 920%Z 61081%Z (28313 # 93849)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_153 : outer_strip_row_ok 921%Z 61122%Z (28354 # 93890)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 25%nat
           (MkOuterRow 921%Z 61122%Z (28354 # 93890)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_154 : outer_strip_row_ok 922%Z 61163%Z (28395 # 93931)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 26%nat
           (MkOuterRow 922%Z 61163%Z (28395 # 93931)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_155 : outer_strip_row_ok 923%Z 61205%Z (28437 # 93973)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 27%nat
           (MkOuterRow 923%Z 61205%Z (28437 # 93973)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_156 : outer_strip_row_ok 924%Z 61246%Z (28478 # 94014)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 28%nat
           (MkOuterRow 924%Z 61246%Z (28478 # 94014)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_157 : outer_strip_row_ok 925%Z 61288%Z (28520 # 94056)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 29%nat
           (MkOuterRow 925%Z 61288%Z (28520 # 94056)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_158 : outer_strip_row_ok 926%Z 61329%Z (28561 # 94097)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 30%nat
           (MkOuterRow 926%Z 61329%Z (28561 # 94097)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_159 : outer_strip_row_ok 927%Z 61371%Z (28603 # 94139)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 31%nat
           (MkOuterRow 927%Z 61371%Z (28603 # 94139)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_160 : outer_strip_row_ok 928%Z 61412%Z (28644 # 94180)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 32%nat
           (MkOuterRow 928%Z 61412%Z (28644 # 94180)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_161 : outer_strip_row_ok 929%Z 61454%Z (28686 # 94222)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 33%nat
           (MkOuterRow 929%Z 61454%Z (28686 # 94222)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_162 : outer_strip_row_ok 930%Z 61495%Z (28727 # 94263)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 34%nat
           (MkOuterRow 930%Z 61495%Z (28727 # 94263)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_163 : outer_strip_row_ok 931%Z 61537%Z (28769 # 94305)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 35%nat
           (MkOuterRow 931%Z 61537%Z (28769 # 94305)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_164 : outer_strip_row_ok 932%Z 61579%Z (28811 # 94347)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 36%nat
           (MkOuterRow 932%Z 61579%Z (28811 # 94347)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_165 : outer_strip_row_ok 933%Z 61620%Z (28852 # 94388)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 37%nat
           (MkOuterRow 933%Z 61620%Z (28852 # 94388)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_166 : outer_strip_row_ok 934%Z 61662%Z (28894 # 94430)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 38%nat
           (MkOuterRow 934%Z 61662%Z (28894 # 94430)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_167 : outer_strip_row_ok 935%Z 61704%Z (28936 # 94472)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 39%nat
           (MkOuterRow 935%Z 61704%Z (28936 # 94472)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_168 : outer_strip_row_ok 936%Z 61746%Z (28978 # 94514)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 40%nat
           (MkOuterRow 936%Z 61746%Z (28978 # 94514)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_169 : outer_strip_row_ok 937%Z 61788%Z (29020 # 94556)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 41%nat
           (MkOuterRow 937%Z 61788%Z (29020 # 94556)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_170 : outer_strip_row_ok 938%Z 61829%Z (29061 # 94597)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 42%nat
           (MkOuterRow 938%Z 61829%Z (29061 # 94597)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_171 : outer_strip_row_ok 939%Z 61871%Z (29103 # 94639)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 43%nat
           (MkOuterRow 939%Z 61871%Z (29103 # 94639)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_172 : outer_strip_row_ok 940%Z 61913%Z (29145 # 94681)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 44%nat
           (MkOuterRow 940%Z 61913%Z (29145 # 94681)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_173 : outer_strip_row_ok 941%Z 61955%Z (29187 # 94723)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 45%nat
           (MkOuterRow 941%Z 61955%Z (29187 # 94723)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_174 : outer_strip_row_ok 942%Z 61997%Z (29229 # 94765)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 46%nat
           (MkOuterRow 942%Z 61997%Z (29229 # 94765)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_175 : outer_strip_row_ok 943%Z 62039%Z (29271 # 94807)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 47%nat
           (MkOuterRow 943%Z 62039%Z (29271 # 94807)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_176 : outer_strip_row_ok 944%Z 62081%Z (29313 # 94849)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 48%nat
           (MkOuterRow 944%Z 62081%Z (29313 # 94849)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_177 : outer_strip_row_ok 945%Z 62123%Z (29355 # 94891)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 49%nat
           (MkOuterRow 945%Z 62123%Z (29355 # 94891)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_178 : outer_strip_row_ok 946%Z 62165%Z (29397 # 94933)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 50%nat
           (MkOuterRow 946%Z 62165%Z (29397 # 94933)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_179 : outer_strip_row_ok 947%Z 62207%Z (29439 # 94975)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 51%nat
           (MkOuterRow 947%Z 62207%Z (29439 # 94975)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_180 : outer_strip_row_ok 948%Z 62249%Z (29481 # 95017)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 52%nat
           (MkOuterRow 948%Z 62249%Z (29481 # 95017)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_181 : outer_strip_row_ok 949%Z 62291%Z (29523 # 95059)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 53%nat
           (MkOuterRow 949%Z 62291%Z (29523 # 95059)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_182 : outer_strip_row_ok 950%Z 62334%Z (29566 # 95102)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 54%nat
           (MkOuterRow 950%Z 62334%Z (29566 # 95102)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_183 : outer_strip_row_ok 951%Z 62376%Z (29608 # 95144)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 55%nat
           (MkOuterRow 951%Z 62376%Z (29608 # 95144)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_184 : outer_strip_row_ok 952%Z 62418%Z (29650 # 95186)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 56%nat
           (MkOuterRow 952%Z 62418%Z (29650 # 95186)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_185 : outer_strip_row_ok 953%Z 62460%Z (29692 # 95228)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 57%nat
           (MkOuterRow 953%Z 62460%Z (29692 # 95228)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_186 : outer_strip_row_ok 954%Z 62503%Z (29735 # 95271)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 58%nat
           (MkOuterRow 954%Z 62503%Z (29735 # 95271)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_187 : outer_strip_row_ok 955%Z 62545%Z (29777 # 95313)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 59%nat
           (MkOuterRow 955%Z 62545%Z (29777 # 95313)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_188 : outer_strip_row_ok 956%Z 62587%Z (29819 # 95355)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 60%nat
           (MkOuterRow 956%Z 62587%Z (29819 # 95355)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_189 : outer_strip_row_ok 957%Z 62630%Z (29862 # 95398)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 61%nat
           (MkOuterRow 957%Z 62630%Z (29862 # 95398)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_190 : outer_strip_row_ok 958%Z 62672%Z (29904 # 95440)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 62%nat
           (MkOuterRow 958%Z 62672%Z (29904 # 95440)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_191 : outer_strip_row_ok 959%Z 62715%Z (29947 # 95483)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 896%Z outer_strips_tab_3_c 63%nat
           (MkOuterRow 959%Z 62715%Z (29947 # 95483)%Q)
           outer_strips_3_chunk_c_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_192 : outer_strip_row_ok 960%Z 62757%Z (29989 # 95525)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 0%nat
           (MkOuterRow 960%Z 62757%Z (29989 # 95525)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_193 : outer_strip_row_ok 961%Z 62799%Z (30031 # 95567)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 1%nat
           (MkOuterRow 961%Z 62799%Z (30031 # 95567)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_194 : outer_strip_row_ok 962%Z 62842%Z (30074 # 95610)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 2%nat
           (MkOuterRow 962%Z 62842%Z (30074 # 95610)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_195 : outer_strip_row_ok 963%Z 62885%Z (30117 # 95653)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 3%nat
           (MkOuterRow 963%Z 62885%Z (30117 # 95653)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_196 : outer_strip_row_ok 964%Z 62927%Z (30159 # 95695)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 4%nat
           (MkOuterRow 964%Z 62927%Z (30159 # 95695)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_197 : outer_strip_row_ok 965%Z 62970%Z (30202 # 95738)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 5%nat
           (MkOuterRow 965%Z 62970%Z (30202 # 95738)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_198 : outer_strip_row_ok 966%Z 63012%Z (30244 # 95780)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 6%nat
           (MkOuterRow 966%Z 63012%Z (30244 # 95780)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_199 : outer_strip_row_ok 967%Z 63055%Z (30287 # 95823)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 7%nat
           (MkOuterRow 967%Z 63055%Z (30287 # 95823)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_200 : outer_strip_row_ok 968%Z 63098%Z (30330 # 95866)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 8%nat
           (MkOuterRow 968%Z 63098%Z (30330 # 95866)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_201 : outer_strip_row_ok 969%Z 63140%Z (30372 # 95908)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 9%nat
           (MkOuterRow 969%Z 63140%Z (30372 # 95908)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_202 : outer_strip_row_ok 970%Z 63183%Z (30415 # 95951)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 10%nat
           (MkOuterRow 970%Z 63183%Z (30415 # 95951)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_203 : outer_strip_row_ok 971%Z 63226%Z (30458 # 95994)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 11%nat
           (MkOuterRow 971%Z 63226%Z (30458 # 95994)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_204 : outer_strip_row_ok 972%Z 63269%Z (30501 # 96037)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 12%nat
           (MkOuterRow 972%Z 63269%Z (30501 # 96037)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_205 : outer_strip_row_ok 973%Z 63312%Z (30544 # 96080)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 13%nat
           (MkOuterRow 973%Z 63312%Z (30544 # 96080)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_206 : outer_strip_row_ok 974%Z 63355%Z (30587 # 96123)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 14%nat
           (MkOuterRow 974%Z 63355%Z (30587 # 96123)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_207 : outer_strip_row_ok 975%Z 63397%Z (30629 # 96165)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 15%nat
           (MkOuterRow 975%Z 63397%Z (30629 # 96165)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_208 : outer_strip_row_ok 976%Z 63440%Z (30672 # 96208)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 16%nat
           (MkOuterRow 976%Z 63440%Z (30672 # 96208)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_209 : outer_strip_row_ok 977%Z 63483%Z (30715 # 96251)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 17%nat
           (MkOuterRow 977%Z 63483%Z (30715 # 96251)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_210 : outer_strip_row_ok 978%Z 63526%Z (30758 # 96294)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 18%nat
           (MkOuterRow 978%Z 63526%Z (30758 # 96294)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_211 : outer_strip_row_ok 979%Z 63569%Z (30801 # 96337)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 19%nat
           (MkOuterRow 979%Z 63569%Z (30801 # 96337)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_212 : outer_strip_row_ok 980%Z 63612%Z (30844 # 96380)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 20%nat
           (MkOuterRow 980%Z 63612%Z (30844 # 96380)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_213 : outer_strip_row_ok 981%Z 63655%Z (30887 # 96423)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 21%nat
           (MkOuterRow 981%Z 63655%Z (30887 # 96423)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_214 : outer_strip_row_ok 982%Z 63699%Z (30931 # 96467)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 22%nat
           (MkOuterRow 982%Z 63699%Z (30931 # 96467)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_215 : outer_strip_row_ok 983%Z 63742%Z (30974 # 96510)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 23%nat
           (MkOuterRow 983%Z 63742%Z (30974 # 96510)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_216 : outer_strip_row_ok 984%Z 63785%Z (31017 # 96553)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 24%nat
           (MkOuterRow 984%Z 63785%Z (31017 # 96553)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_217 : outer_strip_row_ok 985%Z 63828%Z (31060 # 96596)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 25%nat
           (MkOuterRow 985%Z 63828%Z (31060 # 96596)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_218 : outer_strip_row_ok 986%Z 63871%Z (31103 # 96639)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 26%nat
           (MkOuterRow 986%Z 63871%Z (31103 # 96639)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_219 : outer_strip_row_ok 987%Z 63915%Z (31147 # 96683)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 27%nat
           (MkOuterRow 987%Z 63915%Z (31147 # 96683)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_220 : outer_strip_row_ok 988%Z 63958%Z (31190 # 96726)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 28%nat
           (MkOuterRow 988%Z 63958%Z (31190 # 96726)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_221 : outer_strip_row_ok 989%Z 64001%Z (31233 # 96769)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 29%nat
           (MkOuterRow 989%Z 64001%Z (31233 # 96769)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_222 : outer_strip_row_ok 990%Z 64044%Z (31276 # 96812)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 30%nat
           (MkOuterRow 990%Z 64044%Z (31276 # 96812)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_223 : outer_strip_row_ok 991%Z 64088%Z (31320 # 96856)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 31%nat
           (MkOuterRow 991%Z 64088%Z (31320 # 96856)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_224 : outer_strip_row_ok 992%Z 64131%Z (31363 # 96899)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 32%nat
           (MkOuterRow 992%Z 64131%Z (31363 # 96899)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_225 : outer_strip_row_ok 993%Z 64175%Z (31407 # 96943)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 33%nat
           (MkOuterRow 993%Z 64175%Z (31407 # 96943)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_226 : outer_strip_row_ok 994%Z 64218%Z (31450 # 96986)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 34%nat
           (MkOuterRow 994%Z 64218%Z (31450 # 96986)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_227 : outer_strip_row_ok 995%Z 64262%Z (31494 # 97030)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 35%nat
           (MkOuterRow 995%Z 64262%Z (31494 # 97030)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_228 : outer_strip_row_ok 996%Z 64305%Z (31537 # 97073)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 36%nat
           (MkOuterRow 996%Z 64305%Z (31537 # 97073)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_229 : outer_strip_row_ok 997%Z 64349%Z (31581 # 97117)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 37%nat
           (MkOuterRow 997%Z 64349%Z (31581 # 97117)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_230 : outer_strip_row_ok 998%Z 64392%Z (31624 # 97160)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 38%nat
           (MkOuterRow 998%Z 64392%Z (31624 # 97160)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_231 : outer_strip_row_ok 999%Z 64436%Z (31668 # 97204)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 39%nat
           (MkOuterRow 999%Z 64436%Z (31668 # 97204)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_232 : outer_strip_row_ok 1000%Z 64479%Z (31711 # 97247)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 40%nat
           (MkOuterRow 1000%Z 64479%Z (31711 # 97247)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_233 : outer_strip_row_ok 1001%Z 64523%Z (31755 # 97291)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 41%nat
           (MkOuterRow 1001%Z 64523%Z (31755 # 97291)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_234 : outer_strip_row_ok 1002%Z 64567%Z (31799 # 97335)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 42%nat
           (MkOuterRow 1002%Z 64567%Z (31799 # 97335)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_235 : outer_strip_row_ok 1003%Z 64611%Z (31843 # 97379)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 43%nat
           (MkOuterRow 1003%Z 64611%Z (31843 # 97379)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_236 : outer_strip_row_ok 1004%Z 64654%Z (31886 # 97422)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 44%nat
           (MkOuterRow 1004%Z 64654%Z (31886 # 97422)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_237 : outer_strip_row_ok 1005%Z 64698%Z (31930 # 97466)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 45%nat
           (MkOuterRow 1005%Z 64698%Z (31930 # 97466)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_238 : outer_strip_row_ok 1006%Z 64742%Z (31974 # 97510)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 46%nat
           (MkOuterRow 1006%Z 64742%Z (31974 # 97510)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_239 : outer_strip_row_ok 1007%Z 64786%Z (32018 # 97554)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 47%nat
           (MkOuterRow 1007%Z 64786%Z (32018 # 97554)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_240 : outer_strip_row_ok 1008%Z 64830%Z (32062 # 97598)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 48%nat
           (MkOuterRow 1008%Z 64830%Z (32062 # 97598)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_241 : outer_strip_row_ok 1009%Z 64873%Z (32105 # 97641)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 49%nat
           (MkOuterRow 1009%Z 64873%Z (32105 # 97641)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_242 : outer_strip_row_ok 1010%Z 64917%Z (32149 # 97685)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 50%nat
           (MkOuterRow 1010%Z 64917%Z (32149 # 97685)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_243 : outer_strip_row_ok 1011%Z 64961%Z (32193 # 97729)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 51%nat
           (MkOuterRow 1011%Z 64961%Z (32193 # 97729)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_244 : outer_strip_row_ok 1012%Z 65005%Z (32237 # 97773)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 52%nat
           (MkOuterRow 1012%Z 65005%Z (32237 # 97773)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_245 : outer_strip_row_ok 1013%Z 65049%Z (32281 # 97817)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 53%nat
           (MkOuterRow 1013%Z 65049%Z (32281 # 97817)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_246 : outer_strip_row_ok 1014%Z 65093%Z (32325 # 97861)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 54%nat
           (MkOuterRow 1014%Z 65093%Z (32325 # 97861)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_247 : outer_strip_row_ok 1015%Z 65137%Z (32369 # 97905)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 55%nat
           (MkOuterRow 1015%Z 65137%Z (32369 # 97905)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_248 : outer_strip_row_ok 1016%Z 65182%Z (32414 # 97950)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 56%nat
           (MkOuterRow 1016%Z 65182%Z (32414 # 97950)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_249 : outer_strip_row_ok 1017%Z 65226%Z (32458 # 97994)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 57%nat
           (MkOuterRow 1017%Z 65226%Z (32458 # 97994)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_250 : outer_strip_row_ok 1018%Z 65270%Z (32502 # 98038)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 58%nat
           (MkOuterRow 1018%Z 65270%Z (32502 # 98038)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_251 : outer_strip_row_ok 1019%Z 65314%Z (32546 # 98082)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 59%nat
           (MkOuterRow 1019%Z 65314%Z (32546 # 98082)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_252 : outer_strip_row_ok 1020%Z 65358%Z (32590 # 98126)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 60%nat
           (MkOuterRow 1020%Z 65358%Z (32590 # 98126)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_253 : outer_strip_row_ok 1021%Z 65403%Z (32635 # 98171)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 61%nat
           (MkOuterRow 1021%Z 65403%Z (32635 # 98171)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_254 : outer_strip_row_ok 1022%Z 65447%Z (32679 # 98215)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 62%nat
           (MkOuterRow 1022%Z 65447%Z (32679 # 98215)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

Lemma outer_row_ok_q3_255 : outer_strip_row_ok 1023%Z 65491%Z (32723 # 98259)%Q = true.
Proof.
  exact (outer_row_ok_of_nth_q3 960%Z outer_strips_tab_3_d 63%nat
           (MkOuterRow 1023%Z 65491%Z (32723 # 98259)%Q)
           outer_strips_3_chunk_d_q ltac:(cbn [nth_error]; reflexivity)).
Qed.

(* ==================== Section 5. Forall assembly ==================== *)

Lemma outer_Forall_app_q3 : forall (P : outer_row -> bool) (l1 l2 : list outer_row),
  forallb P l1 = true -> forallb P l2 = true -> forallb P (l1 ++ l2) = true.
Proof.
  intros P l1. induction l1 as [| x rest IH]; intros l2 H1 H2; cbn [app forallb].
  - exact H2.
  - apply Bool.andb_true_iff in H1. destruct H1 as [Hx Hrest].
    apply (proj2 (Bool.andb_true_iff _ _)). split; [exact Hx |].
    apply IH; assumption.
Qed.

Lemma outer_strips_3_chunk_a : forallb outer_row_okP_q3 outer_strips_tab_3_a = true.
Proof.
  exact (outer_check_all_forallb outer_row_check_q3 outer_row_okP_q3
           768%Z outer_strips_tab_3_a
           (fun row Hb => outer_row_ok_of_q3_check row Hb)
           outer_strips_3_chunk_a_q).
Qed.

Lemma outer_strips_3_chunk_b : forallb outer_row_okP_q3 outer_strips_tab_3_b = true.
Proof.
  exact (outer_check_all_forallb outer_row_check_q3 outer_row_okP_q3
           832%Z outer_strips_tab_3_b
           (fun row Hb => outer_row_ok_of_q3_check row Hb)
           outer_strips_3_chunk_b_q).
Qed.

Lemma outer_strips_3_chunk_c : forallb outer_row_okP_q3 outer_strips_tab_3_c = true.
Proof.
  exact (outer_check_all_forallb outer_row_check_q3 outer_row_okP_q3
           896%Z outer_strips_tab_3_c
           (fun row Hb => outer_row_ok_of_q3_check row Hb)
           outer_strips_3_chunk_c_q).
Qed.

Lemma outer_strips_3_chunk_d : forallb outer_row_okP_q3 outer_strips_tab_3_d = true.
Proof.
  exact (outer_check_all_forallb outer_row_check_q3 outer_row_okP_q3
           960%Z outer_strips_tab_3_d
           (fun row Hb => outer_row_ok_of_q3_check row Hb)
           outer_strips_3_chunk_d_q).
Qed.

Lemma outer_strips_3_check : forallb outer_row_okP_q3 outer_strips_tab_3 = true.
Proof.
  exact (outer_Forall_app_q3 outer_row_okP_q3
           ((outer_strips_tab_3_a ++ outer_strips_tab_3_b) ++ outer_strips_tab_3_c)
           outer_strips_tab_3_d
           (outer_Forall_app_q3 outer_row_okP_q3
              (outer_strips_tab_3_a ++ outer_strips_tab_3_b)
              outer_strips_tab_3_c
              (outer_Forall_app_q3 outer_row_okP_q3 outer_strips_tab_3_a
                 outer_strips_tab_3_b
                 outer_strips_3_chunk_a outer_strips_3_chunk_b)
              outer_strips_3_chunk_c)
           outer_strips_3_chunk_d).
Qed.

(* ==================== Section 6. Assumption audit ==================== *)

Print Assumptions outer_div_bounds_q3.
Print Assumptions outer_norm32_up_spec_q3.
Print Assumptions outer_norm32_dn_spec_q3.
Print Assumptions outer_sq_up_spec_q3.
Print Assumptions outer_sq_dn_spec_q3.
Print Assumptions outer_pow1024_check_q3_sound.
Print Assumptions outer_row_ok_of_q3_check.
Print Assumptions outer_row_pass_of_q3_check.
Print Assumptions outer_row_ok_of_nth_q3.
Print Assumptions outer_row_pass_of_nth_q3.
Print Assumptions outer_strips_3_chunk_a_q.
Print Assumptions outer_strips_3_chunk_b_q.
Print Assumptions outer_strips_3_chunk_c_q.
Print Assumptions outer_strips_3_chunk_d_q.
Print Assumptions outer_Forall_app_q3.
Print Assumptions outer_strips_3_chunk_a.
Print Assumptions outer_strips_3_chunk_b.
Print Assumptions outer_strips_3_chunk_c.
Print Assumptions outer_strips_3_chunk_d.
Print Assumptions outer_strips_3_check.
