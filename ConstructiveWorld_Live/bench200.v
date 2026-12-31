(* Mission. bench200: W3 cleaned certification unit; statements are proven by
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

Example cls_len_0 : length (cls41 0) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_1 : length (cls41 1) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_2 : length (cls41 2) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_3 : length (cls41 3) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_4 : length (cls41 4) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_5 : length (cls41 5) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_6 : length (cls41 6) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_7 : length (cls41 7) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_8 : length (cls41 8) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_9 : length (cls41 9) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_10 : length (cls41 10) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_11 : length (cls41 11) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_12 : length (cls41 12) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_13 : length (cls41 13) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_14 : length (cls41 14) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_15 : length (cls41 15) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_16 : length (cls41 16) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_17 : length (cls41 17) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_18 : length (cls41 18) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_19 : length (cls41 19) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_20 : length (cls41 20) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_21 : length (cls41 21) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_22 : length (cls41 22) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_23 : length (cls41 23) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_24 : length (cls41 24) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_25 : length (cls41 25) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_26 : length (cls41 26) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_27 : length (cls41 27) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_28 : length (cls41 28) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_29 : length (cls41 29) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_30 : length (cls41 30) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_31 : length (cls41 31) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_32 : length (cls41 32) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_33 : length (cls41 33) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_34 : length (cls41 34) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_35 : length (cls41 35) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_36 : length (cls41 36) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_37 : length (cls41 37) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_38 : length (cls41 38) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_39 : length (cls41 39) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_40 : length (cls41 40) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_41 : length (cls41 41) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_42 : length (cls41 42) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_43 : length (cls41 43) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_44 : length (cls41 44) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_45 : length (cls41 45) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_46 : length (cls41 46) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_47 : length (cls41 47) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_48 : length (cls41 48) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_49 : length (cls41 49) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_50 : length (cls41 50) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_51 : length (cls41 51) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_52 : length (cls41 52) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_53 : length (cls41 53) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_54 : length (cls41 54) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_55 : length (cls41 55) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_56 : length (cls41 56) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_57 : length (cls41 57) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_58 : length (cls41 58) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_59 : length (cls41 59) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_60 : length (cls41 60) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_61 : length (cls41 61) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_62 : length (cls41 62) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_63 : length (cls41 63) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_64 : length (cls41 64) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_65 : length (cls41 65) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_66 : length (cls41 66) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_67 : length (cls41 67) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_68 : length (cls41 68) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_69 : length (cls41 69) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_70 : length (cls41 70) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_71 : length (cls41 71) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_72 : length (cls41 72) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_73 : length (cls41 73) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_74 : length (cls41 74) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_75 : length (cls41 75) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_76 : length (cls41 76) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_77 : length (cls41 77) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_78 : length (cls41 78) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_79 : length (cls41 79) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_80 : length (cls41 80) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_81 : length (cls41 81) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_82 : length (cls41 82) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_83 : length (cls41 83) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_84 : length (cls41 84) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_85 : length (cls41 85) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_86 : length (cls41 86) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_87 : length (cls41 87) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_88 : length (cls41 88) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_89 : length (cls41 89) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_90 : length (cls41 90) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_91 : length (cls41 91) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_92 : length (cls41 92) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_93 : length (cls41 93) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_94 : length (cls41 94) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_95 : length (cls41 95) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_96 : length (cls41 96) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_97 : length (cls41 97) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_98 : length (cls41 98) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_99 : length (cls41 99) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_100 : length (cls41 100) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_101 : length (cls41 101) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_102 : length (cls41 102) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_103 : length (cls41 103) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_104 : length (cls41 104) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_105 : length (cls41 105) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_106 : length (cls41 106) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_107 : length (cls41 107) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_108 : length (cls41 108) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_109 : length (cls41 109) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_110 : length (cls41 110) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_111 : length (cls41 111) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_112 : length (cls41 112) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_113 : length (cls41 113) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_114 : length (cls41 114) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_115 : length (cls41 115) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_116 : length (cls41 116) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_117 : length (cls41 117) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_118 : length (cls41 118) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_119 : length (cls41 119) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_120 : length (cls41 120) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_121 : length (cls41 121) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_122 : length (cls41 122) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_123 : length (cls41 123) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_124 : length (cls41 124) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_125 : length (cls41 125) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_126 : length (cls41 126) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_127 : length (cls41 127) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_128 : length (cls41 128) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_129 : length (cls41 129) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_130 : length (cls41 130) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_131 : length (cls41 131) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_132 : length (cls41 132) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_133 : length (cls41 133) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_134 : length (cls41 134) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_135 : length (cls41 135) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_136 : length (cls41 136) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_137 : length (cls41 137) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_138 : length (cls41 138) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_139 : length (cls41 139) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_140 : length (cls41 140) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_141 : length (cls41 141) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_142 : length (cls41 142) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_143 : length (cls41 143) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_144 : length (cls41 144) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_145 : length (cls41 145) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_146 : length (cls41 146) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_147 : length (cls41 147) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_148 : length (cls41 148) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_149 : length (cls41 149) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_150 : length (cls41 150) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_151 : length (cls41 151) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_152 : length (cls41 152) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_153 : length (cls41 153) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_154 : length (cls41 154) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_155 : length (cls41 155) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_156 : length (cls41 156) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_157 : length (cls41 157) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_158 : length (cls41 158) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_159 : length (cls41 159) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_160 : length (cls41 160) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_161 : length (cls41 161) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_162 : length (cls41 162) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_163 : length (cls41 163) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_164 : length (cls41 164) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_165 : length (cls41 165) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_166 : length (cls41 166) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_167 : length (cls41 167) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_168 : length (cls41 168) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_169 : length (cls41 169) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_170 : length (cls41 170) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_171 : length (cls41 171) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_172 : length (cls41 172) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_173 : length (cls41 173) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_174 : length (cls41 174) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_175 : length (cls41 175) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_176 : length (cls41 176) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_177 : length (cls41 177) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_178 : length (cls41 178) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_179 : length (cls41 179) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_180 : length (cls41 180) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_181 : length (cls41 181) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_182 : length (cls41 182) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_183 : length (cls41 183) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_184 : length (cls41 184) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_185 : length (cls41 185) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_186 : length (cls41 186) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_187 : length (cls41 187) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_188 : length (cls41 188) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_189 : length (cls41 189) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_190 : length (cls41 190) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_191 : length (cls41 191) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_192 : length (cls41 192) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_193 : length (cls41 193) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_194 : length (cls41 194) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_195 : length (cls41 195) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_196 : length (cls41 196) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_197 : length (cls41 197) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_198 : length (cls41 198) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Example cls_len_199 : length (cls41 199) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
