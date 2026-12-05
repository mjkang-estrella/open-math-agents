import OMAStatements.S_oeis_a087847
import Mathlib.Tactic.NormNum.NatSqrt

namespace OMA.X_oeis_a087847

open Set OMA.S_oeis_a087847

private theorem value_0 : a 0 = 1 := by
  rw [a]
  decide

private theorem value_1 : a 1 = 1 := by
  rw [a]
  decide

private theorem value_2 : a 2 = 1 := by
  rw [a]
  decide

private theorem value_3 : a 3 = 1 := by
  rw [a]
  decide

private theorem value_4 : a 4 = 1 := by
  rw [a]
  decide

private theorem value_5 : a 5 = 2 := by
  rw [a]
  norm_num [value_1, value_4]

private theorem value_6 : a 6 = 2 := by
  rw [a]
  norm_num [value_1, value_2, value_4, value_5]

private theorem value_7 : a 7 = 3 := by
  rw [a]
  norm_num [value_1, value_2, value_3, value_5, value_6]

private theorem value_8 : a 8 = 3 := by
  rw [a]
  norm_num [value_1, value_3, value_4, value_5, value_7]

private theorem value_9 : a 9 = 3 := by
  rw [a]
  norm_num [value_1, value_3, value_5, value_6, value_7, value_8]

private theorem value_10 : a 10 = 4 := by
  rw [a]
  norm_num [value_1, value_3, value_6, value_7, value_8, value_9]

private theorem value_11 : a 11 = 4 := by
  rw [a]
  norm_num [value_1, value_3, value_7, value_8, value_10]

private theorem value_12 : a 12 = 4 := by
  rw [a]
  norm_num [value_1, value_3, value_8, value_9, value_11]

private theorem value_13 : a 13 = 4 := by
  rw [a]
  norm_num [value_1, value_4, value_9, value_10, value_12]

private theorem value_14 : a 14 = 5 := by
  rw [a]
  norm_num [value_1, value_4, value_10, value_13]

private theorem value_15 : a 15 = 5 := by
  rw [a]
  norm_num [value_1, value_4, value_10, value_11, value_14]

private theorem value_16 : a 16 = 5 := by
  rw [a]
  norm_num [value_1, value_4, value_11, value_12, value_15]

private theorem value_17 : a 17 = 5 := by
  rw [a]
  norm_num [value_1, value_4, value_12, value_13, value_16]

private theorem value_18 : a 18 = 5 := by
  rw [a]
  norm_num [value_1, value_4, value_13, value_14, value_17]

private theorem value_19 : a 19 = 6 := by
  rw [a]
  norm_num [value_2, value_5, value_14, value_15, value_18]

private theorem value_20 : a 20 = 6 := by
  rw [a]
  norm_num [value_2, value_5, value_14, value_15, value_16, value_19]

private theorem value_21 : a 21 = 6 := by
  rw [a]
  norm_num [value_2, value_5, value_15, value_16, value_17, value_20]

private theorem value_22 : a 22 = 6 := by
  rw [a]
  norm_num [value_2, value_5, value_16, value_17, value_18, value_21]

private theorem value_23 : a 23 = 6 := by
  rw [a]
  norm_num [value_2, value_5, value_17, value_19, value_22]

private theorem value_24 : a 24 = 6 := by
  rw [a]
  norm_num [value_2, value_5, value_18, value_20, value_23]

private theorem value_25 : a 25 = 7 := by
  rw [a]
  norm_num [value_2, value_6, value_19, value_21, value_24]

private theorem value_26 : a 26 = 7 := by
  rw [a]
  norm_num [value_2, value_6, value_19, value_20, value_22, value_25]

private theorem value_27 : a 27 = 7 := by
  rw [a]
  norm_num [value_2, value_6, value_20, value_21, value_23, value_26]

private theorem value_28 : a 28 = 7 := by
  rw [a]
  norm_num [value_2, value_6, value_21, value_22, value_24, value_27]

private theorem value_29 : a 29 = 7 := by
  rw [a]
  norm_num [value_2, value_6, value_22, value_25, value_28]

private theorem value_30 : a 30 = 7 := by
  rw [a]
  norm_num [value_2, value_6, value_23, value_26, value_29]

private theorem value_31 : a 31 = 7 := by
  rw [a]
  norm_num [value_2, value_6, value_24, value_27, value_30]

private theorem value_32 : a 32 = 8 := by
  rw [a]
  norm_num [value_3, value_7, value_25, value_28, value_31]

private theorem value_33 : a 33 = 8 := by
  rw [a]
  norm_num [value_3, value_7, value_25, value_26, value_29, value_32]

private theorem value_34 : a 34 = 8 := by
  rw [a]
  norm_num [value_3, value_7, value_26, value_27, value_30, value_33]

private theorem value_35 : a 35 = 8 := by
  rw [a]
  norm_num [value_3, value_7, value_27, value_28, value_31, value_34]

private theorem value_36 : a 36 = 8 := by
  rw [a]
  norm_num [value_3, value_7, value_28, value_32, value_35]

private theorem value_37 : a 37 = 8 := by
  rw [a]
  norm_num [value_3, value_7, value_29, value_33, value_36]

private theorem value_38 : a 38 = 8 := by
  rw [a]
  norm_num [value_3, value_7, value_30, value_34, value_37]

private theorem value_39 : a 39 = 8 := by
  rw [a]
  norm_num [value_3, value_7, value_31, value_35, value_38]

private theorem value_40 : a 40 = 9 := by
  rw [a]
  norm_num [value_3, value_8, value_32, value_36, value_39]

private theorem value_41 : a 41 = 9 := by
  rw [a]
  norm_num [value_3, value_8, value_32, value_33, value_37, value_40]

private theorem value_42 : a 42 = 9 := by
  rw [a]
  norm_num [value_3, value_8, value_33, value_34, value_38, value_41]

private theorem value_43 : a 43 = 9 := by
  rw [a]
  norm_num [value_3, value_8, value_34, value_35, value_39, value_42]

private theorem value_44 : a 44 = 9 := by
  rw [a]
  norm_num [value_3, value_8, value_35, value_40, value_43]

private theorem value_45 : a 45 = 9 := by
  rw [a]
  norm_num [value_3, value_8, value_36, value_41, value_44]

private theorem value_46 : a 46 = 9 := by
  rw [a]
  norm_num [value_3, value_8, value_37, value_42, value_45]

private theorem value_47 : a 47 = 9 := by
  rw [a]
  norm_num [value_3, value_8, value_38, value_43, value_46]

private theorem value_48 : a 48 = 9 := by
  rw [a]
  norm_num [value_3, value_8, value_39, value_44, value_47]

private theorem value_49 : a 49 = 10 := by
  rw [a]
  norm_num [value_3, value_9, value_40, value_45, value_48]

private theorem value_50 : a 50 = 10 := by
  rw [a]
  norm_num [value_3, value_9, value_40, value_41, value_46, value_49]

private theorem value_51 : a 51 = 10 := by
  rw [a]
  norm_num [value_3, value_9, value_41, value_42, value_47, value_50]

private theorem value_52 : a 52 = 10 := by
  rw [a]
  norm_num [value_3, value_9, value_42, value_43, value_48, value_51]

private theorem value_53 : a 53 = 10 := by
  rw [a]
  norm_num [value_3, value_9, value_43, value_49, value_52]

private theorem value_54 : a 54 = 10 := by
  rw [a]
  norm_num [value_3, value_9, value_44, value_50, value_53]

private theorem value_55 : a 55 = 10 := by
  rw [a]
  norm_num [value_3, value_9, value_45, value_51, value_54]

private theorem value_56 : a 56 = 10 := by
  rw [a]
  norm_num [value_3, value_9, value_46, value_52, value_55]

private theorem value_57 : a 57 = 10 := by
  rw [a]
  norm_num [value_3, value_9, value_47, value_53, value_56]

private theorem value_58 : a 58 = 10 := by
  rw [a]
  norm_num [value_3, value_9, value_48, value_54, value_57]

private theorem value_59 : a 59 = 11 := by
  rw [a]
  norm_num [value_4, value_10, value_49, value_55, value_58]

private theorem value_60 : a 60 = 11 := by
  rw [a]
  norm_num [value_4, value_10, value_49, value_50, value_56, value_59]

private theorem value_61 : a 61 = 11 := by
  rw [a]
  norm_num [value_4, value_10, value_50, value_51, value_57, value_60]

private theorem value_62 : a 62 = 11 := by
  rw [a]
  norm_num [value_4, value_10, value_51, value_52, value_58, value_61]

private theorem value_63 : a 63 = 11 := by
  rw [a]
  norm_num [value_4, value_10, value_52, value_59, value_62]

private theorem value_64 : a 64 = 11 := by
  rw [a]
  norm_num [value_4, value_10, value_53, value_60, value_63]

private theorem value_65 : a 65 = 11 := by
  rw [a]
  norm_num [value_4, value_10, value_54, value_61, value_64]

private theorem value_66 : a 66 = 11 := by
  rw [a]
  norm_num [value_4, value_10, value_55, value_62, value_65]

private theorem value_67 : a 67 = 11 := by
  rw [a]
  norm_num [value_4, value_10, value_56, value_63, value_66]

private theorem value_68 : a 68 = 11 := by
  rw [a]
  norm_num [value_4, value_10, value_57, value_64, value_67]

private theorem value_69 : a 69 = 11 := by
  rw [a]
  norm_num [value_4, value_10, value_58, value_65, value_68]

private theorem value_70 : a 70 = 12 := by
  rw [a]
  norm_num [value_4, value_11, value_59, value_66, value_69]

private theorem value_71 : a 71 = 12 := by
  rw [a]
  norm_num [value_4, value_11, value_59, value_60, value_67, value_70]

private theorem value_72 : a 72 = 12 := by
  rw [a]
  norm_num [value_4, value_11, value_60, value_61, value_68, value_71]

private theorem value_73 : a 73 = 12 := by
  rw [a]
  norm_num [value_4, value_11, value_61, value_62, value_69, value_72]

private theorem value_74 : a 74 = 12 := by
  rw [a]
  norm_num [value_4, value_11, value_62, value_70, value_73]

private theorem value_75 : a 75 = 12 := by
  rw [a]
  norm_num [value_4, value_11, value_63, value_71, value_74]

private theorem value_76 : a 76 = 12 := by
  rw [a]
  norm_num [value_4, value_11, value_64, value_72, value_75]

private theorem value_77 : a 77 = 12 := by
  rw [a]
  norm_num [value_4, value_11, value_65, value_73, value_76]

private theorem value_78 : a 78 = 12 := by
  rw [a]
  norm_num [value_4, value_11, value_66, value_74, value_77]

private theorem value_79 : a 79 = 12 := by
  rw [a]
  norm_num [value_4, value_11, value_67, value_75, value_78]

private theorem value_80 : a 80 = 12 := by
  rw [a]
  norm_num [value_4, value_11, value_68, value_76, value_79]

private theorem value_81 : a 81 = 12 := by
  rw [a]
  norm_num [value_4, value_11, value_69, value_77, value_80]

private theorem value_82 : a 82 = 13 := by
  rw [a]
  norm_num [value_4, value_12, value_70, value_78, value_81]

private theorem value_83 : a 83 = 13 := by
  rw [a]
  norm_num [value_4, value_12, value_70, value_71, value_79, value_82]

private theorem value_84 : a 84 = 13 := by
  rw [a]
  norm_num [value_4, value_12, value_71, value_72, value_80, value_83]

private theorem value_85 : a 85 = 13 := by
  rw [a]
  norm_num [value_4, value_12, value_72, value_73, value_81, value_84]

private theorem value_86 : a 86 = 13 := by
  rw [a]
  norm_num [value_4, value_12, value_73, value_82, value_85]

private theorem value_87 : a 87 = 13 := by
  rw [a]
  norm_num [value_4, value_12, value_74, value_83, value_86]

private theorem value_88 : a 88 = 13 := by
  rw [a]
  norm_num [value_4, value_12, value_75, value_84, value_87]

private theorem value_89 : a 89 = 13 := by
  rw [a]
  norm_num [value_4, value_12, value_76, value_85, value_88]

private theorem value_90 : a 90 = 13 := by
  rw [a]
  norm_num [value_4, value_12, value_77, value_86, value_89]

private theorem value_91 : a 91 = 13 := by
  rw [a]
  norm_num [value_4, value_12, value_78, value_87, value_90]

private theorem value_92 : a 92 = 13 := by
  rw [a]
  norm_num [value_4, value_12, value_79, value_88, value_91]

private theorem value_93 : a 93 = 13 := by
  rw [a]
  norm_num [value_4, value_12, value_80, value_89, value_92]

private theorem value_94 : a 94 = 13 := by
  rw [a]
  norm_num [value_4, value_12, value_81, value_90, value_93]

private theorem value_95 : a 95 = 14 := by
  rw [a]
  norm_num [value_4, value_13, value_82, value_91, value_94]

private theorem value_96 : a 96 = 14 := by
  rw [a]
  norm_num [value_4, value_13, value_82, value_83, value_92, value_95]

private theorem value_97 : a 97 = 14 := by
  rw [a]
  norm_num [value_4, value_13, value_83, value_84, value_93, value_96]

private theorem value_98 : a 98 = 14 := by
  rw [a]
  norm_num [value_4, value_13, value_84, value_85, value_94, value_97]

private theorem value_99 : a 99 = 14 := by
  rw [a]
  norm_num [value_4, value_13, value_85, value_95, value_98]

private theorem value_100 : a 100 = 14 := by
  rw [a]
  norm_num [value_4, value_13, value_86, value_96, value_99]

private theorem value_101 : a 101 = 14 := by
  rw [a]
  norm_num [value_4, value_13, value_87, value_97, value_100]

private theorem value_102 : a 102 = 14 := by
  rw [a]
  norm_num [value_4, value_13, value_88, value_98, value_101]

private theorem value_103 : a 103 = 14 := by
  rw [a]
  norm_num [value_4, value_13, value_89, value_99, value_102]

private theorem value_104 : a 104 = 14 := by
  rw [a]
  norm_num [value_4, value_13, value_90, value_100, value_103]

private theorem value_105 : a 105 = 14 := by
  rw [a]
  norm_num [value_4, value_13, value_91, value_101, value_104]

private theorem value_106 : a 106 = 14 := by
  rw [a]
  norm_num [value_4, value_13, value_92, value_102, value_105]

private theorem value_107 : a 107 = 14 := by
  rw [a]
  norm_num [value_4, value_13, value_93, value_103, value_106]

private theorem value_108 : a 108 = 14 := by
  rw [a]
  norm_num [value_4, value_13, value_94, value_104, value_107]

private theorem value_109 : a 109 = 16 := by
  rw [a]
  norm_num [value_5, value_14, value_95, value_105, value_108]

theorem result : type_of% @OMA.S_oeis_a087847.main := by
  refine ⟨⟨by decide,?_⟩,?_⟩
  · rw [value_109]
    norm_num [A002024]
  · intro n hn
    change 3 < n ∧ a n ≠ A002024 (n-3) at hn
    obtain ⟨hpos,hne⟩ := hn
    by_contra! hlt
    apply hne
    interval_cases n
    · exact value_4.trans (by norm_num [A002024])
    · exact value_5.trans (by norm_num [A002024])
    · exact value_6.trans (by norm_num [A002024])
    · exact value_7.trans (by norm_num [A002024])
    · exact value_8.trans (by norm_num [A002024])
    · exact value_9.trans (by norm_num [A002024])
    · exact value_10.trans (by norm_num [A002024])
    · exact value_11.trans (by norm_num [A002024])
    · exact value_12.trans (by norm_num [A002024])
    · exact value_13.trans (by norm_num [A002024])
    · exact value_14.trans (by norm_num [A002024])
    · exact value_15.trans (by norm_num [A002024])
    · exact value_16.trans (by norm_num [A002024])
    · exact value_17.trans (by norm_num [A002024])
    · exact value_18.trans (by norm_num [A002024])
    · exact value_19.trans (by norm_num [A002024])
    · exact value_20.trans (by norm_num [A002024])
    · exact value_21.trans (by norm_num [A002024])
    · exact value_22.trans (by norm_num [A002024])
    · exact value_23.trans (by norm_num [A002024])
    · exact value_24.trans (by norm_num [A002024])
    · exact value_25.trans (by norm_num [A002024])
    · exact value_26.trans (by norm_num [A002024])
    · exact value_27.trans (by norm_num [A002024])
    · exact value_28.trans (by norm_num [A002024])
    · exact value_29.trans (by norm_num [A002024])
    · exact value_30.trans (by norm_num [A002024])
    · exact value_31.trans (by norm_num [A002024])
    · exact value_32.trans (by norm_num [A002024])
    · exact value_33.trans (by norm_num [A002024])
    · exact value_34.trans (by norm_num [A002024])
    · exact value_35.trans (by norm_num [A002024])
    · exact value_36.trans (by norm_num [A002024])
    · exact value_37.trans (by norm_num [A002024])
    · exact value_38.trans (by norm_num [A002024])
    · exact value_39.trans (by norm_num [A002024])
    · exact value_40.trans (by norm_num [A002024])
    · exact value_41.trans (by norm_num [A002024])
    · exact value_42.trans (by norm_num [A002024])
    · exact value_43.trans (by norm_num [A002024])
    · exact value_44.trans (by norm_num [A002024])
    · exact value_45.trans (by norm_num [A002024])
    · exact value_46.trans (by norm_num [A002024])
    · exact value_47.trans (by norm_num [A002024])
    · exact value_48.trans (by norm_num [A002024])
    · exact value_49.trans (by norm_num [A002024])
    · exact value_50.trans (by norm_num [A002024])
    · exact value_51.trans (by norm_num [A002024])
    · exact value_52.trans (by norm_num [A002024])
    · exact value_53.trans (by norm_num [A002024])
    · exact value_54.trans (by norm_num [A002024])
    · exact value_55.trans (by norm_num [A002024])
    · exact value_56.trans (by norm_num [A002024])
    · exact value_57.trans (by norm_num [A002024])
    · exact value_58.trans (by norm_num [A002024])
    · exact value_59.trans (by norm_num [A002024])
    · exact value_60.trans (by norm_num [A002024])
    · exact value_61.trans (by norm_num [A002024])
    · exact value_62.trans (by norm_num [A002024])
    · exact value_63.trans (by norm_num [A002024])
    · exact value_64.trans (by norm_num [A002024])
    · exact value_65.trans (by norm_num [A002024])
    · exact value_66.trans (by norm_num [A002024])
    · exact value_67.trans (by norm_num [A002024])
    · exact value_68.trans (by norm_num [A002024])
    · exact value_69.trans (by norm_num [A002024])
    · exact value_70.trans (by norm_num [A002024])
    · exact value_71.trans (by norm_num [A002024])
    · exact value_72.trans (by norm_num [A002024])
    · exact value_73.trans (by norm_num [A002024])
    · exact value_74.trans (by norm_num [A002024])
    · exact value_75.trans (by norm_num [A002024])
    · exact value_76.trans (by norm_num [A002024])
    · exact value_77.trans (by norm_num [A002024])
    · exact value_78.trans (by norm_num [A002024])
    · exact value_79.trans (by norm_num [A002024])
    · exact value_80.trans (by norm_num [A002024])
    · exact value_81.trans (by norm_num [A002024])
    · exact value_82.trans (by norm_num [A002024])
    · exact value_83.trans (by norm_num [A002024])
    · exact value_84.trans (by norm_num [A002024])
    · exact value_85.trans (by norm_num [A002024])
    · exact value_86.trans (by norm_num [A002024])
    · exact value_87.trans (by norm_num [A002024])
    · exact value_88.trans (by norm_num [A002024])
    · exact value_89.trans (by norm_num [A002024])
    · exact value_90.trans (by norm_num [A002024])
    · exact value_91.trans (by norm_num [A002024])
    · exact value_92.trans (by norm_num [A002024])
    · exact value_93.trans (by norm_num [A002024])
    · exact value_94.trans (by norm_num [A002024])
    · exact value_95.trans (by norm_num [A002024])
    · exact value_96.trans (by norm_num [A002024])
    · exact value_97.trans (by norm_num [A002024])
    · exact value_98.trans (by norm_num [A002024])
    · exact value_99.trans (by norm_num [A002024])
    · exact value_100.trans (by norm_num [A002024])
    · exact value_101.trans (by norm_num [A002024])
    · exact value_102.trans (by norm_num [A002024])
    · exact value_103.trans (by norm_num [A002024])
    · exact value_104.trans (by norm_num [A002024])
    · exact value_105.trans (by norm_num [A002024])
    · exact value_106.trans (by norm_num [A002024])
    · exact value_107.trans (by norm_num [A002024])
    · exact value_108.trans (by norm_num [A002024])

end OMA.X_oeis_a087847

theorem OMA.solution : type_of% @OMA.S_oeis_a087847.main := OMA.X_oeis_a087847.result
