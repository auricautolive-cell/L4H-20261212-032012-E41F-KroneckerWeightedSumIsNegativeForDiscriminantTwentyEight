import SunSmall28
import SunTargetBridges
import SunHigh28B1
import SunHigh28B5
import SunHigh28B53
import SunSparse28B101
import SunSparse28Group149
import SunSparse28Group341
import SunSparse28Group533
import SunSparse28Group725
import SunSparse28Group917
import SunSparse28Group1109
import SunSparse28Group1301
import SunSparse28Group1493
import SunSparse28Group1685

open ArithmeticFunction
namespace SunSum

theorem firstRows28B1 (i : ℕ) (hlo : 1 ≤ i) (hhi : i ≤ 4) :
    table28 (3120515 / i) = groupedStep chi28 28 table28 (3120515 / i) := by
  interval_cases i
  · exact step28_1
  · exact step28_2
  · exact step28_3
  · exact step28_4

theorem firstRows28B5 (i : ℕ) (hlo : 5 ≤ i) (hhi : i ≤ 52) :
    table28 (3120515 / i) = groupedStep chi28 28 table28 (3120515 / i) := by
  interval_cases i
  · exact step28_5
  · exact step28_6
  · exact step28_7
  · exact step28_8
  · exact step28_9
  · exact step28_10
  · exact step28_11
  · exact step28_12
  · exact step28_13
  · exact step28_14
  · exact step28_15
  · exact step28_16
  · exact step28_17
  · exact step28_18
  · exact step28_19
  · exact step28_20
  · exact step28_21
  · exact step28_22
  · exact step28_23
  · exact step28_24
  · exact step28_25
  · exact step28_26
  · exact step28_27
  · exact step28_28
  · exact step28_29
  · exact step28_30
  · exact step28_31
  · exact step28_32
  · exact step28_33
  · exact step28_34
  · exact step28_35
  · exact step28_36
  · exact step28_37
  · exact step28_38
  · exact step28_39
  · exact step28_40
  · exact step28_41
  · exact step28_42
  · exact step28_43
  · exact step28_44
  · exact step28_45
  · exact step28_46
  · exact step28_47
  · exact step28_48
  · exact step28_49
  · exact step28_50
  · exact step28_51
  · exact step28_52

theorem firstRows28B53 (i : ℕ) (hlo : 53 ≤ i) (hhi : i ≤ 100) :
    table28 (3120515 / i) = groupedStep chi28 28 table28 (3120515 / i) := by
  interval_cases i
  · exact step28_53
  · exact step28_54
  · exact step28_55
  · exact step28_56
  · exact step28_57
  · exact step28_58
  · exact step28_59
  · exact step28_60
  · exact step28_61
  · exact step28_62
  · exact step28_63
  · exact step28_64
  · exact step28_65
  · exact step28_66
  · exact step28_67
  · exact step28_68
  · exact step28_69
  · exact step28_70
  · exact step28_71
  · exact step28_72
  · exact step28_73
  · exact step28_74
  · exact step28_75
  · exact step28_76
  · exact step28_77
  · exact step28_78
  · exact step28_79
  · exact step28_80
  · exact step28_81
  · exact step28_82
  · exact step28_83
  · exact step28_84
  · exact step28_85
  · exact step28_86
  · exact step28_87
  · exact step28_88
  · exact step28_89
  · exact step28_90
  · exact step28_91
  · exact step28_92
  · exact step28_93
  · exact step28_94
  · exact step28_95
  · exact step28_96
  · exact step28_97
  · exact step28_98
  · exact step28_99
  · exact step28_100

theorem witness28_high (i : ℕ) (hi : i ∈ Finset.Ioc 0 (Nat.sqrt 3120515))
    (hs : chi28 i ≠ 0) :
    table28 (3120515 / i) = groupedStep chi28 28 table28 (3120515 / i) := by
  obtain ⟨hi0, hi1⟩ := Finset.mem_Ioc.mp hi
  have hroot : Nat.sqrt 3120515 = 1766 := by decide +kernel
  rw [hroot] at hi1
  by_cases hi4 : i ≤ 4
  · exact firstRows28B1 i (by omega) hi4
  by_cases hi52 : i ≤ 52
  · exact firstRows28B5 i (by omega) hi52
  by_cases hi100 : i ≤ 100
  · exact firstRows28B53 i (by omega) hi100
  by_cases hi148 : i ≤ 148
  · exact rows28B101 i (by omega) hi148 hs
  by_cases hi196 : i ≤ 196
  · exact rows28B149 i (by omega) hi196 hs
  by_cases hi244 : i ≤ 244
  · exact rows28B197 i (by omega) hi244 hs
  by_cases hi292 : i ≤ 292
  · exact rows28B245 i (by omega) hi292 hs
  by_cases hi340 : i ≤ 340
  · exact rows28B293 i (by omega) hi340 hs
  by_cases hi388 : i ≤ 388
  · exact rows28B341 i (by omega) hi388 hs
  by_cases hi436 : i ≤ 436
  · exact rows28B389 i (by omega) hi436 hs
  by_cases hi484 : i ≤ 484
  · exact rows28B437 i (by omega) hi484 hs
  by_cases hi532 : i ≤ 532
  · exact rows28B485 i (by omega) hi532 hs
  by_cases hi580 : i ≤ 580
  · exact rows28B533 i (by omega) hi580 hs
  by_cases hi628 : i ≤ 628
  · exact rows28B581 i (by omega) hi628 hs
  by_cases hi676 : i ≤ 676
  · exact rows28B629 i (by omega) hi676 hs
  by_cases hi724 : i ≤ 724
  · exact rows28B677 i (by omega) hi724 hs
  by_cases hi772 : i ≤ 772
  · exact rows28B725 i (by omega) hi772 hs
  by_cases hi820 : i ≤ 820
  · exact rows28B773 i (by omega) hi820 hs
  by_cases hi868 : i ≤ 868
  · exact rows28B821 i (by omega) hi868 hs
  by_cases hi916 : i ≤ 916
  · exact rows28B869 i (by omega) hi916 hs
  by_cases hi964 : i ≤ 964
  · exact rows28B917 i (by omega) hi964 hs
  by_cases hi1012 : i ≤ 1012
  · exact rows28B965 i (by omega) hi1012 hs
  by_cases hi1060 : i ≤ 1060
  · exact rows28B1013 i (by omega) hi1060 hs
  by_cases hi1108 : i ≤ 1108
  · exact rows28B1061 i (by omega) hi1108 hs
  by_cases hi1156 : i ≤ 1156
  · exact rows28B1109 i (by omega) hi1156 hs
  by_cases hi1204 : i ≤ 1204
  · exact rows28B1157 i (by omega) hi1204 hs
  by_cases hi1252 : i ≤ 1252
  · exact rows28B1205 i (by omega) hi1252 hs
  by_cases hi1300 : i ≤ 1300
  · exact rows28B1253 i (by omega) hi1300 hs
  by_cases hi1348 : i ≤ 1348
  · exact rows28B1301 i (by omega) hi1348 hs
  by_cases hi1396 : i ≤ 1396
  · exact rows28B1349 i (by omega) hi1396 hs
  by_cases hi1444 : i ≤ 1444
  · exact rows28B1397 i (by omega) hi1444 hs
  by_cases hi1492 : i ≤ 1492
  · exact rows28B1445 i (by omega) hi1492 hs
  by_cases hi1540 : i ≤ 1540
  · exact rows28B1493 i (by omega) hi1540 hs
  by_cases hi1588 : i ≤ 1588
  · exact rows28B1541 i (by omega) hi1588 hs
  by_cases hi1636 : i ≤ 1636
  · exact rows28B1589 i (by omega) hi1636 hs
  by_cases hi1684 : i ≤ 1684
  · exact rows28B1637 i (by omega) hi1684 hs
  by_cases hi1732 : i ≤ 1732
  · exact rows28B1685 i (by omega) hi1732 hs
  exact rows28B1733 i (by omega) hi1 hs

theorem witness28_prefix : prefixSum (twist chi28 liouville) 3120515 = 0 := by
  have hlo (n : ℕ) (hn : n ≤ Nat.sqrt 3120515) :
      prefixSum (twist chi28 liouville) n = table28 n := by
    have hroot : Nat.sqrt 3120515 = 1766 := by decide +kernel
    rw [hroot] at hn
    exact prefix_eq_table_of_steps chi28 chi28_mul table28 1766
      (by decide +kernel) checkLow28_all n hn
  have hs : supportedQuotient chi28 3120515 3120515 :=
    Or.inr ⟨1, by decide +kernel, (Nat.div_one _).symm⟩
  have h := supported_certificate chi28 (P := 28) (by decide) chi28_mod
    chi28_period_zero (by decide +kernel) chi28_mul table28 hlo witness28_high hs
  exact h.trans (by decide +kernel)

end SunSum
