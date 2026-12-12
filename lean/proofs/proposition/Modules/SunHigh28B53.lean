import SunData28

namespace SunSum

theorem step28_53 :
    table28 58877 = groupedStep chi28 28 table28 58877 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 58877
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 58877 = 242 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 58877) 128 = (15 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 58877) (i + 128)) 114 = (20 : ℤ) := by
    decide +kernel
  have sum242 : rangeTotal (contribution chi28 charPrefix28 28 table28 58877) 242 = (35 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 58877) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 58877) (i + 128)) 114 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 58877) 128 114
      _ = _ := by rw [part0, part128]; decide
  rw [sum242]
  decide +kernel

theorem step28_54 :
    table28 57787 = groupedStep chi28 28 table28 57787 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 57787
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 57787 = 240 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 57787) 128 = (-65 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 57787) (i + 128)) 112 = (57 : ℤ) := by
    decide +kernel
  have sum240 : rangeTotal (contribution chi28 charPrefix28 28 table28 57787) 240 = (-8 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 57787) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 57787) (i + 128)) 112 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 57787) 128 112
      _ = _ := by rw [part0, part128]; decide
  rw [sum240]
  decide +kernel

theorem step28_55 :
    table28 56736 = groupedStep chi28 28 table28 56736 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 56736
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 56736 = 238 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 56736) 128 = (-57 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 56736) (i + 128)) 110 = (56 : ℤ) := by
    decide +kernel
  have sum238 : rangeTotal (contribution chi28 charPrefix28 28 table28 56736) 238 = (-1 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 56736) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 56736) (i + 128)) 110 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 56736) 128 110
      _ = _ := by rw [part0, part128]; decide
  rw [sum238]
  decide +kernel

theorem step28_56 :
    table28 55723 = groupedStep chi28 28 table28 55723 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 55723
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 55723 = 236 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 55723) 128 = (-56 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 55723) (i + 128)) 108 = (36 : ℤ) := by
    decide +kernel
  have sum236 : rangeTotal (contribution chi28 charPrefix28 28 table28 55723) 236 = (-20 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 55723) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 55723) (i + 128)) 108 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 55723) 128 108
      _ = _ := by rw [part0, part128]; decide
  rw [sum236]
  decide +kernel

theorem step28_57 :
    table28 54745 = groupedStep chi28 28 table28 54745 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 54745
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 54745 = 233 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 54745) 128 = (-24 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 54745) (i + 128)) 105 = (25 : ℤ) := by
    decide +kernel
  have sum233 : rangeTotal (contribution chi28 charPrefix28 28 table28 54745) 233 = (1 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 54745) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 54745) (i + 128)) 105 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 54745) 128 105
      _ = _ := by rw [part0, part128]; decide
  rw [sum233]
  decide +kernel

theorem step28_58 :
    table28 53801 = groupedStep chi28 28 table28 53801 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 53801
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 53801 = 231 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 53801) 128 = (-44 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 53801) (i + 128)) 103 = (48 : ℤ) := by
    decide +kernel
  have sum231 : rangeTotal (contribution chi28 charPrefix28 28 table28 53801) 231 = (4 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 53801) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 53801) (i + 128)) 103 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 53801) 128 103
      _ = _ := by rw [part0, part128]; decide
  rw [sum231]
  decide +kernel

theorem step28_59 :
    table28 52890 = groupedStep chi28 28 table28 52890 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 52890
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 52890 = 229 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 52890) 128 = (-92 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 52890) (i + 128)) 101 = (63 : ℤ) := by
    decide +kernel
  have sum229 : rangeTotal (contribution chi28 charPrefix28 28 table28 52890) 229 = (-29 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 52890) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 52890) (i + 128)) 101 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 52890) 128 101
      _ = _ := by rw [part0, part128]; decide
  rw [sum229]
  decide +kernel

theorem step28_60 :
    table28 52008 = groupedStep chi28 28 table28 52008 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 52008
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 52008 = 228 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 52008) 128 = (-25 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 52008) (i + 128)) 100 = (8 : ℤ) := by
    decide +kernel
  have sum228 : rangeTotal (contribution chi28 charPrefix28 28 table28 52008) 228 = (-17 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 52008) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 52008) (i + 128)) 100 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 52008) 128 100
      _ = _ := by rw [part0, part128]; decide
  rw [sum228]
  decide +kernel

theorem step28_61 :
    table28 51155 = groupedStep chi28 28 table28 51155 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 51155
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 51155 = 226 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 51155) 128 = (-21 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 51155) (i + 128)) 98 = (11 : ℤ) := by
    decide +kernel
  have sum226 : rangeTotal (contribution chi28 charPrefix28 28 table28 51155) 226 = (-10 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 51155) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 51155) (i + 128)) 98 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 51155) 128 98
      _ = _ := by rw [part0, part128]; decide
  rw [sum226]
  decide +kernel

theorem step28_62 :
    table28 50330 = groupedStep chi28 28 table28 50330 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 50330
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 50330 = 224 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 50330) 128 = (-42 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 50330) (i + 128)) 96 = (40 : ℤ) := by
    decide +kernel
  have sum224 : rangeTotal (contribution chi28 charPrefix28 28 table28 50330) 224 = (-2 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 50330) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 50330) (i + 128)) 96 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 50330) 128 96
      _ = _ := by rw [part0, part128]; decide
  rw [sum224]
  decide +kernel

theorem step28_63 :
    table28 49531 = groupedStep chi28 28 table28 49531 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 49531
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 49531 = 222 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 49531) 128 = (-56 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 49531) (i + 128)) 94 = (42 : ℤ) := by
    decide +kernel
  have sum222 : rangeTotal (contribution chi28 charPrefix28 28 table28 49531) 222 = (-14 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 49531) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 49531) (i + 128)) 94 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 49531) 128 94
      _ = _ := by rw [part0, part128]; decide
  rw [sum222]
  decide +kernel

theorem step28_64 :
    table28 48758 = groupedStep chi28 28 table28 48758 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 48758
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 48758 = 220 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 48758) 128 = (-33 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 48758) (i + 128)) 92 = (31 : ℤ) := by
    decide +kernel
  have sum220 : rangeTotal (contribution chi28 charPrefix28 28 table28 48758) 220 = (-2 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 48758) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 48758) (i + 128)) 92 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 48758) 128 92
      _ = _ := by rw [part0, part128]; decide
  rw [sum220]
  decide +kernel

theorem step28_65 :
    table28 48007 = groupedStep chi28 28 table28 48007 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 48007
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 48007 = 219 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 48007) 128 = (-21 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 48007) (i + 128)) 91 = (28 : ℤ) := by
    decide +kernel
  have sum219 : rangeTotal (contribution chi28 charPrefix28 28 table28 48007) 219 = (7 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 48007) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 48007) (i + 128)) 91 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 48007) 128 91
      _ = _ := by rw [part0, part128]; decide
  rw [sum219]
  decide +kernel

theorem step28_66 :
    table28 47280 = groupedStep chi28 28 table28 47280 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 47280
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 47280 = 217 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 47280) 128 = (-3 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 47280) (i + 128)) 89 = (34 : ℤ) := by
    decide +kernel
  have sum217 : rangeTotal (contribution chi28 charPrefix28 28 table28 47280) 217 = (31 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 47280) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 47280) (i + 128)) 89 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 47280) 128 89
      _ = _ := by rw [part0, part128]; decide
  rw [sum217]
  decide +kernel

theorem step28_67 :
    table28 46574 = groupedStep chi28 28 table28 46574 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 46574
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 46574 = 215 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 46574) 128 = (-24 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 46574) (i + 128)) 87 = (60 : ℤ) := by
    decide +kernel
  have sum215 : rangeTotal (contribution chi28 charPrefix28 28 table28 46574) 215 = (36 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 46574) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 46574) (i + 128)) 87 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 46574) 128 87
      _ = _ := by rw [part0, part128]; decide
  rw [sum215]
  decide +kernel

theorem step28_68 :
    table28 45889 = groupedStep chi28 28 table28 45889 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 45889
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 45889 = 214 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 45889) 128 = (-5 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 45889) (i + 128)) 86 = (50 : ℤ) := by
    decide +kernel
  have sum214 : rangeTotal (contribution chi28 charPrefix28 28 table28 45889) 214 = (45 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 45889) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 45889) (i + 128)) 86 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 45889) 128 86
      _ = _ := by rw [part0, part128]; decide
  rw [sum214]
  decide +kernel

theorem step28_69 :
    table28 45224 = groupedStep chi28 28 table28 45224 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 45224
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 45224 = 212 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 45224) 128 = (-15 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 45224) (i + 128)) 84 = (33 : ℤ) := by
    decide +kernel
  have sum212 : rangeTotal (contribution chi28 charPrefix28 28 table28 45224) 212 = (18 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 45224) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 45224) (i + 128)) 84 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 45224) 128 84
      _ = _ := by rw [part0, part128]; decide
  rw [sum212]
  decide +kernel

theorem step28_70 :
    table28 44578 = groupedStep chi28 28 table28 44578 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 44578
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 44578 = 211 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 44578) 128 = (40 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 44578) (i + 128)) 83 = (-3 : ℤ) := by
    decide +kernel
  have sum211 : rangeTotal (contribution chi28 charPrefix28 28 table28 44578) 211 = (37 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 44578) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 44578) (i + 128)) 83 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 44578) 128 83
      _ = _ := by rw [part0, part128]; decide
  rw [sum211]
  decide +kernel

theorem step28_71 :
    table28 43950 = groupedStep chi28 28 table28 43950 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 43950
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 43950 = 209 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 43950) 128 = (45 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 43950) (i + 128)) 81 = (5 : ℤ) := by
    decide +kernel
  have sum209 : rangeTotal (contribution chi28 charPrefix28 28 table28 43950) 209 = (50 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 43950) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 43950) (i + 128)) 81 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 43950) 128 81
      _ = _ := by rw [part0, part128]; decide
  rw [sum209]
  decide +kernel

theorem step28_72 :
    table28 43340 = groupedStep chi28 28 table28 43340 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 43340
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 43340 = 208 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 43340) 128 = (23 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 43340) (i + 128)) 80 = (33 : ℤ) := by
    decide +kernel
  have sum208 : rangeTotal (contribution chi28 charPrefix28 28 table28 43340) 208 = (56 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 43340) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 43340) (i + 128)) 80 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 43340) 128 80
      _ = _ := by rw [part0, part128]; decide
  rw [sum208]
  decide +kernel

theorem step28_73 :
    table28 42746 = groupedStep chi28 28 table28 42746 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 42746
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 42746 = 206 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 42746) 128 = (9 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 42746) (i + 128)) 78 = (55 : ℤ) := by
    decide +kernel
  have sum206 : rangeTotal (contribution chi28 charPrefix28 28 table28 42746) 206 = (64 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 42746) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 42746) (i + 128)) 78 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 42746) 128 78
      _ = _ := by rw [part0, part128]; decide
  rw [sum206]
  decide +kernel

theorem step28_74 :
    table28 42169 = groupedStep chi28 28 table28 42169 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 42169
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 42169 = 205 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 42169) 128 = (-4 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 42169) (i + 128)) 77 = (61 : ℤ) := by
    decide +kernel
  have sum205 : rangeTotal (contribution chi28 charPrefix28 28 table28 42169) 205 = (57 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 42169) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 42169) (i + 128)) 77 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 42169) 128 77
      _ = _ := by rw [part0, part128]; decide
  rw [sum205]
  decide +kernel

theorem step28_75 :
    table28 41606 = groupedStep chi28 28 table28 41606 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 41606
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 41606 = 203 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 41606) 128 = (14 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 41606) (i + 128)) 75 = (23 : ℤ) := by
    decide +kernel
  have sum203 : rangeTotal (contribution chi28 charPrefix28 28 table28 41606) 203 = (37 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 41606) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 41606) (i + 128)) 75 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 41606) 128 75
      _ = _ := by rw [part0, part128]; decide
  rw [sum203]
  decide +kernel

theorem step28_76 :
    table28 41059 = groupedStep chi28 28 table28 41059 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 41059
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 41059 = 202 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 41059) 128 = (20 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 41059) (i + 128)) 74 = (-7 : ℤ) := by
    decide +kernel
  have sum202 : rangeTotal (contribution chi28 charPrefix28 28 table28 41059) 202 = (13 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 41059) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 41059) (i + 128)) 74 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 41059) 128 74
      _ = _ := by rw [part0, part128]; decide
  rw [sum202]
  decide +kernel

theorem step28_77 :
    table28 40526 = groupedStep chi28 28 table28 40526 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 40526
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 40526 = 201 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 40526) 128 = (22 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 40526) (i + 128)) 73 = (16 : ℤ) := by
    decide +kernel
  have sum201 : rangeTotal (contribution chi28 charPrefix28 28 table28 40526) 201 = (38 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 40526) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 40526) (i + 128)) 73 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 40526) 128 73
      _ = _ := by rw [part0, part128]; decide
  rw [sum201]
  decide +kernel

theorem step28_78 :
    table28 40006 = groupedStep chi28 28 table28 40006 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 40006
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 40006 = 200 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 40006) 128 = (19 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 40006) (i + 128)) 72 = (22 : ℤ) := by
    decide +kernel
  have sum200 : rangeTotal (contribution chi28 charPrefix28 28 table28 40006) 200 = (41 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 40006) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 40006) (i + 128)) 72 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 40006) 128 72
      _ = _ := by rw [part0, part128]; decide
  rw [sum200]
  decide +kernel

theorem step28_79 :
    table28 39500 = groupedStep chi28 28 table28 39500 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 39500
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 39500 = 198 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 39500) 128 = (-9 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 39500) (i + 128)) 70 = (50 : ℤ) := by
    decide +kernel
  have sum198 : rangeTotal (contribution chi28 charPrefix28 28 table28 39500) 198 = (41 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 39500) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 39500) (i + 128)) 70 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 39500) 128 70
      _ = _ := by rw [part0, part128]; decide
  rw [sum198]
  decide +kernel

theorem step28_80 :
    table28 39006 = groupedStep chi28 28 table28 39006 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 39006
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 39006 = 197 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 39006) 128 = (5 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 39006) (i + 128)) 69 = (52 : ℤ) := by
    decide +kernel
  have sum197 : rangeTotal (contribution chi28 charPrefix28 28 table28 39006) 197 = (57 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 39006) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 39006) (i + 128)) 69 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 39006) 128 69
      _ = _ := by rw [part0, part128]; decide
  rw [sum197]
  decide +kernel

theorem step28_81 :
    table28 38524 = groupedStep chi28 28 table28 38524 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 38524
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 38524 = 196 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 38524) 128 = (-1 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 38524) (i + 128)) 68 = (49 : ℤ) := by
    decide +kernel
  have sum196 : rangeTotal (contribution chi28 charPrefix28 28 table28 38524) 196 = (48 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 38524) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 38524) (i + 128)) 68 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 38524) 128 68
      _ = _ := by rw [part0, part128]; decide
  rw [sum196]
  decide +kernel

theorem step28_82 :
    table28 38055 = groupedStep chi28 28 table28 38055 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 38055
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 38055 = 195 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 38055) 128 = (-12 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 38055) (i + 128)) 67 = (42 : ℤ) := by
    decide +kernel
  have sum195 : rangeTotal (contribution chi28 charPrefix28 28 table28 38055) 195 = (30 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 38055) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 38055) (i + 128)) 67 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 38055) 128 67
      _ = _ := by rw [part0, part128]; decide
  rw [sum195]
  decide +kernel

theorem step28_83 :
    table28 37596 = groupedStep chi28 28 table28 37596 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 37596
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 37596 = 193 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 37596) 128 = (19 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 37596) (i + 128)) 65 = (6 : ℤ) := by
    decide +kernel
  have sum193 : rangeTotal (contribution chi28 charPrefix28 28 table28 37596) 193 = (25 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 37596) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 37596) (i + 128)) 65 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 37596) 128 65
      _ = _ := by rw [part0, part128]; decide
  rw [sum193]
  decide +kernel

theorem step28_84 :
    table28 37148 = groupedStep chi28 28 table28 37148 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 37148
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 37148 = 192 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 37148) 128 = (15 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 37148) (i + 128)) 64 = (-4 : ℤ) := by
    decide +kernel
  have sum192 : rangeTotal (contribution chi28 charPrefix28 28 table28 37148) 192 = (11 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 37148) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 37148) (i + 128)) 64 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 37148) 128 64
      _ = _ := by rw [part0, part128]; decide
  rw [sum192]
  decide +kernel

theorem step28_85 :
    table28 36711 = groupedStep chi28 28 table28 36711 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 36711
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 36711 = 191 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 36711) 128 = (23 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 36711) (i + 128)) 63 = (-23 : ℤ) := by
    decide +kernel
  have sum191 : rangeTotal (contribution chi28 charPrefix28 28 table28 36711) 191 = (0 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 36711) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 36711) (i + 128)) 63 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 36711) 128 63
      _ = _ := by rw [part0, part128]; decide
  rw [sum191]
  decide +kernel

theorem step28_86 :
    table28 36285 = groupedStep chi28 28 table28 36285 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 36285
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 36285 = 190 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 36285) 128 = (13 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 36285) (i + 128)) 62 = (-12 : ℤ) := by
    decide +kernel
  have sum190 : rangeTotal (contribution chi28 charPrefix28 28 table28 36285) 190 = (1 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 36285) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 36285) (i + 128)) 62 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 36285) 128 62
      _ = _ := by rw [part0, part128]; decide
  rw [sum190]
  decide +kernel

theorem step28_87 :
    table28 35867 = groupedStep chi28 28 table28 35867 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 35867
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 35867 = 189 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 35867) 128 = (-20 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 35867) (i + 128)) 61 = (18 : ℤ) := by
    decide +kernel
  have sum189 : rangeTotal (contribution chi28 charPrefix28 28 table28 35867) 189 = (-2 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 35867) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 35867) (i + 128)) 61 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 35867) 128 61
      _ = _ := by rw [part0, part128]; decide
  rw [sum189]
  decide +kernel

theorem step28_88 :
    table28 35460 = groupedStep chi28 28 table28 35460 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 35460
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 35460 = 188 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 35460) 128 = (-31 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 35460) (i + 128)) 60 = (32 : ℤ) := by
    decide +kernel
  have sum188 : rangeTotal (contribution chi28 charPrefix28 28 table28 35460) 188 = (1 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 35460) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 35460) (i + 128)) 60 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 35460) 128 60
      _ = _ := by rw [part0, part128]; decide
  rw [sum188]
  decide +kernel

theorem step28_89 :
    table28 35061 = groupedStep chi28 28 table28 35061 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 35061
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 35061 = 187 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 35061) 128 = (-13 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 35061) (i + 128)) 59 = (44 : ℤ) := by
    decide +kernel
  have sum187 : rangeTotal (contribution chi28 charPrefix28 28 table28 35061) 187 = (31 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 35061) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 35061) (i + 128)) 59 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 35061) 128 59
      _ = _ := by rw [part0, part128]; decide
  rw [sum187]
  decide +kernel

theorem step28_90 :
    table28 34672 = groupedStep chi28 28 table28 34672 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 34672
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 34672 = 186 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 34672) 128 = (-17 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 34672) (i + 128)) 58 = (40 : ℤ) := by
    decide +kernel
  have sum186 : rangeTotal (contribution chi28 charPrefix28 28 table28 34672) 186 = (23 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 34672) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 34672) (i + 128)) 58 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 34672) 128 58
      _ = _ := by rw [part0, part128]; decide
  rw [sum186]
  decide +kernel

theorem step28_91 :
    table28 34291 = groupedStep chi28 28 table28 34291 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 34291
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 34291 = 185 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 34291) 128 = (-4 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 34291) (i + 128)) 57 = (31 : ℤ) := by
    decide +kernel
  have sum185 : rangeTotal (contribution chi28 charPrefix28 28 table28 34291) 185 = (27 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 34291) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 34291) (i + 128)) 57 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 34291) 128 57
      _ = _ := by rw [part0, part128]; decide
  rw [sum185]
  decide +kernel

theorem step28_92 :
    table28 33918 = groupedStep chi28 28 table28 33918 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 33918
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 33918 = 184 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 33918) 128 = (27 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 33918) (i + 128)) 56 = (9 : ℤ) := by
    decide +kernel
  have sum184 : rangeTotal (contribution chi28 charPrefix28 28 table28 33918) 184 = (36 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 33918) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 33918) (i + 128)) 56 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 33918) 128 56
      _ = _ := by rw [part0, part128]; decide
  rw [sum184]
  decide +kernel

theorem step28_93 :
    table28 33553 = groupedStep chi28 28 table28 33553 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 33553
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 33553 = 183 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 33553) 128 = (20 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 33553) (i + 128)) 55 = (14 : ℤ) := by
    decide +kernel
  have sum183 : rangeTotal (contribution chi28 charPrefix28 28 table28 33553) 183 = (34 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 33553) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 33553) (i + 128)) 55 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 33553) 128 55
      _ = _ := by rw [part0, part128]; decide
  rw [sum183]
  decide +kernel

theorem step28_94 :
    table28 33196 = groupedStep chi28 28 table28 33196 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 33196
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 33196 = 182 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 33196) 128 = (33 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 33196) (i + 128)) 54 = (6 : ℤ) := by
    decide +kernel
  have sum182 : rangeTotal (contribution chi28 charPrefix28 28 table28 33196) 182 = (39 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 33196) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 33196) (i + 128)) 54 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 33196) 128 54
      _ = _ := by rw [part0, part128]; decide
  rw [sum182]
  decide +kernel

theorem step28_95 :
    table28 32847 = groupedStep chi28 28 table28 32847 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 32847
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 32847 = 181 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 32847) 128 = (34 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 32847) (i + 128)) 53 = (0 : ℤ) := by
    decide +kernel
  have sum181 : rangeTotal (contribution chi28 charPrefix28 28 table28 32847) 181 = (34 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 32847) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 32847) (i + 128)) 53 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 32847) 128 53
      _ = _ := by rw [part0, part128]; decide
  rw [sum181]
  decide +kernel

theorem step28_96 :
    table28 32505 = groupedStep chi28 28 table28 32505 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 32505
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 32505 = 180 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 32505) 128 = (26 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 32505) (i + 128)) 52 = (7 : ℤ) := by
    decide +kernel
  have sum180 : rangeTotal (contribution chi28 charPrefix28 28 table28 32505) 180 = (33 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 32505) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 32505) (i + 128)) 52 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 32505) 128 52
      _ = _ := by rw [part0, part128]; decide
  rw [sum180]
  decide +kernel

theorem step28_97 :
    table28 32170 = groupedStep chi28 28 table28 32170 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 32170
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 32170 = 179 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 32170) 128 = (7 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 32170) (i + 128)) 51 = (10 : ℤ) := by
    decide +kernel
  have sum179 : rangeTotal (contribution chi28 charPrefix28 28 table28 32170) 179 = (17 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 32170) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 32170) (i + 128)) 51 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 32170) 128 51
      _ = _ := by rw [part0, part128]; decide
  rw [sum179]
  decide +kernel

theorem step28_98 :
    table28 31841 = groupedStep chi28 28 table28 31841 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 31841
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 31841 = 178 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 31841) 128 = (29 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 31841) (i + 128)) 50 = (4 : ℤ) := by
    decide +kernel
  have sum178 : rangeTotal (contribution chi28 charPrefix28 28 table28 31841) 178 = (33 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 31841) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 31841) (i + 128)) 50 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 31841) 128 50
      _ = _ := by rw [part0, part128]; decide
  rw [sum178]
  decide +kernel

theorem step28_99 :
    table28 31520 = groupedStep chi28 28 table28 31520 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 31520
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 31520 = 177 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 31520) 128 = (23 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 31520) (i + 128)) 49 = (12 : ℤ) := by
    decide +kernel
  have sum177 : rangeTotal (contribution chi28 charPrefix28 28 table28 31520) 177 = (35 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 31520) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 31520) (i + 128)) 49 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 31520) 128 49
      _ = _ := by rw [part0, part128]; decide
  rw [sum177]
  decide +kernel

theorem step28_100 :
    table28 31205 = groupedStep chi28 28 table28 31205 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 31205
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 31205 = 176 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 31205) 128 = (23 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 31205) (i + 128)) 48 = (29 : ℤ) := by
    decide +kernel
  have sum176 : rangeTotal (contribution chi28 charPrefix28 28 table28 31205) 176 = (52 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 31205) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 31205) (i + 128)) 48 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 31205) 128 48
      _ = _ := by rw [part0, part128]; decide
  rw [sum176]
  decide +kernel

end SunSum
