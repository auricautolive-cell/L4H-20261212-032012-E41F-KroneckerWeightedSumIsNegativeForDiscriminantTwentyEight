import SunData28

namespace SunSum

theorem step28_5 :
    table28 624103 = groupedStep chi28 28 table28 624103 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 624103
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 624103 = 790 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 624103) 128 = (-197 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 624103) (i + 128)) 128 = (-64 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 624103) (i + 256)) 128 = (116 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 624103) (i + 384)) 128 = (-6 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 624103) (i + 512)) 128 = (152 : ℤ) := by
    decide +kernel
  have part640 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 624103) (i + 640)) 128 = (13 : ℤ) := by
    decide +kernel
  have part768 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 624103) (i + 768)) 22 = (13 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 624103) 256 = (-261 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 624103) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 624103) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 624103) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contribution chi28 charPrefix28 28 table28 624103) 384 = (-145 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 624103) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 624103) (i + 256)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 624103) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contribution chi28 charPrefix28 28 table28 624103) 512 = (-151 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 624103) 384 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 624103) (i + 384)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 624103) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum640 : rangeTotal (contribution chi28 charPrefix28 28 table28 624103) 640 = (1 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 624103) 512 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 624103) (i + 512)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 624103) 512 128
      _ = _ := by rw [sum512, part512]; decide
  have sum768 : rangeTotal (contribution chi28 charPrefix28 28 table28 624103) 768 = (14 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 624103) 640 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 624103) (i + 640)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 624103) 640 128
      _ = _ := by rw [sum640, part640]; decide
  have sum790 : rangeTotal (contribution chi28 charPrefix28 28 table28 624103) 790 = (27 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 624103) 768 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 624103) (i + 768)) 22 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 624103) 768 22
      _ = _ := by rw [sum768, part768]; decide
  rw [sum790]
  decide +kernel

theorem step28_6 :
    table28 520085 = groupedStep chi28 28 table28 520085 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 520085
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 520085 = 721 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 520085) 128 = (-13 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 520085) (i + 128)) 128 = (49 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 520085) (i + 256)) 128 = (144 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 520085) (i + 384)) 128 = (-16 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 520085) (i + 512)) 128 = (88 : ℤ) := by
    decide +kernel
  have part640 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 520085) (i + 640)) 81 = (-12 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 520085) 256 = (36 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 520085) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 520085) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 520085) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contribution chi28 charPrefix28 28 table28 520085) 384 = (180 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 520085) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 520085) (i + 256)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 520085) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contribution chi28 charPrefix28 28 table28 520085) 512 = (164 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 520085) 384 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 520085) (i + 384)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 520085) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum640 : rangeTotal (contribution chi28 charPrefix28 28 table28 520085) 640 = (252 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 520085) 512 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 520085) (i + 512)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 520085) 512 128
      _ = _ := by rw [sum512, part512]; decide
  have sum721 : rangeTotal (contribution chi28 charPrefix28 28 table28 520085) 721 = (240 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 520085) 640 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 520085) (i + 640)) 81 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 520085) 640 81
      _ = _ := by rw [sum640, part640]; decide
  rw [sum721]
  decide +kernel

theorem step28_7 :
    table28 445787 = groupedStep chi28 28 table28 445787 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 445787
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 445787 = 667 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 445787) 128 = (-14 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 445787) (i + 128)) 128 = (-78 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 445787) (i + 256)) 128 = (193 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 445787) (i + 384)) 128 = (20 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 445787) (i + 512)) 128 = (73 : ℤ) := by
    decide +kernel
  have part640 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 445787) (i + 640)) 27 = (20 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 445787) 256 = (-92 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 445787) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 445787) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 445787) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contribution chi28 charPrefix28 28 table28 445787) 384 = (101 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 445787) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 445787) (i + 256)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 445787) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contribution chi28 charPrefix28 28 table28 445787) 512 = (121 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 445787) 384 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 445787) (i + 384)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 445787) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum640 : rangeTotal (contribution chi28 charPrefix28 28 table28 445787) 640 = (194 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 445787) 512 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 445787) (i + 512)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 445787) 512 128
      _ = _ := by rw [sum512, part512]; decide
  have sum667 : rangeTotal (contribution chi28 charPrefix28 28 table28 445787) 667 = (214 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 445787) 640 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 445787) (i + 640)) 27 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 445787) 640 27
      _ = _ := by rw [sum640, part640]; decide
  rw [sum667]
  decide +kernel

theorem step28_8 :
    table28 390064 = groupedStep chi28 28 table28 390064 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 390064
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 390064 = 624 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 390064) 128 = (-65 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 390064) (i + 128)) 128 = (33 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 390064) (i + 256)) 128 = (162 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 390064) (i + 384)) 128 = (25 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 390064) (i + 512)) 112 = (13 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 390064) 256 = (-32 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 390064) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 390064) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 390064) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contribution chi28 charPrefix28 28 table28 390064) 384 = (130 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 390064) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 390064) (i + 256)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 390064) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contribution chi28 charPrefix28 28 table28 390064) 512 = (155 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 390064) 384 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 390064) (i + 384)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 390064) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum624 : rangeTotal (contribution chi28 charPrefix28 28 table28 390064) 624 = (168 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 390064) 512 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 390064) (i + 512)) 112 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 390064) 512 112
      _ = _ := by rw [sum512, part512]; decide
  rw [sum624]
  decide +kernel

theorem step28_9 :
    table28 346723 = groupedStep chi28 28 table28 346723 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 346723
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 346723 = 588 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 346723) 128 = (-101 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 346723) (i + 128)) 128 = (-27 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 346723) (i + 256)) 128 = (129 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 346723) (i + 384)) 128 = (64 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 346723) (i + 512)) 76 = (25 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 346723) 256 = (-128 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 346723) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 346723) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 346723) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contribution chi28 charPrefix28 28 table28 346723) 384 = (1 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 346723) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 346723) (i + 256)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 346723) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contribution chi28 charPrefix28 28 table28 346723) 512 = (65 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 346723) 384 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 346723) (i + 384)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 346723) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum588 : rangeTotal (contribution chi28 charPrefix28 28 table28 346723) 588 = (90 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 346723) 512 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 346723) (i + 512)) 76 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 346723) 512 76
      _ = _ := by rw [sum512, part512]; decide
  rw [sum588]
  decide +kernel

theorem step28_10 :
    table28 312051 = groupedStep chi28 28 table28 312051 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 312051
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 312051 = 558 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 312051) 128 = (15 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 312051) (i + 128)) 128 = (-62 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 312051) (i + 256)) 128 = (128 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 312051) (i + 384)) 128 = (58 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 312051) (i + 512)) 46 = (36 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 312051) 256 = (-47 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 312051) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 312051) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 312051) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contribution chi28 charPrefix28 28 table28 312051) 384 = (81 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 312051) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 312051) (i + 256)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 312051) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contribution chi28 charPrefix28 28 table28 312051) 512 = (139 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 312051) 384 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 312051) (i + 384)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 312051) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum558 : rangeTotal (contribution chi28 charPrefix28 28 table28 312051) 558 = (175 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 312051) 512 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 312051) (i + 512)) 46 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 312051) 512 46
      _ = _ := by rw [sum512, part512]; decide
  rw [sum558]
  decide +kernel

theorem step28_11 :
    table28 283683 = groupedStep chi28 28 table28 283683 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 283683
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 283683 = 532 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 283683) 128 = (-97 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 283683) (i + 128)) 128 = (-62 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 283683) (i + 256)) 128 = (156 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 283683) (i + 384)) 128 = (64 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 283683) (i + 512)) 20 = (12 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 283683) 256 = (-159 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 283683) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 283683) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 283683) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contribution chi28 charPrefix28 28 table28 283683) 384 = (-3 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 283683) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 283683) (i + 256)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 283683) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contribution chi28 charPrefix28 28 table28 283683) 512 = (61 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 283683) 384 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 283683) (i + 384)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 283683) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum532 : rangeTotal (contribution chi28 charPrefix28 28 table28 283683) 532 = (73 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 283683) 512 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 283683) (i + 512)) 20 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 283683) 512 20
      _ = _ := by rw [sum512, part512]; decide
  rw [sum532]
  decide +kernel

theorem step28_12 :
    table28 260042 = groupedStep chi28 28 table28 260042 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 260042
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 260042 = 509 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 260042) 128 = (-54 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 260042) (i + 128)) 128 = (-35 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 260042) (i + 256)) 128 = (113 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 260042) (i + 384)) 125 = (71 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 260042) 256 = (-89 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 260042) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 260042) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 260042) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contribution chi28 charPrefix28 28 table28 260042) 384 = (24 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 260042) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 260042) (i + 256)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 260042) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum509 : rangeTotal (contribution chi28 charPrefix28 28 table28 260042) 509 = (95 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 260042) 384 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 260042) (i + 384)) 125 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 260042) 384 125
      _ = _ := by rw [sum384, part384]; decide
  rw [sum509]
  decide +kernel

theorem step28_13 :
    table28 240039 = groupedStep chi28 28 table28 240039 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 240039
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 240039 = 489 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 240039) 128 = (-2 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 240039) (i + 128)) 128 = (-52 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 240039) (i + 256)) 128 = (92 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 240039) (i + 384)) 105 = (40 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 240039) 256 = (-54 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 240039) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 240039) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 240039) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contribution chi28 charPrefix28 28 table28 240039) 384 = (38 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 240039) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 240039) (i + 256)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 240039) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum489 : rangeTotal (contribution chi28 charPrefix28 28 table28 240039) 489 = (78 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 240039) 384 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 240039) (i + 384)) 105 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 240039) 384 105
      _ = _ := by rw [sum384, part384]; decide
  rw [sum489]
  decide +kernel

theorem step28_14 :
    table28 222893 = groupedStep chi28 28 table28 222893 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 222893
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 222893 = 472 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 222893) 128 = (42 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 222893) (i + 128)) 128 = (42 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 222893) (i + 256)) 128 = (77 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 222893) (i + 384)) 88 = (33 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 222893) 256 = (84 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 222893) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 222893) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 222893) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contribution chi28 charPrefix28 28 table28 222893) 384 = (161 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 222893) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 222893) (i + 256)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 222893) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum472 : rangeTotal (contribution chi28 charPrefix28 28 table28 222893) 472 = (194 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 222893) 384 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 222893) (i + 384)) 88 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 222893) 384 88
      _ = _ := by rw [sum384, part384]; decide
  rw [sum472]
  decide +kernel

theorem step28_15 :
    table28 208034 = groupedStep chi28 28 table28 208034 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 208034
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 208034 = 456 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 208034) 128 = (225 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 208034) (i + 128)) 128 = (24 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 208034) (i + 256)) 128 = (102 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 208034) (i + 384)) 72 = (20 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 208034) 256 = (249 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 208034) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 208034) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 208034) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contribution chi28 charPrefix28 28 table28 208034) 384 = (351 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 208034) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 208034) (i + 256)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 208034) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum456 : rangeTotal (contribution chi28 charPrefix28 28 table28 208034) 456 = (371 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 208034) 384 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 208034) (i + 384)) 72 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 208034) 384 72
      _ = _ := by rw [sum384, part384]; decide
  rw [sum456]
  decide +kernel

theorem step28_16 :
    table28 195032 = groupedStep chi28 28 table28 195032 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 195032
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 195032 = 441 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 195032) 128 = (344 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 195032) (i + 128)) 128 = (3 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 195032) (i + 256)) 128 = (60 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 195032) (i + 384)) 57 = (12 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 195032) 256 = (347 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 195032) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 195032) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 195032) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contribution chi28 charPrefix28 28 table28 195032) 384 = (407 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 195032) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 195032) (i + 256)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 195032) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum441 : rangeTotal (contribution chi28 charPrefix28 28 table28 195032) 441 = (419 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 195032) 384 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 195032) (i + 384)) 57 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 195032) 384 57
      _ = _ := by rw [sum384, part384]; decide
  rw [sum441]
  decide +kernel

theorem step28_17 :
    table28 183559 = groupedStep chi28 28 table28 183559 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 183559
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 183559 = 428 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 183559) 128 = (267 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 183559) (i + 128)) 128 = (40 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 183559) (i + 256)) 128 = (59 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 183559) (i + 384)) 44 = (15 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 183559) 256 = (307 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 183559) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 183559) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 183559) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contribution chi28 charPrefix28 28 table28 183559) 384 = (366 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 183559) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 183559) (i + 256)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 183559) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum428 : rangeTotal (contribution chi28 charPrefix28 28 table28 183559) 428 = (381 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 183559) 384 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 183559) (i + 384)) 44 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 183559) 384 44
      _ = _ := by rw [sum384, part384]; decide
  rw [sum428]
  decide +kernel

theorem step28_18 :
    table28 173361 = groupedStep chi28 28 table28 173361 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 173361
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 173361 = 416 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 173361) 128 = (317 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 173361) (i + 128)) 128 = (7 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 173361) (i + 256)) 128 = (50 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 173361) (i + 384)) 32 = (8 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 173361) 256 = (324 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 173361) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 173361) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 173361) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contribution chi28 charPrefix28 28 table28 173361) 384 = (374 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 173361) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 173361) (i + 256)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 173361) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum416 : rangeTotal (contribution chi28 charPrefix28 28 table28 173361) 416 = (382 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 173361) 384 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 173361) (i + 384)) 32 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 173361) 384 32
      _ = _ := by rw [sum384, part384]; decide
  rw [sum416]
  decide +kernel

theorem step28_19 :
    table28 164237 = groupedStep chi28 28 table28 164237 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 164237
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 164237 = 405 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 164237) 128 = (247 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 164237) (i + 128)) 128 = (1 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 164237) (i + 256)) 128 = (118 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 164237) (i + 384)) 21 = (-2 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 164237) 256 = (248 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 164237) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 164237) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 164237) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contribution chi28 charPrefix28 28 table28 164237) 384 = (366 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 164237) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 164237) (i + 256)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 164237) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum405 : rangeTotal (contribution chi28 charPrefix28 28 table28 164237) 405 = (364 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 164237) 384 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 164237) (i + 384)) 21 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 164237) 384 21
      _ = _ := by rw [sum384, part384]; decide
  rw [sum405]
  decide +kernel

theorem step28_20 :
    table28 156025 = groupedStep chi28 28 table28 156025 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 156025
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 156025 = 395 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 156025) 128 = (324 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 156025) (i + 128)) 128 = (-30 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 156025) (i + 256)) 128 = (73 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 156025) (i + 384)) 11 = (-7 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 156025) 256 = (294 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 156025) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 156025) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 156025) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contribution chi28 charPrefix28 28 table28 156025) 384 = (367 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 156025) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 156025) (i + 256)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 156025) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum395 : rangeTotal (contribution chi28 charPrefix28 28 table28 156025) 395 = (360 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 156025) 384 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 156025) (i + 384)) 11 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 156025) 384 11
      _ = _ := by rw [sum384, part384]; decide
  rw [sum395]
  decide +kernel

theorem step28_21 :
    table28 148595 = groupedStep chi28 28 table28 148595 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 148595
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 148595 = 385 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 148595) 128 = (271 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 148595) (i + 128)) 128 = (-13 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 148595) (i + 256)) 128 = (90 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 148595) (i + 384)) 1 = (0 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 148595) 256 = (258 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 148595) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 148595) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 148595) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contribution chi28 charPrefix28 28 table28 148595) 384 = (348 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 148595) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 148595) (i + 256)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 148595) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum385 : rangeTotal (contribution chi28 charPrefix28 28 table28 148595) 385 = (348 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 148595) 384 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 148595) (i + 384)) 1 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 148595) 384 1
      _ = _ := by rw [sum384, part384]; decide
  rw [sum385]
  decide +kernel

theorem step28_22 :
    table28 141841 = groupedStep chi28 28 table28 141841 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 141841
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 141841 = 376 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 141841) 128 = (197 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 141841) (i + 128)) 128 = (-6 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 141841) (i + 256)) 120 = (60 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 141841) 256 = (191 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 141841) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 141841) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 141841) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum376 : rangeTotal (contribution chi28 charPrefix28 28 table28 141841) 376 = (251 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 141841) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 141841) (i + 256)) 120 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 141841) 256 120
      _ = _ := by rw [sum256, part256]; decide
  rw [sum376]
  decide +kernel

theorem step28_23 :
    table28 135674 = groupedStep chi28 28 table28 135674 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 135674
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 135674 = 368 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 135674) 128 = (256 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 135674) (i + 128)) 128 = (-16 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 135674) (i + 256)) 112 = (102 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 135674) 256 = (240 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 135674) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 135674) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 135674) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum368 : rangeTotal (contribution chi28 charPrefix28 28 table28 135674) 368 = (342 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 135674) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 135674) (i + 256)) 112 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 135674) 256 112
      _ = _ := by rw [sum256, part256]; decide
  rw [sum368]
  decide +kernel

theorem step28_24 :
    table28 130021 = groupedStep chi28 28 table28 130021 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 130021
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 130021 = 360 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 130021) 128 = (227 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 130021) (i + 128)) 128 = (37 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 130021) (i + 256)) 104 = (46 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 130021) 256 = (264 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 130021) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 130021) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 130021) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum360 : rangeTotal (contribution chi28 charPrefix28 28 table28 130021) 360 = (310 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 130021) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 130021) (i + 256)) 104 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 130021) 256 104
      _ = _ := by rw [sum256, part256]; decide
  rw [sum360]
  decide +kernel

theorem step28_25 :
    table28 124820 = groupedStep chi28 28 table28 124820 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 124820
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 124820 = 353 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 124820) 128 = (222 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 124820) (i + 128)) 128 = (44 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 124820) (i + 256)) 97 = (34 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 124820) 256 = (266 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 124820) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 124820) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 124820) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum353 : rangeTotal (contribution chi28 charPrefix28 28 table28 124820) 353 = (300 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 124820) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 124820) (i + 256)) 97 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 124820) 256 97
      _ = _ := by rw [sum256, part256]; decide
  rw [sum353]
  decide +kernel

theorem step28_26 :
    table28 120019 = groupedStep chi28 28 table28 120019 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 120019
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 120019 = 346 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 120019) 128 = (227 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 120019) (i + 128)) 128 = (-8 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 120019) (i + 256)) 90 = (92 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 120019) 256 = (219 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 120019) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 120019) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 120019) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum346 : rangeTotal (contribution chi28 charPrefix28 28 table28 120019) 346 = (311 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 120019) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 120019) (i + 256)) 90 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 120019) 256 90
      _ = _ := by rw [sum256, part256]; decide
  rw [sum346]
  decide +kernel

theorem step28_27 :
    table28 115574 = groupedStep chi28 28 table28 115574 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 115574
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 115574 = 339 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 115574) 128 = (231 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 115574) (i + 128)) 128 = (35 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 115574) (i + 256)) 83 = (30 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 115574) 256 = (266 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 115574) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 115574) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 115574) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum339 : rangeTotal (contribution chi28 charPrefix28 28 table28 115574) 339 = (296 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 115574) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 115574) (i + 256)) 83 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 115574) 256 83
      _ = _ := by rw [sum256, part256]; decide
  rw [sum339]
  decide +kernel

theorem step28_28 :
    table28 111446 = groupedStep chi28 28 table28 111446 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 111446
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 111446 = 333 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 111446) 128 = (206 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 111446) (i + 128)) 128 = (75 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 111446) (i + 256)) 77 = (40 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 111446) 256 = (281 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 111446) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 111446) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 111446) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum333 : rangeTotal (contribution chi28 charPrefix28 28 table28 111446) 333 = (321 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 111446) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 111446) (i + 256)) 77 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 111446) 256 77
      _ = _ := by rw [sum256, part256]; decide
  rw [sum333]
  decide +kernel

theorem step28_29 :
    table28 107603 = groupedStep chi28 28 table28 107603 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 107603
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 107603 = 328 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 107603) 128 = (238 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 107603) (i + 128)) 128 = (62 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 107603) (i + 256)) 72 = (62 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 107603) 256 = (300 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 107603) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 107603) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 107603) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum328 : rangeTotal (contribution chi28 charPrefix28 28 table28 107603) 328 = (362 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 107603) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 107603) (i + 256)) 72 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 107603) 256 72
      _ = _ := by rw [sum256, part256]; decide
  rw [sum328]
  decide +kernel

theorem step28_30 :
    table28 104017 = groupedStep chi28 28 table28 104017 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 104017
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 104017 = 322 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 104017) 128 = (231 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 104017) (i + 128)) 128 = (58 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 104017) (i + 256)) 66 = (18 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 104017) 256 = (289 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 104017) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 104017) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 104017) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum322 : rangeTotal (contribution chi28 charPrefix28 28 table28 104017) 322 = (307 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 104017) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 104017) (i + 256)) 66 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 104017) 256 66
      _ = _ := by rw [sum256, part256]; decide
  rw [sum322]
  decide +kernel

theorem step28_31 :
    table28 100661 = groupedStep chi28 28 table28 100661 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 100661
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 100661 = 317 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 100661) 128 = (226 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 100661) (i + 128)) 128 = (37 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 100661) (i + 256)) 61 = (32 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 100661) 256 = (263 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 100661) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 100661) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 100661) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum317 : rangeTotal (contribution chi28 charPrefix28 28 table28 100661) 317 = (295 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 100661) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 100661) (i + 256)) 61 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 100661) 256 61
      _ = _ := by rw [sum256, part256]; decide
  rw [sum317]
  decide +kernel

theorem step28_32 :
    table28 97516 = groupedStep chi28 28 table28 97516 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 97516
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 97516 = 312 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 97516) 128 = (240 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 97516) (i + 128)) 128 = (49 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 97516) (i + 256)) 56 = (56 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 97516) 256 = (289 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 97516) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 97516) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 97516) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum312 : rangeTotal (contribution chi28 charPrefix28 28 table28 97516) 312 = (345 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 97516) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 97516) (i + 256)) 56 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 97516) 256 56
      _ = _ := by rw [sum256, part256]; decide
  rw [sum312]
  decide +kernel

theorem step28_33 :
    table28 94561 = groupedStep chi28 28 table28 94561 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 94561
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 94561 = 307 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 94561) 128 = (245 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 94561) (i + 128)) 128 = (78 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 94561) (i + 256)) 51 = (14 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 94561) 256 = (323 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 94561) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 94561) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 94561) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum307 : rangeTotal (contribution chi28 charPrefix28 28 table28 94561) 307 = (337 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 94561) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 94561) (i + 256)) 51 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 94561) 256 51
      _ = _ := by rw [sum256, part256]; decide
  rw [sum307]
  decide +kernel

theorem step28_34 :
    table28 91779 = groupedStep chi28 28 table28 91779 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 91779
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 91779 = 302 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 91779) 128 = (234 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 91779) (i + 128)) 128 = (16 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 91779) (i + 256)) 46 = (36 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 91779) 256 = (250 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 91779) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 91779) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 91779) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum302 : rangeTotal (contribution chi28 charPrefix28 28 table28 91779) 302 = (286 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 91779) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 91779) (i + 256)) 46 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 91779) 256 46
      _ = _ := by rw [sum256, part256]; decide
  rw [sum302]
  decide +kernel

theorem step28_35 :
    table28 89157 = groupedStep chi28 28 table28 89157 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 89157
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 89157 = 298 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 89157) 128 = (177 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 89157) (i + 128)) 128 = (48 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 89157) (i + 256)) 42 = (10 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 89157) 256 = (225 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 89157) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 89157) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 89157) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum298 : rangeTotal (contribution chi28 charPrefix28 28 table28 89157) 298 = (235 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 89157) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 89157) (i + 256)) 42 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 89157) 256 42
      _ = _ := by rw [sum256, part256]; decide
  rw [sum298]
  decide +kernel

theorem step28_36 :
    table28 86680 = groupedStep chi28 28 table28 86680 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 86680
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 86680 = 294 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 86680) 128 = (126 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 86680) (i + 128)) 128 = (57 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 86680) (i + 256)) 38 = (8 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 86680) 256 = (183 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 86680) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 86680) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 86680) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum294 : rangeTotal (contribution chi28 charPrefix28 28 table28 86680) 294 = (191 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 86680) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 86680) (i + 256)) 38 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 86680) 256 38
      _ = _ := by rw [sum256, part256]; decide
  rw [sum294]
  decide +kernel

theorem step28_37 :
    table28 84338 = groupedStep chi28 28 table28 84338 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 84338
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 84338 = 290 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 84338) 128 = (196 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 84338) (i + 128)) 128 = (1 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 84338) (i + 256)) 34 = (34 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 84338) 256 = (197 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 84338) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 84338) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 84338) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum290 : rangeTotal (contribution chi28 charPrefix28 28 table28 84338) 290 = (231 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 84338) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 84338) (i + 256)) 34 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 84338) 256 34
      _ = _ := by rw [sum256, part256]; decide
  rw [sum290]
  decide +kernel

theorem step28_38 :
    table28 82118 = groupedStep chi28 28 table28 82118 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 82118
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 82118 = 286 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 82118) 128 = (117 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 82118) (i + 128)) 128 = (56 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 82118) (i + 256)) 30 = (10 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 82118) 256 = (173 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 82118) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 82118) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 82118) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum286 : rangeTotal (contribution chi28 charPrefix28 28 table28 82118) 286 = (183 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 82118) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 82118) (i + 256)) 30 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 82118) 256 30
      _ = _ := by rw [sum256, part256]; decide
  rw [sum286]
  decide +kernel

theorem step28_39 :
    table28 80013 = groupedStep chi28 28 table28 80013 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 80013
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 80013 = 282 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 80013) 128 = (193 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 80013) (i + 128)) 128 = (41 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 80013) (i + 256)) 26 = (4 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 80013) 256 = (234 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 80013) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 80013) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 80013) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum282 : rangeTotal (contribution chi28 charPrefix28 28 table28 80013) 282 = (238 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 80013) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 80013) (i + 256)) 26 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 80013) 256 26
      _ = _ := by rw [sum256, part256]; decide
  rw [sum282]
  decide +kernel

theorem step28_40 :
    table28 78012 = groupedStep chi28 28 table28 78012 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 78012
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 78012 = 279 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 78012) 128 = (142 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 78012) (i + 128)) 128 = (54 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 78012) (i + 256)) 23 = (36 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 78012) 256 = (196 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 78012) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 78012) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 78012) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum279 : rangeTotal (contribution chi28 charPrefix28 28 table28 78012) 279 = (232 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 78012) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 78012) (i + 256)) 23 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 78012) 256 23
      _ = _ := by rw [sum256, part256]; decide
  rw [sum279]
  decide +kernel

theorem step28_41 :
    table28 76110 = groupedStep chi28 28 table28 76110 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 76110
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 76110 = 275 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 76110) 128 = (207 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 76110) (i + 128)) 128 = (10 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 76110) (i + 256)) 19 = (26 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 76110) 256 = (217 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 76110) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 76110) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 76110) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum275 : rangeTotal (contribution chi28 charPrefix28 28 table28 76110) 275 = (243 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 76110) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 76110) (i + 256)) 19 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 76110) 256 19
      _ = _ := by rw [sum256, part256]; decide
  rw [sum275]
  decide +kernel

theorem step28_42 :
    table28 74297 = groupedStep chi28 28 table28 74297 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 74297
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 74297 = 272 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 74297) 128 = (106 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 74297) (i + 128)) 128 = (86 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 74297) (i + 256)) 16 = (4 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 74297) 256 = (192 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 74297) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 74297) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 74297) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum272 : rangeTotal (contribution chi28 charPrefix28 28 table28 74297) 272 = (196 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 74297) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 74297) (i + 256)) 16 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 74297) 256 16
      _ = _ := by rw [sum256, part256]; decide
  rw [sum272]
  decide +kernel

theorem step28_43 :
    table28 72570 = groupedStep chi28 28 table28 72570 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 72570
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 72570 = 269 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 72570) 128 = (75 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 72570) (i + 128)) 128 = (48 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 72570) (i + 256)) 13 = (10 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 72570) 256 = (123 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 72570) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 72570) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 72570) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum269 : rangeTotal (contribution chi28 charPrefix28 28 table28 72570) 269 = (133 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 72570) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 72570) (i + 256)) 13 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 72570) 256 13
      _ = _ := by rw [sum256, part256]; decide
  rw [sum269]
  decide +kernel

theorem step28_44 :
    table28 70920 = groupedStep chi28 28 table28 70920 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 70920
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 70920 = 266 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 70920) 128 = (37 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 70920) (i + 128)) 128 = (41 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 70920) (i + 256)) 10 = (38 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 70920) 256 = (78 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 70920) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 70920) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 70920) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum266 : rangeTotal (contribution chi28 charPrefix28 28 table28 70920) 266 = (116 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 70920) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 70920) (i + 256)) 10 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 70920) 256 10
      _ = _ := by rw [sum256, part256]; decide
  rw [sum266]
  decide +kernel

theorem step28_45 :
    table28 69344 = groupedStep chi28 28 table28 69344 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 69344
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 69344 = 263 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 69344) 128 = (29 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 69344) (i + 128)) 128 = (-4 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 69344) (i + 256)) 7 = (38 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 69344) 256 = (25 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 69344) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 69344) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 69344) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum263 : rangeTotal (contribution chi28 charPrefix28 28 table28 69344) 263 = (63 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 69344) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 69344) (i + 256)) 7 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 69344) 256 7
      _ = _ := by rw [sum256, part256]; decide
  rw [sum263]
  decide +kernel

theorem step28_46 :
    table28 67837 = groupedStep chi28 28 table28 67837 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 67837
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 67837 = 260 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 67837) 128 = (-9 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 67837) (i + 128)) 128 = (58 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 67837) (i + 256)) 4 = (10 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 67837) 256 = (49 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 67837) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 67837) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 67837) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum260 : rangeTotal (contribution chi28 charPrefix28 28 table28 67837) 260 = (59 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 67837) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 67837) (i + 256)) 4 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 67837) 256 4
      _ = _ := by rw [sum256, part256]; decide
  rw [sum260]
  decide +kernel

theorem step28_47 :
    table28 66393 = groupedStep chi28 28 table28 66393 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 66393
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 66393 = 257 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 66393) 128 = (20 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 66393) (i + 128)) 128 = (33 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 66393) (i + 256)) 1 = (10 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 66393) 256 = (53 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 66393) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 66393) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 66393) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum257 : rangeTotal (contribution chi28 charPrefix28 28 table28 66393) 257 = (63 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 66393) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 66393) (i + 256)) 1 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 66393) 256 1
      _ = _ := by rw [sum256, part256]; decide
  rw [sum257]
  decide +kernel

theorem step28_48 :
    table28 65010 = groupedStep chi28 28 table28 65010 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 65010
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 65010 = 254 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 65010) 128 = (-14 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 65010) (i + 128)) 126 = (31 : ℤ) := by
    decide +kernel
  have sum254 : rangeTotal (contribution chi28 charPrefix28 28 table28 65010) 254 = (17 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 65010) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 65010) (i + 128)) 126 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 65010) 128 126
      _ = _ := by rw [part0, part128]; decide
  rw [sum254]
  decide +kernel

theorem step28_49 :
    table28 63683 = groupedStep chi28 28 table28 63683 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 63683
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 63683 = 252 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 63683) 128 = (-36 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 63683) (i + 128)) 124 = (65 : ℤ) := by
    decide +kernel
  have sum252 : rangeTotal (contribution chi28 charPrefix28 28 table28 63683) 252 = (29 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 63683) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 63683) (i + 128)) 124 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 63683) 128 124
      _ = _ := by rw [part0, part128]; decide
  rw [sum252]
  decide +kernel

theorem step28_50 :
    table28 62410 = groupedStep chi28 28 table28 62410 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 62410
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 62410 = 249 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 62410) 128 = (-31 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 62410) (i + 128)) 121 = (46 : ℤ) := by
    decide +kernel
  have sum249 : rangeTotal (contribution chi28 charPrefix28 28 table28 62410) 249 = (15 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 62410) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 62410) (i + 128)) 121 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 62410) 128 121
      _ = _ := by rw [part0, part128]; decide
  rw [sum249]
  decide +kernel

theorem step28_51 :
    table28 61186 = groupedStep chi28 28 table28 61186 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 61186
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 61186 = 247 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 61186) 128 = (-7 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 61186) (i + 128)) 119 = (48 : ℤ) := by
    decide +kernel
  have sum247 : rangeTotal (contribution chi28 charPrefix28 28 table28 61186) 247 = (41 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 61186) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 61186) (i + 128)) 119 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 61186) 128 119
      _ = _ := by rw [part0, part128]; decide
  rw [sum247]
  decide +kernel

theorem step28_52 :
    table28 60009 = groupedStep chi28 28 table28 60009 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 60009
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 60009 = 244 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 60009) 128 = (-14 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 60009) (i + 128)) 116 = (41 : ℤ) := by
    decide +kernel
  have sum244 : rangeTotal (contribution chi28 charPrefix28 28 table28 60009) 244 = (27 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 60009) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 60009) (i + 128)) 116 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 60009) 128 116
      _ = _ := by rw [part0, part128]; decide
  rw [sum244]
  decide +kernel

end SunSum
