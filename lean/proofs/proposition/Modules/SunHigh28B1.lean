import SunData28

namespace SunSum

theorem step28_1 :
    table28 3120515 = groupedStep chi28 28 table28 3120515 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 3120515
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 3120515 = 1766 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 128 = (-550 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 128)) 128 = (-386 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 256)) 128 = (327 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 384)) 128 = (-51 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 512)) 128 = (138 : ℤ) := by
    decide +kernel
  have part640 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 640)) 128 = (50 : ℤ) := by
    decide +kernel
  have part768 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 768)) 128 = (58 : ℤ) := by
    decide +kernel
  have part896 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 896)) 128 = (32 : ℤ) := by
    decide +kernel
  have part1024 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 1024)) 128 = (-44 : ℤ) := by
    decide +kernel
  have part1152 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 1152)) 128 = (201 : ℤ) := by
    decide +kernel
  have part1280 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 1280)) 128 = (43 : ℤ) := by
    decide +kernel
  have part1408 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 1408)) 128 = (140 : ℤ) := by
    decide +kernel
  have part1536 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 1536)) 128 = (-88 : ℤ) := by
    decide +kernel
  have part1664 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 1664)) 102 = (130 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 256 = (-936 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 3120515) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 384 = (-609 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 256)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 3120515) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 512 = (-660 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 384 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 384)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 3120515) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum640 : rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 640 = (-522 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 512 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 512)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 3120515) 512 128
      _ = _ := by rw [sum512, part512]; decide
  have sum768 : rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 768 = (-472 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 640 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 640)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 3120515) 640 128
      _ = _ := by rw [sum640, part640]; decide
  have sum896 : rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 896 = (-414 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 768 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 768)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 3120515) 768 128
      _ = _ := by rw [sum768, part768]; decide
  have sum1024 : rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 1024 = (-382 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 896 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 896)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 3120515) 896 128
      _ = _ := by rw [sum896, part896]; decide
  have sum1152 : rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 1152 = (-426 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 1024 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 1024)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 3120515) 1024 128
      _ = _ := by rw [sum1024, part1024]; decide
  have sum1280 : rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 1280 = (-225 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 1152 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 1152)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 3120515) 1152 128
      _ = _ := by rw [sum1152, part1152]; decide
  have sum1408 : rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 1408 = (-182 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 1280 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 1280)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 3120515) 1280 128
      _ = _ := by rw [sum1280, part1280]; decide
  have sum1536 : rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 1536 = (-42 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 1408 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 1408)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 3120515) 1408 128
      _ = _ := by rw [sum1408, part1408]; decide
  have sum1664 : rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 1664 = (-130 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 1536 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 1536)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 3120515) 1536 128
      _ = _ := by rw [sum1536, part1536]; decide
  have sum1766 : rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 1766 = (0 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 3120515) 1664 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 3120515) (i + 1664)) 102 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 3120515) 1664 102
      _ = _ := by rw [sum1664, part1664]; decide
  rw [sum1766]
  decide +kernel

theorem step28_2 :
    table28 1560257 = groupedStep chi28 28 table28 1560257 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 1560257
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 1560257 = 1249 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 1560257) 128 = (927 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1560257) (i + 128)) 128 = (-183 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1560257) (i + 256)) 128 = (102 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1560257) (i + 384)) 128 = (75 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1560257) (i + 512)) 128 = (111 : ℤ) := by
    decide +kernel
  have part640 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1560257) (i + 640)) 128 = (-4 : ℤ) := by
    decide +kernel
  have part768 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1560257) (i + 768)) 128 = (106 : ℤ) := by
    decide +kernel
  have part896 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1560257) (i + 896)) 128 = (103 : ℤ) := by
    decide +kernel
  have part1024 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1560257) (i + 1024)) 128 = (1 : ℤ) := by
    decide +kernel
  have part1152 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1560257) (i + 1152)) 97 = (16 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 1560257) 256 = (744 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 1560257) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1560257) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 1560257) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contribution chi28 charPrefix28 28 table28 1560257) 384 = (846 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 1560257) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1560257) (i + 256)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 1560257) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contribution chi28 charPrefix28 28 table28 1560257) 512 = (921 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 1560257) 384 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1560257) (i + 384)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 1560257) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum640 : rangeTotal (contribution chi28 charPrefix28 28 table28 1560257) 640 = (1032 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 1560257) 512 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1560257) (i + 512)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 1560257) 512 128
      _ = _ := by rw [sum512, part512]; decide
  have sum768 : rangeTotal (contribution chi28 charPrefix28 28 table28 1560257) 768 = (1028 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 1560257) 640 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1560257) (i + 640)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 1560257) 640 128
      _ = _ := by rw [sum640, part640]; decide
  have sum896 : rangeTotal (contribution chi28 charPrefix28 28 table28 1560257) 896 = (1134 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 1560257) 768 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1560257) (i + 768)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 1560257) 768 128
      _ = _ := by rw [sum768, part768]; decide
  have sum1024 : rangeTotal (contribution chi28 charPrefix28 28 table28 1560257) 1024 = (1237 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 1560257) 896 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1560257) (i + 896)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 1560257) 896 128
      _ = _ := by rw [sum896, part896]; decide
  have sum1152 : rangeTotal (contribution chi28 charPrefix28 28 table28 1560257) 1152 = (1238 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 1560257) 1024 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1560257) (i + 1024)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 1560257) 1024 128
      _ = _ := by rw [sum1024, part1024]; decide
  have sum1249 : rangeTotal (contribution chi28 charPrefix28 28 table28 1560257) 1249 = (1254 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 1560257) 1152 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1560257) (i + 1152)) 97 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 1560257) 1152 97
      _ = _ := by rw [sum1152, part1152]; decide
  rw [sum1249]
  decide +kernel

theorem step28_3 :
    table28 1040171 = groupedStep chi28 28 table28 1040171 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 1040171
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 1040171 = 1019 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 1040171) 128 = (793 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1040171) (i + 128)) 128 = (5 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1040171) (i + 256)) 128 = (149 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1040171) (i + 384)) 128 = (-41 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1040171) (i + 512)) 128 = (126 : ℤ) := by
    decide +kernel
  have part640 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1040171) (i + 640)) 128 = (-26 : ℤ) := by
    decide +kernel
  have part768 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1040171) (i + 768)) 128 = (102 : ℤ) := by
    decide +kernel
  have part896 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1040171) (i + 896)) 123 = (28 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 1040171) 256 = (798 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 1040171) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1040171) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 1040171) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contribution chi28 charPrefix28 28 table28 1040171) 384 = (947 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 1040171) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1040171) (i + 256)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 1040171) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contribution chi28 charPrefix28 28 table28 1040171) 512 = (906 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 1040171) 384 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1040171) (i + 384)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 1040171) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum640 : rangeTotal (contribution chi28 charPrefix28 28 table28 1040171) 640 = (1032 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 1040171) 512 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1040171) (i + 512)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 1040171) 512 128
      _ = _ := by rw [sum512, part512]; decide
  have sum768 : rangeTotal (contribution chi28 charPrefix28 28 table28 1040171) 768 = (1006 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 1040171) 640 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1040171) (i + 640)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 1040171) 640 128
      _ = _ := by rw [sum640, part640]; decide
  have sum896 : rangeTotal (contribution chi28 charPrefix28 28 table28 1040171) 896 = (1108 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 1040171) 768 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1040171) (i + 768)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 1040171) 768 128
      _ = _ := by rw [sum768, part768]; decide
  have sum1019 : rangeTotal (contribution chi28 charPrefix28 28 table28 1040171) 1019 = (1136 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 1040171) 896 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 1040171) (i + 896)) 123 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 1040171) 896 123
      _ = _ := by rw [sum896, part896]; decide
  rw [sum1019]
  decide +kernel

theorem step28_4 :
    table28 780128 = groupedStep chi28 28 table28 780128 := by
  apply groupedStep_eq_of_fast chi28 charPrefix28 table28 780128
    (by decide) charPrefix28_eq
  have hs : Nat.sqrt 780128 = 883 := by decide +kernel
  rw [hs]
  have part0 : rangeTotal (contribution chi28 charPrefix28 28 table28 780128) 128 = (352 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 780128) (i + 128)) 128 = (-39 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 780128) (i + 256)) 128 = (87 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 780128) (i + 384)) 128 = (-19 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 780128) (i + 512)) 128 = (114 : ℤ) := by
    decide +kernel
  have part640 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 780128) (i + 640)) 128 = (-66 : ℤ) := by
    decide +kernel
  have part768 : rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 780128) (i + 768)) 115 = (84 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contribution chi28 charPrefix28 28 table28 780128) 256 = (313 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 780128) 128 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 780128) (i + 128)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 780128) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contribution chi28 charPrefix28 28 table28 780128) 384 = (400 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 780128) 256 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 780128) (i + 256)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 780128) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contribution chi28 charPrefix28 28 table28 780128) 512 = (381 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 780128) 384 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 780128) (i + 384)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 780128) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum640 : rangeTotal (contribution chi28 charPrefix28 28 table28 780128) 640 = (495 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 780128) 512 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 780128) (i + 512)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 780128) 512 128
      _ = _ := by rw [sum512, part512]; decide
  have sum768 : rangeTotal (contribution chi28 charPrefix28 28 table28 780128) 768 = (429 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 780128) 640 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 780128) (i + 640)) 128 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 780128) 640 128
      _ = _ := by rw [sum640, part640]; decide
  have sum883 : rangeTotal (contribution chi28 charPrefix28 28 table28 780128) 883 = (513 : ℤ) := by
    calc
      _ = rangeTotal (contribution chi28 charPrefix28 28 table28 780128) 768 +
          rangeTotal (fun i => (contribution chi28 charPrefix28 28 table28 780128) (i + 768)) 115 :=
        rangeTotal_add (contribution chi28 charPrefix28 28 table28 780128) 768 115
      _ = _ := by rw [sum768, part768]; decide
  rw [sum883]
  decide +kernel

end SunSum
