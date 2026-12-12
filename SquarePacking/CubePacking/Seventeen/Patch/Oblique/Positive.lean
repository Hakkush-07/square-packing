module

public import SquarePacking.CubePacking.Seventeen.Patch.Oblique.Forms

/-! # Coefficients and bisections for the oblique estimate

Regenerate with verification/seventeen_oblique.py.
-/

public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Oblique

set_option maxRecDepth 10000

private def lower : Table :=
  ![![![0,0,0], ![58,-8,36], ![326,-216,92],
     ![840,-800,80], ![1260,-1200,120], ![1130,-840,260],
     ![558,-248,236], ![116,-16,72], ![0,0,0]],
   ![![18,116,36], ![296,736,432], ![1292,1512,1624],
     ![2872,1264,3824], ![3698,596,6756], ![2560,720,8160],
     ![544,752,5888], ![-336,256,2208], ![-160,0,320]],
   ![![54,348,108], ![540,2008,832], ![1920,4096,2584],
     ![3576,3632,6032], ![3534,1548,12108], ![900,1000,16720],
     ![-1716,1016,13520], ![-1704,368,5696], ![-480,0,960]],
   ![![-8,144,-16], ![8,304,-480], ![136,-1872,-2880],
     ![448,-8064,-6464], ![552,-12496,-5456], ![-280,-9360,1120],
     ![-1320,-3312,5024], ![-1136,-416,3136], ![-320,0,640]],
   ![![36,72,72], ![448,400,400], ![2216,960,960],
     ![6064,2208,2208], ![10116,5352,5352], ![10480,8560,8560],
     ![6544,7632,7632], ![2240,3488,3488], ![320,640,640]]]

set_option maxHeartbeats 12000000 in
-- Expand the 135 Bernstein basis functions and check the polynomial identity.
private theorem lower_eq (x y z : ℝ) : eval lower x y z = forward true (-1) x y z := by
  norm_num [eval, Fin.sum_univ_succ, basis, lower, forward, cosine, sine, denom]
  ring

private def upper : Table :=
  ![![![-40,-80,-80], ![-262,-648,-604], ![-794,-2456,-2148],
     ![-1400,-5280,-4400], ![-1500,-6720,-5400], ![-950,-5000,-3900],
     ![-322,-2008,-1524], ![-44,-336,-248], ![0,0,0]],
   ![![-142,-204,-284], ![-824,-1504,-2128], ![-2068,-5208,-7336],
     ![-2568,-9616,-14096], ![-942,-8684,-15324], ![1440,-1520,-8480],
     ![1984,3632,-1152], ![944,2816,928], ![160,640,320]],
   ![![-106,28,-212], ![-260,408,-1728], ![800,1856,-6376],
     ![5176,6832,-11888], ![11694,17868,-9972], ![14180,27560,80],
     ![9644,23736,6480], ![3416,10608,4416], ![480,1920,960]],
   ![![-8,144,-16], ![328,944,-480], ![2376,2608,-2880],
     ![7488,6016,-6464], ![13352,13104,-5456], ![14120,19440,1120],
     ![8600,16528,5024], ![2704,7264,3136], ![320,1280,640]],
   ![![36,72,72], ![448,400,400], ![2216,960,960],
     ![6064,2208,2208], ![10116,5352,5352], ![10480,8560,8560],
     ![6544,7632,7632], ![2240,3488,3488], ![320,640,640]]]

set_option maxHeartbeats 12000000 in
-- Expand the 135 Bernstein basis functions and check the polynomial identity.
private theorem upper_eq (x y z : ℝ) : eval upper x y z = forward true 1 x y z := by
  norm_num [eval, Fin.sum_univ_succ, basis, upper, forward, cosine, sine, denom]
  ring

private def subdivision : Tree :=
  (.split .x (.split .y (.split .z (.leaf 1 0) (.split .x (.split .z (.split .y (.leaf
  1 0) (.split .z (.leaf 1 0) (.leaf 1 0))) (.leaf 1 0)) (.leaf 1 0))) (.split .z
  (.split .x (.split .y (.leaf 1 0) (.split .x (.split .z (.split .y (.leaf 5056201
  973592) (.split .x (.split .y (.leaf 168823457 48889168) (.split .z (.leaf 1 1)
  (.split .z (.leaf 79 47) (.leaf 343 151)))) (.leaf 2041 2039))) (.split .y (.leaf 1
  0) (.split .z (.split .y (.leaf 165541067 25598602) (.leaf 23 7)) (.leaf 103 7))))
  (.leaf 253 251))) (.split .y (.leaf 183541 18759) (.leaf 31 29))) (.split .z (.leaf 1
  0) (.leaf 1 0)))) (.split .y (.leaf 1 0) (.leaf 2 1)))

set_option maxHeartbeats 12000000 in
-- Check all coefficient inequalities by kernel reduction.
private theorem checked : Safe lower upper :=
  subdivision.sound (by decide +kernel)

theorem positive (x y z : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ forward true (-1) x y z ∨ 0 ≤ forward true 1 x y z := by
  simpa only [lower_eq, upper_eq] using checked x hx y hy z hz

end SquarePacking.CubePacking.Seventeen.Patch.Oblique
