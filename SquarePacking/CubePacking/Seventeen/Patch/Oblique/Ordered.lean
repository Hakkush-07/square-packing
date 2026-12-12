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
   ![![0,0,0], ![174,12,188], ![898,-556,676],
     ![1938,-2364,1156], ![1990,-3700,1580], ![392,-2656,1744],
     ![-1200,-816,1120], ![-1136,-64,288], ![-320,0,0]],
   ![![0,0,0], ![174,84,348], ![818,-212,1636],
     ![1414,-1260,4020], ![410,-1140,6780], ![-2244,1560,8160],
     ![-3748,3704,6608], ![-2504,2608,3136], ![-640,640,640]],
   ![![0,0,0], ![58,100,276], ![246,380,1612],
     ![316,1096,4616], ![-400,2640,7920], ![-1928,4240,8640],
     ![-2856,3920,5856], ![-2096,1504,1856], ![-640,0,0]],
   ![![0,0,0], ![0,36,80], ![0,252,560],
     ![0,792,1672], ![0,1440,2760], ![0,1584,2640],
     ![0,1008,1360], ![0,288,288], ![0,0,0]]]

set_option maxHeartbeats 12000000 in
-- Expand the 135 Bernstein basis functions and check the polynomial identity.
private theorem lower_eq (x y z : ℝ) : eval lower x y z = backward (-1) x y z := by
  norm_num [eval, Fin.sum_univ_succ, basis, lower, backward, cosine, sine, denom]
  ring

private def upper : Table :=
  ![![![0,0,0], ![58,-8,36], ![326,-216,92],
     ![840,-800,80], ![1260,-1200,120], ![1130,-840,260],
     ![558,-248,236], ![116,-16,72], ![0,0,0]],
   ![![0,0,0], ![174,12,188], ![1058,-236,676],
     ![2898,-444,1156], ![4550,1420,1580], ![4232,5024,1744],
     ![2160,5904,1120], ![464,3136,288], ![0,640,0]],
   ![![0,0,0], ![174,84,348], ![1138,428,1316],
     ![3334,2580,2100], ![5690,9420,1980], ![6076,18200,1760],
     ![4092,19384,2128], ![1656,10928,1856], ![320,2560,640]],
   ![![0,0,0], ![58,100,276], ![406,700,972],
     ![1276,3016,776], ![2320,8080,-1680], ![2552,13200,-4160],
     ![1624,12880,-3104], ![464,6624,-704], ![0,1280,0]],
   ![![0,0,0], ![0,36,80], ![0,252,240],
     ![0,792,-248], ![0,1440,-2040], ![0,1584,-3760],
     ![0,1008,-3120], ![0,288,-992], ![0,0,0]]]

set_option maxHeartbeats 12000000 in
-- Expand the 135 Bernstein basis functions and check the polynomial identity.
private theorem upper_eq (x y z : ℝ) : eval upper x y z = backward 1 x y z := by
  norm_num [eval, Fin.sum_univ_succ, basis, upper, backward, cosine, sine, denom]
  ring

private def subdivision : Tree :=
  (.split .x (.split .z (.leaf 0 1) (.split .x (.split .y (.split .z (.split .y (.leaf
  1 0) (.split .z (.leaf 1 0) (.leaf 1 0))) (.leaf 1 0)) (.split .z (.leaf 2 1) (.leaf
  6 1))) (.leaf 11 1))) (.split .y (.leaf 87 73) (.split .z (.split .x (.leaf 3 25)
  (.split .x (.leaf 7 113) (.split .y (.split .z (.leaf 203 757) (.leaf 500359039
  59013761)) (.split .z (.split .z (.leaf 0 1) (.leaf 2 7)) (.split .y (.leaf
  39969958423 23220943337) (.split .z (.leaf 2 3) (.split .z (.leaf 6 5) (.leaf 14
  9)))))))) (.split .x (.leaf 71 13) (.split .y (.leaf 1 0) (.split .z (.split .z
  (.leaf 2 1) (.leaf 10 3)) (.leaf 6 1)))))))

set_option maxHeartbeats 12000000 in
-- Check all coefficient inequalities by kernel reduction.
private theorem checked : Safe lower upper :=
  subdivision.sound (by decide +kernel)

theorem ordered (x y z : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ backward (-1) x y z ∨ 0 ≤ backward 1 x y z := by
  simpa only [lower_eq, upper_eq] using checked x hx y hy z hz

end SquarePacking.CubePacking.Seventeen.Patch.Oblique
