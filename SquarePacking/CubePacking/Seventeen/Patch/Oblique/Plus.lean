module

public import SquarePacking.CubePacking.Seventeen.Patch.Oblique.Extra

/-! # Coefficients and bisections for the oblique estimate

Regenerate with verification/seventeen_oblique.py.
-/

public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Oblique

set_option maxRecDepth 10000

private def lower : Table :=
  ![![![3,-4,6], ![214,16,116], ![1230,-164,256],
     ![3244,-832,168], ![4863,-1244,246], ![4290,-720,700],
     ![2092,-108,732], ![452,0,280], ![12,-16,24]],
   ![![62,284,124], ![1076,2104,1304], ![4980,5464,4344],
     ![11336,6992,8592], ![14422,5164,13324], ![9740,2280,15560],
     ![2208,48,11408], ![-952,-720,4400], ![-472,-304,656]],
   ![![184,908,368], ![2072,5808,2808], ![8040,13688,7808],
     ![15632,14864,13664], ![15704,6268,21808], ![5080,-2240,29080],
     ![-4904,-4464,24576], ![-5184,-2720,10960], ![-1424,-688,1952]],
   ![![44,448,88], ![792,1808,-192], ![3320,-1152,-5072],
     ![6192,-16256,-17056], ![4764,-33792,-23432], ![-1720,-33840,-12960],
     ![-6224,-18624,736], ![-4464,-5600,3520], ![-1104,-768,992]],
   ![![132,264,264], ![1496,1664,1664], ![6680,4064,4064],
     ![16496,6432,6432], ![25172,10504,10504], ![24360,15520,15520],
     ![14528,14448,14448], ![4848,7040,7040], ![688,1376,1376]]]

set_option maxHeartbeats 12000000 in
-- Expand the 135 Bernstein basis functions and check the polynomial identity.
private theorem lower_eq (x y z : ℝ) : eval lower x y z = extra 1 (-1) x y z := by
  norm_num [eval, Fin.sum_univ_succ, basis, lower, extra, cosine, sine, denom]
  ring

private def upper : Table :=
  ![![![-97,-204,-194], ![-586,-1584,-1484], ![-1570,-5764,-5344],
     ![-2356,-12032,-11032], ![-2037,-15044,-13554], ![-910,-11120,-9700],
     ![-108,-4508,-3668], ![52,-800,-520], ![12,-16,24]],
   ![![-338,-516,-676], ![-1724,-3496,-5096], ![-3420,-11336,-18056],
     ![-2264,-20208,-36208], ![2822,-18036,-41876], ![6940,-3320,-26040],
     ![5808,7248,-6192], ![2248,5680,1200], ![328,1296,656]],
   ![![-216,108,-432], ![72,1808,-3592], ![5240,8088,-14592],
     ![19632,22864,-31136], ![36104,47068,-33392], ![38280,64160,-12520],
     ![23496,52336,6976], ![7616,22880,7760], ![976,4112,1952]],
   ![![44,448,88], ![1592,3408,-192], ![8920,10048,-5072],
     ![23792,18944,-17056], ![36764,30208,-23432], ![34280,38160,-12960],
     ![18576,30976,736], ![5136,13600,3520], ![496,2432,992]],
   ![![132,264,264], ![1496,1664,1664], ![6680,4064,4064],
     ![16496,6432,6432], ![25172,10504,10504], ![24360,15520,15520],
     ![14528,14448,14448], ![4848,7040,7040], ![688,1376,1376]]]

set_option maxHeartbeats 12000000 in
-- Expand the 135 Bernstein basis functions and check the polynomial identity.
private theorem upper_eq (x y z : ℝ) : eval upper x y z = extra 1 1 x y z := by
  norm_num [eval, Fin.sum_univ_succ, basis, upper, extra, cosine, sine, denom]
  ring

private def subdivision : Tree :=
  (.split .x (.split .y (.split .z (.leaf 1 0) (.leaf 1 0)) (.split .z (.split .x
  (.split .y (.leaf 2133353 41647) (.split .z (.split .y (.leaf 664831 341669) (.leaf
  5197 6803)) (.split .x (.split .y (.leaf 1 0) (.split .z (.leaf 40043 20437) (.leaf
  177019 44741))) (.leaf 207361 113639)))) (.split .y (.leaf 1272351 172649) (.leaf
  1567 2083))) (.split .y (.leaf 1 0) (.leaf 623 37)))) (.split .y (.leaf 1 0) (.split
  .z (.leaf 25 23) (.leaf 1 0))))

set_option maxHeartbeats 12000000 in
-- Check all coefficient inequalities by kernel reduction.
private theorem checked : Safe lower upper :=
  subdivision.sound (by decide +kernel)

theorem plus (x y z : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ extra 1 (-1) x y z ∨ 0 ≤ extra 1 1 x y z := by
  simpa only [lower_eq, upper_eq] using checked x hx y hy z hz

end SquarePacking.CubePacking.Seventeen.Patch.Oblique
