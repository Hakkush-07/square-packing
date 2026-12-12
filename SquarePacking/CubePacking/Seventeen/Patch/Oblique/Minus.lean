module

public import SquarePacking.CubePacking.Seventeen.Patch.Oblique.Extra

/-! # Coefficients and bisections for the oblique estimate

Regenerate with verification/seventeen_oblique.py.
-/

public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Oblique

set_option maxRecDepth 10000

private def lower : Table :=
  ![![![13,16,6], ![294,176,116], ![1510,396,256],
     ![3804,288,168], ![5553,136,246], ![4810,320,700],
     ![2312,332,732], ![492,80,280], ![12,-16,24]],
   ![![102,364,124], ![1356,2664,1224], ![5820,7144,3784],
     ![12696,9712,6832], ![15582,7484,10124], ![10020,2840,11960],
     ![1848,-672,8928], ![-1272,-1360,3440], ![-552,-464,496]],
   ![![244,1028,368], ![2432,6528,2568], ![8880,15368,6128],
     ![16352,16304,8384], ![15044,4948,12208], ![2800,-6800,18280],
     ![-7304,-9264,17136], ![-6384,-5120,8080], ![-1664,-1168,1472]],
   ![![84,528,88], ![952,2128,-512], ![3320,-1152,-7312],
     ![4912,-18816,-24096], ![1124,-41072,-36232], ![-6840,-44080,-27360],
     ![-10304,-26784,-9184], ![-6224,-9120,-320], ![-1424,-1408,352]],
   ![![132,264,264], ![1416,1504,1504], ![6120,2944,2944],
     ![14736,2912,2912], ![21972,4104,4104], ![20760,8320,8320],
     ![12048,9488,9488], ![3888,5120,5120], ![528,1056,1056]]]

set_option maxHeartbeats 12000000 in
-- Expand the 135 Bernstein basis functions and check the polynomial identity.
private theorem lower_eq (x y z : ℝ) : eval lower x y z = extra (-1) (-1) x y z := by
  norm_num [eval, Fin.sum_univ_succ, basis, lower, extra, cosine, sine, denom]
  ring

private def upper : Table :=
  ![![![-87,-184,-194], ![-506,-1424,-1484], ![-1290,-5204,-5344],
     ![-1796,-10912,-11032], ![-1347,-13664,-13554], ![-390,-10080,-9700],
     ![112,-4068,-3668], ![92,-720,-520], ![12,-16,24]],
   ![![-298,-436,-676], ![-1444,-2936,-5176], ![-2580,-9656,-18616],
     ![-904,-17488,-37968], ![3982,-15716,-45076], ![7220,-2760,-29640],
     ![5448,6528,-8672], ![1928,5040,240], ![248,1136,496]],
   ![![-156,228,-432], ![432,2528,-3832], ![6080,9768,-16272],
     ![20352,24304,-36416], ![35444,45748,-42992], ![36000,59600,-23320],
     ![21096,47536,-464], ![6416,20480,4880], ![736,3632,1472]],
   ![![84,528,88], ![1752,3728,-512], ![8920,10048,-7312],
     ![22512,16384,-24096], ![33124,22928,-36232], ![29160,27920,-27360],
     ![14496,22816,-9184], ![3376,10080,-320], ![176,1792,352]],
   ![![132,264,264], ![1416,1504,1504], ![6120,2944,2944],
     ![14736,2912,2912], ![21972,4104,4104], ![20760,8320,8320],
     ![12048,9488,9488], ![3888,5120,5120], ![528,1056,1056]]]

set_option maxHeartbeats 12000000 in
-- Expand the 135 Bernstein basis functions and check the polynomial identity.
private theorem upper_eq (x y z : ℝ) : eval upper x y z = extra (-1) 1 x y z := by
  norm_num [eval, Fin.sum_univ_succ, basis, upper, extra, cosine, sine, denom]
  ring

private def subdivision : Tree :=
  (.split .x (.split .y (.split .z (.leaf 1 0) (.leaf 1 0)) (.split .z (.split .x
  (.split .y (.leaf 628951 96049) (.split .z (.split .y (.leaf 183587 151913) (.leaf
  1279 2721)) (.split .x (.split .y (.leaf 31134751 3083909) (.split .z (.leaf 32971
  27509) (.leaf 146651 75109))) (.split .y (.leaf 119337039 61745461) (.leaf 31193
  28807))))) (.split .y (.leaf 101293 33707) (.leaf 3881 8719))) (.split .z (.split .z
  (.split .x (.split .y (.leaf 1 0) (.leaf 1909 491)) (.leaf 347 91)) (.leaf 8249 331))
  (.leaf 1 0)))) (.split .y (.split .z (.leaf 1 0) (.split .x (.split .y (.leaf 1 0)
  (.split .z (.leaf 1 0) (.split .x (.split .y (.leaf 1 0) (.split .z (.leaf 1 0)
  (.leaf 1 0))) (.split .y (.leaf 1 0) (.split .z (.leaf 1 0) (.split .x (.split .y
  (.split .x (.leaf 1 0) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0))))))) (.leaf 1 0)))
  (.split .z (.leaf 17 31) (.split .x (.split .y (.split .z (.leaf 52699 2201) (.split
  .x (.leaf 1 0) (.leaf 1 0))) (.leaf 127 17)) (.leaf 1 0)))))

set_option maxHeartbeats 12000000 in
-- Check all coefficient inequalities by kernel reduction.
private theorem checked : Safe lower upper :=
  subdivision.sound (by decide +kernel)

theorem minus (x y z : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ extra (-1) (-1) x y z ∨ 0 ≤ extra (-1) 1 x y z := by
  simpa only [lower_eq, upper_eq] using checked x hx y hy z hz

end SquarePacking.CubePacking.Seventeen.Patch.Oblique
