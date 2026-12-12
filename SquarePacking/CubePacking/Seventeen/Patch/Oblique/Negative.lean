module

public import SquarePacking.CubePacking.Seventeen.Patch.Oblique.Forms

/-! # Coefficients and bisections for the oblique estimate

Regenerate with verification/seventeen_oblique.py.
-/

public section
namespace SquarePacking.CubePacking.Seventeen.Patch.Oblique

set_option maxRecDepth 10000

private def lower : Table :=
  ![![![0,0,0], ![102,80,36], ![634,400,92],
     ![1720,960,80], ![2580,1440,120], ![2230,1360,260],
     ![1042,720,236], ![204,160,72], ![0,0,0]],
   ![![-62,-44,36], ![-8,128,432], ![1404,1736,1624],
     ![5432,6384,3824], ![9858,12916,6756], ![10000,15600,8160],
     ![5680,11024,5888], ![1616,4160,2208], ![160,640,320]],
   ![![-186,-132,108], ![-636,-344,832], ![408,1072,2584],
     ![5976,8432,6032], ![14094,22668,12108], ![16620,32440,16720],
     ![10788,26024,13520], ![3624,11024,5696], ![480,1920,960]],
   ![![-168,-176,-16], ![-776,-1264,-480], ![-872,-3888,-2880],
     ![2048,-4864,-6464], ![7592,1584,-5456], ![10200,11600,1120],
     ![7016,13360,5024], ![2416,6688,3136], ![320,1280,640]],
   ![![36,72,72], ![448,400,400], ![2216,960,960],
     ![6064,2208,2208], ![10116,5352,5352], ![10480,8560,8560],
     ![6544,7632,7632], ![2240,3488,3488], ![320,640,640]]]

set_option maxHeartbeats 12000000 in
-- Expand the 135 Bernstein basis functions and check the polynomial identity.
private theorem lower_eq (x y z : ℝ) : eval lower x y z = forward false (-1) x y z := by
  norm_num [eval, Fin.sum_univ_succ, basis, lower, forward, cosine, sine, denom]
  ring

private def upper : Table :=
  ![![![0,0,0], ![22,-80,-124], ![74,-720,-1028],
     ![-40,-2560,-3440], ![-620,-4960,-6280], ![-1370,-5840,-6940],
     ![-1438,-4240,-4724], ![-756,-1760,-1848], ![-160,-320,-320]],
   ![![18,116,36], ![312,768,-208], ![1404,1736,-2856],
     ![2872,1264,-10256], ![2578,-1644,-18844], ![-240,-4880,-20640],
     ![-2480,-5296,-13952], ![-1904,-2880,-5472], ![-480,-640,-960]],
   ![![54,348,108], ![964,2856,192], ![4888,10032,-1896],
     ![12376,21232,-8048], ![17854,30188,-13492], ![14700,28600,-12080],
     ![6148,16744,-6320], ![744,5264,-1984], ![-160,640,-320]],
   ![![-8,144,-16], ![504,1296,-480], ![3608,5072,-2880],
     ![11008,13056,-6464], ![18632,23664,-5456], ![18520,28240,1120],
     ![10536,20400,5024], ![3056,7968,3136], ![320,1280,640]],
   ![![36,72,72], ![448,400,400], ![2216,960,960],
     ![6064,2208,2208], ![10116,5352,5352], ![10480,8560,8560],
     ![6544,7632,7632], ![2240,3488,3488], ![320,640,640]]]

set_option maxHeartbeats 12000000 in
-- Expand the 135 Bernstein basis functions and check the polynomial identity.
private theorem upper_eq (x y z : ℝ) : eval upper x y z = forward false 1 x y z := by
  norm_num [eval, Fin.sum_univ_succ, basis, upper, forward, cosine, sine, denom]
  ring

private def subdivision : Tree :=
  (.split .x (.split .y (.split .y (.split .z (.split .x (.split .y (.split .x (.split
  .y (.split .z (.leaf 55 197) (.split .z (.leaf 1691 2089) (.leaf 1559 1213))) (.leaf
  13422739 3286373)) (.leaf 41 159)) (.leaf 1193327 93673)) (.leaf 177 743)) (.split .z
  (.split .x (.split .y (.split .x (.split .z (.leaf 527 229) (.leaf 8675 1153)) (.leaf
  27 13)) (.leaf 1 0)) (.leaf 361 191)) (.leaf 1 0))) (.leaf 1 0)) (.leaf 1 0)) (.split
  .y (.split .z (.leaf 5 19) (.split .y (.leaf 49 23) (.leaf 1 0))) (.leaf 1 0)))

set_option maxHeartbeats 12000000 in
-- Check all coefficient inequalities by kernel reduction.
private theorem checked : Safe lower upper :=
  subdivision.sound (by decide +kernel)

theorem negative (x y z : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ forward false (-1) x y z ∨ 0 ≤ forward false 1 x y z := by
  simpa only [lower_eq, upper_eq] using checked x hx y hy z hz

end SquarePacking.CubePacking.Seventeen.Patch.Oblique
