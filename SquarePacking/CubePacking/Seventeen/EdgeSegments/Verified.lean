module

public import SquarePacking.CubePacking.Seventeen.EdgeSegments.Test

/-! # Kernel checks for the short segments

Regenerate with verification/seventeen_segments.py.
-/

public section
namespace SquarePacking.CubePacking.Seventeen.EdgeSegments
open Transverse

set_option maxRecDepth 10000

private def tree0 : Tree :=
  (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 (.leaf ⟨0, 4, 8, 3, 0⟩) (.leaf ⟨0, 3,
  4, 7, 0⟩)) (.split 1 (.leaf ⟨1, 4, 16, 0, 0⟩) (.split 2 (.leaf ⟨0, 10, 5, 4, 0⟩) (.leaf
  ⟨100320, 411840, 1221715, 484224, 0⟩)))) (.split 0 (.split 1 (.leaf ⟨3, 48, 195, 17, 0⟩)
  (.split 2 (.split 0 (.leaf ⟨0, 15, 33, 35, 0⟩) (.leaf ⟨0, 4, 11, 6, 0⟩)) (.split 0
  (.split 1 (.leaf ⟨95, 1615, 5490, 2052, 0⟩) (.leaf ⟨4, 16, 45, 30, 0⟩)) (.leaf ⟨1, 4,
  16, 5, 0⟩)))) (.split 1 (.leaf ⟨2, 1, 10, 0, 0⟩) (.split 2 (.split 0 (.leaf ⟨80, 960,
  2925, 988, 0⟩) (.leaf ⟨2, 3, 19, 0, 0⟩)) (.leaf ⟨0, 5, 24, 0, 0⟩))))) (.split 2 (.split
  0 (.leaf ⟨0, 5, 0, 16, 0⟩) (.split 1 (.split 2 (.leaf ⟨0, 1, 0, 1, 0⟩) (.split 0 (.leaf
  ⟨4, 6, 15, 20, 0⟩) (.split 1 (.leaf ⟨12, 10, 44, 33, 0⟩) (.leaf ⟨15, 15, 50, 54, 0⟩))))
  (.leaf ⟨9, 6, 0, 55, 0⟩))) (.split 0 (.split 1 (.split 2 (.split 0 (.leaf ⟨0, 5, 0, 22,
  0⟩) (.leaf ⟨323, 4199, 8568, 10108, 0⟩)) (.leaf ⟨10396821, 24005668, 70515599, 56649923,
  0⟩)) (.leaf ⟨8, 12, 24, 45, 0⟩)) (.split 1 (.split 2 (.split 0 (.split 1 (.split 2
  (.split 0 (.leaf ⟨3, 9, 24, 20, 0⟩) (.split 1 (.leaf ⟨4, 8, 27, 16, 0⟩) (.leaf ⟨128,
  176, 608, 475, 0⟩))) (.split 0 (.leaf ⟨4, 8, 27, 18, 0⟩) (.leaf ⟨24, 36, 140, 75, 0⟩)))
  (.leaf ⟨8, 12, 36, 35, 0⟩)) (.split 1 (.split 2 (.split 0 (.split 1 (.leaf ⟨2, 3, 12, 5,
  0⟩) (.leaf ⟨1368, 1539, 6137, 3978, 0⟩)) (.leaf ⟨1235, 1482, 6435, 2926, 0⟩)) (.leaf ⟨6,
  9, 40, 15, 0⟩)) (.split 2 (.split 0 (.leaf ⟨135, 150, 551, 456, 0⟩) (.leaf ⟨1428, 1190,
  5423, 3850, 0⟩)) (.leaf ⟨6, 6, 27, 16, 0⟩)))) (.leaf ⟨2, 3, 13, 5, 0⟩)) (.leaf ⟨12, 8,
  35, 40, 0⟩))))) (.split 1 (.split 2 (.leaf ⟨9, 3, 44, 0, 0⟩) (.split 0 (.leaf ⟨3, 1, 12,
  0, 0⟩) (.leaf ⟨1, 1, 4, 0, 0⟩))) (.split 2 (.split 0 (.split 1 (.split 2 (.leaf ⟨0, 5,
  1, 0, 0⟩) (.split 0 (.split 1 (.leaf ⟨5, 5, 24, 10, 0⟩) (.leaf ⟨1520, 1140, 5453, 3780,
  0⟩)) (.leaf ⟨3, 2, 12, 5, 0⟩))) (.leaf ⟨126, 108, 351, 377, 0⟩)) (.leaf ⟨5, 5, 20, 8,
  0⟩)) (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 (.leaf ⟨12, 8, 75, 0, 0⟩) (.leaf
  ⟨70, 35, 252, 135, 0⟩)) (.leaf ⟨40, 20, 168, 45, 0⟩)) (.leaf ⟨3, 0, 14, 0, 0⟩)) (.leaf
  ⟨15, 5, 48, 30, 0⟩)) (.split 1 (.leaf ⟨4, 1, 18, 0, 0⟩) (.leaf ⟨66, 33, 242, 81,
  0⟩))))))

set_option maxHeartbeats 12000000 in
-- Check every integer coefficient on each cell in this branch.
theorem checked0 : ∃ t, check ⟨1, false, true⟩ t root :=
  ⟨tree0, by decide +kernel⟩

private def tree1 : Tree :=
  (.split 0 (.split 1 (.split 2 (.leaf ⟨8, 12, 40, 5, 0⟩) (.leaf ⟨6, 4, 25, 0, 0⟩)) (.leaf
  ⟨48, 12, 100, 165, 0⟩)) (.split 1 (.split 2 (.split 0 (.leaf ⟨8, 12, 35, 0, 0⟩) (.leaf
  ⟨1, 4, 5, 0, 0⟩)) (.split 0 (.split 1 (.split 2 (.leaf ⟨1215, 1170, 4028, 0, 0⟩) (.leaf
  ⟨6, 4, 15, 0, 0⟩)) (.leaf ⟨5, 0, 121, 0, 0⟩)) (.split 1 (.split 2 (.split 0 (.split 1
  (.leaf ⟨2, 2, 5, 0, 0⟩) (.leaf ⟨4, 16, 25, 0, 0⟩)) (.leaf ⟨2, 8, 5, 0, 0⟩)) (.leaf ⟨2,
  3, 6, 0, 0⟩)) (.leaf ⟨1, 4, 8, 0, 0⟩)))) (.split 2 (.leaf ⟨5, 5, 20, 2, 0⟩) (.leaf ⟨5,
  5, 22, 0, 0⟩))))

set_option maxHeartbeats 12000000 in
-- Check every integer coefficient on each cell in this branch.
theorem checked1 : ∃ t, check ⟨1, false, false⟩ t root :=
  ⟨tree1, by decide +kernel⟩

private def tree2 : Tree :=
  (.split 0 (.split 1 (.split 2 (.leaf ⟨10, 5, 27, 0, 0⟩) (.leaf ⟨9, 6, 35, 0, 0⟩))
  (.split 2 (.leaf ⟨16, 4, 25, 0, 0⟩) (.leaf ⟨143, 66, 399, 0, 0⟩))) (.split 1 (.split 2
  (.leaf ⟨1, 1, 4, 0, 0⟩) (.leaf ⟨9, 15, 56, 0, 0⟩)) (.split 2 (.leaf ⟨3, 3, 8, 0, 0⟩)
  (.split 0 (.split 1 (.split 2 (.leaf ⟨5, 5, 16, 0, 0⟩) (.leaf ⟨1, 1, 4, 0, 0⟩)) (.split
  2 (.leaf ⟨3, 2, 5, 0, 0⟩) (.leaf ⟨2, 1, 4, 0, 0⟩))) (.split 1 (.split 2 (.leaf ⟨1, 2, 4,
  0, 0⟩) (.leaf ⟨5, 15, 28, 0, 0⟩)) (.split 2 (.leaf ⟨1, 1, 2, 0, 0⟩) (.leaf ⟨1, 1, 2, 0,
  0⟩)))))))

set_option maxHeartbeats 12000000 in
-- Check every integer coefficient on each cell in this branch.
theorem checked2 : ∃ t, check ⟨2, true, false⟩ t root :=
  ⟨tree2, by decide +kernel⟩

private def tree3 : Tree :=
  (.split 0 (.split 1 (.split 2 (.leaf ⟨4, 1, 0, 10, 0⟩) (.leaf ⟨91, 35, 0, 234, 0⟩))
  (.split 2 (.leaf ⟨1, 1, 0, 4, 0⟩) (.split 0 (.leaf ⟨5, 5, 0, 22, 0⟩) (.split 1 (.leaf
  ⟨4, 1, 0, 9, 0⟩) (.leaf ⟨3, 2, 0, 9, 0⟩))))) (.split 1 (.split 2 (.leaf ⟨4, 1, 0, 0, 0⟩)
  (.leaf ⟨1, 0, 0, 0, 0⟩)) (.split 2 (.split 0 (.leaf ⟨136, 119, 0, 375, 0⟩) (.leaf ⟨3, 3,
  0, 4, 0⟩)) (.split 0 (.split 1 (.leaf ⟨4, 1, 0, 5, 0⟩) (.split 2 (.split 0 (.leaf ⟨6, 4,
  0, 15, 0⟩) (.leaf ⟨12, 8, 0, 25, 0⟩)) (.leaf ⟨5, 0, 0, 4, 0⟩))) (.leaf ⟨8, 4, 0, 9,
  0⟩)))))

set_option maxHeartbeats 12000000 in
-- Check every integer coefficient on each cell in this branch.
theorem checked3 : ∃ t, check ⟨2, false, false⟩ t root :=
  ⟨tree3, by decide +kernel⟩

end SquarePacking.CubePacking.Seventeen.EdgeSegments
