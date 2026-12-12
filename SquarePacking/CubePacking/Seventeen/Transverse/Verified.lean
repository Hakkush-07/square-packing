module

public import SquarePacking.CubePacking.Seventeen.Transverse.Test

/-! # Separating combinations for the split-corner test

Regenerate with verification/seventeen_transverse.py.
-/

public section
namespace SquarePacking.CubePacking.Seventeen.Transverse

set_option maxRecDepth 10000

private def tree0 : Tree :=
  (.split 0 (.split 1 (.leaf ⟨3, 12, 5, 0, 0⟩) (.leaf ⟨3, 12, 0, 5, 0⟩)) (.split 1 (.split
  2 (.leaf ⟨86, 6, 43, 0, 0⟩) (.split 0 (.leaf ⟨3, 2, 2, 0, 0⟩) (.split 1 (.split 2
  (.split 0 (.leaf ⟨10, 5, 6, 0, 0⟩) (.split 1 (.leaf ⟨8, 12, 5, 0, 0⟩) (.leaf ⟨6, 9, 5,
  0, 0⟩))) (.leaf ⟨0, 5, 1, 0, 0⟩)) (.split 2 (.split 0 (.leaf ⟨5, 5, 4, 0, 0⟩) (.split 1
  (.leaf ⟨2945, 4085, 2738, 0, 0⟩) (.leaf ⟨5, 10, 6, 0, 0⟩))) (.leaf ⟨0, 4, 1, 0, 0⟩)))))
  (.split 2 (.split 0 (.split 1 (.leaf ⟨26350, 27200, 18207, 5040, 0⟩) (.leaf ⟨1, 4, 1, 1,
  0⟩)) (.split 1 (.leaf ⟨5, 10, 6, 0, 0⟩) (.split 2 (.split 0 (.split 1 (.leaf ⟨540, 1440,
  693, 220, 0⟩) (.leaf ⟨1, 4, 1, 1, 0⟩)) (.split 1 (.leaf ⟨10, 5, 6, 0, 0⟩) (.split 2
  (.split 0 (.leaf ⟨190, 0, 19, 70, 0⟩) (.split 1 (.leaf ⟨4, 0, 1, 0, 0⟩) (.split 2 (.leaf
  ⟨143, 127, 0, 0, 0⟩) (.leaf ⟨80597014068635320, 12571376342193182, 0, 13493857013841765,
  0⟩)))) (.leaf ⟨51890, 604250, 266903, 0, 0⟩)))) (.leaf ⟨65, 143, 80, 0, 0⟩)))) (.leaf
  ⟨1, 4, 2, 0, 0⟩))))

set_option maxHeartbeats 12000000 in
-- Check the separating combinations at every coefficient of the subdivision.
theorem checked0 : ∃ t : Tree, t.check ⟨true, true, true, 1, false, 0, false, false⟩ root :=
  ⟨tree0, by decide +kernel⟩

private def tree1 : Tree :=
  (.split 0 (.split 1 (.split 2 (.leaf ⟨20, 25, 3, 6, 0⟩) (.split 0 (.split 1 (.leaf ⟨1,
  1, 0, 0, 0⟩) (.leaf ⟨91, 143, 0, 18, 0⟩)) (.leaf ⟨0, 1, 0, 0, 0⟩))) (.split 2 (.leaf
  ⟨16, 14, 0, 5, 0⟩) (.leaf ⟨21, 119, 0, 20, 0⟩))) (.split 1 (.split 2 (.leaf ⟨2, 3, 1, 0,
  0⟩) (.leaf ⟨0, 1, 0, 0, 0⟩)) (.split 2 (.split 0 (.split 1 (.leaf ⟨68, 119, 0, 33, 0⟩)
  (.leaf ⟨12, 8, 0, 5, 0⟩)) (.split 1 (.leaf ⟨2, 1, 1, 0, 0⟩) (.split 2 (.leaf ⟨3, 2, 0,
  1, 0⟩) (.leaf ⟨5, 5, 0, 2, 0⟩)))) (.leaf ⟨2, 22, 0, 3, 0⟩))))

set_option maxHeartbeats 12000000 in
-- Check the separating combinations at every coefficient of the subdivision.
theorem checked1 : ∃ t : Tree, t.check ⟨true, true, true, 2, false, 0, false, false⟩ root :=
  ⟨tree1, by decide +kernel⟩

private def tree2 : Tree :=
  (.split 0 (.split 1 (.split 2 (.leaf ⟨15, 5, 0, 4, 0⟩) (.split 0 (.split 1 (.leaf ⟨3, 2,
  0, 0, 0⟩) (.split 2 (.split 0 (.leaf ⟨15, 21, 0, 4, 0⟩) (.leaf ⟨105, 150, 15, 17, 0⟩))
  (.split 0 (.split 1 (.leaf ⟨15, 25, 2, 2, 0⟩) (.leaf ⟨33712, 44548, 2795, 3640, 0⟩))
  (.leaf ⟨2900, 4000, 675, 69, 0⟩)))) (.leaf ⟨8, 12, 5, 0, 0⟩))) (.split 2 (.leaf ⟨1, 0,
  0, 0, 0⟩) (.split 0 (.split 1 (.split 2 (.leaf ⟨208, 96, 0, 19, 0⟩) (.split 0 (.leaf
  ⟨10556, 13195, 819, 1044, 0⟩) (.leaf ⟨88, 99, 17, 0, 0⟩))) (.leaf ⟨1, 0, 0, 0, 0⟩))
  (.leaf ⟨3, 2, 1, 0, 0⟩)))) (.split 1 (.leaf ⟨2, 3, 1, 0, 0⟩) (.leaf ⟨5, 0, 1, 0, 0⟩)))

set_option maxHeartbeats 12000000 in
-- Check the separating combinations at every coefficient of the subdivision.
theorem checked2 : ∃ t : Tree, t.check ⟨false, false, true, 1, false, 0, false, false⟩ root :=
  ⟨tree2, by decide +kernel⟩

private def tree3 : Tree :=
  (.split 0 (.split 1 (.split 2 (.leaf ⟨3, 2, 0, 0, 0⟩) (.split 0 (.split 1 (.leaf ⟨3, 1,
  0, 0, 0⟩) (.leaf ⟨105, 135, 16, 0, 0⟩)) (.leaf ⟨5, 5, 4, 0, 0⟩))) (.leaf ⟨4, 8, 1, 0,
  0⟩)) (.split 1 (.leaf ⟨4, 0, 1, 0, 0⟩) (.leaf ⟨5, 0, 1, 0, 0⟩)))

set_option maxHeartbeats 12000000 in
-- Check the separating combinations at every coefficient of the subdivision.
theorem checked3 : ∃ t : Tree, t.check ⟨false, false, true, 2, true, 0, false, false⟩ root :=
  ⟨tree3, by decide +kernel⟩

private def tree4 : Tree :=
  (.split 0 (.split 1 (.leaf ⟨1027, 0, 316, 13, 0⟩) (.split 2 (.leaf ⟨190, 0, 20, 57, 0⟩)
  (.leaf ⟨3, 0, 1, 0, 0⟩))) (.split 1 (.leaf ⟨0, 4, 1, 0, 0⟩) (.split 2 (.split 0 (.split
  1 (.leaf ⟨5, 0, 2, 0, 0⟩) (.leaf ⟨20, 0, 4, 5, 0⟩)) (.split 1 (.leaf ⟨5, 15, 8, 0, 0⟩)
  (.split 2 (.split 0 (.leaf ⟨20, 0, 4, 5, 0⟩) (.split 1 (.leaf ⟨3, 1, 1, 0, 0⟩) (.leaf
  ⟨1, 0, 0, 0, 0⟩))) (.split 0 (.split 1 (.leaf ⟨5, 0, 2, 0, 0⟩) (.leaf ⟨20, 0, 5, 4, 0⟩))
  (.split 1 (.leaf ⟨5, 15, 8, 0, 0⟩) (.split 2 (.leaf ⟨17153955, 0, 5214950, 1587159, 0⟩)
  (.leaf ⟨6995293, 0, 2651174, 180177, 0⟩))))))) (.split 0 (.leaf ⟨2, 0, 1, 0, 0⟩) (.split
  1 (.leaf ⟨0, 5, 2, 0, 0⟩) (.split 2 (.leaf ⟨26235, 7632, 15265, 0, 0⟩) (.leaf ⟨25, 35,
  21, 0, 0⟩)))))))

set_option maxHeartbeats 12000000 in
-- Check the separating combinations at every coefficient of the subdivision.
theorem checked4 : ∃ t : Tree, t.check ⟨false, true, false, 1, false, 0, false, false⟩ root :=
  ⟨tree4, by decide +kernel⟩

private def tree5 : Tree :=
  (.split 0 (.split 1 (.leaf ⟨170, 17, 55, 0, 0⟩) (.leaf ⟨560, 630, 238, 85, 0⟩)) (.split
  1 (.split 2 (.leaf ⟨2, 0, 1, 0, 0⟩) (.leaf ⟨1010, 2500, 1439, 0, 0⟩)) (.split 2 (.split
  0 (.split 1 (.leaf ⟨5, 0, 2, 0, 0⟩) (.leaf ⟨1, 3, 0, 0, 0⟩)) (.split 1 (.leaf ⟨2, 0, 1,
  0, 0⟩) (.leaf ⟨209, 171, 100, 0, 0⟩))) (.split 0 (.leaf ⟨6, 9, 5, 0, 0⟩) (.split 1
  (.split 2 (.split 0 (.leaf ⟨6, 9, 5, 0, 0⟩) (.split 1 (.leaf ⟨91, 117, 80, 0, 0⟩) (.leaf
  ⟨6, 9, 5, 0, 0⟩))) (.leaf ⟨0, 4, 1, 0, 0⟩)) (.leaf ⟨3, 3, 2, 0, 0⟩))))))

set_option maxHeartbeats 12000000 in
-- Check the separating combinations at every coefficient of the subdivision.
theorem checked5 : ∃ t : Tree, t.check ⟨false, true, false, 2, true, 0, false, false⟩ root :=
  ⟨tree5, by decide +kernel⟩

private def tree6 : Tree :=
  (.split 0 (.split 1 (.split 2 (.leaf ⟨300, 360, 136, 85, 360⟩) (.leaf ⟨207680, 278775,
  142560, 89208, 278775⟩)) (.split 2 (.leaf ⟨0, 3, 0, 1, 2⟩) (.leaf ⟨0, 20, 0, 15, 36⟩)))
  (.split 1 (.split 2 (.leaf ⟨0, 1, 0, 0, 1⟩) (.leaf ⟨11, 0, 9, 0, 88⟩)) (.split 2 (.leaf
  ⟨0, 1, 0, 0, 1⟩) (.leaf ⟨0, 0, 0, 0, 1⟩))))

set_option maxHeartbeats 12000000 in
-- Check the separating combinations at every coefficient of the subdivision.
theorem checked6 : ∃ t : Tree, t.check ⟨true, true, true, 0, true, 0, true, true⟩ root :=
  ⟨tree6, by decide +kernel⟩

private def tree7 : Tree :=
  (.split 0 (.split 1 (.split 2 (.leaf ⟨5, 8, 0, 0, 8⟩) (.leaf ⟨5, 5, 3, 0, 5⟩)) (.split 2
  (.leaf ⟨0, 9, 0, 0, 5⟩) (.leaf ⟨0, 1, 0, 0, 1⟩))) (.split 1 (.split 2 (.leaf ⟨96, 400,
  36, 0, 225⟩) (.leaf ⟨1, 2, 0, 0, 2⟩)) (.split 2 (.leaf ⟨1, 2, 0, 0, 2⟩) (.leaf ⟨0, 1, 0,
  0, 1⟩))))

set_option maxHeartbeats 12000000 in
-- Check the separating combinations at every coefficient of the subdivision.
theorem checked7 : ∃ t : Tree, t.check ⟨true, true, true, 0, true, 0, false, true⟩ root :=
  ⟨tree7, by decide +kernel⟩

private def tree8 : Tree :=
  (.split 0 (.split 1 (.leaf ⟨1040, 1989, 1020, 0, 1360⟩) (.leaf ⟨0, 0, 0, 0, 1⟩)) (.split
  1 (.split 2 (.leaf ⟨6, 15, 0, 0, 10⟩) (.leaf ⟨133, 152, 76, 0, 54⟩)) (.leaf ⟨0, 2, 0, 0,
  3⟩)))

set_option maxHeartbeats 12000000 in
-- Check the separating combinations at every coefficient of the subdivision.
theorem checked8 : ∃ t : Tree, t.check ⟨true, true, true, 0, true, 1, true, true⟩ root :=
  ⟨tree8, by decide +kernel⟩

private def tree9 : Tree :=
  (.split 0 (.split 1 (.split 2 (.split 0 (.leaf ⟨13167, 20900, 5940, 6270, 3420⟩) (.leaf
  ⟨950, 1080, 855, 228, 1368⟩)) (.split 0 (.split 1 (.leaf ⟨3, 9, 4, 0, 0⟩) (.split 2
  (.leaf ⟨0, 127604, 38703, 24541, 41952⟩) (.split 0 (.split 1 (.leaf ⟨0, 51, 17, 6, 0⟩)
  (.leaf ⟨0, 6233676, 1843824, 1127213, 0⟩)) (.leaf ⟨0, 15, 8, 0, 5⟩)))) (.split 1 (.leaf
  ⟨3, 3, 2, 0, 0⟩) (.leaf ⟨0, 9, 5, 0, 6⟩)))) (.split 2 (.split 0 (.leaf ⟨0, 2, 0, 1, 3⟩)
  (.leaf ⟨0, 68, 17, 36, 85⟩)) (.split 0 (.split 1 (.split 2 (.leaf ⟨0, 304, 57, 120,
  152⟩) (.leaf ⟨0, 2057, 704, 272, 935⟩)) (.leaf ⟨0, 0, 0, 1, 5⟩)) (.leaf ⟨0, 1001, 550,
  182, 1274⟩)))) (.split 1 (.split 2 (.leaf ⟨20, 24, 15, 0, 15⟩) (.split 0 (.leaf ⟨315,
  297, 231, 0, 77⟩) (.split 1 (.leaf ⟨9496300, 14440250, 6610065, 0, 4074776⟩) (.leaf ⟨0,
  15, 4, 0, 5⟩)))) (.split 2 (.leaf ⟨0, 56, 21, 9, 70⟩) (.leaf ⟨0, 5, 4, 0, 10⟩))))

set_option maxHeartbeats 12000000 in
-- Check the separating combinations at every coefficient of the subdivision.
theorem checked9 : ∃ t : Tree, t.check ⟨true, true, true, 0, true, 1, false, true⟩ root :=
  ⟨tree9, by decide +kernel⟩

private def tree10 : Tree :=
  (.split 0 (.split 1 (.split 2 (.leaf ⟨0, 5, 2, 0, 5⟩) (.split 0 (.split 1 (.leaf ⟨0, 9,
  4, 0, 3⟩) (.split 2 (.leaf ⟨0, 10, 3, 3, 5⟩) (.split 0 (.split 1 (.leaf ⟨0, 51, 17, 6,
  0⟩) (.leaf ⟨0, 6233676, 1843824, 1127213, 0⟩)) (.leaf ⟨0, 9, 4, 0, 3⟩)))) (.leaf ⟨0, 9,
  5, 0, 6⟩))) (.split 2 (.leaf ⟨0, 2380, 323, 532, 2142⟩) (.split 0 (.split 1 (.split 2
  (.leaf ⟨0, 561, 90, 170, 204⟩) (.split 0 (.split 1 (.split 2 (.leaf ⟨0, 114, 19, 35,
  19⟩) (.leaf ⟨0, 17703, 4471, 4109, 0⟩)) (.leaf ⟨1, 4, 1, 1, 0⟩)) (.split 1 (.leaf ⟨0,
  1071, 340, 144, 153⟩) (.leaf ⟨14535, 58140, 18240, 10336, 4080⟩)))) (.leaf ⟨119, 221,
  40, 85, 0⟩)) (.split 1 (.split 2 (.split 0 (.leaf ⟨260592, 2196000, 564616, 407175,
  801000⟩) (.split 1 (.leaf ⟨0, 8, 3, 0, 4⟩) (.split 2 (.leaf ⟨1870, 6120, 2040, 561,
  3300⟩) (.split 0 (.leaf ⟨67692554, 128551606, 57273144, 13313494, 56697121⟩) (.leaf
  ⟨12169500, 19703000, 10174500, 871080, 9516549⟩))))) (.leaf ⟨137200, 390775, 177870,
  17248, 118800⟩)) (.split 2 (.leaf ⟨11319, 12397, 5096, 3146, 4312⟩) (.leaf ⟨476, 756,
  357, 84, 204⟩)))))) (.split 1 (.split 2 (.leaf ⟨0, 5, 2, 0, 5⟩) (.leaf ⟨0, 77, 24, 0,
  35⟩)) (.split 2 (.leaf ⟨0, 40, 7, 0, 30⟩) (.split 0 (.split 1 (.split 2 (.split 0
  (.split 1 (.leaf ⟨0, 10, 3, 0, 5⟩) (.split 2 (.leaf ⟨133, 252, 114, 0, 140⟩) (.leaf ⟨20,
  24, 15, 0, 12⟩))) (.leaf ⟨1768, 1530, 1170, 0, 663⟩)) (.leaf ⟨70, 85, 51, 0, 17⟩))
  (.split 2 (.split 0 (.split 1 (.split 2 (.leaf ⟨20672, 31008, 12597, 3536, 15808⟩)
  (.leaf ⟨131346411, 133027944, 77058870, 13588876, 51582264⟩)) (.leaf ⟨2, 0, 0, 1, 0⟩))
  (.split 1 (.split 2 (.leaf ⟨1329094, 1393405, 766688, 105536, 707200⟩) (.leaf ⟨1400,
  931, 798, 0, 380⟩)) (.leaf ⟨1456, 546, 468, 273, 168⟩))) (.leaf ⟨8, 3, 4, 0, 0⟩)))
  (.split 1 (.split 2 (.leaf ⟨20, 30, 15, 0, 12⟩) (.leaf ⟨480, 1815, 495, 0, 352⟩))
  (.split 2 (.leaf ⟨1800, 1197, 950, 0, 456⟩) (.leaf ⟨1020, 1404, 663, 0, 221⟩)))))))

set_option maxHeartbeats 12000000 in
-- Check the separating combinations at every coefficient of the subdivision.
theorem checked10 : ∃ t : Tree, t.check ⟨true, true, true, 0, true, 2, true, true⟩ root :=
  ⟨tree10, by decide +kernel⟩

private def tree11 : Tree :=
  (.split 0 (.split 1 (.leaf ⟨0, 380, 135, 114, 475⟩) (.split 2 (.leaf ⟨15, 24, 0, 12,
  20⟩) (.split 0 (.split 1 (.leaf ⟨340, 1989, 408, 459, 720⟩) (.leaf ⟨23940, 33345, 8645,
  10374, 20475⟩)) (.split 1 (.leaf ⟨4522, 5586, 2856, 969, 3570⟩) (.leaf ⟨9360, 6120,
  3510, 1989, 4420⟩))))) (.split 1 (.leaf ⟨0, 1, 0, 0, 2⟩) (.split 2 (.leaf ⟨0, 10, 0, 2,
  9⟩) (.split 0 (.split 1 (.leaf ⟨15, 10, 10, 0, 6⟩) (.split 2 (.leaf ⟨2280, 1368, 855,
  304, 960⟩) (.leaf ⟨15, 4, 8, 0, 0⟩))) (.leaf ⟨6778683464, 6787782540, 4090704695,
  79535610, 2261083770⟩)))))

set_option maxHeartbeats 12000000 in
-- Check the separating combinations at every coefficient of the subdivision.
theorem checked11 : ∃ t : Tree, t.check ⟨true, true, true, 0, true, 2, false, true⟩ root :=
  ⟨tree11, by decide +kernel⟩

end SquarePacking.CubePacking.Seventeen.Transverse
