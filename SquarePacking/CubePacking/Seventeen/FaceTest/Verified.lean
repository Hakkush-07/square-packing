module

public import SquarePacking.CubePacking.Seventeen.FaceTest.Test

/-! # Checked combinations for the paired chords

Regenerate with verification/seventeen_face.py.
-/

public section
namespace SquarePacking.CubePacking.Seventeen.FaceTest
open Transverse

set_option Elab.async false
set_option maxRecDepth 10000

private theorem join {d : Branch} {q : Box} (i : TwentyTwo.Axis)
    (l : ∃ t, check d t (q.cut i false)) (r : ∃ t, check d t (q.cut i true)) :
    ∃ t, check d t q := by
  obtain ⟨a, ha⟩ := l
  obtain ⟨b, hb⟩ := r
  exact ⟨.split i a b, by simp only [check,ha,hb,Bool.and_self]⟩

private def tree0 : Tree :=
  (.split 0 (.split 1 (.split 2 (.leaf ⟨6, 0, 1, 0, 0⟩) (.split 0 (.split 1 (.leaf ⟨5, 0,
  1, 0, 0⟩) (.split 2 (.leaf ⟨8, 0, 1, 0, 0⟩) (.split 0 (.leaf ⟨1, 0, 0, 0, 0⟩) (.leaf ⟨5,
  0, 1, 0, 0⟩)))) (.leaf ⟨7, 0, 2, 0, 0⟩))) (.split 2 (.leaf ⟨8, 0, 1, 0, 0⟩) (.split 0
  (.leaf ⟨8, 0, 1, 0, 0⟩) (.leaf ⟨3, 0, 1, 0, 0⟩)))) (.split 1 (.leaf ⟨2, 0, 1, 0, 0⟩)
  (.split 2 (.split 0 (.split 1 (.leaf ⟨3, 0, 1, 0, 0⟩) (.leaf ⟨3, 0, 0, 1, 0⟩)) (.leaf
  ⟨4, 0, 1, 0, 0⟩)) (.leaf ⟨2, 0, 1, 0, 0⟩))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
theorem checked0 : ∃ t, check ⟨true, false, false, true, true⟩ t
    root :=
  ⟨tree0, by decide +kernel⟩

private def tree1LLL : Tree :=
  (.split 0 (.leaf ⟨7, 9, 0, 3, 0⟩) (.split 1 (.leaf ⟨5, 5, 2, 0, 0⟩) (.split 2 (.leaf ⟨3,
  2, 0, 1, 0⟩) (.split 0 (.split 1 (.leaf ⟨5, 5, 2, 0, 0⟩) (.leaf ⟨2996964, 3009000,
  534429, 942112, 0⟩)) (.leaf ⟨1800, 1620, 760, 171, 0⟩)))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked1LLL : ∃ t, check ⟨false, false, false, true, true⟩ t
    ⟨⟨0,64⟩, ⟨0,64⟩, ⟨0,64⟩⟩ :=
  ⟨tree1LLL, by decide +kernel⟩

private def tree1LLRLL : Tree :=
  (.split 2 (.leaf ⟨300, 720, 85, 51, 0⟩) (.split 0 (.split 1 (.leaf ⟨235, 1081, 14, 0,
  0⟩) (.leaf ⟨52, 195, 19, 0, 0⟩)) (.split 1 (.leaf ⟨119, 413, 19, 0, 0⟩) (.leaf ⟨33, 121,
  14, 0, 0⟩))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked1LLRLL : ∃ t, check ⟨false, false, false, true, true⟩ t
    ⟨⟨0,32⟩, ⟨0,32⟩, ⟨64,128⟩⟩ :=
  ⟨tree1LLRLL, by decide +kernel⟩

private def tree1LLRLR : Tree :=
  (.split 2 (.split 0 (.leaf ⟨3, 7, 0, 2, 0⟩) (.split 1 (.split 2 (.leaf ⟨28, 44, 6, 9,
  0⟩) (.leaf ⟨38, 76, 19, 6, 0⟩)) (.split 2 (.split 0 (.leaf ⟨4, 8, 0, 3, 0⟩) (.split 1
  (.leaf ⟨84, 126, 15, 35, 0⟩) (.leaf ⟨3100, 4500, 285, 1596, 0⟩))) (.split 0 (.leaf
  ⟨61194, 128216, 3055, 42315, 0⟩) (.split 1 (.leaf ⟨1666, 2856, 798, 323, 0⟩) (.split 2
  (.leaf ⟨14787, 23373, 2160, 7420, 0⟩) (.leaf ⟨196, 364, 120, 35, 0⟩))))))) (.split 0
  (.split 1 (.leaf ⟨33, 110, 13, 13, 0⟩) (.leaf ⟨195, 845, 52, 240, 0⟩)) (.split 1 (.leaf
  ⟨5, 15, 4, 0, 0⟩) (.leaf ⟨459, 1224, 374, 99, 0⟩))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked1LLRLR : ∃ t, check ⟨false, false, false, true, true⟩ t
    ⟨⟨0,32⟩, ⟨32,64⟩, ⟨64,128⟩⟩ :=
  ⟨tree1LLRLR, by decide +kernel⟩

private theorem checked1LLRL : ∃ t, check ⟨false, false, false, true, true⟩ t
    ⟨⟨0,32⟩, ⟨0,64⟩, ⟨64,128⟩⟩ :=
  join 1 checked1LLRLL checked1LLRLR

private def tree1LLRR : Tree :=
  (.split 1 (.leaf ⟨45, 120, 11, 0, 0⟩) (.split 2 (.split 0 (.split 1 (.leaf ⟨8, 12, 5, 0,
  0⟩) (.split 2 (.split 0 (.split 1 (.leaf ⟨77, 99, 32, 11, 0⟩) (.split 2 (.leaf ⟨61194,
  71064, 7035, 25192, 0⟩) (.split 0 (.split 1 (.leaf ⟨3075, 4200, 1067, 750, 0⟩) (.leaf
  ⟨255, 340, 35, 119, 0⟩)) (.leaf ⟨18620, 23030, 7497, 3400, 0⟩)))) (.leaf ⟨765, 850, 323,
  95, 0⟩)) (.leaf ⟨156420, 226809, 87318, 15484, 0⟩))) (.leaf ⟨2, 2, 1, 0, 0⟩)) (.leaf ⟨4,
  8, 3, 0, 0⟩)))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked1LLRR : ∃ t, check ⟨false, false, false, true, true⟩ t
    ⟨⟨32,64⟩, ⟨0,64⟩, ⟨64,128⟩⟩ :=
  ⟨tree1LLRR, by decide +kernel⟩

private theorem checked1LLR : ∃ t, check ⟨false, false, false, true, true⟩ t
    ⟨⟨0,64⟩, ⟨0,64⟩, ⟨64,128⟩⟩ :=
  join 0 checked1LLRL checked1LLRR

private theorem checked1LL : ∃ t, check ⟨false, false, false, true, true⟩ t
    ⟨⟨0,64⟩, ⟨0,64⟩, ⟨0,128⟩⟩ :=
  join 2 checked1LLL checked1LLR

private def tree1LRL : Tree :=
  (.split 0 (.leaf ⟨2, 2, 0, 1, 0⟩) (.split 1 (.split 2 (.leaf ⟨5, 5, 0, 2, 0⟩) (.split 0
  (.leaf ⟨1400, 1260, 133, 570, 0⟩) (.split 1 (.split 2 (.leaf ⟨3, 2, 0, 1, 0⟩) (.split 0
  (.leaf ⟨63, 54, 13, 18, 0⟩) (.leaf ⟨513, 399, 192, 76, 0⟩))) (.leaf ⟨200, 140, 17, 85,
  0⟩)))) (.leaf ⟨12, 8, 0, 5, 0⟩)))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked1LRL : ∃ t, check ⟨false, false, false, true, true⟩ t
    ⟨⟨0,64⟩, ⟨64,128⟩, ⟨0,64⟩⟩ :=
  ⟨tree1LRL, by decide +kernel⟩

private def tree1LRRL : Tree :=
  (.split 1 (.split 2 (.leaf ⟨2178, 3663, 0, 1652, 0⟩) (.split 0 (.leaf ⟨4, 16, 0, 5, 0⟩)
  (.leaf ⟨612, 1326, 228, 323, 0⟩))) (.leaf ⟨8, 12, 0, 5, 0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked1LRRL : ∃ t, check ⟨false, false, false, true, true⟩ t
    ⟨⟨0,32⟩, ⟨64,128⟩, ⟨64,128⟩⟩ :=
  ⟨tree1LRRL, by decide +kernel⟩

private def tree1LRRRLLL : Tree :=
  (.split 1 (.split 2 (.split 0 (.split 1 (.split 2 (.leaf ⟨1080, 1260, 117, 520, 0⟩)
  (.leaf ⟨4425993, 5478327, 666080, 1969920, 0⟩)) (.leaf ⟨63, 77, 0, 40, 0⟩)) (.split 1
  (.split 2 (.split 0 (.leaf ⟨151475, 163593, 25896, 56940, 0⟩) (.leaf ⟨2989, 3050, 990,
  671, 0⟩)) (.split 0 (.leaf ⟨20736, 23328, 7072, 5049, 0⟩) (.leaf ⟨41615, 43993, 17712,
  6264, 0⟩))) (.leaf ⟨350, 364, 51, 153, 0⟩))) (.split 0 (.split 1 (.split 2 (.split 0
  (.leaf ⟨1105, 1547, 312, 408, 0⟩) (.leaf ⟨114, 152, 56, 19, 0⟩)) (.leaf ⟨1330, 2090,
  900, 171, 0⟩)) (.leaf ⟨459, 612, 119, 189, 0⟩)) (.leaf ⟨1360, 1632, 704, 187, 0⟩)))
  (.leaf ⟨180, 200, 19, 100, 0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked1LRRRLLL : ∃ t, check ⟨false, false, false, true, true⟩ t
    ⟨⟨32,48⟩, ⟨64,96⟩, ⟨64,96⟩⟩ :=
  ⟨tree1LRRRLLL, by decide +kernel⟩

private def tree1LRRRLLR : Tree :=
  (.split 1 (.split 2 (.split 0 (.split 1 (.leaf ⟨150, 135, 60, 19, 0⟩) (.leaf ⟨162669,
  145985, 50246, 38184, 0⟩)) (.leaf ⟨325, 260, 135, 39, 0⟩)) (.leaf ⟨3, 3, 2, 0, 0⟩))
  (.leaf ⟨8008, 6468, 2068, 2303, 0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked1LRRRLLR : ∃ t, check ⟨false, false, false, true, true⟩ t
    ⟨⟨48,64⟩, ⟨64,96⟩, ⟨64,96⟩⟩ :=
  ⟨tree1LRRRLLR, by decide +kernel⟩

private theorem checked1LRRRLL : ∃ t, check ⟨false, false, false, true, true⟩ t
    ⟨⟨32,64⟩, ⟨64,96⟩, ⟨64,96⟩⟩ :=
  join 0 checked1LRRRLLL checked1LRRRLLR

private def tree1LRRRLR : Tree :=
  (.leaf ⟨6, 9, 5, 0, 0⟩)

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked1LRRRLR : ∃ t, check ⟨false, false, false, true, true⟩ t
    ⟨⟨32,64⟩, ⟨64,96⟩, ⟨96,128⟩⟩ :=
  ⟨tree1LRRRLR, by decide +kernel⟩

private theorem checked1LRRRL : ∃ t, check ⟨false, false, false, true, true⟩ t
    ⟨⟨32,64⟩, ⟨64,96⟩, ⟨64,128⟩⟩ :=
  join 2 checked1LRRRLL checked1LRRRLR

private def tree1LRRRR : Tree :=
  (.leaf ⟨352, 308, 33, 180, 0⟩)

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked1LRRRR : ∃ t, check ⟨false, false, false, true, true⟩ t
    ⟨⟨32,64⟩, ⟨96,128⟩, ⟨64,128⟩⟩ :=
  ⟨tree1LRRRR, by decide +kernel⟩

private theorem checked1LRRR : ∃ t, check ⟨false, false, false, true, true⟩ t
    ⟨⟨32,64⟩, ⟨64,128⟩, ⟨64,128⟩⟩ :=
  join 1 checked1LRRRL checked1LRRRR

private theorem checked1LRR : ∃ t, check ⟨false, false, false, true, true⟩ t
    ⟨⟨0,64⟩, ⟨64,128⟩, ⟨64,128⟩⟩ :=
  join 0 checked1LRRL checked1LRRR

private theorem checked1LR : ∃ t, check ⟨false, false, false, true, true⟩ t
    ⟨⟨0,64⟩, ⟨64,128⟩, ⟨0,128⟩⟩ :=
  join 2 checked1LRL checked1LRR

private theorem checked1L : ∃ t, check ⟨false, false, false, true, true⟩ t
    ⟨⟨0,64⟩, ⟨0,128⟩, ⟨0,128⟩⟩ :=
  join 1 checked1LL checked1LR

private def tree1R : Tree :=
  (.split 1 (.split 2 (.leaf ⟨9, 3, 4, 0, 0⟩) (.leaf ⟨54, 36, 25, 0, 0⟩)) (.split 2
  (.split 0 (.split 1 (.split 2 (.leaf ⟨10, 5, 0, 3, 0⟩) (.split 0 (.leaf ⟨225, 135, 80,
  36, 0⟩) (.leaf ⟨2, 1, 1, 0, 0⟩))) (.leaf ⟨637, 182, 63, 234, 0⟩)) (.leaf ⟨112, 32, 40,
  9, 0⟩)) (.split 0 (.split 1 (.leaf ⟨131100, 83904, 62320, 8487, 0⟩) (.leaf ⟨510, 204,
  126, 119, 0⟩)) (.leaf ⟨12, 3, 5, 0, 0⟩))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked1R : ∃ t, check ⟨false, false, false, true, true⟩ t
    ⟨⟨64,128⟩, ⟨0,128⟩, ⟨0,128⟩⟩ :=
  ⟨tree1R, by decide +kernel⟩

theorem checked1 : ∃ t, check ⟨false, false, false, true, true⟩ t
    root :=
  join 0 checked1L checked1R

private def tree2 : Tree :=
  (.split 0 (.leaf ⟨0, 1, 0, 0, 0⟩) (.split 1 (.leaf ⟨12, 8, 5, 0, 0⟩) (.split 2 (.leaf
  ⟨0, 1, 0, 0, 0⟩) (.leaf ⟨0, 1, 0, 0, 0⟩))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
theorem checked2 : ∃ t, check ⟨false, false, false, true, false⟩ t
    root :=
  ⟨tree2, by decide +kernel⟩

private def tree3 : Tree :=
  (.split 0 (.split 1 (.leaf ⟨5, 12, 0, 0, 0⟩) (.split 2 (.leaf ⟨2, 3, 0, 0, 0⟩) (.leaf
  ⟨0, 1, 0, 0, 0⟩))) (.leaf ⟨88, 121, 19, 0, 0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
theorem checked3 : ∃ t, check ⟨false, false, false, false, true⟩ t
    root :=
  ⟨tree3, by decide +kernel⟩

private def tree4LLL : Tree :=
  (.split 0 (.split 1 (.split 2 (.leaf ⟨154, 286, 80, 55, 0⟩) (.split 0 (.split 1 (.leaf
  ⟨19, 76, 20, 19, 0⟩) (.leaf ⟨12, 132, 27, 40, 0⟩)) (.split 1 (.leaf ⟨1, 4, 2, 0, 0⟩)
  (.leaf ⟨12025, 35113, 10878, 7007, 0⟩)))) (.split 2 (.leaf ⟨11, 198, 19, 77, 0⟩) (.split
  0 (.leaf ⟨0, 2, 0, 1, 0⟩) (.leaf ⟨65, 390, 91, 105, 0⟩)))) (.split 1 (.leaf ⟨2, 3, 2, 0,
  0⟩) (.split 2 (.leaf ⟨102, 136, 51, 28, 0⟩) (.split 0 (.leaf ⟨82859, 266021, 98000,
  32040, 0⟩) (.leaf ⟨5, 15, 8, 0, 0⟩)))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked4LLL : ∃ t, check ⟨false, false, false, false, false⟩ t
    ⟨⟨0,64⟩, ⟨0,64⟩, ⟨0,64⟩⟩ :=
  ⟨tree4LLL, by decide +kernel⟩

private def tree4LLR : Tree :=
  (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 (.leaf ⟨1, 4, 1, 1, 0⟩) (.leaf ⟨17,
  170, 33, 51, 0⟩)) (.leaf ⟨16, 192, 91, 0, 0⟩)) (.leaf ⟨0, 5, 2, 0, 0⟩)) (.split 2
  (.split 0 (.leaf ⟨0, 5, 0, 2, 0⟩) (.leaf ⟨5, 25, 6, 5, 0⟩)) (.leaf ⟨0, 20, 5, 1, 0⟩)))
  (.split 1 (.leaf ⟨6, 9, 5, 0, 0⟩) (.leaf ⟨19, 114, 49, 0, 0⟩)))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked4LLR : ∃ t, check ⟨false, false, false, false, false⟩ t
    ⟨⟨0,64⟩, ⟨0,64⟩, ⟨64,128⟩⟩ :=
  ⟨tree4LLR, by decide +kernel⟩

private theorem checked4LL : ∃ t, check ⟨false, false, false, false, false⟩ t
    ⟨⟨0,64⟩, ⟨0,64⟩, ⟨0,128⟩⟩ :=
  join 2 checked4LLL checked4LLR

private def tree4LR : Tree :=
  (.split 2 (.split 0 (.leaf ⟨0, 5, 0, 1, 0⟩) (.leaf ⟨90, 330, 56, 105, 0⟩)) (.split 0
  (.split 1 (.leaf ⟨0, 13, 1, 1, 0⟩) (.split 2 (.leaf ⟨0, 1, 0, 0, 0⟩) (.split 0 (.leaf
  ⟨400, 1900, 23, 0, 0⟩) (.leaf ⟨912, 3249, 146, 0, 0⟩)))) (.split 1 (.leaf ⟨380, 2280,
  700, 133, 0⟩) (.leaf ⟨17595, 72726, 1771, 2618, 0⟩))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked4LR : ∃ t, check ⟨false, false, false, false, false⟩ t
    ⟨⟨0,64⟩, ⟨64,128⟩, ⟨0,128⟩⟩ :=
  ⟨tree4LR, by decide +kernel⟩

private theorem checked4L : ∃ t, check ⟨false, false, false, false, false⟩ t
    ⟨⟨0,64⟩, ⟨0,128⟩, ⟨0,128⟩⟩ :=
  join 1 checked4LL checked4LR

private def tree4R : Tree :=
  (.split 1 (.split 2 (.leaf ⟨180, 54, 91, 0, 0⟩) (.split 0 (.leaf ⟨10, 5, 6, 0, 0⟩)
  (.split 1 (.leaf ⟨2, 0, 1, 0, 0⟩) (.leaf ⟨2, 0, 1, 0, 0⟩)))) (.split 2 (.split 0 (.split
  1 (.split 2 (.leaf ⟨3, 2, 1, 1, 0⟩) (.leaf ⟨1560, 2145, 1140, 247, 0⟩)) (.leaf ⟨1, 4, 1,
  1, 0⟩)) (.split 1 (.leaf ⟨5, 0, 2, 0, 0⟩) (.leaf ⟨39, 91, 30, 0, 0⟩))) (.split 0 (.leaf
  ⟨152220, 141600, 89640, 4897, 0⟩) (.leaf ⟨323, 17, 160, 0, 0⟩))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked4R : ∃ t, check ⟨false, false, false, false, false⟩ t
    ⟨⟨64,128⟩, ⟨0,128⟩, ⟨0,128⟩⟩ :=
  ⟨tree4R, by decide +kernel⟩

theorem checked4 : ∃ t, check ⟨false, false, false, false, false⟩ t
    root :=
  join 0 checked4L checked4R

private def tree5 : Tree :=
  (.split 0 (.split 1 (.leaf ⟨1, 1, 0, 0, 0⟩) (.split 2 (.leaf ⟨2, 3, 0, 0, 0⟩) (.leaf ⟨2,
  3, 0, 0, 0⟩))) (.split 1 (.leaf ⟨3, 2, 0, 0, 0⟩) (.leaf ⟨3, 1, 0, 0, 0⟩)))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
theorem checked5 : ∃ t, check ⟨false, true, false, true, true⟩ t
    root :=
  ⟨tree5, by decide +kernel⟩

private def tree6 : Tree :=
  (.split 0 (.split 1 (.split 2 (.leaf ⟨0, 20, 0, 3, 0⟩) (.split 0 (.split 1 (.leaf ⟨1, 4,
  0, 0, 0⟩) (.leaf ⟨0, 5, 0, 1, 0⟩)) (.leaf ⟨1, 1, 0, 0, 0⟩))) (.split 2 (.leaf ⟨5, 5, 0,
  2, 0⟩) (.split 0 (.leaf ⟨3, 12, 0, 5, 0⟩) (.leaf ⟨2, 3, 0, 0, 0⟩)))) (.leaf ⟨2, 3, 0, 0,
  0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
theorem checked6 : ∃ t, check ⟨false, true, false, true, false⟩ t
    root :=
  ⟨tree6, by decide +kernel⟩

private def tree7 : Tree :=
  (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 (.leaf ⟨105350, 85750, 1911, 29250,
  0⟩) (.leaf ⟨700, 1680, 119, 510, 0⟩)) (.leaf ⟨2, 3, 1, 0, 0⟩)) (.split 0 (.split 1
  (.leaf ⟨221, 663, 136, 156, 0⟩) (.leaf ⟨5301, 19437, 1197, 4774, 0⟩)) (.leaf ⟨4, 16, 5,
  0, 0⟩))) (.split 2 (.leaf ⟨5, 5, 0, 2, 0⟩) (.split 0 (.split 1 (.leaf ⟨65, 221, 0, 33,
  0⟩) (.leaf ⟨1, 3, 0, 0, 0⟩)) (.leaf ⟨1, 1, 0, 0, 0⟩)))) (.leaf ⟨5, 10, 3, 0, 0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
theorem checked7 : ∃ t, check ⟨false, true, false, false, true⟩ t
    root :=
  ⟨tree7, by decide +kernel⟩

private def tree8 : Tree :=
  (.split 0 (.split 1 (.split 2 (.leaf ⟨2, 3, 0, 0, 0⟩) (.leaf ⟨2, 3, 0, 0, 0⟩)) (.leaf
  ⟨2, 3, 0, 0, 0⟩)) (.split 1 (.leaf ⟨2, 1, 0, 0, 0⟩) (.leaf ⟨2, 1, 0, 0, 0⟩)))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
theorem checked8 : ∃ t, check ⟨false, true, false, false, false⟩ t
    root :=
  ⟨tree8, by decide +kernel⟩

private def tree9LLL : Tree :=
  (.split 0 (.split 1 (.leaf ⟨2, 3, 0, 0, 0⟩) (.split 2 (.leaf ⟨3, 2, 0, 0, 0⟩) (.split 0
  (.leaf ⟨2, 3, 0, 0, 0⟩) (.leaf ⟨8, 11, 0, 0, 0⟩)))) (.split 1 (.leaf ⟨1, 1, 0, 0, 0⟩)
  (.split 2 (.leaf ⟨3, 2, 0, 0, 0⟩) (.split 0 (.split 1 (.leaf ⟨1, 1, 0, 0, 0⟩) (.split 2
  (.leaf ⟨1, 1, 0, 0, 0⟩) (.split 0 (.leaf ⟨6, 7, 0, 0, 0⟩) (.leaf ⟨1, 1, 0, 0, 0⟩))))
  (.leaf ⟨9, 8, 0, 0, 0⟩)))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked9LLL : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨0,64⟩, ⟨0,64⟩, ⟨0,64⟩⟩ :=
  ⟨tree9LLL, by decide +kernel⟩

private def tree9LLRL : Tree :=
  (.split 1 (.leaf ⟨1, 2, 0, 0, 0⟩) (.split 2 (.split 0 (.leaf ⟨1, 2, 0, 0, 0⟩) (.split 1
  (.leaf ⟨2, 3, 0, 0, 0⟩) (.split 2 (.split 0 (.leaf ⟨5, 8, 0, 0, 0⟩) (.split 1 (.leaf ⟨7,
  10, 0, 0, 0⟩) (.split 2 (.split 0 (.leaf ⟨2, 3, 0, 0, 0⟩) (.leaf ⟨8, 11, 0, 0, 0⟩))
  (.leaf ⟨25, 36, 0, 0, 0⟩)))) (.leaf ⟨2, 3, 0, 0, 0⟩)))) (.leaf ⟨1, 2, 0, 0, 0⟩)))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked9LLRL : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨0,32⟩, ⟨0,64⟩, ⟨64,128⟩⟩ :=
  ⟨tree9LLRL, by decide +kernel⟩

private def tree9LLRRL : Tree :=
  (.leaf ⟨1, 2, 0, 0, 0⟩)

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked9LLRRL : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,64⟩, ⟨0,32⟩, ⟨64,128⟩⟩ :=
  ⟨tree9LLRRL, by decide +kernel⟩

private def tree9LLRRRLLL : Tree :=
  (.leaf ⟨3, 4, 0, 0, 0⟩)

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked9LLRRRLLL : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,48⟩, ⟨32,48⟩, ⟨64,96⟩⟩ :=
  ⟨tree9LLRRRLLL, by decide +kernel⟩

private def tree9LLRRRLLRL : Tree :=
  (.split 0 (.split 1 (.leaf ⟨7, 9, 0, 0, 0⟩) (.split 2 (.split 0 (.leaf ⟨7, 9, 0, 0, 0⟩)
  (.leaf ⟨5, 6, 0, 0, 0⟩)) (.split 0 (.leaf ⟨29, 38, 0, 0, 0⟩) (.split 1 (.leaf ⟨4, 5, 0,
  0, 0⟩) (.split 2 (.leaf ⟨37, 45, 0, 0, 0⟩) (.leaf ⟨4, 5, 0, 0, 0⟩)))))) (.split 1 (.leaf
  ⟨7, 8, 0, 0, 0⟩) (.split 2 (.split 0 (.leaf ⟨9, 10, 0, 0, 0⟩) (.leaf ⟨28, 29, 0, 0, 0⟩))
  (.split 0 (.split 1 (.leaf ⟨6, 7, 0, 0, 0⟩) (.split 2 (.leaf ⟨15, 17, 0, 0, 0⟩) (.leaf
  ⟨45, 52, 0, 0, 0⟩))) (.split 1 (.leaf ⟨23, 25, 0, 0, 0⟩) (.split 2 (.leaf ⟨35, 37, 0, 0,
  0⟩) (.leaf ⟨13, 14, 0, 0, 0⟩)))))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked9LLRRRLLRL : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,48⟩, ⟨48,64⟩, ⟨64,80⟩⟩ :=
  ⟨tree9LLRRRLLRL, by decide +kernel⟩

private def tree9LLRRRLLRR : Tree :=
  (.split 0 (.leaf ⟨31, 41, 0, 0, 0⟩) (.split 1 (.leaf ⟨5, 6, 0, 0, 0⟩) (.split 2 (.split
  0 (.leaf ⟨5, 6, 0, 0, 0⟩) (.leaf ⟨9, 10, 0, 0, 0⟩)) (.leaf ⟨9, 11, 0, 0, 0⟩))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked9LLRRRLLRR : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,48⟩, ⟨48,64⟩, ⟨80,96⟩⟩ :=
  ⟨tree9LLRRRLLRR, by decide +kernel⟩

private theorem checked9LLRRRLLR : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,48⟩, ⟨48,64⟩, ⟨64,96⟩⟩ :=
  join 2 checked9LLRRRLLRL checked9LLRRRLLRR

private theorem checked9LLRRRLL : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,48⟩, ⟨32,64⟩, ⟨64,96⟩⟩ :=
  join 1 checked9LLRRRLLL checked9LLRRRLLR

private def tree9LLRRRLR : Tree :=
  (.split 1 (.leaf ⟨6, 7, 0, 0, 0⟩) (.split 2 (.split 0 (.split 1 (.leaf ⟨1, 1, 0, 0, 0⟩)
  (.split 2 (.leaf ⟨37, 35, 0, 0, 0⟩) (.split 0 (.leaf ⟨1, 1, 0, 0, 0⟩) (.leaf ⟨50, 47, 0,
  0, 0⟩)))) (.leaf ⟨7, 6, 0, 0, 0⟩)) (.split 0 (.split 1 (.leaf ⟨33, 35, 0, 0, 0⟩) (.split
  2 (.split 0 (.leaf ⟨29, 30, 0, 0, 0⟩) (.leaf ⟨31, 30, 0, 0, 0⟩)) (.leaf ⟨16, 17, 0, 0,
  0⟩))) (.split 1 (.leaf ⟨1, 1, 0, 0, 0⟩) (.leaf ⟨39, 35, 0, 0, 0⟩)))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked9LLRRRLR : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨48,64⟩, ⟨32,64⟩, ⟨64,96⟩⟩ :=
  ⟨tree9LLRRRLR, by decide +kernel⟩

private theorem checked9LLRRRL : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,64⟩, ⟨32,64⟩, ⟨64,96⟩⟩ :=
  join 0 checked9LLRRRLL checked9LLRRRLR

private def tree9LLRRRR : Tree :=
  (.split 0 (.leaf ⟨2, 3, 0, 0, 0⟩) (.leaf ⟨8, 9, 0, 0, 0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked9LLRRRR : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,64⟩, ⟨32,64⟩, ⟨96,128⟩⟩ :=
  ⟨tree9LLRRRR, by decide +kernel⟩

private theorem checked9LLRRR : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,64⟩, ⟨32,64⟩, ⟨64,128⟩⟩ :=
  join 2 checked9LLRRRL checked9LLRRRR

private theorem checked9LLRR : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,64⟩, ⟨0,64⟩, ⟨64,128⟩⟩ :=
  join 1 checked9LLRRL checked9LLRRR

private theorem checked9LLR : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨0,64⟩, ⟨0,64⟩, ⟨64,128⟩⟩ :=
  join 0 checked9LLRL checked9LLRR

private theorem checked9LL : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨0,64⟩, ⟨0,64⟩, ⟨0,128⟩⟩ :=
  join 2 checked9LLL checked9LLR

private def tree9LRLL : Tree :=
  (.split 1 (.split 2 (.leaf ⟨3, 2, 0, 0, 0⟩) (.split 0 (.leaf ⟨5, 9, 0, 0, 0⟩) (.split 1
  (.split 2 (.leaf ⟨1, 1, 0, 0, 0⟩) (.split 0 (.leaf ⟨2, 3, 0, 0, 0⟩) (.leaf ⟨8, 11, 0, 0,
  0⟩))) (.split 2 (.leaf ⟨1, 1, 0, 0, 0⟩) (.split 0 (.leaf ⟨2, 3, 0, 0, 0⟩) (.leaf ⟨8, 11,
  0, 0, 0⟩)))))) (.split 2 (.leaf ⟨3, 2, 0, 0, 0⟩) (.split 0 (.leaf ⟨2, 3, 0, 0, 0⟩)
  (.leaf ⟨2, 3, 0, 0, 0⟩))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked9LRLL : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨0,32⟩, ⟨64,128⟩, ⟨0,64⟩⟩ :=
  ⟨tree9LRLL, by decide +kernel⟩

private def tree9LRLR : Tree :=
  (.split 1 (.split 2 (.leaf ⟨3, 2, 0, 0, 0⟩) (.split 0 (.split 1 (.split 2 (.leaf ⟨1, 1,
  0, 0, 0⟩) (.split 0 (.leaf ⟨11, 13, 0, 0, 0⟩) (.leaf ⟨1, 1, 0, 0, 0⟩))) (.split 2 (.leaf
  ⟨1, 1, 0, 0, 0⟩) (.split 0 (.leaf ⟨5, 6, 0, 0, 0⟩) (.leaf ⟨1, 1, 0, 0, 0⟩)))) (.leaf ⟨7,
  6, 0, 0, 0⟩))) (.leaf ⟨1, 1, 0, 0, 0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked9LRLR : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,64⟩, ⟨64,128⟩, ⟨0,64⟩⟩ :=
  ⟨tree9LRLR, by decide +kernel⟩

private theorem checked9LRL : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨0,64⟩, ⟨64,128⟩, ⟨0,64⟩⟩ :=
  join 0 checked9LRLL checked9LRLR

private def tree9LRRL : Tree :=
  (.split 1 (.split 2 (.split 0 (.leaf ⟨1, 2, 0, 0, 0⟩) (.split 1 (.split 2 (.split 0
  (.leaf ⟨5, 8, 0, 0, 0⟩) (.split 1 (.split 2 (.split 0 (.leaf ⟨2, 3, 0, 0, 0⟩) (.leaf ⟨8,
  11, 0, 0, 0⟩)) (.leaf ⟨34, 49, 0, 0, 0⟩)) (.split 2 (.split 0 (.leaf ⟨2, 3, 0, 0, 0⟩)
  (.leaf ⟨8, 11, 0, 0, 0⟩)) (.leaf ⟨7, 10, 0, 0, 0⟩)))) (.leaf ⟨2, 3, 0, 0, 0⟩)) (.split 2
  (.split 0 (.leaf ⟨3, 5, 0, 0, 0⟩) (.leaf ⟨7, 10, 0, 0, 0⟩)) (.leaf ⟨2, 3, 0, 0, 0⟩))))
  (.leaf ⟨1, 2, 0, 0, 0⟩)) (.leaf ⟨2, 3, 0, 0, 0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked9LRRL : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨0,32⟩, ⟨64,128⟩, ⟨64,128⟩⟩ :=
  ⟨tree9LRRL, by decide +kernel⟩

private def tree9LRRRLLLLLL : Tree :=
  (.split 1 (.split 2 (.split 0 (.leaf ⟨29, 37, 0, 0, 0⟩) (.leaf ⟨37, 44, 0, 0, 0⟩))
  (.split 0 (.leaf ⟨13, 17, 0, 0, 0⟩) (.split 1 (.split 2 (.leaf ⟨108, 131, 0, 0, 0⟩)
  (.leaf ⟨4, 5, 0, 0, 0⟩)) (.leaf ⟨14, 17, 0, 0, 0⟩)))) (.split 2 (.split 0 (.leaf ⟨7, 9,
  0, 0, 0⟩) (.leaf ⟨5, 6, 0, 0, 0⟩)) (.split 0 (.leaf ⟨7, 9, 0, 0, 0⟩) (.leaf ⟨5, 6, 0, 0,
  0⟩))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked9LRRRLLLLLL : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,40⟩, ⟨64,80⟩, ⟨64,80⟩⟩ :=
  ⟨tree9LRRRLLLLLL, by decide +kernel⟩

private def tree9LRRRLLLLLR : Tree :=
  (.split 1 (.split 2 (.split 0 (.leaf ⟨9, 10, 0, 0, 0⟩) (.leaf ⟨33, 34, 0, 0, 0⟩))
  (.split 0 (.split 1 (.split 2 (.split 0 (.leaf ⟨7, 8, 0, 0, 0⟩) (.leaf ⟨9, 10, 0, 0,
  0⟩)) (.leaf ⟨33, 38, 0, 0, 0⟩)) (.leaf ⟨147, 166, 0, 0, 0⟩)) (.split 1 (.split 2 (.leaf
  ⟨19, 20, 0, 0, 0⟩) (.leaf ⟨14, 15, 0, 0, 0⟩)) (.leaf ⟨19, 20, 0, 0, 0⟩)))) (.split 2
  (.split 0 (.leaf ⟨9, 10, 0, 0, 0⟩) (.leaf ⟨1, 1, 0, 0, 0⟩)) (.split 0 (.leaf ⟨8, 9, 0,
  0, 0⟩) (.leaf ⟨49, 51, 0, 0, 0⟩))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked9LRRRLLLLLR : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨40,48⟩, ⟨64,80⟩, ⟨64,80⟩⟩ :=
  ⟨tree9LRRRLLLLLR, by decide +kernel⟩

private theorem checked9LRRRLLLLL : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,48⟩, ⟨64,80⟩, ⟨64,80⟩⟩ :=
  join 0 checked9LRRRLLLLLL checked9LRRRLLLLLR

private def tree9LRRRLLLLR : Tree :=
  (.split 0 (.leaf ⟨29, 38, 0, 0, 0⟩) (.split 1 (.split 2 (.split 0 (.leaf ⟨6, 7, 0, 0,
  0⟩) (.leaf ⟨9, 10, 0, 0, 0⟩)) (.leaf ⟨9, 11, 0, 0, 0⟩)) (.leaf ⟨8, 9, 0, 0, 0⟩)))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked9LRRRLLLLR : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,48⟩, ⟨64,80⟩, ⟨80,96⟩⟩ :=
  ⟨tree9LRRRLLLLR, by decide +kernel⟩

private theorem checked9LRRRLLLL : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,48⟩, ⟨64,80⟩, ⟨64,96⟩⟩ :=
  join 2 checked9LRRRLLLLL checked9LRRRLLLLR

private def tree9LRRRLLLR : Tree :=
  (.split 2 (.split 0 (.leaf ⟨9, 11, 0, 0, 0⟩) (.leaf ⟨18, 19, 0, 0, 0⟩)) (.leaf ⟨5, 6, 0,
  0, 0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked9LRRRLLLR : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,48⟩, ⟨80,96⟩, ⟨64,96⟩⟩ :=
  ⟨tree9LRRRLLLR, by decide +kernel⟩

private theorem checked9LRRRLLL : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,48⟩, ⟨64,96⟩, ⟨64,96⟩⟩ :=
  join 1 checked9LRRRLLLL checked9LRRRLLLR

private def tree9LRRRLLR : Tree :=
  (.split 1 (.split 2 (.split 0 (.split 1 (.split 2 (.leaf ⟨49, 46, 0, 0, 0⟩) (.split 0
  (.leaf ⟨1, 1, 0, 0, 0⟩) (.leaf ⟨14, 13, 0, 0, 0⟩))) (.leaf ⟨50, 47, 0, 0, 0⟩)) (.leaf
  ⟨7, 6, 0, 0, 0⟩)) (.split 0 (.split 1 (.split 2 (.split 0 (.leaf ⟨1, 1, 0, 0, 0⟩) (.leaf
  ⟨20, 19, 0, 0, 0⟩)) (.leaf ⟨1, 1, 0, 0, 0⟩)) (.leaf ⟨1, 1, 0, 0, 0⟩)) (.leaf ⟨8, 7, 0,
  0, 0⟩))) (.leaf ⟨9, 8, 0, 0, 0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked9LRRRLLR : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨48,64⟩, ⟨64,96⟩, ⟨64,96⟩⟩ :=
  ⟨tree9LRRRLLR, by decide +kernel⟩

private theorem checked9LRRRLL : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,64⟩, ⟨64,96⟩, ⟨64,96⟩⟩ :=
  join 0 checked9LRRRLLL checked9LRRRLLR

private def tree9LRRRLR : Tree :=
  (.split 0 (.leaf ⟨2, 3, 0, 0, 0⟩) (.leaf ⟨1, 1, 0, 0, 0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked9LRRRLR : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,64⟩, ⟨64,96⟩, ⟨96,128⟩⟩ :=
  ⟨tree9LRRRLR, by decide +kernel⟩

private theorem checked9LRRRL : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,64⟩, ⟨64,96⟩, ⟨64,128⟩⟩ :=
  join 2 checked9LRRRLL checked9LRRRLR

private def tree9LRRRR : Tree :=
  (.leaf ⟨1, 1, 0, 0, 0⟩)

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked9LRRRR : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,64⟩, ⟨96,128⟩, ⟨64,128⟩⟩ :=
  ⟨tree9LRRRR, by decide +kernel⟩

private theorem checked9LRRR : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨32,64⟩, ⟨64,128⟩, ⟨64,128⟩⟩ :=
  join 1 checked9LRRRL checked9LRRRR

private theorem checked9LRR : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨0,64⟩, ⟨64,128⟩, ⟨64,128⟩⟩ :=
  join 0 checked9LRRL checked9LRRR

private theorem checked9LR : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨0,64⟩, ⟨64,128⟩, ⟨0,128⟩⟩ :=
  join 2 checked9LRL checked9LRR

private theorem checked9L : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨0,64⟩, ⟨0,128⟩, ⟨0,128⟩⟩ :=
  join 1 checked9LL checked9LR

private def tree9R : Tree :=
  (.split 1 (.split 2 (.leaf ⟨3, 2, 0, 0, 0⟩) (.split 0 (.split 1 (.leaf ⟨2, 3, 0, 0, 0⟩)
  (.split 2 (.split 0 (.split 1 (.leaf ⟨1, 1, 0, 0, 0⟩) (.leaf ⟨9, 7, 0, 0, 0⟩)) (.leaf
  ⟨3, 2, 0, 0, 0⟩)) (.split 0 (.leaf ⟨10, 9, 0, 0, 0⟩) (.leaf ⟨3, 2, 0, 0, 0⟩)))) (.split
  1 (.leaf ⟨1, 1, 0, 0, 0⟩) (.leaf ⟨2, 1, 0, 0, 0⟩)))) (.split 2 (.leaf ⟨3, 2, 0, 0, 0⟩)
  (.split 0 (.split 1 (.split 2 (.split 0 (.leaf ⟨4, 3, 0, 0, 0⟩) (.leaf ⟨3, 2, 0, 0, 0⟩))
  (.leaf ⟨9, 7, 0, 0, 0⟩)) (.leaf ⟨3, 2, 0, 0, 0⟩)) (.leaf ⟨2, 1, 0, 0, 0⟩))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked9R : ∃ t, check ⟨false, false, true, true, true⟩ t
    ⟨⟨64,128⟩, ⟨0,128⟩, ⟨0,128⟩⟩ :=
  ⟨tree9R, by decide +kernel⟩

theorem checked9 : ∃ t, check ⟨false, false, true, true, true⟩ t
    root :=
  join 0 checked9L checked9R

private def tree10 : Tree :=
  (.split 0 (.split 1 (.split 2 (.leaf ⟨0, 1, 0, 0, 0⟩) (.leaf ⟨0, 1, 0, 0, 0⟩)) (.split 2
  (.leaf ⟨1, 2, 0, 0, 0⟩) (.leaf ⟨1, 4, 0, 0, 0⟩))) (.split 1 (.leaf ⟨2, 3, 0, 0, 0⟩)
  (.leaf ⟨2, 3, 0, 0, 0⟩)))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
theorem checked10 : ∃ t, check ⟨false, false, true, true, false⟩ t
    root :=
  ⟨tree10, by decide +kernel⟩

private def tree11 : Tree :=
  (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 (.leaf ⟨2, 3, 0, 0, 0⟩) (.leaf ⟨1, 2,
  0, 0, 0⟩)) (.leaf ⟨2, 3, 0, 0, 0⟩)) (.leaf ⟨1, 3, 0, 0, 0⟩)) (.split 2 (.leaf ⟨2, 3, 0,
  0, 0⟩) (.split 0 (.leaf ⟨1, 2, 0, 0, 0⟩) (.leaf ⟨2, 3, 0, 0, 0⟩)))) (.leaf ⟨9, 10, 0, 0,
  0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
theorem checked11 : ∃ t, check ⟨false, false, true, false, true⟩ t
    root :=
  ⟨tree11, by decide +kernel⟩

private def tree12LLLL : Tree :=
  (.split 1 (.split 2 (.leaf ⟨3, 2, 0, 0, 0⟩) (.split 0 (.leaf ⟨1, 4, 0, 0, 0⟩) (.split 1
  (.split 2 (.leaf ⟨1, 1, 0, 0, 0⟩) (.leaf ⟨1, 2, 0, 0, 0⟩)) (.split 2 (.leaf ⟨1, 2, 0, 0,
  0⟩) (.leaf ⟨8, 25, 0, 0, 0⟩))))) (.leaf ⟨1, 10, 0, 0, 0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12LLLL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨0,32⟩, ⟨0,64⟩, ⟨0,64⟩⟩ :=
  ⟨tree12LLLL, by decide +kernel⟩

private def tree12LLLRLL : Tree :=
  (.leaf ⟨2, 1, 0, 0, 0⟩)

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12LLLRLL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨32,64⟩, ⟨0,32⟩, ⟨0,32⟩⟩ :=
  ⟨tree12LLLRLL, by decide +kernel⟩

private def tree12LLLRLRL : Tree :=
  (.split 1 (.leaf ⟨7, 11, 0, 0, 0⟩) (.split 2 (.leaf ⟨2, 3, 0, 0, 0⟩) (.split 0 (.split 1
  (.split 2 (.leaf ⟨6, 13, 0, 0, 0⟩) (.leaf ⟨5, 11, 0, 0, 0⟩)) (.leaf ⟨5, 13, 0, 0, 0⟩))
  (.split 1 (.leaf ⟨35, 61, 0, 0, 0⟩) (.split 2 (.leaf ⟨1, 2, 0, 0, 0⟩) (.split 0 (.leaf
  ⟨6, 13, 0, 0, 0⟩) (.split 1 (.leaf ⟨5, 9, 0, 0, 0⟩) (.leaf ⟨1, 2, 0, 0, 0⟩))))))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12LLLRLRL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨32,48⟩, ⟨0,32⟩, ⟨32,64⟩⟩ :=
  ⟨tree12LLLRLRL, by decide +kernel⟩

private def tree12LLLRLRR : Tree :=
  (.split 1 (.leaf ⟨3, 2, 0, 0, 0⟩) (.split 2 (.leaf ⟨1, 1, 0, 0, 0⟩) (.split 0 (.split 1
  (.leaf ⟨7, 9, 0, 0, 0⟩) (.split 2 (.leaf ⟨2, 3, 0, 0, 0⟩) (.split 0 (.split 1 (.leaf ⟨2,
  3, 0, 0, 0⟩) (.leaf ⟨7, 12, 0, 0, 0⟩)) (.leaf ⟨28, 41, 0, 0, 0⟩)))) (.split 1 (.leaf ⟨1,
  1, 0, 0, 0⟩) (.leaf ⟨35, 43, 0, 0, 0⟩)))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12LLLRLRR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨48,64⟩, ⟨0,32⟩, ⟨32,64⟩⟩ :=
  ⟨tree12LLLRLRR, by decide +kernel⟩

private theorem checked12LLLRLR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨32,64⟩, ⟨0,32⟩, ⟨32,64⟩⟩ :=
  join 0 checked12LLLRLRL checked12LLLRLRR

private theorem checked12LLLRL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨32,64⟩, ⟨0,32⟩, ⟨0,64⟩⟩ :=
  join 2 checked12LLLRLL checked12LLLRLR

private def tree12LLLRRL : Tree :=
  (.leaf ⟨3, 2, 0, 0, 0⟩)

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12LLLRRL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨32,64⟩, ⟨32,64⟩, ⟨0,32⟩⟩ :=
  ⟨tree12LLLRRL, by decide +kernel⟩

private def tree12LLLRRRL : Tree :=
  (.split 1 (.split 2 (.leaf ⟨1, 2, 0, 0, 0⟩) (.split 0 (.leaf ⟨1, 3, 0, 0, 0⟩) (.split 1
  (.leaf ⟨25, 57, 0, 0, 0⟩) (.leaf ⟨1, 3, 0, 0, 0⟩)))) (.leaf ⟨1, 4, 0, 0, 0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12LLLRRRL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨32,48⟩, ⟨32,64⟩, ⟨32,64⟩⟩ :=
  ⟨tree12LLLRRRL, by decide +kernel⟩

private def tree12LLLRRRR : Tree :=
  (.split 1 (.split 2 (.leaf ⟨2, 3, 0, 0, 0⟩) (.split 0 (.split 1 (.split 2 (.leaf ⟨7, 12,
  0, 0, 0⟩) (.split 0 (.leaf ⟨26, 49, 0, 0, 0⟩) (.split 1 (.leaf ⟨5, 8, 0, 0, 0⟩) (.leaf
  ⟨4, 7, 0, 0, 0⟩)))) (.leaf ⟨1, 2, 0, 0, 0⟩)) (.split 1 (.split 2 (.leaf ⟨3, 4, 0, 0, 0⟩)
  (.split 0 (.split 1 (.leaf ⟨5, 7, 0, 0, 0⟩) (.leaf ⟨2, 3, 0, 0, 0⟩)) (.leaf ⟨29, 37, 0,
  0, 0⟩))) (.split 2 (.leaf ⟨2, 3, 0, 0, 0⟩) (.split 0 (.leaf ⟨3, 5, 0, 0, 0⟩) (.leaf ⟨2,
  3, 0, 0, 0⟩)))))) (.leaf ⟨1, 2, 0, 0, 0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12LLLRRRR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨48,64⟩, ⟨32,64⟩, ⟨32,64⟩⟩ :=
  ⟨tree12LLLRRRR, by decide +kernel⟩

private theorem checked12LLLRRR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨32,64⟩, ⟨32,64⟩, ⟨32,64⟩⟩ :=
  join 0 checked12LLLRRRL checked12LLLRRRR

private theorem checked12LLLRR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨32,64⟩, ⟨32,64⟩, ⟨0,64⟩⟩ :=
  join 2 checked12LLLRRL checked12LLLRRR

private theorem checked12LLLR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨32,64⟩, ⟨0,64⟩, ⟨0,64⟩⟩ :=
  join 1 checked12LLLRL checked12LLLRR

private theorem checked12LLL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨0,64⟩, ⟨0,64⟩, ⟨0,64⟩⟩ :=
  join 0 checked12LLLL checked12LLLR

private def tree12LLRL : Tree :=
  (.split 1 (.split 2 (.split 0 (.leaf ⟨1, 3, 0, 0, 0⟩) (.split 1 (.leaf ⟨1, 2, 0, 0, 0⟩)
  (.leaf ⟨1, 3, 0, 0, 0⟩))) (.leaf ⟨1, 3, 0, 0, 0⟩)) (.leaf ⟨1, 4, 0, 0, 0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12LLRL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨0,32⟩, ⟨0,64⟩, ⟨64,128⟩⟩ :=
  ⟨tree12LLRL, by decide +kernel⟩

private def tree12LLRRLLL : Tree :=
  (.split 1 (.leaf ⟨2, 3, 0, 0, 0⟩) (.split 2 (.split 0 (.split 1 (.leaf ⟨6, 13, 0, 0, 0⟩)
  (.leaf ⟨5, 13, 0, 0, 0⟩)) (.split 1 (.leaf ⟨7, 12, 0, 0, 0⟩) (.split 2 (.split 0 (.leaf
  ⟨6, 13, 0, 0, 0⟩) (.split 1 (.leaf ⟨5, 9, 0, 0, 0⟩) (.leaf ⟨1, 2, 0, 0, 0⟩))) (.leaf ⟨7,
  13, 0, 0, 0⟩)))) (.leaf ⟨1, 2, 0, 0, 0⟩)))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12LLRRLLL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨32,48⟩, ⟨0,32⟩, ⟨64,96⟩⟩ :=
  ⟨tree12LLRRLLL, by decide +kernel⟩

private def tree12LLRRLLR : Tree :=
  (.split 1 (.leaf ⟨1, 1, 0, 0, 0⟩) (.split 2 (.split 0 (.split 1 (.leaf ⟨7, 9, 0, 0, 0⟩)
  (.split 2 (.split 0 (.split 1 (.leaf ⟨2, 3, 0, 0, 0⟩) (.leaf ⟨7, 12, 0, 0, 0⟩)) (.leaf
  ⟨13, 19, 0, 0, 0⟩)) (.split 0 (.leaf ⟨5, 8, 0, 0, 0⟩) (.leaf ⟨2, 3, 0, 0, 0⟩)))) (.split
  1 (.leaf ⟨1, 1, 0, 0, 0⟩) (.split 2 (.split 0 (.leaf ⟨7, 9, 0, 0, 0⟩) (.leaf ⟨8, 9, 0,
  0, 0⟩)) (.leaf ⟨5, 6, 0, 0, 0⟩)))) (.split 0 (.leaf ⟨2, 3, 0, 0, 0⟩) (.leaf ⟨6, 7, 0, 0,
  0⟩))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12LLRRLLR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨48,64⟩, ⟨0,32⟩, ⟨64,96⟩⟩ :=
  ⟨tree12LLRRLLR, by decide +kernel⟩

private theorem checked12LLRRLL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨32,64⟩, ⟨0,32⟩, ⟨64,96⟩⟩ :=
  join 0 checked12LLRRLLL checked12LLRRLLR

private def tree12LLRRLR : Tree :=
  (.leaf ⟨2, 3, 0, 0, 0⟩)

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12LLRRLR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨32,64⟩, ⟨0,32⟩, ⟨96,128⟩⟩ :=
  ⟨tree12LLRRLR, by decide +kernel⟩

private theorem checked12LLRRL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨32,64⟩, ⟨0,32⟩, ⟨64,128⟩⟩ :=
  join 2 checked12LLRRLL checked12LLRRLR

private def tree12LLRRRLL : Tree :=
  (.split 1 (.split 2 (.split 0 (.leaf ⟨1, 3, 0, 0, 0⟩) (.split 1 (.split 2 (.leaf ⟨13,
  29, 0, 0, 0⟩) (.leaf ⟨6, 13, 0, 0, 0⟩)) (.leaf ⟨1, 3, 0, 0, 0⟩))) (.leaf ⟨1, 2, 0, 0,
  0⟩)) (.leaf ⟨1, 4, 0, 0, 0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12LLRRRLL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨32,48⟩, ⟨32,64⟩, ⟨64,96⟩⟩ :=
  ⟨tree12LLRRRLL, by decide +kernel⟩

private def tree12LLRRRLRLLL : Tree :=
  (.split 1 (.split 2 (.split 0 (.split 1 (.leaf ⟨6, 11, 0, 0, 0⟩) (.leaf ⟨1, 2, 0, 0,
  0⟩)) (.split 1 (.split 2 (.split 0 (.leaf ⟨3, 5, 0, 0, 0⟩) (.leaf ⟨2, 3, 0, 0, 0⟩))
  (.leaf ⟨19, 30, 0, 0, 0⟩)) (.leaf ⟨7, 12, 0, 0, 0⟩))) (.split 0 (.leaf ⟨6, 11, 0, 0, 0⟩)
  (.split 1 (.leaf ⟨7, 11, 0, 0, 0⟩) (.leaf ⟨3, 5, 0, 0, 0⟩)))) (.leaf ⟨25, 48, 0, 0, 0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12LLRRRLRLLL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨48,56⟩, ⟨32,48⟩, ⟨64,80⟩⟩ :=
  ⟨tree12LLRRRLRLLL, by decide +kernel⟩

private def tree12LLRRRLRLLRL : Tree :=
  (.split 2 (.split 0 (.split 1 (.split 2 (.leaf ⟨23, 32, 0, 0, 0⟩) (.split 0 (.leaf ⟨7,
  10, 0, 0, 0⟩) (.leaf ⟨3, 4, 0, 0, 0⟩))) (.split 2 (.leaf ⟨149, 222, 0, 0, 0⟩) (.split 0
  (.leaf ⟨2, 3, 0, 0, 0⟩) (.leaf ⟨7, 10, 0, 0, 0⟩)))) (.split 1 (.leaf ⟨9, 11, 0, 0, 0⟩)
  (.split 2 (.leaf ⟨33, 43, 0, 0, 0⟩) (.split 0 (.leaf ⟨3, 4, 0, 0, 0⟩) (.leaf ⟨4, 5, 0,
  0, 0⟩))))) (.split 0 (.split 1 (.leaf ⟨8, 11, 0, 0, 0⟩) (.leaf ⟨31, 45, 0, 0, 0⟩))
  (.split 1 (.leaf ⟨5, 6, 0, 0, 0⟩) (.split 2 (.split 0 (.leaf ⟨3, 4, 0, 0, 0⟩) (.leaf ⟨9,
  11, 0, 0, 0⟩)) (.leaf ⟨4, 5, 0, 0, 0⟩)))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12LLRRRLRLLRL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨56,64⟩, ⟨32,40⟩, ⟨64,80⟩⟩ :=
  ⟨tree12LLRRRLRLLRL, by decide +kernel⟩

private def tree12LLRRRLRLLRR : Tree :=
  (.split 2 (.split 0 (.leaf ⟨5, 8, 0, 0, 0⟩) (.split 1 (.leaf ⟨8, 11, 0, 0, 0⟩) (.leaf
  ⟨2, 3, 0, 0, 0⟩))) (.split 0 (.leaf ⟨7, 11, 0, 0, 0⟩) (.split 1 (.split 2 (.split 0
  (.leaf ⟨5, 7, 0, 0, 0⟩) (.leaf ⟨3, 4, 0, 0, 0⟩)) (.leaf ⟨3, 4, 0, 0, 0⟩)) (.leaf ⟨2, 3,
  0, 0, 0⟩))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12LLRRRLRLLRR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨56,64⟩, ⟨40,48⟩, ⟨64,80⟩⟩ :=
  ⟨tree12LLRRRLRLLRR, by decide +kernel⟩

private theorem checked12LLRRRLRLLR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨56,64⟩, ⟨32,48⟩, ⟨64,80⟩⟩ :=
  join 1 checked12LLRRRLRLLRL checked12LLRRRLRLLRR

private theorem checked12LLRRRLRLL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨48,64⟩, ⟨32,48⟩, ⟨64,80⟩⟩ :=
  join 0 checked12LLRRRLRLLL checked12LLRRRLRLLR

private def tree12LLRRRLRLR : Tree :=
  (.split 0 (.leaf ⟨19, 32, 0, 0, 0⟩) (.split 1 (.split 2 (.split 0 (.leaf ⟨8, 11, 0, 0,
  0⟩) (.leaf ⟨9, 11, 0, 0, 0⟩)) (.leaf ⟨7, 9, 0, 0, 0⟩)) (.split 2 (.split 0 (.leaf ⟨2, 3,
  0, 0, 0⟩) (.leaf ⟨3, 4, 0, 0, 0⟩)) (.leaf ⟨2, 3, 0, 0, 0⟩))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12LLRRRLRLR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨48,64⟩, ⟨32,48⟩, ⟨80,96⟩⟩ :=
  ⟨tree12LLRRRLRLR, by decide +kernel⟩

private theorem checked12LLRRRLRL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨48,64⟩, ⟨32,48⟩, ⟨64,96⟩⟩ :=
  join 2 checked12LLRRRLRLL checked12LLRRRLRLR

private def tree12LLRRRLRR : Tree :=
  (.split 2 (.split 0 (.leaf ⟨1, 2, 0, 0, 0⟩) (.leaf ⟨7, 12, 0, 0, 0⟩)) (.leaf ⟨5, 9, 0,
  0, 0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12LLRRRLRR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨48,64⟩, ⟨48,64⟩, ⟨64,96⟩⟩ :=
  ⟨tree12LLRRRLRR, by decide +kernel⟩

private theorem checked12LLRRRLR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨48,64⟩, ⟨32,64⟩, ⟨64,96⟩⟩ :=
  join 1 checked12LLRRRLRL checked12LLRRRLRR

private theorem checked12LLRRRL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨32,64⟩, ⟨32,64⟩, ⟨64,96⟩⟩ :=
  join 0 checked12LLRRRLL checked12LLRRRLR

private def tree12LLRRRR : Tree :=
  (.leaf ⟨7, 12, 0, 0, 0⟩)

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12LLRRRR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨32,64⟩, ⟨32,64⟩, ⟨96,128⟩⟩ :=
  ⟨tree12LLRRRR, by decide +kernel⟩

private theorem checked12LLRRR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨32,64⟩, ⟨32,64⟩, ⟨64,128⟩⟩ :=
  join 2 checked12LLRRRL checked12LLRRRR

private theorem checked12LLRR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨32,64⟩, ⟨0,64⟩, ⟨64,128⟩⟩ :=
  join 1 checked12LLRRL checked12LLRRR

private theorem checked12LLR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨0,64⟩, ⟨0,64⟩, ⟨64,128⟩⟩ :=
  join 0 checked12LLRL checked12LLRR

private theorem checked12LL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨0,64⟩, ⟨0,64⟩, ⟨0,128⟩⟩ :=
  join 2 checked12LLL checked12LLR

private def tree12LR : Tree :=
  (.split 2 (.leaf ⟨1, 4, 0, 0, 0⟩) (.leaf ⟨0, 1, 0, 0, 0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12LR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨0,64⟩, ⟨64,128⟩, ⟨0,128⟩⟩ :=
  ⟨tree12LR, by decide +kernel⟩

private theorem checked12L : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨0,64⟩, ⟨0,128⟩, ⟨0,128⟩⟩ :=
  join 1 checked12LL checked12LR

private def tree12RLL : Tree :=
  (.split 0 (.split 1 (.split 2 (.leaf ⟨2, 1, 0, 0, 0⟩) (.split 0 (.leaf ⟨8, 7, 0, 0, 0⟩)
  (.leaf ⟨2, 1, 0, 0, 0⟩))) (.split 2 (.leaf ⟨3, 1, 0, 0, 0⟩) (.split 0 (.split 1 (.split
  2 (.leaf ⟨3, 2, 0, 0, 0⟩) (.split 0 (.split 1 (.split 2 (.leaf ⟨1, 1, 0, 0, 0⟩) (.split
  0 (.leaf ⟨8, 9, 0, 0, 0⟩) (.leaf ⟨1, 1, 0, 0, 0⟩))) (.leaf ⟨6, 7, 0, 0, 0⟩)) (.leaf ⟨8,
  7, 0, 0, 0⟩))) (.leaf ⟨5, 6, 0, 0, 0⟩)) (.leaf ⟨3, 2, 0, 0, 0⟩)))) (.leaf ⟨3, 1, 0, 0,
  0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12RLL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨64,128⟩, ⟨0,64⟩, ⟨0,64⟩⟩ :=
  ⟨tree12RLL, by decide +kernel⟩

private def tree12RLRLL : Tree :=
  (.split 2 (.split 0 (.split 1 (.leaf ⟨3, 2, 0, 0, 0⟩) (.split 2 (.split 0 (.leaf ⟨1, 1,
  0, 0, 0⟩) (.leaf ⟨3, 2, 0, 0, 0⟩)) (.leaf ⟨7, 6, 0, 0, 0⟩))) (.leaf ⟨2, 1, 0, 0, 0⟩))
  (.leaf ⟨1, 1, 0, 0, 0⟩))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12RLRLL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨64,96⟩, ⟨0,32⟩, ⟨64,128⟩⟩ :=
  ⟨tree12RLRLL, by decide +kernel⟩

private def tree12RLRLRLLLLLL : Tree :=
  (.split 2 (.split 0 (.split 1 (.leaf ⟨9, 10, 0, 0, 0⟩) (.split 2 (.leaf ⟨7, 8, 0, 0, 0⟩)
  (.leaf ⟨38, 43, 0, 0, 0⟩))) (.leaf ⟨1, 1, 0, 0, 0⟩)) (.split 0 (.split 1 (.leaf ⟨17, 18,
  0, 0, 0⟩) (.split 2 (.split 0 (.leaf ⟨6, 7, 0, 0, 0⟩) (.leaf ⟨9, 10, 0, 0, 0⟩)) (.leaf
  ⟨9, 10, 0, 0, 0⟩))) (.leaf ⟨1, 1, 0, 0, 0⟩)))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12RLRLRLLLLLL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨64,72⟩, ⟨32,40⟩, ⟨64,80⟩⟩ :=
  ⟨tree12RLRLRLLLLLL, by decide +kernel⟩

private def tree12RLRLRLLLLLR : Tree :=
  (.split 2 (.split 0 (.split 1 (.split 2 (.leaf ⟨9, 11, 0, 0, 0⟩) (.split 0 (.leaf ⟨4, 5,
  0, 0, 0⟩) (.leaf ⟨6, 7, 0, 0, 0⟩))) (.leaf ⟨7, 9, 0, 0, 0⟩)) (.split 1 (.leaf ⟨18, 19,
  0, 0, 0⟩) (.leaf ⟨8, 9, 0, 0, 0⟩))) (.split 0 (.split 1 (.split 2 (.split 0 (.leaf ⟨9,
  11, 0, 0, 0⟩) (.leaf ⟨7, 8, 0, 0, 0⟩)) (.split 0 (.leaf ⟨9, 11, 0, 0, 0⟩) (.leaf ⟨7, 8,
  0, 0, 0⟩))) (.leaf ⟨4, 5, 0, 0, 0⟩)) (.split 1 (.split 2 (.split 0 (.leaf ⟨41, 44, 0, 0,
  0⟩) (.leaf ⟨1, 1, 0, 0, 0⟩)) (.split 0 (.leaf ⟨15, 16, 0, 0, 0⟩) (.leaf ⟨1, 1, 0, 0,
  0⟩))) (.leaf ⟨31, 34, 0, 0, 0⟩))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12RLRLRLLLLLR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨64,72⟩, ⟨40,48⟩, ⟨64,80⟩⟩ :=
  ⟨tree12RLRLRLLLLLR, by decide +kernel⟩

private theorem checked12RLRLRLLLLL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨64,72⟩, ⟨32,48⟩, ⟨64,80⟩⟩ :=
  join 1 checked12RLRLRLLLLLL checked12RLRLRLLLLLR

private def tree12RLRLRLLLLR : Tree :=
  (.split 1 (.leaf ⟨49, 41, 0, 0, 0⟩) (.split 2 (.split 0 (.leaf ⟨41, 39, 0, 0, 0⟩) (.leaf
  ⟨6, 5, 0, 0, 0⟩)) (.split 0 (.split 1 (.leaf ⟨12, 11, 0, 0, 0⟩) (.leaf ⟨26, 25, 0, 0,
  0⟩)) (.leaf ⟨6, 5, 0, 0, 0⟩))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12RLRLRLLLLR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨72,80⟩, ⟨32,48⟩, ⟨64,80⟩⟩ :=
  ⟨tree12RLRLRLLLLR, by decide +kernel⟩

private theorem checked12RLRLRLLLL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨64,80⟩, ⟨32,48⟩, ⟨64,80⟩⟩ :=
  join 0 checked12RLRLRLLLLL checked12RLRLRLLLLR

private def tree12RLRLRLLLR : Tree :=
  (.split 0 (.split 1 (.split 2 (.split 0 (.leaf ⟨9, 10, 0, 0, 0⟩) (.leaf ⟨1, 1, 0, 0,
  0⟩)) (.leaf ⟨1, 1, 0, 0, 0⟩)) (.split 2 (.split 0 (.split 1 (.leaf ⟨6, 7, 0, 0, 0⟩)
  (.leaf ⟨9, 11, 0, 0, 0⟩)) (.split 1 (.leaf ⟨42, 43, 0, 0, 0⟩) (.leaf ⟨12, 13, 0, 0,
  0⟩))) (.leaf ⟨39, 43, 0, 0, 0⟩))) (.split 1 (.leaf ⟨6, 5, 0, 0, 0⟩) (.split 2 (.split 0
  (.split 1 (.leaf ⟨10, 9, 0, 0, 0⟩) (.leaf ⟨21, 20, 0, 0, 0⟩)) (.leaf ⟨6, 5, 0, 0, 0⟩))
  (.split 0 (.leaf ⟨10, 9, 0, 0, 0⟩) (.leaf ⟨6, 5, 0, 0, 0⟩)))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12RLRLRLLLR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨64,80⟩, ⟨32,48⟩, ⟨80,96⟩⟩ :=
  ⟨tree12RLRLRLLLR, by decide +kernel⟩

private theorem checked12RLRLRLLL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨64,80⟩, ⟨32,48⟩, ⟨64,96⟩⟩ :=
  join 2 checked12RLRLRLLLL checked12RLRLRLLLR

private def tree12RLRLRLLR : Tree :=
  (.split 2 (.split 0 (.split 1 (.split 2 (.leaf ⟨7, 9, 0, 0, 0⟩) (.leaf ⟨4, 5, 0, 0, 0⟩))
  (.leaf ⟨2, 3, 0, 0, 0⟩)) (.split 1 (.split 2 (.leaf ⟨1, 1, 0, 0, 0⟩) (.split 0 (.leaf
  ⟨1, 1, 0, 0, 0⟩) (.leaf ⟨10, 9, 0, 0, 0⟩))) (.leaf ⟨1, 1, 0, 0, 0⟩))) (.split 0 (.leaf
  ⟨30, 37, 0, 0, 0⟩) (.split 1 (.split 2 (.split 0 (.leaf ⟨1, 1, 0, 0, 0⟩) (.leaf ⟨9, 8,
  0, 0, 0⟩)) (.split 0 (.leaf ⟨1, 1, 0, 0, 0⟩) (.leaf ⟨9, 8, 0, 0, 0⟩))) (.leaf ⟨1, 1, 0,
  0, 0⟩))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12RLRLRLLR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨64,80⟩, ⟨48,64⟩, ⟨64,96⟩⟩ :=
  ⟨tree12RLRLRLLR, by decide +kernel⟩

private theorem checked12RLRLRLL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨64,80⟩, ⟨32,64⟩, ⟨64,96⟩⟩ :=
  join 1 checked12RLRLRLLL checked12RLRLRLLR

private def tree12RLRLRLR : Tree :=
  (.split 1 (.split 2 (.split 0 (.split 1 (.leaf ⟨3, 2, 0, 0, 0⟩) (.leaf ⟨7, 5, 0, 0, 0⟩))
  (.leaf ⟨2, 1, 0, 0, 0⟩)) (.split 0 (.split 1 (.leaf ⟨3, 2, 0, 0, 0⟩) (.split 2 (.split 0
  (.leaf ⟨11, 8, 0, 0, 0⟩) (.leaf ⟨3, 2, 0, 0, 0⟩)) (.leaf ⟨10, 7, 0, 0, 0⟩))) (.leaf ⟨9,
  5, 0, 0, 0⟩))) (.split 2 (.split 0 (.leaf ⟨46, 35, 0, 0, 0⟩) (.leaf ⟨5, 3, 0, 0, 0⟩))
  (.split 0 (.split 1 (.split 2 (.split 0 (.leaf ⟨9, 7, 0, 0, 0⟩) (.leaf ⟨3, 2, 0, 0, 0⟩))
  (.leaf ⟨35, 26, 0, 0, 0⟩)) (.leaf ⟨1, 1, 0, 0, 0⟩)) (.leaf ⟨5, 3, 0, 0, 0⟩))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12RLRLRLR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨80,96⟩, ⟨32,64⟩, ⟨64,96⟩⟩ :=
  ⟨tree12RLRLRLR, by decide +kernel⟩

private theorem checked12RLRLRL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨64,96⟩, ⟨32,64⟩, ⟨64,96⟩⟩ :=
  join 0 checked12RLRLRLL checked12RLRLRLR

private def tree12RLRLRR : Tree :=
  (.split 0 (.split 1 (.split 2 (.split 0 (.leaf ⟨1, 1, 0, 0, 0⟩) (.leaf ⟨10, 9, 0, 0,
  0⟩)) (.leaf ⟨2, 3, 0, 0, 0⟩)) (.split 2 (.split 0 (.leaf ⟨2, 3, 0, 0, 0⟩) (.leaf ⟨1, 1,
  0, 0, 0⟩)) (.leaf ⟨2, 3, 0, 0, 0⟩))) (.split 1 (.leaf ⟨35, 23, 0, 0, 0⟩) (.split 2
  (.split 0 (.leaf ⟨9, 7, 0, 0, 0⟩) (.leaf ⟨3, 2, 0, 0, 0⟩)) (.leaf ⟨2, 3, 0, 0, 0⟩))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12RLRLRR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨64,96⟩, ⟨32,64⟩, ⟨96,128⟩⟩ :=
  ⟨tree12RLRLRR, by decide +kernel⟩

private theorem checked12RLRLR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨64,96⟩, ⟨32,64⟩, ⟨64,128⟩⟩ :=
  join 2 checked12RLRLRL checked12RLRLRR

private theorem checked12RLRL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨64,96⟩, ⟨0,64⟩, ⟨64,128⟩⟩ :=
  join 1 checked12RLRLL checked12RLRLR

private def tree12RLRR : Tree :=
  (.split 1 (.leaf ⟨3, 1, 0, 0, 0⟩) (.split 2 (.split 0 (.split 1 (.leaf ⟨7, 3, 0, 0, 0⟩)
  (.leaf ⟨2, 1, 0, 0, 0⟩)) (.leaf ⟨4, 1, 0, 0, 0⟩)) (.split 0 (.split 1 (.leaf ⟨2, 1, 0,
  0, 0⟩) (.leaf ⟨2, 1, 0, 0, 0⟩)) (.leaf ⟨4, 1, 0, 0, 0⟩))))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12RLRR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨96,128⟩, ⟨0,64⟩, ⟨64,128⟩⟩ :=
  ⟨tree12RLRR, by decide +kernel⟩

private theorem checked12RLR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨64,128⟩, ⟨0,64⟩, ⟨64,128⟩⟩ :=
  join 0 checked12RLRL checked12RLRR

private theorem checked12RL : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨64,128⟩, ⟨0,64⟩, ⟨0,128⟩⟩ :=
  join 2 checked12RLL checked12RLR

private def tree12RR : Tree :=
  (.split 2 (.leaf ⟨1, 1, 0, 0, 0⟩) (.split 0 (.leaf ⟨7, 9, 0, 0, 0⟩) (.leaf ⟨3, 2, 0, 0,
  0⟩)))

set_option maxHeartbeats 8000000 in
-- Check every coefficient on this part of the subdivision.
private theorem checked12RR : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨64,128⟩, ⟨64,128⟩, ⟨0,128⟩⟩ :=
  ⟨tree12RR, by decide +kernel⟩

private theorem checked12R : ∃ t, check ⟨false, false, true, false, false⟩ t
    ⟨⟨64,128⟩, ⟨0,128⟩, ⟨0,128⟩⟩ :=
  join 1 checked12RL checked12RR

theorem checked12 : ∃ t, check ⟨false, false, true, false, false⟩ t
    root :=
  join 0 checked12L checked12R

end SquarePacking.CubePacking.Seventeen.FaceTest
