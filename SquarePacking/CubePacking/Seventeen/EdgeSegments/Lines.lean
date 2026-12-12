module

public import SquarePacking.CubePacking.Seventeen.EdgeSegments.Small
public import SquarePacking.CubePacking.Seventeen.EdgeSegments.Large
public import SquarePacking.CubePacking.SideThree.Transverse

/-! # A single shifted mark forces all three segments -/

@[expose] public section
-- These external cover assumptions have no global instances.
set_option linter.concreteInstances false

namespace SquarePacking.CubePacking.Seventeen.EdgeSegments

open TwentyTwo Transverse

noncomputable section
open Nineteen Patch

variable {q : UnitCube} (C : Chart q) {s : View} {v : Vertex} {i : Direction}

theorem unique_direction (hl : (light q).card = 1)
    (rep : represents q s (.inr (v, i))) {w : Vertex} {j : Direction}
    (hm : shifted w j ∈ q.closedTile) : j = permute s i := by
  have he := Finset.card_le_one.mp hl.le (.inr (w, j)) (mem_light.mpr hm)
    (.inr (cornerAt s v, permute s i)) (mem_light.mpr rep.1)
  exact congrArg Prod.snd (Sum.inr.inj he)

theorem low (hq : q.closedTile ⊆ container 3) (hl : (light q).card = 1)
    (rep : represents q s (.inr (v, i))) (hy : C.y < 2 / 5) : C.SplitRange := by
  have o := C.ordered hq
  have hx := C.outer hq (by omega) rep hy.le
  have ha := o.miss_disk hx.le fun h => rep.2.2.1 _ (C.on_face h)
  have hb : (437 / 1000 : ℝ) ^ 2 < (C.y - 1 / 2) ^ 2 + (C.z - 3 / 5) ^ 2 := by
    by_contra! he
    obtain ⟨j, hj, hs⟩ := C.other_shift hq hx.le he (permute s i)
    exact hj (unique_direction hl rep hs)
  obtain ⟨h, hz⟩ := Chart.disk_bounds o.pos o.zy hy.le ha hb
  exact ⟨hx, h, hy, hz, ha, hb⟩

private theorem lines_small [EdgeSegments.Cover] (hq : q.closedTile ⊆ container 3)
    (rep : represents q s (.inr (v, i))) (r : C.SplitRange)
    (hs : ¬Inside C.matrix (C.x - 3 / 5) (C.y - 1 / 2) (C.z - 3 / 5)) :
    Lines C.matrix C.x C.y C.z := by
  have o := C.ordered hq
  have hf : ¬Inside C.matrix (C.x - 1 / 2) C.y C.z := fun h => rep.2.2.1 _ (C.on_face h)
  have a := C.transverse_lower o r hf
  have b := Patch.margin_bounds o.frame 0
  have h : Evidence C.matrix (C.x - 1 / 2) C.y C.z := by
    refine ⟨o.frame, ⟨?_, ?_, ?_⟩, by linarith only [o.wallX], ?_, ?_⟩
    · constructor <;> linarith only [o.wallX, a, b.2]
    · constructor <;> linarith only [r.lower, r.upper]
    · constructor <;> linarith only [o.pos, r.low]
    · simpa only [abs_of_nonneg o.pos] using miss_of_outside hf
    · rw [show C.x - 1 / 2 - 1 / 10 = C.x - 3 / 5 by ring, ← abs_of_nonneg
        (show 0 ≤ 3 / 5 - C.z by linarith only [r.low]), abs_sub_comm]
      exact miss_of_outside hs
  have zero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 10) := ⟨le_rfl, by norm_num⟩
  have one : (1 / 10 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 10) := ⟨by norm_num, le_rfl⟩
  constructor
  · intro t ht
    simpa only [sub_zero] using small h r.shift zero zero (t := t) (by linarith)
  · intro t ht
    simpa only [sub_zero, show C.x - 1 / 2 - 1 / 10 = C.x - 3 / 5 by ring] using
      small h r.shift one zero ht
  · intro t ht
    simpa only [sub_zero, show C.y - 1 / 2 - 1 / 10 = C.y - 3 / 5 by ring] using
      small h r.shift zero one ht

theorem lines [EdgeSegments.Cover] [Patch.Oblique.Certificate]
    (hq : q.closedTile ⊆ container 3) (hl : (light q).card = 1)
    (rep : represents q s (.inr (v, i))) :
    C.p 2 = permute s i ∧ (C.v = cornerAt s v ∨ C.v = cornerAt s (other v i)) ∧
    Lines C.matrix C.x C.y C.z := by
  have o := C.ordered hq
  have one := @unique_direction q s v i hl rep
  have hm : ¬OtherShifts C.matrix C.x C.y C.z := by
    intro h
    have h₀ := one (w := C.v) (j := C.p 0) (C.mem _ (by simpa using h.1))
    have h₁ := one (w := C.v) (j := C.p 1) (C.mem _ (by simpa using h.2))
    exact C.p.injective.ne (by decide : (0 : Direction) ≠ 1) (h₀.trans h₁.symm)
  have bound : 0 < C.y ∧ C.z < C.y := by
    rcases lt_or_ge C.y (2 / 5) with hy | hy
    · have r := low C hq hl rep hy
      constructor <;> linarith only [r.low, r.lower]
    · have hz := height o hy (C.height_lt hq (by omega)).le hm
      constructor <;> linarith
  have hp : C.p 2 = permute s i := by
    have h := C.height_eq rep
    obtain ⟨k,hk⟩ := C.p.surjective (permute s i)
    rw [← hk, ← C.positive] at h
    rw [← hk]
    fin_cases k
    · exact (bound.2.not_ge (o.yx.trans_eq (show C.z = C.x from h).symm)).elim
    · exact (bound.2.ne (show C.z = C.y from h)).elim
    · rfl
  refine ⟨hp, C.vertex_of_transverse rep ?_, ?_⟩
  · intro j hj
    obtain ⟨k,rfl⟩ := C.p.surjective j
    fin_cases k
    · exact bound.1.trans_le o.yx
    · exact bound.1
    · exact (hj hp).elim
  have a : ¬Inside C.matrix (C.x - 3 / 5) (C.y - 1 / 2) (C.z - 3 / 5) := by
    intro hs
    have he := one (w := C.v) (j := C.p 1) (C.mem _ (by simpa using hs))
    exact C.p.injective.ne (by decide : (1 : Direction) ≠ 2) (he.trans hp.symm)
  rcases lt_or_ge C.y (2 / 5) with hy | hy
  · exact lines_small C hq rep (low C hq hl rep hy) a
  apply large o hy (height o hy (C.height_lt hq (by omega)).le hm).le a
  intro hs
  have he := one (w := C.v) (j := C.p 0) (C.mem _ (by simpa using hs))
  exact C.p.injective.ne (by decide : (0 : Direction) ≠ 2) (he.trans hp.symm)

end

end SquarePacking.CubePacking.Seventeen.EdgeSegments
