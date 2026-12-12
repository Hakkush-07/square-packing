module

public import SquarePacking.Piercing.Eleven.Eliminate

/-! # Choosing a repeated violation inside the grid

Choose a violated intrinsic axis at the nearest vertex and at each of its
three axial neighbours. The three neighbours must use distinct axes. The
nearest vertex must therefore repeat one of them.
-/

@[expose] public section
noncomputable section
open SquarePacking.CubePacking.TwentyTwo
namespace SquarePacking.Piercing.Eleven

private theorem order {i j k : Axis} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    ∃ p : Equiv.Perm Axis, p 0 = i ∧ p 1 = j ∧ p 2 = k := by
  let p : Axis → Axis := ![i, j, k]
  have inj : Function.Injective p := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [p, hij, hjk, hki, hij.symm, hjk.symm, hki.symm]
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj), rfl, rfl, rfl⟩

private def projection (R : Mat) (v : Axis → ℝ) (j : Axis) : ℝ := ∑ i, R i j * v i

private theorem permute (R : Mat) (v : Axis → ℝ) (p : Equiv.Perm Axis) (j : Axis) :
    projection R v j = slab (R.submatrix p (Equiv.refl Axis)) (v (p 0)) (v (p 1)) (v (p 2)) j := by
  unfold projection
  rw [← Equiv.sum_comp p, Fin.sum_univ_three]
  rfl

private def nearest (C : Axis → ℝ) (i : Axis) := C i + 0.354

private def neighbor (C : Axis → ℝ) (k i : Axis) :=
  if i = k then C i - 0.354 else C i + 0.354

private theorem sum_or_difference {u v : ℝ} (hu : 1 / 2 < |u|) (hv : 1 / 2 < |v|) :
    1 < |u + v| ∨ 1 < |u - v| := by
  by_contra! h
  have hs := abs_le.mp h.1
  have hd := abs_le.mp h.2
  rcases lt_abs.mp hu with a | a <;> rcases lt_abs.mp hv with b | b <;>
    linarith only [a, b, hs, hd]

/-- In any order of the physical coordinates, axial repetitions and opposite
violations are excluded by the diagonal tests. A same-side repetition between
two neighbours would place the centre too close to a marked face midpoint. -/
theorem select_inner {R : Mat} {C : Axis → ℝ} (hr : IsFrame R)
    (miss : ∀ p : Equiv.Perm Axis,
      Miss (R.submatrix p (Equiv.refl Axis)) (C (p 0)) (C (p 1)) (C (p 2)))
    (hc : ∀ i, -0.354 ≤ C i ∧ C i ≤ 0) : False := by
  have missed (v : Axis → ℝ) (hv : ∀ i, |C i - v i| = 0.354) :
      ∃ j, 1 / 2 < |projection R v j| := by
    have hm := (miss (Equiv.refl Axis)).corners _ _ _ (hv 0) (hv 1) (hv 2)
    simpa [Inside, projection, Fin.sum_univ_three] using hm
  obtain ⟨j, hj⟩ := missed (nearest C) (by intro i; simp [nearest]; norm_num)
  choose f hf using fun i => missed (neighbor C i) (by
    intro k
    unfold neighbor
    split <;> simp <;> norm_num)
  have away (p : Equiv.Perm Axis) (hx : C (p 0) + 0.354 ≤ 0.01)
      (hy : 0.344 ≤ C (p 1) + 0.354) (hz : 0.344 ≤ C (p 2) + 0.354) : False := by
    apply (miss p).away (hr.reindex _ _)
    · exact abs_le.mpr ⟨by linarith only [(hc (p 0)).1], hx⟩
    · rw [abs_le]
      constructor <;> linarith only [hy, (hc (p 1)).2]
    · rw [abs_le]
      constructor <;> linarith only [hz, (hc (p 2)).2]
  have lo (i : Axis) : 0 ≤ C i + 0.354 := by linarith only [(hc i).1]
  have hi (i : Axis) : C i + 0.354 ≤ 0.354 := by linarith only [(hc i).2]
  have inj : Function.Injective f := by
    intro i k he
    by_contra ne
    obtain ⟨l, hkl, hli⟩ := remaining_axis ne
    have ha := hf i
    have hb := hf k
    rw [← he] at hb
    rcases sum_or_difference ha hb with same | different
    · obtain ⟨p, h₀, h₁, _⟩ := order ne hkl hli
      have hmiss := (miss p).corners (-0.354) (-0.354) (-0.354)
        (by norm_num) (by norm_num) (by norm_num)
      simp only [sub_neg_eq_add] at hmiss
      have sub (a : ℝ) : a + 0.354 - 0.708 = a - 0.354 := by ring
      have h := neighbors_same (hr.reindex p (Equiv.refl Axis)) (lo (p 0)) (hi (p 0))
        (lo (p 1)) (hi (p 1)) (lo (p 2)) (hi (p 2)) hmiss (f i) (by
          rw [sub, sub]
          rw [permute R _ p, permute R _ p] at same
          simpa [neighbor, ← h₀, ← h₁] using same)
      rcases h with ⟨hx, hy, hz⟩ | ⟨hy, hx, hz⟩
      · exact away p hx hy hz
      · exact away ((Equiv.swap 0 1).trans p) hy hx hz
    · obtain ⟨p, _, h₁, h₂⟩ := order hli ne hkl
      rw [permute R _ p] at ha hb
      rw [permute R _ p, permute R _ p] at different
      have size (j) : |C j| ≤ 0.354 := abs_le.mpr ⟨(hc j).1, (hc j).2.trans (by norm_num)⟩
      have offset : |C (p 0) + 0.354| ≤ 0.708 := by
        rw [abs_of_nonneg (lo _)]
        exact (hi _).trans (by norm_num)
      apply (miss p).opposite_other (hr.reindex _ _) (.inl ⟨size _, offset⟩)
        (size _) (size _) (f i)
      · simpa [neighbor, ← h₁] using ha
      · simpa [neighbor, ← h₂] using hb
      · simpa [neighbor, ← h₁, ← h₂] using different
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective inj j
  let p := Equiv.swap 0 i
  have h₀ : p 0 = i := Equiv.swap_apply_left _ _
  have hn := hf i
  rw [hi, permute R _ p] at hn
  rw [permute R _ p] at hj
  apply (miss p).axial (hr.reindex _ _) (hc _) (hc _) (hc _) j hj
  simpa [neighbor, ← h₀] using hn

end SquarePacking.Piercing.Eleven
