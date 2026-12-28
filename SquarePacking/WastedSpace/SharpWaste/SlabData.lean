module

public import SquarePacking.WastedSpace.SharpWaste.SlabTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One integrated error for every admissible second row

The main discarded area is 4 B times the radius-200 disk area
times the waste divided by N e³. The coefficient involves neither
the choice of N nor the radius required for the second row.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

def slabFactor (B : ℝ) := 4 * B * (diskArea 200).toReal

theorem slab_data {T N B : ℝ} (nt : 0 ≤ T) (pn : 0 < N) (hb : 1 ≤ B) :
    ∃ H A C : ℝ, 0 < H ∧ 0 < A ∧ 0 < C ∧
      ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {δ e M : ℝ}, 0 < δ → δ ≤ slopeCutoffAngle → 0 < e → e ≤ 1 / 4 →
      H * e ≤ δ / 2 → 1 + B * H ≤ M →
      let tile := P.pinwheelCompletion
      ∃ (U : Set Point) (R : Point → ℝ), MeasurableSet U ∧
        volume U ≤ ENNReal.ofReal (A * P.waste / e ^ 2 + slabFactor B * P.waste / e ^ 3 / N) ∧
        Integrable R ∧ (∀ p, 0 ≤ R p) ∧ (∫ p, R p) ≤ C * P.waste / e ∧
        ∀ p ∉ U, ‖capField tile δ p‖ ≤ T * e →
          ∀ z : Point, z.1 = p.1 → |z.2 - p.2| ≤ B / e ^ 2 →
          RowTransport tile p z M e T (R p) := by
  obtain ⟨A, pa, first⟩ := start_row
  obtain ⟨H, C, ph, pc, bridge⟩ := slab_transport nt pn
  obtain ⟨_, _, flow⟩ := packing_flow
  have pb : 0 < B := by linarith
  have k : 0 ≤ slabFactor B := by unfold slabFactor; positivity
  refine ⟨H, A, C * slabFactor B + 1, ph, pa, by positivity, ?_⟩
  intro n L P hl δ e M hp hs pe se room radius tile
  have hd := P.pinwheelCompletion_disjoint hl hl
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  have nw := P.waste_nonneg hl hl
  obtain ⟨cv, _, f⟩ := flow tile hd hp hs' .vertical
  obtain ⟨F⟩ := f 0
  let w := windowDensity tile
  have cw : Continuous w := continuous_hole_charge _ 200
  have pos (p) : 0 ≤ w p := ENNReal.toReal_nonneg
  obtain ⟨iw, mass⟩ := window_density_mass P hl
  let m := slabMass F w (1 / e) (B / e ^ 2)
  have cm : Continuous m := continuous_slabMass F cv cw (by positivity) _
  have nm (p) : 0 ≤ m p := slab_nonneg F pos _ (by positivity) p
  obtain ⟨ii, eq⟩ := slab_average F cv cw pos iw (one_div_pos.mpr pe)
    (by positivity : 0 < B / e ^ 2)
  have total : (∫ p, m p) = slabFactor B * P.waste / e ^ 3 := by
    change (∫ p, w p) = _ at mass
    rw [eq, mass]
    unfold slabFactor
    field_simp
    ring
  obtain ⟨U, mu, cost, good⟩ := first P hl hp hs' pe (by linarith)
  let V := {p | N ≤ m p}
  have mv : MeasurableSet V := (isClosed_le continuous_const cm).measurableSet
  let R := fun p => e ^ 2 * (C * m p)
  refine ⟨U ∪ V, R, mu.union mv, ?_, (ii.const_mul C).const_mul _,
    fun p => mul_nonneg (sq_nonneg _) (mul_nonneg pc.le (nm p)), ?_, ?_⟩
  · have tail := tail_volume ii nm pn
    rw [total] at tail
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_union_le ..).trans (add_le_add cost tail)
  · unfold R
    rw [integral_const_mul, integral_const_mul, total]
    field_simp
    linarith
  intro p out band z same time
  exact bridge tile hd hp hs pe se room radius hb p z same time
    (good p (fun h => out (Or.inl h)) band) (rebase F p.2)
    (le_of_not_ge fun h => out (Or.inr h))

end SquarePacking.WastedSpace.SharpWaste
