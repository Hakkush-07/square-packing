module

public import SquarePacking.SquareCovering.Sharp.ReflectedTrace
public import SquarePacking.SquareCovering.Sharp.RetainedGrid
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Retaining a single grid in both coordinate descriptions -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste
open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

theorem gridLoss_nonneg {x E : ℝ} (hx : 0 < x) (hn : 0 ≤ E) : 0 ≤ gridLoss x E := by
  have := transportFactor_pos
  have := longWeight_pos
  unfold gridLoss longLoss
  positivity

/-- The union of the two exclusions keeps the two paths and their labels identical.
The energy estimates and the phase transport can use different exterior completions. -/
theorem paired_grid :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {t u : Fin n → UnitSquare} {L x δ : ℝ}
      (eq : u = reflect t), Covers t (rect L L) → 0 ≤ L → n = number ⊤ L →
      5 ≤ x → ∀ (hp : 0 < δ) (hs : δ ≤ Real.pi / 8), δ ≤ 1 / 4 → 1 / x ^ 17 ≤ δ / 4 →
      ∀ᵐ s : ℝ, s ≤ -(x ^ 25 + 11) → ∀ r ≥ L + (x ^ 25 + 11),
      ∀ F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s,
      let G := reflectedFlow eq hp hs F
      ∃ I : Finset ℤ, RetainedGrid F r x C I ∧ RetainedGrid G r x C I ∧
        GridCover F r (x ^ 8) (2 * gridLoss x (n - L ^ 2 : ℝ)) I := by
  classical
  obtain ⟨C,pc,get⟩ := long_selection
  refine ⟨C,pc,?_⟩
  intro n t u L x δ eq c hl opt hx hp hs hd small
  have c' : Covers u (rect L L) := eq.symm ▸ reflect_cover c
  filter_upwards [get c hl opt hx hp hd small .vertical,
    get c' hl opt hx hp hd small .horizontal] with s first second
  intro start r stop F G
  obtain ⟨_, _, ctrl⟩ := mass_control
  have cv := (flow c hl (ctrl hl c) hp hs .vertical).1
  obtain ⟨J, cover⟩ := finite_grid F cv (by positivity : 0 < x ^ 8) L r
  obtain ⟨_,_,_,keep,good⟩ := first start r stop F
  obtain ⟨_,_,_,keep',good'⟩ := second start r stop G
  let W := x ^ 8
  let I := J.filter fun i => LongWindow t L δ x C .vertical F r (edge W i) (edge W (i + 1)) ∧
    LongWindow u L δ x C .horizontal G r (edge W i) (edge W (i + 1))
  refine ⟨I,fun i hi => (Finset.mem_filter.mp hi).2.1,
    fun i hi => (Finset.mem_filter.mp hi).2.2,?_⟩
  intro v hv
  obtain ⟨Y,m,vol,out⟩ := good v hv
  obtain ⟨Y',m',vol',out'⟩ := good' v hv
  refine ⟨Y ∪ Y',m.union m', (measure_union_le ..).trans ((add_le_add vol vol').trans_eq ?_), ?_⟩
  · rw [two_mul,ENNReal.ofReal_add (gridLoss_nonneg (by linarith)
      (sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl))) (gridLoss_nonneg
      (by linarith) (sub_nonneg.mpr (by simpa [sq] using c.area_le_card hl hl)))]
    rfl
  intro z hz hy
  have ok := out z hz (fun m => hy (.inl m))
  have other := out' z hz (fun m => hy (.inr m))
  simp only [G, reflected_label] at other
  have ez : F.position v (F.label (z, v)) = z := F.position_label (z, v)
  obtain ⟨i, hi, hit⟩ := cover v hv (F.label (z, v)) (by rw [ez]; exact hz)
  exact ⟨⟨i,Finset.mem_filter.mpr ⟨hi,keep _ ok.1 ok.2 _ _ hit (cell_width ..),
    keep' _ other.1 other.2 _ _ hit (cell_width ..)⟩⟩,hit⟩

end SquarePacking.SquareCovering.Sharp
