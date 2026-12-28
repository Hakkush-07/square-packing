module

public import SquarePacking.WastedSpace.Transition.SignedCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed energy on physically wrapped lines at a moving fractional part -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste Filter

/-- Exceptional width for the signed field, relative to the actually
wrapped rows or columns. In particular ε stays fixed as r tends to zero. -/
theorem wrapped_energy_bound :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {k n : ℕ} {r t δ ε : ℝ},
      0 ≤ r → r ≤ 1 / 4 → 0 < t → t ≤ η → 0 < δ → δ ≤ Real.pi / 8 →
      t ≤ δ ^ 2 → 0 < ε → ε ≤ 1 / 4 →
      ∀ (P : Packing (Fin n) (k + r) (k + r)) (d : TransportDirection),
      volume {x ∈ Icc 0 (k + r) | 1 ≤ lineEnergy d (actualTilt P) x ∧
        lineEnergy d (signedField P.pinwheelCompletion δ) x ≤
          ENNReal.ofReal ((2 - t ^ 2) * (1 - r - ε))} ≤
        ENNReal.ofReal (C * (P.waste / t + t * P.waste ^ 2) / ε) := by
  obtain ⟨C,_,η,hc,_,hη,phase⟩ := phase_bound
  obtain ⟨A,ha,raw⟩ := wrapped_cost
  obtain ⟨D,hd,signed⟩ := signed_cost
  refine ⟨A+C+D,min η (1/2),by positivity,by positivity,?_⟩
  intro k n r t δ ε hr hu ht hv hp hδ htδ he hε P d
  let L := (k : ℝ) + r
  let G := signedField P.pinwheelCompletion δ
  let U := P.waste / t + t * P.waste ^ 2
  let X := {x ∈ Icc 0 L | 1 ≤ lineEnergy d (actualTilt P) x ∧
    lineEnergy d G x ≤ ENNReal.ofReal ((2 - t ^ 2) * (1 - r - ε))}
  have hl : 0 ≤ L := by unfold L; positivity
  have hn := P.waste_nonneg hl hl
  have nu : 0 ≤ U := by unfold U; positivity
  have dis := P.pinwheelCompletion_disjoint hl hl
  have cg : Continuous G := (contDiff_signedField _ dis hp).continuous
  have mg : MeasurableSet X := measurableSet_Icc.inter
    ((measurableSet_le measurable_const (measurable_lineMass d
      (((measurable_actualTilt P).pow_const 2).ennreal_ofReal))).inter
      (measurableSet_le (measurable_lineMass d ((cg.measurable.pow_const 2).ennreal_ofReal))
        measurable_const))
  obtain ⟨p,small⟩ := le_min_iff.mp hv
  obtain ⟨s,hs,loss,_⟩ := phase hr ht p P d
  let J := sectionLoss (gridPhaseRate d P.pinwheelCompletion t) s L
  obtain ⟨m,mm,fee,weak⟩ := raw hr ht small hs.le P d
  let g := fun z => |G z|
  let v := speedError P t g
  have mv : Measurable v := measurable_speedError P hl ht.le cg.abs.measurable
  have cost : (∫⁻ x, lineMass d v x) ≤ ENNReal.ofReal (D * U) := by
    rw [lintegral_lineMass d mv]
    exact signed P hl ht small hp hδ htδ
  have bound (x) (hx : x ∈ X) : ENNReal.ofReal ε ≤ m x +
      (defect r (J x) + lineMass d v x) := by
    rcases lt_or_ge (J x) (1 / 4) with low | high
    · exact le_add_right ((ENNReal.ofReal_le_ofReal hε).trans (weak x hx.2.1 low))
    apply le_add_left
    apply positive_cost P d hl ht small hs.le hε hu cg.abs.measurable high
    have eq : lineEnergy d (fun p => |G p|) = lineEnergy d G := by
      simp only [lineEnergy, sq_abs]
    rw [eq]
    exact hx.2.2
  rw [ENNReal.ofReal_div_of_pos he]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr he).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  change volume X * _ ≤ _
  rw [mul_comm, ← setLIntegral_const]
  apply (setLIntegral_mono' mg bound).trans
  rw [lintegral_add_left mm, lintegral_add_right _ (measurable_lineMass d mv)]
  have sub : X ⊆ Icc 0 L := fun _ h => h.1
  apply (add_le_add ((setLIntegral_le_lintegral X _).trans fee) (add_le_add
    ((lintegral_mono_set sub).trans loss) ((setLIntegral_le_lintegral X _).trans cost))).trans
  change ENNReal.ofReal (A * (P.waste / t)) + (ENNReal.ofReal (C * U) +
    ENNReal.ofReal (D * U)) ≤ ENNReal.ofReal ((A+C+D) * U)
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ C * U) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold U
  linarith only [show 0 ≤ A * (t * P.waste ^ 2) by positivity]

/-- In the coordinates used for the comparison paths, the exceptional
width is negligible uniformly for moving r, including r = 0. -/
theorem wrapped_sections {M q σ : ℝ} (pm : 0 < M) (pq : 0 < q) (ps : 0 < σ) :
    ∀ᶠ x : ℝ in atTop, ∀ {n k : ℕ} {r δ : ℝ}, 0 ≤ r → r ≤ 1 / 4 →
      x ^ 30 = (k : ℝ) + r →
      ∀ P : Packing (Fin n) (x ^ 30) (x ^ 30), P.waste ≤ M * x ^ 18 →
      1 / x ^ 2 ≤ δ → δ ≤ Real.pi / 8 → ∀ d : TransportDirection,
      ∃ X : Set ℝ, volume X ≤ ENNReal.ofReal (q * x ^ 30) ∧
      ∀ y ∈ Icc 0 (x ^ 30), 1 ≤ lineEnergy d (actualTilt P) y → y ∉ X →
        ENNReal.ofReal (2 * (1 - r) - σ) ≤
          lineEnergy d (signedField P.pinwheelCompletion δ) y := by
  obtain ⟨C,η,pc,pt,energy⟩ := wrapped_energy_bound
  let ε := min (1 / 4) (σ / 4)
  have pe : 0 < ε := by unfold ε; positivity
  have ra : ε ≤ 1 / 4 := min_le_left ..
  have rs : ε ≤ σ / 4 := min_le_right ..
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_pow_atTop (by decide : 9 ≠ 0)).eventually (eventually_ge_atTop (1 / η)),
    (tendsto_pow_atTop (by decide : 18 ≠ 0)).eventually (eventually_ge_atTop (2 / σ)),
    (tendsto_pow_atTop (by decide : 3 ≠ 0)).eventually
      (eventually_ge_atTop (C * (M + M ^ 2) / (q * ε)))] with x one size gap width
  intro n k r δ hr hu side P low lo hs d
  have px := zero_lt_one.trans_le one
  have hp : 0 < δ := lt_of_lt_of_le (by positivity) lo
  have ht : 1 / x ^ 9 ≤ η := (div_le_iff₀' (by positivity)).mpr ((div_le_iff₀ pt).mp size)
  have hδ : 1 / x ^ 9 ≤ δ ^ 2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) lo 2)
    rw [div_pow,one_pow,← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one (by decide))
  have e := @energy k n r (1 / x ^ 9) δ ε hr hu (by positivity) ht hp hs hδ pe ra
  rw [← side] at e
  refine ⟨_,(e P d).trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
  · have nw := P.waste_nonneg (by positivity) (by positivity)
    calc
      _ ≤ C * (M * x ^ 18 / (1 / x ^ 9) + 1 / x ^ 9 * (M * x ^ 18) ^ 2) / ε := by
        gcongr
      _ = C * (M + M ^ 2) * x ^ 27 / ε := by field_simp
      _ ≤ _ := by
        rw [div_le_iff₀ pe]
        linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos pq pe)).mp width)
          (show 0 ≤ x ^ 27 by positivity)]
  intro y hy wrap out
  have g : (1 / x ^ 9) ^ 2 ≤ σ / 2 := by
    rw [div_pow,one_pow,← pow_mul]
    field_simp
    exact (div_le_iff₀ ps).mp gap
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_of_not_ge (fun c => out ⟨hy,wrap,c⟩))
  linarith only [rs,g,mul_nonneg (sq_nonneg (1 / x ^ 9)) (add_nonneg hr pe.le)]

end SquarePacking.WastedSpace.Transition
