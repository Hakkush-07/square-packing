module

public import SquarePacking.SquareCovering.Sharp.ColumnSample
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One column with retained energy and the phase ratio for both signs -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

open scoped Interval

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r W a T η A ε σ μ B D X : ℝ}
    {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
    {I : Finset ℤ} {Q : ↥I → WindowProfile}

def RatioAt (t : Fin n → UnitSquare) (L δ a h ρ : ℝ) (S : Set ℝ) :=
  let Φ := physicalPhase t L .horizontal
  ∀ y ∈ S, ‖Φ (a, y)‖ = 1 ∧ ∀ u ∈ ({h, -h} : Set ℝ),
    ‖Φ (a, y + u) / Φ (a, y) - gridPhase (-u * column t L δ a y)‖ ≤ ρ

/-- Uniform column selection, with the cap and the sampling parameters still free. -/
def ColumnTest (L ε C η ρ M : ℝ) (t : Fin (number ⊤ L) → UnitSquare) : Prop :=
  let d := 1 / inverseScale L ^ 48
  let R := SquareCovering.profile L * inverseScale L ^ 24
  let Δ := (⌈L⌉₊ : ℝ) - L
  let T := M * d
  let σ := ε * Δ
  let width := C * (number ⊤ L - L ^ 2 : ℝ) / T + (ε + ε) * L + ρ * L
  ∀ {δ s r h J W Z A μ B D X κ : ℝ}
    {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
    {I : Finset ℤ} {Q : ↥I → WindowProfile},
    0 < δ → δ ≤ 1 / 4 → T ≤ δ / 4 → (M + η) * d ≤ δ / 2 →
    |h| ≤ 1 / d → |h| ≤ J → s ≤ -4 → L + 5 ≤ r →
    GridCover F r W Z I → OnGrid F r W Q →
    0 < W → 0 < A → A < μ → 0 < κ → 0 ≤ X → 0 ≤ Z → 0 ≤ B → 0 ≤ D →
    (∀ i, (Q i).low F (edge W i) μ ≠ ⊤) →
    (∑ i, W * (Q i).price F (edge W i) μ) ≤ B →
    gridError F W Q (fun _ y => y) ≤ ENNReal.ofReal D →
    width + X + Z + (B / A + D / excessTolerance σ κ T) < L →
    ∀ E : Set ℝ, volume E ≤ ENNReal.ofReal X →
    ∃ a ∈ Icc 0 L, a ∉ E ∧ (∀ y, envelope t (a, y) ≤ T) ∧
      ∃ w, ∀ {Y : ℝ}, 0 ≤ Y →
      T ^ 2 * heightLoss J T (η * d) (ρ * R + Y) ≤ σ →
      ∀ V : Set ℝ, MeasurableSet V → volume V ≤ ENNReal.ofReal Y →
      ∃ S : Set ℝ, Disjoint S V ∧ ChosenColumn (column t L δ a) w S L J Δ T (η * d) A κ σ ∧
        RatioAt t L δ a h ρ S

/-- The low energy cutoff is fixed before the phase and column tolerances. -/
theorem column_parameters {ε : ℝ} (pe : 0 < ε) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ {ρ M : ℝ}, 0 < ρ → 0 < M →
    ∃ N ≥ (1 : ℝ), ∀ {L : ℝ}, N ≤ L →
      1 ≤ (⌈L⌉₊ - L) * L ^ (3 / 7 : ℝ) →
      ∀ {t : Fin (number ⊤ L) → UnitSquare}, Covers t (rect L L) →
      ColumnTest L ε C η ρ M t := by
  obtain ⟨C, pc, regular⟩ := column_rate
  obtain ⟨η, ph, N, hn, energy⟩ := column_energy pe pe
  refine ⟨C, η, pc, ph, ?_⟩
  intro ρ M pr pm
  let α := min (η / 3) (1 / 4)
  have pa : 0 < α := by unfold α; positivity
  have sh : 3 * α ≤ η := by linarith [show α ≤ η / 3 from min_le_left ..]
  obtain ⟨N', _, ratio⟩ := optimal_ratio (T := M) pa (min_le_right ..) pr
  refine ⟨max N N', hn.trans (le_max_left ..), ?_⟩
  intro L big far t c
  unfold ColumnTest
  intro d R Δ T σ width δ s r h J W Z A μ B D X κ F I Q hp hd ht
    scale shift travel start stop cover data pw pA lt pk nx nz nb nd fin bill approx room E size
  obtain ⟨big, big'⟩ := max_le_iff.mp big
  have hl := hn.trans big
  have pl := zero_lt_one.trans_le hl
  have hx := (ratio_scale hl far).1
  have pd : 0 < d := by unfold d; positivity
  have pt : 0 < T := mul_pos pm pd
  have gap : 0 < Δ := pos_of_mul_pos_left (zero_lt_one.trans_le far)
    (by positivity : 0 ≤ L ^ (3 / 7 : ℝ))
  have ps : 0 < σ := mul_pos pe gap
  have hs : δ ≤ Real.pi / 8 := by linarith [Real.pi_gt_three]
  have nn : 0 ≤ (number ⊤ L : ℝ) - L ^ 2 :=
    sub_nonneg.mpr (by simpa [sq] using c.area_le_card pl.le pl.le)
  have nr : 0 ≤ R := by
    have p : 0 ≤ SquareCovering.profile L :=
      le_trans (by positivity) (ratio_scale hl far).2.2.2.2.1
    unfold R
    positivity
  have high : (M + α) * d ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_right (by linarith : M + α ≤ M + η) pd.le).trans scale
  obtain ⟨U, u, var⟩ := regular c pl.le rfl hp hs pt (by linarith)
  obtain ⟨V, v, weak⟩ := energy big far c hp hs
  obtain ⟨H, _, w, phase⟩ := ratio big' far c hp hs high shift
  let Bad := ((U ∪ V) ∪ H) ∪ E
  have price : volume Bad ≤ ENNReal.ofReal (width + X) := by
    apply (measure_union_le ..).trans
    apply (add_le_add ((measure_union_le ..).trans
      (add_le_add ((measure_union_le ..).trans (add_le_add u v)) w)) size).trans_eq
    unfold width
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) nx]
  have tol : 0 < excessTolerance σ κ T := by unfold excessTolerance; positivity
  obtain ⟨a, ha, out, cap⟩ := capped_column hp hs start stop pl.le cover data pw pA tol lt
    (by unfold width; positivity) nz nb nd price fin bill approx room
  obtain ⟨⟨⟨ou, ov⟩, oh⟩, oe⟩ := show ((a ∉ U ∧ a ∉ V) ∧ a ∉ H) ∧ a ∉ E by
    simpa only [Bad, mem_union, not_or] using out
  obtain ⟨env, real, rate, reg⟩ := var a ou
  obtain ⟨en, low⟩ := weak a ha ov real (fun y => (reg.max_bound y).trans ht)
  obtain ⟨G, mg, cg, gains⟩ := phase a ha oh
  refine ⟨a, ha, oe, env, rate, ?_⟩
  intro Y ny small P mp cp
  have total : volume (G ∪ P) ≤ ENNReal.ofReal (ρ * R + Y) := by
    rw [ENNReal.ofReal_add (by positivity) ny]
    exact (measure_union_le ..).trans (add_le_add cg cp)
  rw [show (2 - ε) * Δ = 2 * Δ - σ by unfold σ; ring] at en
  change (∫⁻ u in Icc (-2) (L + 2), ENNReal.ofReal (‖vector t L δ (a, u)‖ - A)) ≤
    ENNReal.ofReal (excessTolerance σ κ T) at cap
  simp_rw [real] at low cap
  have nj := (abs_nonneg h).trans travel
  obtain ⟨S, dis, line⟩ := sample_column reg pt (mul_pos ph pd) ps pk nj
    (by positivity) en low cap (mg.union mp) total small
  refine ⟨S, dis.mono_right subset_union_right, line, ?_⟩
  intro y hy
  have m := line.inside hy
  have hy' : y ∈ Icc 0 L := ⟨nj.trans m.1, m.2.trans (sub_le_self _ nj)⟩
  apply gains y hy' (fun h => disjoint_left.mp dis hy (.inl h))
  rw [real]
  exact ⟨(mul_le_mul_of_nonneg_right sh pd.le).trans
    (((line.retained (mul_pos ph pd) travel).2.1 y hy).1), reg.max_bound y⟩

/-- Finite (5.3). The column can avoid a preassigned set E. A further
exceptional set V of heights can depend on the column and the horizontal
flow. The two signs have the same retained sample. -/
theorem one_column {ε ρ M : ℝ} (pe : 0 < ε) (pr : 0 < ρ) (pm : 0 < M) :
    ∃ C η N : ℝ, 0 < C ∧ 0 < η ∧ 1 ≤ N ∧ ∀ {L : ℝ}, N ≤ L →
      1 ≤ (⌈L⌉₊ - L) * L ^ (3 / 7 : ℝ) →
      ∀ {t : Fin (number ⊤ L) → UnitSquare}, Covers t (rect L L) →
      let d := 1 / inverseScale L ^ 48
      let R := SquareCovering.profile L * inverseScale L ^ 24
      let Δ := (⌈L⌉₊ : ℝ) - L
      let T := M * d
      let σ := ε * Δ
      let width := C * (number ⊤ L - L ^ 2 : ℝ) / T + (ε + ε) * L + ρ * L
      ∀ {δ s r h J W Z A μ B D X κ : ℝ}
        {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
        {I : Finset ℤ} {Q : ↥I → WindowProfile},
        0 < δ → δ ≤ 1 / 4 → T ≤ δ / 4 → (M + η) * d ≤ δ / 2 →
        |h| ≤ 1 / d → |h| ≤ J → s ≤ -4 → L + 5 ≤ r →
        GridCover F r W Z I → OnGrid F r W Q →
        0 < W → 0 < A → A < μ → 0 < κ → 0 ≤ X → 0 ≤ Z → 0 ≤ B → 0 ≤ D →
        (∀ i, (Q i).low F (edge W i) μ ≠ ⊤) →
        (∑ i, W * (Q i).price F (edge W i) μ) ≤ B →
        gridError F W Q (fun _ y => y) ≤ ENNReal.ofReal D →
        width + X + Z + (B / A + D / excessTolerance σ κ T) < L →
        ∀ E : Set ℝ, volume E ≤ ENNReal.ofReal X →
        ∃ a ∈ Icc 0 L, a ∉ E ∧ (∀ y, envelope t (a, y) ≤ T) ∧
          ∃ w, ∀ {Y : ℝ}, 0 ≤ Y →
          T ^ 2 * heightLoss J T (η * d) (ρ * R + Y) ≤ σ →
          ∀ V : Set ℝ, MeasurableSet V → volume V ≤ ENNReal.ofReal Y →
          ∃ S : Set ℝ, Disjoint S V ∧ ChosenColumn (column t L δ a) w S L J Δ T (η * d) A κ σ ∧
            RatioAt t L δ a h ρ S := by
  obtain ⟨C,η,pc,ph,h⟩ := column_parameters pe
  obtain ⟨N,hn,col⟩ := h pr pm
  exact ⟨C,η,N,pc,ph,hn,col⟩

end SquarePacking.SquareCovering.Sharp
