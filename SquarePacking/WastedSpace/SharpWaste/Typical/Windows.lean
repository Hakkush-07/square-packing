module

public import SquarePacking.WastedSpace.SharpWaste.Typical.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The profile and cost for almost every entering label
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Typical

open Spans Charging Filter Spans.Joint

/-- Outside two small exceptional sets the straight section is close to
its retained profile. Sum separately over entering labels, including the floor. -/
theorem windows_on_lines {M ε C V τ : ℝ} (pm : 0 < M) (pe : 0 < ε)
    (pc : 0 < C) (pv : 0 < V) (pt : 0 < τ)
    {ξ γ Z : ℝ} (nf : 0 ≤ ξ) (fee : 2 * ξ * (diskArea 200).toReal * M ≤ ε / 8)
    (sg : γ ≤ 1 / 10) :
    ∀ᶠ x : ℝ in atTop,
    ∀ {n : ℕ} {δ : ℝ} {P : Packing (Fin n) (x ^ 30) (x ^ 30)},
      0 < δ → δ ≤ Real.pi / 8 → P.waste ≤ M * x ^ 18 →
    ∀ {s r m α N k K J A ρ D h G H : ℝ}
      {f : Matched P x s r δ m α N k K J A ρ ξ D h γ Z}
      {R : Index f → Work} {ν : Index f → Measure ℝ}, s ≤ -4 → x ^ 30 + 5 ≤ r →
      (∀ i, Adjusted (windows f i) (R i)) → Approximations f R C G V H →
      (∃ η κ, ∀ i, ∃ B H, (windows f i).Ready (R i) ρ η κ B H) →
      six (windows f) R (long f) (x ^ 2) (1 / x ^ 7) ν / ENNReal.ofReal (x ^ 18) ≤
        ENNReal.ofReal (2 * M + ε) →
      ∀ d,
      let b := normalized (x ^ 18) (baseCost (windows f) R (long f) (x ^ 2) (1 / x ^ 7) d)
      ∃ c : ℝ → ℝ, Pays (windows f) R (long f) (1 / x ^ 7) d x c ∧
        Measurable c ∧ (∀ y, 0 ≤ c y) ∧
        (∫⁻ y, ENNReal.ofReal (c y)) ≤ ENNReal.ofReal ((b / 2 + ε / 4) * x ^ 30) ∧
        ∃ X : Set ℝ, volume X ≤ ENNReal.ofReal (2 * fraction M ε * x ^ 30) ∧
          ∀ y ∈ Icc 0 (x ^ 30), y ∉ X → ∃ p a h,
            WindowAt (fun t => magnitude P.pinwheelCompletion δ d (y, t)) p x (c y) a h τ := by
  filter_upwards [price_scale pm pe pc pv pt Z,eventually_gt_atTop (0 : ℝ)]
    with x data px
  intro n δ P hp hs low s r m α N k K J A ρ D h G H f R ν start stop near approx ready cost d
  obtain ⟨j,rfl⟩ : ∃ j, axis j = d := by
    cases d
    · exact ⟨true,rfl⟩
    exact ⟨false,rfl⟩
  have le := (ENNReal.div_le_div_right (base_le_six (windows f) R (long f) ν (axis j)) _).trans cost
  obtain ⟨fin,_,_⟩ := finite_charge (by positivity) (by positivity) le
  intro b
  refine ⟨density f R j,density_pays f R j px,cell_measurable (fun _ => measurable_const),
    density_nonneg f R j,
    density_total f R j px sg nf low fee fin,?_⟩
  have hl : 0 ≤ x ^ 30 := by positivity
  have nw := P.waste_nonneg hl hl
  have hd := P.pinwheelCompletion_disjoint hl hl
  have pq := (section_fraction pm pe).1
  obtain ⟨_,miss,bill⟩ := data
  obtain ⟨η,κ,good⟩ := ready
  let g := magnitude P.pinwheelCompletion δ (axis j)
  have cg : Continuous g := ((field_regular hd hp hs).1.comp (axis j).physical.continuous).norm
  let q := (f j).large
  let w := fun i => R ⟨j,.inl i⟩
  let v := fun i y => pathLoss g (q i) (w i) (fun _ => y)
  have mv (i) : Measurable (v i) := by
    obtain ⟨_,_,work⟩ := good ⟨j,.inl i⟩
    have cp : Continuous (uncut (q i) (w i)) := uncut_cont work hd hp
    have m : Measurable (fun z : Point => ENNReal.ofReal |g z - uncut (q i) (w i) z.2|) :=
      (cg.sub (cp.comp continuous_snd)).abs.measurable.ennreal_ofReal
    exact m.lintegral_prod_right' (ν := volume.restrict (Icc (w i).first (w i).last))
  have total : (∫⁻ y, cellValue (x ^ 2) v y) ≤
      ENNReal.ofReal (fraction M ε * x ^ 30 * (τ * x ^ 12)) := by
    rw [cell_integral mv]
    have err := (approx j).2.1
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at err
    exact err.trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).mp
      (bill P.waste ⟨nw,low⟩)))
  obtain ⟨X,_,cx,hit⟩ := width_markov (cell_measurable mv) (by positivity) total
  obtain ⟨Y,cy,grid⟩ := covered f j start stop
  refine ⟨X ∪ Y,?_,?_⟩
  · refine (measure_union_le ..).trans ((add_le_add cx (cy.trans
      (ENNReal.ofReal_le_ofReal miss))).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  intro y hy out
  obtain ⟨i,hi⟩ := grid y hy (fun h => out (.inr h))
  have err := hit y (fun h => out (.inl h))
  rw [cell_eval (by positivity) v hi] at err
  let z : Index f := ⟨j,.inl i⟩
  have t := (f j).retained.tube i
  have left : (R z).first ≤ ((f j).large i).l + 2 := (near z).1.2
  have right : ((f j).large i).r - 3 ≤ (R z).last := (near z).2.1
  rw [t.start] at left
  rw [t.stop] at right
  obtain ⟨_,_,work⟩ := good z
  unfold density
  rw [cell_eval (by positivity) _ hi,add_mul]
  refine ⟨_,_,_,window_at px hp hs work t.slope t.transform (low_finite f R j
    (by positivity) fin i) ?_⟩
  apply le_trans _ err
  exact lintegral_mono_set (show zone x ⊆ Icc (R z).first (R z).last from
    Icc_subset_Icc (by linarith) (by linarith))

end SquarePacking.WastedSpace.SharpWaste.Typical
