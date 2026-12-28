module

public import SquarePacking.WastedSpace.SharpWaste.LongScale
public import SquarePacking.WastedSpace.SharpWaste.SlopeScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting short traces away from all retained windows

One exceptional area works before choosing the grid, the flow
horizon, the anchors or a restart schedule. Disjointness holds on
every section of the material piece once its anchor is eligible.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

theorem eligible_rows {M α : ℝ} (hm : 10 ≤ M) (ha : 0 < α) (ha' : α ≤ 1 / 4) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {e δ R : ℝ}, 0 < e → e ≤ 1 → 0 < δ → δ ≤ Real.pi / 8 → 0 < R → R ≤ 1 / e →
      let tile := P.pinwheelCompletion
      ∃ S : Set Point, MeasurableSet S ∧
        volume S ≤ ENNReal.ofReal (C * P.waste / (R * e ^ 3)) ∧
        ∀ z ∈ box 0 L, z ∉ S → horizontalFlat tile M e α z →
        ∀ {T : ℝ}, (T + α) * e ≤ δ / 2 → (T + α) ^ 2 * e ≤ α →
          ‖capField tile δ z‖ ∈ Icc (3 * α * e) (T * e) →
          ShortFit tile δ R α e z ∧
          ∀ {v : Point → ℝ} {s r β a b j k : ℝ} (F : TransverseFlow v s),
            Retained tile .vertical F r M e α β a b →
            Icc (z.2 - 10 * M / e) (z.2 + 10 * M / e) ⊆ Icc s r →
            z.1 ∈ Icc (F.position z.2 j) (F.position z.2 k) →
            F.position z.2 k - F.position z.2 j ≤ R → R + (b - a) + β ≤ M / e →
            ∀ t, Disjoint (Icc (F.position t j) (F.position t k))
              (Icc (F.position t a) (F.position t b)) := by
  obtain ⟨A, pa, fit⟩ := short_traces hm ha ha'
  obtain ⟨B, pb, sep⟩ := no_crossing hm ha ha'
  refine ⟨A + B, by positivity, ?_⟩
  intro n L P hl e δ R pe se hp hs pr sr tile
  obtain ⟨U, mu, cu, good⟩ := fit P hl pe se hp hs pr sr
  obtain ⟨V, mv, cv, away⟩ := sep P hl pe se
  refine ⟨U ∪ V, mu.union mv, ?_, ?_⟩
  · have nw := P.waste_nonneg hl hl
    apply (measure_union_le ..).trans
    apply (add_le_add cu cv).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul, add_div]
    apply ENNReal.ofReal_le_ofReal
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right sr (by positivity : 0 ≤ e ^ 3)).trans_eq (by field_simp)
  intro z hz out flat T room small band
  refine ⟨good z hz (fun h => out (Or.inl h)) flat room small band, ?_⟩
  intro v s r β a b j k F keep times mem width space
  have pm : 0 < M := by linarith
  have pos : 0 < 10 * M / e := by positivity
  have time : z.2 ∈ Icc s r := times ⟨by linarith, by linarith⟩
  have sub : Icc (F.position z.2 j) (F.position z.2 k) ⊆ rowSpan z.1 R :=
    Icc_subset_Icc (by linarith [mem.2]) (by linarith [mem.1])
  exact keep.disjoint time times
    (away z (fun h => out (Or.inr h)) flat hp hs room band) sub space

end SquarePacking.WastedSpace.SharpWaste
