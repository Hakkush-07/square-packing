module

public import SquarePacking.SquareCovering.Sharp.ReturnPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From eligible sections to the full vertical family for the return argument -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste

open WastedSpace.SharpWaste.Restart WastedSpace.SharpWaste.Spans WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ s r U e N T α K C : ℝ}
    {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
    {Y : Batch e N} {S I : Finset Life} {σ : ↥I → ℝ} {P : ↥I → WindowProfile}

/-- The same physical variation measure works for all columns and both spans. -/
structure ShortAccount (F : TransverseFlow (TransportDirection.vertical.sectionVelocity
    (speed t L δ)) s) (σ : ↥I → ℝ) (P : ↥I → WindowProfile) (ν : ↥I → Measure ℝ)
    (K α e τ Z : ℝ) (area : ℝ≥0∞) : Prop where
  cv : ContDiff ℝ 1 (TransportDirection.vertical.sectionVelocity (speed t L δ))
  pieces : Pieces Finset.univ (ribbons F σ P (2 * K)) (tasks P) .vertical (2 * K)
  sectionBound : Spans.SectionBound Finset.univ (ribbons F σ P (2 * K)) (tasks P) Z
  law : VariationLaw F σ P (2 * K) ν
  estimate : ∃ ξ, FieldEstimate t L δ α e K τ (shortField F σ P (2 * K)) ξ area

def fieldLoss (C U E T e N R : ℝ) :=
  let m := (diskArea 200).toReal * E
  ENNReal.ofReal ((6 * U + 12) * C * m) + ENNReal.ofReal (T * e) *
    (ENNReal.ofReal (R * E / (3 * U * e ^ 3)) + ENNReal.ofReal (75 * m / (N * e)))

/-- Only the profile data that depend on the variation construction remain
inputs here. No comparison or return estimate is assumed of the field. -/
theorem short_account (ha : 0 < α) (ha' : α ≤ 1 / 4) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
    ∀ {n : ℕ} {t : Fin n → UnitSquare} {L δ : ℝ},
      Covers t (rect L L) → 0 ≤ L → n = number ⊤ L → 0 < δ → δ ≤ Real.pi / 8 →
    ∀ {s r x N T J τ H E Z B : ℝ} {D : ℝ → ℝ}
      {F : TransverseFlow (TransportDirection.vertical.sectionVelocity (speed t L δ)) s}
      {G : Finset ℤ} {S I : Finset Life} {σ : ↥I → ℝ} {P : ↥I → WindowProfile},
      let e := 1 / x ^ 24
      let U := x ^ 8
      ∀ {Y : Batch e N}, CoverSchedule F r U Y S → Selected F S I σ U α e T →
      OnLife F P → InteriorWork P → (∀ i, U ≤ 4 * (P i).M) →
      (∀ i, (2 * α + 2 * J) * e + (P i).floor / (P i).M ≤ τ) →
      (∀ i, BoundedVariationOn (shortValue F σ P (2 * T * e) i)
        (Icc (P i).work.first (P i).work.last)) →
      s ≤ 0 → L ≤ r → 110 ≤ x → B / (α * 10 ^ 2) ≤ x → 0 ≤ T → 0 ≤ Z →
      3 * U ≤ 1 / e → (T + α) * e ≤ δ / 2 → (T + α) ^ 2 * e ≤ α →
      RetainedGrid F r x B G → GridCover F r U Z G →
      TransportBound t L δ H .vertical F r D → (∫ y, D y) ≤ E →
      (∀ i : ↥I, ∀ z : Point, touches F i.val z → Eligible t L δ (3 * U) α e T z →
        |σ i - signedTilt t L δ z| ≤ J * e) →
      MeasurableSet (trims Y) → volume (trims Y) ≤
        ENNReal.ofReal (75 * ((diskArea 200).toReal * (n - L ^ 2 : ℝ)) / (N * e)) →
      (∀ z ∈ Icc 0 L ×ˢ Icc 0 L, Eligible t L δ (3 * U) α e T z → z ∉ trims Y →
        ∃ i : ↥I, touches F i.val z ∧ z.2 ∈ Ioo (P i).work.first (P i).work.last) →
      ∃ ν, ShortAccount F σ P ν (T * e) α e τ ((Z + 2 * (3 * U + 2 * E)) * (2 * T * e))
        (fieldLoss C U (n - L ^ 2 : ℝ) T e N R) := by
  obtain ⟨C, pc, profiles⟩ := short_profiles
  obtain ⟨R, pr, rows⟩ := eligible_rows ha ha'
  refine ⟨C, R, pc, pr, ?_⟩
  intro n t L δ c hl opt hp hs s r x N T J τ H E Z B D F G S I σ P e U Y
    schedule sel fit live mass floor fin start stop hx small nt nz room band sq
    ret grid budget cost slope mt size keep
  have px : 0 < x := by linarith
  have pu : 0 < U := by unfold U; positivity
  have pe : 0 < e := by unfold e; positivity
  have se : e ≤ 1 := one_div_le_one_div_of_le one_pos
    (one_le_pow₀ (by linarith : 1 ≤ x)) |>.trans (by norm_num)
  obtain ⟨_, _, ctrl⟩ := mass_control
  have cv := (flow c hl (ctrl hl c) hp hs .vertical).1
  have p := sel.pieces schedule fit live hp (show 0 ≤ 2 * T * e by positivity) cv
  have sec := sel.section schedule p start stop hp hs cv hx ha small (by positivity)
    nz ret grid budget cost
  obtain ⟨ν, law⟩ := variation_law fit p fin
  obtain ⟨sum, loc⟩ := profiles c hl hp hs schedule sel fit pu nt pe mass slope
  obtain ⟨X, mx, vol, valid⟩ := rows c hl opt pe se hp hs (by positivity) room
  obtain ⟨ξ, h⟩ := sel.field_estimate schedule fit p hp pu pe nt pc.le floor sum loc
    (mx.union mt) (by
      intro z hz out flat b
      have box' : z ∈ box 0 L := by
        change z.1 ∈ Icc (0 - L) (0 + L) ∧ z.2 ∈ Icc (0 - L) (0 + L)
        exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
          ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
      have ok := valid z box' (fun m => out (.inl m)) flat band sq b
      exact ⟨ok, keep z hz ok (fun m => out (.inr m))⟩)
  refine ⟨ν, cv, ?_, ?_, ?_, ξ, ?_⟩
  · rw [← mul_assoc 2 T e]; exact p
  · rw [← mul_assoc 2 T e]; exact sec
  · rw [← mul_assoc 2 T e]; exact law
  rw [← mul_assoc 2 T e]
  exact ⟨h.measurable, h.total.trans (add_le_add le_rfl (mul_le_mul_right
    ((measure_union_le ..).trans (add_le_add vol size)) _)), h.upper, h.lower⟩

end SquarePacking.SquareCovering.Sharp
