module

public import SquarePacking.Piercing.SideThree.Twenty.Data
public import SquarePacking.Piercing.SideThree.Twenty.Escape

/-! # Ordinary piercing at side three

The two unrestricted enumerations and their geometric incidence tests
supply the two-face reduction. Containment estimates and five orientation
checks supply the independent inputs for the upper bound.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.Piercing.SideThree.Twenty

open HypercubePacking

/-- A permutation of the axes followed by reflections about the container centre. -/
def normalizePoint (σ : Equiv.Perm (Fin 3)) (flip : Fin 3 → Bool) (p : Point 3) : Point 3 :=
  fun i => if flip i then 3 - p (σ.symm i) else p (σ.symm i)

/-- The geometric incidence tests and enumeration send every hypothetical
19-point cover to a two-face layout by a symmetry of the side-three box. -/
def LayoutReduction : Prop :=
  ∀ S : Finset (Point 3), S.card = 19 → (∀ p ∈ S, p ∈ container 3 3) → IsUnavoidable 3 S →
    ∃ σ flip, TwoFaceLayout (S.image (normalizePoint σ flip))

private theorem unavoidable_normalized {S : Finset (Point 3)} (h : IsUnavoidable 3 S)
    (σ : Equiv.Perm (Fin 3)) (flip : Fin 3 → Bool) :
    IsUnavoidable 3 (S.image (normalizePoint σ flip)) := by
  intro q hq
  let sign (i : Fin 3) : ℝ ≃ₗᵢ[ℝ] ℝ := if flip i then .neg ℝ else .refl ℝ ℝ
  let R := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).trans
    (LinearIsometryEquiv.piLpCongrRight 2 sign)
  let c : Point 3 := fun j => if flip (σ j) then 3 - q.center (σ j) else q.center (σ j)
  let r : UnitCube 3 := ⟨c, q.orientation.trans R.symm⟩
  have membership (p : Point 3) : p ∈ r.closedTile ↔ normalizePoint σ flip p ∈ q.closedTile := by
    have hd : R (WithLp.toLp 2 (p - c)) = WithLp.toLp 2 (normalizePoint σ flip p - q.center) := by
      ext i
      change sign i ((p - c) (σ.symm i)) = normalizePoint σ flip p i - q.center i
      cases hf : flip i <;> simp [sign, c, normalizePoint, hf]
      ring
    have hc : r.coord p = q.coord (normalizePoint σ flip p) := by
      change (q.orientation.symm (R (WithLp.toLp 2 (p - c)))).ofLp = _
      rw [hd]
      rfl
    simp only [UnitCube.mem_closedTile, hc]
  have hr : r.closedTile ⊆ container 3 3 := by
    intro p hp
    obtain ⟨hl, hu⟩ := hq ((membership p).mp hp)
    have bounds (i : Fin 3) : 0 ≤ p i ∧ p i ≤ 3 := by
      have low : 0 ≤ normalizePoint σ flip p (σ i) := hl (σ i)
      have high : normalizePoint σ flip p (σ i) ≤ 3 := hu (σ i)
      cases hf : flip (σ i) <;> simp [normalizePoint, hf] at low high <;> constructor <;> linarith
    exact ⟨fun i => (bounds i).1, fun i => (bounds i).2⟩
  obtain ⟨p, hp, hit⟩ := h r hr
  exact ⟨_, Finset.mem_image_of_mem _ hp, (membership p).mp hit⟩

theorem lower (layout : LayoutReduction) : 20 ≤ closedNumber 3 3 := by
  classical
  by_contra! small
  obtain ⟨S, hS, size⟩ := closedNumber_attained 3 3
  let inside := S.filter (· ∈ container 3 3)
  let marks := Finset.univ.image mark
  have count : marks.card = 20 := by simp [marks, Finset.card_image_of_injective _ mark_injective]
  have enough := Finset.card_le_card (Finset.subset_union_right (s₁ := inside) (s₂ := marks))
  have few : inside.card ≤ 19 := (Finset.card_filter_le ..).trans (by omega : S.card ≤ 19)
  obtain ⟨T, includeInside, subset, h19⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_union_left (s₁ := inside) (s₂ := marks)) few (by omega)
  have inBox (p) (hp : p ∈ T) : p ∈ container 3 3 := by
    rcases Finset.mem_union.mp (subset hp) with hp | hp
    · exact (Finset.mem_filter.mp hp).2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact mark_mem_container i
  have covers : IsUnavoidable 3 T := by
    intro q hq
    obtain ⟨p, hp, hit⟩ := hS q hq
    exact ⟨p, includeInside (Finset.mem_filter.mpr ⟨hp, hq hit⟩), hit⟩
  obtain ⟨σ, flip, hLayout⟩ := layout T h19 inBox covers
  obtain ⟨q, fits, miss⟩ := two_face_escape hLayout
  obtain ⟨p, hp, hit⟩ := unavoidable_normalized covers σ flip q fits
  exact miss p hp hit

theorem upper (centres : CenterReduction) (regions : ∀ r, RegionCovered r) :
    closedNumber 3 3 ≤ 20 := by
  apply (closedNumber_le_of_cover mark ?_).trans_eq (Fintype.card_fin 20)
  intro q fits
  by_contra! miss
  obtain ⟨r, hr⟩ := centres q fits miss
  obtain ⟨i, hit⟩ := regions r q fits hr
  exact miss i hit

theorem closedNumber_eq_twenty (layout : LayoutReduction)
    (centres : CenterReduction) (regions : ∀ r, RegionCovered r) : closedNumber 3 3 = 20 :=
  le_antisymm (upper centres regions) (lower layout)

end SquarePacking.Piercing.SideThree.Twenty
