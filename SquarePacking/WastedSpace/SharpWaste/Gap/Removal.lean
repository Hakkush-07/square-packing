module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Omitting local charges and entire split slabs
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter

variable {ι α β γ : Type*} {tile : ι → UnitSquare} {η ρ κ τ : ℝ}

/-- Keep a piece precisely when every payment in the piece misses A.
The witness for any removed piece is an actual gap, even if A was
chosen after the slabs were constructed. -/
theorem restrict_slabs (S : Finset β) (D : β → Piece α η ρ κ)
    (F : Family tile η) (fit : Matched S D F) (A : Set Point) :
    ∃ (s : Finset β) (H : Family tile η), s ⊆ S ∧ H.keys ⊆ F.keys ∧
      Matched s D H ∧ Disjoint A H.holes ∧
      ∀ i ∈ S, i ∉ s → ∃ k ∈ F.keys, ∃ z ∈ A, z ∈ k.gap tile (F.mid k) (F.width k) ∧
        ∃ x : α × Bool, (⟨i,x⟩ : Σ _ : β, α × Bool) ∈ slots S D ∧
          k.low tile = ((D i).rows.tiles x.1).base ∧ k.high tile = (D i).neighbor x := by
  classical
  obtain ⟨K,once,assign⟩ := fit
  let clean := fun k : Contact ι => Disjoint A (k.gap tile (F.mid k) (F.width k))
  let H : Family tile η := {
    keys := F.keys.filter clean
    mid := F.mid
    width := F.width
    valid := fun k hk => F.valid k (Finset.mem_filter.mp hk).1 }
  let s := S.filter fun i => ∀ x, (⟨i,x⟩ : Σ _ : β, α × Bool) ∈ slots S D → clean (K ⟨i,x⟩)
  have sub : s ⊆ S := Finset.filter_subset ..
  have keep : slots s D ⊆ slots S D := by
    intro x hx
    obtain ⟨i,j⟩ := Finset.mem_sigma.mp hx
    exact Finset.mem_sigma.mpr ⟨sub i,j⟩
  refine ⟨s,H,sub,Finset.filter_subset ..,⟨K,once.mono keep,?_⟩,?_,?_⟩
  · intro x hx
    have h := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).2 _ (keep hx)
    exact ⟨Finset.mem_filter.mpr ⟨(assign x (keep hx)).1,h⟩,(assign x (keep hx)).2⟩
  · rw [Set.disjoint_left]
    intro z hz pay
    obtain ⟨k,hk,mem⟩ := mem_iUnion₂.mp pay
    exact Set.disjoint_left.mp (show clean k from (Finset.mem_filter.mp hk).2) hz mem
  intro i hi out
  have bad : ¬ ∀ x, (⟨i,x⟩ : Σ _ : β, α × Bool) ∈ slots S D → clean (K ⟨i,x⟩) :=
    fun h => out (Finset.mem_filter.mpr ⟨hi,h⟩)
  push Not at bad
  obtain ⟨x,hx,d⟩ := bad
  obtain ⟨z,hz,pay⟩ := Set.not_disjoint_iff.mp d
  obtain ⟨h,lo,up,_⟩ := assign _ hx
  exact ⟨_,h,z,hz,pay,x,hx,lo,up⟩

variable {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}

/-- The original unweighted coefficient applies to the remaining area.
No new boundary term is introduced by the deletion. -/
theorem restricted_charge (hl : 0 ≤ L) (W : Windows γ)
    (F G : Family P.pinwheelCompletion η)
    (slabs : ∀ k ∈ F.keys, ∃ i t, SlabUse W P.pinwheelCompletion k i t)
    (smooth : ∀ k ∈ G.keys, SmoothUse W P.pinwheelCompletion k)
    (S : Finset β) (D : β → Piece α η ρ κ) (fit : Matched S D F)
    (acc : Accuracy τ ρ η κ) (δ : ℝ)
    (long : ∀ k ∈ G.keys, 1 - ρ - 4 * η ≤ G.width k)
    (A : Set Point) (ma : MeasurableSet A) (empty : A ⊆ (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ)
    (miss : Disjoint A (F.holes ∪ G.holes)) :
    (∑ i ∈ S, (D i).variation) + ENNReal.ofReal (G.jumps δ) ≤
      ENNReal.ofReal ((2 + τ) * (P.waste - (volume A).toReal)) := by
  have hd := P.pinwheelCompletion_disjoint hl hl
  obtain ⟨trim,sk,pu,half,loss,cf⟩ := acc.bounds
  have rem := joint_with_reserve hl W F G slabs smooth δ pu long A ma empty miss
  have nj : 0 ≤ G.jumps δ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have first := F.nonneg hd
  have pos := acc.pos
  have nb : 0 ≤ P.waste - (volume A).toReal := by
    linarith only [first,rem,mul_nonneg (sq_nonneg (1 - ρ - 4 * η)) nj]
  have b : F.total ≤ P.waste - (volume A).toReal := by
    linarith only [rem,mul_nonneg (sq_nonneg (1 - ρ - 4 * η)) nj]
  have j : G.jumps δ ≤ 4 * (P.waste - (volume A).toReal) := by
    linarith only [rem,first,mul_le_mul_of_nonneg_right half nj]
  have nf : 0 ≤ factor η ρ κ := by
    have := acc.trim
    have := acc.split
    have := acc.relative
    unfold factor
    positivity
  have bound := (slab_sum S D acc.trim.le acc.split trim acc.relative sk).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (fit.total hd) nf))
  refine (add_le_add bound le_rfl).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg nf first) nj]
  apply ENNReal.ofReal_le_ofReal
  linarith only [rem,mul_le_mul_of_nonneg_right cf first,mul_le_mul_of_nonneg_right loss nj,
    mul_le_mul_of_nonneg_left b pos.le,mul_le_mul_of_nonneg_left j pos.le]

/-- The same estimate applies when the forbidden area is specified after
the matching. The original pieces and the smooth rate bound on the
retained sites can be used without recomputing any velocity field. -/
theorem localized_charge (hl : 0 ≤ L) (W : Windows γ)
    (F G : Family P.pinwheelCompletion η)
    (slabs : ∀ k ∈ F.keys, ∃ i t, SlabUse W P.pinwheelCompletion k i t)
    (full : Complete W G ρ)
    (S : Finset β) (D : β → Piece α η ρ κ) (fit : Matched S D F)
    (acc : Accuracy τ ρ η κ) (δ : ℝ)
    (A : Set Point) (ma : MeasurableSet A)
    (empty : A ⊆ (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ) :
    ∃ (s : Finset β) (H : Family P.pinwheelCompletion η), s ⊆ S ∧
      H.keys ⊆ G.keys ∧ Complete (restrictSites W A) H ρ ∧
      (∑ i ∈ s, (D i).variation) + ENNReal.ofReal (H.jumps δ) ≤
        ENNReal.ofReal ((2 + τ) * (P.waste - (volume A).toReal)) ∧
      ∀ i ∈ S, i ∉ s → ∃ k ∈ F.keys, ∃ z ∈ A,
        z ∈ k.gap P.pinwheelCompletion (F.mid k) (F.width k) ∧
        ∃ x : α × Bool, (⟨i,x⟩ : Σ _ : β, α × Bool) ∈ slots S D ∧
          k.low P.pinwheelCompletion = ((D i).rows.tiles x.1).base ∧
          k.high P.pinwheelCompletion = (D i).neighbor x := by
  obtain ⟨s,T,sub,keys,assign,dis,wit⟩ := restrict_slabs S D F fit A
  obtain ⟨H,vis,hk,_,_,use,h⟩ := restrict_smooth G A full
  refine ⟨s,H,sub,hk,vis,?_,wit⟩
  exact restricted_charge hl W T H (fun k e => slabs k (keys e)) use s D assign acc δ
    vis.long A ma empty (disjoint_union_right.mpr ⟨dis,h⟩)

end SquarePacking.WastedSpace.SharpWaste.Gap
