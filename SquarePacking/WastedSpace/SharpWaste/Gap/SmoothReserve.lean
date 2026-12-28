module

public import SquarePacking.WastedSpace.SharpWaste.Gap.WindowReserve
public import SquarePacking.WastedSpace.SharpWaste.Charging.CommonCharge
import Mathlib.Tactic.Linarith

/-! # Smooth demand with a reserve for entire transverse sections
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Spans Real

variable {ι : Type} {tile : ι → UnitSquare} {δ ρ η κ τ B H D : ℝ}
    {Q : Tube tile δ} {R : Work} {ν : Measure ℝ} {A : Set Point}

private theorem interval_with_reserve {g : Point → ℝ} (ready : Q.Ready R ρ η κ B H)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ π / 8) (ig : Integrable g) (ng : ∀ p, 0 ≤ g p)
    (μ : Measure ℝ)
    (paid : ∀ a b, R.first ≤ a → a ≤ b → b ≤ R.last → b - a ≤ 1 →
      (∀ t ∈ Icc a b, outside R.centers t) →
      (∀ t ∈ Icc a b, ∀ x ∈ Icc 0 Q.D, Q.w x ≠ 0 →
        |fderiv ℝ (sectionAngle tile δ Q.d) (Q.F.position t Q.a + x, t)
          (Q.d.sectionVelocity (capVelocity tile δ) (Q.F.position t Q.a, t), 1)| ≤
          g (Q.F.position t Q.a + x, t)) ∨
        variation Q.M (Q.value R) a b ≤ μ (Ioc a b)) :
    Q.total R ≤ slabTotal Q R + ENNReal.ofReal (∫ z, g z) + μ univ := by
  by_cases fin : μ univ = ∞
  · simp [fin]
  obtain ⟨_,_,flow⟩ := packing_flow
  let V := fun t => ∫ y in R.first..t, bill g y
  obtain ⟨ib,mass⟩ := bill_int ig
  have nn (t) : 0 ≤ bill g t := integral_nonneg fun _ => ng _
  have diff {x y} (h : x ≤ y) : V y - V x = ∫ t in Icc x y, bill g t := by
    unfold V
    rw [intervalIntegral.integral_interval_sub_left (ib.intervalIntegrable ..)
      (ib.intervalIntegrable ..),intervalIntegral.integral_of_le h,integral_Icc_eq_integral_Ioc]
  have mono : Monotone V := fun x y h => sub_nonneg.mp
    ((diff h).symm ▸ (integral_nonneg nn : 0 ≤ ∫ t in Icc x y, bill g t))
  have sep : Spaced R.centers := ready.slabs.separated
  have spaced (x) (hx : x ∈ R.kept) (y) (hy : y ∈ R.kept) (lt : x < y) :
      x + 1 / 8 ≤ y - 1 / 8 := by
    have h := sep _ (included_mem hx).1 _ (included_mem hy).1 lt.ne
    rw [abs_of_neg (sub_neg.mpr lt)] at h
    linarith
  unfold Tube.total
  apply le_trans (join_reserve _ mono ready.timeOrder spaced
    (fun _ m => (included_mem m).2) μ fin ?_)
  · apply add_le_add _ le_rfl
    apply add_le_add
    · exact le_of_eq (Finset.sum_congr rfl fun x m =>
        patched_cost sep Q.discrepancy Q.transform Q.M Q.floor (included_mem m).1)
    apply ENNReal.ofReal_le_ofReal
    rw [diff ready.timeOrder,← mass]
    exact setIntegral_le_integral ib (ae_of_all _ nn)
  intro a b la ab br short clear
  have out (t) (m : t ∈ Icc a b) := outside_included ready.left ready.right
    (Icc_subset_Icc la br m) (clear t m)
  rcases paid a b la ab br short out with active|reserved
  · left
    apply variation_le ready.weight.pos.le mono
    intro x hx y hy xy
    have sub := Icc_subset_Icc hx.1 hy.2
    have cost := wall_change Q.F (flow tile hd hp hs Q.d).1.continuous Q.a
      (sectionAngle_smooth hd hp Q.d) ready.weight.toSectionWeight ig ng xy
      (fun t ht => active t (sub ht))
    rw [diff xy]
    apply le_trans _ cost
    apply mul_le_mul_of_nonneg_left _ ready.weight.pos.le
    rw [Tube.value,profile,profile,patched_outside (out x hx),patched_outside (out y hy)]
    apply (ready.contract ..).trans
    apply (cut_lipschitz ..).trans
    unfold Tube.discrepancy
    exact (abs_abs_sub_abs_le ..).trans_eq (by rw [sub_sub_sub_cancel_right]; rfl)
  exact Or.inr reserved

/-- The smooth bound is required only at sites retained by restrictSites.
The extra term counts actual variation of covered sections of this tube.
All split slab costs are still present at this stage. -/
theorem smooth_reserve {α : Type*} {Z : Windows α} {i : α}
    (ready : Q.Ready R ρ η κ B H) (acc : Accuracy τ ρ η κ)
    (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
    (hp : 0 < δ) (hs : δ ≤ π / 8) (slow : 2 * δ ≤ 1)
    (reg : Z.region Q.d i = Q.region) (cent : Z.centers Q.d i = R.centers)
    (width : ∀ t ∈ Icc R.first R.last, Q.width t ≤ D)
    (law : TimeMeasure (Q.value R) R.first R.last ν)
    (f : TransportDirection → Point → ℝ)
    (ig : Integrable (f Q.d)) (nn : ∀ p, 0 ≤ f Q.d p)
    (cost : ∀ {p}, Active (restrictSites Z A) tile Q.d p ρ η → ∀ v : ℝ, |v| ≤ 2 * δ →
      |fderiv ℝ (sectionAngle tile δ Q.d) p (v, 1)| ≤ f Q.d p) :
    Q.total R ≤ slabTotal Q R + ENNReal.ofReal (∫ p, Q.share f p) +
      ENNReal.ofReal Q.M * Q.withEnds R ν (covered Q R (Metric.cthickening (D + 3) A)) := by
  let Y := covered Q R (Metric.cthickening (D + 3) A)
  let μ := ENNReal.ofReal Q.M • (Q.withEnds R ν).restrict Y
  have total : μ univ = ENNReal.ofReal Q.M * Q.withEnds R ν Y := by
    unfold μ
    rw [smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  have int : Integrable (Q.share f) := ig.indicator Q.measurable
  have pos (p) : 0 ≤ Q.share f p := indicator_nonneg (fun x _ => nn x) p
  apply le_trans (interval_with_reserve ready hd hp hs int pos μ ?_) (le_of_eq (by rw [total]))
  intro a b la ab br short out
  by_cases sub : Icc a b ⊆ Y
  · exact Or.inr (reserve_cost law la ab br sub)
  left
  intro t ht x _ nz
  have mem := Icc_subset_Icc la br ht
  have m : x ∈ Icc 10 (Q.D - 10) := Classical.byContradiction fun h => nz (ready.weight.zero x h)
  have start := ready.start.trans mem.1
  have stop := mem.2.trans ready.stop
  have room := ready.room t ⟨by linarith,by linarith⟩
  unfold Tube.width at room
  have strip' : Q.F.position t Q.a + x ∈ strip Q t :=
    ⟨by linarith [m.1],by linarith [m.2]⟩
  have inside : (Q.F.position t Q.a + x, t) ∈ Q.region :=
    ⟨by dsimp; linarith,by dsimp; linarith,strip'⟩
  have ok : away A (Q.d.physical (Q.F.position t Q.a + x, t)) :=
    Classical.byContradiction fun bad => sub
      (covered_near (fun z => (Q.speed hd hp hs z).trans slow) width
        (Icc_subset_Icc la br) short ht strip' bad)
  rw [Tube.share,indicator_of_mem inside]
  exact cost (restrict_active (ready.active hd hp hs acc reg cent mem (out t ht) nz) ok) _
    (by rw [← Real.norm_eq_abs]; exact Q.speed hd hp hs _)

end SquarePacking.WastedSpace.SharpWaste.Gap
