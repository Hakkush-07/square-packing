module

public import SquarePacking.Deficiency.MovingWindows.Select
public import SquarePacking.Deficiency.MovingWindows.Interval
public import SquarePacking.WastedSpace.SharpWaste.Charging.Shares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging the smooth part of a moving profile

A nonzero sample is inside the padded region. Detection forces
a nearby staggered contact into an omitted slab, including when a
parallel window ends nearby. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.MovingWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

open scoped NNReal

variable {ι : Type} {tile : ι → UnitSquare} {δ ρ η B : ℝ}
  {Q : Tube tile δ} {R : Work} {α : Type*} {Z : Windows α} {z : α}

def total (Q : Tube tile δ) (R : Work) (s : ℝ → ℝ) :=
  variation Q.M (profile R.centers (difference Q.mean s) id Q.M Q.floor) R.first R.last

def reference (Q : Tube tile δ) (R : Work) (s : ℝ → ℝ) :=
  variation Q.M s R.first R.last

def slabSum (Q : Tube tile δ) (R : Work) (s : ℝ → ℝ) :=
  ∑ t ∈ R.kept, frozen Q.mean s Q.M Q.floor t

namespace Selected

variable (T : Selected Q R ρ η B)
  (hd : Pairwise fun i j => Disjoint (tile i).openTile (tile j).openTile)
  (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (pr : 0 < ρ)
  (reg : Z.region Q.d z = Q.region) (cent : Z.centers Q.d z = R.centers)

include T hd hp hs pr reg cent

theorem sample {t x : ℝ} (ht : t ∈ Icc R.first R.last)
    (out : outside R.centers t) (nz : Q.w x ≠ 0) :
    let p : Point := (Q.F.position t Q.a + x, t)
    p ∈ Q.region ∧ Active Z tile Q.d p ρ η := by
  intro p
  have speed (q) := (Q.speed hd hp hs q).trans (show 2 * δ ≤ 1 by linarith [Real.pi_le_four])
  have m : x ∈ Icc 10 (Q.D - 10) := Classical.byContradiction fun h => nz (T.weight.zero x h)
  have a : t ∈ Icc (Q.l + 1) (Q.r - 2) :=
    ⟨T.start.trans ht.1, ht.2.trans T.stop⟩
  have room := T.room t ⟨by linarith [a.1], by linarith [a.2]⟩
  unfold Tube.width at room
  have b : p.1 ∈ Icc (Q.F.position t Q.a + 5) (Q.F.position t Q.b - 5) :=
    ⟨by dsimp [p]; linarith [m.1], by dsimp [p]; linarith [m.2]⟩
  have site : SmoothSite Q.F Q.a Q.b Q.l Q.r R.centers p := ⟨a, b, out⟩
  have mem : p ∈ Q.region := ⟨by change Q.l < t; linarith [a.1],
    by change t < Q.r; linarith [a.2], show Q.F.position t Q.a < p.1 by linarith [b.1],
    show p.1 < Q.F.position t Q.b by linarith [b.2]⟩
  refine ⟨mem, ⟨z, reg.symm ▸ mem, by rwa [cent]⟩, ?_, fun _ _ l h e =>
    site.extreme speed T.slabs l h e pr⟩
  rintro y hy i ⟨u, hu, hit⟩
  change |u - t| ≤ 1 / 100 at hu
  have lip (c) : |Q.F.position u c - Q.F.position t c| ≤ 1 / 100 := by
    have l := (Q.F.lipschitz_trajectory (L := 1) (by simpa using speed) c).dist_le_mul u t
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at l
    exact l.trans hu
  apply T.flat (y, u)
  · exact ⟨⟨by dsimp; linarith [a.1, abs_le.mp hu], by dsimp; linarith [a.2, abs_le.mp hu]⟩,
      ⟨by dsimp; linarith [b.1, hy.1, abs_le.mp (lip Q.a)],
       by dsimp; linarith [b.2, hy.2, abs_le.mp (lip Q.b)]⟩⟩
  rw [Q.d.closedTile_sectionTile]
  exact (tile i).openTile_subset_closedTile hit

theorem bound (s : ℝ → ℝ) (f : TransportDirection → Point → ℝ)
    (ig : Integrable (f Q.d)) (nn : ∀ p, 0 ≤ f Q.d p)
    (cost : ∀ {p}, Active Z tile Q.d p ρ η → ∀ v : ℝ, |v| ≤ 2 * δ →
      |fderiv ℝ (sectionAngle tile δ Q.d) p (v, 1)| ≤ f Q.d p) :
    total Q R s ≤ slabSum Q R s + (ENNReal.ofReal (∫ p, Q.share f p) + reference Q R s) := by
  obtain ⟨_, _, flow⟩ := packing_flow
  have int : Integrable (Q.share f) := ig.indicator Q.measurable
  have pos (p) : 0 ≤ Q.share f p := indicator_nonneg (fun x _ => nn x) p
  apply moving_interval Q.F (flow tile hd hp hs Q.d).1.continuous Q.a Q.floor s
    (sectionAngle_smooth hd hp Q.d) T.weight.toSectionWeight int pos T.orderTime
    T.slabs.separated T.left T.right
  intro t ht out x _ nz
  obtain ⟨mem, act⟩ := T.sample hd hp hs pr reg cent ht out nz
  rw [Tube.share, indicator_of_mem mem]
  exact cost act _ (by rw [← Real.norm_eq_abs]; exact Q.speed hd hp hs _)

end Selected

end SquarePacking.Deficiency.MovingWindows
