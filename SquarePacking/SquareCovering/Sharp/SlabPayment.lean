module

public import SquarePacking.SquareCovering.Sharp.CoverWindows
public import SquarePacking.WastedSpace.SharpWaste.Charging.CommonCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Combining smooth intervals and the kept slabs in one window -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {n : ℕ} {tiles : Fin n → UnitSquare} {L δ η ρ κ τ K B H J v : ℝ}
    {Q : CoverTube tiles L δ} {R : Work} {α : Type*} {Z : Windows α} {z : α}

namespace Prepared

variable (T : Prepared Q R ρ η κ B J H)
    (c : Covers tiles (rect L L)) (hl : 0 ≤ L) (opt : n = number ⊤ L)
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (C : Accuracy τ ρ η κ)
    (reg : Z.region Q.d z = Q.region) (cent : Z.centers Q.d z = R.centers)
include T

theorem in_region {p : Point} (mem : p ∈ Q.region) : Quiet tiles L Q.d p η :=
  T.quiet p ⟨⟨mem.1.le, mem.2.1.le⟩,mem.2.2.1.le,mem.2.2.2.le⟩

include hp hs C reg cent
theorem active {t x : ℝ} (ht : t ∈ Icc R.first R.last)
    (out : outside R.centers t) (nz : Q.w x ≠ 0) :
    Active Z (complete tiles L) Q.d (Q.F.position t Q.a + x, t) ρ η := by
  have speed (p) := (velocity_norm tiles L hp Q.d p).trans
    (show 2 * δ ≤ 1 by linarith [Real.pi_le_four])
  have m : x ∈ Icc 10 (Q.D - 10) := Classical.byContradiction fun h => nz (T.weight.zero x h)
  have a : t ∈ Icc (Q.l + 1) (Q.r - 2) :=
    ⟨T.first.1.trans ht.1,ht.2.trans T.last.2⟩
  have room := T.room t ⟨by linarith [a.1],by linarith [a.2]⟩
  unfold Tube.width at room
  have b : Q.F.position t Q.a + x ∈ Icc (Q.F.position t Q.a + 5) (Q.F.position t Q.b - 5) :=
    ⟨by linarith [m.1],by linarith [m.2]⟩
  have site : SmoothSite Q.F Q.a Q.b Q.l Q.r R.centers (Q.F.position t Q.a + x, t) :=
    ⟨a,b,out⟩
  refine ⟨⟨z,?_,by rwa [cent]⟩,?_,fun _ _ l h e =>
    site.extreme speed T.slabs l h e C.split⟩
  · rw [reg]
    exact ⟨by dsimp; linarith [a.1],by dsimp; linarith [a.2],
      by dsimp; linarith [b.1],by dsimp; linarith [b.2]⟩
  rintro y hy i ⟨u,hu,h⟩
  have near := T.quiet (Q.F.position t Q.a + x, t)
    ⟨⟨by dsimp; linarith [a.1],by dsimp; linarith [a.2]⟩,
     by dsimp; linarith [b.1],by dsimp; linarith [b.2]⟩
  exact meetLine.tilt ⟨u,hu,(complete tiles L i).openTile_subset_closedTile h⟩ hy near

include c hl opt in
theorem piece {t : ℝ} (ht : t ∈ R.kept) :
    ∃ (D : Piece ℤ η ρ κ) (K : ℤ × Bool → Contact (BoardIndex n)), D.t = t ∧
      D.variation = Q.slabValue t ∧ Assigned Z (complete tiles L) Q.d z D K := by
  obtain ⟨m,u⟩ := included_mem ht
  obtain ⟨i,j,σ,seed,runs⟩ := T.cont t m
  have inside : t ∈ Icc R.first R.last := u ⟨by linarith,by linarith⟩
  have a := T.first.1.trans inside.1
  have b := inside.2.trans T.last.2
  have next : t + 1 / 2 ∈ Icc Q.l Q.r := ⟨by linarith,by linarith⟩
  have room := T.room t ⟨by linarith,by linarith⟩
  unfold Tube.width at room
  obtain ⟨q,unit,fit⟩ := T.phase _ next
  obtain ⟨A,U,price,paid⟩ := T.price t m
  have quiet (x) (hx : x ∈ Icc (Q.F.position t Q.a) (Q.F.position t Q.a + Q.D)) :
      Quiet tiles L Q.d (x, t) η :=
    T.quiet _ ⟨⟨by dsimp; linarith, by dsimp; linarith⟩,hx.1,by dsimp; linarith [hx.2]⟩
  exact cover_supply Q.F c hl opt price paid quiet
    (fun p => (velocity_norm tiles L hp Q.d p).trans
      (by linarith [Real.pi_le_four])) reg (by rwa [cent]) ⟨a,by linarith⟩ C
    T.weight hp.le hs T.capped T.tiny T.wide (by linarith) T.floor T.contract
    T.accuracy seed runs (T.slow _ next) unit fit

include c hl in
theorem bound
    (f : TransportDirection → Point → ℝ)
    (ig : Integrable (f Q.d)) (nn : ∀ p, 0 ≤ f Q.d p)
    (cost : ∀ {p}, Active Z (complete tiles L) Q.d p ρ η → Quiet tiles L Q.d p η →
      ∀ v : ℝ, |v| ≤ 2 * δ →
      |fderiv ℝ (component tiles L δ Q.d) p (v, 1)| ≤ f Q.d p) :
    Q.total R ≤ slabTotal Q R + ENNReal.ofReal (∫ p, Q.share f p) := by
  obtain ⟨_,_,ctl⟩ := mass_control
  have int : Integrable (Q.share f) := ig.indicator Q.measurable
  have pos (p) : 0 ≤ Q.share f p := indicator_nonneg (fun x _ => nn x) p
  apply interval_charge Q.F (flow c hl (ctl hl c) hp hs Q.d).1.continuous Q.a Q.slope Q.floor
    (smooth_component tiles L hp Q.d) T.weight.toSectionWeight int pos T.timeOrder
    T.slabs.separated T.left T.right T.contract
  intro t ht out x _ nz
  have act := T.active hp hs C reg cent ht out nz
  have m : x ∈ Icc 10 (Q.D - 10) := Classical.byContradiction fun h => nz (T.weight.zero x h)
  have a := T.first.1.trans ht.1
  have b := ht.2.trans T.last.2
  have room := T.room t ⟨by linarith,by linarith⟩
  unfold Tube.width at room
  have inside : (Q.F.position t Q.a + x, t) ∈ Q.region :=
    ⟨by dsimp; linarith,by dsimp; linarith,
      by dsimp; linarith [m.1],by dsimp; linarith [m.2]⟩
  rw [Tube.share,indicator_of_mem inside]
  exact cost act (T.in_region inside) _ (by
    rw [← Real.norm_eq_abs]; exact velocity_norm tiles L hp Q.d _)

end Prepared

end SquarePacking.SquareCovering.Sharp
