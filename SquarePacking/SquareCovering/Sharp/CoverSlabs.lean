module

public import SquarePacking.SquareCovering.Sharp.PaidRows
public import SquarePacking.WastedSpace.SharpWaste.Charging.WindowSlabs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quiet moving windows and separated slab centers -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff

namespace SquarePacking.SquareCovering.Sharp

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging

variable {n : ℕ} {t : Fin n → UnitSquare} {L δ η ρ κ τ K a b l r s u z : ℝ}
    {d : TransportDirection} {F : TransverseFlow (d.sectionVelocity (speed t L δ)) s}

theorem quiet_window (c : Covers t (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (ctl : Control t L (fun p => K * density t L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (F : TransverseFlow (d.sectionVelocity (speed t L δ)) s) (ab : a ≤ b)
    (time : l + 2 ≤ r) (anchor : s ∈ Icc l r)
    (wide : ∀ u ∈ Icc l r, F.position u a + 3 ≤ F.position u b) :
    let B := Restart.swept F (density t L 200 ∘ d.physical) a b l r
    let H := 2 * sectionTilt t L δ d a b s + angleFactor K * B
    B < (η / 32) * (η / 32) → H < δ → H ≤ η / 64 →
      ∀ p ∈ sweptRegion F a b l r, Quiet t L d p η := by
  intro B H small cap tiny p mem
  have vel (q) : ‖d.sectionVelocity (speed t L δ) q‖ ≤ 1 :=
    (velocity_norm t L hp d q).trans (by linarith [Real.pi_le_four])
  obtain ⟨U, _, size, near⟩ := window_mass t L d F vel ab time wide
  have nb : 0 ≤ B := swept_nonneg F (fun _ => ENNReal.toReal_nonneg) a b (anchor.1.trans anchor.2)
  refine ⟨((near p mem).le nb size).trans_lt small, ?_⟩
  intro i q boxq m
  have nd : d.physical q ∈ disk (d.physical p) 4 := by
    obtain ⟨x,y⟩ := mem_box_iff.mp boxq
    exact inner_disk d (x.trans (by norm_num)) (y.trans (by norm_num))
  rw [TransportDirection.closedTile_sectionTile] at m
  have f := (window_angle c hl hk ctl hp hs F ab time anchor wide p mem).2 i ⟨_, nd, m⟩
  exact ((min_le_iff.mp f).resolve_right (not_le.mpr cap)).trans tiny

variable {tiles : Fin n → UnitSquare}

private theorem shared_center (hl : 0 ≤ L)
    {u z t B : ℝ} {u' z' t' x : ℝ}
    (q : Quiet tiles L d (x, t) η) (pe : 0 < η) (se : η ≤ 1 / 10)
    (first : LowerRow (transverse (complete tiles L) d 1) (level (complete tiles L) d)
      (fun k => ((complete tiles L) k).inclination) u z t B)
    (second : LowerRow (transverse (complete tiles L) d 1) (level (complete tiles L) d)
      (fun k => ((complete tiles L) k).inclination) u' z' t' B)
    (common : x ∈ Icc u z) (room : x ∈ Icc (u' + 1) (z' - 1))
    (small : B ≤ 1 / 20) (near : |t - t'| < 1 / 3) :
    |t - t'| ≤ 2 * B := by
  obtain ⟨i, xi, yi, hi⟩ := first x common
  obtain ⟨j, xj, yj, hj⟩ := second (transverse (complete tiles L) d 1 i)
    ⟨by linarith [room.1, abs_le.mp xi], by linarith [room.2, abs_le.mp xi]⟩
  have eq : i = j := by
    by_contra ne
    have near' : (d.sectionTile (complete tiles L i)).center ∈ box (x,t) 4 := by
      rw [mem_box_iff,transverse_center,level_center]
      exact ⟨xi.trans (by linarith),
        abs_le.mpr (by constructor <;> dsimp <;> linarith [abs_le.mp yi])⟩
    have far := cover_separation hl ne (by norm_num : (0:ℝ) < 1/4) (by norm_num : (0:ℝ) < 1/4)
      (by linarith : B ≤ 1/4/4) (by linarith) ((section_inclination _ _).trans hi)
      ((section_inclination _ _).trans hj) near' (q.small.trans_le (by nlinarith))
    simp only [transverse_center,level_center] at far
    exact far.elim (fun w => by linarith) (fun w => w.not_gt
      (abs_lt.mpr (by constructor <;> linarith [abs_le.mp yi, abs_le.mp yj, abs_lt.mp near])))
  subst j
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp yi, abs_le.mp yj])

theorem cover_slabs (c : Covers tiles (rect L L)) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (ctl : Control tiles L (fun p => K * density tiles L 12 p))
    (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (F : TransverseFlow (d.sectionVelocity (speed tiles L δ)) s)
    (ab : a ≤ b) (anchor : s ∈ Icc l r)
    (wide : ∀ u ∈ Icc l r, F.position u a + 12 ≤ F.position u b)
    (quiet : ∀ p ∈ sweptRegion F a b l r, Quiet tiles L d p η)
    (pe : 0 < η) (se : η ≤ 1 / 10) (pr : 0 < ρ) (sr : ρ ≤ 1 / 10) :
    let A := runBudget tiles L δ K ρ d F a b l r
    A < ρ ^ 3 / 1024 → A / (ρ / 2) < δ →
    let X := transverse (complete tiles L) d 1
    let Y := level (complete tiles L) d
    ∃ S, Slabs (heights F X Y a b l r ρ) (rowError A ρ) S ∧
      ∀ t ∈ S, ∃ i j σ,
        let u := F.position t a + 2
        let z := F.position t b - 2
        Seed X Y i j u z t ρ σ ∧
          Persistence X Y (fun k => (complete tiles L k).inclination) i j u z t ρ σ
            (rowError A ρ) := by
  intro A small cap X Y
  let T := heights F X Y a b l r ρ
  let tile := complete tiles L
  let θ := fun i => (tile i).inclination
  have runs (t : ℝ) (ht : t ∈ T) : ∃ i j σ,
      Seed X Y i j (F.position t a + 2) (F.position t b - 2) t ρ σ ∧
      Persistence X Y θ i j (F.position t a + 2) (F.position t b - 2) t ρ σ (rowError A ρ) := by
    obtain ⟨lt, tr, i, j, σ, seed⟩ := ht
    have cost {σ x y : ℝ} := paid_rows c hl hk ctl hp hs F ab anchor lt tr pr sr small cap
      (σ := σ) (z := x) (R := y)
    let u := F.position t a + 2
    let z := F.position t b - 2
    have plus := cost (x := u) (y := z) abs_one
      (fun x hx => ⟨by unfold u at hx; linarith [hx.1], by unfold z at hx; linarith [hx.2]⟩)
    have minus := cost (x := -z) (y := -u) (show |(-1 : ℝ)| = 1 by simp)
      (fun x hx => ⟨by unfold u at hx; linarith [hx.2], by unfold z at hx; linarith [hx.1]⟩)
    refine ⟨i,j,σ,seed,?_⟩
    apply CoverPaid.persist (G := sectionPrice tiles L δ K ρ d (-1) t) seed plus
    rw [show (fun k => -X k) = transverse tile d (-1) by funext k; simp [X,tile,transverse]]
    exact minus
  have lower (t) (ht : t ∈ T) :
      LowerRow X Y θ (F.position t a + 2 + 2) (F.position t b - 2 - 2) t (rowError A ρ) := by
    obtain ⟨i, j, σ, seed, R⟩ := runs t ht
    exact R.lower seed.sign (fun _ => UnitSquare.inclination_nonneg _)
  have vel (p) : ‖d.sectionVelocity (speed tiles L δ) p‖ ≤ 1 :=
    (velocity_norm tiles L hp d p).trans (by linarith [Real.pi_le_four])
  have bound : rowError A ρ ≤ 1 / 20 := by
    rw [rowError, div_le_iff₀ (pow_pos pr 2)]
    linarith only [small, mul_le_mul_of_nonneg_right sr (sq_nonneg ρ), pow_pos pr 2]
  have sub : T ⊆ Icc l r := fun _ ht => ⟨ht.1, by linarith [ht.2.1]⟩
  have cluster (t) (ht : t ∈ T) (s) (hs' : s ∈ T) (close : |t - s| < 1 / 3) :
      |t - s| ≤ 2 * rowError A ρ := by
    have shift (c) : |F.position t c - F.position s c| < 1 / 3 := by
      have lip := (F.lipschitz_trajectory (L := 1) (by simpa using vel) c).dist_le_mul t s
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at lip
      exact lip.trans_lt close
    have room := wide t (sub ht)
    exact shared_center hl (quiet (F.position t a + 6, t) ⟨sub ht,by
      change F.position t a + 6 ∈ Icc (F.position t a) (F.position t b)
      constructor <;> linarith⟩) pe se (lower t ht) (lower s hs')
      (x := F.position t a + 6) ⟨by linarith, by linarith⟩
      ⟨by linarith [abs_lt.mp (shift a)], by linarith [abs_lt.mp (shift b)]⟩ bound close
  obtain ⟨S, D⟩ := choose_slabs (isCompact_Icc.totallyBounded.subset sub) bound cluster
  exact ⟨S, D, fun t ht => runs t (D.seeds t ht)⟩

end SquarePacking.SquareCovering.Sharp
