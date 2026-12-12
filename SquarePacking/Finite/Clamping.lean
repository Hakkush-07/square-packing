module

public import SquarePacking.Finite.WallSpacing

/-! # Clamping an individual placement into a concentric board

The shifted copies need not be disjoint. The cost is estimated on each
individual copy, and only the original tiles are used to sum the mass.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.Finite

/-- A shift places the tile in the required interval and stops as soon as
the trailing edge reaches the wall. -/
def Clamped (L : ℝ) (x : Point → ℝ) (q : UnitSquare) (t : ℝ) : Prop :=
  (∀ p ∈ q.closedTile, x p + t ∈ Icc 0 L) ∧
  (t = 0 ∨ ∃ p ∈ q.closedTile, (0 < t ∧ x p + t = 0) ∨ (t < 0 ∧ x p + t = L))

/-- Upper bound on the integral of the density envelope over any interval
of length 23/16. -/
def envelopeBound : ℝ := 649050539567 / 32000000000

/-- The single-shift estimates supplied by the envelope and chord argument. -/
structure WallGains (L : ℝ) (D : Density) : Prop where
  horizontal : ∀ q t, Clamped L Prod.fst q t →
    D.mass (q.translate (t, 0)) ≤ D.mass q + envelopeBound * |t|
  vertical : ∀ q t, Clamped L Prod.snd q t →
    D.mass (q.translate (0, t)) ≤ D.mass q + envelopeBound * |t|

private theorem clamp_axis {L δ : ℝ} (hL : 16 ≤ L) (hδ : 0 ≤ δ) (hs : δ ≤ 1 / 1000)
    (x : Point → ℝ) (hx : Continuous x) (q : UnitSquare)
    (hoff : ∀ p ∈ q.closedTile, |x p - x q.center| < 709 / 1000)
    (hq : ∀ p ∈ q.closedTile, x p ∈ Icc (-δ) (L + δ)) :
    ∃ t, Clamped L x q t ∧
      |t| ≤ δ * (nearWall (x q.center + δ) + nearWall (L + δ - x q.center)) := by
  have hne : q.closedTile.Nonempty := by
    refine ⟨q.center, ?_⟩
    simp [UnitSquare.closedTile, UnitSquare.coord]
  obtain ⟨p, hp, hm⟩ := q.isCompact_closedTile.exists_isMinOn hne hx.continuousOn
  obtain ⟨r, hr, hM⟩ := q.isCompact_closedTile.exists_isMaxOn hne hx.continuousOn
  have low := (abs_lt.mp (hoff p hp)).1
  have high := (abs_lt.mp (hoff r hr)).2
  have hn := nearWall_nonneg (x q.center + δ)
  have hn' := nearWall_nonneg (L + δ - x q.center)
  by_cases hleft : x p < 0
  · refine ⟨-x p, ⟨fun z hz => ?_, .inr ⟨p, hp, .inl ⟨by linarith, by ring⟩⟩⟩, ?_⟩
    · constructor <;> linarith [show x p ≤ x z from hm hz, show x z ≤ x r from hM hz]
    · have hw : nearWall (x q.center + δ) = 1 := ite_eq_left (by linarith)
      rw [hw, abs_of_pos (by linarith : 0 < -x p)]
      linarith [mul_nonneg hδ hn', (hq p hp).1]
  by_cases hright : L < x r
  · refine ⟨L - x r, ⟨fun z hz => ?_, .inr ⟨r, hr, .inr ⟨by linarith, by ring⟩⟩⟩, ?_⟩
    · constructor <;> linarith [show x p ≤ x z from hm hz, show x z ≤ x r from hM hz]
    · have hw : nearWall (L + δ - x q.center) = 1 := ite_eq_left (by linarith)
      rw [hw, abs_of_neg (by linarith : L - x r < 0)]
      linarith [mul_nonneg hδ hn, (hq r hr).2]
  refine ⟨0, ⟨fun z hz => ?_, .inl rfl⟩, ?_⟩
  · constructor <;> linarith [show x p ≤ x z from hm hz, show x z ≤ x r from hM hz]
  · rw [abs_zero]
    exact mul_nonneg hδ (add_nonneg hn hn')

private theorem clamped_snd {L t : ℝ} {q : UnitSquare} (h : Clamped L Prod.snd q t) (u : ℝ) :
    Clamped L Prod.snd (q.translate (u, 0)) t := by
  constructor
  · intro p hp
    simpa using h.1 _ ((q.mem_closedTile_translate _ p).mp hp)
  · rcases h.2 with hz | ⟨p, hp, ht⟩
    · exact .inl hz
    · exact .inr ⟨p + (u, 0), by simp [hp], by simpa using ht⟩

private theorem fits {L u t : ℝ} {q : UnitSquare} (hx : Clamped L Prod.fst q u)
    (hy : Clamped L Prod.snd q t) :
    ((q.translate (u, 0)).translate (0, t)).closedTile ⊆ rect L L := by
  intro p hp
  simp only [UnitSquare.mem_closedTile_translate] at hp
  constructor
  · simpa using hx.1 _ hp
  · simpa using hy.1 _ hp

theorem WallGains.cost {L d : ℝ} {D : Density} (h : WallGains L D) (hc : D.Covers L L)
    (hL : 16 ≤ L) (hd₀ : 0 ≤ d) (hd : d ≤ 1 / 1000)
    {q : UnitSquare} (hq : q.closedTile ⊆ rect (L + d) (L + d)) :
    1 ≤ D.mass (q.translate (-(d / 2), -(d / 2))) +
      (envelopeBound * (d / 2)) * wallCount (L + d) q.center := by
  let δ := d / 2
  let r := q.translate (-δ, -δ)
  have hs : 0 ≤ δ := by unfold δ; linarith
  have hs' : δ ≤ 1 / 1000 := by unfold δ; linarith
  have hr (p : Point) (hp : p ∈ r.closedTile) :
      p.1 ∈ Icc (-δ) (L + δ) ∧ p.2 ∈ Icc (-δ) (L + δ) := by
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ := hq ((q.mem_closedTile_translate _ p).mp hp)
    simp only [Prod.fst_sub, Prod.snd_sub] at h₁ h₂ h₃ h₄
    unfold δ at *
    constructor <;> constructor <;> linarith
  obtain ⟨u, hu, hcu⟩ := clamp_axis hL hs hs' Prod.fst continuous_fst r
    (fun _ hp => (offset_lt hp).1) (fun p hp => (hr p hp).1)
  obtain ⟨t, ht, hct⟩ := clamp_axis hL hs hs' Prod.snd continuous_snd r
    (fun _ hp => (offset_lt hp).2) (fun p hp => (hr p hp).2)
  have hsum : |u| + |t| ≤ δ * wallCount (L + d) q.center := by
    rw [wallCount, mul_add]
    convert add_le_add hcu hct using 1
    simp only [r, UnitSquare.translate, Prod.fst_add, Prod.snd_add, δ]
    ring_nf
  have hcost := mul_le_mul_of_nonneg_left hsum (show 0 ≤ envelopeBound by
    unfold envelopeBound; norm_num)
  change 1 ≤ D.mass r + envelopeBound * δ * _
  linarith only [hcost, hc _ (fits hu ht), h.horizontal r u hu,
    h.vertical _ t (clamped_snd ht u)]

end SquarePacking.Finite
