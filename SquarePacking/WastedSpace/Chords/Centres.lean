module

public import SquarePacking.WastedSpace.Chords.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Locating tile centres from two families of chords

On every sufficiently full row the centre of each tile is near a
half-integer multiple of cos θ. A second application after exchanging
the coordinates controls both coordinates on a common set of tiles.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Chords

variable {n : ℕ} {L θ : ℝ} (P : Packing (Fin n) L L)

def near (θ x : ℝ) : Prop :=
  ∃ j : ℕ, |x - (j + 1 / 2) * Real.cos θ| ≤ 1 / 256

private theorem row_area (hL : 1 ≤ L) (hθ : |θ| ≤ 1 / 1024) {v y : ℝ}
    (hv : v ≤ 1 / 1024) (hy : regular P θ v y)
    (s : Finset (Fin n)) (hs : ∀ i, aligned (P.tile i) θ → near θ (P.tile i).center.1 → i ∈ s) :
    99 / 100 * L ≤ volume.real (cut (⋃ i ∈ s, (P.tile i).openTile) (Real.tan θ) y) := by
  let t := Real.tan θ
  let U := cut (⋃ i ∈ s, (P.tile i).openTile) t y
  have hc : 0 < Real.cos θ := lt_of_lt_of_le (by norm_num) (small_cos hθ)
  obtain ⟨cross,small,parallel⟩ := hy
  have pos := (count_row P hc (zero_le_one.trans hL) cross parallel).2
  have sub : Icc 0 L ⊆ cut (holes P) t y ∪ U := by
    intro x hx
    by_cases hit : shear t (x, y) ∈ ⋃ i, (P.tile i).openTile
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hit
      have hn : (cut (P.tile i).openTile t y).Nonempty := ⟨x,hi⟩
      obtain ⟨j,hj⟩ := pos i hn
      have hin := hs i (parallel i hn) ⟨j, by linarith [Real.abs_sin_le_abs (x := θ)]⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨i,hin,hi⟩)
    · exact Or.inl ⟨cross x hx,hit⟩
  have f : volume U ≠ ⊤ := by
    have incl : U ⊆ Ioo 0 L := by
      intro x hx
      obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hx
      exact (P.openTile_subset i hi).1
    exact ((measure_mono incl).trans_lt measure_Ioo_lt_top).ne
  have g : volume (cut (holes P) t y) ≠ ⊤ :=
    ((measure_mono (show cut (holes P) t y ⊆ Icc 0 L from fun _ hx => hx.1.1)).trans_lt
      measure_Icc_lt_top).ne
  have total := (measureReal_mono (μ := volume) sub (measure_union_ne_top g f)).trans
    (measureReal_union_le _ _)
  rw [Real.volume_real_Icc,sub_zero,max_eq_left (zero_le_one.trans hL)] at total
  change L ≤ gap P t y + volume.real U at total
  change _ ≤ volume.real U
  unfold t at *
  linarith

private theorem many_centres (hL : 1 ≤ L) (hθ : |θ| ≤ 1 / 1024) {v : ℝ}
    (hv : v ≤ 1 / 1024) {U : Set ℝ} (hm : MeasurableSet U) (hlen : 9 / 10 * L ≤ volume.real U)
    (reg : ∀ y ∈ U, regular P θ v y) :
    ∃ s : Finset (Fin n), 7 / 8 * L ^ 2 ≤ s.card ∧
      ∀ i ∈ s, aligned (P.tile i) θ ∧ near θ (P.tile i).center.1 := by
  classical
  let s := Finset.univ.filter fun i => aligned (P.tile i) θ ∧ near θ (P.tile i).center.1
  let V := ⋃ i ∈ s, (P.tile i).openTile
  have mv : MeasurableSet V :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      (P.tile i).isOpen_openTile.measurableSet
  have sub : V ⊆ rect L L := iUnion₂_subset fun i _ =>
    (P.tile i).openTile_subset_closedTile.trans (P.contained i)
  have f : volume V ≠ ⊤ := by
    apply ((measure_mono sub).trans_lt _).ne
    rw [Packing.volume_rect (zero_le_one.trans hL)]
    exact ENNReal.ofReal_lt_top
  have eq : volume.real V = s.card := by
    unfold V
    rw [measureReal_biUnion_finset (fun _ _ _ _ h => P.disjoint h)
      (fun i _ => (P.tile i).isOpen_openTile.measurableSet) (fun i _ => by simp)]
    simp [measureReal_def]
  obtain ⟨_,hi,loss⟩ := slice_budget mv f sub (Real.tan θ)
  have fin : volume U ≠ ⊤ := by
    intro h
    rw [measureReal_def,h,ENNReal.toReal_top] at hlen
    linarith
  have bound := (setIntegral_mono_on (integrableOn_const fin) hi.integrableOn hm
    (fun y hy => row_area P hL hθ hv (reg y hy) s
      (fun i h a => Finset.mem_filter.mpr ⟨Finset.mem_univ i,h,a⟩))).trans
    (setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => measureReal_nonneg))
  rw [loss,eq,setIntegral_const,smul_eq_mul] at bound
  exact ⟨s,by linarith [mul_le_mul_of_nonneg_right hlen (zero_le_one.trans hL),sq_nonneg L],
    fun _ h => (Finset.mem_filter.mp h).2⟩


private def exchanged : Packing (Fin n) L L where
  tile i := (P.tile i).swapAxes
  contained i := by
    rw [UnitSquare.closedTile_swapAxes]
    intro p hp
    exact ⟨(P.contained i hp).2,(P.contained i hp).1⟩
  disjoint i j h := by
    simp only [UnitSquare.openTile_swapAxes]
    exact (P.disjoint h).preimage _

private theorem orientation_neg (θ : ℝ) : orientation (-θ) = -orientation θ := by
  simp [orientation]

private theorem exchange_sep {b : ℝ} (sep : separated P θ b) :
    separated (exchanged P) (-θ) b := by
  intro i
  rcases sep i with h|h
  · left
    unfold aligned at h
    change orientation (-(P.tile i).angle) = orientation (-θ)
    rw [orientation_neg,orientation_neg,h]
  · right
    rw [UnitSquare.inclination_eq_orientationDist,orientationDist]
    change b ≤ dist (orientation (-(P.tile i).angle)) (orientation 0) / 4
    rw [UnitSquare.inclination_eq_orientationDist,orientationDist] at h
    rw [orientation_neg]
    simpa [dist_eq_norm,show orientation 0 = 0 by simp [orientation]] using h

/-- The row that gives the integer count also has a gap strictly smaller
than the prescribed tolerance v. -/
theorem centre_control :
    ∃ d > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L) {θ b v : ℝ},
      1 ≤ L → 0 < b → 0 < v → v ≤ 1 / 1024 → |θ| ≤ 1 / 1024 → separated P θ b →
      P.waste ≤ d * b * L → P.waste ≤ d * v * L →
      (∃ m : ℕ, L - v < (m : ℝ) * Real.cos θ ∧ (m : ℝ) * Real.cos θ ≤ L) ∧
      ∃ s : Finset (Fin n), 3 / 4 * L ^ 2 ≤ s.card ∧
        ∀ i ∈ s, aligned (P.tile i) θ ∧ near θ (P.tile i).center.1 ∧
          near θ (P.tile i).center.2 := by
  obtain ⟨d,hd,rows⟩ := many_regular
  refine ⟨d,hd,?_⟩
  intro L n P θ b v hl hb hv small hθ sep low full
  have lp := zero_lt_one.trans_le hl
  have neg : |-θ| ≤ 1 / 1024 := by rwa [abs_neg]
  obtain ⟨U,mu,hu,reg⟩ := rows P lp hb hv hθ sep low full
  obtain ⟨V,mv,hv',reg'⟩ := rows (exchanged P) lp hb hv neg (exchange_sep P sep) low full
  constructor
  · obtain ⟨y,hy⟩ : U.Nonempty := by
      by_contra! e
      rw [e,measureReal_empty] at hu
      linarith
    obtain ⟨cross,g,par⟩ := reg y hy
    obtain ⟨m,eq⟩ := (count_row P (by linarith [small_cos hθ] : 0 < Real.cos θ)
      lp.le cross par).1
    have nn : 0 ≤ gap P (Real.tan θ) y := measureReal_nonneg
    exact ⟨m,by linarith,by linarith⟩
  · obtain ⟨s,hs,sx⟩ := many_centres P hl hθ small mu hu reg
    obtain ⟨u,hu,uy⟩ := many_centres (exchanged P) hl neg small mv hv' reg'
    have card : ((s ∪ u).card : ℝ) + (↑(s ∩ u).card : ℝ) = s.card + (u.card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter s u
    have bd : ((s ∪ u).card : ℝ) ≤ L * L := by
      have h : (s ∪ u).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
      exact (Nat.cast_le.mpr h).trans (P.card_le_area lp.le lp.le)
    refine ⟨s ∩ u,by linarith,?_⟩
    intro i hi
    obtain ⟨si,ui⟩ := Finset.mem_inter.mp hi
    have hy : near (-θ) (P.tile i).center.2 := (uy i ui).2
    exact ⟨(sx i si).1,(sx i si).2,by simpa only [near,Real.cos_neg] using hy⟩

end SquarePacking.WastedSpace.Chords
