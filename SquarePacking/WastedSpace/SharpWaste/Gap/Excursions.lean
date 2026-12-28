module

public import SquarePacking.WastedSpace.SharpWaste.Gap.Agreement
public import SquarePacking.WastedSpace.SharpWaste.Spans.Peak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A third trip costs two more variations
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real

variable {a b c y x z l r : ℝ} {f : ℝ → ℝ}

private theorem split_var (f : ℝ → ℝ) (ab : a ≤ b) (bc : b ≤ c) :
    eVariationOn f (Icc a b) + eVariationOn f (Icc b c) = eVariationOn f (Icc a c) := by
  simpa only [univ_inter] using eVariationOn.Icc_add_Icc f ab bc (mem_univ _)

theorem two_visits (hc : 0 ≤ c) (ax : x ∈ Icc a y) (bz : z ∈ Icc y b)
    (fa : f a = 0) (fy : f y = 0) (fb : f b = 0) (fx : f x = c) (fz : f z = c) :
    ENNReal.ofReal (4 * c) ≤ eVariationOn f (Icc a b) := by
  have u := peak_bound ax fa fy
  have v := peak_bound bz fy fb
  rw [fx] at u
  rw [fz] at v
  rw [← split_var f (ax.1.trans ax.2) (bz.1.trans bz.2),show 4 * c = 2 * c + 2 * c by ring,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add u v

/-- Filling gaps only between observed high points avoids accumulating
errors caused by arbitrarily many components of the discarded times. -/
def fill (S : Set ℝ) := {t | ∃ x ∈ S, ∃ z ∈ S, x ≤ t ∧ t ≤ z}

theorem fill_mem {S : Set ℝ} (m : x ∈ S) : x ∈ fill S := ⟨x,m,x,m,le_rfl,le_rfl⟩

theorem fill_connected (S : Set ℝ) : OrdConnected (fill S) := by
  constructor
  rintro x ⟨l,hl,_,_,le,_⟩ y ⟨_,_,r,hr,_,hi⟩ z hz
  exact ⟨l,hl,r,hr,le.trans hz.1,hz.2.trans hi⟩

theorem fill_inside {S : Set ℝ} (h : S ⊆ Icc a b) : fill S ⊆ Icc a b := by
  rintro z ⟨x,hx,y,hy,l,r⟩
  exact ⟨(h hx).1.trans l,r.trans (h hy).2⟩

/-- Either a third round trip is paid or each span is a single
interval on the observations. L and R can omit an arbitrary set of times. -/
theorem two_excursions {L R : Set ℝ} (hc : 0 ≤ c) (fa : f a = 0) (fy : f y = 0) (fb : f b = 0)
    (left : L ⊆ Icc a y) (right : R ⊆ Icc y b) (nl : L.Nonempty) (nr : R.Nonempty)
    (vl : ∀ t ∈ L, f t = c) (vr : ∀ t ∈ R, f t = c) :
    ENNReal.ofReal (4 * c) ≤ eVariationOn f univ ∧
    (eVariationOn f univ < ENNReal.ofReal (6 * c) → ∀ t ∈ fill L ∪ fill R, f t ≠ 0) := by
  obtain ⟨l,hl⟩ := nl
  obtain ⟨r,hr⟩ := nr
  have sub := eVariationOn.mono f (subset_univ (Icc a b))
  refine ⟨(two_visits hc (left hl) (right hr) fa fy fb (vl l hl) (vr r hr)).trans sub,?_⟩
  intro small t ht zero
  apply (not_le.mpr small)
  apply le_trans _ sub
  rw [← split_var f ((left hl).1.trans (left hl).2) ((right hr).1.trans (right hr).2)]
  rcases ht with ⟨u,hu,v,hv,ut,tv⟩|⟨u,hu,v,hv,ut,tv⟩
  · have a' := two_visits hc ⟨(left hu).1,ut⟩ ⟨tv,(left hv).2⟩ fa zero fy (vl _ hu) (vl _ hv)
    have b' := peak_bound (right hr) fy fb
    rw [vr _ hr] at b'
    rw [show 6 * c = 4 * c + 2 * c by ring,ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add a' b'
  have a' := peak_bound (left hl) fa fy
  rw [vl _ hl] at a'
  have b' := two_visits hc ⟨(right hu).1,ut⟩ ⟨tv,(right hv).2⟩ fy zero fb (vr _ hu) (vr _ hv)
  rw [show 6 * c = 2 * c + 4 * c by ring,ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add a' b'

def scaled (p b : ℝ) (f : ℝ → ℝ) (t : ℝ) := (p - 2 * b) * truncate p b (f t)

theorem scaled_variation {p b : ℝ} (sep : 2 * b < p) (f : ℝ → ℝ) :
    eVariationOn (scaled p b f) univ ≤ eVariationOn f univ := by
  apply variation_mono
  intro x _ y _
  rw [scaled,scaled,← mul_sub,abs_mul,abs_of_pos (sub_pos.mpr sep)]
  exact truncate_variation sep _ _

end SquarePacking.WastedSpace.SharpWaste.Gap
