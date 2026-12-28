module

public import SquarePacking.WastedSpace.SharpWaste.Typical.Charges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two incompatible return tests
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Typical

open Spans Charging Filter ThreeAngles Topology Real

/-- The return charge alone rules out both a low cap and excess energy. -/
def fails (a b r ζ ε : ℝ) :=
  (b + ε) * (√(2 * a) + ζ) * (2 * a / 3 + ζ) + 4 * tolerance ε < 16 * (1 - r)

theorem fails.eventually {a b r : ℝ} (gap : b * (2 * a / 3) * √(2 * a) < 16 * (1 - r)) :
    ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), fails a b r ζ ε := by
  have start : ∀ᶠ ζ in 𝓝 (0 : ℝ),
      b * (√(2 * a) + ζ) * (2 * a / 3 + ζ) < 16 * (1 - r) :=
    (show ContinuousAt (fun ζ => b * (√(2 * a) + ζ) * (2 * a / 3 + ζ)) 0 by
      fun_prop).eventually (gt_mem_nhds (by simp only [add_zero]; linarith))
  filter_upwards [start.filter_mono nhdsWithin_le_nhds] with ζ h
  have f : ContinuousAt (fun ε => (b + ε) * (√(2 * a) + ζ) * (2 * a / 3 + ζ) +
      4 * tolerance ε) 0 := by unfold tolerance price distance; fun_prop
  exact (f.eventually (gt_mem_nhds (by simpa [tolerance] using h))).filter_mono
    nhdsWithin_le_nhds

theorem fails.reject {a b r ζ ε d U N : ℝ} (gap : fails a b r ζ ε)
    (pb : 0 ≤ b) (pe : 0 < ε) (pd : 0 < d) (nn : 0 ≤ N)
    (hd : |d - √(2 * a)| < ζ) (hn : |N - 2 * a / 3| < ζ) :
    ¬ Direction r ε d (2 * b) U N := by
  intro h
  have ld : d ≤ √(2 * a) + ζ := by linarith [(abs_lt.mp hd).2]
  have ln : N ≤ 2 * a / 3 + ζ := by linarith [(abs_lt.mp hn).2]
  refine gap.not_ge (h.2.trans ?_)
  rw [show 2 * b / 2 = b by ring]
  have := pd.trans_le ld
  gcongr

structure Room (a M r u v q β ζ ε : ℝ) : Prop where
  small : ε ≤ β
  close : ζ ≤ β
  width : 3 * fraction M ε ≤ q
  budget : 2 * β + a * (3 * fraction M ε) ≤ q * u
  visit : fails a (a - β) r ζ ε
  energy : fails a (a + u) (r - v / 2) ζ ε

theorem room {r u v M q : ℝ} (hu : r < 1) (pm : 0 < M) (pu : 0 < u) (pq : 0 < q)
    (gap : u * (2 * optimizer r / 3) * √(2 * optimizer r) < 8 * v) :
    ∃ β ∈ Ioc (0 : ℝ) u, ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Room (optimizer r) M r u v q β ζ ε := by
  let a := optimizer r
  have pa := optimizer_pos hu
  let β := min u (q * u / 4)
  have pb : 0 < β := lt_min pu (by positivity)
  have strict : 2 * β < q * u := by
    linarith only [mul_pos pq pu,show β ≤ q * u / 4 from min_le_right ..]
  have low := fails.eventually (a := a) (b := a - β) (r := r) (by
    have gain : 0 < β * (2 * a / 3) * √(2 * a) := by unfold a; positivity
    linarith only [gain,show 16 * (1 - r) = a * (2 * a / 3) * √(2 * a) from optimal_return hu])
  have high := fails.eventually (a := a) (b := a + u) (r := r - v / 2) (by
    unfold a
    linarith only [gap,optimal_return hu])
  have small := (ge_mem_nhds pb).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine ⟨β,⟨pb,min_le_left ..⟩,?_⟩
  filter_upwards [low,high,small] with ζ l h fine
  have cf : ContinuousAt (fraction M) 0 := by
    unfold fraction
    fun_prop (disch := positivity)
  have width : ∀ᶠ ε in 𝓝 (0 : ℝ), 3 * fraction M ε ≤ q :=
    (cf.const_mul 3).eventually (ge_mem_nhds (by simpa [fraction] using pq))
  have sum : ∀ᶠ ε in 𝓝 (0 : ℝ), 2 * β + a * (3 * fraction M ε) ≤ q * u :=
    (((cf.const_mul 3).const_mul a).const_add (2 * β)).eventually
      (ge_mem_nhds (by simpa [fraction] using strict))
  filter_upwards [l,h,small,(width.and sum).filter_mono nhdsWithin_le_nhds] with ε l' h' fe c
  exact ⟨fe,fine,c.1,c.2,l',h'⟩

end SquarePacking.WastedSpace.SharpWaste.Typical
