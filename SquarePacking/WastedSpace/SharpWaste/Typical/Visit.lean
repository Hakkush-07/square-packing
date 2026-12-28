module

public import SquarePacking.WastedSpace.SharpWaste.Typical.Room
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Visits, trace energy and the principal interval
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Typical

open Spans Charging Filter ThreeAngles Real

variable {f g p : ℝ → ℝ} {x c b h κ r a M T η σ ε d U N u v q β ζ : ℝ}

/-- A global bound for the uncut profile gives an admissible test at
any energy threshold met by the trace. -/
theorem WindowAt.trial (w : WindowAt g p x c b h κ) (px : 0 < x)
    (pe : 0 < ε) (le : κ ≤ excessTolerance σ ε T)
    {A r' : ℝ} (pa : 0 ≤ A) (ma : A ≤ M) (cap : ∀ t, p t ≤ A / x ^ 12)
    (energy : ENNReal.ofReal (2 * (1 - r') - σ) ≤ traceEnergy f) :
    Trials f g x M T ε σ r' (2 * A) := by
  refine ⟨⟨by positivity,by linarith⟩,energy,?_⟩
  refine le_trans ?_ (w.error.trans (ENNReal.ofReal_le_ofReal (by gcongr)))
  apply lintegral_mono
  intro t
  apply ENNReal.ofReal_le_ofReal
  have upper : p t ≤ (2 * A / 2 + ε / 2) / x ^ 12 := (cap t).trans
    (div_le_div_of_nonneg_right (by linarith) (by positivity))
  linarith only [upper,le_abs_self (g t - p t)]

/-- The return inequality forces a visit even before imposing a bound on c. -/
theorem WindowAt.visit (w : WindowAt g p x c b h κ)
    (reg : Regular f g x r T η σ)
    (test : ∀ a' b', Trials f g x M T ε σ a' b' → Direction a' ε d b' U N)
    (px : 0 < x) (pe : 0 < ε) (le : κ ≤ excessTolerance σ ε T)
    (ok : Room a M r u v q β ζ ε) (pa : 0 ≤ a - β) (ma : a - β ≤ M)
    (cut : a - β < x ^ 5) (pd : 0 < d) (nn : 0 ≤ N)
    (hd : |d - √(2 * a)| < ζ) (hn : |N - 2 * a / 3| < ζ) :
    (∃ t, (a - β) / x ^ 12 ≤ p t) ∧ a - β ≤ b := by
  have hit : ∃ t, (a - β) / x ^ 12 ≤ p t := by
    by_contra! no
    exact ok.visit.reject pa pe pd nn hd hn
      (test _ _ (w.trial px pe le pa ma (fun t => (no t).le) reg.energy))
  refine ⟨hit,?_⟩
  obtain ⟨t,high⟩ := hit
  by_contra! small
  exact (div_lt_div_of_pos_right small (by positivity : 0 < x ^ 12)).not_ge
    (high.trans (w.cap (small.trans cut) t))

/-- The energy test shifts the target, leaving the actual board unchanged. -/
theorem WindowAt.energy (w : WindowAt g p x c b h κ)
    (test : ∀ a' b', Trials f g x M T ε σ a' b' → Direction a' ε d b' U N)
    (px : 0 < x) (pe : 0 < ε) (ps : 0 < σ) (le : κ ≤ excessTolerance σ ε T)
    (ok : Room a M r u v q β ζ ε) (pa : 0 ≤ a + u) (ma : a + u ≤ M)
    (cut : a + u < x ^ 5) (pd : 0 < d) (nn : 0 ≤ N)
    (hd : |d - √(2 * a)| < ζ) (hn : |N - 2 * a / 3| < ζ) (cheap : c ≤ a + u) :
    traceEnergy f ≤ ENNReal.ofReal (2 * (1 - r) + v) := by
  have small : b ≤ a + u := by linarith only [w.price,w.floor,cheap]
  have cap (t) : p t ≤ (a + u) / x ^ 12 :=
    (w.cap (small.trans_lt cut) t).trans (by gcongr)
  by_contra! high
  exact ok.energy.reject pa pe pd nn hd hn
    (test _ _ (w.trial px pe le pa ma cap
      ((ENNReal.ofReal_le_ofReal (by linarith only [ps])).trans high.le)))

/-- The variation is for the profile above its floor. Approximation and
the interval bounds are for the uncut profile. -/
def Principal (f g : ℝ → ℝ) (x c a r u v τ : ℝ) :=
  ENNReal.ofReal (2 * (1 - r) - v) ≤ traceEnergy f ∧
  traceEnergy f ≤ ENNReal.ofReal (2 * (1 - r) + v) ∧
  ∃ (p : ℝ → ℝ) (h : ℝ), 0 ≤ h ∧ h ≤ 2 * u ∧ a - u ≤ c - h ∧ c ≤ a + u ∧
    (∫⁻ t in zone x, ENNReal.ofReal |g t - p t|) ≤ ENNReal.ofReal (τ * x ^ 12) ∧
    eVariationOn (fun t => max (p t - h / x ^ 12) 0) univ =
      ENNReal.ofReal (2 * ((c - 2 * h) / x ^ 12)) ∧
    (∀ t, p t ≤ (a + u) / x ^ 12) ∧
    ∃ l s, l ≤ s ∧ (∀ t ∈ Icc l s, (a - 9 * u) / x ^ 12 ≤ p t) ∧
      ∀ t ∉ Icc l s, p t ≤ (a - 2 * u) / x ^ 12

theorem WindowAt.principal {τ : ℝ} (w : WindowAt g p x c b h κ)
    (px : 0 < x) (pu : 0 < u) (tiny : 9 * u < a) (cut : a + u < x ^ 5)
    (le : κ ≤ τ) (low : ENNReal.ofReal (2 * (1 - r) - v) ≤ traceEnergy f)
    (high : traceEnergy f ≤ ENNReal.ofReal (2 * (1 - r) + v)) (cheap : c ≤ a + u)
    (hit : ∃ t, (a - β) / x ^ 12 ≤ p t) (lb : a - β ≤ b) (fine : β ≤ u) :
    Principal f g x c a r u v τ := by
  have fee := w.price
  have small : b ≤ a + u := by linarith only [fee,w.floor,cheap]
  have floor : h ≤ 2 * u := by linarith
  have bound := small.trans_lt cut
  refine ⟨low,high,p,h,w.floor,floor,by linarith,cheap,w.error.trans
    (ENNReal.ofReal_le_ofReal (by gcongr)),?_,?_,?_⟩
  · rw [show c - 2 * h = b - h by linarith only [fee]]
    exact w.variation bound
  · exact fun t => (w.cap bound t).trans (by gcongr)
  obtain ⟨t,ht⟩ := hit
  have reach : (a - 4 * u + h) / x ^ 12 ≤ p t :=
    (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans ht
  obtain ⟨l,s,ls,inside,outside⟩ := w.interval (a + u) (a - 4 * u) small cut
    (by linarith) (by linarith) (by linarith) ⟨t,reach⟩
  refine ⟨l,s,ls,?_,?_⟩
  · rwa [show a - 9 * u = 2 * (a - 4 * u) - (a + u) by ring]
  intro t out
  exact (outside t out).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

end SquarePacking.WastedSpace.SharpWaste.Typical
