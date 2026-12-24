module

public import SquarePacking.Finite.TiltedRows.Join
public import SquarePacking.Finite.Goebel.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite strip certificates and their infinite extensions

A repeatable strip may have unused length. Preserve this padding, add
T − 1 tilted rows, and leave both end columns unchanged. Only the finite
starting data are supplied by the arithmetic checker.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.TiltedRows

open Real WastedSpace.Staircase WastedSpace.CompressionAngles

/-- The finite checker supplies q, R, c, s and the two lifts. -/
def Recipe (θ h : ℝ) (b T length : ℕ) (gain : ℝ) : Prop :=
  ∃ (q R : ℕ) (c s u v : ℝ), q ≤ length ∧ 1 ≤ R ∧
    0 < c ∧ 0 < s ∧ c ^ 2 + s ^ 2 = 1 ∧ arccos c = θ ∧
    (b : ℝ) ≤ (b + 1 : ℝ) * c ∧ width b c s ≤ b + h ∧
    0 ≤ u ∧ 0 ≤ v ∧ (R : ℝ) ≤ room b c s (q + h) u v ∧
    (T : ℝ) - 1 ≤ c * T ∧
    b * (q : ℝ) + gain ≤ ((b : ℝ) + 1) * R + cap b c s u + cap b c s v

theorem Recipe.fit {θ h e : ℝ} {b T l : ℕ} (cert : Recipe θ h b T l e)
    (hp : 0 ≤ h) : Strip {0, θ} b l h e := by
  obtain ⟨q,R,c,s,u,v,padLen,pos,hc,hs,unit,ang,wide,w,hu,hv,size,_,count⟩ := cert
  apply pad (by simp) hp w padLen
  exact (strip (by simp) (by simp [ang]) hc hs unit wide hu hv pos size).lower count

theorem Recipe.repeatStep {θ h e : ℝ} {b T l : ℕ} (cert : Recipe θ h b T l e)
    (ht : 1 ≤ T) : Recipe θ h b T (l + T) (e + (T - (b : ℝ) - 1)) := by
  obtain ⟨q,R,c,s,u,v,padLen,pos,hc,hs,unit,ang,wide,w,hu,hv,size,step,count⟩ := cert
  refine ⟨q + T,R + (T - 1),c,s,u,v,by omega,by omega,hc,hs,unit,ang,wide,w,hu,hv,?_,step,?_⟩
  · rw [Nat.cast_add, Nat.cast_sub ht, Nat.cast_one, Nat.cast_add]
    unfold room at size ⊢
    linarith only [size,step]
  · rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub ht, Nat.cast_one]
    linarith only [count]

/-- Two strips at the specified gain. The lengths include any padding. -/
def Pair (θ h : ℝ) (b T k : ℕ) (gain : ℝ) : Prop :=
  ∃ (q r : ℕ) (e f : ℝ), b + 1 + r = k ∧ q + b = k ∧
    Recipe θ h b T q e ∧ Recipe θ h b T r f ∧ gain ≤ e + f

private theorem step {θ h : ℝ} {a d b T k : ℕ}
    (ht : 1 ≤ T) (hd : 1 ≤ d) (cost : a * T + 2 * (b + 1) * d ≤ 2 * T * d)
    (base : Pair θ h b T k (↑(a * k / d : ℕ) : ℝ)) :
    Pair θ h b T (k + T) (↑(a * (k + T) / d : ℕ) : ℝ) := by
  obtain ⟨q,r,e,f,x,y,left,right,le⟩ := base
  refine ⟨q + T,r + T,_,_,by omega,by omega,left.repeatStep ht,right.repeatStep ht,?_⟩
  have gain : a * (k + T) / d + 2 * (b + 1) ≤ a * k / d + 2 * T := by
    have lo := Nat.div_mul_le_self (a * (k + T)) d
    have hi := Nat.lt_mul_div_succ (a * k) hd
    by_contra! bad
    have m := Nat.mul_le_mul_right d bad
    nlinarith only [lo, hi, cost, m]
  have realGain : (↑(a * (k + T) / d : ℕ) : ℝ) + 2 * ((b : ℝ) + 1) ≤
      (↑(a * k / d : ℕ) : ℝ) + 2 * (T : ℝ) := by exact_mod_cast gain
  linarith only [le,realGain]

/-- One full period of recipes suffices to pack every subsequent board
using the same two orientations. -/
theorem family {θ h : ℝ} {a d b T L : ℕ} (hp : 0 ≤ h) (hh : h ≤ 1)
    (ht : 1 ≤ T) (hd : 1 ≤ d) (cost : a * T + 2 * (b + 1) * d ≤ 2 * T * d)
    (bases : ∀ k, L ≤ k → k < L + T → Pair θ h b T k (↑(a * k / d : ℕ) : ℝ))
    {k : ℕ} (hk : L ≤ k) :
    Fits {0, θ} (box (k + h) (k + h)) (↑(k ^ 2 + a * k / d : ℕ) : ℝ) := by
  have cert : Pair θ h b T k (↑(a * k / d : ℕ) : ℝ) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases small : k < L + T
      · exact bases k hk small
      have more := step ht hd cost (ih (k - T) (by omega) (by omega))
      rwa [Nat.sub_add_cancel (by omega : T ≤ k)] at more
  obtain ⟨q,r,e,f,x,y,left,right,le⟩ := cert
  apply (join (by simp) hp hh x y (left.fit hp) (right.fit hp)).lower
  rw [Nat.cast_add, Nat.cast_pow]
  exact add_le_add le_rfl le

/-- The four hand recipes give one period of sixteen starting at 47.
The overlapping board at 46 has its own exact coordinate certificate. -/
theorem quarter (bases : ∀ k, 47 ≤ k → k < 63 →
    Pair (arccos (3 / √10)) (43 / √10 - 13) 13 16 k (↑(k / 4 : ℕ) : ℝ))
    {k : ℕ} (hk : 47 ≤ k) :
    side 2 (k ^ 2 + k / 4) ≤ k + (43 / √10 - 13) ∧ 43 / √10 - 13 < (0.598 : ℝ) := by
  have hp : 0 ≤ 43 / √10 - 13 := sub_nonneg.mpr
    ((le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]))
  have hh : 43 / √10 - 13 < (0.598 : ℝ) := sub_lt_iff_lt_add.mpr
    ((div_lt_iff₀ (by positivity)).mpr (by
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 10), sqrt_nonneg (10 : ℝ)]))
  have pack := family (a := 1) (d := 4) (T := 16) (b := 13)
    (θ := arccos (3 / √10)) hp (by linarith) (by decide) (by decide) (by decide)
    (by simpa using bases) hk
  exact ⟨by simpa using Goebel.fit_side (by positivity) pack, hh⟩

/-- Height slack at the ends permits a common slope 1/5 from 165. -/
theorem half (bases : ∀ k, 165 ≤ k → k < 207 →
    Pair (arccos (5 / √26)) ((121 * √26 - 614) / 5) 30 42 k (↑(k / 2 : ℕ) : ℝ))
    {k : ℕ} (hk : 165 ≤ k) :
    let h := (121 * √26 - 614) / 5
    side 2 (k ^ 2 + k / 2) ≤ k + h ∧ h < (0.597 : ℝ) := by
  intro h
  have root := sq_sqrt (by norm_num : (0 : ℝ) ≤ 26)
  have hp : 0 ≤ h := by unfold h; nlinarith [sqrt_nonneg (26 : ℝ)]
  have hh : h < 0.597 := by unfold h; nlinarith
  have pack := family (a := 1) (d := 2) (T := 42) (b := 30)
    (θ := arccos (5 / √26)) hp (by linarith) (by decide) (by decide) (by decide)
    (by simpa [h] using bases) hk
  exact ⟨by simpa using Goebel.fit_side (by positivity) pack, hh⟩

end SquarePacking.TiltedRows
