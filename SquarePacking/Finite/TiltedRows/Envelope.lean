module

public import SquarePacking.Finite.TiltedRows.Average
public import SquarePacking.Finite.TiltedRows.Repeat
public import SquarePacking.WastedSpace.Orientations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two-angle lower bound on the number of extra tiles

Take the same row length and tilt on both strips. The estimate is
continuous in the tilt even though the actual number of rows is not.
Perturb the sine upwards to obtain strict slack in the side.
-/

@[expose] public section
noncomputable section

namespace SquarePacking.TiltedRows

open Real Filter WastedSpace WastedSpace.Staircase Goebel.Bands
open scoped Topology

def gain (k N c s h : ℝ) :=
  2 * k * (h - s) - ((2 * N - 1 + 2 * (1 - h) + 2 * (N * s + c)) * (h - s)
    + 2 * (N - 1) * (1 - h) * (1 + s / c))

private theorem both {k b : ℕ} {c s h : ℝ}
    (big : 8 ≤ b + 1) (short : 2 * (b + 1) ≤ k)
    (hc : 0 < c) (hs : 0 < s) (unit : c ^ 2 + s ^ 2 = 1)
    (w : width b c s = b + h) (hp : s ≤ h) (hh : h < 3 / 5) (sl : s < 1 / 2) :
    Fits {0, arccos c} (box (k + h) (k + h))
      ((k : ℝ) ^ 2 + gain k (b + 1) c s h) := by
  let q := k - b
  let r := k - (b + 1)
  have x : b + 1 + r = k := by unfold r; omega
  have y : q + b = k := by unfold q; omega
  have cx : (b : ℝ) + 1 + r = k := by exact_mod_cast x
  have cy : (q : ℝ) + b = k := by exact_mod_cast y
  have qr : ((b : ℝ) + 1) ≤ r := by exact_mod_cast (show b + 1 ≤ r by omega)
  have nb : 8 ≤ (b : ℝ) + 1 := by exact_mod_cast big
  have up : c ≤ 1 := by nlinarith [sq_nonneg s]
  have he := mul_lt_mul_of_pos_left sl (show 0 < (b : ℝ) + 1 by positivity)
  have left := mean_strip (q := q) hc hs unit w hp (by linarith)
  have right := mean_strip (q := r) hc hs unit w hp (by linarith)
  apply (join (by simp) (hs.le.trans hp) (by linarith) x y left right).lower
  apply le_of_eq
  unfold gain meanGain
  rw [show (q : ℝ) = k - (b : ℝ) by linarith, show (r : ℝ) = k - (b : ℝ) - 1 by linarith]
  ring

private theorem perturb {k b : ℕ} {c s e : ℝ}
    (big : 8 ≤ b + 1) (short : 2 * (b + 1) ≤ k)
    (hc : 0 < c) (hs : 0 < s) (unit : c ^ 2 + s ^ 2 = 1)
    (w : width b c s = b + 3 / 5) (sl : s < 0.45)
    (le : e < gain k (b + 1) c s (3 / 5)) :
    ∃ θ h : ℝ, 0 < h ∧ h < 3 / 5 ∧ Fits {0, θ} (box (k + h) (k + h)) ((k : ℝ) ^ 2 + e) := by
  let C (t : ℝ) := √(1 - t ^ 2)
  let H (t : ℝ) := width b (C t) t - b
  have cs : C s = c := by
    unfold C
    rw [show 1 - s ^ 2 = c ^ 2 by linarith, sqrt_sq hc.le]
  have Hs : H s = 3 / 5 := by unfold H; rw [cs,w]; ring
  have cc : ContinuousAt C s := by unfold C; fun_prop
  have ch : ContinuousAt H s := by unfold H width C; fun_prop
  have nz : C s ≠ 0 := by rw [cs]; exact hc.ne'
  have cont : ContinuousAt (fun t => gain k (b + 1) (C t) t (H t)) s := by
    unfold gain
    fun_prop (disch := assumption)
  have good : ∀ᶠ t in 𝓝 s, e < gain k (b + 1) (C t) t (H t) :=
    cont.eventually (lt_mem_nhds (by simpa [cs,Hs] using le))
  have tall : ∀ᶠ t in 𝓝 s, 1 / 2 < H t :=
    ch.eventually (lt_mem_nhds (by rw [Hs]; norm_num))
  have ok := (good.and (tall.and (gt_mem_nhds (show s < 1 / 2 by linarith)))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi s))
  obtain ⟨t,⟨better,ht,half⟩,st⟩ := (ok.and self_mem_nhdsWithin).exists
  change s < t at st
  have tp := hs.trans st
  have cp : 0 < C t := sqrt_pos.mpr (by nlinarith)
  have tu : C t ^ 2 + t ^ 2 = 1 := by
    unfold C; rw [sq_sqrt (by nlinarith)]; ring
  have lower : C t < c := by nlinarith
  have slope : 1 < ((b : ℝ) + 1) * s := by
    unfold width at w
    apply lt_of_mul_lt_mul_right _ hs.le
    linarith only [congrArg (fun z => ((b : ℝ) + 1) * z) unit,
      mul_pos (show 0 < (b : ℝ) + 1 - (((b : ℝ) + 1) * c + s) by linarith)
        (show 0 < 1 + c by positivity), mul_pos hs hc]
  have small : H t < 3 / 5 := by
    unfold H width
    unfold width at w
    rw [← sub_eq_of_eq_add' w]
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ C t + c by positivity)
    linarith only [congrArg (fun z => ((b : ℝ) + 1) * z) tu,
      congrArg (fun z => ((b : ℝ) + 1) * z) unit,
      mul_lt_mul_of_pos_right (show C t + c < ((b : ℝ) + 1) * (t + s) by
        nlinarith [mul_lt_mul_of_pos_left st (show 0 < (b : ℝ) + 1 by positivity)])
        (sub_pos.mpr st)]
  refine ⟨arccos (C t), H t, by linarith, small, ?_⟩
  exact (both big short cp tp tu (by unfold H; ring) (by linarith) small half).lower
    (add_le_add le_rfl better.le)

/-- To obtain a strict packing it suffices to bound the mean at offset 3/5.
The scalar condition is evaluated at the positive root only. -/
theorem envelope {k N : ℕ} {e : ℝ} (big : 8 ≤ N) (short : 2 * N ≤ k)
    (bound : ∀ c s : ℝ, 0 < c → 0 < s → s < 0.45 → c ^ 2 + s ^ 2 = 1 →
      N * c + s = N - (2 / 5 : ℝ) → e < gain k N c s (3 / 5)) :
    ∃ θ h : ℝ, 0 < h ∧ h < 3 / 5 ∧ Fits {0, θ} (box (k + h) (k + h)) ((k : ℝ) ^ 2 + e) := by
  cases N with
  | zero => omega
  | succ b =>
    have nb : 8 ≤ (b : ℝ) + 1 := by exact_mod_cast big
    obtain ⟨c,s,hc,hs,sl,unit,w⟩ := tilt (n := b + (1 : ℝ)) (H := b + (1 : ℝ) - 2 / 5)
      (t := 0.45) (by positivity) (by norm_num) (by linarith) (by linarith) (by nlinarith)
    push_cast at bound
    exact perturb big short hc hs unit (by unfold width; linarith) sl (bound c s hc hs sl unit w)

/-- The width selection and scalar loss comparison checked in arithmetic.py.
Here x is the positive cube root of 5k and x²/5 is the leading optimal width. -/
def WidthCheck : Prop :=
  ∀ (k : ℕ) (x : ℝ), 47 ≤ k → 0 < x → x ^ 3 = 5 * k →
    let N := ⌊x ^ 2 / 5 + 2 * x / 3 + 1 / 2⌋₊
    8 ≤ N ∧ 2 * N ≤ k ∧
    ∀ c s : ℝ, 0 < c → 0 < s → s < 0.45 → c ^ 2 + s ^ 2 = 1 →
      N * c + s = N - (2 / 5 : ℝ) →
      6 * k / 5 - 6 * x ^ 2 / 5 - 2 * x + 2.51 < gain k N c s (3 / 5)

/-- The closed bound is strict in both the count and the side. -/
theorem closed_bound (check : WidthCheck) {k : ℕ} (hk : 47 ≤ k)
    {x : ℝ} (xp : 0 < x) (cube : x ^ 3 = 5 * k) :
    ∃ θ h e : ℝ, 0 < h ∧ h < 3 / 5 ∧ 6 * k / 5 - 6 * x ^ 2 / 5 - 2 * x + 5 / 2 < e ∧
      Fits {0, θ} (box (k + h) (k + h)) ((k : ℝ) ^ 2 + e) := by
  obtain ⟨big, short, cost⟩ := check k x hk xp cube
  obtain ⟨θ,h,hp,hh,fit⟩ := envelope big short cost
  exact ⟨θ,h,_,hp,hh,by linarith,fit⟩

/-- The integer checker supplies a grid, one strip or a joined pair of
the same slope at each of the small sizes. -/
def SmallBoards : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < 512 → ∃ θ e : ℝ,
    (30 * k + 9 - 25 * e) ^ 3 < 100 ^ 3 * (k : ℝ) ^ 2 ∧
    Fits {0, θ} (box (k + 3 / 5) (k + 3 / 5)) ((k : ℝ) ^ 2 + e)

/-- Two orientations suffice for the explicit waste estimate, including
the initial boards. They may depend on k. -/
theorem waste (check : WidthCheck) (small : SmallBoards) {k : ℕ} (hk : 1 ≤ k) :
    orientationWaste 2 (k + 3 / 5) < 4 * (k : ℝ) ^ (2 / 3 : ℝ) := by
  classical
  let u := (k : ℝ) ^ (1 / 3 : ℝ)
  have kp : 0 < (k : ℝ) := by positivity
  have up : 0 < u := by unfold u; positivity
  have cube : u ^ 3 = k := by unfold u; rw [← rpow_mul_natCast kp.le]; norm_num
  rw [show (k : ℝ) ^ (2 / 3 : ℝ) = u ^ 2 by
    unfold u; rw [← rpow_mul_natCast kp.le]; norm_num]
  have cost {θ e : ℝ} (fit : Fits {0, θ} (box (k + 3 / 5) (k + 3 / 5)) ((k : ℝ) ^ 2 + e)) :
      orientationWaste 2 (k + 3 / 5) ≤ 6 * k / 5 + 9 / 25 - e := by
    apply restricted_of_fits (by positivity) {0, θ}
      ((Finset.card_insert_le ..).trans (by simp))
    simp only [Finset.coe_insert, Finset.coe_singleton]
    exact fit.lower (by linarith)
  rcases lt_or_ge k 512 with low | high
  · obtain ⟨θ,e,lt,fit⟩ := small k hk low
    apply (cost fit).trans_lt
    by_contra! le
    have pow := pow_le_pow_left₀ (by positivity : 0 ≤ 100 * u ^ 2)
      (by linarith only [le] : 100 * u ^ 2 ≤ 30 * k + 9 - 25 * e) 3
    linarith only [pow,lt,congrArg (fun z : ℝ => z ^ 2) cube]
  let x := (5 * k : ℝ) ^ (1 / 3 : ℝ)
  have xp : 0 < x := by unfold x; positivity
  have eq : x ^ 3 = 5 * k := by
    unfold x; rw [← rpow_mul_natCast (by positivity : 0 ≤ 5 * (k : ℝ))]; norm_num
  have big : 8 ≤ u := by
    by_contra! lt
    have h := pow_lt_pow_left₀ lt up.le (by decide : (3 : ℕ) ≠ 0)
    linarith only [h,cube,show (512 : ℝ) ≤ k by exact_mod_cast high]
  have le : x ≤ 1.71 * u := by
    by_contra! lt
    have h := pow_le_pow_left₀ (by positivity) lt.le 3
    linarith only [h,eq,cube,kp]
  obtain ⟨θ,h,e,_,hh,g,fit⟩ := closed_bound check (by omega) xp eq
  have padded : Fits {0, θ} (box (k + 3 / 5) (k + 3 / 5)) ((k : ℝ) ^ 2 + e) := by
    apply fit.mono _ le_rfl
    rintro p ⟨a,b,c,d⟩
    exact ⟨a,by linarith,c,by linarith⟩
  apply (cost padded).trans_lt
  linarith only [g,le,pow_le_pow_left₀ xp.le le 2,
    mul_le_mul_of_nonneg_left big up.le, sq_nonneg u]

end SquarePacking.TiltedRows
