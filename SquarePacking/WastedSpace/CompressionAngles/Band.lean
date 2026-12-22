module

public import SquarePacking.WastedSpace.CompressionAngles.AlignedEnd
public import SquarePacking.WastedSpace.CompressionAngles.Stacks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting two and three angles in each compressed band -/

@[expose] public section
noncomputable section

namespace SquarePacking.WastedSpace.CompressionAngles

open Staircase Set

/-- The parameters shared by the two bands. The reference length is
integer, and either band can be shorter by up to the stack shortfall. -/
structure Scale where
  q : ℝ
  W : ℕ
  a : Tilt q W
  B : ℕ
  f : Frame
  h : ℝ
  power : (B : ℝ) = q ^ 5
  lo : B - 1 ≤ h
  hi : h < B
  loss : (B - h) * B ≤ 4
  slope : f.t * B ≤ 5
  height : h * f.D = B + f.t
  mu : f.t = 4 * B / ((B : ℝ) ^ 2 - 4)
  short : h = B - 4 * B / ((B : ℝ) ^ 2 + 4)
  spacing : f.D = ((B : ℝ) ^ 2 + 4) / ((B : ℝ) ^ 2 - 4)
  rise : 4 ≤ f.t * B

namespace Scale

variable (s : Scale)

def two : Finset ℝ := {0, s.f.β}
def three : Finset ℝ := {0, s.f.β, s.a.α}
def four : Finset ℝ := {0, s.f.β, s.a.α, Real.arccos (1 - s.a.p)}

theorem big : 10000 ≤ s.q := s.a.large
theorem qp : 1 ≤ s.q := by linarith [s.big]
theorem wide : 1000 * s.q ^ 4 ≤ s.B := by
  linarith only [s.power, mul_le_mul_of_nonneg_right s.big (by positivity : 0 ≤ s.q ^ 4),
    show 0 ≤ s.q ^ 4 by positivity]
theorem long : 100 * s.q ^ 2 ≤ s.h := by
  linarith [s.wide, s.lo, one_le_pow₀ s.qp (n := 2),
    pow_le_pow_right₀ s.qp (show 2 ≤ 4 by decide)]
theorem hp : 0 ≤ s.h := by linarith [s.long, sq_nonneg s.q]
theorem step : s.f.t * s.h ≤ 5 :=
  (mul_le_mul_of_nonneg_left s.hi.le s.f.ht.le).trans s.slope

theorem tilt {ℓ : ℝ} (hi : ℓ ≤ s.q ^ 8) : ℓ * s.f.t ≤ 5 * s.q ^ 3 := by
  have b := s.slope
  rw [s.power] at b
  have q := s.qp
  linarith only [mul_le_mul_of_nonneg_right hi s.f.ht.le,
    mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ s.q ^ 3)]

theorem ends {w : ℝ} (l : s.W + 1 - 6 / s.q ≤ w) (u : w ≤ s.W + 1) :
    EndSupply s.f w s.h s.q s.four s.three := by
  apply s.a.end_supply (s.hi.le.trans_eq s.power) s.long (by rw [← s.power]; exact s.rise)
    s.step l u (by simp [three]) (by simp [three]) _ (by simp [four])
  intro x hx
  simp [four, three] at hx ⊢
  tauto

/-- Use J full stacks and divide the remaining width equally. -/
theorem lift {r : ℕ} {ℓ : ℝ} (lr : s.B ≤ r) (ur : (r : ℝ) ≤ s.q ^ 8)
    (short : 0 ≤ r - ℓ) (eps : (r - ℓ) * s.B ≤ 4) :
    ∃ (J : ℕ) (w : ℝ), ℓ = 2 * w + s.f.t * s.h + J * s.f.D ∧
      s.W + 1 - 6 / s.q ≤ w ∧ w ≤ s.W + 1 := by
  have big := s.big
  have q := s.qp
  have q4 := pow_le_pow_right₀ q (show 1 ≤ 4 by decide)
  rw [pow_one] at q4
  have bp : 0 < (s.B : ℝ) := by linarith [s.wide]
  have sub : 4 + 2 * (s.W + 1) ≤ r := by
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith [s.wide, s.a.scale, (Nat.cast_le.mpr lr : (s.B : ℝ) ≤ r)]
  let J := r - (4 + 2 * (s.W + 1))
  have eq : (J : ℝ) + 4 + 2 * (s.W + 1) = (r : ℝ) := by
    unfold J
    rw [Nat.cast_sub sub]
    push_cast
    ring
  have cost : s.q * J ≤ (s.B : ℝ) ^ 2 := by
    rw [s.power]
    have j : (J : ℝ) ≤ s.q ^ 8 := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans ur
    linarith only [mul_le_mul_of_nonneg_left j (by linarith : 0 ≤ s.q),
      pow_le_pow_right₀ q (show 9 ≤ 10 by decide)]
  have h := end_width (s.W : ℝ) (by linarith : 64 ≤ s.q)
    (by linarith [s.wide] : 4 * s.q ≤ s.B) (Nat.cast_nonneg J) cost short
    ((le_div_iff₀ bp).mpr eps)
  dsimp only at h
  rw [eq, sub_sub_cancel, ← s.mu, ← s.short, ← s.spacing] at h
  exact ⟨J, _, by ring, h.1, h.2.1⟩

/-- Count the middle stacks separately, then include everything in both
ends except the two thin walls in each end. -/
theorem band {r : ℕ} {ℓ : ℝ} (lr : s.B ≤ r) (ur : (r : ℝ) ≤ s.q ^ 8)
    (short : 0 ≤ r - ℓ) (eps : (r - ℓ) * s.B ≤ 4) :
    ∃ P : ℝ → ℝ, 0 ≤ P ∧ ℓ * s.h - 20 * s.q ^ 9 ≤ ∑ θ ∈ s.two, P θ ∧
      ℓ * s.h - 10100 * s.q ^ 6 ≤ ∑ θ ∈ s.three, P θ ∧
      Supplies s.four (box ℓ s.h) (ℓ * s.h - 8100 * s.q ^ 3) P := by
  obtain ⟨J, w, eq, wl, wu⟩ := s.lift lr ur short eps
  obtain ⟨a, an, ac, pa⟩ := s.ends wl wu
  have q := s.big
  have wp : 0 ≤ w := by
    linarith [(div_le_iff₀ (by linarith : 0 < s.q)).mpr (by linarith : (6 : ℝ) ≤ 1 * s.q),
      Nat.cast_nonneg (α := ℝ) s.W]
  have jp := Nat.cast_nonneg (α := ℝ) J
  have jl : (J : ℝ) ≤ ℓ := by
    linarith [mul_le_mul_of_nonneg_left s.f.Dlo jp, mul_nonneg s.f.ht.le s.hp]
  have tilt := s.tilt (jl.trans (le_trans (by linarith : ℓ ≤ (r : ℝ)) ur))
  have bal : s.f.area w s.h + J * (s.B : ℝ) + s.f.area w s.h = ℓ * s.h - J * s.f.t := by
    unfold Frame.area
    linarith only [congrArg (fun x : ℝ => x * s.h) eq, congrArg (fun x : ℝ => J * x) s.height]
  have fill := s.f.assemble_band (by simp [four]) s.height wp eq pa
  have angle : s.f.β ∈ s.two := by simp [two]
  have angle' : s.f.β ∈ s.three := by simp [three]
  refine ⟨a + atAngle s.f.β (J * (s.B : ℝ)) + a,
    add_nonneg (add_nonneg an (mass_nn _ (by positivity))) an, ?_, ?_, fill.lower ?_ le_rfl⟩
  · have len : 2 * w + s.f.t * s.h ≤ 15 * s.q ^ 4 := by
      linarith [s.a.scale, s.step, one_le_pow₀ s.qp (n := 4)]
    have area : 2 * s.f.area w s.h ≤ 15 * s.q ^ 9 := by
      unfold Frame.area
      have pos := s.qp
      linarith only [mul_le_mul len (s.hi.le.trans_eq s.power) s.hp (by positivity)]
    simp only [Pi.add_apply, Finset.sum_add_distrib, mass angle]
    linarith only [bal, area, tilt, pow_le_pow_right₀ s.qp (show 3 ≤ 9 by decide),
      Finset.sum_nonneg (s := s.two) (fun i _ => show 0 ≤ a i from an i)]
  · simp only [Pi.add_apply, Finset.sum_add_distrib, mass angle']
    linarith only [bal, ac, tilt, pow_le_pow_right₀ s.qp (show 3 ≤ 6 by decide),
      show 0 ≤ s.q ^ 6 by positivity]
  · have pos := s.qp
    linarith only [bal, tilt, show 0 ≤ s.q ^ 3 by positivity]

end Scale

end SquarePacking.WastedSpace.CompressionAngles
