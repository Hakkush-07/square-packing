module

public import SquarePacking.CubePacking.CubicWaste.Assembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Strong induction for one affine roof with two integral lengths -/

@[expose] public section
noncomputable section

open Finset

namespace SquarePacking.HypercubePacking.CubicWaste

variable {X Z : ℕ} {b s C n : ℝ}

private theorem grid_roof (X Z : ℕ) (b s : ℝ) :
    Fill (Roof X b s Z) (Z * area X b s - X * Z * (1 + |s| / 2)) := by
  let f (i : ℕ) := (sample b s i - 1) * Z
  have he : ∑ i ∈ range X, f i = Z * area X b s - X * Z * (1 + |s| / 2) := by
    unfold f sample
    rw [← sum_mul, sum_sub_distrib, sum_sub_distrib, sum_mid]
    simp; ring
  rw [← he]
  apply slices cutX (fun i => (i : ℝ)) (fun _ _ h => Nat.cast_le.mpr h)
  intro i hi
  let r := sample b s i
  by_cases hn : r ≤ 1
  · exact Fill.empty (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) (Nat.cast_nonneg _))
  have hpos : 0 ≤ r := by linarith
  have hg : Fill (Box 1 ⌊r⌋₊ Z) (f i) := by
    have h : Fill (Box 1 ⌊r⌋₊ Z) ((⌊r⌋₊:ℝ) * Z) := by simpa using grid 1 ⌊r⌋₊ Z
    exact h.mono (mul_le_mul_of_nonneg_right
      (by change r - 1 ≤ (⌊r⌋₊:ℝ); linarith [Nat.lt_floor_add_one r]) (Nat.cast_nonneg _))
  apply hg.shift i 0 0
  rintro x y z ⟨hx, hx', hy, hy', hz, hz'⟩
  have hi' : (i : ℝ) + 1 ≤ X := by exact_mod_cast hi
  have hn' := Nat.cast_nonneg (α := ℝ) i
  have hu := rounding (s := s) (x := x + i) (i := i) (by linarith) (by linarith)
  have hl := hy'.trans (Nat.floor_le hpos)
  unfold r sample at hl
  simp only [Roof, add_zero, Nat.cast_add, Nat.cast_one]
  exact ⟨⟨by linarith, by linarith, hy, by linarith, hz, hz'⟩, by linarith, by linarith⟩

private theorem base (hC : 1000000 ≤ C) (hn : 1 ≤ n) (hsmall : n ≤ 262144) :
    AtScale C n := by
  intro X Z b s _ _ _ _ hs
  apply (grid_roof X Z b s).mono
  apply sub_le_sub le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (le_div_iff₀ (by linarith : 0 < n)).mpr
  linarith

private theorem remove_grid (X Z k : ℕ) {a s r : ℝ} (h : Fill (Roof X a s Z) r)
    (hb : 0 ≤ a) (hb' : 0 ≤ a + s * X) (he : b = k + a) :
    Fill (Roof X b s Z) ((X : ℝ) * k * Z + r) := by
  have hu : Fill (fun x y z => Roof X b s Z x y z ∧ (k : ℝ) ≤ y) r := by
    apply h.shift 0 k 0
    rintro x y z ⟨hx, hx', hy, hy', hz, hz'⟩
    simp only [Roof, add_zero]
    exact ⟨⟨hx, hx', add_nonneg hy (Nat.cast_nonneg _), by linarith, hz, hz'⟩, by linarith⟩
  apply (grid X k Z).join hu cutY k
  · rintro x y z ⟨hx, hx', hy, hy', hz, hz'⟩
    refine ⟨⟨hx, hx', hy, ?_, hz, hz'⟩, hy'⟩
    rcases le_total 0 s with h | h
    · linarith [mul_nonneg h hx]
    · linarith [mul_le_mul_of_nonpos_left hx' h]
  · exact fun _ _ _ p => p

/-- With bounded length in the slope direction, the variation is at most 8n.
Leaving one extra unit above the grid absorbs rounding in the first and last slices. -/
private theorem slab (j : ℕ) (hC : 1000000 ≤ C) (hn : n = 128 * rad j)
    (hlarge : 262144 < n) (hX : n ^ 2 ≤ X) (hZ : n ^ 2 ≤ Z) (hx : (X : ℝ) ≤ 2 * n ^ 2)
    (hb : n ^ 2 ≤ b) (hb' : n ^ 2 ≤ b + s * X) (hs : |s| * n ≤ 4)
    (ih : ∀ i < j, AtScale C (rad i)) :
    Fill (Roof X b s Z) (Z * area X b s - X * Z * (C / n)) := by
  let h := rad j
  change n = 128 * h at hn
  have hh : 2048 ≤ h := by linarith
  have hv : |s * X| ≤ 8 * n := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) X)]
    linarith only [mul_le_mul_of_nonneg_left hx (abs_nonneg s),
      mul_le_mul_of_nonneg_right hs (show 0 ≤ n by linarith)]
  let r := min b (b + s * X) - h ^ 2 - 1
  have hr : 0 ≤ r := by
    have hm := le_min hb hb'
    unfold r
    rw [hn] at hm
    nlinarith only [hm, hh]
  let k := ⌊r⌋₊
  let u := b - k - h ^ 2
  have hk : (k : ℝ) ≤ r := Nat.floor_le hr
  have hk' : r < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : 1 ≤ u ∧ 1 ≤ u + s * X := by
    unfold r at hk; unfold u
    constructor <;> linarith only [hk, min_le_left b (b + s * X), min_le_right b (b + s * X)]
  have hhi : u ≤ 16 * (128 * h) ∧ u + s * X ≤ 16 * (128 * h) := by
    unfold r at hk'
    unfold u
    rcases min_choice b (b + s * X) with h | h <;> rw [h] at hk' <;>
      constructor <;> linarith only [hk', hn, hh, (abs_le.mp hv).1, (abs_le.mp hv).2]
  have hl := top j hC h rfl hh (hn ▸ hX : (128 * h) ^ 2 ≤ (X : ℝ))
    (hn ▸ hZ : (128 * h) ^ 2 ≤ (Z : ℝ)) (by rwa [← hn]) hlo.1 hlo.2 hhi.1 hhi.2 ih
  have e : b = (k : ℝ) + (h ^ 2 + u) := by unfold u; ring
  apply (remove_grid X Z k hl (by linarith [hlo.1, sq_nonneg h])
    (by linarith [hlo.2, sq_nonneg h]) e).mono
  rw [e, hn]
  unfold area
  exact le_of_eq (by ring)

private theorem append {a b s Z r d e : ℝ} (ha : 0 ≤ a)
    (hl : Fill (Roof a b s Z) d) (hr : Fill (Roof r (b + s * a) s Z) e)
    (hn : 0 ≤ r) : Fill (Roof (a + r) b s Z) (d + e) := by
  have hu : Fill (fun x y z => Roof (a + r) b s Z x y z ∧ a ≤ x) e := by
    apply hr.shift a 0 0
    rintro x y z ⟨hx, hx', hy, hy', hz, hz'⟩
    simp only [Roof, add_zero]
    exact ⟨⟨add_nonneg hx ha, by linarith, hy, by linarith, hz, hz'⟩, by linarith⟩
  apply hl.join hu cutX a
  · rintro x y z ⟨hx, hx', hy, hy', hz, hz'⟩
    exact ⟨⟨hx, by linarith, hy, hy', hz, hz'⟩, hx'⟩
  · exact fun _ _ _ h => h

/-- Split an arbitrarily long base in its slope direction, retaining integer cuts. -/
private theorem extend_length (j : ℕ) (hC : 1000000 ≤ C) (hn : n = 128 * rad j)
    (hlarge : 262144 < n) (ih : ∀ i < j, AtScale C (rad i))
    (M : ℕ) (hM : (M : ℝ) = n ^ 2) : AtScale C n := by
  intro X Z b s hX hZ hb hb' hs
  induction X using Nat.strong_induction_on generalizing b with
  | ind X rec =>
    rcases le_or_gt (X : ℝ) (2 * n ^ 2) with hx | hx
    · exact slab j hC hn hlarge hX hZ hx hb hb' hs ih
    have hm : M ≤ X := by exact_mod_cast (show (M : ℝ) ≤ X by linarith)
    have hm' : 0 < M := by exact_mod_cast (show 0 < (M : ℝ) by nlinarith)
    let Y := X - M
    have he : (X : ℝ) = M + (Y : ℝ) := by unfold Y; rw [Nat.cast_sub hm]; ring
    have hy : Y < X := Nat.sub_lt (by omega) hm'
    have hm0 : 0 ≤ (M : ℝ) := by positivity
    have hy0 : 0 ≤ (Y : ℝ) := by positivity
    have hmid : n ^ 2 ≤ b + s * M := by
      rcases le_total 0 s with h | h
      · linarith [mul_nonneg h hm0]
      · linarith only [hb', mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hm) h]
    have hl := slab (X := M) j hC hn hlarge hM.ge hZ (by linarith) hb hmid hs ih
    have hr := rec Y hy (b + s * M) (by linarith) hmid (by rw [he] at hb'; linarith)
    rw [he]
    exact (append hm0 hl hr hy0).mono (le_of_eq (by unfold area; ring))

/-- The one-roof packing at every dyadic scale. The area formula counts the
entire prism, including the part removed before tilting. -/
theorem one_roof (j : ℕ) {C : ℝ} (hC : 1000000 ≤ C) : AtScale C (rad j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases le_or_gt (rad j) 262144 with h | h
    · exact base hC (rad_one j) h
    have hj : 7 ≤ j := by
      by_contra! he
      have hu : rad j ≤ rad 7 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he.le
      norm_num [rad] at hu h
      linarith
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact extend_length i hC (by rw [rad_add]; ring) h
      (fun a ha => ih a (by omega)) _ (rad_nat _)

end SquarePacking.HypercubePacking.CubicWaste
