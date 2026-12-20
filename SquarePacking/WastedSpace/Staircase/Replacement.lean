module

public import SquarePacking.WastedSpace.Staircase.Height
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Replacing a rectangle in the integer core

Choose the number of tiles in a stack so that the gap below the next integer
height is smaller than the cosine defect. Reflection changes the sign of the
stack angle, allowing it to coincide with the angle of the staircase layers.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.Staircase

/-- Reflection in the vertical midline, retaining a specified stack count. -/
theorem Supplies.reflect {A A' : Set ℝ} {B H b θ r : ℝ}
    (h : Supplies A (box B H) b (atAngle θ r)) (angles : ∀ x ∈ A, -x ∈ A') :
    Supplies A' (box B H) b (atAngle (-θ) r) := by
  obtain ⟨n, f, hn, ha, hu, hd, hc⟩ := h
  let g := fun i => UnitSquare.mk (B - (f i).center.1, (f i).center.2) (-(f i).angle)
  have pull (i : Fin n) (z : Point) (hz : z ∈ (g i).openTile) :
      (B - z.1, z.2) ∈ (f i).openTile := by
    have e : (f i).coord (B - z.1, z.2) = (-((g i).coord z).1, ((g i).coord z).2) := by
      ext <;> simp only [UnitSquare.coord, g, Real.cos_neg, Real.sin_neg] <;> ring
    simp only [UnitSquare.openTile, mem_preimage, mem_prod, mem_Ioo, e] at hz ⊢
    exact ⟨by constructor <;> linarith [hz.1.1, hz.1.2], hz.2⟩
  refine ⟨n, g, hn, fun i => angles _ (ha i), fun i z hz => ?_,
    fun i j hij => disjoint_left.mpr fun {z} h₁ h₂ =>
      disjoint_left.mp (hd hij) (pull i z h₁) (pull j z h₂), fun x => ?_⟩
  · obtain ⟨a,b,c,d⟩ := hu i (pull i z hz)
    exact ⟨by linarith, by linarith, c, d⟩
  · simp only [g, atAngle, neg_eq_iff_eq_neg]
    simpa only [atAngle, neg_eq_iff_eq_neg] using hc (-x)

/-- The two complementary rectangles admit exact grids. -/
theorem Supplies.in_grid {A : Set ℝ} {B H k : ℕ} {b : ℝ} {p : ℝ → ℝ}
    (h : Supplies A (box B H) b p) (ha : 0 ∈ A) (bw : B ≤ k) (hh : H ≤ k) :
    Supplies A (box k k) (k ^ 2 - (B : ℝ) * H + b)
      (atAngle 0 (k ^ 2 - (B : ℝ) * H) + p) := by
  have b' : (B : ℝ) ≤ k := by exact_mod_cast bw
  have h' : (H : ℝ) ≤ k := by exact_mod_cast hh
  let bot := {z | z ∈ box k k ∧ z.2 < H}
  let side := {z | z ∈ bot ∧ B < z.1}
  let top := {z | z ∈ box k k ∧ H < z.2}
  have sub : box B H ⊆ bot := by
    rintro z ⟨a,b,c,d⟩
    exact ⟨⟨a,b.trans_le b',c,d.trans_le h'⟩,d⟩
  have right : ∀ z ∈ box (↑(k - B)) H, (B + z.1, 0 + z.2) ∈ side := by
    rintro z ⟨a,b,c,d⟩
    rw [Nat.cast_sub bw] at b
    simp only [side, bot, box, mem_ofPred_eq, zero_add]
    exact ⟨⟨⟨by positivity,by linarith,c,d.trans_le h'⟩,d⟩,by linarith⟩
  have up : ∀ z ∈ box k (↑(k - H)), (0 + z.1, H + z.2) ∈ top := by
    rintro z ⟨a,b,c,d⟩
    rw [Nat.cast_sub hh] at d
    simp only [top, box, mem_ofPred_eq, zero_add]
    exact ⟨⟨a,b,by positivity,by linarith⟩,by linarith⟩
  have s := ((Fits.grid (mem_singleton (0 : ℝ)) (k - B) H).single ha).move B 0 right
  have u := ((Fits.grid (mem_singleton (0 : ℝ)) k (k - H)).single ha).move 0 H up
  have base := s.add h (fun _ hz => hz.1) sub (fun _ a b => (not_lt_of_ge a.2.le) b.2.1)
  apply (u.add (T := box k k) base (fun _ hz => hz.1) (fun _ hz => hz.1)
    (fun _ a b => (not_lt_of_ge a.2.le) b.2)).lower
  · rw [Nat.cast_sub bw, Nat.cast_sub hh]
    exact le_of_eq (by ring)
  · intro x
    simp only [Pi.add_apply, atAngle, Nat.cast_sub bw, Nat.cast_sub hh]
    split <;> exact le_of_eq (by ring)

/-- For a target height u, choose d = ⌊Δu⌋ and n = ⌈(d+p)/Δ⌉.
The unused height in the integer rectangle is less than Δ. -/
theorem rounded_height {u Δ p : ℝ} (hp : 0 ≤ p) (ps : p ≤ 1 / 2)
    (hd : 0 < Δ) (ds : Δ ≤ 1 / 4) (hu : 1 ≤ Δ * u) :
    ∃ (H n : ℕ) (h : ℝ), h = n * (1 - Δ) + p ∧
      u / 3 ≤ h ∧ h ≤ H ∧ (H : ℝ) ≤ 2 * u ∧ H - h < Δ := by
  let d := ⌊Δ * u⌋₊
  let n := ⌈((d : ℝ) + p) / Δ⌉₊
  have up : 0 ≤ u := nonneg_of_mul_nonneg_right (zero_le_one.trans hu) hd
  have lo : Δ * u < d + 1 := Nat.lt_floor_add_one _
  have hi : (d : ℝ) ≤ Δ * u := Nat.floor_le (by linarith)
  have dp : (1 : ℝ) ≤ d := by
    have : 1 ≤ d := Nat.le_floor (by simpa using hu)
    exact_mod_cast this
  have lb : (d : ℝ) + p ≤ n * Δ := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have ub : (n : ℝ) * Δ < (d : ℝ) + p + Δ := by
    have a := Nat.ceil_lt_add_one (show 0 ≤ ((d : ℝ) + p) / Δ by positivity)
    have b := mul_lt_mul_of_pos_right a hd
    rw [add_mul, div_mul_cancel₀ _ hd.ne'] at b
    linarith
  have dn : d ≤ n := by
    have b : (d : ℝ) ≤ n := by
      linarith [mul_le_mul_of_nonneg_left ds (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast b
  have nlo : u / 2 ≤ n := by apply le_of_mul_le_mul_right _ hd; linarith
  have nhi : (n : ℝ) ≤ 2 * u := by apply le_of_mul_le_mul_right _ hd; linarith
  refine ⟨n - d,n,n * (1 - Δ) + p,rfl,?_,?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left ds (Nat.cast_nonneg (α := ℝ) n)]
  all_goals rw [Nat.cast_sub dn]; linarith

namespace Frame

variable (f : Frame)

/-- Use the staircase tilt as a stack angle, temporarily with reversed sign. -/
private theorem reversed {n : ℕ} {h : ℝ} (sm : f.s ≤ 1 / 1000000)
    (eq : h = n * (1 - f.t) + f.p) :
    ∃ g : Frame, g.t = f.s ∧ g.β = -f.γ ∧ h * g.D = n + g.t := by
  let g : Frame :=
    { Frame.ofSlope f.s f.sp sm with
      β := -f.γ
      cos_pos := by rw [Real.cos_neg, f.cos_eq]; exact f.cpos
      sin_eq := by
        rw [Real.sin_neg, Real.cos_neg, f.cos_eq]
        change -f.p = -f.s * f.c
        linarith [f.cs] }
  refine ⟨g,rfl,rfl,?_⟩
  have gc : g.C = f.c := by
    change Real.cos (-f.γ) = 1 - f.t
    rw [Real.cos_neg,f.cos_eq]
  apply mul_right_cancel₀ g.Cp.ne'
  rw [mul_assoc, mul_comm g.D, g.CD, mul_one, gc]
  change h = (n + f.s) * f.c
  change h = n * f.c + f.p at eq
  linarith [f.cs]

/-- A replacement using only the old positive tilt and upright tiles.
The width B controls the population independently of the waste bound. -/
theorem positive_patch {v : ℝ} {B : ℕ} (hv : 4000000 ≤ v)
    (tl : 1 ≤ f.t * v ^ 2) (pv : f.p * v ≤ 3)
    (lo : v ^ 3 ≤ B) (hi : (B : ℝ) ≤ 2 * v ^ 4) :
    ∃ H : ℕ, (H : ℝ) ≤ 2 * v ^ 3 ∧
      Supplies f.angles (box B H) (B * (H : ℝ) - 40 * v ^ 3)
        (atAngle f.γ (B * v ^ 3 / 6)) := by
  have vp : 0 < v := by linarith
  have v3 : 100 ≤ v ^ 3 := by
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4000000) hv 3]
  have sv : f.s * v ≤ 4 := by linarith [mul_le_mul_of_nonneg_right f.shi vp.le]
  have sm : f.s ≤ 1 / 1000000 := by linarith [mul_le_mul_of_nonneg_left hv f.sp.le]
  have tt : 1 ≤ f.t * v ^ 3 := by
    linarith [mul_le_mul_of_nonneg_right tl vp.le]
  obtain ⟨H,n,h,eq,hl,hH,hu,r⟩ := rounded_height f.pnn (by linarith [f.psmall])
    f.ht (by linarith [f.small]) tt
  obtain ⟨g,gt,gb,height⟩ := f.reversed sm eq
  have hp : 0 ≤ h := by linarith
  have sw : 2 + g.t * h ≤ B / 4 := by
    rw [gt]; linarith [mul_le_mul_of_nonneg_right sm hp]
  have sl : B * f.s ≤ 8 * v ^ 3 := by
    linarith only [mul_le_mul_of_nonneg_right hi f.sp.le,
      mul_le_mul_of_nonneg_right sv (show 0 ≤ v ^ 3 by positivity)]
  have ends (W : ℝ) (hW : W ∈ Icc (0 : ℝ) (0 + 1)) :
      Fits {0, g.β} (g.trapezoid W h) (g.area W h - (1 + 3 * h)) := by
    exact (g.grid_aux (A := {0, g.β}) (by simp) H hW.1 hp hH).lower (by linarith [hW.2])
  have band := g.band_with_counts (by simp : g.β ∈ ({0, g.β} : Set ℝ))
    height le_rfl hp (by linarith : g.t * h + 2 * 0 ≤ (B : ℝ)) ends
  have refl := band.reflect (A' := f.angles) (by
    rintro x (rfl | hx)
    · simp [angles]
    · rw [mem_singleton_iff] at hx
      simp [hx,gb,angles])
  rw [gb, neg_neg, gt] at refl
  refine ⟨H,hu,refl.mono ?_ ?_ (atAngle_mono _ ?_)⟩
  · rintro z ⟨a,b,c,d⟩
    exact ⟨a,b,c,d.trans_le hH⟩
  · have ts : f.t ≤ f.s := by linarith [f.slo,f.t_le,f.ht]
    linarith [mul_le_mul_of_nonneg_left (r.le.trans ts) (Nat.cast_nonneg (α := ℝ) B)]
  · rw [gt] at sw
    have bs : B * f.s ≤ (B : ℝ) / 2 := by
      linarith [mul_le_mul_of_nonneg_left sm (Nat.cast_nonneg (α := ℝ) B)]
    linarith only [mul_le_mul_of_nonneg_right sw hp, bs,
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) B),
      mul_le_mul_of_nonneg_left v3 (Nat.cast_nonneg (α := ℝ) B), Nat.cast_nonneg (α := ℝ) B]

end Frame

end SquarePacking.WastedSpace.Staircase
