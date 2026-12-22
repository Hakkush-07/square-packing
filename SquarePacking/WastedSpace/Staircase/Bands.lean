module

public import SquarePacking.WastedSpace.Staircase.Ends
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Stacks in a band and the two corner bands of a square

A stack occupies one strip of width D in the coordinate X. Its upper and lower
ends touch the two walls exactly. Both bands reuse the same set of angles.
-/

@[expose] public section
noncomputable section

open Set

namespace SquarePacking.WastedSpace.Staircase

namespace Frame

variable (f : Frame)

def stack (W : ℝ) (i j : ℕ) : UnitSquare :=
  tileAt f.β (W + i * f.D + f.t * (f.t * f.C + j * f.C)) (f.t * f.C + j * f.C)

theorem stack_coords {W : ℝ} {i j : ℕ} {z : Point} (hz : z ∈ (f.stack W i j).openTile) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      f.X z = W + (i + u) * f.D ∧ z.2 = ((1-u) * f.t + (j + v)) * f.C := by
  obtain ⟨u,v,hu,hU,hv,hV,hx,hy⟩ := inside_tile hz
  rw [f.sin_eq, show Real.cos f.β = f.C from rfl] at hx hy
  refine ⟨u,v,hu,hU,hv,hV,?_,by linarith⟩
  unfold X
  rw [hx,hy,f.Dformula]; ring

theorem stack_fit {A : Set ℝ} (ang : f.β ∈ A) {h : ℝ} {n : ℕ} (height : h * f.D = n + f.t)
    (W : ℝ) (J : ℕ) : Fits A {z | 0 < z.2 ∧ z.2 < h ∧ W < f.X z ∧ f.X z < W + J * f.D}
      ((J : ℝ) * n) := by
  let g (a : Fin J × Fin n) := f.stack W a.1 a.2
  apply Fits.of_family g (by simp) (fun _ => ang)
  · intro a z hz
    obtain ⟨u,v,hu,hU,hv,hV,hx,hy⟩ := f.stack_coords hz
    have ui : 0 < a.1.val + u := by positivity
    have uj : (a.1.val : ℝ) + u < J := by
      linarith [show (a.1.val : ℝ) + 1 ≤ J by exact_mod_cast a.1.isLt]
    have vj : (a.2.val : ℝ) + v < n := by
      linarith [show (a.2.val : ℝ) + 1 ≤ n by exact_mod_cast a.2.isLt]
    have he : h = (n + f.t) * f.C := by
      rw [← height, mul_assoc, mul_comm f.D, f.CD, mul_one]
    have pos := zero_lt_one.trans_le f.Dlo
    refine ⟨?_, ?_, by linarith [mul_pos ui pos],
      by linarith [mul_lt_mul_of_pos_right uj pos]⟩
    · rw [hy]
      exact mul_pos (add_pos (mul_pos (sub_pos.mpr hU) f.ht)
        (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hv)) f.Cp
    · rw [hy, he]
      apply mul_lt_mul_of_pos_right _ f.Cp
      linarith [mul_pos hu f.ht]
  · intro a b z ha hb
    obtain ⟨u,v,hu,hU,hv,hV,hx,hy⟩ := f.stack_coords ha
    obtain ⟨p,q,hp,hP,hq,hQ,hx',hy'⟩ := f.stack_coords hb
    have e := mul_right_cancel₀ (zero_lt_one.trans_le f.Dlo).ne'
      (add_left_cancel (hx.symm.trans hx'))
    have i := index_eq hu hU hp hP e
    have up : u = p := by rw [i] at e; linarith
    rw [up] at hy
    exact Prod.ext (Fin.ext i) (Fin.ext
      (index_eq hv hV hq hQ (add_left_cancel (mul_right_cancel₀ f.Cp.ne' (hy.symm.trans hy')))))

/-- A grid in each successive horizontal unit strip. This fills the end
trapezoids when only the grid and one stack angle are allowed. -/
theorem grid_aux {A : Set ℝ} (ang : 0 ∈ A) (n : ℕ) {h W : ℝ} (hw : 0 ≤ W)
    (hh : 0 ≤ h) (bound : h ≤ n) :
    Fits A (f.trapezoid W h) (f.area W h - W - 3 * h) := by
  induction n generalizing h W with
  | zero =>
    rw [Nat.cast_zero] at bound
    have : h = 0 := by linarith
    subst h
    apply (Fits.grid ang 0 0).mono
    · rintro z ⟨x,x',_⟩; simp at x'; linarith
    · simp [area, hw]
  | succ n ih =>
    by_cases h1 : h < 1
    · apply (Fits.grid ang 0 0).mono
      · rintro z ⟨x,x',_⟩; simp at x'; linarith
      · unfold area
        have th := mul_le_of_le_one_right f.ht.le h1.le
        have tu : f.t * h ≤ 1 := by linarith [f.small]
        simp only [Nat.cast_zero, mul_zero]
        linarith [mul_le_of_le_one_right hw h1.le, mul_le_mul_of_nonneg_right tu hh]
    have ge := le_of_not_gt h1
    rw [Nat.cast_succ] at bound
    have more := ih (show 0 ≤ W + f.t by linarith [f.ht])
      (sub_nonneg.mpr ge) (by linarith)
    let bot := {z | z ∈ f.trapezoid W h ∧ z.2 < 1}
    let top := {z | z ∈ f.trapezoid W h ∧ 1 < z.2}
    have bottom : Fits A bot (W - 1) := by
      refine ((Fits.columns ang 1 hw).turn W 0 ?_).lower (by simp)
      · rintro z ⟨x,x',y,y'⟩
        simp only [bot, trapezoid, X, mem_ofPred_eq, zero_add]
        rw [Nat.cast_one] at x'
        exact ⟨⟨by linarith, by linarith [mul_pos f.ht x], x, by linarith⟩, x'⟩
    have shift : ∀ z ∈ f.trapezoid (W + f.t) (h - 1), (0 + z.1, 1 + z.2) ∈ top := by
      rintro z ⟨x,hx,y,hy⟩
      unfold X at hx
      simp only [top, trapezoid, X, mem_ofPred_eq, zero_add]
      exact ⟨⟨x, by linarith, by linarith, by linarith⟩, by linarith⟩
    apply (bottom.add (T := f.trapezoid W h) (more.move 0 1 shift)
      (fun _ hz => hz.1) (fun _ hz => hz.1) (fun _ h₁ h₂ => (not_lt_of_ge h₁.2.le) h₂.2)).lower
    unfold area
    linarith [f.small]

/-- Assemble a band for a prescribed number of stacks, retaining
the contributions of both ends at every angle. -/
theorem assemble_band {A : Set ℝ} {h ℓ W b : ℝ} {n J : ℕ} {p : ℝ → ℝ}
    (ang : f.β ∈ A) (height : h * f.D = n + f.t)
    (Wp : 0 ≤ W) (eq : ℓ = 2 * W + f.t * h + J * f.D)
    (g : Supplies A (f.trapezoid W h) b p) :
    Supplies A (box ℓ h) (b + J * (n : ℝ) + b)
      (p + atAngle f.β (J * (n : ℝ)) + p) := by
  have jp := Nat.cast_nonneg (α := ℝ) J
  have jd := mul_le_mul_of_nonneg_left f.Dlo jp
  let middle := {z | 0 < z.2 ∧ z.2 < h ∧ W < f.X z ∧ f.X z < W + J * f.D}
  let right := {z | z ∈ box ℓ h ∧ W + J * f.D < f.X z}
  let left := {z | z ∈ box ℓ h ∧ f.X z < W + J * f.D}
  have mid : middle ⊆ left := by
    rintro z ⟨y,y',a,b⟩
    refine ⟨⟨?_,?_,y,y'⟩,b⟩
    · unfold X at a; linarith [mul_pos f.ht y]
    · unfold X at b; linarith [mul_lt_mul_of_pos_left y' f.ht]
  have sub : f.trapezoid W h ⊆ left := by
    rintro z ⟨x,a,y,y'⟩
    refine ⟨⟨x,?_,y,y'⟩, by linarith⟩
    unfold X at a; linarith [mul_lt_mul_of_pos_left y' f.ht]
  have shift : ∀ z ∈ f.trapezoid W h, (ℓ - z.1, h - z.2) ∈ right := by
    rintro z ⟨x,a,y,y'⟩
    simp only [right, box, X, mem_ofPred_eq]
    unfold X at a
    exact ⟨⟨by linarith [mul_lt_mul_of_pos_left y' f.ht], by linarith, by linarith,
      by linarith⟩, by linarith⟩
  have strip := (f.stack_fit (Set.mem_singleton f.β) height W J).single ang
  have half := Supplies.add g strip sub mid
    (fun _ hu hv => (not_lt_of_ge hu.2.1.le) hv.2.2.1)
  exact (half.add (T := box ℓ h) (g.halfTurn ℓ h shift)
    (fun _ hz => hz.1) (fun _ hz => hz.1) (fun _ hl hr => (not_lt_of_ge hl.2.le) hr.2))

/-- The stack count excludes the two end trapezoids, including the rounding
of the number of stacks. Their fillings still contribute to the total. -/
theorem band_with_counts {A : Set ℝ} (ang : f.β ∈ A) {h ℓ w₀ cost : ℝ} {n : ℕ}
    (height : h * f.D = n + f.t) (hw : 0 ≤ w₀) (hh : 0 ≤ h)
    (wide : f.t * h + 2 * w₀ ≤ ℓ)
    (ends : ∀ W ∈ Icc w₀ (w₀ + 1), Fits A (f.trapezoid W h) (f.area W h - cost)) :
    Supplies A (box ℓ h) (ℓ * h - ℓ * f.t - 2 * cost)
      (atAngle f.β (ℓ * h - ℓ * f.t - (2 * (w₀ + 1) + f.t * h) * h)) := by
  let J := ⌊(ℓ - f.t * h - 2 * w₀) / f.D⌋₊
  let W := (ℓ - f.t * h - J * f.D) / 2
  have dp := zero_lt_one.trans_le f.Dlo
  have hj : (J : ℝ) * f.D ≤ ℓ - f.t * h - 2 * w₀ :=
    (le_div_iff₀ dp).mp (Nat.floor_le (div_nonneg (by linarith) dp.le))
  have jh : ℓ - f.t * h - 2 * w₀ < (J + 1 : ℝ) * f.D :=
    (div_lt_iff₀ dp).mp (Nat.lt_floor_add_one _)
  have hw' : W ∈ Icc w₀ (w₀ + 1) := by
    unfold W
    have d2 : f.D ≤ 2 := by nlinarith [f.Dhi, f.small, f.ht]
    constructor <;> linarith
  have Wp := hw.trans hw'.1
  have eq : ℓ = 2 * W + f.t * h + J * f.D := by unfold W; ring
  have jp := Nat.cast_nonneg (α := ℝ) J
  have jd := mul_le_mul_of_nonneg_left f.Dlo jp
  have le : (J : ℝ) ≤ ℓ := by linarith [mul_nonneg f.ht.le hh]
  apply (f.assemble_band ang height Wp eq (ends W hw')).lower
  · unfold area
    linarith only [congrArg (fun x => x * h) eq, congrArg (fun x : ℝ => (J : ℝ) * x) height,
      mul_le_mul_of_nonneg_right le f.ht.le]
  · rw [zero_add, add_zero]
    apply atAngle_mono
    linarith only [congrArg (fun x => x * h) eq, congrArg (fun x : ℝ => (J : ℝ) * x) height,
      mul_le_mul_of_nonneg_right le f.ht.le, mul_le_mul_of_nonneg_right hw'.2 hh]

theorem band {A : Set ℝ} (ang : f.β ∈ A) {h ℓ w₀ cost : ℝ} {n : ℕ}
    (height : h * f.D = n + f.t) (hw : 0 ≤ w₀) (hh : 0 ≤ h)
    (wide : f.t * h + 2 * w₀ ≤ ℓ)
    (ends : ∀ W ∈ Icc w₀ (w₀ + 1), Fits A (f.trapezoid W h) (f.area W h - cost)) :
    Fits A (box ℓ h) (ℓ * h - ℓ * f.t - 2 * cost) :=
  (f.band_with_counts ang height hw hh wide ends).forget

/-- Join an integer core to two bands by turning the shorter band
through a quarter turn. All signed angle counts are preserved. -/
theorem assemble_square {A : Set ℝ} {b x y h L : ℝ} {p q r : ℝ → ℝ} {k : ℕ}
    (core : Supplies A (box k k) b p) (split : L = k + h) (hh : 0 ≤ h)
    (short : Supplies A (box k h) x q) (long : Supplies A (box L h) y r) :
    Supplies A (box L L) (b + x + y) (p + q + r) := by
  have kle : (k : ℝ) ≤ L := by linarith
  let bot := {z | z ∈ box L L ∧ z.2 < k}
  let side := {z | z ∈ bot ∧ k < z.1}
  let top := {z | z ∈ box L L ∧ k < z.2}
  have grid : box k k ⊆ bot := by
    rintro z ⟨a,b,c,d⟩
    exact ⟨⟨a,b.trans_le kle,c,d.trans_le kle⟩,d⟩
  have turn : ∀ z ∈ box k h, (L - z.2, 0 + z.1) ∈ side := by
    rintro z ⟨a,b,c,d⟩
    simp only [side, bot, box, mem_ofPred_eq, zero_add]
    exact ⟨⟨⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by linarith, a, b.trans_le kle⟩,b⟩,
      by linarith⟩
  have up : ∀ z ∈ box L h, (0 + z.1, k + z.2) ∈ top := by
    rintro z ⟨a,b,c,d⟩
    simp only [top, box, mem_ofPred_eq, zero_add]
    exact ⟨⟨a,b,by positivity,by linarith⟩,by linarith⟩
  have s := short.turn L 0 turn
  have u := long.move 0 k up
  have base := core.add s grid (fun _ hz => hz.1)
    (fun _ h₁ h₂ => (not_lt_of_ge h₁.2.1.le) h₂.2)
  exact (base.add (T := box L L) u (fun _ hz => hz.1) (fun _ hz => hz.1)
    (fun _ h₁ h₂ => (not_lt_of_ge h₁.2.le) h₂.2))

/-- The core may itself contain a different stack packing. -/
theorem square_with_counts {A : Set ℝ} {b : ℝ} {p : ℝ → ℝ} (ang : f.β ∈ A)
    {h L w₀ cost : ℝ} {n k : ℕ}
    (core : Supplies A (box k k) b p)
    (height : h * f.D = n + f.t) (split : L = k + h) (hw : 0 ≤ w₀) (hh : 0 ≤ h)
    (wide : f.t * h + 2 * w₀ ≤ k)
    (ends : ∀ W ∈ Icc w₀ (w₀ + 1), Fits A (f.trapezoid W h) (f.area W h - cost)) :
    Supplies A (box L L) (b + (L ^ 2 - k ^ 2) - 2 * L * f.t - 4 * cost)
      (p + atAngle f.β (L ^ 2 - k ^ 2 - 2 * L * f.t - 2 * (2 * (w₀ + 1) + f.t * h) * h)) := by
  have kle : (k : ℝ) ≤ L := by linarith
  apply (assemble_square core split hh (f.band_with_counts ang height hw hh wide ends)
    (f.band_with_counts ang height hw hh (wide.trans kle) ends)).lower
  · rw [split]
    linarith only [mul_nonneg hh f.ht.le]
  · intro x
    simp only [Pi.add_apply, atAngle]
    split
    · rw [split]
      linarith only [mul_nonneg hh f.ht.le]
    · simp

/-- Fill a square using an integer core and two bands, one of them turned
a quarter turn. The bound charges both middle strips at length L. -/
theorem square {A : Set ℝ} (ha : 0 ∈ A) (ang : f.β ∈ A) {h L w₀ cost : ℝ} {n k : ℕ}
    (height : h * f.D = n + f.t) (split : L = k + h) (hw : 0 ≤ w₀) (hh : 0 ≤ h)
    (wide : f.t * h + 2 * w₀ ≤ k)
    (ends : ∀ W ∈ Icc w₀ (w₀ + 1), Fits A (f.trapezoid W h) (f.area W h - cost)) :
    Fits A (box L L) (L ^ 2 - 2 * L * f.t - 4 * cost) := by
  apply (f.square_with_counts ang (Fits.grid ha k k) height split hw hh wide ends).forget.lower
  linarith

theorem two_fits {h L : ℝ} {n k : ℕ} (height : h * f.D = n + f.t) (split : L = k + h)
    (hh : 0 ≤ h) (wide : f.t * h ≤ k) :
    Fits {0, f.β} (box L L) (L ^ 2 - 2 * L * f.t - 4 * (1 + 3 * h)) := by
  apply f.square (by simp) (by simp) height split (w₀ := 0) le_rfl hh (by linarith)
  intro W hW
  obtain ⟨a,ha⟩ := exists_nat_ge h
  exact (f.grid_aux (A := {0, f.β}) (by simp) a hW.1 hh ha).lower (by linarith [hW.2])

theorem three_fits {h L : ℝ} {n k : ℕ} (height : h * f.D = n + f.t) (split : L = k + h)
    (hh : 2 * f.m ≤ h) (wide : f.t * h + 2 * f.w ≤ k) :
    Fits f.angles (box L L)
      (L ^ 2 - 2 * L * f.t - 4 * (11 * f.m ^ 2 * f.p + 50 * h * f.p)) := by
  apply f.square f.zero_mem (by simp [angles]) height split
    (by linarith [f.wlo,f.mlarge,f.pp]) (by linarith [f.mlarge]) wide
  intro W hW
  exact (f.end_fits hW hh).lower (by linarith)

end Frame

end SquarePacking.WastedSpace.Staircase
