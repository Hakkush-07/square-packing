module

public import SquarePacking.Covering.Basic

/-! # Rectangle savings and interior excess

Take a supremum only over rectangles with aspect ratio at most two.
A long rectangle can be cut into such pieces. The complement of an
interior rectangle splits into four long rectangles, even if the
interior rectangle degenerates to a segment or a point.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.Covering

def box (a b c d : ℝ) : Set Point := Ioo a b ×ˢ Ioo c d

def TestsOn (U : Set Point) (Θ : Set Real.Angle) (μ : Measure Point) : Prop :=
  ∀ q : UnitSquare, q.closedTile ⊆ U → orientation q.angle ∈ Θ → 1 ≤ μ.real q.closedTile

structure ComparableSides (N w h : ℝ) : Prop where
  width : 0 < w
  height : 0 < h
  width_le : w ≤ N
  height_le : h ≤ N
  wide : w ≤ 2 * h
  tall : h ≤ 2 * w

/-- Include zero so the supremum is defined even at a zero horizon. -/
def losses (N : ℝ) (Θ : Set Real.Angle) : Set ℝ :=
  insert 0 {D | ∃ (a b c d : ℝ) (μ : Measure Point), IsFiniteMeasure μ ∧
    ComparableSides N (b - a) (d - c) ∧ TestsOn (box a b c d) Θ μ ∧
    D = (b - a) * (d - c) - μ.real (box a b c d)}

def worst (N : ℝ) (Θ : Set Real.Angle) : ℝ := sSup (losses N Θ)

variable {N a b c d : ℝ} {Θ : Set Real.Angle} {μ : Measure Point} [IsFiniteMeasure μ]

theorem losses_bddAbove (N : ℝ) (Θ : Set Real.Angle) : BddAbove (losses N Θ) := by
  refine ⟨N ^ 2, ?_⟩
  rintro _ (rfl | ⟨a, b, c, d, μ, _, h, _, rfl⟩)
  · exact sq_nonneg _
  exact (sub_le_self _ measureReal_nonneg).trans (by
    rw [sq]
    exact mul_le_mul h.width_le h.height_le h.height.le (h.width.le.trans h.width_le))

theorem worst_nonneg (N : ℝ) (Θ : Set Real.Angle) : 0 ≤ worst N Θ :=
  le_csSup (losses_bddAbove N Θ) (Set.mem_insert _ _)

theorem loss_le_worst (h : ComparableSides N (b - a) (d - c))
    (cov : TestsOn (box a b c d) Θ μ) :
    (b - a) * (d - c) - μ.real (box a b c d) ≤ worst N Θ :=
  le_csSup (losses_bddAbove N Θ) (Or.inr ⟨a, b, c, d, μ, inferInstance, h, cov, rfl⟩)

theorem saving_le_worst {L : ℝ} (h : 0 < L) (le : L ≤ N) (Θ : Set Real.Angle) :
    saving L Θ ≤ worst N Θ := by
  have side : ComparableSides N (L - 0) (L - 0) := by constructor <;> linarith
  unfold saving budget
  rw [sub_le_comm]
  apply le_csInf ⟨_, area_mem_costs h.le Θ⟩
  rintro _ ⟨μ, _, cov, rfl⟩
  rw [sub_le_comm]
  simpa only [sq, sub_zero, box, board] using
    loss_le_worst side (Θ := Θ) (μ := μ) (fun q hq ha => cov q ⟨hq, ha⟩)

omit [IsFiniteMeasure μ] in
theorem TestsOn.mono {U V : Set Point} (h : TestsOn V Θ μ) (sub : U ⊆ V) :
    TestsOn U Θ μ := fun q fit => h q (fit.trans sub)

private theorem box_meas (a b c d : ℝ) : MeasurableSet (box a b c d) :=
  measurableSet_Ioo.prod measurableSet_Ioo

private theorem part_mass {U V W : Set Point} (dis : Disjoint U V)
    (mv : MeasurableSet V) (u : U ⊆ W) (v : V ⊆ W) :
    μ.real U + μ.real V ≤ μ.real W := by
  rw [← measureReal_union dis mv]
  exact measureReal_mono (union_subset u v)

/-- Subtract one square from the longer side until the remainder is comparable. -/
private theorem tile_strip {w h D : ℝ} {f : ℝ → ℝ}
    (pos : 0 < h) (le : h ≤ w) (hn : 0 ≤ D)
    (last : ∀ t, h ≤ t → t ≤ w → t ≤ 2 * h → t * h - f t ≤ D)
    (step : ∀ t, 2 * h < t → t ≤ w → t * h - f t ≤ (t - h) * h - f (t - h) + D) :
    w * h - f w ≤ w / h * D := by
  obtain ⟨n, hn'⟩ := exists_nat_ge (w / h)
  suffices ∀ t, h ≤ t → t ≤ w → t ≤ n * h → t * h - f t ≤ t / h * D from
    this w le le_rfl ((div_le_iff₀ pos).mp hn')
  clear hn'
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul]; intros; linarith
  | succ n ih =>
    intro t ht tw tn
    by_cases stop : t ≤ 2 * h
    · exact (last t ht tw stop).trans (le_mul_of_one_le_left hn ((one_le_div pos).mpr ht))
    push_cast at tn
    have prev := ih (t - h) (by linarith) (by linarith) (by linarith)
    refine (step t (lt_of_not_ge stop) tw).trans ?_
    rw [sub_div, div_self pos.ne'] at prev
    linarith

theorem strip_loss (cov : TestsOn (box a b c d) Θ μ) {r T : ℝ}
    (hr : 0 < r) (w : r ≤ b - a) (h : r ≤ d - c)
    (wt : b - a ≤ T) (ht : d - c ≤ T) (tn : T ≤ N) :
    (b - a) * (d - c) - μ.real (box a b c d) ≤ T / r * worst N Θ := by
  have nn := worst_nonneg N Θ
  rcases le_total (d - c) (b - a) with wide | tall
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (div_le_div₀ (by linarith) wt hr h) nn)
    have aux := tile_strip (f := fun t => μ.real (box a (a + t) c d)) (hr.trans_le h) wide nn
    conv_lhs => rhs; rw [show b = a + (b - a) by ring]
    apply aux
    · intro t l u stop
      have le := loss_le_worst (N := N) (μ := μ)
        (show ComparableSides N (a + t - a) (d - c) by constructor <;> linarith)
        (cov.mono (fun p hp => ⟨Ioo_subset_Ioo le_rfl (by linarith) hp.1, hp.2⟩))
      simpa using le
    · intro t l u
      let x := a + (t - (d - c))
      have hx : x + (d - c) = a + t := by unfold x; ring
      have cost := loss_le_worst (N := N) (μ := μ)
        (show ComparableSides N (a + t - x) (d - c) by constructor <;> linarith)
        (cov.mono (fun p hp => ⟨Ioo_subset_Ioo (by linarith) (by linarith) hp.1, hp.2⟩))
      have add : μ.real (box a x c d) + μ.real (box x (a + t) c d) ≤
          μ.real (box a (a + t) c d) := part_mass
        (disjoint_left.mpr fun p p₁ p₂ => (p₁.1.2.trans p₂.1.1).false)
        (box_meas ..) (fun p hp => ⟨Ioo_subset_Ioo le_rfl (by linarith) hp.1, hp.2⟩)
        (fun p hp => ⟨Ioo_subset_Ioo (by linarith) le_rfl hp.1, hp.2⟩)
      rw [show a + t - x = d - c by linarith] at cost
      change t * (d - c) - _ ≤ _ - μ.real (box a x c d) + _
      linarith only [cost, add]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (div_le_div₀ (by linarith) ht hr w) nn)
    have aux := tile_strip (f := fun t => μ.real (box a b c (c + t))) (hr.trans_le w) tall nn
    rw [mul_comm (b - a)]
    conv_lhs => rhs; rw [show d = c + (d - c) by ring]
    apply aux
    · intro t l u stop
      have le := loss_le_worst (N := N) (μ := μ)
        (show ComparableSides N (b - a) (c + t - c) by constructor <;> linarith)
        (cov.mono (fun p hp => ⟨hp.1, Ioo_subset_Ioo le_rfl (by linarith) hp.2⟩))
      simpa [mul_comm] using le
    · intro t l u
      let y := c + (t - (b - a))
      have hy : y + (b - a) = c + t := by unfold y; ring
      have cost := loss_le_worst (N := N) (μ := μ)
        (show ComparableSides N (b - a) (c + t - y) by constructor <;> linarith)
        (cov.mono (fun p hp => ⟨hp.1, Ioo_subset_Ioo (by linarith) (by linarith) hp.2⟩))
      have add : μ.real (box a b c y) + μ.real (box a b y (c + t)) ≤
          μ.real (box a b c (c + t)) := part_mass
        (disjoint_left.mpr fun p p₁ p₂ => (p₁.2.2.trans p₂.2.1).false)
        (box_meas ..) (fun p hp => ⟨hp.1, Ioo_subset_Ioo le_rfl (by linarith) hp.2⟩)
        (fun p hp => ⟨hp.1, Ioo_subset_Ioo (by linarith) le_rfl hp.2⟩)
      rw [show c + t - y = b - a by linarith] at cost
      change t * (b - a) - _ ≤ _ - μ.real (box a b c y) + _
      linarith only [cost, add]

/-- The central set may carry atoms, so use a closed set in the middle
and open rectangles for the four parts of the complement. -/
theorem interior_excess {x X y Y r T : ℝ} (cov : TestsOn (box a b c d) Θ μ)
    (light : μ.real (box a b c d) ≤ (b - a) * (d - c))
    (hr : 0 < r) (wt : b - a ≤ T) (ht : d - c ≤ T) (tn : T ≤ N)
    (l : a + r ≤ x) (u : X + r ≤ b) (bot : c + r ≤ y) (top : Y + r ≤ d)
    (xx : x ≤ X) (yy : y ≤ Y) :
    μ.real (Icc x X ×ˢ Icc y Y) - (X - x) * (Y - y) ≤ 4 * (T / r) * worst N Θ := by
  let C := Icc x X ×ˢ Icc y Y
  let L := box a x c Y
  let B := box x b c y
  let R := box X b y d
  let U := box a X Y d
  have sl : L ⊆ box a b c d := fun _ p =>
    ⟨Ioo_subset_Ioo le_rfl (by linarith) p.1, Ioo_subset_Ioo le_rfl (by linarith) p.2⟩
  have sb : B ⊆ box a b c d := fun _ p =>
    ⟨Ioo_subset_Ioo (by linarith) le_rfl p.1, Ioo_subset_Ioo le_rfl (by linarith) p.2⟩
  have sr : R ⊆ box a b c d := fun _ p =>
    ⟨Ioo_subset_Ioo (by linarith) le_rfl p.1, Ioo_subset_Ioo (by linarith) le_rfl p.2⟩
  have su : U ⊆ box a b c d := fun _ p =>
    ⟨Ioo_subset_Ioo le_rfl (by linarith) p.1, Ioo_subset_Ioo (by linarith) le_rfl p.2⟩
  have sc : C ⊆ box a b c d := by
    rintro p ⟨⟨p₁, p₂⟩, p₃, p₄⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have dl : Disjoint C L := disjoint_left.mpr fun _ g f => (not_lt_of_ge g.1.1) f.1.2
  have db : Disjoint (C ∪ L) B := by
    rw [disjoint_union_left]
    exact ⟨disjoint_left.mpr fun _ g f => (not_lt_of_ge g.2.1) f.2.2,
      disjoint_left.mpr fun _ g f => (g.1.2.trans f.1.1).false⟩
  have dr : Disjoint (C ∪ L ∪ B) R := by
    simp only [disjoint_union_left]
    exact ⟨⟨disjoint_left.mpr fun _ g f => (not_lt_of_ge g.1.2) f.1.1,
      disjoint_left.mpr fun _ g f => ((g.1.2.trans_le xx).trans f.1.1).false⟩,
      disjoint_left.mpr fun _ g f => (g.2.2.trans f.2.1).false⟩
  have du : Disjoint (C ∪ L ∪ B ∪ R) U := by
    simp only [disjoint_union_left]
    exact ⟨⟨⟨disjoint_left.mpr fun _ g f => (not_lt_of_ge g.2.2) f.2.1,
      disjoint_left.mpr fun _ g f => (g.2.2.trans f.2.1).false⟩,
      disjoint_left.mpr fun _ g f => ((g.2.2.trans_le yy).trans f.2.1).false⟩,
      disjoint_left.mpr fun _ g f => (f.1.2.trans g.1.1).false⟩
  have total := (measureReal_mono (μ := μ)
    (union_subset (union_subset (union_subset (union_subset sc sl) sb) sr) su)).trans light
  rw [measureReal_union du (box_meas ..), measureReal_union dr (box_meas ..),
    measureReal_union db (box_meas ..), measureReal_union dl (box_meas ..)] at total
  have ml := strip_loss (cov.mono sl) hr (by linarith) (by linarith)
    (by linarith) (by linarith) tn
  have mb := strip_loss (cov.mono sb) hr (by linarith) (by linarith)
    (by linarith) (by linarith) tn
  have mr := strip_loss (cov.mono sr) hr (by linarith) (by linarith)
    (by linarith) (by linarith) tn
  have mu := strip_loss (cov.mono su) hr (by linarith) (by linarith)
    (by linarith) (by linarith) tn
  unfold C L B R U at total
  linarith only [total, ml, mb, mr, mu]

end SquarePacking.Covering
