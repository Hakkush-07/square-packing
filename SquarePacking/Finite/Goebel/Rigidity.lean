module

public import SquarePacking.Finite.Goebel

/-! # Rigidity of every selected chord at equality -/

@[expose] public section
noncomputable section

namespace SquarePacking.Goebel
open Real Set

/-- Ordered interior samples identify the intervals, even if the endpoints touch. -/
private theorem tight {n : ℕ} {l r x : Fin n → ℝ} {A B d : ℝ}
    (total : B - A = n * d) (step : ∀ t, d ≤ r t - l t)
    (sub : ∀ t, Ioo (l t) (r t) ⊆ Icc A B)
    (apart : Pairwise fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j)))
    (inside : ∀ i, x i ∈ Ioo (l i) (r i)) (order : StrictMono x) (t : Fin n) :
    l t = A + t.val * d ∧ r t - l t = d := by
  have ends (i : Fin n) : A ≤ l i ∧ r i ≤ B := by
    have hi := inside i
    constructor
    · by_contra! h
      obtain ⟨y,hy,hy'⟩ := exists_between (lt_min h (hi.1.trans hi.2))
      exact (not_le.mpr (lt_min_iff.mp hy').1) (sub i ⟨hy,(lt_min_iff.mp hy').2⟩).1
    · by_contra! h
      obtain ⟨y,hy,hy'⟩ := exists_between (max_lt h (hi.1.trans hi.2))
      exact (not_le.mpr (max_lt_iff.mp hy).1) (sub i ⟨(max_lt_iff.mp hy).2,hy'⟩).2
  have sep (i j : Fin n) (h : i < j) : r i ≤ l j := by
    by_contra! h'
    have h₁ := inside i
    have h₂ := inside j
    have p : max (l i) (l j) < min (r i) (r j) :=
      max_lt (lt_min (h₁.1.trans h₁.2) (h₁.1.trans ((order h).trans h₂.2)))
        (lt_min h' (h₂.1.trans h₂.2))
    obtain ⟨y,hy,hy'⟩ := exists_between p
    exact Set.disjoint_left.mp (apart h.ne) ⟨(max_lt_iff.mp hy).1,(lt_min_iff.mp hy').1⟩
      ⟨(max_lt_iff.mp hy).2,(lt_min_iff.mp hy').2⟩
  have lower (k : ℕ) (hk : k < n) : A + k * d ≤ l ⟨k,hk⟩ := by
    induction k with
    | zero => simpa using (ends ⟨0,hk⟩).1
    | succ k ih =>
      have hk' := Nat.lt_of_succ_lt hk
      push_cast
      linarith only [ih hk', step ⟨k,hk'⟩,sep ⟨k,hk'⟩ ⟨k+1,hk⟩ (by simp)]
  have upper (k : ℕ) (i : Fin n) (hi : i.val + 1 + k = n) :
      r i + k * d ≤ B := by
    induction k generalizing i with
    | zero => simpa using (ends i).2
    | succ k ih =>
      let j : Fin n := ⟨i.val+1, by omega⟩
      have h := ih j (by unfold j; simp; omega)
      push_cast
      linarith only [h,step j,sep i j (by unfold j; exact Nat.lt_succ_self _)]
  let k := n - (t.val+1)
  have eq : (t.val : ℝ) + 1 + k = n := by exact_mod_cast (show t.val + 1 + k = n by omega)
  have u := upper k t (by omega)
  constructor <;> linarith only [step t,lower t.val t.isLt,u,total,congrArg (· * d) eq]

private theorem angle_zero {θ : ℝ} (ha : |θ| ≤ π / 90) (hc : cos θ = 1) : θ = 0 := by
  apply (sin_eq_zero_iff_of_lt_of_lt (by linarith [(abs_le.mp ha).1,pi_pos])
    (by linarith [(abs_le.mp ha).2,pi_pos])).mp
  nlinarith [sin_sq_add_cos_sq θ]

variable {i j b k : ℕ} {r : Fin b} {L : ℝ}

/-- In the frame of a leg, all predecessors are unrotated and their first
coordinates relative to the wall are fixed. -/
theorem Leg.rigid {s : UnitSquare} {c : Point} {w : ℝ} {n : ℕ} (H : Leg s c w n)
    (hc : Near s.center c 0.04) (ha : s.angle = 0) (he : s.center.1 = w + n + 1 / 2)
    (t : Fin n) : (H.tiles t).angle = 0 ∧
      (H.tiles t).center.1 = w + n - t.val - 1 / 2 := by
  let Y := s.center.2
  have heights (i) : |Y - (H.tiles i).center.2| ≤ 0.33 := by
    obtain ⟨a,b⟩ := abs_le.mp ((H.close i).coords (by norm_num)).2
    obtain ⟨e,f⟩ := abs_le.mp (hc.coords (by norm_num)).2
    simp only at a b
    unfold Y
    rw [abs_le]
    constructor <;> linarith
  choose l u left sec width pos limit mem using fun i => horizontal (H.angle i) (heights i)
  have sub (i) : Ioo (-u i) (-l i) ⊆ Icc (-(w+n)) (-w) := by
    intro x hx
    have hit := mem i (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
    refine ⟨?_,by linarith [H.bounded i _ hit]⟩
    by_contra! h
    have a := (abs_le.mp ((H.close i).coords (by norm_num)).1).2
    have e := (abs_le.mp (hc.coords (by norm_num)).1).1
    simp only at a
    apply Set.disjoint_left.mp (H.last i) hit
    simp only [Y,UnitSquare.openTile,mem_preimage,mem_prod,mem_Ioo,UnitSquare.coord,
      ha,cos_zero,sin_zero]
    refine ⟨⟨?_,?_⟩,?_⟩
    · linarith
    · linarith [hx.1,limit i,Nat.cast_nonneg (α := ℝ) i.val]
    · norm_num
  let x (i) := -(H.tiles i).center.1
  have order : StrictMono x := by
    intro i j hij
    have a := (abs_le.mp ((H.close i).coords (by norm_num)).1).1
    have e := (abs_le.mp ((H.close j).coords (by norm_num)).1).2
    have d : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
    simp only at a e
    unfold x
    linarith
  have inside (i) : x i ∈ Ioo (-u i) (-l i) :=
    ⟨neg_lt_neg (pos i),neg_lt_neg (by linarith [width i,limit i])⟩
  have dis : Pairwise fun i j => Disjoint (Ioo (-u i) (-l i)) (Ioo (-u j) (-l j)) := by
    intro i j h
    apply Set.disjoint_left.mpr
    intro z a b
    exact Set.disjoint_left.mp (H.apart h)
      (mem i (-z) ⟨by linarith [a.2], by linarith [a.1]⟩)
      (mem j (-z) ⟨by linarith [b.2], by linarith [b.1]⟩)
  obtain ⟨e,f⟩ := tight (n := n) (A := -(w+n)) (B := -w) (d := 1)
    (l := fun i => -u i) (r := fun i => -l i) (by ring)
    (fun i => by linarith [width i]) sub dis inside order t
  have eq : cos (H.tiles t).angle = 1 := by
    have := div_mul_cancel₀ 1 (show cos (H.tiles t).angle ≠ 0 by
      linarith [(tilt_bounds (H.angle t)).2.1])
    rw [← sec t,show u t - l t = 1 by linarith,one_mul] at this
    exact this
  have zero := angle_zero (H.angle t) eq
  have h := left t
  rw [zero,cos_zero,sin_zero] at h
  exact ⟨zero, by linarith⟩

def Leg.Fixed {s : UnitSquare} {c : Point} {w : ℝ} {n : ℕ} (H : Leg s c w n) : Prop :=
  ∀ t, (H.tiles t).angle = 0 ∧ (H.tiles t).center.1 = w + n - t.val - 1 / 2

theorem Elbow.fixed {w p : Point} (E : Elbow i j w p)
    (h : E.dx = 0 ∧ E.dy = 0 ∧ E.tile.angle = 0) : E.row.Fixed ∧ E.column.Fixed := by
  have x := h.1
  have y := h.2.1
  simp only [dx,dy,vertex,UnitSquare.verticalLine,h.2.2,cos_zero,sin_zero] at x y
  refine ⟨E.row.rigid E.close h.2.2 (by linarith), E.column.rigid ?_ ?_ ?_⟩
  · simpa only [Near,swapAxes,Prod.fst_swap,Prod.snd_swap,add_comm] using E.close
  · simp [swapAxes,h.2.2]
  · simp only [swapAxes,Prod.fst_swap]
    linarith

/-- The interior sample in tile t sits at parameter (t+1 / 2)/b on the
moved segment. In particular, its order is independent of the motion. -/
private theorem sample (C : Selection i j b k r L)
    (h : |level r - (i - (j : ℝ)) * (√2 / 2)| ≤ 0.293) (t : Fin b) :
    along C.sw.vertex (-C.ne.vertex) (((t.val : ℝ) + 1 / 2) / b) ∈ (C.tiles t).openTile := by
  let D := (C.configuration h).diagonal
  obtain ⟨ord, near⟩ := grid_sample h t
  have u := (D.left.along D.right ord).trans
    (near.symm.trans (C.close t).symm (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  let q := C.tiles t
  let x := along C.sw.vertex (-C.ne.vertex) (((t.val : ℝ) + 1 / 2) / b)
  change Near x q.center (0.065 + (0.293 + 0.04)) at u
  unfold Near at u
  rw [← axes_sq q,show q.coord q.center = (0,0) by simp [UnitSquare.coord]] at u
  norm_num at u
  have v : |(q.coord x).1| < 1 / 2 ∧ |(q.coord x).2| < 1 / 2 := by
    constructor <;> rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num),sq_abs] <;>
      linarith only [u,sq_nonneg (q.coord x).1,sq_nonneg (q.coord x).2]
  exact ⟨abs_lt.mp v.1,abs_lt.mp v.2⟩

/-- The whole selected row has its original tilt and longitudinal coordinate.
The latter is expressed by projection on (1,1), relative to the translated box. -/
theorem Selection.central_fixed (C : Selection i j b k r L)
    (h : |level r - (i - (j : ℝ)) * (√2 / 2)| ≤ 0.293)
    (eq : L = i + (j : ℝ) + 2 + k + b * (√2 / 2)) (t : Fin b) :
    (C.tiles t).angle = π / 4 ∧
    ((C.tiles t).center.1 - C.corner.1 + ((C.tiles t).center.2 - C.corner.2)
      - (i + (j : ℝ) + 2)) * (√2 / 2) = t.val + 1 / 2 := by
  let F := C.configuration h
  let p := C.sw.vertex
  let q := -C.ne.vertex
  have hb : 0 < (b : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt t.isLt
  obtain ⟨sw,ne⟩ := F.pivots eq
  have px : p.1 = C.corner.1 + (i + 1) := by
    change C.sw.vertex.1 = _
    linarith [show C.sw.vertex.1 - C.corner.1 - (i+1) = 0 from sw.1]
  have py : p.2 = C.corner.2 + (j + 1) := by
    unfold p
    linarith [show C.sw.vertex.2 - C.corner.2 - (j+1) = 0 from sw.2.1]
  have ne₁ : C.ne.vertex.1 - -(C.corner.1+L) - (((j+k : ℕ) : ℝ)+1) = 0 := ne.1
  have ne₂ : C.ne.vertex.2 - -(C.corner.2+L) - (((i+k : ℕ) : ℝ)+1) = 0 := ne.2.1
  push_cast at ne₁ ne₂
  have dx : q.1 - p.1 = b * (√2 / 2) := by
    simp only [q,Prod.fst_neg]; linarith
  have dy : q.2 - p.2 = b * (√2 / 2) := by
    simp only [q,Prod.snd_neg]; linarith
  have len : √((q.1 - p.1)^2 + (q.2 - p.2)^2) = b := by
    rw [dx,dy,mul_pow,div_pow,sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    convert sqrt_sq hb.le using 2
    ring
  choose l u width sub mem back exactWidth first using fun t =>
    (F.row t).crossing F.diagonal (F.sw.outside (F.left t))
      (fun ht => F.ne.outside (F.right t) (halfTurn_mem ht))
  have dis : Pairwise fun i j => Disjoint (Ioo (l i) (u i)) (Ioo (l j) (u j)) :=
    fun i j hij => Set.disjoint_left.mpr fun _ hi hj =>
      Set.disjoint_left.mp (F.apart hij) (mem i _ hi) (mem j _ hj)
  let x (i : Fin b) := ((i.val : ℝ)+1 / 2) / b
  have order : StrictMono x := by
    intro i j hij
    exact div_lt_div_of_pos_right (add_lt_add_left (Nat.cast_lt.mpr hij) _) hb
  have width' (i) : 1 / (b : ℝ) ≤ u i - l i := len ▸ (show
      1 / √((q.1 - p.1)^2 + (q.2 - p.2)^2) ≤ u i - l i from width i)
  obtain ⟨a,w⟩ := tight (by field_simp; ring) width' sub dis
    (fun i => back i _ (sample C h i)) order t
  let s := C.tiles t
  have ew : (u t - l t) * ((s.coord q).1 - (s.coord p).1) = 1 := exactWidth t
  rw [w,div_mul_eq_mul_div,div_eq_iff hb.ne'] at ew
  have co : cos (s.angle - π / 4) = 1 := by
    apply (mul_right_cancel₀ hb.ne')
    simp only [cos_sub,cos_pi_div_four,sin_pi_div_four]
    simp only [UnitSquare.coord] at ew
    linear_combination ew - cos s.angle * dx - sin s.angle * dy
  have ang := sub_eq_zero.mp (angle_zero (C.angle t) co)
  refine ⟨ang,?_⟩
  have first' : (s.coord p).1 + l t * ((s.coord q).1 - (s.coord p).1) = -1 / 2 := first t
  rw [show (s.coord q).1 - (s.coord p).1 = b by linarith only [ew],a,zero_add,
    mul_assoc,div_mul_cancel₀ _ hb.ne'] at first'
  simp only [UnitSquare.coord,show s.angle = π / 4 from ang,cos_pi_div_four,
    sin_pi_div_four,px,py] at first'
  change (s.center.1 - _ + (s.center.2 - _) - _) * _ = _
  linarith only [first']

theorem Selection.arms_fixed (C : Selection i j b k r L)
    (h : |level r - (i - (j : ℝ)) * (√2 / 2)| ≤ 0.293)
    (eq : L = i + (j : ℝ) + 2 + k + b * (√2 / 2)) :
    (C.sw.row.Fixed ∧ C.sw.column.Fixed) ∧ (C.ne.row.Fixed ∧ C.ne.column.Fixed) :=
  let pins := (C.configuration h).pivots eq
  ⟨C.sw.fixed pins.1, C.ne.fixed pins.2⟩

end SquarePacking.Goebel
