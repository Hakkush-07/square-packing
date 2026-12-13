module

public import SquarePacking.Finite.Endpoints

/-! # When can a packing beat the grid?

The last row for k is (k+1)²−5. Its side excludes that count throughout the
half-open interval [k,k+1). Every intervening row gives a strict area margin.
The kernel checks the arithmetic on the 44 grid rows.
-/

@[expose] public section
namespace SquarePacking.Finite

private def sufficient (k n : ℕ) (r : Endpoint) : Bool :=
  decide (r.count = n ∧ (n + 5) * 100000000 ^ 2 ≤ r.scaled ^ 2 ∧
    (n + 5 = (k + 1) ^ 2 ∨ (n + 5) * 100000000 ^ 2 < r.scaled ^ 2))

private def intervalOK (k : ℕ) : Bool :=
  (List.range' (k ^ 2 + 1) (2 * k - 4)).all fun n => gridEndpoints.any (sufficient k n)

private theorem table_checked {k : ℕ} (lo : 6 ≤ k) (hi : k < 10) : intervalOK k = true := by
  interval_cases k <;> decide +kernel

private theorem side_comparison (h : GridCertificates) (cited : CitedBounds)
    {k n : ℕ} (lo : 6 ≤ k) (hi : k < 10) (more : k ^ 2 < n)
    (last : n + 5 ≤ (k + 1) ^ 2) :
    (n : ℝ) + 5 ≤ minimumSide n ^ 2 ∧
      (n + 5 = (k + 1) ^ 2 ∨ (n : ℝ) + 5 < minimumSide n ^ 2) := by
  have hmem : n ∈ List.range' (k ^ 2 + 1) (2 * k - 4) := by
    rw [List.mem_range'_1]
    rw [show (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 by ring] at last
    omega
  obtain ⟨r, hr, test⟩ := List.any_eq_true.mp (List.all_eq_true.mp (table_checked lo hi) n hmem)
  obtain ⟨rfl, hs, he⟩ := of_decide_eq_true test
  have hside : r.side ^ 2 ≤ minimumSide r.count ^ 2 :=
    pow_le_pow_left₀ (by unfold Endpoint.side; positivity)
      (r.le_minimumSide (h r hr) (cited r (List.mem_append_left _ hr))) 2
  constructor
  · apply le_trans _ hside
    rw [Endpoint.side, div_pow, le_div_iff₀ (by norm_num : (0 : ℝ) < 100000000 ^ 2)]
    exact_mod_cast hs
  rcases he with he | he
  · exact Or.inl he
  right
  apply lt_of_lt_of_le _ hside
  rw [Endpoint.side, div_pow, lt_div_iff₀ (by norm_num : (0 : ℝ) < 100000000 ^ 2)]
  exact_mod_cast he

/-- Any feasible count above the grid leaves strictly more than five units of waste. -/
theorem five_lt_of_beats_grid (h : GridCertificates) (cited : CitedBounds)
    {x : ℝ} {n : ℕ} (lo : 6 ≤ x) (hi : x < 10) (more : ⌊x⌋₊ ^ 2 < n)
    (fit : minimumSide n ≤ x) : 5 < x ^ 2 - n := by
  let k := ⌊x⌋₊
  have hk : 6 ≤ k := Nat.le_floor (by simpa using lo)
  have hk' : k < 10 := (Nat.floor_lt (by linarith : 0 ≤ x)).mpr (by simpa using hi)
  have hx : x ^ 2 < ((k : ℝ) + 1) ^ 2 :=
    (sq_lt_sq₀ (by linarith) (by positivity)).mpr (Nat.lt_floor_add_one x)
  have under {m : ℕ} (hm : m ≤ n) : minimumSide m ^ 2 ≤ x ^ 2 :=
    pow_le_pow_left₀ (minimumSide_attained m).1 ((minimumSide_mono hm).trans fit) 2
  let t := (k + 1) ^ 2 - 5
  have ht : t + 5 = (k + 1) ^ 2 := Nat.sub_add_cancel (by nlinarith)
  have nt : n < t := by
    by_contra! hnt
    have gt : k ^ 2 < t := by nlinarith
    have s := (side_comparison h cited hk hk' gt ht.le).1.trans (under hnt)
    have cast : (t : ℝ) + 5 = ((k : ℝ) + 1) ^ 2 := by exact_mod_cast ht
    linarith
  have lt : n + 5 < (k + 1) ^ 2 := by omega
  have hs := (side_comparison h cited hk hk' more lt.le).2.resolve_left lt.ne
  linarith [under (le_refl n)]

/-- Throughout the low-waste interval the grid achieves the maximum count. -/
theorem grid_optimal (h : GridCertificates) (cited : CitedBounds)
    {x : ℝ} (lo : 6 ≤ x) (hi : x < 10) (small : minimumWaste x ≤ 5) :
    packingNumber x x = ⌊x⌋₊ ^ 2 := by
  have hx : 0 ≤ x := by linarith
  apply le_antisymm
  · by_contra! more
    have hf := (minimumSide_le_iff (n := packingNumber x x) (x := x)).mpr
      ⟨hx, packingNumber_attained x x⟩
    have hw := five_lt_of_beats_grid h cited lo hi more hf
    unfold minimumWaste at small
    linarith
  · simpa [pow_two] using packingNumber_mono hx hx (Nat.floor_le hx) (Nat.floor_le hx)

/-- Exact threshold for waste at most five on the four intervals. -/
theorem minimumWaste_le_five_iff (h : GridCertificates) (cited : CitedBounds)
    {x : ℝ} (lo : 6 ≤ x) (hi : x < 10) :
    minimumWaste x ≤ 5 ↔ x ≤ Real.sqrt ((⌊x⌋₊ : ℝ) ^ 2 + 5) := by
  have hx : 0 ≤ x := by linarith
  rw [Real.le_sqrt hx (by positivity)]
  constructor
  · intro small
    have hg := grid_optimal h cited lo hi small
    rw [minimumWaste, hg, Nat.cast_pow] at small
    linarith
  intro hs
  have hg : ⌊x⌋₊ ^ 2 ≤ packingNumber x x := by
    simpa [pow_two] using packingNumber_mono hx hx (Nat.floor_le hx) (Nat.floor_le hx)
  have hr : (⌊x⌋₊ : ℝ) ^ 2 ≤ packingNumber x x := by exact_mod_cast hg
  unfold minimumWaste
  linarith

end SquarePacking.Finite
