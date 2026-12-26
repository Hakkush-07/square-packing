import SquarePacking

/- Check that the main results are usable with exactly the advertised inputs.
   An axiom audit alone would allow a theorem to acquire an extra hypothesis. -/

open Filter

namespace SquarePacking

example : ∃ c > (0 : ℝ), ∀ k : ℕ,
    c * (k : ℝ) ^ (3 / 5 : ℝ) ≤ minimumWaste ((k : ℝ) + 1 / 2) :=
  WastedSpace.halfInteger_three_fifths

example :
    (fun k : ℕ => minimumWaste ((k : ℝ) + 1 / 2)) =Θ[atTop]
      (fun k => (k : ℝ) ^ (3 / 5 : ℝ)) :=
  WastedSpace.halfInteger_three_fifths_theta

example :
    ∃ C > (0 : ℝ), ∀ {L : ℝ} {n : ℕ}, 0 < L → ∀ P : Packing (Fin n) L L,
      let p := L * integerDistance L
      p ^ 3 ≤ C * P.waste ^ 2 * (p + P.tiltedCount) :=
  WastedSpace.tiltedCount_tradeoff

example :
    ∃ C > (0 : ℝ), ∀ {a b : ℝ} {n : ℕ}, 0 < a → 0 < b → ∀ P : Packing (Fin n) a b,
      ∀ {R s : ℝ}, 1 ≤ R → P.waste ≤ R → 0 < s → 1 ≤ R * s ^ 3 →
        P.tiltTail (s ^ 2) * s ^ 3 ≤ C * R ^ 2 :=
  WastedSpace.tiltTail_bound

example (t w₀ W M p s : ℝ) (ht : 0 < t) :
    let r := ⌈(2 + w₀ - W) / t - M - 4 * p - 2 * s⌉
    let H := M + (r : ℝ) + 4 * p
    W - 2 + t * (H + 2 * s) ∈ Set.Ico w₀ (w₀ + t) :=
  WastedSpace.Staircase.width_reset t w₀ W M p s ht

example (t p : ℝ) (ht : 0 < t) (ht' : t ≤ 1 / 4)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (k : ℕ) (hk : 1 ≤ k) (j : ℤ) :
    let c := 1 - t
    let stepInv := 1 / c - p * t
    let η := t * c / stepInv
    let pitch := 1 / c + 10 * t ^ 2
    let z := k * stepInv + (j : ℝ)
    1 ≤ z + k * pitch * p ∨ 1 ≤ k * pitch * c - η * z :=
  WastedSpace.Staircase.row_separation t p ht ht' hp hp' k hk j

example {a b : ℝ} {m n : ℕ} (P : Packing (Fin n) a b) (h : m ≤ n) (i : Fin m) :
    (P.firstTiles h).tile i = P.tile (Fin.castLE h i) := rfl

open WastedSpace.Staircase in
example {w h : ℝ} {n : ℕ} {A : Set ℝ} (p : Fits A (box w h) n) :
    ∃ P : Packing (Fin n) w h, ∀ i, (P.tile i).angle ∈ A :=
  p.toPackingExact

section Orientations

open WastedSpace

example {a b : ℝ} {m n i j : ℕ} {P : Packing (Fin n) a b} (angles : P.UsesAtMost i)
    (h : m ≤ n) (le : i ≤ j) : (P.firstTiles h).UsesAtMost j :=
  (angles.firstTiles h).mono le

example {L : ℝ} (hL : 4000000 ^ 3 ≤ L) :
    orientationWaste 2 L ≤ 36 * L ^ (2 / 3 : ℝ) :=
  two_orientation_upper hL

example {L : ℝ} (hL : 2000 ^ 5 ≤ L) :
    orientationWaste 3 L ≤ 1800 * L ^ (3 / 5 : ℝ) :=
  three_orientation_upper hL

example {L : ℝ} (hL : 2000 ^ 5 ≤ L) :
    minimumWaste L ≤ 1800 * L ^ (3 / 5 : ℝ) :=
  minimumWaste_three_fifths_upper hL

example :
    ∃ c > (0 : ℝ), ∀ {δ L : ℝ}, 0 < δ → 1 / δ ≤ L → 2000 ^ 5 ≤ L →
      δ ≤ integerDistance L → ∀ j : ℕ, 3 ≤ j →
      c * δ ^ (3 / 5 : ℝ) * L ^ (3 / 5 : ℝ) ≤ minimumWaste L ∧
      minimumWaste L ≤ orientationWaste j L ∧
      orientationWaste j L ≤ 1800 * L ^ (3 / 5 : ℝ) :=
  orientationWaste_three_fifths

example :
    ∃ B > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {k n : ℕ} {ε : ℝ}, 1 ≤ k → k ^ 2 < n →
      0 < ε → ε ≤ η → ∀ P : Packing (Fin n) (k + ε) (k + ε),
      ∃ i j, orientation (P.tile i).angle ≠ orientation (P.tile j).angle ∧
        (P.tile i).inclination ≤ B * ε ∧ (P.tile j).inclination ≤ B * ε :=
  extra_two_small_orientations

example :
    ∃ B > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {k n : ℕ} {ε : ℝ}, 1 ≤ k → k ^ 2 < n →
      0 < ε → ε ≤ η → ∀ P : Packing (Fin n) (k + ε) (k + ε), P.UsesAtMost 2 →
      ∀ i, (P.tile i).inclination ≤ B * ε :=
  two_orientation_extra_tilt

example :
    ∃ c > (0 : ℝ), ∀ {k n : ℕ} {L : ℝ}, 1 ≤ k → k ^ 2 < n →
      ∀ P : Packing (Fin n) L L, 0 ≤ L → P.UsesAtMost 1 → c ≤ L - k :=
  one_orientation_extra_lower

example {k m : ℕ} (hm : m ≤ k) :
    ∃ P : Packing (Fin (k ^ 2 + m)) (k + 1) (k + 1), P.UsesAtMost 1 :=
  one_orientation_extra_upper hm

example :
    ∃ c > (0 : ℝ), ∀ {k n : ℕ} {ε : ℝ}, 1 ≤ k → k ^ 2 < n →
      0 < ε → ε ≤ GridTile.retentionThreshold → ∀ P : Packing (Fin n) (k + ε) (k + ε),
      ∀ b : ℝ, (∀ i, (P.tile i).inclination ≤ b) → c ≤ b ^ 2 * k * ε :=
  extra_inclination_lower

example :
    ∃ c > (0 : ℝ), ∀ {k n : ℕ} {L : ℝ}, 1 ≤ k → k ^ 2 < n →
      ∀ P : Packing (Fin n) L L, 0 ≤ L → P.UsesAtMost 2 →
        c * (k : ℝ) ^ (-(1 / 3) : ℝ) ≤ L - k :=
  two_orientation_first_lower

example :
    ∃ c > (0 : ℝ), ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → m ≤ k →
      ∀ {L : ℝ} (P : Packing (Fin (k ^ 2 + m)) L L), 0 ≤ L → P.UsesAtMost 2 →
        c * ((k : ℝ) ^ (-(1 / 3) : ℝ) + m / (k : ℝ)) ≤ L - k :=
  two_orientation_extra_lower

example :
    ∃ c > (0 : ℝ), ∀ (k : ℕ) (r : ℝ), 1 ≤ k → 0 ≤ r → r < c →
      orientationPackingNumber 1 (k + r) = k ^ 2 ∧
      orientationWaste 1 (k + r) = 2 * k * r + r ^ 2 :=
  one_orientation_grid_plateau

example :
    ∃ c > (0 : ℝ), ∀ (k : ℕ) (r : ℝ), 1 ≤ k → 0 ≤ r →
      r < c * (k : ℝ) ^ (-(1 / 3) : ℝ) →
      orientationPackingNumber 2 (k + r) = k ^ 2 ∧
      orientationWaste 2 (k + r) = 2 * k * r + r ^ 2 :=
  two_orientation_grid_plateau

example :
    ∃ C > (0 : ℝ), ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → m ≤ k →
      ∃ L ≥ (k : ℝ), L - k ≤ C * ((k : ℝ) ^ (-(1 / 3) : ℝ) + m / (k : ℝ)) ∧
        ∃ (β : ℝ) (P : Packing (Fin (k ^ 2 + m)) L L),
          ∀ i, (P.tile i).angle = 0 ∨ (P.tile i).angle = β :=
  two_orientation_extra_upright

example :
    ∃ C > (0 : ℝ), ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → m ≤ k →
      ∃ L ≥ (k : ℝ), L - k ≤ C * ((k : ℝ) ^ (-(1 / 3) : ℝ) + m / (k : ℝ)) ∧
        ∃ P : Packing (Fin (k ^ 2 + m)) L L, P.UsesAtMost 2 :=
  two_orientation_extra_upper

example :
    ∃ C > (0 : ℝ), ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → m ≤ k →
      ∃ L ≥ (k : ℝ), L - k ≤ C * ((k : ℝ) ^ (-(2 / 5) : ℝ) + m / (k : ℝ)) ∧
        ∃ P : Packing (Fin (k ^ 2 + m)) L L, P.UsesAtMost 3 :=
  three_orientation_extra_upper

example :
    ∃ C > (0 : ℝ), ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → m ≤ k →
      minimumSide (k ^ 2 + m) - k ≤ C * ((k : ℝ) ^ (-(2 / 5) : ℝ) + m / (k : ℝ)) :=
  minimumSide_extra_upper

example {k : ℕ} {r : ℝ}
    (hk : 4000000 ^ 3 ≤ (k : ℝ)) (hr : 0 ≤ r) (half : r ≤ 1 / 2) :
    orientationWaste 2 (k + r) ≤ 72 * min (k * r) ((k : ℝ) ^ (2 / 3 : ℝ)) :=
  two_orientation_above_upper hk hr half

example {k : ℕ} {r : ℝ}
    (hk : 16000000 ^ 3 ≤ (k : ℝ)) (hr : 0 < r) (half : r ≤ 1 / 2) :
    orientationWaste 2 (k - r) ≤
      60 * max (Real.sqrt k) (((k : ℝ) ^ 2 * r) ^ (1 / 3 : ℝ)) :=
  two_orientation_below_upper hk hr half

example {k : ℕ} (hk : 16000000 ^ 3 ≤ (k : ℝ)) :
    ∃ L : ℝ, 0 ≤ L ∧ L < k ∧
      (k : ℝ) ^ 2 - orientationPackingNumber 2 L ≤ 62 * Real.sqrt k :=
  two_orientation_compression hk

example {k m : ℕ}
    (hk : 16000000 ^ 3 ≤ (k : ℝ)) (hm : m ≤ k) :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ k ∧
      L ^ 2 - ((k ^ 2 - m : ℕ) : ℝ) ≤
        min (m : ℝ) (61 * max (Real.sqrt k) (((k : ℝ) * m) ^ (1 / 3 : ℝ))) ∧
      ∃ P : Packing (Fin (k ^ 2 - m)) L L, P.UsesAtMost 2 :=
  two_orientation_deletions_upper hk hm

example :
    ∃ C > (0 : ℝ), ∀ {k n : ℕ} {r b : ℝ}, 0 ≤ r → r < 1 → 0 < b →
      ∀ P : Packing (Fin n) (k + r) (k + r),
        (∀ i, (P.tile i).inclination = 0 ∨ b ≤ (P.tile i).inclination) →
        r * b * (k + r) / (b + C * r) ≤ P.waste :=
  waste_of_inclination_gap

example (S : Finset Real.Angle) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ c > (0 : ℝ), ∀ {k n : ℕ} (P : Packing (Fin n) (k + r) (k + r)),
      (∀ i, orientation (P.tile i).angle ∈ S) → c * (k + r) ≤ P.waste :=
  fixed_orientations_linear S hr hr'

example (S : Finset Real.Angle) :
    ∃ δ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ {k n : ℕ} {r : ℝ},
      1 ≤ k → k ^ 2 < n → 0 < r → r < 1 → ∀ P : Packing (Fin n) (k + r) (k + r),
      (∀ i, orientation (P.tile i).angle ∈ S) → δ ≤ r ∧ c * (k + r) ≤ P.waste :=
  fixed_orientations_above_grid S

example (S : Finset Real.Angle) :
    ∃ c > (0 : ℝ), ∀ᶠ L : ℝ in atTop, (¬∃ k : ℕ, L = k) →
      ∀ {n : ℕ} (P : Packing (Fin n) L L), (∀ i, orientation (P.tile i).angle ∈ S) →
      ∃ T : ℝ, 0 ≤ T ∧ T < L ∧ (⌊L⌋₊ ^ 2 < n → T = L - c) ∧
        ∃ (β : ℝ) (Q : Packing (Fin n) T T), ∀ i, (Q.tile i).angle = 0 ∨ (Q.tile i).angle = β :=
  fixed_orientations_improvement S

example :
    ∃ c > (0 : ℝ), ∀ {L : ℝ} {k n : ℕ} (P : Packing (Fin n) L L) {r θ b : ℝ},
      1 ≤ L → L = k + r → 0 ≤ r → r ≤ 1 → 0 < b → b ≤ 1 →
      (∀ i, |θ| ≤ (P.tile i).inclination) → Chords.separated P θ b →
      c * L * min r (b * (1-r)) ≤ P.waste :=
  Chords.chord_bound

example :
    ∃ c > (0 : ℝ), ∀ {L : ℝ} {k n : ℕ} (P : Packing (Fin n) L L) {r : ℝ},
      1 ≤ L → L = k + r → 0 ≤ r → r ≤ 1 → P.UsesAtMost 2 →
      ∀ i, c * L * min r ((P.tile i).inclination * (1-r)) ≤ P.waste :=
  Chords.two_angle_chord

example :
    ∃ c > (0 : ℝ), ∀ {L : ℝ} {k : ℕ} {r : ℝ}, 1 ≤ L → L = k + r → 0 ≤ r → r ≤ 1 →
      c * L * min r (1-r) ≤ orientationWaste 1 L ∧ orientationWaste 1 L ≤ 2 * L * r :=
  one_orientation_bounds

example :
    ∃ c > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L →
      c * L * integerDistance L ≤ orientationWaste 1 L ∧ orientationWaste 1 L ≤ 2 * L :=
  one_orientation_linear

example :
    ∃ B > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      1 ≤ L → ∀ {t : ℝ}, 0 < t → t ≤ δ → (∀ i, (P.tile i).inclination ≤ t) →
      P.angularEnergy ≤ B * (P.waste + t * P.waste ^ 2) :=
  BoundedTilt.exists_energy_bound

example :
    ∃ B > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      1 ≤ L → ∀ {t : ℝ}, 0 < t → t ≤ δ → (∀ i, (P.tile i).inclination ≤ t) →
      L * integerDistance L ≤ B * (P.waste + t * P.waste ^ 2) :=
  BoundedTilt.exists_defect_bound

example :
    ∃ c > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      1 ≤ L → P.UsesAtMost 2 →
      ∀ i, c * (L * integerDistance L) * (P.tile i).inclination ≤ P.waste :=
  two_orientation_tilt

example :
    ∃ c > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L →
      let p := L * integerDistance L
      c * min p (p ^ (2 / 3 : ℝ)) ≤ orientationWaste 2 L :=
  two_orientation_lower

example :
    ∃ c > (0 : ℝ), ∀ {δ L : ℝ}, 0 < δ → 1 / δ ≤ L → 4000000 ^ 3 ≤ L →
      δ ≤ integerDistance L →
      c * δ ^ (2 / 3 : ℝ) * L ^ (2 / 3 : ℝ) ≤ orientationWaste 2 L ∧
      orientationWaste 2 L ≤ 36 * L ^ (2 / 3 : ℝ) :=
  two_orientation_two_thirds

example :
    ∃ c > (0 : ℝ), ∀ {k : ℕ} {r : ℝ}, 4000000 ^ 3 ≤ (k : ℝ) → 0 ≤ r → r ≤ 1 / 2 →
      let w := min (k * r) ((k : ℝ) ^ (2 / 3 : ℝ))
      c * w ≤ orientationWaste 2 (k + r) ∧ orientationWaste 2 (k + r) ≤ 72 * w :=
  two_orientation_above_bounds

example {k : ℕ} {r : ℝ}
    (hk : 4000000 ^ 3 ≤ (k : ℝ)) (hr : 0 ≤ r) (half : r ≤ 1 / 2) :
    ∃ β : ℝ, Staircase.Fits {0, β} (Staircase.box (k + r) (k + r))
      (((k : ℝ) + r) ^ 2 - 72 * min (k * r) ((k : ℝ) ^ (2 / 3 : ℝ))) :=
  two_orientation_above_fits hk hr half

example {k : ℕ} {r : ℝ}
    (hk : 16000000 ^ 3 ≤ (k : ℝ)) (hr : 0 < r) (half : r ≤ 1 / 2) :
    ∃ β : ℝ, Staircase.Fits {0, β} (Staircase.box (k - r) (k - r))
      (((k : ℝ) - r) ^ 2 - 60 * max (Real.sqrt k) (((k : ℝ) ^ 2 * r) ^ (1 / 3 : ℝ))) :=
  two_orientation_below_fits hk hr half

example {k : ℕ} (hk : 16000000 ^ 3 ≤ (k : ℝ)) :
    ∃ (L β : ℝ) (n : ℕ) (P : Packing (Fin n) L L), 0 ≤ L ∧ L < k ∧
      (k : ℝ) ^ 2 - n ≤ 62 * Real.sqrt k ∧ ∀ i, (P.tile i).angle ∈ ({0, β} : Set ℝ) :=
  two_orientation_compression_witness hk

example :
    ∃ C > (0 : ℝ), ∀ {L : ℝ} {k n : ℕ} (P : Packing (Fin n) L L) {r : ℝ},
      1 ≤ L → L = k - r → 0 < r → r ≤ 1 / 2 → 1 ≤ P.waste → P.UsesAtMost 2 →
      L ≤ C * P.waste ^ 2 ∧ r * L ≤ C * (P.waste + P.waste ^ 3 / L) :=
  TwoOrientationBelow.joint_estimate

example :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {r : ℝ}, 0 < r → r ≤ 1 / 2 →
      let w := max (Real.sqrt k) (((k : ℝ) ^ 2 * r) ^ (1 / 3 : ℝ))
      c * w ≤ orientationWaste 2 (k - r) ∧ orientationWaste 2 (k - r) ≤ 60 * w :=
  two_orientation_below_bounds

example :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      (∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L), 0 ≤ L → L < k → P.UsesAtMost 2 →
        c * Real.sqrt k ≤ (k : ℝ) ^ 2 - n) ∧
      ∃ (L β : ℝ) (n : ℕ) (P : Packing (Fin n) L L), 0 ≤ L ∧ L < k ∧
        (k : ℝ) ^ 2 - n ≤ 62 * Real.sqrt k ∧ ∀ i, (P.tile i).angle ∈ ({0, β} : Set ℝ) :=
  two_orientation_compression_bounds

open CompressionAngles in
example :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      0 ≤ L → L < k → (Finset.univ.image fun i => (P.tile i).inclination).card ≤ 3 →
      c * (k : ℝ) ^ (2 / 5 : ℝ) < (k : ℝ) ^ 2 - n :=
  three_inclinations

open CompressionAngles in
example :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      0 ≤ L → L < k → P.UsesAtMost 3 → c * (k : ℝ) ^ (2 / 5 : ℝ) < (k : ℝ) ^ 2 - n :=
  three_orientations

open CompressionAngles in
example {C : ℝ} (hC : 0 < C) :
    ∃ B a b u v c : ℝ, 1 ≤ B ∧ 0 < a ∧ a < b ∧ 0 < u ∧ u < v ∧ 0 < c ∧
      ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} (P : Packing (Fin n) k k),
      let x := (k : ℝ) ^ (1 / 16 : ℝ)
      P.StrictlyCompressed → P.waste ≤ C * x ^ 6 →
      B / x ^ 11 < 1 / (B * x ^ 10) ∧ B / x ^ 10 < a / x ^ 4 ∧ b / x ^ 4 < u / x ^ 2 ∧
      x ^ 32 / 2 ≤ P.tiltBand (-1) (B / x ^ 11) ∧
      c * x ^ 26 ≤ P.tiltBand (1 / (B * x ^ 10)) (B / x ^ 10) ∧
      c * x ^ 18 ≤ P.tiltBand (a / x ^ 4) (b / x ^ 4) ∧
      c * x ^ 12 ≤ P.tiltBand (u / x ^ 2) (v / x ^ 2) :=
  populations hC

open CompressionAngles in
example {C : ℝ} (hC : 0 < C) :
    ∃ d > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} (P : Packing (Fin n) k k),
      let x := (k : ℝ) ^ (1 / 16 : ℝ)
      P.StrictlyCompressed → P.waste ≤ C * x ^ 6 → ∀ S : Finset ℝ,
      (S.card ≤ 1 → d * x ^ 26 ≤ outside P S) ∧
      (S.card ≤ 2 → d * x ^ 18 ≤ outside P S) ∧
      (S.card ≤ 3 → d * x ^ 12 ≤ outside P S) :=
  outside_bounds hC

open CompressionAngles in
example :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      0 ≤ L → L < k → ∀ S : Finset ℝ, S.card ≤ 3 →
      c * (k : ℝ) ^ (2 / 5 : ℝ) < (k : ℝ) ^ 2 - n + outside P S :=
  exception_cost

open CompressionAngles in
example {k : ℕ} (hk : 1000 ^ 5 ≤ (k : ℝ)) :
    ∃ (L β α : ℝ) (n : ℕ) (P : Packing (Fin n) L L), 0 ≤ L ∧ L < k ∧
      (k : ℝ) ^ 2 - n ≤ 150 * (k : ℝ) ^ (2 / 5 : ℝ) ∧
      ∀ i, (P.tile i).angle ∈ ({0, β, α} : Set ℝ) :=
  three_witness hk

open CompressionAngles in
example :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      (∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L), 0 ≤ L → L < k → P.UsesAtMost 3 →
        c * (k : ℝ) ^ (2 / 5 : ℝ) < (k : ℝ) ^ 2 - n) ∧
      ∃ (L : ℝ) (n : ℕ) (P : Packing (Fin n) L L), 0 ≤ L ∧ L < k ∧ P.UsesAtMost 3 ∧
        (k : ℝ) ^ 2 - n ≤ 150 * (k : ℝ) ^ (2 / 5 : ℝ) :=
  three_bounds

open CompressionAngles in
example {k : ℕ} (hk : 10000 ^ 8 ≤ (k : ℝ)) :
    ∃ (L : ℝ) (n : ℕ) (P : Packing (Fin n) L L), 0 ≤ L ∧ L < k ∧ P.UsesAtMost 4 ∧
      (k : ℝ) ^ 2 - n ≤ 18000 * (k : ℝ) ^ (3 / 8 : ℝ) ∧
      ShortLists P (3 * (k : ℝ) ^ (13 / 8 : ℝ)) (55 * (k : ℝ) ^ (9 / 8 : ℝ))
        (23000 * (k : ℝ) ^ (3 / 4 : ℝ)) :=
  four_witness hk

open CompressionAngles in
example :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      (∀ {L : ℝ} {n : ℕ} (_P : Packing (Fin n) L L), 0 ≤ L → L < k →
        c * (k : ℝ) ^ (3 / 8 : ℝ) ≤ (k : ℝ) ^ 2 - n) ∧
      ∃ (L : ℝ) (n : ℕ) (P : Packing (Fin n) L L), 0 ≤ L ∧ L < k ∧ P.UsesAtMost 4 ∧
        (k : ℝ) ^ 2 - n ≤ 18000 * (k : ℝ) ^ (3 / 8 : ℝ) :=
  four_bounds

open CompressionAngles in
example :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      18000 * (k : ℝ) ^ (3 / 8 : ℝ) ≤ c / 2 * (k : ℝ) ^ (2 / 5 : ℝ) ∧
      ∀ m : ℕ, 18000 * (k : ℝ) ^ (3 / 8 : ℝ) ≤ m → (m : ℝ) ≤ c * (k : ℝ) ^ (2 / 5 : ℝ) →
        let n := k ^ 2 - m
        (k : ℝ) - 1 < Real.sqrt n ∧ Real.sqrt n ≤ minimumSide n ∧
        minimumSide n ≤ side 4 n ∧ side 4 n < side 3 n ∧ side 3 n = k ∧
        ∀ {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L → L < k → ∀ S : Finset ℝ,
          S.card ≤ 3 → c * (k : ℝ) ^ (2 / 5 : ℝ) < outside P S :=
  interval

open CompressionAngles in
example :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
      18000 * (k : ℝ) ^ (3 / 8 : ℝ) ≤ m → (m : ℝ) ≤ c * (k : ℝ) ^ (2 / 5 : ℝ) →
        let n := k ^ 2 - m
        ∀ P : Packing (Fin n) (minimumSide n) (minimumSide n),
          4 ≤ (Finset.univ.image fun i => (P.tile i).inclination).card :=
  optimal_inclinations

open CompressionAngles NonintegerOptima in
example :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 < r → r ≤ 2 →
      orientationWaste 3 (k - r) ≤ 6752 * max ((k : ℝ) ^ (3 / 7 : ℝ))
        ((k : ℝ) ^ (7 / 11 : ℝ) * r ^ (4 / 11 : ℝ)) :=
  NonintegerOptima.three_upper

open CompressionAngles NonintegerOptima in
example :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 < r → r ≤ 2 →
      orientationWaste 3 (k - r) * ((k : ℝ) / 2) ^ (1 / 33 : ℝ) ≤ 6752 * U k r :=
  NonintegerOptima.decay

open CompressionAngles NonintegerOptima in
example {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 < r → r ≤ 2 →
      orientationWaste 3 (k - r) ≤ c * U k r :=
  NonintegerOptima.negligible hc

open CompressionAngles NonintegerOptima in
example :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {L r : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      L = k - r → 0 < r → r < 1 → (k - 1) ^ 2 < n → P.UsesAtMost 2 →
      let t := c * U k r / k
      0 ≤ L - t ∧ n + c * U k r ≤ (orientationPackingNumber 3 (L - t) : ℝ) :=
  NonintegerOptima.improvement

open CompressionAngles NonintegerOptima in
example {b : ℕ} (hb : 1 ≤ b) (n : ℕ) : side b n ∈ sides b n :=
  NonintegerOptima.side_attained hb n

open CompressionAngles NonintegerOptima in
example :
    ∀ᶠ n : ℕ in atTop, side 2 n = minimumSide n ↔ ∃ k : ℕ, minimumSide n = k :=
  NonintegerOptima.exact_optimum

open CompressionAngles NonintegerOptima in
example :
    ∀ᶠ n : ℕ in atTop, (¬∃ k : ℕ, minimumSide n = k) →
      ∀ P : Packing (Fin n) (minimumSide n) (minimumSide n), ¬P.UsesAtMost 2 :=
  NonintegerOptima.necessary

open CompressionAngles NonintegerOptima in
example :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (¬∃ m : ℕ, side 2 n = m) →
      let k := ⌈side 2 n⌉₊
      let r := (k : ℝ) - side 2 n
      c * U k r / k ≤ side 2 n - side 3 n ∧
      side 2 n - side 3 n ≤ side 2 n - minimumSide n ∧
      side 2 n - minimumSide n ≤ 580 * U k r / k :=
  NonintegerOptima.savings

open CompressionAngles NonintegerOptima in
example :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ {L r : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      L = k - r → 0 < r → r ≤ 1 / 2 → ∀ S : Finset ℝ, S.card ≤ 2 →
      (∀ i, (P.tile i).inclination ∈ S) →
      c * max (Real.sqrt k) (((k : ℝ) ^ 2 * r) ^ (1 / 3 : ℝ)) ≤ P.waste :=
  NonintegerOptima.two_inclinations

open CompressionAngles NonintegerOptima in
example {C : ℝ} (hc : 1 ≤ C) :
    ∃ d > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {m n : ℕ} {u : ℝ} (P : Packing (Fin n) L L),
      L = m + u → 1 ≤ m → m ^ 2 < n → 0 < u → u ≤ 1 / 2 →
      P.waste ≤ C * (L ^ (1 / 5 : ℝ)) ^ 3 → ∀ S : Finset ℝ, S.card ≤ 2 →
      d * (L ^ (1 / 5 : ℝ)) ^ 6 ≤ (outside P S : ℝ) :=
  NonintegerOptima.above hc

open CompressionAngles NonintegerOptima in
example :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (¬∃ m : ℕ, minimumSide n = m) →
      ∀ P : Packing (Fin n) (minimumSide n) (minimumSide n), ∀ S : Finset ℝ, S.card ≤ 2 →
      let k := ⌈minimumSide n⌉₊
      c * U k (k - minimumSide n) ≤ (outside P S : ℝ) :=
  NonintegerOptima.exceptions

open CompressionAngles NonintegerOptima in
example :
    ∀ᶠ n : ℕ in atTop, (¬∃ m : ℕ, minimumSide n = m) →
      ∀ P : Packing (Fin n) (minimumSide n) (minimumSide n),
        3 ≤ (Finset.univ.image fun i => (P.tile i).inclination).card :=
  NonintegerOptima.distinct

section TailProfiles

open Tails TailProfiles Set
open scoped Topology

example {c : ℝ → ℝ} {K : ℝ} {g : ℝ → ℕ} (p : Profile c) (bd : Budget c K) (grow : Enough c g) :
    ∃ (n : ℝ → ℕ) (P : ∀ L, Packing (Fin (n L)) L L),
      (∀ᶠ L in atTop, (P L).waste ≤ wasteFactor K * cost L ∧ (P L).UsesAtMost (g L)) ∧
      ∀ b ∈ Domain, Tendsto (fun L => ratio (P L) b) atTop (𝓝 (c b)) :=
  TailProfiles.realize p bd grow

example {c : ℝ → ℝ} {D : ℝ} {g : ℝ → ℕ} (p : Profile c) (bd : Budget c (1 / 100)) (hd : 2000 ≤ D)
    (grow : Enough c g) :
    ∃ (n : ℕ → ℕ) (P : ∀ k, Packing (Fin (n k)) (extraSide D k) (extraSide D k)),
      (∀ᶠ k in atTop, n k = k ^ 2 + 1 ∧ (P k).UsesAtMost (g (extraSide D k))) ∧
      ∀ b ∈ Domain, Tendsto (fun k => ratio (P k) b) atTop (𝓝 (c b)) :=
  TailProfiles.extra p bd hd grow

example {S : Set ℝ} (hs : S.Countable) (hd : S ⊆ Domain) :
    ∃ c : ℝ → ℝ, Profile c ∧ Budget c (1 / 100) ∧ Function.support c = S :=
  TailProfiles.prescribed hs hd

example {F : Finset ℝ} (hd : ∀ b ∈ F, b ∈ Domain) :
    Profile (common F) ∧ Budget (common F) (1 / 100) :=
  TailProfiles.common_budget hd

example {c : ℝ → ℝ} {K a : ℝ} (bd : Budget c K) {F : Finset ℝ}
    (ne : F.Nonempty) (lo : ∀ b ∈ F, a ≤ c b) :
    a ≤ (K / F.card : ℝ) ^ 2 :=
  TailProfiles.common_upper bd ne lo

example {c : ℝ → ℝ} (p : Profile c) (sum : Summable fun b => √(c b)) :
    Occurs c :=
  TailProfiles.occurs p sum

example : ∃ A : ℝ, Diagonal A := TailProfiles.diagonal

example : ∃ K ≥ 0, Localized K := TailProfiles.localize

example : ∃ K ≥ (0 : ℝ), TailBound K := TailProfiles.separated_tails

example :
    ∃ K ≥ (0 : ℝ), ∀ {ι : Type*} [Preorder ι] [NeBot (atTop : Filter ι)]
      {l : ι → ℝ} {m : ι → ℕ} (P : ∀ i, Packing (Fin (m i)) (l i) (l i)),
      Tendsto l atTop atTop → ∀ {C : ℝ}, (∀ᶠ i in atTop, (P i).waste ≤ C * cost (l i)) →
      ∀ {c : ℝ → ℝ}, Profile c →
      (∀ b ∈ Domain, c b ≤ liminf (fun i => ratio (P i) b) atTop) → Budget c (K * max 1 C) :=
  TailProfiles.liminf_budget

example {c : ℝ → ℝ} (p : Profile c) :
    Occurs c ↔ Summable fun b => √(c b) :=
  TailProfiles.criterion p

example {F : Finset ℝ} (hd : ∀ b ∈ F, b ∈ Domain) {D : ℝ} (big : 2000 ≤ D) :
    ∃ (n : ℕ → ℕ) (P : ∀ k, Packing (Fin (n k)) (extraSide D k) (extraSide D k)),
      (∀ᶠ k in atTop, n k = k ^ 2 + 1 ∧ (P k).UsesAtMost (3 + 2 * F.card)) ∧
      ∀ b ∈ Domain, Tendsto (fun k => ratio (P k) b) atTop (𝓝 (common F b)) :=
  TailProfiles.finite_extra hd big

example {F : Finset ℝ} (hd : ∀ b ∈ F, b ∈ Domain) :
    ∃ (n : ℝ → ℕ) (P : ∀ L, Packing (Fin (n L)) L L),
      (∀ᶠ L in atTop, (P L).waste ≤ 3900 * cost L ∧ (P L).UsesAtMost (3 + 2 * F.card)) ∧
      ∀ b ∈ Domain, Tendsto (fun L => ratio (P L) b) atTop (𝓝 (common F b)) :=
  TailProfiles.finite_limits hd

example {g : ℝ → ℕ} (grow : Tendsto g atTop atTop) :
    ∃ (n : ℝ → ℕ) (P : ∀ L, Packing (Fin (n L)) L L),
      (∀ᶠ L in atTop, (P L).waste ≤ 3900 * L ^ (3 / 5 : ℝ) ∧ (P L).UsesAtMost (g L)) ∧
      ∀ b ∈ Domain, ∃ a : ℝ, 0 ≤ a ∧ (0 < a ↔ ∃ q : ℚ, (q : ℝ) = b) ∧
        Tendsto (fun L => ((P L).tiltTail (L ^ (-b)) : ℝ) /
          L ^ (6 / 5 + 3 * b / 2 : ℝ)) atTop (𝓝 a) :=
  TailProfiles.rational grow

end TailProfiles

open CompressionAngles in
example {P e : ℝ} (he : 0 ≤ e) (small : e < 1)
    (p A ξ X : ℝ) :
    let u := p - P * e
    ∃ F ∈ Set.Ico X (X + 1), ∀ j : ℤ,
      let r := ⌈P * (j + 1 - A)⌉
      let L := F - (j + 1) * u - (ξ + r * (1 + e) - j * p)
      Int.fract L ≤ e :=
  aligned_cut he small p A ξ X

open CompressionAngles in
example {ν M T S s w₀ w : ℝ} (hv : 0 < ν) (hl : 1 ≤ ν * M)
    (hu : ν * M ≤ 1 + ν) (width : w ∈ Set.Ico w₀ (w₀ + ν))
    (lo : M + 1 ≤ T + 4 * S + 2 * s) (hi : T + 4 * S + 2 * s ≤ M + 3) :
    let r := ⌈(2 + w₀ - w) / ν - T - 4 * S - 2 * s⌉
    M - 6 ≤ (r : ℝ) ∧ (r : ℝ) ≤ M ∧
    w - 2 + ν * (T + r + 4 * S + 2 * s) ∈ Set.Ico w₀ (w₀ + ν) :=
  wall_step hv hl hu width lo hi

example :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, m ≤ k →
      let w := min (m : ℝ) (max (Real.sqrt k) (((k : ℝ) * m) ^ (1 / 3 : ℝ)))
      (∀ {L : ℝ} (P : Packing (Fin (k ^ 2 - m)) L L), 0 ≤ L → P.UsesAtMost 2 →
        c * w ≤ P.waste) ∧
      ∃ (L : ℝ) (P : Packing (Fin (k ^ 2 - m)) L L),
        0 ≤ L ∧ L ≤ k ∧ P.UsesAtMost 2 ∧ P.waste ≤ 61 * w :=
  two_orientation_deletions_bounds

example :
    ∃ c > (0 : ℝ), ∀ {L R : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      1 ≤ L → L ≤ R ^ 2 → 0 < R → P.waste ≤ R →
      let p := L * integerDistance L
      R ≤ c * p → ∃ i, c * p ≤ (P.tile i).inclination * R ^ 2 :=
  tilt_scale_lower

example {C δ : ℝ} (hC : 1 ≤ C) (hd : 0 < δ) :
    ∃ c > (0 : ℝ), ∃ B > (0 : ℝ), ∃ X > (0 : ℝ),
      ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      let x := L ^ (1 / 3 : ℝ)
      1 ≤ L → X ≤ x → δ ≤ integerDistance L → P.waste ≤ C * x ^ 2 → P.UsesAtMost 2 →
      (∃ i, c ≤ (P.tile i).inclination * x) ∧ (∀ i, (P.tile i).inclination * x ≤ B) ∧
      P.angularEnergy ≤ B * L ∧ P.tiltTail (c / x) ≤ B * x ^ 5 ∧
      ∃ j, (P.tile j).inclination * Real.sqrt L ≤ B :=
  two_orientation_scales hC hd

example {C δ : ℝ} (hC : 1 ≤ C) (hd : 0 < δ) :
    ∃ c > (0 : ℝ), ∃ B > (0 : ℝ), ∃ X > (0 : ℝ),
      ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      let x := L ^ (1 / 3 : ℝ)
      1 ≤ L → X ≤ x → δ ≤ integerDistance L → P.waste ≤ C * x ^ 2 → P.UsesAtMost 2 →
      ∃ i j, (P.tile i).inclination < (P.tile j).inclination ∧
        (∀ k, orientation (P.tile k).angle = orientation (P.tile i).angle ∨
          orientation (P.tile k).angle = orientation (P.tile j).angle) ∧
        (P.tile i).inclination * Real.sqrt L ≤ B ∧
        c ≤ (P.tile j).inclination * x ∧ (P.tile j).inclination * x ≤ B ∧
        let N₁ := P.orientationCount (orientation (P.tile i).angle)
        let N₂ := P.orientationCount (orientation (P.tile j).angle)
        N₁ + N₂ = n ∧ c * x ^ 5 ≤ N₂ ∧ (N₂ : ℝ) ≤ B * x ^ 5 ∧
          (N₂ : ℝ) ≤ L ^ 2 - N₁ ∧ L ^ 2 - N₁ ≤ 2 * N₂ :=
  two_orientation_population hC hd

example {C δ : ℝ} (hC : 0 < C) (hd : 0 < δ) :
    ∃ a b u v c X : ℝ, 0 < a ∧ a < b ∧ 0 < u ∧ u < v ∧ 0 < c ∧ 0 < X ∧
      ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      let x := L ^ (1 / 5 : ℝ)
      1 ≤ L → X ≤ x → δ ≤ integerDistance L → P.waste ≤ C * x ^ 3 →
      b / x ^ 2 < u / x ∧
        c * x ^ 9 ≤ P.tiltBand (a / x ^ 2) (b / x ^ 2) ∧
        c * x ^ 6 ≤ P.tiltBand (u / x) (v / x) :=
  simultaneous_tilt_populations hC hd

open TiltScales in
example :
    ∃ D > (0 : ℝ), ∀ {k n : ℕ} {r t : ℝ}, 0 ≤ r → r ≤ 1 / 2 → 0 < t →
      ∀ P : Packing (Fin n) (k + r) (k + r),
      (n : ℝ) - (k : ℝ) ^ 2 + AboveInt.nonSlitWaste P r / 2 ≤
        8 * r * P.smallAngleEnergy t + D * r * P.waste / t :=
  grid_energy_balance

example {C δ : ℝ} (hC : 0 < C) (hd : 0 < δ) :
    ∃ a b u v c X : ℝ, 0 < a ∧ a < b ∧ 0 < u ∧ u < v ∧ 0 < c ∧ 0 < X ∧
      ∀ {k n : ℕ} {r : ℝ}, 1 ≤ k → 0 < r → r ≤ 1 / 2 →
      ∀ P : Packing (Fin n) (k + r) (k + r),
      let L := (k : ℝ) + r
      let x := L ^ (1 / 5 : ℝ)
      X ≤ x → P.waste ≤ C * x ^ 3 →
      δ * L * r ≤ (n : ℝ) - (k : ℝ) ^ 2 + AboveInt.nonSlitWaste P r / 2 →
      b / x ^ 2 < u / x ∧
        c * x ^ 9 ≤ P.tiltBand (a / x ^ 2) (b / x ^ 2) ∧
        c * x ^ 6 ≤ P.tiltBand (u / x) (v / x) :=
  tilt_populations_of_grid_gain hC hd

example {C : ℝ} (hC : 0 < C) :
    ∃ a b u v c X : ℝ, 0 < a ∧ a < b ∧ 0 < u ∧ u < v ∧ 0 < c ∧ 0 < X ∧
      ∀ {k n : ℕ} {r : ℝ}, 1 ≤ k → 0 < r → r ≤ 1 / 2 →
      ∀ P : Packing (Fin n) (k + r) (k + r),
      let L := (k : ℝ) + r
      let x := L ^ (1 / 5 : ℝ)
      X ≤ x → P.waste ≤ C * x ^ 3 → P.waste ≤ L * r →
      b / x ^ 2 < u / x ∧
        c * x ^ 9 ≤ P.tiltBand (a / x ^ 2) (b / x ^ 2) ∧
        c * x ^ 6 ≤ P.tiltBand (u / x) (v / x) :=
  tilt_populations_above_grid hC

open TiltScales in
example :
    ∃ K₀ > (0 : ℝ), ∀ K ≥ K₀, ∃ η > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ {k n : ℕ} {r : ℝ}, k ^ 2 < n → 0 < r → r ≤ η → (k : ℝ) * r ^ 3 ≤ η →
      ∀ P : Packing (Fin n) (k + r) (k + r),
      c ≤ r ^ 2 * exceptionalEnergy P (fun i => gridCutoff K r (P.tile i)) :=
  exceptional_energy_lower

example :
    ∃ a B η c : ℝ, 0 < a ∧ 0 < B ∧ 0 < η ∧ 0 < c ∧
      ∀ {k n : ℕ} {r : ℝ}, k ^ 2 < n → 0 < r → r ≤ η → (k : ℝ) * r ^ 3 ≤ η →
      ∀ P : Packing (Fin n) (k + r) (k + r),
      c ≤ r ^ 4 * (exceptionalBand P (a / (((k : ℝ) + r) * r)) (B * r) : ℝ) :=
  exceptional_tiles_above_grid

open TiltScales in
example :
    ∃ η > (0 : ℝ), ∀ {k n : ℕ} {r : ℝ}, 1 ≤ k → k ^ 2 < n →
      0 < r → r ≤ η → (k : ℝ) * r ^ 3 ≤ η →
      ∀ P : Packing (Fin n) (k + r) (k + r),
        η ≤ r ^ (3 / 2 : ℝ) * AboveInt.nonSlitWaste P r :=
  off_slit_obstruction

example {C : ℝ} (hC : 0 < C) :
    ∃ a b u v c X : ℝ, 0 < a ∧ a < b ∧ 0 < u ∧ u < v ∧ 0 < c ∧ 0 < X ∧
      ∀ {k n : ℕ} {r : ℝ}, 1 ≤ k → k ^ 2 < n → 0 < r → r ≤ 1 / 2 →
      ∀ P : Packing (Fin n) (k + r) (k + r),
      let L := (k : ℝ) + r
      let x := L ^ (1 / 5 : ℝ)
      X ≤ x → P.waste ≤ C * x ^ 3 →
      b / x ^ 2 < u / x ∧
        c * x ^ 9 ≤ P.tiltBand (a / x ^ 2) (b / x ^ 2) ∧
        c * x ^ 6 ≤ P.tiltBand (u / x) (v / x) :=
  uniform_tilt_populations_above_grid hC

example {C : ℝ} (hC : 0 < C) :
    ∃ a b u v c X : ℝ, 0 < a ∧ a < b ∧ 0 < u ∧ u < v ∧ 0 < c ∧ 0 < X ∧
      ∀ {k n : ℕ} {r : ℝ}, 1 ≤ k → k ^ 2 < n → 0 < r →
      let x := (k : ℝ) ^ (1 / 5 : ℝ)
      X ≤ x → r ≤ C / x ^ 2 → ∀ P : Packing (Fin n) (k + r) (k + r),
        b / x ^ 2 < u / x ∧
        c * x ^ 9 ≤ P.tiltBand (a / x ^ 2) (b / x ^ 2) ∧
        c * x ^ 6 ≤ P.tiltBand (u / x) (v / x) :=
  one_extra_tilt_populations hC

example {C : ℝ} (hC : 0 < C) :
    ∃ B > (0 : ℝ), ∃ X > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      let x := L ^ (1 / 5 : ℝ)
      1 ≤ L → X ≤ x → P.waste ≤ C * x ^ 3 →
      ∃ i, (P.tile i).inclination * Real.sqrt L ≤ B :=
  nearly_upright_tile hC

example {C δ : ℝ} (hC : 0 < C) (hd : 0 < δ) :
    ∃ c > (0 : ℝ), ∃ B > (0 : ℝ), ∃ X > (0 : ℝ),
      ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      let x := L ^ (1 / 5 : ℝ)
      1 ≤ L → X ≤ x → δ ≤ integerDistance L → P.waste ≤ C * x ^ 3 → P.UsesAtMost 3 →
      ∃ i j k, (P.tile i).inclination < (P.tile j).inclination ∧
        (P.tile j).inclination < (P.tile k).inclination ∧
        (∀ r, orientation (P.tile r).angle = orientation (P.tile i).angle ∨
          orientation (P.tile r).angle = orientation (P.tile j).angle ∨
          orientation (P.tile r).angle = orientation (P.tile k).angle) ∧
        (P.tile i).inclination * Real.sqrt L ≤ B ∧
        c ≤ (P.tile j).inclination * x ^ 2 ∧ (P.tile j).inclination * x ^ 2 ≤ B ∧
        c ≤ (P.tile k).inclination * x ∧ (P.tile k).inclination * x ≤ B ∧
        let N₁ := P.orientationCount (orientation (P.tile i).angle)
        let N₂ := P.orientationCount (orientation (P.tile j).angle)
        let N₃ := P.orientationCount (orientation (P.tile k).angle)
        N₁ + N₂ + N₃ = n ∧ c * x ^ 9 ≤ N₂ ∧ (N₂ : ℝ) ≤ B * x ^ 9 ∧
          c * x ^ 6 ≤ N₃ ∧ (N₃ : ℝ) ≤ B * x ^ 7 ∧
          (N₂ : ℝ) ≤ L ^ 2 - N₁ ∧ L ^ 2 - N₁ ≤ 2 * N₂ :=
  three_orientation_population hC hd

example {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ a b d δ : ℝ, 0 < a ∧ a < b ∧ 0 < d ∧ 0 < δ ∧
      ∀ {L x : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      let R := L ^ (3 / 5 : ℝ)
      1 ≤ L → P.waste ≤ C * R → L ^ (-2 / 5 : ℝ) ≤ x → x ≤ δ →
      c * R ^ 2 ≤ P.tiltTail x * x ^ (3 / 2 : ℝ) →
      x < a * Real.sqrt x ∧
        d * R ≤ P.tiltBand (a * Real.sqrt x) (b * Real.sqrt x) * x ^ (3 / 2 : ℝ) :=
  fourth_tilt_scale hC hc

example {C c β : ℝ} (hC : 0 < C) (hc : 0 < c) (hβ : 0 < β) :
    ∃ a b d X : ℝ, 0 < a ∧ a < b ∧ 0 < d ∧ 0 < X ∧
      ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      let x := L ^ (1 / 10 : ℝ)
      1 ≤ L → X ≤ x → P.waste ≤ C * x ^ 6 → c * x ^ 15 ≤ P.tiltTail (β / x ^ 2) →
      d * x ^ 9 ≤ P.tiltBand (a / x) (b / x) :=
  fourth_tilt_population hC hc hβ

example {C c β δ : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ X > (0 : ℝ), ∀ {L : ℝ} {n : ℕ} (P : Packing (Fin n) L L),
      let x := L ^ (1 / 10 : ℝ)
      1 ≤ L → X ≤ x → δ ≤ integerDistance L → P.waste ≤ C * x ^ 6 →
      c * x ^ 15 ≤ P.tiltTail (β / x ^ 2) → ¬ P.UsesAtMost 3 :=
  fourth_orientation_required hC hc hβ hδ

example {C c β : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hβ : 0 < β) :
    ∃ X > (0 : ℝ), ∀ {k n : ℕ} {r : ℝ},
      1 ≤ k → k ^ 2 < n → 0 < r → r ≤ 1 / 2 →
      ∀ P : Packing (Fin n) (k + r) (k + r),
      let x := ((k : ℝ) + r) ^ (1 / 10 : ℝ)
      X ≤ x → P.waste ≤ C * x ^ 6 → c * x ^ 15 ≤ P.tiltTail (β / x ^ 2) →
      ¬ P.UsesAtMost 3 :=
  fourth_orientation_above_grid hC hc hβ

example {L Z : ℝ} {n : ℕ} (P : Packing (Fin n) L L) :
    HasTiltPopulations P Z ↔
    let v := L ^ (1 / 5 : ℝ)
    P.UsesAtMost 3 ∧ ∃ β γ : ℝ, 0 < -β ∧ -β < γ ∧ γ < Real.pi / 4 ∧
      -β * v ^ 2 ∈ Set.Icc (1 / 2 : ℝ) 4 ∧ γ * v ∈ Set.Icc (1 : ℝ) 6 ∧
      (∀ i, (P.tile i).angle ∈ ({0, β, γ} : Set ℝ)) ∧
      let N₁ := P.orientationCount (orientation 0)
      let N₂ := P.orientationCount (orientation β)
      let N₃ := P.orientationCount (orientation γ)
      0 < N₁ ∧ N₁ + N₂ + N₃ = n ∧
        v ^ 9 / 2 ≤ N₂ ∧ (N₂ : ℝ) ≤ 5 * v ^ 9 ∧
        Z / 12 ≤ N₃ ∧ (N₃ : ℝ) ≤ 80 * Z := Iff.rfl

example {L Z : ℝ} {n : ℕ} (large : 4000000 ^ 5 ≤ L)
    (lo : L ^ (6 / 5 : ℝ) ≤ Z) (hi : Z ≤ L ^ (7 / 5 : ℝ))
    (enough : 1840 * L ^ (3 / 5 : ℝ) ≤ L ^ 2 - n)
    (loss : L ^ 2 - n ≤ 5000 * L ^ (3 / 5 : ℝ)) :
    ∃ P : Packing (Fin n) L L, HasTiltPopulations P Z :=
  prescribed_tilt_populations large lo hi enough loss

example {L Z : ℝ} (large : 4000000 ^ 5 ≤ L)
    (lo : L ^ (6 / 5 : ℝ) ≤ Z) (hi : Z ≤ L ^ (7 / 5 : ℝ)) :
    ∃ (n : ℕ) (P : Packing (Fin n) L L),
      P.waste ≤ 1841 * L ^ (3 / 5 : ℝ) ∧ HasTiltPopulations P Z :=
  three_orientation_population_range large lo hi

example {k : ℕ} (large : (4000000 : ℝ) ^ 5 ≤ k) :
    let x := (k : ℝ) ^ (1 / 5 : ℝ)
    let L := (k : ℝ) + 2000 / x ^ 2
    ∀ Z : ℝ, L ^ (6 / 5 : ℝ) ≤ Z → Z ≤ L ^ (7 / 5 : ℝ) →
      ∃ P : Packing (Fin (k ^ 2 + 1)) L L,
        P.waste ≤ 4000 * L ^ (3 / 5 : ℝ) ∧ HasTiltPopulations P Z :=
  one_extra_population_range large

example {L x : ℝ} {n : ℕ} (P : Packing (Fin n) L L) :
    P.tiltMultiplicity x = (Finset.univ.filter fun i => (P.tile i).inclination = x).card := rfl

example {L x : ℝ} {n : ℕ} (P : Packing (Fin n) L L) :
    P.tiltMultiplicity x ≤ P.tiltTail x :=
  P.tiltMultiplicity_le_tiltTail x

example {L x : ℝ} (large : 4000000 ^ 5 ≤ L)
    (lo : L ^ (-2 / 5 : ℝ) ≤ x) (hi : x ≤ Real.pi / 4) :
    ∃ (n : ℕ) (P : Packing (Fin n) L L), P.UsesAtMost 5 ∧
      P.waste ≤ 5800 * L ^ (3 / 5 : ℝ) ∧
      L ^ (6 / 5 : ℝ) ≤ 16000000000 * P.tiltMultiplicity x * x ^ (3 / 2 : ℝ) :=
  tilt_tail_sharp large lo hi

example {L : ℝ} (large : 4000000 ^ 5 ≤ L) :
    ∃ (x : ℝ) (n : ℕ) (P : Packing (Fin n) L L),
      1 ≤ x * L ^ (1 / 5 : ℝ) ∧ x * L ^ (1 / 5 : ℝ) ≤ 6 ∧
      P.UsesAtMost 4 ∧ P.waste ≤ 5800 * L ^ (3 / 5 : ℝ) ∧
      L ^ (3 / 2 : ℝ) ≤ 576000000000 * P.tiltMultiplicity x :=
  four_orientation_tail_sharp large

section SimultaneousTails

open WastedSpace.Tails

variable {B : Finset ℝ} {m : ℕ}

example : Valid B ↔ ∀ b ∈ B, 0 < b ∧ b ≤ 2 / 5 := Iff.rfl

example {n : ℕ} {L c : ℝ} (hl : 0 < L) (P : Packing (Fin n) L L) :
    Sharp P B c ↔ ∀ b ∈ B, c * L ^ (6 / 5 + 3 * b / 2 : ℝ) ≤ P.tiltTail (L ^ (-b)) :=
  sharp_iff hl P

example : budget B = 1 + (({2 / 5, 1 / 5} : Finset ℝ) ∪ B ∪ B.image (· / 2)).card :=
  formula B

example {δ : ℝ} (h : Valid B) (hd : 0 < δ) (hu : δ ≤ 1 / 2) :
    (∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ L in atTop, δ ≤ integerDistance L →
      ∃ (n : ℕ) (P : Packing (Fin n) L L), P.waste ≤ C * L ^ (3 / 5 : ℝ) ∧
        P.UsesAtMost m ∧ Sharp P B c) ↔ budget B ≤ m :=
  away_iff h hd hu

example {D : ℝ} (h : Valid B) (hd : 2000 ≤ D) :
    (∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + D * (k : ℝ) ^ (-2 / 5 : ℝ)
      ∃ P : Packing (Fin (k ^ 2 + 1)) L L, P.UsesAtMost m ∧ Sharp P B c) ↔ budget B ≤ m :=
  extra_iff h hd

example (hm : 3 ≤ m) :
    Valid (chain (m - 2)) ∧ (chain (m - 2)).card = m - 2 ∧ budget (chain (m - 2)) = m ∧
    ∀ S, Valid S → budget S ≤ m → S.card ≤ m - 2 ∧
      (S.card = m - 2 → S = chain (m - 2)) :=
  WastedSpace.Tails.maximum hm

end SimultaneousTails

end Orientations

section SixDeletions

open Finite.SixDeletions MeasureTheory

example {value : Point → ℝ} {q r : UnitSquare}
    (hq : Finite.Selector.matchesProjections value q)
    (hr : Finite.Selector.matchesProjections value r) :
    ¬Disjoint q.closedTile r.closedTile :=
  Finite.Selector.intersects_of_projections hq hr

example {r : ProbeRow} (hr : r ∈ probes) {ν μ : Measure Point}
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (test : r.Test ν) (h : ν ≤ μ)
    (cover : ∀ q : UnitSquare, q.closedTile ⊆ rect r.side r.side → 1 ≤ μ.real q.closedTile) :
    ((r.side ^ 2 - 6 : ℕ) : ℝ) < (r.lower : ℝ) / scale ∧
      (r.lower : ℝ) / scale ≤ μ.real (rect r.side r.side) :=
  extension_cost hr test h cover

example (q : UnitSquare) {z w : ℝ} (hz : z ≤ q.center.2) (hw : 0 ≤ w)
    (hlo : ∀ p ∈ q.closedTile, z - w ≤ p.2) :
    volume.real (cap q z) ≤ volume.real (chord q z) * w :=
  cap_area_le q hz hw hlo

example {D : Layout.Data} (h : D.Checked) (L : LineTotals)
    {a b : ℕ} (ha : 14 ≤ a) (hb : 14 ≤ b) :
    Comparison (Layout.Data.field h L ha hb) D.refs :=
  h.comparison L ha hb

example {D : Layout.Data} (h : D.Dense) (q : UnitSquare) (hq : WallPose q) :
    scale * (1 - volume.real (cap q 5.8)) + capDensity * volume.real (chord q 5.8) ≤
      D.refs.wall.real q.closedTile :=
  h.line58 q hq

example {A : Layout.Grid} {D : Layout.Data} (seed : Layout.totalsCheck A = true)
    (layout : D.check = true) (poses : PoseChecks D.refs) : Uniform :=
  Layout.uniform_of_check seed layout poses

example {r : ProbeRow} (hr : r ∈ probes) {C : Layout.Grid} {X Y : r.Index → ProbeRow.Motion}
    {d : ℝ} (c : r.Checks C X Y d) {μ : Measure Point} [IsFiniteMeasure μ]
    (h : r.prescribedField C ≤ μ)
    (cover : ∀ q : UnitSquare, q.closedTile ⊆ rect r.side r.side → 1 ≤ μ.real q.closedTile) :
    ((r.side ^ 2 - 6 : ℕ) : ℝ) < (r.lower : ℝ) / scale ∧
      (r.lower : ℝ) / scale ≤ μ.real (rect r.side r.side) :=
  extension_cost hr c.test h cover

example {A : Layout.Grid} {D : Layout.Data} (seed : Layout.totalsCheck A = true)
    (layout : D.check = true) (tests : Replay.Local D) {a b : ℕ} (ha : 14 ≤ a) (hb : 14 ≤ b)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxa : x < a) (hyb : y < b) :
    packingNumber x y ≤ a * b - 7 :=
  Finite.packingNumber_rectangle_six_deletions (Replay.uniform seed layout tests)
    ha hb hx hy hxa hyb

example {n : ℕ} {A : Layout.Grid} {t : Fin n → Replay.Tag} (h : Replay.Nine A t)
    (half : CubePacking.SixFace.Replay .halfStrip) :
    minimumSide 75 = 9 ∧ CubePacking.minimumSide 722 = 9 :=
  ⟨Finite.minimumSide_75 (.inr h.certified), CubePacking.minimumSide_722 half (.inr h.certified)⟩

example {A B : Layout.Grid} {D : Layout.Data} (seed : Layout.totalsCheck A = true)
    (layout : D.check = true) (tests : Replay.Local D)
    {n : ℕ} {t : Fin n → Replay.Tag} (nineData : Replay.Nine B t)
    (prior : ∀ r ∈ earlierRows, r.Certified) (half : CubePacking.SixFace.Replay .halfStrip)
    {k : ℕ} (hk : 9 ≤ k) : minimumSide (k ^ 2 - 6) = k ∧
    ∀ m, k ^ 3 - 7 ≤ m → m ≤ k ^ 3 → CubePacking.minimumSide m = k :=
  let u := Replay.uniform seed layout tests
  let f := nineData.finite prior
  ⟨Finite.minimumSide_six_deletions u f hk, fun _ lo hi =>
    CubePacking.minimumSide_seven_deletions_interval half u f hk lo hi⟩

example (h : Uniform) {a b : ℕ} (ha : 14 ≤ a) (hb : 14 ≤ b) :
    ∃ μ : Measure Point, μ Set.univ ≠ ⊤ ∧ μ (rect a b)ᶜ = 0 ∧
      μ.real Set.univ = (a : ℝ) * b - 6.258339660 ∧
      ∀ q : UnitSquare, q.closedTile ⊆ rect a b → 1 ≤ μ.real q.closedTile :=
  covering_measure h ha hb

example (h : Uniform) {a b : ℕ} (ha : 14 ≤ a) (hb : 14 ≤ b)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxa : x < a) (hyb : y < b) :
    packingNumber x y ≤ a * b - 7 :=
  Finite.packingNumber_rectangle_six_deletions h ha hb hx hy hxa hyb

example (h : Uniform) {k : ℕ} (hk : 14 ≤ k) : minimumSide (k ^ 2 - 6) = k :=
  Finite.minimumSide_six_deletions_of_fourteen h hk

example (h : Shortened.seven.Checked) : 6.944 ≤ minimumSide 43 :=
  Finite.minimumSide_43_lower h

example (h : Shortened.eight.Checked) : 7.9804 ≤ minimumSide 58 :=
  Finite.minimumSide_58_lower h

example (h : nine.Certified ∨ nineCross.Certified) : minimumSide 75 = 9 :=
  Finite.minimumSide_75 h

example (half : CubePacking.SixFace.Replay .halfStrip) (h : nine.Certified ∨ nineCross.Certified) :
    CubePacking.minimumSide 722 = 9 :=
  CubePacking.minimumSide_722 half h

example (h : Uniform) (small : FiniteChecks) {k : ℕ} (hk : 9 ≤ k) :
    minimumSide (k ^ 2 - 6) = k ∧ 7 ≤ packingDeficiency k :=
  ⟨Finite.minimumSide_six_deletions h small hk, Finite.seven_le_packingDeficiency h small hk⟩

example (half : CubePacking.SixFace.Replay .halfStrip) (h : Uniform)
    (small : FiniteChecks) {k : ℕ} (hk : 9 ≤ k) : CubePacking.minimumSide (k ^ 3 - 7) = k :=
  CubePacking.minimumSide_seven_deletions half h small hk

example (half : CubePacking.SixFace.Replay .halfStrip) (h : Uniform)
    (small : FiniteChecks) {k n : ℕ} (hk : 9 ≤ k) (lo : k ^ 3 - 7 ≤ n) (hi : n ≤ k ^ 3) :
    CubePacking.minimumSide n = k ∧ 8 ≤ CubePacking.packingDeficiency k :=
  ⟨CubePacking.minimumSide_seven_deletions_interval half h small hk lo hi,
    CubePacking.eight_le_packingDeficiency half h small hk⟩

example (half : CubePacking.SixFace.Replay .halfStrip) (h : Uniform)
    (small : FiniteChecks) (planes : CubePacking.GridPlanes.CoversFiveToEight)
    {k n : ℕ} (hk : 5 ≤ k) (lo : k ^ 3 - 7 ≤ n) (hi : n ≤ k ^ 3) :
    CubePacking.minimumSide n = k ∧ 8 ≤ CubePacking.packingDeficiency k :=
  ⟨CubePacking.minimumSide_seven_deletions_interval_of_five half h small planes hk lo hi,
    CubePacking.eight_le_packingDeficiency_of_five half h small planes hk⟩

end SixDeletions

section SevenDeletions

open Finite.SevenDeletions

example (h : seven.OneSided) : 6.875 < minimumSide 42 := Finite.minimumSide_42 h
example (h : eight.OneSided) : 7.914 < minimumSide 57 := Finite.minimumSide_57 h
example (h : nine.OneSided) : 8.9465 < minimumSide 74 := Finite.minimumSide_74 h

-- At 399/40 coverage of tilted tiles suffices even when the packing has shared edges.
example (F : Finite.SevenDeletions.Field) (hf : F.Diffuse)
    (cost : F.μ.real Set.univ ≤ 92801065491)
    (cover : ∀ q : UnitSquare, q.closedTile ⊆ rect (399/40) (399/40) → Tilted q →
      997866000 ≤ F.μ.real (F.claim q)) : 9.975 < minimumSide 93 := by
  apply Finite.minimumSide_93
  refine ⟨F, hf, ?_, ?_⟩
  · simpa [Row.cost, ten] using cost
  · simpa [Row.side, ten] using cover

example (h : NeighborChecks) : minimumSide 114 = 11 := Finite.minimumSide_114 h
example (h : twelve.Covered) : minimumSide 137 = 12 := Finite.minimumSide_137 h
example (h : thirteen.Covered) : minimumSide 162 = 13 := Finite.minimumSide_162 h
example (h : fourteen.Covered) : minimumSide 189 = 14 := Finite.minimumSide_189 h

example (h : ExactChecks) {k : ℕ} (lo : 11 ≤ k) (hi : k ≤ 14) :
    minimumSide (k ^ 2 - 7) = k :=
  Finite.minimumSide_seven_deletions h lo hi

example (half : CubePacking.SixFace.Replay .halfStrip) (checks : ExactChecks)
    (middle : ∀ k : ℕ, 15 ≤ k → k ≤ 18 → minimumSide (k ^ 2 - 7) = k)
    (large : ∀ k : ℕ, 19 ≤ k → minimumSide (k ^ 2 - 7) = k)
    {k n : ℕ} (hk : 11 ≤ k) (lo : k ^ 3 - 9 ≤ n) (hi : n ≤ k ^ 3) :
    minimumSide (k ^ 2 - 7) = k ∧ CubePacking.minimumSide (k ^ 3 - 9) = k ∧
      CubePacking.minimumSide n = k ∧ 10 ≤ CubePacking.packingDeficiency k :=
  ⟨Finite.minimumSide_seven_deletions_of_eleven checks middle large hk,
    CubePacking.minimumSide_nine_deletions half checks middle large hk,
    CubePacking.minimumSide_nine_deletions_interval half checks middle large hk lo hi,
    CubePacking.ten_le_packingDeficiency half checks middle large hk⟩

example (A : Lines) (h : A.Ordinary seven) : 6.875 < minimumSide 42 :=
  Finite.minimumSide_42 (A.oneSided h)
example (A : Lines) (h : A.Ordinary eight) : 7.914 < minimumSide 57 :=
  Finite.minimumSide_57 (A.oneSided h)
example (A : Lines) (h : A.Ordinary nine) : 8.9465 < minimumSide 74 :=
  Finite.minimumSide_74 (A.oneSided h)
example (A : Lines) (h : A.Positive ten) : 9.975 < minimumSide 93 :=
  Finite.minimumSide_93 (A.endpoint h)

example {a b c d : Lines} (cost : a.cost ≤ eleven.cost) (table : Table a)
    (h₁ : b.Positive twelve) (h₂ : c.Positive thirteen) (h₃ : d.Positive fourteen)
    {k : ℕ} (lo : 11 ≤ k) (hi : k ≤ 14) : minimumSide (k ^ 2 - 7) = k :=
  Finite.minimumSide_seven_deletions (Finite.exactChecks_of_lines cost table h₁ h₂ h₃) lo hi

end SevenDeletions

section EightDeletions

open Finite.EightDeletions

example {w : Witness 17} (mass : w.mass = 280378745800) (cover : w.Covers) :
    minimumSide 281 = 17 :=
  Finite.minimumSide_281 mass cover

example {w : Witness 17} (mass : w.mass = 280378745800) (cover : w.Covers)
    {n : ℕ} (lo : 281 ≤ n) (hi : n ≤ 289) : minimumSide n = 17 :=
  Finite.minimumSide_281_interval mass cover lo hi

example {w : Witness 18} (mass : w.mass = 315326047760) (cover : w.Covers) :
    minimumSide 316 = 18 :=
  Finite.minimumSide_316 mass cover

example {w : Witness 18} (mass : w.mass = 315326047760) (cover : w.Covers)
    {n : ℕ} (lo : 316 ≤ n) (hi : n ≤ 324) : minimumSide n = 18 :=
  Finite.minimumSide_316_interval mass cover lo hi

example {w : Table 19 48} (mass : w.mass = 3493142014025008) (cover : w.Covers) :
    minimumSide 353 = 19 :=
  Finite.minimumSide_353 mass cover

example {w : Table 19 48} (mass : w.mass = 3493142014025008) (cover : w.Covers)
    {n : ℕ} (lo : 353 ≤ n) (hi : n ≤ 361) : minimumSide n = 19 :=
  Finite.minimumSide_353_interval mass cover lo hi

example {w : Table 20 24} (mass : w.mass = 969767858077376) (cover : w.Covers) :
    minimumSide 392 = 20 :=
  Finite.minimumSide_392 mass cover

example {w : Table 20 24} (mass : w.mass = 969767858077376) (cover : w.Covers)
    {n : ℕ} (lo : 392 ≤ n) (hi : n ≤ 400) : minimumSide n = 20 :=
  Finite.minimumSide_392_interval mass cover lo hi

example {w : Table 21 24} (mass : w.mass = 1071195987314708) (cover : w.Covers) :
    minimumSide 433 = 21 :=
  Finite.minimumSide_433 mass cover

example {w : Table 21 24} (mass : w.mass = 1071195987314708) (cover : w.Covers)
    {n : ℕ} (lo : 433 ≤ n) (hi : n ≤ 441) : minimumSide n = 21 :=
  Finite.minimumSide_433_interval mass cover lo hi

example {w17 : Witness 17} {w18 : Witness 18}
    {w19 : Table 19 48} {w20 : Table 20 24} {w21 : Table 21 24}
    (mass17 : w17.mass = 280378745800) (cover17 : w17.Covers)
    (mass18 : w18.mass = 315326047760) (cover18 : w18.Covers)
    (mass19 : w19.mass = 3493142014025008) (cover19 : w19.Covers)
    (mass20 : w20.mass = 969767858077376) (cover20 : w20.Covers)
    (mass21 : w21.mass = 1071195987314708) (cover21 : w21.Covers)
    (side16 : minimumSide 248 = 16)
    (side22 : minimumSide 476 = 22) (side23 : minimumSide 521 = 23)
    (large : ∀ k : ℕ, 24 ≤ k → minimumSide (k ^ 2 - 8) = k)
    {k : ℕ} (hk : 16 ≤ k) : minimumSide (k ^ 2 - 8) = k :=
  Finite.minimumSide_eight_deletions mass17 cover17 mass18 cover18 mass19 cover19
    mass20 cover20 mass21 cover21 side16 side22 side23 large hk

example (half : CubePacking.SixFace.Replay .halfStrip)
    {w17 : Witness 17} {w18 : Witness 18}
    {w19 : Table 19 48} {w20 : Table 20 24} {w21 : Table 21 24}
    (mass17 : w17.mass = 280378745800) (cover17 : w17.Covers)
    (mass18 : w18.mass = 315326047760) (cover18 : w18.Covers)
    (mass19 : w19.mass = 3493142014025008) (cover19 : w19.Covers)
    (mass20 : w20.mass = 969767858077376) (cover20 : w20.Covers)
    (mass21 : w21.mass = 1071195987314708) (cover21 : w21.Covers)
    (side16 : minimumSide 248 = 16)
    (side22 : minimumSide 476 = 22) (side23 : minimumSide 521 = 23)
    (large : ∀ k : ℕ, 24 ≤ k → minimumSide (k ^ 2 - 8) = k)
    {k n : ℕ} (hk : 16 ≤ k) (lo : k ^ 3 - 10 ≤ n) (hi : n ≤ k ^ 3) :
    CubePacking.minimumSide (k ^ 3 - 10) = k ∧ CubePacking.minimumSide n = k ∧
      11 ≤ CubePacking.packingDeficiency k :=
  ⟨CubePacking.minimumSide_ten_deletions half mass17 cover17 mass18 cover18
      mass19 cover19 mass20 cover20 mass21 cover21 side16 side22 side23 large hk,
    CubePacking.minimumSide_ten_deletions_interval half mass17 cover17 mass18 cover18
      mass19 cover19 mass20 cover20 mass21 cover21 side16 side22 side23 large hk lo hi,
    CubePacking.eleven_le_packingDeficiency half mass17 cover17 mass18 cover18
      mass19 cover19 mass20 cover20 mass21 cover21 side16 side22 side23 large hk⟩

end EightDeletions

example (half : CubePacking.SixFace.Replay .halfStrip)
    (planar : ∀ k : ℕ, 32 ≤ k → minimumSide (k ^ 2 - 9) = k)
    {k n : ℕ} (hk : 32 ≤ k) (lo : k ^ 3 - 11 ≤ n) (hi : n ≤ k ^ 3) :
    CubePacking.minimumSide (k ^ 3 - 11) = k ∧ CubePacking.minimumSide n = k ∧
      12 ≤ CubePacking.packingDeficiency k :=
  ⟨CubePacking.minimumSide_eleven_deletions half planar hk,
    CubePacking.minimumSide_eleven_deletions_interval half planar hk lo hi,
    CubePacking.twelve_le_packingDeficiency half planar hk⟩

section PeriodicFields

open Finite.Patches

example (bm : BrunnMinkowski) (small : FiniteChecks) (checks : CoarseChecks)
    {k : ℕ} (hk : 6 ≤ k) : (k : ℝ) + 1 / 2 < minimumSide (k ^ 2 + k - 5) :=
  Finite.minimumSide_half_integer (certificates bm small).smallBoards (coarse bm checks) hk

example (bm : BrunnMinkowski) (checks : CoarseChecks) {k l : ℕ} (hk : 12 ≤ k) (hl : 12 ≤ l) :
    packingNumber (k + 1 / 2) (l + 1 / 2) ≤ k * l + (k + l + 1) / 2 - 6 :=
  Finite.rectangle_half_integer (coarse bm checks) hk hl

example (bm : BrunnMinkowski) (checks : FineChecks) {k l : ℕ} (hk : 16 ≤ k) (hl : 16 ≤ l) :
    packingNumber (k + 1 / 2) (l + 1 / 2) ≤ k * l + (k + l) / 2 - 6 :=
  Finite.rectangle_fine (fine bm checks) hk hl

example (bm : BrunnMinkowski) (checks : FineChecks) {k : ℕ} (hk : 16 ≤ k) :
    (k : ℝ) + 1 / 2 + 1 / (84 * (k + 1 / 2 : ℝ)) < minimumSide (k ^ 2 + k - 5) :=
  gain bm checks hk

end PeriodicFields

section GridThreshold

open WastedSpace

example : ∃ c > (0 : ℝ), ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → m ≤ k →
    c * max ((k : ℝ) ^ (-(1 / 2 : ℝ))) ((m : ℝ) ^ (3 / 8 : ℝ) * (k : ℝ) ^ (-(5 / 8 : ℝ))) ≤
      minimumSide (k ^ 2 + m) - k :=
  AboveInt.exists_minimumSide_extra_combined

example : ∃ c > (0 : ℝ), ∀ k : ℕ, 1 ≤ k → ∀ x : ℝ, (k : ℝ) ≤ x →
    x < k + c * (k : ℝ) ^ (-(1 / 2 : ℝ)) →
    ¬ Nonempty (Packing (Fin (k ^ 2 + 1)) x x) ∧ packingNumber x x = k ^ 2 ∧
      minimumWaste x = x ^ 2 - (k : ℝ) ^ 2 :=
  AboveInt.exists_packingNumber_eq_sq_just_above_int

example {k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ k) (hmany : (k : ℝ) ^ (3 / 5 : ℝ) ≤ m) :
    ((k : ℝ) ^ (-(2 / 5) : ℝ) + m / (k : ℝ)) / 6 ≤ minimumSide (k ^ 2 + m) - k :=
  minimumSide_extra_two_fifths_of_many hk hm hmany

example {η c : ℝ} : GridWasteObstruction η c ↔
    ∀ (k n : ℕ) (t : ℝ), k ^ 2 < n → 0 < t → t < η →
      ∀ P : Packing (Fin n) (k + t) (k + t), c ≤ t ^ (3 / 2 : ℝ) * P.waste := Iff.rfl

example {η D : ℝ} (hD : 1 ≤ D) (hη : 0 < η)
    (estimates : ∀ (k n : ℕ) (ε : ℝ), k ^ 2 < n → 0 < ε → ε < η →
      ∀ P : Packing (Fin n) (k + ε) (k + ε), ε ^ (3 / 2 : ℝ) * P.waste < η →
      ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ 1) ∧
        (∀ i, (P.tile i).inclination < 2 * AboveInt.slitThresholdConst * ε → w i = 1) ∧
        let X := cutoffEnergy P w
        let E := P.waste
        let A := P.angularEnergy
        AboveInt.nonSlitWaste P ε ≤ D * ε * X ∧ X ≤ D * (1 + E + ε * E ^ 2) ∧
        X ≤ D * (E + (A - X) + ε ^ 2 * (E + A) ^ 2) ∧ 1 ≤ D * ε ^ 3 * (E + A) ^ 2) :
    ∃ δ > (0 : ℝ), GridWasteObstruction δ δ :=
  gridWasteObstruction_of_cutoff_estimates hD hη estimates

example {η c : ℝ} (hη : 0 < η) (hc : 0 < c) (h : GridWasteObstruction η c) :
    ∃ a > (0 : ℝ), ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → m ≤ k →
      a * ((k : ℝ) ^ (-(2 / 5) : ℝ) + m / (k : ℝ)) ≤ minimumSide (k ^ 2 + m) - k :=
  minimumSide_extra_lower_of_obstruction hη hc h

example {η c : ℝ} (hη : 0 < η) (hc : 0 < c) (h : GridWasteObstruction η c) :
    ∃ a > (0 : ℝ), ∀ (k : ℕ) (t : ℝ), 1 ≤ k → 0 ≤ t → t < a * (k : ℝ) ^ (-(2 / 5) : ℝ) →
      packingNumber (k + t) (k + t) = k ^ 2 ∧ minimumWaste (k + t) = 2 * k * t + t ^ 2 :=
  grid_plateau_of_obstruction hη hc h

example {x₀ B : ℝ} (hB : 0 ≤ B)
    (upper : ∀ x : ℝ, x₀ ≤ x → minimumWaste x ≤ B * x ^ (3 / 5 : ℝ)) :
    ∃ C > (0 : ℝ), ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → m ≤ k →
      minimumSide (k ^ 2 + m) - k ≤ C * ((k : ℝ) ^ (-(2 / 5) : ℝ) + m / (k : ℝ)) :=
  minimumSide_extra_upper_of_waste hB upper

open MeasureTheory in
example {k m : ℕ} {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1 / 200) {p : ℝ → ℝ}
    (hp : Continuous p) (per : Function.Periodic p 1) (hl : ∀ t, 0 ≤ p t) (hu : ∀ t, p t ≤ 1)
    (P : Packing (Fin (k ^ 2 + m)) (k + ε) (k + ε)) :
    (m : ℝ) + AboveInt.nonSlitWaste P ε / 2 ≤
      ∑ i, (1 - ∫ z in (P.tile i).closedTile, gridTest ε p z) :=
  extra_add_half_nonSlitWaste_le_gridTest_deficit he he' hp per hl hu P

example {ε : ℝ} (he : 0 ≤ ε) (hes : ε ≤ 1 / 200)
    {p : ℝ → ℝ} (hp : Continuous p) (per : Function.Periodic p 1)
    (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1)
    (q : UnitSquare) (axis : q.inclination = 0) :
    (∫ z in q.closedTile, gridTest ε p z) = 1 :=
  gridTest_mass_of_zero_inclination he hes hp per h₀ h₁ q axis

example {ε : ℝ} (he : 0 < ε) (hes : ε ≤ 1 / 200)
    {p : ℝ → ℝ} (hp : Continuous p) (per : Function.Periodic p 1)
    (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1)
    (zeroNear : ∀ (j : ℤ) (t : ℝ), |t - j| ≤ 3 / 25 → p t = 0)
    (hmean : 3 / 5 ≤ ∫ t in (0 : ℝ)..1, p t)
    (q : UnitSquare) (small : q.inclination ≤ 1 / 100)
    (near : nearGridLine q) (far : offGridCenter q) :
    17 * ε * (1 / Real.cos q.inclination - 1) ≤
      (1 - ε) ^ 2 * (1 + 200 * ε * retainedMean ε p) *
        ((∫ z in q.closedTile, gridTest ε p z) - 1) :=
  gridTest_secant_margin he hes hp per h₀ h₁ zeroNear hmean q small near far

example {ε : ℝ} (he : 0 < ε) (hes : ε ≤ 1 / 200)
    {p : ℝ → ℝ} (hp : Continuous p) (per : Function.Periodic p 1)
    (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1)
    (zeroNear : ∀ (j : ℤ) (t : ℝ), |t - j| ≤ 3 / 25 → p t = 0)
    (hmean : 3 / 5 ≤ ∫ t in (0 : ℝ)..1, p t)
    (q : UnitSquare) (small : q.inclination ≤ 1 / 100)
    (near : nearGridLine q) (far : offGridCenter q) :
    1 + 4 * ε * q.inclination ^ 2 ≤ ∫ z in q.closedTile, gridTest ε p z :=
  gridTest_explicit_margin he hes hp per h₀ h₁ zeroNear hmean q small near far

open Classical GridTile in
example {k m : ℕ} {ε : ℝ} (he : 0 < ε) (he' : ε ≤ retentionThreshold)
    (P : Packing (Fin (k ^ 2 + m)) (k + ε) (k + ε))
    (small : ∀ i, (P.tile i).inclination ≤ retentionThreshold) :
    let S := ∑ i ∈ exceptionalTiles P retentionThreshold, (P.tile i).inclination ^ 2
    let S' := ∑ i ∈ Finset.univ.filter (fun i => offGridCenter (P.tile i)),
      (P.tile i).inclination ^ 2
    (m : ℝ) + AboveInt.nonSlitWaste P ε / 2 + 4 * ε * S' ≤ 812 * ε * S ∧
      P.angularEnergy ≤ 40 * P.waste + 41 * S :=
  signed_energy_bounds_explicit he he' P small

open GridTile in
example {ε : ℝ} (he : 0 < ε) (he' : ε ≤ retentionThreshold)
    {p : ℝ → ℝ} (hp : Continuous p) (per : Function.Periodic p 1)
    (h₀ : ∀ t, 0 ≤ p t) (h₁ : ∀ t, p t ≤ 1)
    (zeroNear : ∀ (j : ℤ) (t : ℝ), |t - j| ≤ 3 / 25 → p t = 0)
    (hmean : 3 / 5 ≤ ∫ t in (0 : ℝ)..1, p t)
    (q : UnitSquare) (ha : q.inclination ≤ retentionThreshold) (near : nearGridLine q) :
    let mass := ∫ z in q.closedTile, gridTest ε p z
    1 ≤ mass ∧ (offGridCenter q → 1 + ε * q.inclination ^ 2 ≤ mass) :=
  gridTest_signed_margin he he' hp per h₀ h₁ zeroNear hmean q ha near

open Classical GridTile in
example {k m : ℕ} {ε : ℝ} (he : 0 < ε) (he' : ε ≤ retentionThreshold)
    (P : Packing (Fin (k ^ 2 + m)) (k + ε) (k + ε))
    (small : ∀ i, (P.tile i).inclination ≤ retentionThreshold) :
    let S := ∑ i ∈ exceptionalTiles P retentionThreshold, (P.tile i).inclination ^ 2
    let S' := ∑ i ∈ Finset.univ.filter (fun i => offGridCenter (P.tile i)),
      (P.tile i).inclination ^ 2
    (m : ℝ) + AboveInt.nonSlitWaste P ε / 2 + ε * S' ≤ 809 * ε * S ∧
      P.angularEnergy ≤ 40 * P.waste + 41 * S :=
  signed_energy_bounds he he' P small

open MeasureTheory in
example (q : UnitSquare) {p : ℝ → ℝ} (hp : Continuous p) (per : Function.Periodic p 1)
    (hu : ∀ t, p t ≤ 1) (hz : ∀ (j : ℤ) (t : ℝ), |t - j| ≤ 3 / 25 → p t = 0)
    (hμ : 3 / 5 ≤ ∫ t in (0 : ℝ)..1, p t) (ht : q.inclination ≤ 1 / 100)
    (hn : (∃ j : ℤ, |q.center.1 - 1 / 2 - j| ≤ 1 / 10) ∨
      (∃ j : ℤ, |q.center.2 - 1 / 2 - j| ≤ 1 / 10)) :
    q.inclination ^ 2 / 20 ≤ (∫ z in q.closedTile, p z.1 + p z.2) - 2 * ∫ t in (0 : ℝ)..1, p t :=
  GridTile.axial_mass_near_grid_line q hp per hu hz hμ ht hn

example : ∃ C > (0 : ℝ), ∀ {n : ℕ} {s t : ℝ} (P : Packing (Fin n) s s), 0 ≤ s → t ≤ 1 / 100 →
    ((exceptionalTiles P t).card : ℝ) ≤ C * (P.waste + P.angularEnergy) ^ 2 :=
  exists_exceptionalTiles_card_bound

open MeasureTheory in
example : ∃ K₀ η : ℝ, AboveInt.slitThresholdConst ≤ K₀ ∧ 0 < η ∧
    ∀ {K ε : ℝ}, K₀ ≤ K → 0 < ε → ε ≤ η → ∀ {k n : ℕ}
    (P : Packing (Fin n) (k + ε) (k + ε)) {p : ℝ → ℝ}, Continuous p →
    Function.Periodic p 1 → (∀ t, 0 ≤ p t) → (∀ t, p t ≤ 1) →
    (n : ℝ) - (k : ℝ) ^ 2 + AboveInt.nonSlitWaste P ε / 4 ≤
      ∑ i, gridCutoff K ε (P.tile i) * (1 - ∫ z in (P.tile i).closedTile, gridTest ε p z) :=
  exists_gridCutoff_balance

example : ∃ δ > (0 : ℝ), GridWasteObstruction δ δ := exists_gridWasteObstruction

example : ∃ a > (0 : ℝ), ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → m ≤ k →
    a * ((k : ℝ) ^ (-(2 / 5) : ℝ) + m / (k : ℝ)) ≤ minimumSide (k ^ 2 + m) - k :=
  minimumSide_extra_lower

example : ∃ a > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
    a * (k : ℝ) ^ (-(2 / 5) : ℝ) ≤ minimumSide (k ^ 2 + 1) - k :=
  minimumSide_one_more_two_fifths

example : ∃ a > (0 : ℝ), ∀ (k : ℕ) (t : ℝ), 1 ≤ k → 0 ≤ t → t < a * (k : ℝ) ^ (-(2 / 5) : ℝ) →
    packingNumber (k + t) (k + t) = k ^ 2 ∧ minimumWaste (k + t) = 2 * k * t + t ^ 2 :=
  grid_plateau_two_fifths

end GridThreshold

example (k : ℕ) : (packingDeficiency k : ℝ) = (k : ℝ) ^ 2 - strictPackingNumber k :=
  packingDeficiency_real k

example {k : ℕ} (hk : 0 < k) :
    (k : ℝ) ^ 2 - strictPackingNumber k = (cStar k : ℝ) + 1 :=
  sq_sub_strictPackingNumber hk

example : ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    c * (k : ℝ) ^ (3 / 8 : ℝ) ≤ (cStar k : ℝ) :=
  Deficiency.cStar_three_eighths

example {k : ℕ} (hk : 10 ^ 32 ≤ k) :
    (packingDeficiency k : ℝ) ≤ 18000 * (k : ℝ) ^ (3 / 8 : ℝ) :=
  Deficiency.packingDeficiency_three_eighths_upper hk

example :
    (fun k : ℕ => (cStar k : ℝ)) =Θ[atTop] (fun k => (k : ℝ) ^ (3 / 8 : ℝ)) :=
  Deficiency.cStar_three_eighths_theta

section DeficiencyCoefficients

open Deficiency.Coefficients

example {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    packingDeficiency (m + n) ≤ packingDeficiency m + packingDeficiency n + 1 :=
  Deficiency.Coefficients.join hm hn

example (upper : IsBoundedUnder (· ≤ ·) atTop normalized) :
    {b | MapClusterPt b atTop normalized} =
      Set.Icc (liminf normalized atTop) (limsup normalized atTop) := limit_points upper

example : ∀ᶠ k in atTop, normalized k ≤ 18000 :=
  normalized_eventually_le

example :
    {b | MapClusterPt b atTop normalized} =
      Set.Icc (liminf normalized atTop) (limsup normalized atTop) :=
  normalized_deficiency_limit_points

example {n a b : ℕ} {F : ℕ → ℤ} (h : Paths.Certificate n a b F)
    (x : ℕ → ℕ) (m : ℕ) (start : x 0 = 0)
    (inc : ∀ i < m, x i < x (i + 1)) (stop : x m ≤ n) :
    (∑ i ∈ Finset.range m, Paths.gain n b (x i) (x (i + 1))) + 4 * b * x m ≤
      (∑ i ∈ Finset.range m, Paths.price n a (x (i + 1) - x i)) + Paths.price n a (x m) :=
  Paths.closed_path h x m start inc stop

example {L B H Y C c : ℝ} (hl : 0 ≤ L) (hb : 0 ≤ B) (hh : 0 ≤ H)
    (total : L + B + H ≤ 4) (hy : 0 < Y) (scale : Y ^ 3 * C ^ 8 = 1) (hc : 0 < c)
    (wall : Walls L B H Y c) :
    (128 / 15 : ℝ) ^ 3 * (64 / (5 * c)) ^ 2 ≤ C ^ 8 :=
  coefficient hl hb hh total hy scale hc wall

example {M B P : ℕ} {Z : ℝ} (hz : 0 < Z) :
    (∑ i ∈ Finset.range P, (M - Blocks.start M B Z i)) +
      (∑ j ∈ Finset.range M, (P - Blocks.skip P B Z j)) = P * M := Blocks.count hz

example {b x r : ℝ} (hb : 0 < b) (hx : 0 < x) (hr : 0 < r) :
    16 ≤ Blocks.leading b (x ^ 2) r ∧ Blocks.leading 1 1 1 = 16 := Blocks.minimum hb hx hr

example {S F : Type*} [Fintype S] [Fintype F] (slot : S → F × Bool)
    (unique : Function.Injective slot) (p x y : S → ℝ) (h rate : F → ℝ)
    (lengths : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (jumps : ∀ i, 0 ≤ x i ∧ 0 ≤ y i ∧ |x i - y i| ≤ h (slot i).1)
    (pos : ∀ j, 0 ≤ h j) (direct : ∀ j, rate j ≤ 2)
    (ordinary : ∀ i, rate (slot i).1 ≤ 1) :
    (∑ i, (p i * x i + (1 - p i) * y i)) + (∑ j, rate j * h j) ≤
      2 * ((∑ i, (p i ^ 2 * x i + (1 - p i) ^ 2 * y i)) + ∑ j, h j) :=
  Middle.simultaneous slot unique p x y h rate lengths jumps pos direct ordinary

example {p a b L R F ε : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (area : 2 * (p * L + (1 - p) * R) ≤ 2 * F + ε)
    (left : p * |b - a| ≤ 2 * L + ε) (right : (1 - p) * |b - a| ≤ 2 * R + ε)
    (phase : |2 * (L - R) - (a + b)| ≤ ε) :
    |(|a| - |b|)| ≤ 2 * F + 3 * ε := Middle.slab hp hq area left right phase

example {H Y C c : ℝ} (hh : 0 ≤ H) (h4 : H ≤ 4)
    (hy : 0 < Y) (scale : Y ^ 3 * C ^ 8 = 1) (hc : 0 < c)
    (price : c ^ 2 = (19794 / 100000 : ℝ) ^ 2 / 8) (wall : Middle.JointWalls H Y c) :
    (439804651110400000 : ℝ) / 2644666443 ≤ C ^ 8 :=
  Middle.numerical hh h4 hy scale hc price wall

end DeficiencyCoefficients

section EffectiveDeficiency

open Deficiency.Effective

example (s : Finset ℝ) {r R : ℝ} (hr : 0 < r) (le : r ≤ R) :
    r * length s R ≤ R * length s r := radius s hr le

example {d k : ℕ} {k₀ : ℝ} (test : Rates d k₀) (le : k₀ ≤ k)
    {z : PointData} (p : Path d k z) : False := no_path test le p

example (red : Reduction) (test : Rates 9 4030) {k : ℕ} (hk : 4030 ≤ k) :
    minimumSide (k ^ 2 - 9) = k := nine red test hk

example (red : Reduction) (test : Tail.Triangle) {d k : ℕ}
    (hd : 101 ≤ d) (size : 19 ^ 3 * d ^ 8 ≤ (2 * k) ^ 3) :
    minimumSide (k ^ 2 - d) = k := large red test hd size

example (eight : Eight) (red : Reduction) (tests : Checks) {k d : ℕ}
    (hk : 2 ≤ k) (size : 23 ^ 3 * d ^ 8 ≤ (2 * k) ^ 3) :
    minimumSide (k ^ 2 - d) = k := integer eight red tests hk size

example (eight : Eight) (red : Reduction) (tests : Checks) {k : ℕ} (hk : 2 ≤ k) :
    ⌊2 / 5 * (k : ℝ) ^ (3 / 8 : ℝ)⌋₊ ≤ cStar k :=
  (comparison k).trans (lower eight red tests hk)

end EffectiveDeficiency

section DeficiencySteps

open Deficiency.Steps

variable (ct : CornerTest) (bt : ChainTest) {k r : ℕ}

example (hk : 1 ≤ k) :
    envelope k ≤ packingDeficiency k ∧ packingDeficiency k ≤ envelope k+1 :=
  gap ct bt hk

example : packingDeficiency 2 = envelope 2+1 ∧ cStar 2 = cStar 1+2 :=
  sharp ct

example (hk : 1 ≤ k) (hr : 1 ≤ r) : cStar (k+r) ≤ cStar k + envelope (r+1) :=
  steps ct bt hk hr

example (fit : 157 ≤ strictPackingNumber 13) (hk : 1 ≤ k) (hr : 12 ≤ r) :
    cStar (k+r) ≤ cStar k+r := twelve ct bt fit hk hr

example (fit : 308 ≤ strictPackingNumber 18) (hk : 1 ≤ k) (hr : 17 ≤ r) :
    cStar (k+r)+1 ≤ cStar k+r := seventeen ct bt fit hk hr

example (fit : 423 ≤ strictPackingNumber 21) (hk : 1 ≤ k) (hr : 20 ≤ r) :
    cStar (k+r)+2 ≤ cStar k+r := twenty ct bt fit hk hr

example (fit : 308 ≤ strictPackingNumber 18) (hk : 1 ≤ k) :
    ∃ i, k ≤ i ∧ i < k+17 ∧ cStar (i+1) ≤ cStar i := nonincrease ct bt fit hk

example (fit : 308 ≤ strictPackingNumber 18) {i j : ℕ} (hi : 1 ≤ i) (le : i ≤ j)
    (same : packingDeficiency i + j = packingDeficiency j + i) : j ≤ i + 16 :=
  level_span ct bt fit hi le same

end DeficiencySteps

example {k : ℕ} (hk : 2 ≤ k) : minimumSide (k ^ 2 - 1) = k :=
  StripMeasure.minimumSide_sq_sub_one hk

namespace Finite

example (h : BoardCertificate 37 (6 + 1 / 2)) : minimumWaste (6 + 1 / 2) = 25 / 4 :=
  minimumWaste_six_and_half h

example (small : SmallBoards) (field : HalfIntegerField) {k : ℕ} (hk : 6 ≤ k) :
    25 / 4 ≤ minimumWaste (k + 1 / 2) :=
  minimumWaste_half_integer small field hk

example (small : SmallBoards) (field : HalfIntegerField) :
    IsLeast {w : ℝ | ∃ k : ℕ, 6 ≤ k ∧ minimumWaste (k + 1 / 2) = w} (25 / 4) :=
  isLeast_half_integer small field

example (field : HalfIntegerField) {k l : ℕ} (hk : 12 ≤ k) (hl : 12 ≤ l) :
    packingNumber (k + 1 / 2) (l + 1 / 2) ≤ k * l + (k + l + 1) / 2 - 6 :=
  rectangle_half_integer field hk hl

example (field : FineField) {k l : ℕ} (hk : 16 ≤ k) (hl : 16 ≤ l) :
    packingNumber (k + 1 / 2) (l + 1 / 2) ≤ k * l + (k + l) / 2 - 6 :=
  rectangle_fine field hk hl

example (field : WallEnvelope) {k : ℕ} (hk : 16 ≤ k) :
    (k : ℝ) + 1 / 2 + 1 / (84 * (k + 1 / 2 : ℝ)) < minimumSide (k ^ 2 + k - 5) :=
  minimumSide_half_integer_gain field hk

example {L : ℝ} (hL : 16 ≤ L) (hx : FineGrid.WindowBound FineGrid.xWallWeight L)
    (hy : FineGrid.WindowBound FineGrid.yWallWeight L) : WallGains L (FineGrid.density L L) :=
  FineGrid.wallGains_of_window_bounds hL hx hy

example {k : ℕ} (hk : 16 ≤ k) : let L : ℝ := k + 1 / 2
    WallGains L (FineGrid.density L L) := FineGrid.wallGains hk

example {k : ℕ} (hk : 16 ≤ k) (field : let L : ℝ := k + 1 / 2
    LocalField fineProfile L L (FineGrid.density L L)) :
    (k : ℝ) + 1 / 2 + 1 / (84 * (k + 1 / 2 : ℝ)) < minimumSide (k ^ 2 + k - 5) :=
  minimumSide_half_integer_gain_of_fineGrid hk field

example (field : ∀ k : ℕ, 16 ≤ k → let L : ℝ := k + 1 / 2
    LocalField fineProfile L L (FineGrid.density L L)) : WallEnvelope :=
  wallEnvelope_of_fineGrid field

example (field : ∀ k : ℕ, 16 ≤ k → let L : ℝ := k + 1 / 2
      LocalField fineProfile L L (FineGrid.density L L))
    (gains : ∀ k : ℕ, 16 ≤ k → let L : ℝ := k + 1 / 2
      WallGains L (FineGrid.density L L)) : WallEnvelope :=
  wallEnvelope_of_fineGrid field gains

example (h : Certificates) {k : ℕ} (lo : 7 ≤ k) (hi : k ≤ 10) :
    (k : ℝ) + 7 / 16 < minimumSide (k ^ 2 + k - 6) :=
  minimumSide_seven_sixteenths h lo hi

example : (gridEndpoints.filter Endpoint.certified).map Endpoint.count =
    [37, 42, 50, 51, 65, 66, 67, 74, 83, 84, 85, 93] ∧
    (endpoints.filter fun r => !r.certified).length = 32 := by decide

example (h : GridCertificates) (cited : CitedBounds) {x : ℝ} {n : ℕ}
    (lo : 6 ≤ x) (hi : x < 10) (more : ⌊x⌋₊ ^ 2 < n) (fit : minimumSide n ≤ x) :
    5 < x ^ 2 - n :=
  five_lt_of_beats_grid h cited lo hi more fit

example (h : GridCertificates) (cited : CitedBounds) {x : ℝ} (lo : 6 ≤ x) (hi : x < 10)
    (small : minimumWaste x ≤ 5) : packingNumber x x = ⌊x⌋₊ ^ 2 :=
  grid_optimal h cited lo hi small

example (h : GridCertificates) (cited : CitedBounds) {x : ℝ} (lo : 6 ≤ x) (hi : x < 10) :
    minimumWaste x ≤ 5 ↔ x ≤ Real.sqrt ((⌊x⌋₊ : ℝ) ^ 2 + 5) :=
  minimumWaste_le_five_iff h cited lo hi

-- Callers can still pass the complete set of fifteen certificates directly.
example (h : Certificates) (cited : CitedBounds) {x : ℝ} (lo : 6 ≤ x) (hi : x < 10) :
    minimumWaste x ≤ 5 ↔ x ≤ Real.sqrt ((⌊x⌋₊ : ℝ) ^ 2 + 5) :=
  minimumWaste_le_five_iff h cited lo hi

end Finite

example {L : ℝ} (h : Goebel.Selection 2 1 5 0 ⟨3, by decide⟩ L) :
    5 + 5 * (√2 / 2) ≤ L :=
  Goebel.thirteen_tiles h

example {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (lo : (a : ℝ) - 1 < b * (√2 / 2)) (hi : b * (√2 / 2) < (a : ℝ) + 1)
    (exc : a ≠ 1 ∨ b ≠ 2) :
    ∃ i j : ℕ, ∃ r : Fin b, i + j + 1 = a ∧
      ∀ (k : ℕ) (L : ℝ), Goebel.Selection i j b k r L →
        a + (1 : ℝ) + b * (√2 / 2) + k ≤ L :=
  Goebel.staircase_obstruction ha hb lo hi exc

example (n : ℕ) {W H c s : ℝ} (height : n * c + s = H) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, n * c * W - n * (1 + s * c - s ^ 2) ≤
      ∑ i ∈ Finset.range n, ((Goebel.Bands.positions ((i + 1 : ℝ) * c * s)
        (c * W + s * H - 1 - (i + 1 : ℝ) * c * s) t).card : ℝ) :=
  Goebel.Bands.band_count n height

section FourBlocks

open WastedSpace.Staircase

example (a : Fits Set.univ (box (21 + 651401 / 1000000) (11 + 651401 / 1000000)) 237)
    (b : Fits Set.univ (box (12 + 651401 / 1000000) (25 + 651401 / 1000000)) 307) :
    minimumSide 1309 ≤ 36 + 651401 / 1000000 ∧
      36 + 651401 / 1000000 < 19 + 25 / Real.sqrt 2 :=
  Goebel.Composition.improve1309 ⟨a, b⟩

example (blocks : Goebel.Composition.Blocks) {m : ℕ} (hm : 36 ≤ m) :
    minimumSide (m ^ 2 + 13) ≤ m + 651401 / 1000000 :=
  Goebel.Composition.upper blocks hm

end FourBlocks

example {m x d : ℝ} (hm : 100 ≤ m) (hx : 1 / 2 < x) (hx' : x < 1)
    (hd : d < (2 * x - 1) * m + 1 / 2) :
    ∃ y c s : ℝ, 1 / 2 < y ∧ y < x ∧ 0 < c ∧ 0 < s ∧ s < 1 / 3 ∧
      c ^ 2 + s ^ 2 = 1 ∧ 15 * c + s = 14 + y ∧ d < Goebel.Bands.excess m y c s :=
  Goebel.Bands.improve hm hx hx' hd

example {m : ℝ} (hm : 100 ≤ m) :
    ∃ c s : ℝ, 0 < c ∧ 0 < s ∧ s < 289 / 1000 ∧ c ^ 2 + s ^ 2 = 1 ∧
      15 * c + s = 14 + 13 / 20 ∧
      (Real.sqrt 2 - 1) * m + 2 - 2 * Real.sqrt 2 < Goebel.Bands.excess m (13 / 20) c s :=
  Goebel.Bands.standard hm

section SideBounds

open WastedSpace.Staircase WastedSpace.CompressionAngles

example {L c s : ℝ} {a q : ℕ} (hc : 0 < c) (hs : 0 < s) (unit : c ^ 2 + s ^ 2 = 1)
    (height : q * c + s = L - a) (wide : c + q * s ≤ a) :
    Fits {0, Real.arccos c} (box L L) ((L - s) ^ 2 - q * (2 + s * c - 2 * s ^ 2)) :=
  Goebel.Bands.square hc hs unit height wide

example {n : ℕ} (hn : 0 < n) :
    let L := Real.sqrt n + 3 / (2 * Real.sqrt n) ^ (1 / 3 : ℝ)
    ∃ β : ℝ, Fits {0, β} (box L L) n :=
  Goebel.two_fits hn

example {n : ℕ} (hn : 0 < n) :
    minimumSide n ≤ side 2 n ∧ side 2 n ≤ Real.sqrt n + 3 / (2 * Real.sqrt n) ^ (1 / 3 : ℝ) :=
  ⟨WastedSpace.NonintegerOptima.minimum_le (by decide) n, Goebel.side_two hn⟩

example {k : ℕ} (hk : 0 < k) (j : ℕ) :
    side 2 (k ^ 2 + j) ≤ k + j / (2 * (k : ℝ)) + 3 / (2 * (k : ℝ)) ^ (1 / 3 : ℝ) :=
  Goebel.above_grid hk j

example {β : ℝ} (base : Fits {0, β} (box 42.488224 42.488224) 1765)
    {k : ℕ} (hk : 42 ≤ k) :
    Fits {0, β} (box (k + 0.488224) (k + 0.488224)) ((k : ℝ) ^ 2 + 1) ∧
      side 2 (k ^ 2 + 1) ≤ k + 0.488224 ∧ (k : ℝ) + 0.488224 < k + 1 / 2 :=
  Goebel.one_extra_from_42 base hk

example {n : ℕ} (hn : 10000 ≤ n) : side 2 n < Real.sqrt n + 1 / 2 :=
  Goebel.side_half hn

example {n : ℕ} (hn : 0 < n) :
    side 3 n ≤ Real.sqrt n + 1000 / (n : ℝ) ^ (1 / 5 : ℝ) :=
  Goebel.side_three hn

example : ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, let n : ℕ := k ^ 2 + 1
    c / (n : ℝ) ^ (1 / 6 : ℝ) ≤ side 2 n - Real.sqrt n ∧
    c / (n : ℝ) ^ (1 / 5 : ℝ) ≤ minimumSide n - Real.sqrt n :=
  Goebel.sharp

end SideBounds

section GridGaps

open Real WastedSpace WastedSpace.CompressionAngles WastedSpace.Staircase WastedSpace.GridCutoffs

example :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      let w := min (k * r) ((k : ℝ) ^ (3 / 5 : ℝ))
      c * w ≤ minimumWaste (k + r) ∧ minimumWaste (k + r) ≤ orientationWaste 3 (k + r) ∧
        orientationWaste 3 (k + r) ≤ 3600 * w :=
  above_grid_waste

example {η : ℝ} (he : 0 < η) (he' : η < 2) :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ (2 - η) * k →
      let n := k ^ 2 + m
      let y := (k : ℝ) + m / (2 * (k : ℝ))
      √n ≤ y ∧
      c / (k : ℝ) ^ (2 / 5 : ℝ) ≤ minimumSide n - y ∧ minimumSide n ≤ side 3 n ∧
      side 3 n - √n ≤ 1000 / (k : ℝ) ^ (2 / 5 : ℝ) ∧
      c / (k : ℝ) ^ (1 / 3 : ℝ) ≤ side 2 n - y ∧
      side 2 n - √n ≤ 3 / (k : ℝ) ^ (1 / 3 : ℝ) :=
  uniform_gap he he'

example {α Δ : ℝ} (ha : 0 < α) (hd : 0 < Δ) (room : α / 2 + Δ < 1) :
    let t₀ := 3 / Δ
    let t := t₀ + α / (3 * (t₀ + 1) ^ 2)
    let h := α / 2 + 3 / t
    let q := (⌈t ^ 2 / 2⌉₊ : ℝ)
    let H := q - 1 + h
    let B := q ^ 2 + 1 - H ^ 2
    let c := (q * H - √B) / (q ^ 2 + 1)
    let s := (H + q * √B) / (q ^ 2 + 1)
    0 < h ∧ h < α / 2 + Δ ∧ 0 < c ∧ 0 < s ∧ c ^ 2 + s ^ 2 = 1 ∧
      ∀ k : ℕ, ⌈27 / (2 * Δ ^ 3)⌉₊ ≤ k →
        Fits {0, arccos c} (box (k + h) (k + h)) (↑(k ^ 2 + ⌊α * k⌋₊ : ℕ) : ℝ) :=
  Goebel.Bands.fixed_tilt ha hd room

example {α : ℝ} (ha : 0 < α) (ha' : α < 2) :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ Δ : ℝ, 0 < Δ → Δ < δ → ∀ K : ℕ,
      (belowFrom minimumSide α Δ K → c ≤ Δ * (K : ℝ) ^ (2 / 5 : ℝ)) ∧
      (1000 < Δ * (K : ℝ) ^ (2 / 5 : ℝ) → belowFrom (side 3) α Δ K) ∧
      (belowFrom (side 2) α Δ K → c ≤ Δ * (K : ℝ) ^ (1 / 3 : ℝ)) ∧
      (commonFrom α Δ K → belowFrom (side 2) α Δ K) ∧
      (⌈27 / (2 * Δ ^ 3)⌉₊ ≤ K → commonFrom α Δ K) :=
  cutoff_bounds ha ha'

end GridGaps

section TiltedRowBounds

open Real TiltedRows WastedSpace WastedSpace.CompressionAngles WastedSpace.Staircase

example {θ h : ℝ} {a d b T L : ℕ} (hp : 0 ≤ h) (hh : h ≤ 1)
    (ht : 1 ≤ T) (hd : 1 ≤ d) (cost : a * T + 2 * (b + 1) * d ≤ 2 * T * d)
    (bases : ∀ k, L ≤ k → k < L + T → Pair θ h b T k (↑(a * k / d : ℕ) : ℝ))
    {k : ℕ} (hk : L ≤ k) :
    Fits {0, θ} (box (k + h) (k + h)) (↑(k ^ 2 + a * k / d : ℕ) : ℝ) :=
  TiltedRows.family hp hh ht hd cost bases hk

example (bases : ∀ k, 47 ≤ k → k < 63 →
    Pair (arccos (3 / √10)) (43 / √10 - 13) 13 16 k (↑(k / 4 : ℕ) : ℝ))
    {k : ℕ} (hk : 47 ≤ k) :
    side 2 (k ^ 2 + k / 4) ≤ k + (43 / √10 - 13) ∧ 43 / √10 - 13 < (0.598 : ℝ) :=
  TiltedRows.quarter bases hk

example (bases : ∀ k, 165 ≤ k → k < 207 →
    Pair (arccos (5 / √26)) ((121 * √26 - 614) / 5) 30 42 k (↑(k / 2 : ℕ) : ℝ))
    {k : ℕ} (hk : 165 ≤ k) :
    let h := (121 * √26 - 614) / 5
    side 2 (k ^ 2 + k / 2) ≤ k + h ∧ h < (0.597 : ℝ) :=
  TiltedRows.half bases hk

example (check : WidthCheck) {k : ℕ} (hk : 47 ≤ k)
    {x : ℝ} (xp : 0 < x) (cube : x ^ 3 = 5 * k) :
    ∃ θ h e : ℝ, 0 < h ∧ h < 3 / 5 ∧ 6 * k / 5 - 6 * x ^ 2 / 5 - 2 * x + 5 / 2 < e ∧
      Fits {0, θ} (box (k + h) (k + h)) ((k : ℝ) ^ 2 + e) :=
  TiltedRows.closed_bound check hk xp cube

example (check : WidthCheck) (small : SmallBoards) {k : ℕ} (hk : 1 ≤ k) :
    orientationWaste 2 (k + 3 / 5) < 4 * (k : ℝ) ^ (2 / 3 : ℝ) :=
  TiltedRows.waste check small hk

end TiltedRowBounds

section GoebelCutoffs

open Real Goebel WastedSpace.CompressionAngles WastedSpace.Staircase

example {L : ℝ} {n : ℕ} (h : Goebel.Family L n) : Irrational L := h.irrational

example {L : ℝ} {n : ℕ} (h : Goebel.Family L n) (large : 100 ≤ L) :
    ∃ T β : ℝ, 0 ≤ T ∧ T < L ∧ Fits {0, β} (box T T) n :=
  h.replacement large

example {L : ℝ} {n : ℕ} (h : Goebel.Family L n) (large : 100 ≤ L) : side 2 n < L :=
  h.improve large

example {k m : ℕ} (hk : 2 ≤ k) (km : k ≤ m) :
    Goebel.Family (m + √2 / 2) (stripCount k + (m ^ 2 - k ^ 2)) ∧
      stripCount k + (m ^ 2 - k ^ 2) ≤ stripCount m :=
  ⟨standard_layers hk km, stripCount_extension hk km⟩

example : stripCount 24 = 586 ∧ stripCount 32 = 1037 ∧ stripCount 36 = 1311 :=
  stripCount_thresholds

example {m : ℕ} (hm : 100 ≤ m) : side 2 (stripCount m) ≤ m + 13 / 20 :=
  standard_large hm

example (free : ∀ m : ℕ, 25 ≤ m → m < 33 →
    ∃ T < (m : ℝ) + √2 / 2, T ∈ feasibleSides (stripCount m))
    (three : ∀ m : ℕ, 33 ≤ m → m < 37 →
      (m : ℝ) + 702259 / 1000000 ∈ sides 3 (stripCount m))
    (two : ∀ m : ℕ, 37 ≤ m → m < 100 →
      (m : ℝ) + (if 61 ≤ m then 13 / 20 else if 52 ≤ m then 2 / 3 else 702259 / 1000000)
        ∈ sides 2 (stripCount m)) : StripChecks :=
  ⟨free, three, two⟩

example (checks : StripChecks) {m : ℕ} :
    (33 ≤ m → side 3 (stripCount m) ≤ m + 702259 / 1000000) ∧
    (37 ≤ m → side 2 (stripCount m) ≤ m + 702259 / 1000000) ∧
    (52 ≤ m → side 2 (stripCount m) ≤ m + 2 / 3) ∧
    (61 ≤ m → side 2 (stripCount m) ≤ m + 13 / 20) :=
  checks.bounds le_rfl

example (checks : StripChecks) {k m : ℕ} (hk : 2 ≤ k) (km : k ≤ m) :
    let n := stripCount k + (m ^ 2 - k ^ 2)
    (586 < n → minimumSide n < m + √2 / 2) ∧
    (1037 < n → side 3 n < m + √2 / 2) ∧
    (1311 < n → side 2 n < m + √2 / 2) :=
  checks.extensions hk km

example (strips : StripChecks)
    (stairs : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → b < 100 →
      (a = ⌊(b : ℝ) / √2⌋₊ ∨ a = ⌊(b : ℝ) / √2⌋₊ + 1) →
      SmallCases (a + 1 + b / √2) (2 * a * (a + 1) + b ^ 2))
    (longer : ∀ k : ℕ, 2 ≤ k → k < 100 →
      SmallCases (2 + (stripFloor k + 2) / √2) (stripCount k + 1)) : CutoffChecks :=
  ⟨strips, stairs, longer⟩

example {L : ℝ} {n : ℕ} (h : Goebel.Family L n) (checks : CutoffChecks) :
    (688 < n → minimumSide n < L) ∧ (1309 < n → side 3 n < L) ∧
    (1311 < n → side 2 n < L) :=
  h.cutoffs checks

end GoebelCutoffs

section NarrowStrip

open Narrow Real

variable {k : ℕ} {W H : ℝ}

example (hk : 1 ≤ k) (lo : 1 ≤ W) (hi : W ≤ 2) (test : Admissible k W H) :
    Nonempty (Packing (Fin (k + 2)) W H) := upper hk lo hi test

example (h : LocalBounds) (lo : 1 ≤ W) (hi : W < 2) :
    Nonempty (Packing (Fin (k + 2)) W H) ↔ Admissible k W H :=
  fits_iff h lo hi

example (h : LocalBounds) (odd : Odd k) (lo : 1 ≤ W) (hi : W < 2) :
    Nonempty (Packing (Fin (k + 2)) W H) ↔
      min ((k : ℝ) + 2) (4 - W + k * (2 * √2 - W)) ≤ H :=
  odd_iff h odd lo hi

example (h : LocalBounds) (even : Even k) (lo : 1 ≤ W) (hi : W < 2) :
    Nonempty (Packing (Fin (k + 2)) W H) ↔
      (k : ℝ) + 2 ≤ H ∨ ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ height k W x ≤ H :=
  even_iff h even lo hi

example (h : LocalBounds) (lo : 1 ≤ W) (hi : W < 2) :
    (∃ H : ℝ, H < (k : ℝ) + 2 ∧ Nonempty (Packing (Fin (k + 2)) W H)) ↔
      ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ (Odd k → x = 1) ∧ criticalWidth k x < W :=
  strict_iff h lo hi

example (h : LocalBounds) (odd : Odd k) (lo : 1 ≤ W) (hi : W < 2) :
    (∃ H : ℝ, H < (k : ℝ) + 2 ∧ Nonempty (Packing (Fin (k + 2)) W H)) ↔
      threshold k < W := odd_threshold h odd lo hi

example (h : LocalBounds) (L : ℝ) :
    (∃ W H : ℝ, 1 ≤ W ∧ W < 2 ∧ H < L ∧ Nonempty (Packing (Fin (k + 2)) W H)) ↔
      2 + k * (2 * √2 - 2) < L := open_two h L

example (hk : 1 ≤ k) (hi : W < 2) :
    ∃! x : ℝ, x ∈ Set.Ioo 0 1 ∧ IsMinOn (height k W) (Set.Ioc 0 1) x :=
  minimizing_slope hk hi

example (h : LocalBounds) (hk : 1 ≤ k) (even : Even k) (lo : 1 ≤ W) (hi : W < 2) :
    ∃! x : ℝ, x ∈ Set.Ioo 0 1 ∧ IsMinOn (height k W) (Set.Ioc 0 1) x ∧
      ∀ H : ℝ, Nonempty (Packing (Fin (k + 2)) W H) ↔
        min ((k : ℝ) + 2) (height k W x) ≤ H := even_minimum h hk even lo hi

example (h : LocalBounds) {L : ℕ} (hL : 3 ≤ L) :
    (∃ W H : ℝ, 1 ≤ W ∧ W < 2 ∧ H < L ∧ Nonempty (Packing (Fin (k + 2)) W H)) ↔
      k + 2 ≤ 2 + ⌊((L : ℝ) - 2) * (1 + √2) / 2⌋₊ := open_capacity h hL

end NarrowStrip

section GoebelRing

open Goebel.Ring

example {a b : ℕ} (ha : 1 ≤ a) (hb : 4 ≤ b) (bal : |(a : ℝ) - b * ρ| < 1) :
    board a b < a + 1 + b * ρ ∧
    (∃ P : Packing (Goebel.Ring.Index a b) (board a b) (board a b),
      P.tile = placement (board a b)) ∧
    Fintype.card (Goebel.Ring.Index a b) + 4 * b = original a b + 4 * a :=
  smaller ha hb bal

example {a i j : ℕ} (eq : i + j + 2 = a) :
    ∃ p : Goebel.Ring.Corner a, address p = (i, j) := front eq

example : Fintype.card (Goebel.Ring.Index 13 18) = 668 ∧ board 13 18 = 15 + 8 * √2 ∧
    board 13 18 < 14 + 9 * √2 := example668

example :
    ∃ (P : Packing (Fin 668) (15 + 8 * √2) (15 + 8 * √2)) (e : Fin 668 ≃ Goebel.Ring.Index 13 18),
      P.tile = placement (15 + 8 * √2) ∘ e := packing668

example {X c s : ℝ} (hx : X < 1 - ρ / 2) (hs : 0 < s)
    (sc : s ≤ c) (unit : c ^ 2 + s ^ 2 = 1) (free : MarkFree X c s) :
    X < 1 - (c + s) / 2 + ρ * s * c := short_slice hx hs sc unit free

example {q r : UnitSquare} (h : Exceptional q) (k : Exceptional r) :
    ¬ Disjoint q.closedTile r.closedTile := corner_unique h k

variable {ι : Type*} [Fintype ι] {tile : ι → UnitSquare} {a b n r p t : ℕ}

example (ha : 1 ≤ a) (hb : 4 ≤ b) (cover : Goebel.Ring.Cover tile (marks a b))
    (area : n ≤ enclosed a b + Fintype.card ι) :
    n + 4 * b ≤ original a b + 4 * a + correction a b := loss ha hb cover area

example (ha : 1 ≤ a) (hb : 9 ≤ b) (bal : |(a : ℝ) - b * ρ| < 1)
    (cover : Goebel.Ring.Cover tile (marks a b)) (area : n ≤ enclosed a b + Fintype.card ι) :
    n + 4 ≤ original a b := cutoff ha hb bal cover area

example (cover : Goebel.Ring.Cover tile (marks 13 18)) (area : n ≤ 568 + Fintype.card ι) :
    Fintype.card ι ≤ 104 ∧ n ≤ 672 := at688 cover area

example (ha : 1 ≤ a) (hb : 4 ≤ b) (cover : Goebel.Ring.Cover tile (marks a b))
    (outside : (original a b : ℝ) ≤ (enclosed a b : ℝ) + Fintype.card ι + budget r p t) :
    4 * (b : ℝ) - 4 * a - correction a b ≤ budget r p t :=
  vacancies ha hb cover outside

example (bal : |(a : ℝ) - b * ρ| < 1) (hp : p ≤ 4)
    (h : 4 * (b : ℝ) - 4 * a - correction a b ≤ budget r p t) :
    (4 - 2 * √2) * b ≤ (2 * √2 + 3 * Real.pi / 2 - 2) * (r + p + t : ℝ) + 24 :=
  linear_vacancies bal hp h

example (h : 16 ≤ budget r p t) : 3 ≤ r + p + t ∧ (p = 0 → 4 ≤ r + t ∨ r = 0) :=
  vacancies688 h

example (cover : Goebel.Ring.Cover tile (marks 13 18))
    (outside : (688 : ℝ) ≤ 568 + Fintype.card ι + budget r p t) :
    16 ≤ budget r p t ∧ 3 ≤ r + p + t ∧ (p = 0 → 4 ≤ r + t ∨ r = 0) :=
  change688 cover outside

end GoebelRing

example {L : ℝ} {n : ℕ} (h : Goebel.Family L n) (many : ⌊L⌋₊ ^ 2 < n) :
    L - 3 / 4 < L ^ 2 - n :=
  h.waste many

example {L : ℝ} {n : ℕ} (h : Goebel.Family L n) (many : ⌊L⌋₊ ^ 2 < n)
    (hL : 2000 ^ 5 + 1 ≤ L) :
    1 / 2 - 1000 * L ^ (-(2 / 5) : ℝ) ≤ L - minimumSide n :=
  h.saving many hL

example {a b : ℕ} {L : ℝ} (h : |(a : ℝ) - b / Real.sqrt 2| < 1)
    (side : L = a + 1 + b / Real.sqrt 2) (hL : 2000 ^ 5 + 1 ≤ L) :
    let n := 2 * a * (a + 1) + b ^ 2
    1 / 2 - 1000 * L ^ (-(2 / 5) : ℝ) ≤ L - minimumSide n ∧
      L - minimumSide n ≤ 1 / 2 + 1 / L :=
  Goebel.staircase_saving h side hL

example {a b : ℕ → ℕ} {L : ℕ → ℝ}
    (h : ∀ i, |(a i : ℝ) - b i / Real.sqrt 2| < 1)
    (side : ∀ i, L i = a i + 1 + b i / Real.sqrt 2) (grow : Tendsto L atTop atTop) :
    Tendsto (fun i => L i - minimumSide (2 * a i * (a i + 1) + b i ^ 2)) atTop (nhds (1 / 2)) :=
  Goebel.staircase_limit h side grow

example {L x E Y V Vₛ K : ℝ} (hL : 32 ≤ L) (hx : 1 / 33 < x)
    (hE : 0 ≤ E) (hY : 0 ≤ Y) (hK : 0 ≤ K)
    (lower : 4 * (x * L - E) ≤ x * V) (upper : V ≤ Vₛ + 10 * E)
    (pairs : Vₛ ≤ 2 / 5 * K) (patch : 96 / 1000 * K ≤ 4 * E)
    (slits : (96 / 1000 - 142 / 100 * x) * K ≤ 4 * Y)
    (runs : x * (1 - x) * (2 * L - x) ≤ E - Y + x * V / 2) :
    L / 20 < E :=
  Diamonds.waste hL hx hE hY hK lower upper pairs patch slits runs

example {L x N : ℝ} (hL : 10 ^ 6 ≤ L) (hx : 1 / 33 < x) (hx' : x < 1)
    (hN : L / 20 < L ^ 2 - N) :
    let W := L - 1 / 2000
    let a := L - x - 7999
    ∃ c s : ℝ, 0 < c ∧ 0 < s ∧ s < 16 / 1000 ∧ c ^ 2 + s ^ 2 = 1 ∧
      8000 * c + s = W - a ∧ N < W ^ 2 - (s * (W + a) + 16000 * (1 + s * c - s ^ 2)) :=
  Diamonds.comparison hL hx hx' hN

example {m n : ℕ} {L x : ℝ} (eq : L = m + x) (hL : 10 ^ 6 ≤ L)
    (hx : 1 / 33 < x) (hx' : x < 1) (hN : L / 20 < L ^ 2 - n) :
    WastedSpace.CompressionAngles.side 2 n ≤ L - 1 / 2000 :=
  Diamonds.replacement eq hL hx hx' hN

example {m j : ℕ} (hm : 10 ^ 6 ≤ m) (hj : 1 ≤ j) (few : 100 * j ≤ m) :
    (m : ℝ) < minimumSide (m ^ 2 + j) ∧
      WastedSpace.CompressionAngles.side 2 (m ^ 2 + j) < m + 1 / 33 :=
  Diamonds.near_grid hm hj few

namespace Goebel
open Real Set Finset

variable {i j b k : ℕ} {r : Fin b} {L : ℝ}

example (C : Selection i j b k r L)
    (h : |level r - (i - (j : ℝ)) * (√2 / 2)| ≤ 0.293)
    (eq : L = i + (j : ℝ) + 2 + k + b * (√2 / 2)) (t : Fin b) :
    (C.tiles t).angle = π / 4 ∧
    ((C.tiles t).center.1 - C.corner.1 + ((C.tiles t).center.2 - C.corner.2)
      - (i + (j : ℝ) + 2)) * (√2 / 2) = t.val + 1 / 2 :=
  C.central_fixed h eq t

example (C : Selection i j b k r L)
    (h : |level r - (i - (j : ℝ)) * (√2 / 2)| ≤ 0.293)
    (eq : L = i + (j : ℝ) + 2 + k + b * (√2 / 2)) :
    (C.sw.row.Fixed ∧ C.sw.column.Fixed) ∧ (C.ne.row.Fixed ∧ C.ne.column.Fixed) :=
  C.arms_fixed h eq

example (a : ℕ) :
    4 * ∑ i ∈ range a, (a - i) = 2 * a * (a + 1) :=
  stairs a

example (n k : ℕ) :
    n ^ 2 + ∑ i ∈ range k, ((n + i + 1) + (n + i)) = (n+k) ^ 2 :=
  layers n k

example (k : ℕ) :
    65 + ∑ i ∈ range k, ((8 + i + 1) + (8 + i)) = (8+k) ^ 2 + 1 :=
  layers_65 k

example (a b : ℝ) :
    Continuous eightSide ∧ Continuous (movingTile a b) :=
  continuous_motion a b

example :
    eightSide 0 = 2 + √2 ∧ eightSide (π / 4) = 3 ∧
    StrictAntiOn eightSide (Icc 0 (π / 4)) ∧
    ∀ t ∈ Icc (0 : ℝ) (π / 4), 0 ≤ sin t ∧ sin t ≤ cos t ∧ sin t ^ 2 + cos t ^ 2 = 1 :=
  improvement

end Goebel

namespace StripMeasure.Contact
open MeasureTheory

example {a b ε : ℝ} (ha : 3 < a) (hb : 2 < b) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 50 ∧ t < 10 * (a - 3) ∧ t < b - 2 ∧ t < ε :=
  small_parameter ha hb he

example {t : ℝ} (ht : 0 < t) :
    (∫ h in 0..t, width t h) = t * (1 + t ^ 2) / 2 :=
  cap ht

example {t A X Y : ℝ} (ht : 0 < t) (h : t ≤ 1 / 50)
    (area : A ≤ ∫ z in 0..t, width t z) (hor : X ≤ 1 + t ^ 2) (vert : Y ≤ t) :
    1 < score (∫ z in 0..t, width t z) (1 + t ^ 2) t true ∧
    score A X Y false ≤ 242551 / 250000 ∧ score A X Y false < 1 :=
  scores ht h area hor vert

end StripMeasure.Contact

namespace WastedSpace.Slicing
open Real

variable {n : ℕ} {L : ℝ}

example (checks : Checks) (hl : 0 ≤ L) (P : Packing (Fin n) L L) :
    √P.angularEnergy ≤ 17 * P.waste :=
  angular checks hl P

example (checks : Checks) (hl : 0 ≤ L) (P : Packing (Fin n) L L) :
    √P.angularEnergy ≤ 20 * P.waste ∧
    L * integerDistance L ≤ P.waste + 400 / √3 * P.waste ^ 2 :=
  appendix checks hl P

example (checks : Checks) {k : ℕ} (hk : 12750 ≤ k)
    (P : Packing (Fin n) (k + 1 / 2 : ℝ) (k + 1 / 2 : ℝ)) : 25 / 4 ≤ P.waste :=
  large_half checks hk P

end WastedSpace.Slicing

namespace CubePacking

example (cover : Dichotomy.Covered) {k : ℕ} (hk : 2 ≤ k) :
    (2 * SquarePacking.cStar k + 3) / 3 ≤ cStar k :=
  cStar_transfer cover hk

example (cover : Dichotomy.Covered) {x : ℝ} (hx : 1 ≤ x) :
    SquarePacking.minimumWaste x / 3 ≤ HypercubePacking.minimumWaste 3 x :=
  minimumWaste_three_transfer cover hx

example (cover : SixFace.Replay .halfStrip) {k : ℕ} (hk : 2 ≤ k) :
    (75 * SquarePacking.cStar k + 44) / 62 ≤ cStar k :=
  cStar_transfer_halfStrip cover hk

example (cover : SixFace.Replay .onePlane) {k : ℕ} (hk : 2 ≤ k) :
    19500 * (SquarePacking.cStar k + 1) < 14000 * (cStar k + 1) + 34391 :=
  cStar_transfer_onePlane cover hk

example (cover : SixFace.Replay .halfStrip) {k j : ℕ} (hk : 2 ≤ k) (hj : 2 ≤ j) (hjk : j ≤ k ^ 2)
    (hp : SquarePacking.minimumSide (k ^ 2 - j) = k) : minimumSide (k ^ 3 - (j + 1)) = k :=
  minimumSide_cube_sub_succ_of_planar cover hk hj hjk hp

example (half : SixFace.Replay .halfStrip) {k j d n : ℕ} (hk : 2 ≤ k) (hj : j ≤ k ^ 2)
    (hp : SquarePacking.minimumSide (k ^ 2 - j) = k) (bound : 62 * d ≤ 75 * j + 44)
    (lo : k ^ 3 - d ≤ n) (hi : n ≤ k ^ 3) : minimumSide n = k :=
  minimumSide_interval_of_le_cStar (by omega) (le_cStar_of_planar half hk hj hp bound) lo hi

example (half : SixFace.Replay .halfStrip) {k : ℕ} (hk : 3 ≤ k)
    (hp : SquarePacking.minimumSide (k ^ 2 - 8) = k) :
    10 ≤ cStar k ∧ minimumSide (k ^ 3 - 10) = k :=
  ⟨ten_le_cStar_of_planar_eight half hk hp, minimumSide_cube_sub_ten_of_planar half hk hp⟩

example {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 8) : minimumSide n = 2 :=
  minimumSide_eq_two_of_le_eight lo hi

example : strictPackingNumber 2 = 1 ∧ cStar 2 = 6 :=
  ⟨strictPackingNumber_two_eq_one, cStar_two_eq_six⟩

example {n : ℕ} (lo : 9 ≤ n) (hi : n ≤ 10) : minimumSide n = 2 + 1 / Real.sqrt 2 :=
  minimumSide_nine_ten lo hi

example {m : ℕ} (hm : 1 ≤ m) : 2 + ((m : ℝ) - 1) / Real.sqrt 2 ≤ minimumSide (m ^ 3 + 1) :=
  minimumSide_grid_succ_lower hm

example : 2.708 ≤ minimumSide 12 ∧ 2 + Real.sqrt 2 ≤ minimumSide 28 ∧
    2 + 3 / Real.sqrt 2 ≤ minimumSide 65 :=
  ⟨minimumSide_twelve_lower, minimumSide_twenty_eight_lower, minimumSide_sixty_five_lower⟩

example : minimumSide 22 = 3 := minimumSide_twenty_two
section
open Seventeen
variable [Orientation.Cover]

example : minimumSide 19 = 3 := minimumSide_nineteen

example {n : ℕ} (lo : 19 ≤ n) (hi : n ≤ 27) : minimumSide n = 3 :=
  minimumSide_eq_three_of_nineteen_le lo hi

-- The animation uses a second cover, with the centre included.
example : minimumSide 19 = 3 :=
  Nineteen.minimumSide_eq_three_of_mark_cover Nineteen.mark_cover (by decide) (by decide)

variable [EdgeSegments.Cover] [FaceTest.Cover] [Patch.Oblique.Certificate]
  [Patch.Triangle.Cover] [Transverse.Cover]

example : Seventeen.MotionTest → Seventeen.FiveGeometry → minimumSide 17 = 3 :=
  minimumSide_seventeen_of_geometry

example {n : ℕ} (lo : 17 ≤ n) (hi : n ≤ 27)
    (motion : Seventeen.MotionTest) (five : Seventeen.FiveGeometry) : minimumSide n = 3 :=
  minimumSide_eq_three_of_seventeen_le_of_geometry motion five lo hi

-- The coordinates and the four groups of geometric inputs used for external checks.
example : Seventeen.Normalized.Motion → Seventeen.Normalized.Cross →
    Seventeen.RoleGeometry → Seventeen.Propagation → minimumSide 17 = 3 :=
  minimumSide_seventeen_of_normalized

example : PathChecks Near → PathChecks (fun R => ¬Near R) → AssignmentChecks →
    Propagation → minimumSide 17 = 3 := minimumSide_seventeen_of_checks

example : Sixteen.OwnershipChecks → PathChecks Near → PathChecks (fun R => ¬Near R) →
    AssignmentChecks → Sixteen.OwnerReduction := Sixteen.OwnershipChecks.reduction

section
open Sixteen
variable (flat : PathChecks Near) (tilted : PathChecks (fun R => ¬Near R))
  (a : AssignmentChecks) (owners : OwnershipChecks) (board : BoardChecks) (rows : RowChecks)

example : FaceTests ∧ AssignmentRules := board.reduction owners flat tilted a
example : LocalTests := rows.localTests
example : minimumSide 16 = 3 := minimumSide_sixteen_of_checks flat tilted a owners board rows
example {n : ℕ} (lo : 16 ≤ n) (hi : n ≤ 27) : minimumSide n = 3 :=
  minimumSide_eq_three_of_sixteen_le_of_checks flat tilted a owners board rows lo hi
example : 11 ≤ cStar 3 := eleven_le_cStar_three_of_checks flat tilted a owners board rows
end

example {q : Sixteen.Tiles} (P : Sixteen.Position q) (h : (Sixteen.misses q).card = 6)
    (motion : MotionTest) : ∃ (S : Sixteen.SixMiss q) (D : S.Directions), D.NoFull := by
  obtain ⟨S⟩ := P.six h
  obtain ⟨D⟩ := S.directions P
  exact ⟨S, D, D.no_full P motion⟩

end

section
open Sixteen
variable (owners : OwnerReduction) (faces : FaceTests) (roles : AssignmentRules)
  (tests : LocalTests)

example : minimumSide 16 = 3 := minimumSide_sixteen_of_geometry owners faces roles tests

example {n : ℕ} (lo : 16 ≤ n) (hi : n ≤ 27) : minimumSide n = 3 :=
  minimumSide_eq_three_of_sixteen_le_of_geometry owners faces roles tests lo hi

example : 11 ≤ cStar 3 := eleven_le_cStar_three_of_geometry owners faces roles tests
end

section
open SquareSections

example (h : LocalChecks) : OneCubeBound := h.oneCube

example (h : LocalChecks) {L : ℝ} (P : Packing (Fin 114) L) (hx : 0 ≤ L) (h5 : L < 5) :
    ∃ z, 20 ≤ (P.squareTiles z).card ∧ Regular P z := twenty_on_one_plane h.oneCube P hx h5

example (h : LocalChecks) : minimumSide 117 = 5 :=
  side_five_from_117 h.oneCube le_rfl (by decide)

example (h : LocalChecks) (planar : SquarePacking.minimumSide 21 = 5) :
    4.98595 < minimumSide 114 ∧ minimumSide 115 = 5 ∧ minimumSide 116 = 5 :=
  ⟨(lower_114 h.oneCube planar).1.trans_le (lower_114 h.oneCube planar).2,
    side_five_from_115 h.oneCube planar le_rfl (by decide),
    side_five_from_115 h.oneCube planar (by decide) (by decide)⟩

example (h : LocalChecks) (candidate : SquarePacking.minimumSide 20 = 5) :
    minimumSide 114 = 5 := side_five_from_114 h.oneCube candidate le_rfl (by decide)

example (cover : OneCubeBound) (q : UnitCube)
    (slab : ∀ p ∈ q.closedTile, p 2 ∈ Set.Icc 0 5) :
    100000 ≤ ∑ j, score q j (height j) := cover q slab

example (cover : OneCubeBound) {L : ℝ} (P : Packing (Fin 114) L) (hx : 0 ≤ L) (h5 : L < 5) :
    ∃ z, 20 ≤ (P.squareTiles z).card ∧ Regular P z := twenty_on_one_plane cover P hx h5

example (cover : OneCubeBound) :
    SquarePacking.minimumSide 20 ≤ minimumSide 114 ∧
    SquarePacking.minimumSide 21 ≤ minimumSide 115 ∧
    SquarePacking.minimumSide 23 ≤ minimumSide 116 := planar_comparisons cover

example (cover : OneCubeBound) {n : ℕ} (lo : 117 ≤ n) (hi : n ≤ 125) : minimumSide n = 5 :=
  side_five_from_117 cover lo hi

example (cover : OneCubeBound) (planar : SquarePacking.minimumSide 21 = 5) {n : ℕ}
    (lo : 115 ≤ n) (hi : n ≤ 125) : minimumSide n = 5 := side_five_from_115 cover planar lo hi

example (cover : OneCubeBound) (planar : SquarePacking.minimumSide 20 = 5) {n : ℕ}
    (lo : 114 ≤ n) (hi : n ≤ 125) : minimumSide n = 5 := side_five_from_114 cover planar lo hi

example (cover : OneCubeBound) (planar : SquarePacking.minimumSide 21 = 5) :
    4.98595 < minimumSide 114 := (lower_114 cover planar).1.trans_le (lower_114 cover planar).2

example (cover : OneCubeBound) (planar : SquarePacking.minimumSide 20 = 5) :
    4.97607 < minimumSide 113 := (lower_113 cover planar).1.trans_le (lower_113 cover planar).2

example (p : SupportTerms) {b₀ b₁ c₀ c₁ h₀ h₁ : ℝ}
    (disk : ∀ b ∈ Set.Icc b₀ b₁, ∀ c ∈ Set.Icc c₀ c₁, b ^ 2 + c ^ 2 ≤ 1)
    (corners : ∀ b ∈ ({b₀, b₁} : Set ℝ), ∀ c ∈ ({c₀, c₁} : Set ℝ),
      ∀ h ∈ ({h₀, h₁} : Set ℝ), 0 ≤ areaTest p integratedArea b c h)
    {b c h : ℝ} (hb : b ∈ Set.Icc b₀ b₁) (hc : c ∈ Set.Icc c₀ c₁) (hh : h ∈ Set.Icc h₀ h₁) :
    0 ≤ areaTest p integratedArea b c h := integratedArea_corner_test p disk corners hb hc hh
end

open GridPlanes

example {k n : ℕ} (hk : 4 ≤ k) (hk' : k ≤ 8) (hn : firstCount k ≤ n) (hmax : n ≤ k ^ 3) :
    Covered k (initialBox k) → minimumSide n = k :=
  minimumSide_eq_of_cover hk hk' hn hmax

example {k : ℕ} (hk : 4 ≤ k) (hk' : k ≤ 8) :
    Covered k (initialBox k) → k ^ 3 - firstCount k ≤ cStar k :=
  cStar_lower_of_cover hk hk'

example : [4, 5, 6, 7, 8].map firstCount = [58, 118, 209, 335, 504] := by decide

end CubePacking

namespace HypercubePacking

example (cover : CubePacking.Dichotomy.Covered) {k : ℕ} (hk : 2 ≤ k) :
    1 + 2 * cStar 2 k / 3 ≤ cStar 3 k :=
  cStar_three_transfer cover hk

example (cover : CubePacking.Dichotomy.Covered) {x : ℝ} (hx : 1 ≤ x) :
    minimumWaste 2 x / 3 ≤ minimumWaste 3 x :=
  minimumWaste_three_transfer cover hx

example {d : ℕ} {ι : Type*} [Fintype ι] {x L : ℝ}
    (P : Packing d ι x) (hx : 0 ≤ x) (hlt : x < L) (marks : Finset (Point d))
    (cover : ∀ q : UnitCube d, q.closedTile ⊆ container d L → ∃ p ∈ marks, p ∈ q.closedTile) :
    Fintype.card ι ≤ marks.card :=
  Piercing.card_le_of_finset P hx hlt marks cover

example {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) : minimumSide d (k ^ d - 1) = k :=
  minimumSide_pow_sub_one hd hk

example {d : ℕ} (hd : 2 ≤ d) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 1 ≤ x → C * minimumWaste 2 x ≤ minimumWaste d x :=
  minimumWaste_transfer hd

example {d : ℕ} (hd : 2 ≤ d) :
    ∃ a > (0 : ℝ), ∀ k : ℕ, 2 ≤ k → 1 + ⌊a * (cStar 2 k : ℝ)⌋₊ ≤ cStar d k :=
  cStar_transfer hd

example {d : ℕ} (hd : 2 ≤ d) :
    ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ (3 / 8 : ℝ) ≤ (cStar d k : ℝ) :=
  cStar_three_eighths hd

example {d : ℕ} (hd : 2 ≤ d) (j : ℕ) :
    ∀ᶠ k : ℕ in atTop, minimumSide d (k ^ d - j) = k :=
  minimumSide_pow_sub_eventually hd j

example : (38 : ℝ) / 25 ≤ ⨅ n : ℕ, minimumSide (n + 1) 2 :=
  inf_minimumSide_two_cubes

example (a : Seven.AllocationCover) (s : Seven.SimplexCover) {d : ℕ}
    (hd : d ≤ 7) (q : UnitCube d) (hq : q.closedTile ⊆ container d 2) :
    (fun _ => 1) ∈ q.closedTile :=
  UnitCube.center_mem_of_dimension_le_seven a s hd q hq

example (a : Seven.AllocationCover) (s : Seven.SimplexCover)
    {d n : ℕ} [NeZero d] (hd : d ≤ 7) (hn : 2 ≤ n) (hn' : n ≤ 2 ^ d) :
    minimumSide d n = 2 :=
  minimumSide_two_of_dimension_le_seven a s hd hn hn'

example : Seven.AllocationCover → Seven.SimplexCover → minimumSide 7 2 = 2 :=
  minimumSide_seven_two

example {L : ℝ} (hL : 1 ≤ L) : minimumWaste 3 L ≤ 65536000000 * L ^ (3 / 2 : ℝ) :=
  minimumWaste_three_upper hL

example :
    (fun k : ℕ => (cStar 3 k : ℝ)) =O[atTop] (fun k => (k : ℝ) ^ (11 / 8 : ℝ)) :=
  cStar_three_eleven_eighths

example :
    (fun k : ℕ => (cStar 3 k : ℝ)) =O[atTop] (fun k => (k : ℝ) ^ (7 / 5 : ℝ)) :=
  cStar_three_seven_fifths

end HypercubePacking

namespace Piercing
open scoped ENNReal Topology

example {d n : ℕ} [NeZero d] {L : ℝ} (h : HypercubePacking.minimumSide d n < L) :
    (n : ℝ≥0∞) ≤ fractionalNumber d L ∧ fractionalNumber d L ≤ closedNumber d L ∧
    closedNumber d L ≤ interiorNumber d L :=
  ⟨le_fractionalNumber_of_minimumSide_lt h, fractionalNumber_le_closedNumber d L,
    closedNumber_le_interiorNumber d L⟩

example {d n : ℕ} [NeZero d] {L : ℝ} (h : HypercubePacking.minimumSide d n < L) (e : ℕ) :
    n * closedNumber e L ≤ closedNumber (d + e) L :=
  mul_closedNumber_le h e

example (d : ℕ) {L : ℝ} (hl : 1 ≤ L) :
    Tendsto (closedNumber d) (𝓝[>] L) (𝓝 (interiorNumber d L)) :=
  tendsto_closedNumber_right d (zero_le_one.trans hl)

example : closedNumber 3 2 = 1 ∧ interiorNumber 3 2 = 8 := by
  refine ⟨closedNumber_eq_one (.inr rfl) (by norm_num) le_rfl, ?_⟩
  simpa using interiorNumber_eq_grid (d := 3) (m := 2) (.inr rfl) (by decide) (by decide)

example {L : ℝ} (hl : 2 < L) (hu : L ≤ 2 + 1 / Real.sqrt 2) :
    closedNumber 3 L = 8 := closedNumber_three_eq_eight hl hu

example {L : ℝ} (hl : 2 + 1 / Real.sqrt 2 < L) :
    11 ≤ closedNumber 3 L := eleven_le_closedNumber hl

example (q : HypercubePacking.UnitCube 3)
    (hq : q.closedTile ⊆ HypercubePacking.container 3 2.708) :
    ∃ k, Eleven.mark k ∈ q.closedTile := Eleven.hit q hq

example {L : ℝ} (hl : 1 ≤ L) (hu : L ≤ 2.708) :
    closedNumber 3 L = if L ≤ 2 then 1 else if L ≤ 2 + 1 / Real.sqrt 2 then 8 else 11 :=
  closedNumber_three_initial hl hu

example {L : ℝ} (hl : 2 + 1 / Real.sqrt 2 < L) (hu : L ≤ 2.708) :
    closedNumber 3 L = 11 := closedNumber_three_eq_eleven hl hu

example : closedNumber 3 (2 + 1 / Real.sqrt 2) = 8 ∧
    interiorNumber 3 (2 + 1 / Real.sqrt 2) = 11 :=
  ⟨closedNumber_three_eq_eight (lt_add_of_pos_right _ Jump.radius_pos) le_rfl,
    interiorNumber_three_endpoint⟩

example {L : ℝ} (hl : 2 + 1 / Real.sqrt 2 ≤ L) (hu : L < 2.708) :
    interiorNumber 3 L = 11 := interiorNumber_three_eq_eleven hl hu

example {d m : ℕ} {L : ℝ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hl : (m : ℝ) + 1 / Real.sqrt 2 < L) :
    m ^ d < closedNumber d L := grid_lt_closedNumber hd hm hl

example {m : ℕ} {L : ℝ} (hm : 2 ≤ m) (hl : (m : ℝ) + 1 / Real.sqrt 2 < L) :
    m ^ 3 + 3 * (m - 1) ≤ closedNumber 3 L := closedNumber_three_first_step hm hl

example {m : ℕ} {L : ℝ} (hm : 2 ≤ m) (hl : (m : ℝ) + 2 * Real.sqrt 2 / 3 < L) :
    m ^ 3 + 3 * m ≤ closedNumber 3 L := closedNumber_three_second_step hm hl

example (cover : CubePacking.Seventeen.Orientation.Cover) : fractionalNumber 3 3 ≤ 18 :=
  fractionalNumber_three_le_eighteen cover

example (d : ℕ) : Monotone (fractionalNumber d) := fractionalNumber_mono d

example {d : ℕ} {L : ℝ} (big : Real.sqrt d < L) :
    Tendsto (fractionalNumber d) (𝓝[<] L) (𝓝 (fractionalNumber d L)) :=
  tendsto_fractionalNumber_left big

open scoped NNReal in
example {d : ℕ} {L : ℝ} {ι : Type*} [Fintype ι] (w : ι → ℝ≥0)
    (q : ℕ → ι → HypercubePacking.UnitCube d)
    (inside : ∀ n i, (q n i).closedTile ⊆ HypercubePacking.container d L)
    {C : ℝ≥0} (hC : 0 < C)
    (overlap : ∀ p ∈ HypercubePacking.container d L,
      limsup (fun n => testLoad w (q n) p) atTop ≤ C) :
    (∑ i, (w i : ℝ≥0∞)) / C ≤ fractionalNumber d L :=
  fractionalNumber_lower_of_limsup w q inside hC overlap

example (m : SideThree.Construction) : SideThree.OrbitGeometry m := SideThree.orbitGeometry m

example : (225 / 13 : ℝ≥0∞) ≤ fractionalNumber 3 3 := SideThree.lower_one_prism

example {μ : MeasureTheory.Measure (HypercubePacking.Point 3)} (cover : IsFractionalCover 3 μ) :
    17 < μ Set.univ := SideThree.mass_gt_seventeen cover

example : (52 / 3 : ℝ≥0∞) ≤ fractionalNumber 3 3 := SideThree.lower_two_prisms

example : Tendsto (fractionalNumber 3) (𝓝[<] (3 : ℝ)) (𝓝 (fractionalNumber 3 3)) :=
  SideThree.tendsto_fractionalNumber_three_left

example : ∀ᶠ L : ℝ in 𝓝[<] (3 : ℝ), 17 < fractionalNumber 3 L :=
  SideThree.eventually_gt_seventeen

example (orientation : CubePacking.Seventeen.Orientation.Cover) :
    (52 / 3 : ℝ≥0∞) ≤ fractionalNumber 3 3 ∧ fractionalNumber 3 3 ≤ 18 :=
  fractionalNumber_three_interval orientation

namespace SideThree.Twenty

example {S : Finset (HypercubePacking.Point 3)} (layout : TwoFaceLayout S) :
    ∃ q : HypercubePacking.UnitCube 3, q.closedTile ⊆ HypercubePacking.container 3 3 ∧
      ∀ p ∈ S, p ∉ q.closedTile := two_face_escape layout

example (layout : LayoutReduction) : 20 ≤ closedNumber 3 3 := lower layout

example (centres : CenterReduction) (cover : ∀ r, RegionCovered r) : closedNumber 3 3 ≤ 20 :=
  upper centres cover

example (layout : LayoutReduction) (centres : CenterReduction) (cover : ∀ r, RegionCovered r) :
    closedNumber 3 3 = 20 := closedNumber_eq_twenty layout centres cover

variable (slabs : SlabChecks) (labels : LabelChecks) (centres : CenterChecks)
  (widths : WidthChecks) (trees : ∀ r, RotationChecks r)

example : LayoutReduction := layoutReduction slabs labels
example : CenterReduction := centres.reduction widths
example (r) : RegionCovered r := (trees r).covered
example : closedNumber 3 3 = 20 := closedNumber_of_checks slabs labels centres widths trees
example : IsLeast {n : ℕ | ∃ S : Finset (HypercubePacking.Point 3),
    AxialCover S ∧ S.card = n} 20 := axial_minimum slabs labels centres widths trees

end SideThree.Twenty

example : closedNumber 3 3 ≤ 21 ∧ interiorNumber 3 3 = 27 := by
  refine ⟨closedNumber_three_le_twenty_one, ?_⟩
  simpa using interiorNumber_eq_grid (d := 3) (m := 3) (.inr rfl) (by decide) (by decide)

example (d : ℕ) : Tendsto (fun L : ℝ => (closedNumber d L : ℝ) / L ^ d) atTop (𝓝 (density d)) :=
  tendsto_closed_density d

example (d : ℕ) : Tendsto (fun L : ℝ => (interiorNumber d L : ℝ) / L ^ d)
    atTop (𝓝 (density d)) :=
  tendsto_interior_density d

example (d : ℕ) : density d = ⨅ P : PeriodicCover d, P.cost :=
  density_eq_inf_periodic d

namespace Planar

open Real

example (q : HypercubePacking.UnitCube 2) : ∃ m n : ℤ, triangularPoint m n ∈ q.closedTile :=
  triangular_hit q

example : density 1 < density 2 ∧ 1.000019 ≤ density 2 ∧ density 2 ≤ 2 / √3 :=
  ⟨density_one_lt_two, density_lower, density_upper⟩

example {L : ℝ} (hl : 1 ≤ L) :
    2 / √3 * (max (L - √2) 0) ^ 2 ≤ closedNumber 2 L ∧
    closedNumber 2 L ≤ interiorNumber 2 L ∧ interiorNumber 2 L ≤ ⌊(2 / √3) * L ^ 2⌋₊ :=
  finite_bounds hl

example {d : ℕ} {L : ℝ} (hd : 2 ≤ d) (hl : 1 < L) :
    ((⌈L⌉₊ - 1 : ℕ) : ℝ) ^ (d - 2) * (2 / √3) * (max (L - √2) 0) ^ 2 ≤
      (closedNumber d L : ℝ) :=
  product_lower_numeric hd hl

example (T : Face) : 1 - √3 / 4 ≤ T.score ∧
    (T.score = 1 - √3 / 4 ↔ T.a = 1 ∧ T.b = 1 ∧ T.c = 1) := T.sharp

example {P : PeriodicCover 2} {r : ℝ} (hr : 4 < r) (hp : P.GridCell r)
    {x : HypercubePacking.Point 2} (hx : x ∈ marked P) :
    ∃ y, 0 < distanceSq x y ∧ SharesEmptyCircle (marked P) x y :=
  incident_chord (wide_of_grid hr hp) hx

example {P : PeriodicCover 2} (hw : Wide P) {R : Frame} {o : HypercubePacking.Point 2}
    {t p : ℝ} (ht : 0 < t) (h : EmptyCircumdisk (localMarks P R o) t p) :
    ∃ z ∈ localMarks P R o, ∃ w ∈ localMarks P R o, 0 < z 1 ∧ w 1 < 0 ∧
      EmptyCircumdisk (localMarks P R o) t (chordHeight t z) ∧
      EmptyCircumdisk (localMarks P R o) t (-chordHeight t w) :=
  paired_neighbours hw ht h

example (P : PeriodicCover 2) (M : Mesh P) (he : M.InducedEuler) : 2 / √3 ≤ P.cost :=
  M.cost_lower he

example {P : PeriodicCover 2} {r : ℝ} (hr : 4 < r) (hp : P.GridCell r) :
    ∃ M : Mesh P, M.FiniteEuler :=
  periodic_triangulation hr hp

example : density 2 = 2 / √3 := density_eq

example :
    Tendsto (fun n : ℕ => (interiorNumber 2 n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (2 / √3)) :=
  tendsto_interior

example {P : PeriodicCover 2} (eq : P.cost = 2 / √3) : IsTriangular (marked P) :=
  triangular_of_eq eq

example {P : PeriodicCover 2}
    (hit : ∀ q : HypercubePacking.UnitCube 2, ∃ p ∈ marked P, p ∈ q.openTile) :
    2 / √3 < P.cost :=
  strict_cost_of_interior hit

namespace Disk
open HypercubePacking

example {X : Set Plane} (loc : LocallyFinite X) (hit : Pierces X)
    {c : ℝ} (hc : c < 2 / √3) : ∀ᶠ R in atTop, c < ratio X R :=
  eventually_lower loc hit hc

example : LocallyFinite (lattice 1) ∧ Pierces (lattice 1) ∧
    Tendsto (ratio (lattice 1)) atTop (𝓝 (2 / √3)) :=
  closed_lattice

example : LocallyFinite (union scale) ∧
    (∀ q : UnitCube 2, ∃ x ∈ union scale, x ∈ q.openTile) ∧
    Tendsto (ratio (union scale)) atTop (𝓝 (2 / √3)) :=
  interior_annuli

end Disk

end Planar

end Piercing
end SquarePacking
