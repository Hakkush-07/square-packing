module

public import SquarePacking.Deficiency.WallSequence.Traces
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Constructing the sampled columns directly on the boards -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace SquarePacking.Deficiency.WallSequence

open WastedSpace.SharpWaste
open Filter Spans WallAllocation LocalEstimates Sampling
open WallEndpoints (left right)

variable {c : ℝ} {p : ℕ → Board c} {i : Fin 4} {l b : ℝ≥0∞} {h : ℕ → ℝ≥0∞}

def Board.radius (q : Board c) := q.E / q.E ^ (-1 / 3 : ℝ)

theorem Board.radius_pos (q : Board c) : 0 < q.radius :=
  div_pos q.positive (Real.rpow_pos_of_pos q.positive _)

/-- The part of every retained cell on the board belongs to the
appropriate half and lies on the correct side of the middle cut. -/
def Located (q : Board c) (i : Fin 4) (G : Finset ℤ) :=
  let t := q.time (across (direction i))
  ∀ a ∈ G, ∀ x ∈ Icc (a * q.radius) (a * q.radius + q.radius),
    x ∈ half q.height (far i) ∧
      (x ∈ Icc (-5 : ℝ) (q.k + 5) → x ∈ Icc (first t (far i)) (last q.k t (far i)))

private theorem locate {q : Board c} {F : Finset ℤ} {z : ℝ} (hz : z ∈ band q.height q.E (far i))
    (short : q.radius ≤ q.E ^ 2) :
    ∃ G ⊆ F, Located q i G ∧
      ∀ a ∈ F, (cell q.radius a ∩ Icc (first z (far i)) (last q.k z (far i))).Nonempty → a ∈ G := by
  classical
  let J := Icc (first z (far i)) (last q.k z (far i))
  let G := F.filter fun a => (cell q.radius a ∩ J).Nonempty
  refine ⟨G, Finset.filter_subset _ _, ?_, fun a ha h => Finset.mem_filter.mpr ⟨ha, h⟩⟩
  unfold Located
  intro t a ha x ax
  obtain ⟨y, ay, jy⟩ := (Finset.mem_filter.mp ha).2
  have near := (q.cut (across (direction i))).near
  change t ∈ Icc ((q.height : ℝ) / 2 - q.E ^ 2) ((q.height : ℝ) / 2 + q.E ^ 2) at near
  have left : x ≤ y + q.E ^ 2 := by linarith [ax.2, ay.1]
  have right : y < x + q.E ^ 2 := by linarith [ax.1, ay.2]
  cases side : far i
  · simp only [J, first, last, band, side, Bool.false_eq_true, ↓reduceIte] at jy hz
    exact ⟨show x ≤ q.height / (2 : ℝ) by linarith [jy.2, hz.2, sq_nonneg q.E],
      fun hx => show x ∈ Icc (-5) t from
        ⟨by linarith [hx.1], by linarith [jy.2, hz.2, near.1]⟩⟩
  · simp only [J, first, last, band, side, ↓reduceIte] at jy hz
    exact ⟨show ¬x ≤ q.height / (2 : ℝ) by linarith [jy.1, hz.1, sq_nonneg q.E],
      fun hx => show x ∈ Icc t (q.k + 5) from
        ⟨by linarith [jy.1, hz.1, near.2], by linarith [hx.2]⟩⟩

/-- The column witnesses need not be distinct in cap order. In
spatial order each selected abscissa occurs once. -/
structure Sample (q : Board c) (i : Fin 4) (A T K α : ℝ) (m : ℕ) where
  G : Finset ℤ
  inside : Located q i G
  u : ℕ → Option ℝ
  v : ℕ → Option ℝ
  ordered : (columns m u ++ columns m v).Pairwise (· < ·)
  caps : ∀ j < m, ∀ x, u j = some x ∨ v j = some x →
    q.level i x ≤ (j + 1 : ℝ) * (A / (m + 1 : ℝ))
  tested : ∀ x ∈ columns m u ++ columns m v,
    Tested q i q.radius K α G x ∧ ∀ t, q.field i (x, t) =
      |traceLine q.P.pinwheelCompletion (q.E ^ (-1 / 12 : ℝ)) (across (direction i)) x t|
  paid : A * (2 * (m / (m + 1 : ℝ)) -
    mean m (fun a => value (captured (q.field i) q.radius G) (u a)) -
    mean m (fun a => value (captured (q.field i) q.radius G) (v a))) ≤ T

/-- No geometric hypotheses on the strips or exclusions remain.
The number of strips and the tilt bound are fixed before α decreases. -/
theorem Limits.samples (f : Limits p i l b h) (pc : 0 < c)
    (tests : HasPassages p (direction i)) {A ξ : ℝ} (pa : 0 < A) (px : 0 < ξ) :
    ∃ N K : ℝ, 0 < N ∧ 0 < K ∧ ∀ {α : ℝ}, 0 < α → α ≤ 1 / 4 → ∀ᶠ n in atTop,
      ∀ m, ∃ s : Sample (p n) i A ((l.toReal * b.toReal / 2 + ξ) / c ^ (-(8 / 3 : ℝ))) K α m,
        (s.G.card : ℝ) ≤ N := by
  obtain ⟨ε, pe, pick⟩ := f.selection pc tests pa px
  obtain ⟨N, pn, strips⟩ := f.strips pc pe
  obtain ⟨K, pk, traces⟩ := f.traces pc pe pn
  refine ⟨N, K, pn, pk, ?_⟩
  intro α positive small
  filter_upwards [pick, strips, traces positive small, (f.scale_limit pc).eventually
    (admissible zero_lt_one zero_lt_one 1 1)] with n choose cover fit scales
  intro m
  let q := p n
  have short : q.radius ≤ q.E ^ 2 := by
    have pos := q.positive
    have ep : 0 < q.E ^ (-1 / 3 : ℝ) := Real.rpow_pos_of_pos pos _
    have big : 1 ≤ 1 * (q.E * q.E ^ (-1 / 3 : ℝ)) := scales.2.2.2.2.2.2.2.1
    rw [Board.radius, div_le_iff₀ ep]
    linarith [mul_le_mul_of_nonneg_left big pos.le]
  obtain ⟨z, hz, select⟩ := choose
  obtain ⟨F, U, count, mu, wu, exactFit, energy⟩ := cover
  obtain ⟨G, sub, inside, keep⟩ := locate (q := q) (i := i) (F := F) hz short
  have card : (G.card : ℝ) ≤ N := (Nat.cast_le.mpr (Finset.card_le_card sub)).trans count
  obtain ⟨B, mb, wb, ready⟩ := fit G card
  obtain ⟨_, Z, u, v, ok, lu, lv, sorted, paid⟩ := select mu mb wu wb energy keep m
  refine ⟨⟨G, inside, u, v, sorted, ?_, ?_, paid⟩, card⟩
  · rintro j hj x (eq | eq)
    · exact (lu j hj x eq).2.2
    · exact (lv j hj x eq).2.2
  · intro x hx
    have out : x ∉ Z := by
      rcases List.mem_append.mp hx with hit | hit
      · obtain ⟨a, ha, eq⟩ := mem_columns.mp hit
        exact (lu a ha x eq).2.1
      · obtain ⟨a, ha, eq⟩ := mem_columns.mp hit
        exact (lv a ha x eq).2.1
    obtain ⟨board, gu, gb⟩ := ok x out
    exact ⟨ready x board gb, exactFit x gu⟩

end SquarePacking.Deficiency.WallSequence
