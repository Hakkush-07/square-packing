module

public import SquarePacking.Deficiency.WallEndpoints.Coverage
public import SquarePacking.Deficiency.WallEndpoints.Exceptions
public import SquarePacking.Deficiency.WallEndpoints.W4
public import SquarePacking.Deficiency.WallEndpoints.W7
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The wall samples for the physical area estimate

A common set of starting heights supports the long profiles, the
two-large-tilt comparison and the short potential test. The exceptional
area for the latter is in the integration coordinates of the pair.
Choose the flatness tolerance before the packing and the grids. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallEndpoints

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope PhysicalWindows

open Filter Spans

private theorem three {α : Type} [MeasureSpace α]
    {U V W : Set α} {q : ℝ} (u : volume U ≤ ENNReal.ofReal q)
    (v : volume V ≤ ENNReal.ofReal q) (w : volume W ≤ ENNReal.ofReal q) :
    volume (U ∪ V ∪ W) ≤ ENNReal.ofReal (3 * q) := by
  apply (measure_union_le ..).trans
  apply (add_le_add ((measure_union_le ..).trans (add_le_add u v)) w).trans_eq
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num
  ring

/-- Use the same samples for W4 and W7. X is excluded at each of the
two starting heights. S is tested at the endpoint needing W7, in time
and starting height coordinates. All grids from W13 with the indicated
flatness parameters may use the same sets. -/
theorem samples {w : ℝ → ℝ} {γ ε a k τ : ℝ}
    (weight : Weight w γ ε) (pa : 0 < a) (sa : a ≤ 3 / 4) (nk : 0 ≤ k) (pt : 0 < τ) :
    ∃ α₀ > (0 : ℝ), ∀ {α Y η : ℝ}, 0 < α → α ≤ α₀ → 10 ≤ Y → 0 < η →
    ∀ᶠ E : ℝ in atTop,
    let δ := E ^ (-1 / 12 : ℝ)
    let e := E ^ (-1 / 3 : ℝ)
    let W := E ^ (1 / 8 : ℝ)
    let U := E ^ (1 / 9 : ℝ)
    let β := E ^ (-1 / 8 : ℝ)
    ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L → P.waste ≤ E →
    let tile := P.pinwheelCompletion
    let l := left e
    let r := right L e
    ∀ (F : Flows tile δ l) (d : TransportDirection) (y : ℝ), y ∈ Icc (-10) (L + 10) →
    ∃ (X : Set ℝ) (S : Set Point), MeasurableSet X ∧ MeasurableSet S ∧
      volume X ≤ ENNReal.ofReal (η * (E / e)) ∧ volume S ≤ ENNReal.ofReal (η * E ^ 2) ∧
      let G := Icc 0 L \ X
      let g := magnitude tile δ (across d)
      let Z := flight (F d) y id
      (∃ D, EntryBudget tile δ d (F d) r D ∧
        ∀ z ∈ G, Safe (F d) D y (1 / e ^ 2) (E ^ (-1 / 6 : ℝ))
          (1 / e ^ 2 * E ^ (-1 / 6 : ℝ)) z) ∧
      (∀ {K J A ρ ξ D b : ℝ} {I : Finset ℤ} {T : ↥I → Tube tile δ},
        Grid (F d) r W U Y e α β K J A ρ ξ D b γ I T →
        ∀ z ∈ G, ∃ i : ↥I, ∀ t, move (F d) y t z ∈ strip (T i) t) ∧
      (∀ {A : Set Point} {h : ℝ}, MeasurableSet A → |h| ≤ 1 / e ^ 2 →
        let Z' := flight (F d) y (fun t => t + h)
        (∀ z ∈ A, z.1 ∈ Icc (-10) (L + 10) ∧ z.2 ∈ G ∧ z.2 + h ∈ G ∧
          g (Z z) ∈ Icc (a * e) (k * e) ∧ g (Z' z) ∈ Icc (a * e) (k * e)) →
        (∫⁻ z in A, ENNReal.ofReal |g (Z' z) - g (Z z)|) ≤
          ENNReal.ofReal (η * P.waste / e ^ 2)) ∧
      ∀ {K J A ρ ξ D b : ℝ} {I J' : Finset ℤ} {V : ↥I → Tube tile δ} {H : ↥J' → Tube tile δ},
        Grid (F .vertical) r W U Y e α β K J A ρ ξ D b γ I V →
        Grid (F .horizontal) r W U Y e α β K J A ρ ξ D b γ J' H →
        ∀ z ∈ Icc 0 L ×ˢ G, z ∉ S → g (Z z) ∈ Icc (2 * a * e) (k * e) →
        free (Sum.elim V H) l r U (across d) (Z z) ∧
        ∀ {M cap : ℝ}, 0 ≤ ξ → 0 < M → g (Z z) ≤ cap →
          g (Z z) - (2 * ξ + (k + 1) / M + τ) * e ≤
            PhysicalWindows.endpoint tile δ (fun x => w (x / U)) U (U - 12)
              (∫ x, w x) ξ (e * U) M cap (across d) (Z z) := by
  obtain ⟨α₀, pos, test⟩ := w7 weight pa pt k
  refine ⟨α₀, pos, ?_⟩
  intro α Y η pα le big tol
  have third : 0 < η / 3 := by positivity
  obtain ⟨_, _, flow⟩ := packing_flow
  filter_upwards [test pα le big third, coverage big pα third, w4 pa sa nk tol third,
    interior_heights third, label_scales zero_lt_one 1 Y]
    with E detect cover pair inner size
  intro δ e W U β n L P hl waste tile l r F d y hy
  obtain ⟨_, hp, hs, pu, su, _, _, _, pe, _, _, pad⟩ := size
  have cut : δ ≤ Real.pi / 8 := by
    change δ ≤ slopeCutoffAngle at hs
    unfold slopeCutoffAngle at hs
    linarith [Real.pi_pos]
  have hv := (flow _ (P.pinwheelCompletion_disjoint hl hl) hp cut d).1
  have sub := (horizon hl e).2.2.2.2
  have on := sub hy
  obtain ⟨B, mb, cb, inside⟩ := inner P hl waste
  obtain ⟨C, mc, cc, keep⟩ := cover P hl waste (F d) y on
  obtain ⟨J, mj, cj, ⟨D, budget, safe⟩, compare⟩ := pair P hl waste (F d) y hy
  obtain ⟨A, ma, ca, found⟩ := detect P hl waste (across d)
  obtain ⟨S, ms, cs, pull⟩ := pull_exception (p := 1 / e ^ 2) (G := Icc 0 L \ J)
    budget hv on pu su (measurableSet_Icc.diff mj) safe ma
  refine ⟨B ∪ C ∪ J, S, (mb.union mc).union mj, ms, ?_, ?_, ?_⟩
  · exact (three cb cc cj).trans_eq (congrArg ENNReal.ofReal (by ring))
  · apply cs.trans
    apply (mul_le_mul_right ca 3).trans_eq
    rw [← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  intro G g Z
  have inJ {z} (hz : z ∈ G) : z ∈ Icc 0 L \ J := ⟨hz.1, fun h => hz.2 (Or.inr h)⟩
  have good {z} (hz : z ∈ G) := keep z hz.1 (fun h => hz.2 (Or.inl (Or.inr h)))
  refine ⟨⟨D, budget, fun z hz => safe z (inJ hz)⟩, fun grid _ hz => (good hz).1 grid, ?_, ?_⟩
  · intro A h m small Z' band
    apply compare m small
    intro z hz
    obtain ⟨time, first, second, both⟩ := band z hz
    exact ⟨time, inJ first, inJ second, both⟩
  intro K J' A' ρ ξ D' b I I' V H v u z hz out band
  have time : z.1 ∈ Icc (-10) (L + 10) := ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have loc := inside (F d) y z.2 ⟨hz.2.1, fun h => hz.2.2 (Or.inl (Or.inl h))⟩ z.1
  have away := pull z ⟨sub time, inJ hz.2⟩ out
  obtain ⟨free, low⟩ := found (Z z) ⟨hz.1, loc⟩ away ((good hz.2).2 _ time) band
  have near : (Z z).2 ∈ Icc (-10) (L + 10) :=
    Icc_subset_Icc (by norm_num : (-10 : ℝ) ≤ 0) (by linarith : L ≤ L + 10) loc
  exact ⟨free v u (pad_at pe pad near), fun px pm top => low px pm top⟩

end SquarePacking.Deficiency.WallEndpoints
