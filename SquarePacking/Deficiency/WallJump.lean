module

public import SquarePacking.Deficiency.WallJump.Masked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The quarter bound for low-to-high jumps on a sampled span

The W7 hypothesis refers to the actual endpoint potential and
mask. Use WallReturn.linked for the union of the two long grids.
The variation term is the one in WallGain.local_gain. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallJump

open WastedSpace.SharpWaste

open Spans Charging PhysicalWindows WallReturn

/-- W16 for either order. The integer m counts the height steps
available for cancellation inside the enlarged rectangle. -/
theorem w16 :
    ∃ C V : ℝ, 0 < C ∧ 0 < V ∧
    ∀ {n : ℕ} {L δ : ℝ} (P : Packing (Fin n) L L),
      0 ≤ L → 0 < δ → δ ≤ Real.pi / 8 →
      ∀ {w : ℝ → ℝ} {γ ε U ξ e M cap s : ℝ}, Weight w γ ε →
        0 < U → 22 ≤ γ * U → 0 < ξ → 0 < e → 0 < M →
        0 ≤ cap → cap + ξ * e ≤ s ^ 2 →
        ∀ {G : ℝ}, (∫⁻ z, ENNReal.ofReal (min ‖capField P.pinwheelCompletion δ z‖ (s ^ 2) ^ 2)) ≤
          ENNReal.ofReal G →
      let tile := P.pinwheelCompletion
      ∀ {l r : ℝ} {F : Flows tile δ l} {d : TransportDirection}
        {α : Type} [Countable α] {T : α → Tube tile δ}
        {cost : ℝ → ℝ} {y t h H b p u a c rate : ℝ} {S : Set ℝ} {R : Set Point},
      let dir := across d
      let g := magnitude tile δ dir
      let Z := flight (F d) y id
      let Z' := flight (F d) y (fun z => z + h)
      let φ := endpoint tile δ (fun x => w (x / U)) U (U - 12) (∫ x, w x) ξ (e * U) M cap dir
      (∀ i, (T i).d = dir → (T i).F.position = (F dir).position) →
      EntryBudget tile δ d (F d) r cost →
      y ∈ Icc l r → t ∈ Icc l r → Icc y t ⊆ Icc (-5) (L + 5) →
      0 < u → u ≤ 1 / 2 → 0 < p → |h| ≤ p → 0 ≤ b → 0 ≤ rate →
      MeasurableSet S → MeasurableSet R →
      (∀ z ∈ S, Safe (F d) cost y p u (p * u) z ∧ Safe (F d) cost y p u (p * u) (z + h)) →
      (∀ z ∈ S, ∀ x ∈ Icc y t, move (F d) y x (z + h) ∈ Icc a c) →
      (∀ z ∈ S, ∀ x ∈ Icc y t, g (Z (x, z)) ∈ Icc 0 H ∧ g (Z' (x, z)) ∈ Icc 0 H) →
      (∀ z ∈ S, ∀ x ∈ Icc y t, x ∈ Icc 0 L → (x, z + h) ∉ R →
        2 * b ≤ g (Z' (x, z)) → free T l r U dir (Z' (x, z)) ∧
          g (Z' (x, z)) - rate * b ≤ φ (Z' (x, z))) →
      ∀ {m : ℕ}, 0 < m →
      let J := heights a c |h| m
      (∀ z ∈ J, z ∈ Icc l r ∧ z + |h| ∈ Icc l r) →
      ∀ B₀ : ℝ,
      let q := response T (shortFamily F w U |h| B₀ ξ (e * U)) l r U M cap dir
      let translation := ENNReal.ofReal (C * U * P.waste)
      let total := translation +
        ENNReal.ofReal ((ξ * e)⁻¹) * ENNReal.ofReal G
      let dist := (ENNReal.ofReal (2 * (2 * δ * |h|)) + ENNReal.ofReal (2 * (2 * (p * u)))) *
        ENNReal.ofReal (V * P.waste)
      pairMass (Icc y t) S (g ∘ Z) (g ∘ Z') (jumpPart b) ≤
        ENNReal.ofReal (1 + 4 * u) *
          ((ENNReal.ofReal (1 / 4) * (2 * ∫⁻ z in Icc y t ×ˢ J, q z) +
            ENNReal.ofReal (3 / 2) * fee F dir |h| (2 * δ) cap J + total / (2 * m)) +
          ((translation + ENNReal.ofReal cap * flux F dir h) + dist)) +
        (ENNReal.ofReal rate * pairMass (Icc y t) S (g ∘ Z) (g ∘ Z') Spans.difference +
          ENNReal.ofReal H * (volume R + ENNReal.ofReal 10 * volume S)) := by
  obtain ⟨C,pc,estimate⟩ := WallPotential.global_bounds
  obtain ⟨V,pv,lines⟩ := packing_lines
  refine ⟨C,V,pc,pv,?_⟩
  intro n L δ P hl hp hs w γ ε U ξ e M cap s weight pu wide px pe pM nc
    scale G moment tile l r F d α _ T cost y t h H b p u a c rate S R dir g Z Z' φ link
    budget hy ht span pos small pp near nb nr ms mr safe room top read m pm J inside B₀
    q translation total dist
  have hd := P.pinwheelCompletion_disjoint hl hl
  obtain ⟨v,mv,sum,hor,vert⟩ := lines P hl hp hs dir
  obtain ⟨mf,range,excess,all⟩ := estimate P hl hp hs weight pu wide px pe pM
    nc scale moment dir
  have fin : (∫⁻ z, ENNReal.ofReal (φ z)) ≠ ∞ :=
    ne_top_of_le_ne_top (by finiteness) all
  have pay := masked_bill (B := B₀) (weight := w) (U := U) (M := M) (cap := cap)
    (ξ := ξ) (k := e * U) hd hp hs link m pm h y t a c inside mv
    (by positivity : 0 ≤ 2 * (p * u)) mf range fin
  have masked_read (z) (hz : z ∈ S) (x) (hx : x ∈ Icc y t) (board : x ∈ Icc 0 L)
      (out : (x, z + h) ∉ R) (hit : 2 * b ≤ g (Z' (x, z))) :
      g (Z' (x, z)) - rate * b ≤ masked T l r U dir φ (Z' (x, z)) := by
    obtain ⟨m,low⟩ := read z hz x hx board out hit
    exact low.trans_eq (indicator_of_mem m φ).symm
  have cmp := paired (F := F) hd hp hs budget hy ht pos small pp near ms mr safe room span
    nb nr (mf.indicator (free_measurable T l r U dir)) mv hor vert top masked_read
  apply cmp.trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_right
  apply pay.trans
  exact add_le_add (add_le_add le_rfl (ENNReal.div_le_div_right all _))
    (add_le_add (add_le_add excess le_rfl) (mul_le_mul_right sum _))

end SquarePacking.Deficiency.WallJump
