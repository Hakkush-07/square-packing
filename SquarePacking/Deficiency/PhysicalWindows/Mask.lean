module

public import SquarePacking.Deficiency.PhysicalWindows.Sampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The measured charge outside the retained long windows -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

variable {α ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    {T : α → Tube tile δ} {S : TransportDirection → Point → Tube tile δ}
    {l r U M cap : ℝ}

def observed (T : α → Tube tile δ) (S : TransportDirection → Point → Tube tile δ)
    (l r U M cap : ℝ) (d : TransportDirection) : Point → ℝ≥0∞ :=
  {z | free T l r U d z}.indicator (fun z => charge (S d z) M cap)

def both (T : α → Tube tile δ) (S : TransportDirection → Point → Tube tile δ)
    (l r U M cap : ℝ) (z : Point) :=
  observed T S l r U M cap .vertical z + observed T S l r U M cap .horizontal z

theorem free_measurable [Countable α] (T : α → Tube tile δ)
    (l r U : ℝ) (d : TransportDirection) : MeasurableSet {z | free T l r U d z} := by
  simp only [free, ofPred_and, ofPred_forall]
  refine MeasurableSet.inter (measurable_snd measurableSet_Icc) ?_
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro _
  exact ((measurableSet_lt (((T i).F.continuous_trajectory _).measurable.comp measurable_snd)
    measurable_fst).inter (measurableSet_lt measurable_fst
      (((T i).F.continuous_trajectory _).measurable.comp measurable_snd))).compl

theorem observed_measurable [Countable α] (d : TransportDirection)
    (meas : Measurable (fun z => charge (S d z) M cap)) :
    Measurable (observed T S l r U M cap d) :=
  meas.indicator (free_measurable ..)

variable {n : ℕ} {L : ℝ} {P : Packing (Fin n) L L}
    {Q : α → Tube P.pinwheelCompletion δ} {R : α → Work}
    {K J A ρ ξ D h H x b V N C e k Z price : ℝ}

/-- The lattice may include every position. Only the free starts
participate in the area estimate. End charges may be overcounted. -/
theorem joint.mask [Fintype α] (j : joint Q R U x V N C e k M Z price)
    (rails : Rails Q l r U K J A ρ ξ D h)
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8)
    (pu : 0 < U) (ph : 0 < H)
    {ν μ : ℝ} (order : ν ≤ μ) (nc : 0 ≤ cap) (bound : cap * U ≤ k * b)
    {β : Type} [Fintype β] (B : β → Tube P.pinwheelCompletion δ)
    (g : ∀ i, Shape (B i) U H b x V N C e) (smooth : ∀ i, Smooth (B i) U V)
    (X Y : ℝ) (m n : β → ℤ)
    (once : ∀ i a, (B i).d = (B a).d → m i = m a → n i = n a → i = a)
    (time : ∀ i, (B i).l = Y + n i * H) (start : ∀ i, (B i).a = X + m i * U) :
    let W := fun i => free Q l r U (B i).d ((B i).a, (B i).l)
    longCost Q R ν μ + (∑ i, ({i | W i} : Set β).indicator (fun i => charge (B i) M cap) i) ≤
      ENNReal.ofReal (price * P.waste) + ∑ i, edgeCost (B i) Z := by
  classical
  intro W
  let I := Finset.univ.filter W
  let B' := fun i : ↥I => B i
  have par : Parallel (Sum.elim Q B') :=
    rails.lattice (P.pinwheelCompletion_disjoint hl hl) hp hs pu ph
      (fun i => (g i).toStep) (fun i => (Finset.mem_filter.mp i.property).2)
      (fun _ => X) (fun _ => Y) (fun i => m i) (fun i => n i)
      (fun _ _ d a c => Subtype.ext (once _ _ d a c)) (fun i => time i) (fun i => start i)
  have main := j B' par order nc bound (fun i => g i) (fun i => smooth i)
  have eq : (∑ i, ({i | W i} : Set β).indicator (fun i => charge (B i) M cap) i) =
      ∑ i, charge (B' i) M cap := by
    rw [show (∑ i, charge (B' i) M cap) = ∑ i ∈ I, charge (B i) M cap from
      Finset.sum_attach I (fun i => charge (B i) M cap)]
    unfold I
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : W i
    · rw [ite_eq_left hi, indicator_of_mem (show i ∈ {i | W i} from hi)]
    rw [ite_eq_right hi, indicator_of_notMem (show i ∉ {i | W i} from hi)]
  rw [eq]
  apply main.trans
  have sum : (∑ i, edgeCost (B' i) Z) = ∑ i ∈ I, edgeCost (B i) Z :=
    Finset.sum_attach I (fun i => edgeCost (B i) Z)
  rw [sum]
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

end SquarePacking.Deficiency.PhysicalWindows
