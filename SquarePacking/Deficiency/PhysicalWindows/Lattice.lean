module

public import SquarePacking.Deficiency.PhysicalWindows.Mask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Interlacing the two physical lattices before integrating -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.PhysicalWindows

open WastedSpace.SharpWaste WastedSpace.SharpWaste.Charging MovingWindows ShortSlope

private def axis : Bool → TransportDirection
  | true => .vertical
  | false => .horizontal

private theorem axes : Function.Injective axis := by
  rintro (_ | _) (_ | _) h <;> first | rfl | contradiction

variable {α : Type} [Fintype α] {n : ℕ} {L δ : ℝ} {P : Packing (Fin n) L L}
    {T : α → Tube P.pinwheelCompletion δ} {R : α → Work} {q : ℕ}
    {l r U H K J A ρ ξ D h x b V N C e k M Z price cap ν μ : ℝ}
    {S : TransportDirection → Point → Tube P.pinwheelCompletion δ}

structure Pattern {ι : Type} {tile : ι → UnitSquare} {δ : ℝ}
    (S : TransportDirection → Point → Tube tile δ) (U H b x V N C e : ℝ) : Prop where
  axis : ∀ d z, (S d z).d = d
  start : ∀ d z, (S d z).a = z.1
  time : ∀ d z, (S d z).l = z.2
  shape : ∀ d z, Shape (S d z) U H b x V N C e
  smooth : ∀ d z, Smooth (S d z) U V

theorem joint.lattice (j : joint T R U x V N C e k M Z price)
    (rails : Rails T l r U K J A ρ ξ D h)
    (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ Real.pi / 8) (pz : 0 < Z)
    (pattern : Pattern S U H b x V N C e) (order : ν ≤ μ) (nc : 0 ≤ cap)
    (bound : cap * U ≤ k * b) {d : ℝ} (width : 3 ≤ d) (period : (q : ℝ) * d = H)
    (z : Point) (I : Finset (ℤ × ℤ)) :
    q * longCost T R ν μ + (∑ a ∈ I, grid U H d q (both T S l r U M cap) a z) ≤
      q * ENNReal.ofReal (price * P.waste) + ENNReal.ofReal (2 * Z * densityFactor * P.waste) := by
  classical
  let β := ↥I × Bool
  let m := fun a : β => a.1.val.1
  let n := fun a : β => a.1.val.2
  let Y := fun i : Fin q => z.2 + shift d i
  let pos := fun (i : Fin q) (a : β) => node U H (shift d i) a.1.val z
  let B := fun i (a : β) => S (axis a.2) (pos i a)
  have g (i a) : Shape (B i a) U H b x V N C e := pattern.shape _ _
  have once (i) (a c : β) (dir : (B i a).d = (B i c).d)
      (mx : m a = m c) (ny : n a = n c) : a = c := by
    simp only [B, pattern.axis] at dir
    exact Prod.ext (Subtype.ext (Prod.ext mx ny)) (axes dir)
  have time (i a) : (B i a).l = Y i + n a * H := by
    rw [show (B i a).l = (pos i a).2 from pattern.time ..]
    exact (add_assoc ..).symm
  have start (i a) : (B i a).a = z.1 + m a * U := pattern.start ..
  have pu := (pattern.shape .vertical z).span_pos
  have duration := (pattern.shape .vertical z).duration
  have ph : 0 < H := by linarith
  have par (i) : Parallel (B i) :=
    lattice_parallel (P.pinwheelCompletion_disjoint hl hl) hp hs pu ph
      (fun _ => z.1) (fun _ => Y i) m n (once i) (time i) (fun a => (g i a).stop)
      (fun a => ((g i a).toStep.initial _).trans (start i a)) (fun a => (g i a).toStep.span)
  have edges := interlaced hl pz width period duration par (fun i a => (g i a).order.le)
    (Y := z.2) (fun i a => ⟨n a, time i a⟩) (fun i a => (g i a).stop)
  have each (i : Fin q) : longCost T R ν μ +
      (∑ a ∈ I, both T S l r U M cap (node U H (shift d i) a z)) ≤
      ENNReal.ofReal (price * P.waste) + ∑ a, edgeCost (B i a) Z := by
    have main := j.mask rails hl hp hs pu ph order nc bound (B i) (g i)
      (fun _ => pattern.smooth ..) z.1 (Y i) m n (once i) (time i) (start i)
    dsimp only at main
    apply le_trans _ main
    apply add_le_add le_rfl
    rw [← Finset.sum_attach I (fun a => both T S l r U M cap (node U H (shift d i) a z))]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro a _
    rw [Fintype.sum_bool]
    exact le_of_eq (by
      simp only [both, observed, indicator, mem_ofPred_eq, B, pattern.axis, pattern.start,
        pattern.time, pos, axis])
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => each i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at total
  unfold grid
  rw [Finset.sum_comm]
  exact total.trans (add_le_add le_rfl edges)

end SquarePacking.Deficiency.PhysicalWindows
