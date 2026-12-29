module

public import SquarePacking.Deficiency.WallReturn.Signs
public import SquarePacking.Deficiency.PhysicalWindows.LongGrid
public import SquarePacking.WastedSpace.SharpWaste.Spans.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The physical exclusion mask along a transverse step

Both ends use the original flow labels. Outside the working
horizon the mask need not be invariant. -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.Deficiency.WallReturn

open WastedSpace.SharpWaste

open Spans PhysicalWindows

variable {ι : Type} {tile : ι → UnitSquare} {δ l : ℝ} {F : Flows tile δ l}
    {d : TransportDirection} {h y t a c A cap : ℝ} {f : Point → ℝ}

open Charging

theorem linked {n : ℕ} {L r W U Y e α β K J A ρ ξ D b γ : ℝ}
    {P : Packing (Fin n) L L} {F : Flows P.pinwheelCompletion δ l}
    {I J' : Finset ℤ} {V : ↥I → Tube P.pinwheelCompletion δ}
    {H : ↥J' → Tube P.pinwheelCompletion δ}
    (v : Grid (F .vertical) r W U Y e α β K J A ρ ξ D b γ I V)
    (u : Grid (F .horizontal) r W U Y e α β K J A ρ ξ D b γ J' H)
    (d : TransportDirection) :
    ∀ i, (Sum.elim V H i).d = d → (Sum.elim V H i).F.position = (F d).position := by
  rintro (i|i) axis
  · rw [Sum.elim_inl,(v.tube i).axis] at axis
    subst d
    exact (v.tube i).pos
  rw [Sum.elim_inr,(u.tube i).axis] at axis
  subst d
  exact (u.tube i).pos

variable {α : Type} {T : α → Tube tile δ} {r U : ℝ}

theorem invariant
    (link : ∀ i, (T i).d = d → (T i).F.position = (F d).position)
    {z : Point} (time : z.2 ∈ Icc l r) (later : z.2 + h ∈ Icc l r) :
    free T l r U d (advance F d h z) ↔ free T l r U d z := by
  have step (i) (eq : (T i).d = d) :
      (advance F d h z).1 ∈ Ioo ((T i).F.position (advance F d h z).2 ((T i).a - 2 * U))
        ((T i).F.position (advance F d h z).2 (T i).b) ↔
      z.1 ∈ Ioo ((T i).F.position z.2 ((T i).a - 2 * U)) ((T i).F.position z.2 (T i).b) := by
    rw [link i eq]
    simp only [advance,mem_Ioo,((F d).strictMono_position _).lt_iff_lt]
    rw [← ((F d).strictMono_position z.2).lt_iff_lt (a := (T i).a - 2 * U),
      ← ((F d).strictMono_position z.2).lt_iff_lt (a := (F d).label z),
      (F d).position_label]
  exact ⟨fun m => ⟨time,fun i eq k => m.2 i eq ((step i eq).mpr k)⟩,
    fun m => ⟨later,fun i eq k => m.2 i eq ((step i eq).mp k)⟩⟩

def masked (T : α → Tube tile δ) (l r U : ℝ) (d : TransportDirection) (f : Point → ℝ) :=
  {z | free T l r U d z}.indicator f

theorem response_eq
    (link : ∀ i, (T i).d = d → (T i).F.position = (F d).position)
    (w : ℝ → ℝ) (B ξ b M cap : ℝ) {z : Point}
    (time : z.2 ∈ Icc l r) (later : z.2 + h ∈ Icc l r) :
    let p := endpoint tile δ (fun x => w (x / U)) U (U - 12) (∫ x, w x) ξ b M cap d
    let f := masked T l r U d p
    change f (f ∘ advance F d h) z =
      response T (shortFamily F w U h B ξ b) l r U M cap d z := by
  intro p f
  have eq := invariant (U := U) link time later
  unfold change f masked response shortFamily
  rw [Function.comp_apply]
  by_cases m : free T l r U d z
  · rw [indicator_of_mem (show advance F d h z ∈ {z | free T l r U d z} from eq.mpr m),
      indicator_of_mem (show z ∈ {z | free T l r U d z} from m),
      indicator_of_mem (show z ∈ {z | free T l r U d z} from m),change_eq]
  have no : z ∉ {z | free T l r U d z} := m
  have no' : advance F d h z ∉ {z | free T l r U d z} := fun v => m (eq.mp v)
  simp [indicator_of_notMem no,indicator_of_notMem no']

end SquarePacking.Deficiency.WallReturn
