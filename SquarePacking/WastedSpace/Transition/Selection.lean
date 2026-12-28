module

public import SquarePacking.WastedSpace.Transition.Criterion
public import SquarePacking.WastedSpace.Transition.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # What must be selected on a packing beating its grid -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.Transition

open SharpWaste Charging Filter FourAngles
open scoped Topology

/-- An angular demand represented by actual contacts, before subtracting
the slits. The additive allowance absorbs end charges, changes of scale
and the small errors of the span comparison. -/
structure Payments {k n : ℕ} {r : ℝ} (P : Packing (Fin n) (k + r) (k + r))
    (S : Set Point) (E σ demand : ℝ) where
  α : Type
  windows : Windows α
  η : ℝ
  δ : ℝ
  u : ℝ
  v : ℝ
  pos : 0 < u
  long : u ≤ v
  narrow : r ≤ σ * u
  D : Charging.Family P.pinwheelCompletion η
  G : Charging.Family P.pinwheelCompletion η
  slabs : ∀ j ∈ D.keys, ∃ i t, SlabUse windows P.pinwheelCompletion j i t
  smooth : ∀ j ∈ G.keys, SmoothUse windows P.pinwheelCompletion j
  widths : ∀ j ∈ D.keys, u ≤ D.width j
  lengths : ∀ j ∈ G.keys, v ≤ G.width j
  acrossSlabs : Transverse r S D
  acrossSmooth : Transverse r S G
  charge : demand * E ≤ 2 * D.total + v ^ 2 * G.jumps δ + σ * E

variable {k n : ℕ} {r : ℝ} {P : Packing (Fin n) (k + r) (k + r)}

theorem Payments.bound {S : Set Point} {E M σ demand : ℝ} (pay : Payments P S E σ demand)
    (hr : 0 ≤ r) (hu : r ≤ 1 / 2) (pe : 0 < E) (ps : 0 < σ) (w : P.waste ≤ 3 * M * E)
    (m : MeasurableSet S) (empty : S ⊆ (⋃ i, (P.pinwheelCompletion i).closedTile)ᶜ) :
    demand ≤ 2 * ((P.waste - volume.real S) / E + (12 * M + 1) * σ) := by
  have hl : 0 ≤ (k : ℝ) + r := by positivity
  have h := joint (P := P) (δ := pay.δ) hl hr hu pay.pos pay.long pay.windows pay.D pay.G
    pay.slabs pay.smooth pay.widths pay.lengths S m empty pay.acrossSlabs pay.acrossSmooth
  have loss : 8 * r / pay.u ≤ 8 * σ := (div_le_iff₀ pay.pos).mpr (by linarith [pay.narrow])
  have e := mul_le_mul loss w (P.waste_nonneg hl hl) (by positivity)
  apply le_of_mul_le_mul_right _ pe
  rw [mul_assoc (2 : ℝ), add_mul, div_mul_cancel₀ _ pe.ne']
  linarith only [pay.charge,h,e,mul_pos ps pe]

/-- Both wrapped fractions and the slit reserve are fixed by the packing. -/
def Paid (P : Packing (Fin n) (k + r) (k + r)) (σ : ℝ) : Prop :=
  let E := (k : ℝ) ^ (3 / 5 : ℝ)
  ∃ B T U V : ℝ,
    Spans (fraction P .horizontal) B T ∧ Spans (fraction P .vertical) U V ∧
    Nonempty (Payments P (slitReserve P) E σ (B + T + U + V))

def Selection (r : ℕ → ℝ) : Prop :=
  ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∀ᶠ k in atTop, ∀ n : ℕ, k ^ 2 < n →
    ∀ P : Packing (Fin n) (k + r k) (k + r k), Paid P σ

theorem scaled_le {M : ℝ} (hk : 1 ≤ k) (size : r * (k : ℝ) ^ (2 / 5 : ℝ) ≤ M) :
    k * r ≤ M * (k : ℝ) ^ (3 / 5 : ℝ) := by
  linarith only [grid_scale hk r,
    mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ (k : ℝ) ^ (3 / 5 : ℝ))]

/-- The same choice of tolerance works on every board with bounded
scaled shift and waste, regardless of the number of tiles. -/
theorem estimate_of_paid {M ε : ℝ} (hm : 1 ≤ M) (he : 0 < ε) :
    ∃ σ ∈ Ioc (0 : ℝ) 1, ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {r : ℝ},
    0 ≤ r → r ≤ 1 / 4 → r * (k : ℝ) ^ (2 / 5 : ℝ) ≤ M →
    ∀ P : Packing (Fin n) (k + r) (k + r), P.waste ≤ 3 * M * (k : ℝ) ^ (3 / 5 : ℝ) →
    Paid P σ → Nonempty (Estimate P ε) := by
  let σ := min 1 (ε / (12 * M + 1))
  have pos : 0 < 12 * M + 1 := by linarith
  have ps : 0 < σ := by unfold σ; positivity
  have us : σ ≤ 1 := min_le_left ..
  have fee : (12 * M + 1) * σ ≤ ε := (le_div_iff₀' pos).mp (min_le_right ..)
  refine ⟨σ,⟨ps,us⟩,?_⟩
  filter_upwards [eventually_ge_atTop 1, cleared_slits hm he] with k hk slits
  intro n r h hu size P w paid
  obtain ⟨B,T,U,V,ax,ay,⟨pay⟩⟩ := paid
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨m,_,ext,area⟩ := slits h hu (scaled_le hk size) P w
  refine ⟨⟨B,T,U,V,ax,ay,area,ext,?_⟩⟩
  have cost := pay.bound h (by linarith) (by positivity) ps w m (fun _ hz => hz.2)
  exact cost.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl fee) (by norm_num))

/-- All analytic constants and the error from transverse contacts can be
chosen after bounding the scaled shifts, independently of the packing. -/
theorem supply_of_selection {r : ℕ → ℝ} {c : ℝ} (hr : ∀ᶠ k in atTop, 0 ≤ r k)
    (scale : Tendsto (fun k => r k * (k : ℝ) ^ (2 / 5 : ℝ)) atTop (𝓝 c))
    (choose : Selection r) : Supply r := by
  intro ε he
  let M := max 1 c + 1
  have hm : 1 ≤ M := by unfold M; linarith only [le_max_left (1 : ℝ) c]
  have cm : c < M := by unfold M; linarith only [le_max_right (1 : ℝ) c]
  obtain ⟨σ,⟨ps,us⟩,est⟩ := estimate_of_paid hm he
  filter_upwards [hr, eventually_ge_atTop 1, scale.eventually_le_const cm,
    (shift_zero scale).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
    est, choose σ ps us] with k h hk size hu pay pick
  intro n extra P
  exact pay h hu size P (competitive hk h (by linarith) (scaled_le hk size) extra P)
    (pick n extra P)

end SquarePacking.WastedSpace.Transition
