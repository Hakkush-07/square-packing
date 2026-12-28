module

public import SquarePacking.WastedSpace.SharpWaste.Gap.ArcBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Short-width bounds for the four principal spans
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real FourAngles

variable {n : ℕ} {L δ x γ t s r y p H B : ℝ} {P : Packing (Fin n) L L}
    {d : TransportDirection}
    {F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s}
    {w : Point → ℝ≥0∞} {cost : ℝ → ℝ}
    {l u a ε σ τ h : ℝ} {positive : Bool}

/-- Short actual high widths, on either span of the same sample.
No assumption about the number of components of the high set occurs. -/
def ShortSpans (P : Packing (Fin n) L L) (δ γ x y l u t τ : ℝ) (d : TransportDirection) :=
  ∀ {s : ℝ} (F : TransverseFlow (d.sectionVelocity (capVelocity P.pinwheelCompletion δ)) s),
    s ≤ -5 → ∀ right : Bool,
    volume {z ∈ Icc l u | (1 - cos γ) * spanWidth P d F γ y right z < t} ≤
      ENNReal.ofReal (t * (u - l) + τ * x ^ 24)

theorem ClockSection.short {m N : ℕ} (hl : 0 ≤ L) (hp : 0 < δ) (hs : δ ≤ slopeCutoffAngle)
    (pm : 0 < m) (pn : 0 < N) (pe : 0 < ε) (pτ : 0 < τ) (hu : r < 1)
    (pa : 0 < a) (one : σ ≤ 1) (small : t / N + m * ε ≤ 1 / m) (ne : m * ε ≤ τ / 4)
    (margin : (N : ℝ) - m * t ≤ m * τ / (2 * (2 * (1 - r) / a ^ 2 + 1)))
    (px : 0 < x) (big : 8 * N ≤ τ * x ^ 12) (step : h ∈ Icc 0 (x ^ 12))
    (eq : h * (a / x ^ 12) = 1 / m)
    (c : ClockSection P δ γ x a r σ B h ε positive d y l u) :
    ShortSpans P δ γ x y l u t τ d := by
  intro s F start right
  obtain ⟨_,_,section',clock⟩ := c
  obtain ⟨_,_,lu,_,_,len,_⟩ := section'
  obtain ⟨U,mu,cu,tick⟩ := clock F start
  let v := clockShift d right positive h
  have sh : |v| ≤ x ^ 12 := by
    unfold v
    rcases clock_sign d right positive h with b|b <;> rw [b] <;>
      simpa [abs_of_nonneg step.1] using step.2
  have len' : u - l ≤ (2 * (1 - r) / a ^ 2 + 1) * x ^ 24 :=
    (div_le_iff₀ (by positivity)).mp (by linarith [(abs_le.mp len).2])
  obtain ⟨_,_,flow⟩ := packing_flow
  have hs' : δ ≤ π / 8 := by unfold slopeCutoffAngle at hs; linarith [pi_pos]
  have hv := (flow _ (P.pinwheelCompletion_disjoint hl hl) hp hs' d).1
  have ps : 0 < 2 * (1 - r) / a ^ 2 + 1 := by have := sub_pos.mpr hu; positivity
  apply arc_bound pm pn pe pτ ps small ne margin px big sh lu.le len'
    ((spanWidth_measurable P d F hv γ y right).const_mul (1 - cos γ))
    (fun z => mul_nonneg (sub_nonneg.mpr (cos_le_one _)) (spanWidth_nonneg ..)) mu cu
  intro z hz out
  obtain ⟨k,bound⟩ := tick _ hz out right
  refine ⟨k,?_⟩
  rw [← mul_sub,← eq]
  exact bound

/-- On the very cuts witnessing the signed clock, the fraction of
heights of normalized width below t is at most t plus a vanishing
error. All four spans use the same sign and all three angular classes
are those of the packing under test. -/
theorem short_principal_spans {r b B τ t : ℝ} (hr : 0 < r) (hu : r < 1)
    (pb : 0 < b) (sb : 4 * b ≤ √(2 * optimizer r) / 2)
    (pB : 0 < B) (pt : 0 < t) (pτ : 0 < τ) :
    ∃ σ > (0 : ℝ), σ ≤ τ ∧ ∀ᶠ k : ℕ in atTop,
      let L := (k : ℝ) + r
      let x := rootScale L
      let a := optimizer r
      ∀ {n : ℕ} (P : Packing (Fin n) L L), P.UsesAtMost 3 →
        P.waste ≤ (coefficientAt r + σ) * L ^ (3 / 5 : ℝ) →
        ∃ δ γ σ' ε : ℝ, ∃ positive : Bool, 0 < δ ∧ δ ≤ slopeCutoffAngle ∧
          0 < γ ∧ σ' ∈ Ioc 0 ε ∧ ε ∈ Ioc 0 τ ∧ ClockBoard P δ γ x a r b B σ' ε positive ∧
          ∃ h ∈ Ioc 0 (x ^ 12), ∃ y l u z i j,
            ClockSection P δ γ x a r σ' B h ε positive .vertical y l u ∧
            ClockSection P δ γ x a r σ' B h ε positive .horizontal z i j ∧
            (z + L / 8 ≤ l ∨ u + L / 8 ≤ z) ∧
            ShortSpans P δ γ x y l u t τ .vertical ∧ ShortSpans P δ γ x z i j t τ .horizontal := by
  let a := optimizer r
  have pa : 0 < a := optimizer_pos hu
  have ps : 0 < 2 * (1 - r) / a ^ 2 + 1 := by have := sub_pos.mpr hu; positivity
  obtain ⟨m,N,ε,pe,le,one,pm,pn,ma,small,ne,margin⟩ := arc_mesh pa pt pτ ps
  obtain ⟨σ,pos,se,run⟩ := signed_width_law hr hu pb sb pB pe
  refine ⟨σ,pos,se.trans le,?_⟩
  filter_upwards [run,(root_grows hr).eventually (eventually_ge_atTop 1),
    (root_grows hr).eventually (eventually_ge_atTop (8 * N / τ))] with k board hx size
  intro L x a' n P three low
  obtain ⟨δ,γ,q,sign,hp,cap,pg,sq,clock⟩ := board P three low
  have hl : 0 ≤ L := by unfold L; positivity
  have px : 0 < x := zero_lt_one.trans_le hx
  have pm' : 0 < (m : ℝ) := by exact_mod_cast pm
  let h := x ^ 12 / (m * a)
  have ph : 0 < h := by unfold h; positivity
  have sh : h ≤ x ^ 12 := div_le_self (by positivity) ma
  have eq : h * (a' / x ^ 12) = 1 / m := by change h * (a / x ^ 12) = _; unfold h; field_simp
  have big := (div_le_iff₀' pτ).mp (size.trans (le_self_pow₀ hx (by decide : 12 ≠ 0)))
  have shift : h ∈ Icc 0 (x ^ 12) := ⟨ph.le,sh⟩
  obtain ⟨y,l,u,z,i,j,row,col,far⟩ := clock.2.2.2 h shift
  refine ⟨δ,γ,q,ε,sign,hp,cap,pg,sq,⟨pe,le⟩,clock,h,⟨ph,sh⟩,y,l,u,z,i,j,row,col,far,?_,?_⟩
  · exact row.short hl hp cap pm pn pe pτ hu pa (sq.2.trans one) small ne margin px big shift eq
  exact col.short hl hp cap pm pn pe pτ hu pa (sq.2.trans one) small ne margin px big shift eq

end SquarePacking.WastedSpace.SharpWaste.Gap
