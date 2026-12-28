module

public import SquarePacking.WastedSpace.SharpWaste.Gap.BlockBand
public import SquarePacking.WastedSpace.SharpWaste.Gap.NearLabels
public import SquarePacking.WastedSpace.SharpWaste.Gap.RunBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selecting a common mesh of observed two-interval sections -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Typical ThreeAngles Real Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {p q y l u B H τ : ℝ}

/-- Use any extra test on the same band, such as the bound on the
nearby excluded labels from `near_labels`. A common set T of transverse
labels works at all retained nodes. Clock errors accumulate over the
stride, while the run tests only need to be imposed at observed leaves. -/
theorem RunBand.blocks {a r' σ B' w ε t η E : ℝ} {positive : Bool} {m g k' : ℕ}
    (band : RunBand f R j p q y l u B H τ)
    (sec : ClockSection P δ p x a r' σ B' w ε positive (axis j) y l u)
    (short : ShortSpans P δ p x y l u t η (axis j))
    (start : s ≤ -5) (right : Bool) (pg : 0 < g) (pk : 0 < k') (pw : 0 < w)
    (eq : w * (a / x ^ 12) = 1 / m) (ne : 0 ≤ ε) (ph : 0 < H)
    (pt : 0 < t * (u - l) + η * x ^ 24)
    {ok : ℝ → Prop} (extra : OffLines E ok) (nn : 0 ≤ E)
    (room : g * (k' * w) ≤ u - l) :
    let v := clockShift (axis j) right positive w
    let len := g * (k' * w)
    let width := fun z => (1 - cos p) * spanWidth P (axis j) (f j).flow p y right z
    ∃ (T : Set ℝ) (z : ℝ) (b : ℕ) (X Y : Finset ℕ),
      FixedLabels (f j).flow (f (!j)).flow L H T ∧
      u - l - 2 * len ≤ b * len ∧ b * len ≤ u - l ∧ X ⊆ Finset.range b ∧ Y ⊆ Finset.range b ∧
      len * X.card ≤ 2 * (g * (k' : ℝ) * (ε * x ^ 24) + (g + 1 : ℝ) * (18 * H + E)) ∧
      len * Y.card ≤ 2 * (t * (u - l) + η * x ^ 24) ∧
      BlockSample (Finset.range b) g k' m l u v ε t width
        (fun z => ok z ∧ ObservedRun f R j p q y B H τ T z) z X Y := by
  intro v len width
  obtain ⟨T,ft,V,mv,cv,obs⟩ := band
  obtain ⟨U,mu,cu,eligible⟩ := extra
  have cost : volume (V ∪ U) ≤ ENNReal.ofReal (18 * H + E) := by
    rw [ENNReal.ofReal_add (by positivity) nn]
    exact (measure_union_le ..).trans (add_le_add cv cu)
  have av : |v| = w := by
    unfold v
    rcases clock_sign (axis j) right positive w with e|e <;> simp [e,abs_of_pos pw]
  have nz : v ≠ 0 := abs_pos.mp (av.symm ▸ pw)
  have size : |g * (k' * v)| = len := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg _),av]
  obtain ⟨origin,b,lo,hi,inside⟩ := block_band pg
    (show k' * v ≠ 0 from mul_ne_zero (by positivity) nz) (size.trans_le room)
  obtain ⟨z,_,X,Y,sx,sy,cx,cy,test⟩ := sec.blocks short (f j).flow start right pg pk pw.ne'
    eq ne (by positivity) pt (mv.union mu) cost (Finset.range b) origin inside
  refine ⟨T,z,b,X,Y,ft,by rwa [size] at lo,by rwa [size] at hi,sx,sy,?_,?_,?_⟩
  · rw [← size]
    exact cx
  · rw [← size]
    exact cy
  intro i i'
  obtain ⟨good,long⟩ := test i i'
  refine ⟨fun out => ⟨?_,(good out).2⟩,long⟩
  intro a ha
  obtain ⟨mem,ok⟩ := (good out).1 a ha
  exact ⟨mem,eligible _ (fun h => ok (.inr h)),obs _ mem (fun h => ok (.inl h))⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
