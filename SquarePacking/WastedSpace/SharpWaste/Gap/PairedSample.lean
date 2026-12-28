module

public import SquarePacking.WastedSpace.SharpWaste.Gap.PairedSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A repaired sample with both clocks and a separate count of short starts -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Charging Filter Spans Real Typical ThreeAngles Spans.Joint

variable {n : ℕ} {L x s r δ M α N k K J A ρ ξ D h γ Z : ℝ}
    {P : Packing (Fin n) L L}
    {f : Matched P x s r δ M α N k K J A ρ ξ D h γ Z}
    {R : Index f → Work} {j : Bool} {p q S σ η y B H τ : ℝ} {T : Set ℝ}

def sampleLoss (g stride : ℕ) (ε x H E : ℝ) :=
  g * (stride : ℝ) * (ε * x ^ 24) +
    (g + 1 : ℝ) * (18 * H + (E + stride * (ε * x ^ 24)))

def bandWidths (P : Packing (Fin n) L L) {v : Point → ℝ} (G : TransverseFlow v s)
    (j : Bool) (p y z : ℝ) (side : Bool) :=
  (1 - cos p) * spanWidth P (axis j) G p y side z

/-- The second clock is checked from the terminal observation. Both
clocks are available on every surviving fine step. -/
theorem RunBand.paired {a r' B' w ε t E l u : ℝ} {positive : Bool} {m g stride : ℕ}
    (band : RunBand f R j p q y l u B H τ)
    (sec : ClockSection P δ p x a r' σ B' w ε positive (axis j) y l u)
    (short : ShortSpans P δ p x y l u t η (axis j))
    (start : s ≤ -5) (side : Bool) (pg : 0 < g) (pk : 0 < stride) (pw : 0 < w)
    (eq : w * (a / x ^ 12) = 1 / m) (ne : 0 ≤ ε) (ph : 0 < H)
    (pt : 0 < t * (u - l) + η * x ^ 24)
    {ok : ℝ → Prop} (extra : OffLines E ok) (nn : 0 ≤ E)
    (room : 4 * sampleLoss g stride ε x H E + 3 * (g * (stride * w)) < u - l) :
    let v := clockShift (axis j) side positive w
    let len := g * (stride * w)
    let W := bandWidths P (f j).flow j p y
    ∃ (U : Set ℝ) (z : ℝ) (b : ℕ) (X Y : Finset ℕ),
      FixedLabels (f j).flow (f (!j)).flow L H U ∧
      u - l - 2 * len ≤ b * len ∧ b * len ≤ u - l ∧ X ⊆ Finset.range b ∧ Y ⊆ Finset.range b ∧
      X.card < b ∧ len * X.card ≤ 4 * sampleLoss g stride ε x H E + len ∧
      len * Y.card ≤ 2 * (t * (u - l) + η * x ^ 24) ∧
      (∀ i < b, i ∉ X → (0 < i ∧ i - 1 ∉ X) ∨ (i + 1 < b ∧ i + 1 ∉ X)) ∧
      BlockSample (Finset.range b) g stride m l u v ε t (fun z => W z side)
        (fun z => (ok z ∧ ObservedRun f R j p q y B H τ U z) ∧
          BackwardTest l u v ε stride m (fun z => W z (!side)) z) z X Y := by
  intro v len W
  have pl : 0 < len := by unfold len; positivity
  have nl : 0 ≤ sampleLoss g stride ε x H E := by unfold sampleLoss; positivity
  have rev := sec.reverse_test (k := stride) (f j).flow start side eq
  have both := extra.both rev nn (by positivity)
  obtain ⟨U,z,b,X,Y,fix',lo,hi,ix,iy,cx,cy,test⟩ :=
    band.blocks sec short start side pg pk pw eq ne ph pt both (by positivity) (by linarith)
  obtain ⟨Z',_,iz,size,pair,good⟩ := test.repair ix
  have count : len * Z'.card ≤ 4 * sampleLoss g stride ε x H E + len := by
    have le : (Z'.card : ℝ) ≤ 2 * X.card + 1 := by exact_mod_cast size
    change len * X.card ≤ 2 * sampleLoss g stride ε x H E at cx
    linarith only [cx,mul_le_mul_of_nonneg_left le pl.le]
  have live : Z'.card < b := by
    by_contra! le
    change u - l - 2 * len ≤ b * len at lo
    linarith only [room,lo,count,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) pl.le]
  refine ⟨U,z,b,Z',Y,fix',lo,hi,iz,iy,live,count,cy,pair,?_⟩
  intro i hi'
  obtain ⟨pass,long⟩ := good i hi'
  refine ⟨fun out => ⟨?_,(pass out).2⟩,long⟩
  intro j hj
  obtain ⟨mem,⟨ok',back⟩,obs⟩ := (pass out).1 j hj
  exact ⟨mem,⟨ok',obs⟩,back⟩

end SquarePacking.WastedSpace.SharpWaste.Gap
