module

public import SquarePacking.WastedSpace.SharpWaste.SlabData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two-marginal comparison for separated rows

Choose the slab threshold first, then the radius of the two row
fits, then the packing scale. The error tends to zero in units of
waste divided by the square of the angular scale.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste

private theorem pair_error {e T K A C U V N J E R ε : ℝ}
    (pe : 0 < e) (pn : 0 < N) (nt : 0 ≤ T) (nk : 0 ≤ K) (na : 0 ≤ A) (nc : 0 ≤ C)
    (nu : 0 ≤ U) (nv : 0 ≤ V) (nj : 0 ≤ J) (ne : 0 ≤ E)
    (threshold : T * J / N ≤ ε / 2)
    (scale : ((1 + 12 * K) * (C + V) + T * (A + U)) * e ≤ ε / 2)
    (cost : R ≤ V * E / e) {S : ℝ≥0∞}
    (size : S ≤ ENNReal.ofReal (U * E / e ^ 2 + J * E / e ^ 3 / N)) :
    ENNReal.ofReal ((1 + 12 * K) * (C * E / e + R)) +
      ENNReal.ofReal (T * e) * (ENNReal.ofReal (A * E / e ^ 2) + S) ≤
    ENNReal.ofReal (ε * E / e ^ 2) := by
  apply (add_le_add (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl cost) (by positivity : 0 ≤ 1 + 12 * K)))
    (mul_le_mul_right (add_le_add le_rfl size) _)).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_right (add_le_add scale threshold)
    (by positivity : 0 ≤ E / e ^ 2)
  rw [add_halves] at h
  apply le_trans _ (h.trans_eq (mul_div_assoc ..).symm)
  apply le_of_eq
  field_simp
  ring

theorem separated_pairs {α T B ε : ℝ} (ha : 0 < α) (ha' : α ≤ 1 / 4)
    (nt : 0 ≤ T) (hb : 1 ≤ B) (pos : 0 < ε) :
    ∃ H M e₀ : ℝ, 0 < H ∧ 10 ≤ M ∧ 0 < e₀ ∧
      ∀ {n : ℕ} {L : ℝ} (P : Packing (Fin n) L L), 0 ≤ L →
      ∀ {δ e : ℝ}, 0 < δ → δ ≤ slopeCutoffAngle → 0 < e → e ≤ e₀ → H * e ≤ δ / 2 →
      let tile := P.pinwheelCompletion
      let g := fun z => ‖capField tile δ z‖
      let valid := fun z => g z ∈ Icc (3 * α * e) (T * e) ∧ horizontalFlat tile M e α z
      ∀ {μ : Measure (Point × Point)} {D : ℝ≥0∞}, μ.map Prod.fst ≤ D • volume →
        μ.map Prod.snd ≤ D • volume →
      (∀ᵐ z ∂μ, valid z.1 ∧ valid z.2 ∧ z.2.1 = z.1.1 ∧ |z.2.2 - z.1.2| ≤ B / e ^ 2) →
      (∫⁻ z, ENNReal.ofReal |g z.1 - g z.2| ∂μ) ≤
        2 * D * ENNReal.ofReal (ε * P.waste / e ^ 2) := by
  have pb : 0 < B := by linarith
  have nj : 0 ≤ slabFactor B := by unfold slabFactor; positivity
  let N := 1 + T * slabFactor B / (ε / 2)
  have pn : 0 < N := by unfold N; positivity
  have threshold : T * slabFactor B / N ≤ ε / 2 := by
    rw [div_le_iff₀ pn, mul_comm _ N]
    exact (div_le_iff₀ (by positivity : 0 < ε / 2)).mp (le_add_of_nonneg_left zero_le_one)
  obtain ⟨H, U, V, ph, pu, pv, slabs⟩ := slab_data nt pn hb
  let M := max 10 (1 + B * H)
  have hm : 10 ≤ M := le_max_left ..
  let K := max 4 (32 * T)
  have hk : 4 ≤ K := le_max_left ..
  have nk : 0 ≤ K := by linarith
  obtain ⟨A, C, pa, pc, cmp⟩ := packing_pairs hm ha ha' hk (le_max_right 4 (32 * T))
  let F := (1 + 12 * K) * (C + V) + T * (A + U)
  have pf : 0 < F := by unfold F; positivity
  refine ⟨max H (T + α), M, min (1 / 4) (ε / 2 / F),
    ph.trans_le (le_max_left ..), hm, by positivity, ?_⟩
  intro n L P hl δ e hp hs pe he room tile g valid μ D left right data
  obtain ⟨se, small⟩ := le_min_iff.mp he
  have scale : F * e ≤ ε / 2 := (mul_comm ..).trans_le ((le_div_iff₀ pf).mp small)
  obtain ⟨S, R, ms, size, ii, nn, cost, bridge⟩ := slabs P hl hp hs pe se
    ((mul_le_mul_of_nonneg_right (le_max_left ..) pe.le).trans room) (le_max_right ..)
  have hs' : δ ≤ Real.pi / 8 := by unfold slopeCutoffAngle at hs; linarith [Real.pi_pos]
  apply (cmp P hl pe (by linarith) hp hs'
    ((mul_le_mul_of_nonneg_right (le_max_right ..) pe.le).trans room)
    left right ms ii nn ?_).trans
  · exact mul_le_mul_right (pair_error pe pn nt nk pa.le pc.le pu.le pv.le nj
      (P.waste_nonneg hl hl) threshold scale cost size) _
  filter_upwards [data] with z hz
  exact ⟨hz.1, hz.2.1, fun out _ => bridge _ out hz.1.1.2 _ hz.2.2.1 hz.2.2.2⟩

end SquarePacking.WastedSpace.SharpWaste
