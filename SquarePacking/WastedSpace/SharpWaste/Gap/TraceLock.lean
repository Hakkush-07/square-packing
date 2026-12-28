module

public import SquarePacking.WastedSpace.SharpWaste.Gap.TraceExceptions
public import SquarePacking.WastedSpace.SharpWaste.Gap.SourceEstimates
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Affine traces from one exceptional area and one local waste bound -/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Gap

open Real Spans

namespace TraceGrid

def traceConstant : ℝ :=
  Classical.choose (return_boxes (ι := ℕ × ℕ))

theorem traceConstant_pos : 0 < traceConstant :=
  (Classical.choose_spec (return_boxes (ι := ℕ × ℕ))).1

private theorem trace_price {d γ W ε Z C : ℝ} (pd : 0 < d) (nw : 0 ≤ W)
    (tol : 0 < ε) (tiny : ε ≤ 1 / 32) (rate : γ ^ 2 * d ≤ 1)
    (off : Z ≤ ε ^ 3 * (d * W)) :
    (16485 * 49 + 202) * ε * (d * W) / d + C + 36 * π * γ ^ 2 * Z ≤
      810000 * ε * W + C := by
  have le : ε ^ 3 ≤ ε := pow_le_of_le_one tol.le (by linarith) (by decide)
  have low : γ ^ 2 * Z ≤ ε * W := by
    have z := off.trans (mul_le_mul_of_nonneg_right le (by positivity))
    linarith only [mul_le_mul_of_nonneg_left z (sq_nonneg γ),
      mul_le_mul_of_nonneg_right rate (by positivity : 0 ≤ ε * W)]
  have eq : (16485 * 49 + 202) * ε * (d * W) / d = (16485 * 49 + 202) * ε * W := by
    field_simp
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left low pi_pos.le,
    mul_le_mul_of_nonneg_right pi_lt_four.le (by positivity : 0 ≤ ε * W),mul_nonneg tol.le nw]

/-- For selected columns on separated leaves the fitting phases and
middle levels are outputs. One area exception E covers both failures
of flatness and low points. Waste is charged on V only once. -/
theorem affine_traces {n : ℕ} {L δ σ γ M e ε α d s W B r : ℝ} {P : Packing (Fin n) L L}
    (G : TransverseFlow (TransportDirection.horizontal.sectionVelocity
      (capVelocity P.pinwheelCompletion δ)) r) (c : ℕ → ℝ)
    (shape : PhaseAngles P δ σ γ) (hl : 0 ≤ L) (hs : δ ≤ slopeCutoffAngle)
    (large : 40 ≤ d) (sign : |s| ≤ d) (small : 196 * |γ| ≤ 1) (rate : γ ^ 2 * d ≤ 1)
    (pm : 0 < M) (pe : 0 < e) (tol : 0 < ε) (tiny : ε ≤ 1 / 32)
    (acc : α ≤ 2 * ε ^ 4) (shift : halfHeight γ ≤ M / e) (fit : M / e ≤ d / 4)
    {J : Finset (ℕ × ℕ)} {Y : ℕ × ℕ → ℝ} (nw : 0 ≤ W)
    (width : (J.card : ℝ) * (16 * d) ≤ W)
    (atCenter : ∀ k ∈ J, Y k = G.position (center d k.2) (c k.1))
    (sep : ∀ k ∈ J, ∀ l ∈ J, k.2 = l.2 → k.1 ≠ l.1 → 14 * d < |Y k - Y l|)
    {V E : Set Point} (mv : MeasurableSet V) (me : MeasurableSet E)
    (board : ∀ k ∈ J, tube d s γ k.2 (Y k) ⊆ rect L L)
    (sub : ∀ k ∈ J, (patch d s γ k.2 (Y k)).outer ⊆ V)
    (flat : ∀ k ∈ J, ∀ z ∈ (patch d s γ k.2 (Y k)).outer, z ∉ E →
      horizontalFlat P.pinwheelCompletion M e α z)
    (live : ∀ k ∈ J, ∀ z ∈ tube d s γ k.2 (Y k), z ∉ E → high P .vertical |γ| z = 1)
    (bad : volume E ≤ ENNReal.ofReal (ε ^ 3 * (d * W) / 14))
    (nb : 0 ≤ B)
    (waste : volume (V ∩ (⋃ j, (P.pinwheelCompletion j).closedTile)ᶜ) ≤ ENNReal.ofReal B)
    (enough : 686 * B ≤ lineThreshold γ * (ε ^ 3 * W)) :
    ∃ w : ℕ × ℕ → ℂ, (∀ k ∈ J, ‖w k‖ = 1) ∧
      (∑ k ∈ J, ∫ t in mask d k.2,
        affineError P.tile (highFrame γ) (w k) (onLeaf G (c k.1) t)) ≤
        810000 * ε * W + traceConstant * (7 * P.waste) := by
  obtain ⟨H,highTiles,lowTiles,mem⟩ := tiles shape
  have pos := shape.1.trans_le shape.2.1
  have angle : |γ| ≤ 1 / 20 := by linarith
  have pd : 0 < d := by linarith
  let Q := fun k : ℕ × ℕ => patch d s γ k.2 (Y k)
  let D := fun k : ℕ × ℕ => tube d s γ k.2 (Y k)
  let R := fun k => E ∩ D k
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top bad
  have fr (k) : volume (R k) ≠ ∞ := measure_ne_top_of_subset inter_subset_left fin
  have miss (k) (hk : k ∈ J) : offHigh P.tile H (D k) ⊆ R k := by
    rintro z ⟨hit,out⟩
    exact ⟨Classical.byContradiction fun h => out (mem z (live k hk z hit h)),hit⟩
  have outer (k) (_ : k ∈ J) : (Q k).outer ⊆ D k := patch_sub sign
  have err : (∑ k ∈ J, volume.real (R k)) ≤ ε ^ 3 * (d * W) / 2 := by
    have base := hole_bound (by positivity : 0 ≤ ε ^ 3 * (d * W) / 14) bad
    apply (exceptions pd sign small sep fin).trans
    rw [measureReal_def]
    linarith only [base]
  have full : (∑ k ∈ J, volume.real (offHigh P.tile H (D k))) ≤ ε ^ 3 * (d * W) :=
    (Finset.sum_le_sum (fun k hk => measureReal_mono (miss k hk) (fr k))).trans
      (err.trans (by linarith [show 0 ≤ ε ^ 3 * (d * W) by positivity]))
  have total : (∑ k ∈ J, (volume.real (offHigh P.tile H (Q k).outer) + volume.real (R k))) ≤
      ε ^ 3 * (d * W) := by
    rw [Finset.sum_add_distrib]
    have pay (k) (hk : k ∈ J) : offHigh P.tile H (Q k).outer ⊆ R k :=
      fun z hz => miss k hk ⟨outer k hk hz.1,hz.2⟩
    exact (add_le_add ((Finset.sum_le_sum fun k hk =>
      measureReal_mono (pay k hk) (fr k)).trans err) err).trans_eq (by ring)
  have fits (k) (hk : k ∈ J) : (Q k).Fits L γ (98 * d) (M / e) :=
    patch_fits large sign small fit (shift.trans fit) (board k hk)
  let a := fun k : ℕ × ℕ => center d k.2 - 48 * d
  let b := fun k : ℕ × ℕ => center d k.2 + 48 * d
  let U := fun k => levels d s (Y k)
  obtain ⟨w,u,unit,atLevel,_,start⟩ :=
    return_sections (A := 49) (T := d * W) (K := 7) hl pos angle highTiles lowTiles
      pm pe tol tiny acc shift J Q R fits (fun _ _ => me.inter (measurable_tube ..))
      (fun k _ => fr k) (fun k hk z hz good =>
        flat k hk z hz (fun bad => good ⟨bad,outer k hk hz⟩))
      ((area pd small width outer).trans_eq (by ring)) total mv sub (by norm_num) nb
      (by positivity) (fun z _ _ => overlap pd sign small sep outer z) waste
      (by linarith only [mul_le_mul_of_nonneg_right enough pd.le]) a b
      (fun k => Y k + 4 * s - d) (fun k => Y k + 4 * s + d) U
      (fun _ _ => rfl) pd (fun _ _ => Subset.rfl)
      (fun _ _ => (show d ≤ 2 * d by linarith).trans (level_size pd.le))
  have slow (z) : |TransportDirection.horizontal.sectionVelocity
      (capVelocity P.pinwheelCompletion δ) z| ≤ 4 * |γ| := shape.slow hl hs δ (.inl rfl) z.swap
  have endpt (k) (hk : k ∈ J) (t) (ht : t ∈ mask d k.2) :
      G.position t (c k.1) ∈ Icc (bottom d s γ (Y k)) (top d s γ (Y k)) := by
    rw [atCenter k hk]
    exact (mask_end G slow sign _ ht).2
  have bounds (k : ℕ × ℕ) := tube_shape large small s (Y k) k.2
  have price := (Classical.choose_spec (return_boxes (ι := ℕ × ℕ))).2 hl pos angle
    shape.2.2.1 hs highTiles lowTiles J a b
    (fun k => bottom d s γ (Y k)) (fun k => top d s γ (Y k)) (fun _ => d)
    (fun k => c k.1) u (fun k => mask d k.2) w G (fun k _ => (bounds k).1)
    (fun k hk => level_inside sign (atLevel k hk)) (fun k _ => (bounds k).2.1)
    (fun k _ => (bounds k).2.2) board
    (fun z => overlap pd sign small sep (Q := D) (fun _ _ => Subset.rfl) z)
    (fun _ _ => measurableSet_Icc) (fun _ _ => mask_inside pd.le) endpt unit pd start
  exact ⟨w,unit,price.trans (trace_price pd nw tol tiny rate full)⟩

end TraceGrid

end SquarePacking.WastedSpace.SharpWaste.Gap
