module

public import SquarePacking.HypercubePacking.FacetGap
public import SquarePacking.HypercubePacking.SquareExtraction

/-! # Choosing the two free axes of a tile near a coordinate face -/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace SquarePacking.HypercubePacking

variable {m : ℕ}

/-- The physical normal to one of the walls defining the coordinate two-face. -/
def faceNormal (l : Fin m) : Fin (m + 2) := finSumFinEquiv (Sum.inl l)

private def planarAxis (l : Fin 2) : Fin (m + 2) := finSumFinEquiv (Sum.inr l)

private theorem planarAxis_ne_normal (l : Fin 2) (t : Fin m) :
    planarAxis l ≠ faceNormal t := by
  intro h
  cases finSumFinEquiv.injective h

namespace UnitCube

variable (q : UnitCube (m + 2))

private def planarCenter : SquarePacking.Point := (q.center (planarAxis 0), q.center (planarAxis 1))

private theorem face_components :
    q.faceX = q.heightRow (planarAxis 0) ∧ q.faceY = q.heightRow (planarAxis 1) := by
  have basis (j : Fin 2) :
      faceCoordinates m (0, ((Pi.single j (1 : ℝ) : Point 2) 0, (Pi.single j 1 : Point 2) 1)) =
        Pi.single (planarAxis j) 1 := by
    ext k
    obtain ⟨l, rfl⟩ := finSumFinEquiv.surjective k
    rw [faceCoordinates_apply]
    cases l with
    | inl l =>
      change 0 = (Pi.single (planarAxis j) 1 : Point (m + 2)) (faceNormal l)
      simp [(planarAxis_ne_normal j l).symm]
    | inr l => fin_cases l <;> fin_cases j <;> simp [planarAxis]
  constructor
  · unfold faceX heightRow; congr 1; simpa [Pi.single_apply] using basis 0
  · unfold faceY heightRow; congr 1; simpa [Pi.single_apply] using basis 1

private theorem coord_planarCenter (r : Point m) (k : Fin (m + 2)) :
    q.coord (faceCoordinates m (r, q.planarCenter)) k =
      ∑ l, q.heightRow (faceNormal l) k * (r l - q.center (faceNormal l)) := by
  rw [coord, q.frame_apply_eq_sum, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [Pi.sub_apply, faceCoordinates_apply, Sum.elim_inl, Sum.elim_inr]
  simp [Fin.sum_univ_two, planarCenter, planarAxis, faceNormal]

private theorem wall_center_offset {x : ℝ} (hq : q.closedTile ⊆ container (m + 2) x)
    (r : Point m) (hr : r ∈ faceWindow m) (l : Fin m) (j : Fin (m + 2))
    (hj : q.wallHeight (faceNormal l) j ≤ wallTolerance (m + 2)) :
    |r l - q.center (faceNormal l)| ≤ 1 / 3 := by
  have hlow := (q.height_center_bounds hq (faceNormal l)).1
  have hone := q.one_le_sum_abs_heightRow (faceNormal l)
  rw [wallHeight, q.sum_abs_eq_width (faceNormal l) j] at hj
  have hr₁ : 1 / 4 ≤ r l := hr.1 l
  have hr₂ : r l ≤ 3 / 4 := hr.2 l
  rw [abs_le]
  constructor <;> linarith [q.abs_heightRow_le_one (faceNormal l) j,
    q.residualWidth_nonneg (faceNormal l) j, (wallTolerance_small (m + 2)).1]

/-- Small wall heights give distinct inward axes. The two remaining axes
provide an inscribed square, and their projection error is controlled by
any common upper bound on the wall heights. -/
theorem fit_of_wall_heights {x B : ℝ} (hB : 0 ≤ B) (hq : q.closedTile ⊆ container (m + 2) x)
    (r : Point m) (hr : r ∈ faceWindow m) (J : Fin m → Fin (m + 2))
    (hJ : ∀ l, q.wallHeight (faceNormal l) (J l) ≤ wallTolerance (m + 2))
    (hJB : ∀ l, q.wallHeight (faceNormal l) (J l) ≤ B) :
    ∃ (a b : Fin (m + 2)) (c : SquarePacking.Point), a ≠ b ∧
      (∀ k, k ≠ a → k ≠ b → |q.coord (faceCoordinates m (r, c)) k| +
        (1 + 2 * q.centerError r c a b) * (|q.faceX k| + |q.faceY k|) ≤ 1 / 2) ∧
      q.transverseEnergy a b ≤ 1 / 2 ∧ q.transverseEnergy a b ≤ 2 * (m + 2 : ℕ) * B := by
  classical
  let ε := wallTolerance (m + 2)
  let D : ℝ := (m + 2 : ℕ)
  have hε : 0 ≤ ε := (wallTolerance_pos _).le
  have hε₁ : ε ≤ 1 / 100 := (wallTolerance_small _).1
  have hDε : D * ε ≤ 1 / 100 := (wallTolerance_small _).2.1
  have hmε : (m : ℝ) * ε ≤ 1 / 100 :=
    (mul_le_mul_of_nonneg_right (by dsimp [D]; push_cast; linarith : (m : ℝ) ≤ D) hε).trans hDε
  have hres (l) := q.residualWidth_le_wallHeight hq (faceNormal l) (J l)
  have hsmall (l) : q.residualWidth (faceNormal l) (J l) ≤ ε := (hres l).trans (hJ l)
  have hinj : Function.Injective J := by
    intro l t h
    by_contra hne
    have hphys : faceNormal t ≠ faceNormal l := fun he =>
      hne (Sum.inl.inj (finSumFinEquiv.injective he)).symm
    have hcol := q.signed_column_error (faceNormal l) (J l) (faceNormal t) hphys
    rw [h] at hcol
    have hrow := q.one_le_sum_abs_heightRow (faceNormal t)
    rw [q.sum_abs_eq_width _ (J t)] at hrow
    linarith [hsmall l, hsmall t, show q.residualWidth (faceNormal l) (J t) ≤ ε from h ▸ hsmall l]
  let S := Finset.univ.image J
  have hcard : S.card = m := by simp [S, Finset.card_image_of_injective _ hinj]
  have hcomp : Sᶜ.card = 2 := by rw [Finset.card_compl, hcard, Fintype.card_fin]; omega
  obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hcomp
  have hfree (k : Fin (m + 2)) : k ≠ a → k ≠ b → ∃ l, J l = k := by
    intro ha hb
    have h : k ∉ Sᶜ := by simp [hpair, ha, hb]
    simpa [S] using h
  let t (l : Fin m) (k : Fin (m + 2)) :=
    q.heightRow (faceNormal l) k * (r l - q.center (faceNormal l))
  have hcenter (l) := q.wall_center_offset hq r hr l (J l) (hJ l)
  have term (l k) (hk : k ≠ J l) : |t l k| ≤ ε := by
    rw [show |t l k| = |q.heightRow (faceNormal l) k| * |r l - q.center (faceNormal l)| by
      exact abs_mul ..]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((hcenter l).trans (by norm_num))).trans
      ((q.abs_le_residualWidth _ _ _ hk).trans (hsmall l))
  have anyTerm (l k) : |t l k| ≤ 1 / 3 := by
    change |q.heightRow (faceNormal l) k * (r l - q.center (faceNormal l))| ≤ _
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (q.abs_heightRow_le_one _ _)).trans (hcenter l)
  let offset (k : Fin (m + 2)) := |q.coord (faceCoordinates m (r, q.planarCenter)) k|
  have hsum (k) : offset k ≤ ∑ l, |t l k| := by
    dsimp [offset]; rw [q.coord_planarCenter]
    exact Finset.abs_sum_le_sum_abs _ _
  have freeOffset (k : Fin (m + 2)) (hk : k ∈ Sᶜ) : offset k ≤ 1 / 100 := by
    have hn (l : Fin m) : k ≠ J l := fun h =>
      (Finset.mem_compl.mp hk) (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, h.symm⟩)
    have h := Finset.sum_le_sum (s := Finset.univ) fun l _ => term l k (hn l)
    exact (hsum k).trans ((by simpa using h : (∑ l, |t l k|) ≤ (m : ℝ) * ε).trans hmε)
  have selectedOffset (l : Fin m) : offset (J l) ≤ 1 / 3 + 1 / 100 := by
    have ht (s : Fin m) : |t s (J l)| ≤ (if s = l then 1 / 3 else 0) + ε := by
      by_cases hs : s = l
      · simp only [hs, ↓reduceIte]; linarith [anyTerm l (J l)]
      · simpa only [hs, ↓reduceIte, zero_add] using term s _ (hinj.ne (Ne.symm hs))
    have h := Finset.sum_le_sum (s := Finset.univ) fun s _ => ht s
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith only [hsum (J l), h, hmε]
  have hcorr : 1 + 2 * q.centerError r q.planarCenter a b ≤ 2 := by
    have ha := freeOffset a (by simp [hpair])
    have hb := freeOffset b (by simp [hpair])
    change 1 + 2 * (offset a + offset b) ≤ 2
    linarith
  obtain ⟨hX, hY⟩ := q.face_components
  have hxy (l : Fin m) : |q.faceX (J l)| ≤ q.residualWidth (faceNormal l) (J l) ∧
      |q.faceY (J l)| ≤ q.residualWidth (faceNormal l) (J l) := by
    rw [hX, hY]
    exact ⟨q.signed_column_error _ _ _ (planarAxis_ne_normal _ _),
      q.signed_column_error _ _ _ (planarAxis_ne_normal _ _)⟩
  have henergy (T : ℝ) (hT : 0 ≤ T) (hbound : ∀ l, q.residualWidth (faceNormal l) (J l) ≤ T) :
      q.transverseEnergy a b ≤ 2 * D * T := by
    let K : Finset (Fin (m + 2)) := ({a, b} : Finset _)ᶜ
    have ht (k : Fin (m + 2)) (hk : k ∈ K) : q.faceX k ^ 2 + q.faceY k ^ 2 ≤ 2 * T := by
      have hne : k ≠ a ∧ k ≠ b := by simpa [K, not_or] using hk
      obtain ⟨l, rfl⟩ := hfree k hne.1 hne.2
      have sqbound {y : ℝ} (hy : |y| ≤ q.residualWidth (faceNormal l) (J l)) : y ^ 2 ≤ T := by
        have h₁ : |y| ≤ 1 := (hy.trans (hsmall l)).trans (by linarith)
        have h := mul_le_of_le_one_right (abs_nonneg y) h₁
        rw [← sq, sq_abs] at h
        exact h.trans (hy.trans (hbound l))
      linarith only [sqbound (hxy l).1, sqbound (hxy l).2]
    have h := Finset.sum_le_sum ht
    simp only [Finset.sum_const, nsmul_eq_mul] at h
    have hn : (K.card : ℝ) ≤ D := by
      dsimp [D]; exact_mod_cast (K.card_le_univ.trans_eq (Fintype.card_fin _))
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_right hn hT])
  refine ⟨a, b, q.planarCenter, hab, ?_, (henergy ε hε hsmall).trans (by linarith),
    henergy B hB (fun l => (hres l).trans (hJB l))⟩
  intro k ha hb
  obtain ⟨l, rfl⟩ := hfree k ha hb
  have hwidth : |q.faceX (J l)| + |q.faceY (J l)| ≤ 2 * ε := by
    linarith only [(hxy l).1, (hxy l).2, hsmall l]
  have hprod := mul_le_mul hcorr hwidth (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
  change offset (J l) + _ ≤ _
  linarith only [selectedOffset l, hprod, hε₁]

end UnitCube
end SquarePacking.HypercubePacking
