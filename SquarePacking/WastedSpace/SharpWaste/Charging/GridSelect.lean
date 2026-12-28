module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Band
public import SquarePacking.WastedSpace.SharpWaste.Charging.Endpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sampling a finite band of the two grids

The same upper tile is used by the two slots adjacent to it.  The
left padding includes one extra upper tile for the first slot.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace SquarePacking.WastedSpace.SharpWaste.Charging

variable {ι : Type*} {tile : ι → UnitSquare} {d : TransportDirection}
    {A : Finset ι} {a b t B ρ h p D M L η δ : ℝ} {i j k : ℤ}
    {f g : ℤ → ι} {w : ℝ → ℝ}

def Pick (tile : ι → UnitSquare) (d : TransportDirection) (A : Finset ι)
    (h y B : ℝ) (i j : ℤ) (f : ℤ → ι) :=
  ∀ k ∈ Finset.Icc i j, f k ∈ A ∧ |transverse tile d 1 (f k) - (h + k)| ≤ B ∧
    |level tile d (f k) - y| ≤ B

structure PairRows (tile : ι → UnitSquare) (d : TransportDirection) (a D t B ρ h p : ℝ)
    (i j : ℤ) (f g : ℤ → ι) : Prop where
  pos : 0 < ρ
  spacing : p ∈ Icc ρ (1 - ρ)
  band : Band a D h i j
  low : ∀ k ∈ Finset.Icc i j, |transverse tile d 1 (f k) - (h + k)| ≤ B ∧
    |level tile d (f k) - (t - 1 / 2)| ≤ B
  high : ∀ k ∈ Finset.Icc (i - 1) j, |transverse tile d 1 (g k) - (h + p + k)| ≤ B ∧
    |level tile d (g k) - (t + 1 / 2)| ≤ B
  lower : ChordRow tile d f (Finset.Icc i j) (fun k => h + k - a) a D (t - 1 / 2) (2 * B)
  upper : ChordRow tile d g (Finset.Icc i j) (fun k => h + k - a) a D (t + 1 / 2) (2 * B)
  extra : (∑ k ∈ Finset.Icc (i - 1) j, (tile (g k)).inclination) ≤ 2 * B

namespace Pick

variable (P : Pick tile d A h t B i j f)
include P

theorem once (tiny : B ≤ 1 / 64) : Set.InjOn f (Finset.Icc i j) := by
  intro k hk l hl eq
  have x := (P k hk).2.1
  rw [eq] at x
  have y := (P l hl).2.1
  have u : (k : ℝ) < l + (1 : ℝ) := by linarith [abs_le.mp x, abs_le.mp y]
  have v : (l : ℝ) < k + (1 : ℝ) := by linarith [abs_le.mp x, abs_le.mp y]
  have a : k < l + 1 := by exact_mod_cast u
  have b : l < k + 1 := by exact_mod_cast v
  omega

theorem cost (tiny : B ≤ 1 / 64) (total : (∑ l ∈ A, (tile l).inclination) ≤ 2 * B) :
    (∑ k ∈ Finset.Icc i j, (tile (f k)).inclination) ≤ 2 * B := by
  classical
  apply le_trans _ total
  exact Finset.sum_le_sum_of_injOn f (P.once tiny)
    (Finset.image_subset_iff.mpr fun k hk => (P k hk).1) (fun _ _ => le_rfl)
    (fun _ _ _ => UnitSquare.inclination_nonneg _)

theorem chord {z : ℝ} (T : Band a D z i j) (tiny : B ≤ 1 / 64)
    (total : (∑ l ∈ A, (tile l).inclination) ≤ 2 * B) (off : |h - z| + B ≤ 1) :
    ChordRow tile d f (Finset.Icc i j) (fun k => z + k - a) a D t (2 * B) := by
  have n : 0 ≤ B := (abs_nonneg _).trans (P i (Finset.left_mem_Icc.mpr T.order)).2.1
  refine ⟨P.once tiny, P.cost tiny total, fun k hk => (P k hk).2.2.trans (by linarith), ?_,
    h + i - B - 1 / 2, h + j + B + 1 / 2, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have v : |h - z| ≤ 1 - B := by linarith
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp (P k hk).2.1, abs_le.mp v]
  · linarith [show (i : ℝ) ≤ j by exact_mod_cast T.order]
  · linarith [T.first.2,(abs_le.mp (show |h - z| ≤ 1 by linarith)).2]
  · linarith [T.last.1,(abs_le.mp (show |h - z| ≤ 1 by linarith)).1]
  · rw [T.size]; linarith
  intro k hk
  obtain ⟨u,v⟩ := Finset.mem_Icc.mp hk
  constructor <;> linarith [abs_le.mp (P k hk).2.1,
    show (i : ℝ) ≤ k by exact_mod_cast u, show (k : ℝ) ≤ j by exact_mod_cast v]

end Pick

theorem Grids.pair (G : Grids (transverse tile d 1) (level tile d)
    (fun k => (tile k).inclination) A (a + 2) (b - 2) t ρ B h p)
    (pr : 0 < ρ) (tiny : B ≤ 1 / 64) (small : B ≤ ρ) (wide : 12 ≤ D) (room : a + D ≤ b) :
    ∃ i j f g, PairRows tile d a D t B ρ h p i j f g := by
  classical
  obtain ⟨i,j,T⟩ := band_exists a h wide
  let : Nonempty ι := ⟨(G.lower i ⟨by linarith [T.first.1], by linarith [T.first.2]⟩).choose⟩
  have pick {y z : ℝ} {l : ℤ}
      (gr : Grid (transverse tile d 1) (level tile d) A (a + 2) (b - 2) z y B)
      (lo : a + 3 ≤ z + l) (hi : z + j ≤ b - 3) : ∃ f, Pick tile d A z y B l j f := by
    have ex (k : ℤ) (hk : k ∈ Finset.Icc l j) := gr k (by
      obtain ⟨u,v⟩ := Finset.mem_Icc.mp hk
      constructor <;> linarith [show (l : ℝ) ≤ k by exact_mod_cast u,
        show (k : ℝ) ≤ j by exact_mod_cast v])
    choose! f hf using ex
    exact ⟨f,hf⟩
  obtain ⟨f,F⟩ := pick (l := i) G.lower (by linarith [T.first.1]) (by linarith [T.last.2])
  obtain ⟨g,H⟩ := pick (l := i - 1) G.upper (by push_cast; linarith [T.first.1,G.spacing.1])
    (by linarith [T.last.2,G.spacing.2])
  have H' : Pick tile d A (h + p) (t + 1 / 2) B i j g := fun k hk =>
    H k (Finset.Icc_subset_Icc (by omega) le_rfl hk)
  exact ⟨i,j,f,g,pr,G.spacing,T,fun k m => (F k m).2,fun k m => (H k m).2,
    F.chord T tiny G.total (by simp; linarith),
    H'.chord T tiny G.total (by
      rw [add_sub_cancel_left, abs_of_pos (pr.trans_le G.spacing.1)]
      linarith [G.spacing.2]), H.cost tiny G.total⟩

end SquarePacking.WastedSpace.SharpWaste.Charging
