module

public import SquarePacking.Piercing.Planar.Periodic.Faces.Triangulation
public import SquarePacking.Piercing.Planar.Periodic.Graph.Ray
public import SquarePacking.Piercing.Planar.Periodic.Faces.SeparationLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The midpoint belongs to just one unoriented edge

Different empty circles separate their chords by an affine functional.
Within one circle, a boundary chord supports all other sites, and any two
diagonals of the chosen fan share the apex.
-/

@[expose] public section

namespace SquarePacking.Piercing.Planar

open HypercubePacking

variable {P : PeriodicCover 2} {c x y z p q w : Point 2} {t s : ℝ}

/-- The midpoint lies strictly inside the empty circle. -/
theorem DTriangle.midpoint_not_marked (f : DTriangle P x y z) :
    Ray.mid x y ∉ marked P := by
  intro hm
  obtain ⟨c, f⟩ := f
  have h := f.first.2 _ hm
  have eq := f.first.eq f.second
  have pos := distanceSq_pos f.ne
  simp only [Ray.mid, distanceSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h eq pos
  linarith only [h, eq, pos]

private theorem side_of_fan (f : Fan P c x y z) (g : Fan P c p q w)
    (hr : ¬ Rim P c p q) :
    Rim P c x y ∨ turn x y p = 0 ∨ turn x y q = 0 := by
  rcases f.rule with ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, h⟩
  · rcases g.rule with ⟨b, _⟩ | ⟨b, _⟩ | ⟨_, h⟩
    · exact .inr (.inl (by rw [← a.unique b]; simp [turn]))
    · exact .inr (.inr (by rw [← a.unique b]; simp [turn]))
    · exact (hr h).elim
  · rcases g.rule with ⟨b, _⟩ | ⟨b, _⟩ | ⟨_, h⟩
    · exact .inr (.inl (by rw [← a.unique b]; simp [turn, mul_comm]))
    · exact .inr (.inr (by rw [← a.unique b]; simp [turn, mul_comm]))
    · exact (hr h).elim
  · exact .inl h

private theorem same_chord (f : Fan P c x y z) (g : Fan P c p q w)
    (hs : 0 < s) (hs' : s < 1)
    (he : (1 - t) • x + t • y = (1 - s) • p + s • q)
    (side : Rim P c x y ∨ turn x y p = 0 ∨ turn x y q = 0) :
    x = p ∧ y = q ∨ x = q ∧ y = p := by
  have h : (1 - s) * turn x y p + s * turn x y q = 0 := by
    calc
      _ = turn x y ((1 - s) • p + s • q) := by
        simp only [turn, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      _ = 0 := by
        rw [← he]
        simp only [turn, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
  have both : (1 - s) * turn x y p = 0 ∧ s * turn x y q = 0 := by
    rcases side with rim | hp | hq
    · exact (add_eq_zero_iff_of_nonneg
        (mul_nonneg (sub_nonneg.mpr hs'.le) (rim _ g.first))
        (mul_nonneg hs.le (rim _ g.second))).mp h
    · simpa [hp] using h
    · simpa [hq] using h
  have endpoint {u : Point 2} (hu : OnEmpty P c u) (hz : turn x y u = 0) :
      x = u ∨ y = u := by
    by_contra! hn
    exact f.first.turn_ne_zero f.second hu f.ne hn.1 hn.2 hz
  have hp := endpoint g.first ((mul_eq_zero.mp both.1).resolve_left (sub_pos.mpr hs').ne')
  have hq := endpoint g.second ((mul_eq_zero.mp both.2).resolve_left hs.ne')
  have hpq := g.ne
  grind

/-- An edge containing the midpoint of another edge has the same two
endpoints. This uses only the two faces and requires no period bound. -/
theorem DTriangle.midpoint_edge (f : DTriangle P x y z) (g : DTriangle P p q w)
    (h : Ray.mid x y ∈ segment ℝ p q) : x = p ∧ y = q ∨ x = q ∧ y = p := by
  rw [segment_eq_image] at h
  obtain ⟨s, ⟨hs, hs'⟩, he⟩ := h
  rcases hs.eq_or_lt with h | hs
  · subst s
    have hm : p = Ray.mid x y := by simpa using he
    exact (f.midpoint_not_marked (hm ▸ g.vertex)).elim
  rcases hs'.eq_or_lt with h | hs'
  · subst s
    have hm : q = Ray.mid x y := by simpa using he
    exact (f.midpoint_not_marked (hm ▸ g.cycle.vertex)).elim
  have eq : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y = (1 - s) • p + s • q := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact he.symm
  obtain ⟨c, f⟩ := f
  obtain ⟨d, g⟩ := g
  by_cases hcd : c = d
  · subst d
    by_cases hr : Rim P c p q
    · have pair := same_chord g f (by norm_num) (by norm_num) eq.symm (.inl hr)
      grind
    · exact same_chord f g hs hs' eq (side_of_fan f g hr)
  · exact no_crossing f.first f.second g.first g.second f.ne g.ne hcd
      (by norm_num) (by norm_num) hs hs' eq

end SquarePacking.Piercing.Planar
