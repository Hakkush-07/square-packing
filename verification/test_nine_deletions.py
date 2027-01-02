"""Small regression cases for the nine-deletion accounting and transfers."""

from collections import Counter
from dataclasses import replace
from pathlib import Path
import runpy
import unittest


driver = runpy.run_path(str(Path(__file__).parent / "external/nine-deletions/verify.py"))
Table = driver["Table"]


class NineDeletions(unittest.TestCase):
    def test_physical_points_and_orbit_representatives(self):
        # Near the centre all four physical images receive their own weight.
        # The side-25 test conservatively uses only one image in each orbit.
        for k, count in ((17, 4), (25, 1)):
            c = 20*k
            keys = list(driver["support"](k, (c, c, c, c, 0, 1)))
            self.assertEqual(keys.count((5*k-1, 5*k)), count)

    def test_slope_range_is_needed_outside_the_disk(self):
        # From (5,5), the point (5.6,5) lies inside at 45 degrees but outside
        # at zero tilt. The enclosing slope interval must be checked in full.
        centre = (200, 200, 200, 200)
        support = driver["support"]
        self.assertIn((50, 56), support(19, (*centre, 128, 128)))
        self.assertNotIn((50, 56), support(19, (*centre, 0, 128)))
        self.assertNotIn((50, 56), support(23, (*centre, 0, 0)))

    def test_corner_preserves_shifts_weights_and_threshold(self):
        row = (10, 170, 190, (0,)*14, 3)
        old = Table(21, 1 << 24, (0, 170, 190, 210), Counter([row]), 480, 100)
        new = replace(old, k=22, ends=(0, 170, 190, 220))
        inherit = driver["inherit"]
        self.assertEqual(inherit(old, new, {(1, 19): 7, (1, 20): 8}), {(1, 19): 7})
        shifted = (*row[:3], (1,)+(0,)*13, 3)
        for bad in (replace(new, rows=Counter([shifted])), replace(new, need=101),
                    replace(new, ends=(0, 170, 220))):
            with self.assertRaises(ValueError):
                inherit(old, bad, {})

    def test_symmetrize_after_expanding_old_images(self):
        old = Table(25, 1 << 24, (), Counter(), 0, 100)
        transfer = driver["transfer"]
        # On side 24 two different old orbits coalesce. Charge their maximum.
        self.assertEqual(transfer(old, {(115, 115): 3, (125, 125): 5}, 24), (0, 4*5))
        # On side 26 the larger corner needs the reflected points at 13.4.
        self.assertEqual(transfer(old, {(116, 116): 7}, 26), (0, (4+8+4)*7))

    def test_transferred_segments_merge_only_with_matching_shifts(self):
        # At side 24 the old copy on [250,260] reflects to [220,230].
        # Each resulting orbit has four horizontal and four vertical images.
        shift = tuple(range(14))
        row = (100, 220, 230, shift, 3)
        other = (100, 240, 250, shift, 5)
        table = Table(25, 1 << 24, (), Counter([row, other]), 0, 100)
        transfer = driver["transfer"]
        self.assertEqual(transfer(table, {}, 24), (8*10*(5+5), 0))
        changed = (100, 240, 250, shift[::-1], 5)
        table = replace(table, rows=Counter([row, changed]))
        self.assertEqual(transfer(table, {}, 24), (8*10*(3+5+5), 0))

    def test_missing_or_underfunded_demand_fails(self):
        table = Table(17, 1 << 24, (), Counter(), 0, 100)
        header = f"case 17 0 0 {20 << 24} 100 {1 << 50} 1 1 0"
        demand = "rect 200 200 200 200 1 2 7"
        end = "end 1 1 0 1 1 0"
        for lines in ([header, demand], [header, end], [header, demand, end]):
            with self.assertRaises(ValueError):
                driver["check_coverage"](table, {(50, 50): 6}, lines)

    def test_equal_mass_does_not_exclude_a_packing(self):
        with self.assertRaisesRegex(ValueError, "mass test failed"):
            driver["compare"](17, 0, 280, 1)

    def test_strict_mass_still_has_to_match_the_lean_budget(self):
        line, points, need = driver["budget"](17)
        with self.assertRaisesRegex(ValueError, "disagrees with Lean budget"):
            driver["compare"](17, line, points-1, need)
