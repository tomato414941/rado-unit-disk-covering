module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Radó's Covering Problem for Congruent Unit Disks (`f(B²) ≥ 571 / 2500 > π / (8 √3)`)

For any finite collection `{B̄(c, 1) : c ∈ X}` of congruent closed unit disks in `ℝ²`,
`UnitDiskCoveringRatio c` asserts that there is a pairwise-disjoint subcollection `Y ⊆ X` whose
union occupies at least a fraction `c` of the total planar Lebesgue measure of the union. Radó's
covering constant `f(B²)` (`radoUnitDiskConstant`) is the supremum of all valid covering ratios.

Richard Rado (1949, Theorem 10) proved `f(B²) ≥ π / (8 √3) ≈ 0.226725`. Improving this lower bound
is Open Problem 2 of Gian Maria Dall'Ara and Adrian Dumitrescu (*Rado's covering problem for cubes
and balls: a survey*, `arXiv:2604.17509v3`, Section 7.2).

This challenge states seven theorems:
1. `unitDiskCoveringRatio_571_2500`: `UnitDiskCoveringRatio (571 / 2500)` (`0.2284`).
2. `rado_1949_bound_lt_571_2500`: `Real.pi / (8 * Real.sqrt 3) < 571 / 2500`.
3. `le_radoUnitDiskConstant_571_2500`: `571 / 2500 ≤ radoUnitDiskConstant`.
4. `rado_unit_disks_beats_1949`: `Real.pi / (8 * Real.sqrt 3) < radoUnitDiskConstant`.
5. `radoUnitDiskConstant_le_quarter`: `radoUnitDiskConstant ≤ 1 / 4`.
6. `unitDiskCoveringRatio_closedBalls_of_pos`: scaling invariance to closed disks of any radius `r > 0`.
7. `unitDiskCoveringRatio_openBalls_of_pos`: open-disk corollary for any radius `r > 0`.
-/

set_option autoImplicit false

@[expose] public section

namespace RadoDiskCovering

open MeasureTheory Set Finset

/-- Union of closed Euclidean balls of radius `r` centered at `X`. -/
def unionClosedBalls {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ c ∈ X, Metric.closedBall c r

/-- Union of open Euclidean balls of radius `r` centered at `X`. -/
def unionOpenBalls {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ c ∈ X, Metric.ball c r

/-- A real number `c` is a valid covering ratio for congruent unit disks in `ℝ²` if every finite
collection of closed unit disks admits a pairwise-disjoint subcollection covering at least a
fraction `c` of the total area of the union. -/
def UnitDiskCoveringRatio (c : ℝ) : Prop :=
  ∀ X : Finset (EuclideanSpace ℝ (Fin 2)),
    ∃ Y ⊆ X,
      (Y : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint (fun x => Metric.closedBall x 1) ∧
      ENNReal.ofReal c * volume (unionClosedBalls X 1) ≤ volume (unionClosedBalls Y 1)

/-- Radó's covering constant `f(B²)` for congruent unit disks in `ℝ²`. -/
noncomputable def radoUnitDiskConstant : ℝ :=
  sSup {c : ℝ | UnitDiskCoveringRatio c}

/-- **Main Theorem (`f(B²) ≥ 571 / 2500 = 0.2284`)**:
Every finite collection of closed unit disks in `ℝ²` contains a pairwise-disjoint subcollection
whose union occupies at least `571 / 2500` (`0.2284`) of the total area of the union. -/
theorem unitDiskCoveringRatio_571_2500 : UnitDiskCoveringRatio (571 / 2500) := by
  sorry

/-- Explicit comparison: `571 / 2500 = 0.2284` strictly beats R. Rado's 1949 bound `π / (8 √3)`. -/
theorem rado_1949_bound_lt_571_2500 :
    Real.pi / (8 * Real.sqrt 3) < (571 / 2500 : ℝ) := by
  sorry

/-- Lower bound on the supremum constant `f(B²)`: `571 / 2500 ≤ radoUnitDiskConstant`. -/
theorem le_radoUnitDiskConstant_571_2500 :
    (571 / 2500 : ℝ) ≤ radoUnitDiskConstant := by
  sorry

/-- **Strict Improvement over R. Rado (1949, Theorem 10)**:
`π / (8 √3) < f(B²)`. -/
theorem rado_unit_disks_beats_1949 :
    Real.pi / (8 * Real.sqrt 3) < radoUnitDiskConstant := by
  sorry

/-- Classical upper bound on Radó's covering constant: `f(B²) ≤ 1 / 4`. -/
theorem radoUnitDiskConstant_le_quarter :
    radoUnitDiskConstant ≤ 1 / 4 := by
  sorry

/-- Scaling invariance: any valid unit-disk covering ratio `c` holds for congruent closed disks
of any radius `r > 0`. -/
theorem unitDiskCoveringRatio_closedBalls_of_pos {c r : ℝ} (hr : 0 < r)
    (hc : UnitDiskCoveringRatio c) (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ Y ⊆ X,
      (Y : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint (fun x => Metric.closedBall x r) ∧
      ENNReal.ofReal c * volume (unionClosedBalls X r) ≤ volume (unionClosedBalls Y r) := by
  sorry

/-- Open-disk corollary: any valid unit-disk covering ratio `c` also holds for congruent open
disks of any radius `r > 0`. -/
theorem unitDiskCoveringRatio_openBalls_of_pos {c r : ℝ} (hr : 0 < r)
    (hc : UnitDiskCoveringRatio c) (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ Y ⊆ X,
      (Y : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint (fun x => Metric.ball x r) ∧
      ENNReal.ofReal c * volume (unionOpenBalls X r) ≤ volume (unionOpenBalls Y r) := by
  sorry

end RadoDiskCovering
