module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Radó's Covering Problem for Congruent Unit Disks in `ℝ²` and Unit Balls in `ℝ³` / `ℝ^d`

For any finite collection `{B̄(c, 1) : c ∈ X}` of congruent closed unit balls in `ℝ^d`,
`UnitBallCoveringRatio d c` (and its planar specialization `UnitDiskCoveringRatio c` in `ℝ²`)
asserts that there is a pairwise-disjoint subcollection `Y ⊆ X` whose union occupies at least a
fraction `c` of the total Lebesgue measure of the union. Radó's covering constants `f(B²)`
(`radoUnitDiskConstant`) and `f(B^d)` (`radoUnitBallConstant d`) are the suprema of all valid
covering ratios.

In `ℝ²`, Richard Rado (1949, Theorem 10) proved `f(B²) ≥ π / (8 √3) ≈ 0.226725`; improving this
lower bound is Open Problem 2 of Gian Maria Dall'Ara and Adrian Dumitrescu (*Rado's covering
problem for cubes and balls: a survey*, `arXiv:2604.17509v3`, Section 7.2).

In `ℝ³`, the classical Blichfeldt lower bound on the face-centered cubic (FCC / `D₃`) lattice of
minimal spacing `4` (covolume `32 √2`) is `f(B³) ≥ π / (24 √2) ≈ 0.092560`.

This challenge states nineteen theorems across two namespaces:

### Planar unit disks (`RadoDiskCovering`, unchanged from v1.0.0)
1. `unitDiskCoveringRatio_571_2500`: `UnitDiskCoveringRatio (571 / 2500)` (`0.2284`).
2. `rado_1949_bound_lt_571_2500`: `Real.pi / (8 * Real.sqrt 3) < 571 / 2500`.
3. `le_radoUnitDiskConstant_571_2500`: `571 / 2500 ≤ radoUnitDiskConstant`.
4. `rado_unit_disks_beats_1949`: `Real.pi / (8 * Real.sqrt 3) < radoUnitDiskConstant`.
5. `radoUnitDiskConstant_le_quarter`: `radoUnitDiskConstant ≤ 1 / 4`.
6. `unitDiskCoveringRatio_closedBalls_of_pos`: scaling invariance to closed disks of any radius `r > 0`.
7. `unitDiskCoveringRatio_openBalls_of_pos`: open-disk corollary for any radius `r > 0`.

### 3D and general-`d` unit balls (`RadoBallCovering`, added in v2.0.0)
8. `unitBallCoveringRatio_3_symbolic`: `UnitBallCoveringRatio 3 (65267 * Real.pi / (1500625 * Real.sqrt 2))`.
9. `fcc_bound_lt_symbolic`: `Real.pi / (24 * Real.sqrt 2) < 65267 * Real.pi / (1500625 * Real.sqrt 2)`.
10. `le_radoUnitBallConstant_3_symbolic`: `65267 * Real.pi / (1500625 * Real.sqrt 2) ≤ radoUnitBallConstant 3`.
11. `rat_9661_100000_le_symbolic`: `(9661 / 100000 : ℝ) ≤ 65267 * Real.pi / (1500625 * Real.sqrt 2)`.
12. `unitBallCoveringRatio_3_9661_100000`: `UnitBallCoveringRatio 3 (9661 / 100000)` (`0.09661`).
13. `fcc_bound_lt_9661_100000`: `Real.pi / (24 * Real.sqrt 2) < (9661 / 100000 : ℝ)`.
14. `le_radoUnitBallConstant_3_9661_100000`: `(9661 / 100000 : ℝ) ≤ radoUnitBallConstant 3`.
15. `rado_3d_beats_fcc`: `Real.pi / (24 * Real.sqrt 2) < radoUnitBallConstant 3`.
16. `radoUnitBallConstant_3_le_eighth`: `radoUnitBallConstant 3 ≤ 1 / 8`.
17. `radoUnitBallConstant_le_inv_two_pow`: `radoUnitBallConstant d ≤ 1 / (2 : ℝ) ^ d` for all `d ≥ 1`.
18. `unitBallCoveringRatio_closedBalls_of_pos`: scaling invariance to closed balls of any radius `r > 0` in `ℝ^d`.
19. `unitBallCoveringRatio_openBalls_of_pos`: open-ball corollary for any radius `r > 0` in `ℝ^d` (`d ≥ 1`).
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

namespace RadoBallCovering

open MeasureTheory Set Finset
open RadoDiskCovering (unionClosedBalls unionOpenBalls)

/-- `UnitBallCoveringRatio d c` means that every finite collection of closed unit balls in `ℝ^d`
contains a pairwise-disjoint subcollection whose union occupies at least a fraction `c` of the
total volume of the union. -/
def UnitBallCoveringRatio (d : ℕ) (c : ℝ) : Prop :=
  ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
    ∃ Y ⊆ X,
      (Y : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint (fun x => Metric.closedBall x 1) ∧
      ENNReal.ofReal c * volume (unionClosedBalls X 1) ≤ volume (unionClosedBalls Y 1)

/-- Radó's covering constant `f(B^d)` for congruent closed unit balls in `ℝ^d`. -/
noncomputable def radoUnitBallConstant (d : ℕ) : ℝ :=
  sSup {c : ℝ | UnitBallCoveringRatio d c}

/-- **Exact Symbolic 3D Improvement (`f(B³) ≥ 65267 * π / (1500625 * √2)`)**:
Every finite collection of closed unit balls in `ℝ³` contains a pairwise-disjoint subcollection
whose union occupies at least `65267 * π / (1500625 * √2)` (`= (1566408 / 1500625) * (π / (24 √2))`)
of the total union volume. -/
theorem unitBallCoveringRatio_3_symbolic :
    UnitBallCoveringRatio 3 (65267 * Real.pi / (1500625 * Real.sqrt 2)) := by
  sorry

/-- Explicit comparison: `65267 * π / (1500625 * √2)` strictly beats the classical Blichfeldt–FCC
lower bound `π / (24 √2)` by a factor `1566408 / 1500625 > 1.0438`. -/
theorem fcc_bound_lt_symbolic :
    Real.pi / (24 * Real.sqrt 2) < 65267 * Real.pi / (1500625 * Real.sqrt 2) := by
  sorry

/-- Lower bound on the supremum constant `f(B³)`:
`65267 * π / (1500625 * √2) ≤ radoUnitBallConstant 3`. -/
theorem le_radoUnitBallConstant_3_symbolic :
    65267 * Real.pi / (1500625 * Real.sqrt 2) ≤ radoUnitBallConstant 3 := by
  sorry

/-- Explicit rational comparison: `9661 / 100000 ≤ 65267 * π / (1500625 * √2)`. -/
theorem rat_9661_100000_le_symbolic :
    (9661 / 100000 : ℝ) ≤ 65267 * Real.pi / (1500625 * Real.sqrt 2) := by
  sorry

/-- Explicit rational lower bound for 3D congruent unit balls:
`UnitBallCoveringRatio 3 (9661 / 100000)` (`0.09661`). -/
theorem unitBallCoveringRatio_3_9661_100000 :
    UnitBallCoveringRatio 3 (9661 / 100000) := by
  sorry

/-- Explicit rational separation: `π / (24 √2) < 9661 / 100000`. -/
theorem fcc_bound_lt_9661_100000 :
    Real.pi / (24 * Real.sqrt 2) < (9661 / 100000 : ℝ) := by
  sorry

/-- Explicit rational lower bound on `f(B³)`: `9661 / 100000 ≤ radoUnitBallConstant 3`. -/
theorem le_radoUnitBallConstant_3_9661_100000 :
    (9661 / 100000 : ℝ) ≤ radoUnitBallConstant 3 := by
  sorry

/-- **Strict Improvement over Blichfeldt–FCC in `ℝ³`**:
`π / (24 √2) < f(B³)`. -/
theorem rado_3d_beats_fcc :
    Real.pi / (24 * Real.sqrt 2) < radoUnitBallConstant 3 := by
  sorry

/-- Classical upper bound at `d = 3`: `f(B³) ≤ 1 / 8`. -/
theorem radoUnitBallConstant_3_le_eighth :
    radoUnitBallConstant 3 ≤ 1 / 8 := by
  sorry

/-- Classical upper bound on Radó's covering constant in every dimension `d ≥ 1`:
`f(B^d) ≤ 1 / 2^d`. -/
theorem radoUnitBallConstant_le_inv_two_pow (d : ℕ) [NeZero d] :
    radoUnitBallConstant d ≤ 1 / (2 : ℝ) ^ d := by
  sorry

/-- Scaling invariance in every dimension `d`: any valid unit-ball covering ratio `c` holds for
congruent closed balls of any radius `r > 0`. -/
theorem unitBallCoveringRatio_closedBalls_of_pos {d : ℕ} {c r : ℝ} (hr : 0 < r)
    (hc : UnitBallCoveringRatio d c) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ Y ⊆ X,
      (Y : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint (fun x => Metric.closedBall x r) ∧
      ENNReal.ofReal c * volume (unionClosedBalls X r) ≤ volume (unionClosedBalls Y r) := by
  sorry

/-- Open-ball corollary in every dimension `d ≥ 1`: any valid unit-ball covering ratio `c` holds
for congruent open balls of any radius `r > 0`. -/
theorem unitBallCoveringRatio_openBalls_of_pos {d : ℕ} [NeZero d] {c r : ℝ} (hr : 0 < r)
    (hc : UnitBallCoveringRatio d c) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ Y ⊆ X,
      (Y : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint (fun x => Metric.ball x r) ∧
      ENNReal.ofReal c * volume (unionOpenBalls X r) ≤ volume (unionOpenBalls Y r) := by
  sorry

end RadoBallCovering
