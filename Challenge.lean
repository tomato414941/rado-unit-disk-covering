module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Radó's Covering Problem for Congruent Unit Balls in `ℝ²`, `ℝ³`, `ℝ⁴`, `ℝ⁸`, and General `ℝ^d`

For any finite collection `{B̄(c, 1) : c ∈ X}` of congruent closed unit balls in `ℝ^d`,
`UnitBallCoveringRatio d c` (and its planar specialization `UnitDiskCoveringRatio c` in `ℝ²`)
asserts that there is a pairwise-disjoint subcollection `Y ⊆ X` whose union occupies at least a
fraction `c` of the total Lebesgue measure of the union. Radó's covering constants `f(B²)`
(`radoUnitDiskConstant`) and `f(B^d)` (`radoUnitBallConstant d`) are the suprema of all valid
covering ratios.

In `ℝ²`, Richard Rado (1949, Theorem 10) proved `f(B²) ≥ π / (8 √3) ≈ 0.226725`; improving this
lower bound is Open Problem 2 of Gian Maria Dall'Ara and Adrian Dumitrescu (*Rado's covering
problem for cubes and balls: a survey*, `arXiv:2604.17509v3`, Section 7.2).

In general `ℝ^d` (`d ≥ 2`), rescaling any full-rank lattice `L` (minimal nonzero vector length
`l₁ > 0`, covolume `|det L|`) to minimal spacing `4` and averaging over translates via Blichfeldt's
principle gives `f(B^d) ≥ vol(B^d) / (|det L| * (4 / l₁)^d)`. In particular, the optimal lattice
packings `D₃` (FCC, `d = 3`), `D₄` (Hurwitz, `d = 4`), and `E₈` (`d = 8`) yield the classical lower
bounds `π / (24 √2) ≈ 0.092560`, `π² / 256 ≈ 0.038553`, and `π⁴ / 98304 ≈ 0.0009909`.

This challenge states thirty-one theorems across three namespaces:

### Planar unit disks (`RadoDiskCovering`, unchanged from v1.0.0)
1. `unitDiskCoveringRatio_571_2500`: `UnitDiskCoveringRatio (571 / 2500)` (`0.2284`).
2. `rado_1949_bound_lt_571_2500`: `Real.pi / (8 * Real.sqrt 3) < 571 / 2500`.
3. `le_radoUnitDiskConstant_571_2500`: `571 / 2500 ≤ radoUnitDiskConstant`.
4. `rado_unit_disks_beats_1949`: `Real.pi / (8 * Real.sqrt 3) < radoUnitDiskConstant`.
5. `radoUnitDiskConstant_le_quarter`: `radoUnitDiskConstant ≤ 1 / 4`.
6. `unitDiskCoveringRatio_closedBalls_of_pos`: scaling invariance to closed disks of any radius `r > 0`.
7. `unitDiskCoveringRatio_openBalls_of_pos`: open-disk corollary for any radius `r > 0`.

### 3D and general-`d` unit balls (`RadoBallCovering`, unchanged from v2.0.0)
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

### Universal Blichfeldt non-sharpness, 4D `D₄`, and 8D `E₈` (`RadoLatticeCovering`, added in v3.0.0)
20. `exists_unitBallCoveringRatio_gt_blichfeldt`: for all `d ≥ 2` and every full-rank lattice `L ⊂ ℝ^d`, there exists a valid covering ratio strictly exceeding Blichfeldt's bound `vol(B^d) / (|det L| * (4 / l₁)^d)`.
21. `radoUnitBallConstant_gt_blichfeldt`: `vol(B^d) / (|det L| * (4 / l₁)^d) < radoUnitBallConstant d` for all `d ≥ 2` and every full-rank lattice `L ⊂ ℝ^d`.
22. `unitBallCoveringRatio_4_413_10000`: `UnitBallCoveringRatio 4 (413 / 10000)` (`0.0413`).
23. `d4_bound_lt_413_10000`: `Real.pi ^ 2 / 256 < (413 / 10000 : ℝ)`.
24. `le_radoUnitBallConstant_4_413_10000`: `(413 / 10000 : ℝ) ≤ radoUnitBallConstant 4`.
25. `rado_4d_beats_d4`: `Real.pi ^ 2 / 256 < radoUnitBallConstant 4`.
26. `radoUnitBallConstant_4_le_sixteenth`: `radoUnitBallConstant 4 ≤ 1 / 16`.
27. `unitBallCoveringRatio_8_126_100000`: `UnitBallCoveringRatio 8 (126 / 100000)` (`0.00126`).
28. `e8_bound_lt_126_100000`: `Real.pi ^ 4 / 98304 < (126 / 100000 : ℝ)`.
29. `le_radoUnitBallConstant_8_126_100000`: `(126 / 100000 : ℝ) ≤ radoUnitBallConstant 8`.
30. `rado_8d_beats_e8`: `Real.pi ^ 4 / 98304 < radoUnitBallConstant 8`.
31. `radoUnitBallConstant_8_le_inv_256`: `radoUnitBallConstant 8 ≤ 1 / 256`.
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

/-- Embed an integer lattice coordinate `z : Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def intVec {d : ℕ} (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun k => (z k : ℝ))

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

namespace RadoLatticeCovering

open MeasureTheory
open RadoDiskCovering (intVec)
open RadoBallCovering (UnitBallCoveringRatio radoUnitBallConstant)

/-- The real-valued `m`-dimensional Lebesgue volume of the closed unit ball `B^m ⊂ ℝ^m`. -/
noncomputable def unitBallVol (m : ℕ) : ℝ :=
  (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal

/-- **Universal Non-Sharpness of Blichfeldt's 1949 Bound (Explicit Witness Form)**:
in every dimension `d ≥ 2`, for every full-rank lattice `L` in `ℝ^d` with minimal nonzero vector
length `≥ l₁ > 0`, there exists an explicit covering ratio strictly exceeding Blichfeldt's bound
`vol(B^d) / (|det L| * (4 / l₁)^d)`. -/
theorem exists_unitBallCoveringRatio_gt_blichfeldt {d : ℕ} (hd : 2 ≤ d)
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {l₁ : ℝ} (hl₁ : 0 < l₁)
    (hmin : ∀ z : Fin d → ℤ, z ≠ 0 → l₁ ≤ ‖L (intVec z)‖) :
    ∃ c : ℝ,
      unitBallVol d /
          (|LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| *
            (4 / l₁) ^ d) < c ∧
        UnitBallCoveringRatio d c := by
  sorry

/-- **Universal Non-Sharpness of Blichfeldt's 1949 Bound**:
in every dimension `d ≥ 2`, Radó's covering constant `f(B^d)` strictly exceeds the classical
Blichfeldt lattice bound `vol(B^d) / (|det L| * (4 / l₁)^d)` of EVERY full-rank lattice `L` in
`ℝ^d`. -/
theorem radoUnitBallConstant_gt_blichfeldt {d : ℕ} (hd : 2 ≤ d)
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {l₁ : ℝ} (hl₁ : 0 < l₁)
    (hmin : ∀ z : Fin d → ℤ, z ≠ 0 → l₁ ≤ ‖L (intVec z)‖) :
    unitBallVol d /
        (|LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| *
          (4 / l₁) ^ d) < radoUnitBallConstant d := by
  sorry

/-- **Explicit 4D `D₄` Record (`413 / 10000 = 0.0413`, `+7.12%` over Blichfeldt–`D₄`)**:
every finite collection of closed unit balls in `ℝ⁴` contains a pairwise-disjoint subcollection
covering at least `413 / 10000` of the total union volume. -/
theorem unitBallCoveringRatio_4_413_10000 : UnitBallCoveringRatio 4 (413 / 10000) := by
  sorry

/-- Explicit rational separation in `ℝ⁴`: `π² / 256 < 413 / 10000`. -/
theorem d4_bound_lt_413_10000 : Real.pi ^ 2 / 256 < (413 / 10000 : ℝ) := by
  sorry

/-- Lower bound on `f(B⁴)`: `413 / 10000 ≤ radoUnitBallConstant 4`. -/
theorem le_radoUnitBallConstant_4_413_10000 : (413 / 10000 : ℝ) ≤ radoUnitBallConstant 4 := by
  sorry

/-- **Breaking Blichfeldt–`D₄` in `ℝ⁴`**: `π² / 256 < radoUnitBallConstant 4`. -/
theorem rado_4d_beats_d4 : Real.pi ^ 2 / 256 < radoUnitBallConstant 4 := by
  sorry

/-- Classical upper bound at `d = 4`: `f(B⁴) ≤ 1 / 16`. -/
theorem radoUnitBallConstant_4_le_sixteenth : radoUnitBallConstant 4 ≤ 1 / 16 := by
  sorry

/-- **Explicit 8D `E₈` Record (`126 / 100000 = 0.00126`, `+27.16%` over Blichfeldt–`E₈`)**:
every finite collection of closed unit balls in `ℝ⁸` contains a pairwise-disjoint subcollection
covering at least `126 / 100000` of the total union volume. -/
theorem unitBallCoveringRatio_8_126_100000 : UnitBallCoveringRatio 8 (126 / 100000) := by
  sorry

/-- Explicit rational separation in `ℝ⁸`: `π⁴ / 98304 < 126 / 100000`. -/
theorem e8_bound_lt_126_100000 : Real.pi ^ 4 / 98304 < (126 / 100000 : ℝ) := by
  sorry

/-- Lower bound on `f(B⁸)`: `126 / 100000 ≤ radoUnitBallConstant 8`. -/
theorem le_radoUnitBallConstant_8_126_100000 : (126 / 100000 : ℝ) ≤ radoUnitBallConstant 8 := by
  sorry

/-- **Breaking Blichfeldt–`E₈` in `ℝ⁸`**: `π⁴ / 98304 < radoUnitBallConstant 8`. -/
theorem rado_8d_beats_e8 : Real.pi ^ 4 / 98304 < radoUnitBallConstant 8 := by
  sorry

/-- Classical upper bound at `d = 8`: `f(B⁸) ≤ 1 / 256`. -/
theorem radoUnitBallConstant_8_le_inv_256 : radoUnitBallConstant 8 ≤ 1 / 256 := by
  sorry

end RadoLatticeCovering
