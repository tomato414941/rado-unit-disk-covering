module

public import RadoDiskCovering.MainBound
public import RadoBallCovering.MainBound
public import RadoLatticeCovering.GeneralBound
public import RadoLatticeCovering.D4AndE8

/-!
# End-to-End Assembly of the Palomar Comparator Master Theorem

This module proves the single Palomar Comparator-checked master theorem
`RadoBallCovering.rado_ball_covering_bounds` matching `Challenge.lean` verbatim by assembling the
individual theorems proved in:

- `RadoDiskCovering.MainBound` (`d = 2`, hexagonal `A₂` record `571 / 2500 > π / (8 √3)`),
- `RadoBallCovering.Defs` and `RadoBallCovering.MainBound` (`d = 3`, FCC `D₃` records
  `9661 / 100000 ≤ 65267 π / (1500625 √2)` and general upper bound `f(B^d) ≤ 1 / 2^d`),
- `RadoLatticeCovering.GeneralBound` (universal strict non-sharpness of Blichfeldt's 1949 lattice
  bound for every `d ≥ 2` and every full-rank lattice `L ⊂ ℝ^d`), and
- `RadoLatticeCovering.D4AndE8` (`d = 4` Hurwitz `D₄` record `413 / 10000 > π² / 256` and `d = 8`
  Viazovska `E₈` record `126 / 100000 > π⁴ / 98304`).
-/

set_option autoImplicit false

@[expose] public section

namespace RadoBallCovering

open MeasureTheory Set Finset

/-- **Universal Blichfeldt Non-Sharpness and Explicit Covering-Ratio Records**:
1. For every `d ≥ 2` and every full-rank lattice `L` in `ℝ^d` with minimal nonzero vector length
   `≥ l₁ > 0`, there is a valid covering ratio strictly exceeding Blichfeldt's 1949 lattice bound
   `vol(B^d) / (|det L| * (4 / l₁)^d)` (and hence `f(B^d)` strictly exceeds it).
2. Explicit new covering-ratio records beating the classical optimal-lattice bounds:
   - `d = 2` (`A₂`): `π / (8 √3) < 571 / 2500 ≤ f(B²)`.
   - `d = 3` (`D₃` FCC): `π / (24 √2) < 9661 / 100000 ≤ 65267 π / (1500625 √2) ≤ f(B³)`.
   - `d = 4` (`D₄`): `π² / 256 < 413 / 10000 ≤ f(B⁴)`.
   - `d = 8` (`E₈`): `π⁴ / 98304 < 126 / 100000 ≤ f(B⁸)`.
3. Classical upper bound `f(B^d) ≤ 1 / 2^d` for every `d ≥ 1`. -/
theorem rado_ball_covering_bounds :
    (∀ (d : ℕ), 2 ≤ d →
      ∀ (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (l₁ : ℝ), 0 < l₁ →
        (∀ z : Fin d → ℤ, z ≠ 0 → l₁ ≤ ‖L (intVec z)‖) →
        (∃ c : ℝ,
          unitBallVol d /
              (|LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| *
                (4 / l₁) ^ d) < c ∧
            UnitBallCoveringRatio d c) ∧
        unitBallVol d /
            (|LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| *
              (4 / l₁) ^ d) < radoUnitBallConstant d) ∧
    (UnitBallCoveringRatio 2 (571 / 2500) ∧
      Real.pi / (8 * Real.sqrt 3) < (571 / 2500 : ℝ) ∧
      (571 / 2500 : ℝ) ≤ radoUnitBallConstant 2) ∧
    (UnitBallCoveringRatio 3 (65267 * Real.pi / (1500625 * Real.sqrt 2)) ∧
      UnitBallCoveringRatio 3 (9661 / 100000) ∧
      Real.pi / (24 * Real.sqrt 2) < (9661 / 100000 : ℝ) ∧
      (9661 / 100000 : ℝ) ≤ 65267 * Real.pi / (1500625 * Real.sqrt 2) ∧
      65267 * Real.pi / (1500625 * Real.sqrt 2) ≤ radoUnitBallConstant 3) ∧
    (UnitBallCoveringRatio 4 (413 / 10000) ∧
      Real.pi ^ 2 / 256 < (413 / 10000 : ℝ) ∧
      (413 / 10000 : ℝ) ≤ radoUnitBallConstant 4) ∧
    (UnitBallCoveringRatio 8 (126 / 100000) ∧
      Real.pi ^ 4 / 98304 < (126 / 100000 : ℝ) ∧
      (126 / 100000 : ℝ) ≤ radoUnitBallConstant 8) ∧
    (∀ (d : ℕ), 1 ≤ d → radoUnitBallConstant d ≤ 1 / (2 : ℝ) ^ d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd L l₁ hl₁ hmin
    exact
      ⟨RadoLatticeCovering.exists_unitBallCoveringRatio_gt_blichfeldt hd L hl₁ hmin,
        RadoLatticeCovering.radoUnitBallConstant_gt_blichfeldt hd L hl₁ hmin⟩
  · exact
      ⟨RadoDiskCovering.unitDiskCoveringRatio_571_2500,
        RadoDiskCovering.rado_1949_bound_lt_571_2500,
        RadoDiskCovering.le_radoUnitDiskConstant_571_2500⟩
  · exact
      ⟨RadoBallCovering.unitBallCoveringRatio_3_symbolic,
        RadoBallCovering.unitBallCoveringRatio_3_9661_100000,
        RadoBallCovering.fcc_bound_lt_9661_100000,
        RadoBallCovering.rat_9661_100000_le_symbolic,
        RadoBallCovering.le_radoUnitBallConstant_3_symbolic⟩
  · exact
      ⟨RadoLatticeCovering.unitBallCoveringRatio_4_413_10000,
        RadoLatticeCovering.d4_bound_lt_413_10000,
        RadoLatticeCovering.le_radoUnitBallConstant_4_413_10000⟩
  · exact
      ⟨RadoLatticeCovering.unitBallCoveringRatio_8_126_100000,
        RadoLatticeCovering.e8_bound_lt_126_100000,
        RadoLatticeCovering.le_radoUnitBallConstant_8_126_100000⟩
  · intro d hd
    have : NeZero d := ⟨by omega⟩
    exact RadoBallCovering.radoUnitBallConstant_le_inv_two_pow d

end RadoBallCovering
