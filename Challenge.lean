module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Improved Lower Bounds and Universal Blichfeldt Non-Sharpness for Radó's Covering Problem

Standalone Lean 4.35.0 challenge for Radó's covering problem on congruent closed Euclidean unit
balls in `ℝ^d`: universal strict non-sharpness of Blichfeldt's 1949 lattice bound for every
dimension `d ≥ 2`, together with explicit covering-ratio records strictly beating the classical
optimal-lattice bounds in `ℝ²` (`A₂`, resolving Dall'Ara–Dumitrescu `arXiv:2604.17509v3`,
Open Problem 2), `ℝ³` (`D₃` FCC), `ℝ⁴` (`D₄` Hurwitz), and `ℝ⁸` (`E₈`).
-/

set_option autoImplicit false

@[expose] public section

namespace RadoDiskCovering

open MeasureTheory Set Finset

/-- Union of closed Euclidean balls of radius `r` centered at `X`. -/
def unionClosedBalls {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ c ∈ X, Metric.closedBall c r

/-- Embed an integer lattice coordinate `z : Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def intVec {d : ℕ} (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun k => (z k : ℝ))

/-- `UnitBallCoveringRatio d c` means that every finite collection of closed unit balls in `ℝ^d`
contains a pairwise-disjoint subcollection whose union occupies at least a fraction `c` of the
total Lebesgue volume of the union. -/
def UnitBallCoveringRatio (d : ℕ) (c : ℝ) : Prop :=
  ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
    ∃ Y ⊆ X,
      (Y : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint (fun x => Metric.closedBall x 1) ∧
      ENNReal.ofReal c * volume (unionClosedBalls X 1) ≤ volume (unionClosedBalls Y 1)

/-- Radó's covering constant `f(B^d)` for congruent closed unit balls in `ℝ^d`. -/
noncomputable def radoUnitBallConstant (d : ℕ) : ℝ :=
  sSup {c : ℝ | UnitBallCoveringRatio d c}

/-- Real-valued `d`-dimensional Lebesgue volume of the closed unit ball `B^d ⊂ ℝ^d`. -/
noncomputable def unitBallVol (d : ℕ) : ℝ :=
  (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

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
  sorry

end RadoDiskCovering
