module

public import RadoDiskCovering.ChallengeDefs

/-!
# Shared Core Definitions for Radó's Covering Problem on Congruent Unit Balls in `ℝ^d`

Core definitions (`RadoBallCovering.UnitBallCoveringRatio`, `RadoBallCovering.radoUnitBallConstant`,
and `RadoLatticeCovering.unitBallVol`) kept with minimal imports (`RadoDiskCovering.ChallengeDefs`,
which imports only `Mathlib.Analysis.InnerProductSpace.PiL2` and
`Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls`) and declarations matching `Challenge.lean`.
-/

set_option autoImplicit false

@[expose] public section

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

end RadoBallCovering

namespace RadoLatticeCovering

open MeasureTheory

/-- The real-valued `m`-dimensional Lebesgue volume of the closed unit ball `B^m ⊂ ℝ^m`. -/
noncomputable def unitBallVol (m : ℕ) : ℝ :=
  (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal

end RadoLatticeCovering
