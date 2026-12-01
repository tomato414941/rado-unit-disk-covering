# Radó's covering problem for congruent unit disks in `ℝ²` and unit balls in `ℝ³` (Lean 4)

This repository contains a standalone Lean 4.35.0 formalization improving the classical Blichfeldt lattice lower bounds for Radó's covering problem on congruent Euclidean unit balls in both `ℝ²` and `ℝ³`, alongside the classical upper bound `f(B^d) ≤ 1 / 2^d` for every `d ≥ 1`.

In `ℝ²`, it proves

```text
π / (8 √3) < 571 / 2500 = 0.2284 ≤ f(B²) ≤ 1 / 4.
```

In `ℝ³`, it proves

```text
π / (24 √2) < 9661 / 100000 = 0.09661 ≤ 65267 π / (1500625 √2) ≈ 0.096618 ≤ f(B³) ≤ 1 / 8.
```

- **2D background (`RadoDiskCovering`, since v1.0.0):** Richard Rado (*Some covering theorems (I)*, Proc. London Math. Soc. 51 (1949), Theorem 10) established `f(B²) ≥ π / (8 √3) ≈ 0.226725` via Blichfeldt's principle on the hexagonal lattice of minimal spacing `4`. Improving this lower bound is Open Problem 2 in Gian Maria Dall'Ara and Adrian Dumitrescu, *Rado's covering problem for cubes and balls: a survey* ([`arXiv:2604.17509v3`](https://arxiv.org/abs/2604.17509), Section 7.2), and `π / (8 √3)` is cited as the planar state of the art by Chengfei Xie and Gennian Ge ([`arXiv:2608.09744v2`](https://arxiv.org/abs/2608.09744)). The bound `571 / 2500` exceeds `π / (8 √3)` by more than `0.001675` (`+0.738%`) and closes more than `7.19%` of the gap to `1 / 4`.
- **3D background (`RadoBallCovering`, added in v2.0.0):** The classical Blichfeldt lower bound on the densest 3D lattice packing (the face-centered cubic lattice `D₃` scaled to minimal spacing `4`, covolume `32 √2`) is `vol(B³) / (32 √2) = π / (24 √2) ≈ 0.092560` (strictly exceeding Vitali's `1 / 27 ≈ 0.037037`, Xie–Ge's `2 / 35 ≈ 0.057143`, and Dall'Ara–Dumitrescu's `(8 + (5 + 2 √3)^(3/2))⁻¹ ≈ 0.030652`). The exact symbolic bound `65267 π / (1500625 √2) = (1566408 / 1500625) · (π / (24 √2)) ≈ 0.0966176` improves Blichfeldt–FCC by more than `+4.38%` and closes `12.5%` of the gap to `1 / 8`.

## Main statements

For a finite set of centers `X` in `EuclideanSpace ℝ (Fin d)` and a radius `r : ℝ`, define:

- `unionClosedBalls X r = ⋃ c ∈ X, Metric.closedBall c r`
- `unionOpenBalls X r = ⋃ c ∈ X, Metric.ball c r`

A real number `c` satisfies `UnitBallCoveringRatio d c` (and in `ℝ²`, `UnitDiskCoveringRatio c`) if every finite set `X` of centers in `ℝ^d` has a subset `Y ⊆ X` whose closed unit balls are pairwise disjoint and satisfy

```text
ENNReal.ofReal c * volume (unionClosedBalls X 1) ≤ volume (unionClosedBalls Y 1).
```

Radó's covering constants are `radoUnitDiskConstant = sSup {c : ℝ | UnitDiskCoveringRatio c}` and `radoUnitBallConstant d = sSup {c : ℝ | UnitBallCoveringRatio d c}`.

The nineteen compared theorems in `comparator.json` are:

### Planar unit disks (`RadoDiskCovering`, preserved unchanged from v1.0.0)

1. `RadoDiskCovering.unitDiskCoveringRatio_571_2500`: `UnitDiskCoveringRatio (571 / 2500)`.
2. `RadoDiskCovering.rado_1949_bound_lt_571_2500`: `Real.pi / (8 * Real.sqrt 3) < (571 / 2500 : ℝ)`.
3. `RadoDiskCovering.le_radoUnitDiskConstant_571_2500`: `(571 / 2500 : ℝ) ≤ radoUnitDiskConstant`.
4. `RadoDiskCovering.rado_unit_disks_beats_1949`: `Real.pi / (8 * Real.sqrt 3) < radoUnitDiskConstant`.
5. `RadoDiskCovering.radoUnitDiskConstant_le_quarter`: `radoUnitDiskConstant ≤ 1 / 4`.
6. `RadoDiskCovering.unitDiskCoveringRatio_closedBalls_of_pos`: scaling invariance to congruent closed disks of every positive radius `r > 0`.
7. `RadoDiskCovering.unitDiskCoveringRatio_openBalls_of_pos`: open-disk corollary for every positive radius `r > 0`.

### 3D and general-`d` unit balls (`RadoBallCovering`, added in v2.0.0)

8. `RadoBallCovering.unitBallCoveringRatio_3_symbolic`: `UnitBallCoveringRatio 3 (65267 * Real.pi / (1500625 * Real.sqrt 2))`.
9. `RadoBallCovering.fcc_bound_lt_symbolic`: `Real.pi / (24 * Real.sqrt 2) < 65267 * Real.pi / (1500625 * Real.sqrt 2)`.
10. `RadoBallCovering.le_radoUnitBallConstant_3_symbolic`: `65267 * Real.pi / (1500625 * Real.sqrt 2) ≤ radoUnitBallConstant 3`.
11. `RadoBallCovering.rat_9661_100000_le_symbolic`: `(9661 / 100000 : ℝ) ≤ 65267 * Real.pi / (1500625 * Real.sqrt 2)`.
12. `RadoBallCovering.unitBallCoveringRatio_3_9661_100000`: `UnitBallCoveringRatio 3 (9661 / 100000)`.
13. `RadoBallCovering.fcc_bound_lt_9661_100000`: `Real.pi / (24 * Real.sqrt 2) < (9661 / 100000 : ℝ)`.
14. `RadoBallCovering.le_radoUnitBallConstant_3_9661_100000`: `(9661 / 100000 : ℝ) ≤ radoUnitBallConstant 3`.
15. `RadoBallCovering.rado_3d_beats_fcc`: `Real.pi / (24 * Real.sqrt 2) < radoUnitBallConstant 3`.
16. `RadoBallCovering.radoUnitBallConstant_3_le_eighth`: `radoUnitBallConstant 3 ≤ 1 / 8`.
17. `RadoBallCovering.radoUnitBallConstant_le_inv_two_pow`: `radoUnitBallConstant d ≤ 1 / (2 : ℝ) ^ d` for every `d ≥ 1` (`[NeZero d]`).
18. `RadoBallCovering.unitBallCoveringRatio_closedBalls_of_pos`: scaling invariance to congruent closed balls of every positive radius `r > 0` in `ℝ^d`.
19. `RadoBallCovering.unitBallCoveringRatio_openBalls_of_pos`: open-ball corollary for every positive radius `r > 0` in `ℝ^d` (`d ≥ 1`).

### Scope and open questions

This formalization establishes `571 / 2500 ≤ f(B²) ≤ 1 / 4`, `65267 π / (1500625 √2) ≤ f(B³) ≤ 1 / 8`, and `f(B^d) ≤ 1 / 2^d` for all `d ≥ 1`. Determining whether `f(B²) = 1 / 4`, whether `f(B³) < 1 / 8`, and whether `f(B⁴)` strictly beats the classical Blichfeldt–`D₄` Hurwitz lattice bound `π² / 256` remain open outside this repository.

## Repository layout

- `Challenge.lean`: minimal Mathlib-only statement module defining the core predicates and constants and stating all nineteen compared theorems with `sorry`.
- `Solution.lean`: root solution module re-exporting `RadoDiskCovering` and `RadoBallCovering` with complete, sorry-free proofs using only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `RadoDiskCovering.lean` and `RadoDiskCovering/`:
  - `ChallengeDefs.lean`: shared 2D/general-`d` ball-union and 2D covering definitions matching `Challenge.lean`.
  - `Defs.lean`: disjointness, planar disk area, `f(B²) ≤ 1 / 4`, scaling and open-disk corollaries.
  - `ConflictGraph.lean`: standalone finite-graph edge-deletion lemma (`exists_indep_card_add_edges_ge`).
  - `VoronoiShell.lean`: general-dimension Voronoi homothety (`volume_unionClosedBalls_homothety`) and outer-shell bound (`volume_outerShell_le`) in `ℝ^d`.
  - `LatticeCounting.lean`: general-dimension Blichfeldt sum-`lintegral` identity (`lintegral_lattice_count_eq_volume`).
  - `HexagonalLattice.lean`: rotated shrunken hexagonal lattice, shortest-step separation, collision symmetry, and discrete-angle analytic bounds.
  - `MainBound.lean`: parametric 2D covering bound instantiated at `ℓ₀ = 99 / 25`, `M = 100000`, `K = 1000000`.
- `RadoBallCovering.lean` and `RadoBallCovering/`:
  - `ChallengeDefs.lean`: shared general-`d` definitions (`UnitBallCoveringRatio`, `radoUnitBallConstant`) matching `Challenge.lean`.
  - `Defs.lean`: 3D and 4D ball volumes, general-`d` upper bound `f(B^d) ≤ 1 / 2^d`, scaling and open-disk corollaries.
  - `QuaternionRotation.lean`: Hamilton quaternion algebra on `ℝ⁴`, left/right unit-quaternion linear isometries, `quatRotMap`, measure-preserving splitting `ℝ⁴ ≃ᵐ ℝ² × ℝ²`, and exact spherical-cap volume `volume_b4_cap_eq`.
  - `FCCLattice.lean`: shrunken FCC lattice `D₃(s)` (`fccEquiv`), covolume `s³ / √2`, 12 kissing vectors (`fccKissing12`), and exact 1D Tonelli + FTC Voronoi-shell penalty bound (`sum_lintegral_voronoi_capPenalty_le`).
  - `MainBound.lean`: parametric exact 3D bound (`unitBallCoveringRatio_3_of_spacing`), instantiation at `s = 35 / 9`, symbolic bound `65267 π / (1500625 √2)`, rational bound `9661 / 100000`, `rado_3d_beats_fcc`, and `radoUnitBallConstant_3_le_eighth`.
- `comparator.json`: Palomar Comparator configuration for all nineteen theorems.
- `formalization.yaml`: structured provenance, scope, automation, and review metadata (`version: v0.4`).
- `PROOF.md`: self-contained mathematical proof of both the 2D and 3D results with Lean declaration cross-references.

## Proof overview

See [PROOF.md](PROOF.md) for complete mathematical proofs and Lean declaration cross-reference tables.

### Shared general-dimension building blocks

1. **Finite conflict-graph edge deletion (`ConflictGraph.lean`).** If a finite edge cover `E` contains at least one orientation of every colliding pair in `V`, deleting at most one endpoint per edge leaves an independent subset `I ⊆ V` with `|V| ≤ |I| + |E|`.
2. **Voronoi homothety in `ℝ^d` (`VoronoiShell.lean`).** Contracting each tie-broken Borel Voronoi cell `V_i` toward its center `c_i` by `r ∈ [0, 1]` yields `r^d · vol(U₁) ≤ vol(U_r)` and `vol(U₁ \ U_r°) ≤ (1 - r^d) · vol(U₁)`.
3. **Blichfeldt sum-`lintegral` identity (`LatticeCounting.lean`).** Integrating the lattice-point count of a measurable set `S ⊆ ℝ^d` over a fundamental parallelepiped `fundCell L` equals `vol(S)`.

### 2D lower bound (`f(B²) ≥ 571 / 2500`)

Shrink the hexagonal lattice spacing from `4` to `ℓ₀ = 99 / 25`, where `3 ℓ₀² > 16` forces every colliding lattice pair to differ by one of the six shortest lattice vectors. Averaging over `K = 1000000` discrete rotations and grouping radii into `M = 100000` telescoping shells via summation by parts bounds the collision loss by `O((4 - ℓ₀)^(3/2))` against an `Ω(4 - ℓ₀)` density gain, closing at `571 / 2500 = 0.2284`.

### 3D lower bound (`f(B³) ≥ 65267 π / (1500625 √2) ≥ 9661 / 100000`, zero discretization error)

1. **Exact quaternion `B⁴` averaging on `SO(3)` (`QuaternionRotation.lean`).** Nonzero quaternions `q ∈ B⁴ \ {0}` induce rotations `quatRotMap q : ℝ³ → ℝ³`. Left and right multiplication by unit quaternions are linear isometries of `ℝ⁴` preserving `B⁴` and Lebesgue measure; transitivity on `S²` reduces any spherical cap `{q ∈ B⁴ \ {0} | c ≤ ⟨a, quatRotMap q w⟩}` to a north-pole cone slice in `B⁴`. Splitting `ℝ⁴ ≃ᵐ ℝ² × ℝ²` and applying Fubini + a 1D layer-cake integral gives the exact fraction `(1 - c) / 2` with zero trigonometry and zero rotational discretization.
2. **Shrunken FCC lattice `D₃(s)` and undirected edge splitting (`FCCLattice.lean`, `MainBound.lean`).** For `s ∈ (3, 4)` with `s² > 10`, the second FCC shell `s √2` exceeds `4`, so every colliding pair differs by one of the `12` kissing vectors of norm `s`. Splitting the directed collision cover by a lexicographic order on `ℤ³` gives two disjoint conflict-edge covers and hence `2 |V| ≤ 2 α + |E_dir|`.
3. **Exact 1D Tonelli + FTC Voronoi-shell bound (`FCCLattice.lean`).** Writing the rational 3D cap penalty `(9 - (s - r)²) / (4 s r)` on `[s - 3, 1]` as the integral of its nonnegative derivative, swapping integrals by Tonelli, and applying `volume_outerShell_le` bounds the total penalty by the exact rational function `6 * shellPenaltyIntegral s`. Evaluating at `s = 35 / 9` yields `(36 / 35)³ · (65267 / 68040) · (π / (24 √2)) = 65267 π / (1500625 √2) ≥ 9661 / 100000`.

## Prior art and provenance

This package was extracted from `tomato414941/truth-mines` ([`TruthMines/RadoDiskCovering`](https://github.com/tomato414941/truth-mines/tree/381820e8d40190f34695b818655e2ca72e332c8c/TruthMines/RadoDiskCovering) at commit `381820e8d40190f34695b818655e2ca72e332c8c`, and [`TruthMines/RadoBallCovering`](https://github.com/tomato414941/truth-mines/tree/62e0c33b9e1c6a1bb46ab4f566c9cc789fd80652/TruthMines/RadoBallCovering) at commit `62e0c33b9e1c6a1bb46ab4f566c9cc789fd80652`) and ported to Lean 4.35.0 module syntax for Palomar Registry verification.

- Richard Rado (*Some Covering Theorems (I)*, Proc. London Math. Soc. (2) 51 (1949), pp. 232-264, [`doi:10.1112/plms/s2-51.3.232`](https://doi.org/10.1112/plms/s2-51.3.232), Theorem 10) proved `f(B²) ≥ π / (8 √3)`.
- Gian Maria Dall'Ara and Adrian Dumitrescu ([`arXiv:2604.17509v3`](https://arxiv.org/abs/2604.17509), Section 6 and Section 7.2) state improving `f(B²) ≥ π / (8 √3)` as Open Problem 2 and survey higher-dimensional ball covering bounds.
- Chengfei Xie and Gennian Ge ([`arXiv:2608.09744v2`](https://arxiv.org/abs/2608.09744), Theorem 1.4) and Gian Maria Dall'Ara and Adrian Dumitrescu ([`arXiv:2609.25288v2`](https://arxiv.org/abs/2609.25288), Theorem 1.1) prove high-dimensional improvements; at `d = 2` and `d = 3`, their bounds lie below the classical lattice bounds `π / (8 √3)` and `π / (24 √2)`.
- Prior-art checks on 2026-12-01 across arXiv, OpenAlex, Palomar Registry, LeftToSolve, and GitHub issues, repositories, and code found zero hits for any improvement to either `f(B²) ≥ π / (8 √3)` or `f(B³) ≥ π / (24 √2)`, or any Lean 4 formalization thereof. Zero hits cover only those indexed public venues as of 2026-12-01 and do not rule out unpublished work.
- The formalization was developed with AI assistance under human supervision. No independent human mathematical peer review has been performed.

## Building and verifying

Run these commands with Lean `v4.35.0`:

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json --paranoid
```
