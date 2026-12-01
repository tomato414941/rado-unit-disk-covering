# Radó's covering problem for congruent unit disks in Lean 4

This repository contains a standalone Lean 4.35.0 formalization improving Richard Rado's 1949 lower bound on the planar unit-disk covering constant `f(B²)`. It proves

```text
π / (8 √3) < 571 / 2500 = 0.2284 ≤ f(B²) ≤ 1 / 4.
```

Rado (*Some covering theorems (I)*, Proc. London Math. Soc. 51 (1949), Theorem 10) established `f(B²) ≥ π / (8 √3) ≈ 0.226725` by applying Blichfeldt's principle to a hexagonal lattice of minimal spacing `4`. Improving this lower bound is Open Problem 2 in Gian Maria Dall'Ara and Adrian Dumitrescu, *Rado's covering problem for cubes and balls: a survey* ([`arXiv:2604.17509v3`](https://arxiv.org/abs/2604.17509), Section 7.2), and `π / (8 √3)` is also cited as the planar state of the art by Chengfei Xie and Gennian Ge ([`arXiv:2608.09744v2`](https://arxiv.org/abs/2608.09744)). The bound `571 / 2500` exceeds `π / (8 √3)` by more than `0.001675` (`+0.738%`) and closes more than `7.19%` of the remaining gap to `1 / 4`.

## Main statements

For a finite set of centers `X` in `EuclideanSpace ℝ (Fin d)` and a radius `r : ℝ`, define:

- `unionClosedBalls X r = ⋃ c ∈ X, Metric.closedBall c r`
- `unionOpenBalls X r = ⋃ c ∈ X, Metric.ball c r`

A real number `c` satisfies `UnitDiskCoveringRatio c` if every finite set `X` of centers in `ℝ²` has a subset `Y ⊆ X` whose closed unit disks are pairwise disjoint and satisfy

```text
ENNReal.ofReal c * volume (unionClosedBalls X 1) ≤ volume (unionClosedBalls Y 1).
```

Radó's covering constant for congruent unit disks is `radoUnitDiskConstant = sSup {c : ℝ | UnitDiskCoveringRatio c}`.

The seven compared theorems in `comparator.json` are:

1. `RadoDiskCovering.unitDiskCoveringRatio_571_2500`: `UnitDiskCoveringRatio (571 / 2500)`.
2. `RadoDiskCovering.rado_1949_bound_lt_571_2500`: `Real.pi / (8 * Real.sqrt 3) < (571 / 2500 : ℝ)`.
3. `RadoDiskCovering.le_radoUnitDiskConstant_571_2500`: `(571 / 2500 : ℝ) ≤ radoUnitDiskConstant`.
4. `RadoDiskCovering.rado_unit_disks_beats_1949`: `Real.pi / (8 * Real.sqrt 3) < radoUnitDiskConstant`.
5. `RadoDiskCovering.radoUnitDiskConstant_le_quarter`: `radoUnitDiskConstant ≤ 1 / 4`.
6. `RadoDiskCovering.unitDiskCoveringRatio_closedBalls_of_pos`: any valid `UnitDiskCoveringRatio c` holds for congruent closed disks of every positive radius `r > 0`.
7. `RadoDiskCovering.unitDiskCoveringRatio_openBalls_of_pos`: any valid `UnitDiskCoveringRatio c` holds for congruent open disks of every positive radius `r > 0`.

### Scope and open questions

This formalization establishes the bracket `571 / 2500 ≤ f(B²) ≤ 1 / 4` for congruent disks in `ℝ²`. Determining whether `f(B²) = 1 / 4` (which follows from the Bereg, Dumitrescu, and Jiang conjecture `F(B²) = 1 / 4` for arbitrary-radius disks) and improving the classical FCC lower bound `π / (24 √2)` in `ℝ³` remain open outside this repository.

## Repository layout

- `Challenge.lean`: minimal Mathlib-only statement module defining `unionClosedBalls`, `unionOpenBalls`, `UnitDiskCoveringRatio`, `radoUnitDiskConstant`, and the seven compared theorems with `sorry`.
- `Solution.lean`: root solution module re-exporting `RadoDiskCovering` with complete, sorry-free proofs using only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `RadoDiskCovering.lean`: library root re-exporting all seven submodules.
- `RadoDiskCovering/ChallengeDefs.lean`: shared core definitions matching `Challenge.lean` with identical minimal imports.
- `RadoDiskCovering/Defs.lean`: disjointness characterization (`disjoint_closedBall_one_iff`), planar disk volume (`volume_closedBall_two`, `volume_closedBall_two_one`), classical upper bound `f(B²) ≤ 1 / 4` (`unitDiskCoveringRatio_le_quarter`, `radoUnitDiskConstant_le_quarter`), and scaling and open-disk corollaries.
- `RadoDiskCovering/ConflictGraph.lean`: standalone finite-graph edge-deletion lemma (`exists_indep_card_add_edges_ge`).
- `RadoDiskCovering/VoronoiShell.lean`: general-dimension Voronoi homothety theorem (`volume_unionClosedBalls_homothety`) and outer-shell measure bound (`volume_outerShell_le`) in `ℝ^d`.
- `RadoDiskCovering/LatticeCounting.lean`: general-dimension Blichfeldt sum-`lintegral` identity (`lintegral_lattice_count_eq_volume`) for any continuous linear equivalence on `ℝ^d`.
- `RadoDiskCovering/HexagonalLattice.lean`: rotated hexagonal lattice `hexEquiv`, exact determinant `(√3 / 2) ℓ²`, shortest-step separation for `16 < 3 ℓ²` (`hex_close_pair_is_posStep`), Borel collision sets with translation symmetry (`volume_collisionSet_neg`), discrete-angle interval counting (`card_cos_ge_cos_le`), cosine Taylor bound (`cos_alpha_le`), and telescoping sum bounds (`sum_sqrt_le`, `sum_by_parts_shells`).
- `RadoDiskCovering/MainBound.lean`: general parametric `(M, K)` covering theorem (`unitDiskCoveringRatio_of_param`) and instantiation at `ℓ₀ = 99 / 25`, `M = 100000`, `K = 1000000` proving `unitDiskCoveringRatio_571_2500`, `rado_1949_bound_lt_571_2500`, `le_radoUnitDiskConstant_571_2500`, and `rado_unit_disks_beats_1949`.
- `comparator.json`: Palomar Comparator configuration.
- `formalization.yaml`: structured provenance, scope, automation, and review metadata (`version: v0.4`).
- `PROOF.md`: self-contained mathematical proof with Lean declaration cross-references.

## Proof overview

See [PROOF.md](PROOF.md) for the complete mathematical argument and Lean declaration cross-reference table.

1. **Shrunken hexagonal lattice and edge deletion.** Shrink the hexagonal lattice spacing from `4` to `ℓ₀ = 99 / 25 = 3.96`. Because `3 ℓ₀² = 29403 / 625 > 16`, two distinct lattice points in `U = unionClosedBalls X 1` whose closest Voronoi centers lie at distance at most `2` must differ by one of the six shortest lattice vectors `±w_k(θ)`. Deleting one endpoint per colliding edge leaves a pairwise-disjoint disk family of size at least `|V| - |E|` (`exists_indep_card_add_edges_ge`).
2. **Voronoi homothety in `ℝ^d`.** Each tie-broken Borel Voronoi cell `voronoiCell c i` is star-shaped around `c i`, so contracting toward `c i` by `r ∈ [0, 1]` proves `r^d * volume U ≤ volume (unionClosedBalls X r)` (`volume_unionClosedBalls_homothety`) and bounds every outer shell `U \ unionOpenBalls X r` by `(1 - r^d) * volume U` (`volume_outerShell_le`).
3. **Discrete rotation averaging and telescoping shells.** Averaging over `K = 1000000` equally spaced lattice rotations turns the expected collision count via Blichfeldt's identity (`lintegral_lattice_count_eq_volume`) and translation symmetry (`volume_collisionSet_neg`) into an integral over `6 K` directions. Collisions occur only in the outer shell of width `ε₀ = 4 - ℓ₀ = 1 / 25` and inside an angular cone of half-width `O(√ε₀)`, giving an `O(ε₀^(3/2))` collision loss against an `Ω(ε₀)` lattice density gain. Grouping radii into `M = 100000` shells and summing by parts closes the bound at `571 / 2500 = 0.2284`.

## Prior art and provenance

This package was extracted from [tomato414941/truth-mines](https://github.com/tomato414941/truth-mines/tree/381820e8d40190f34695b818655e2ca72e332c8c/TruthMines/RadoDiskCovering) (commit `381820e8d40190f34695b818655e2ca72e332c8c`) and ported to Lean 4.35.0 module syntax for Palomar Registry verification.

- Richard Rado (*Some Covering Theorems (I)*, Proc. London Math. Soc. (2) 51 (1949), pp. 232-264, [`doi:10.1112/plms/s2-51.3.232`](https://doi.org/10.1112/plms/s2-51.3.232), Theorem 10) proved `f(B²) ≥ π / (8 √3)`.
- Gian Maria Dall'Ara and Adrian Dumitrescu ([`arXiv:2604.17509v3`](https://arxiv.org/abs/2604.17509), Section 7.2) state improving `f(B²) ≥ π / (8 √3)` as Open Problem 2.
- Chengfei Xie and Gennian Ge ([`arXiv:2608.09744v2`](https://arxiv.org/abs/2608.09744)) and Dall'Ara and Dumitrescu ([`arXiv:2609.25288v2`](https://arxiv.org/abs/2609.25288), Theorem 1.1) improve high-dimensional bounds; Theorem 1.1 of `arXiv:2609.25288v2` yields `(4 + 5 + 2 √3)⁻¹ ≈ 0.0802` at `d = 2`.
- A prior-art check on 2026-12-01 across arXiv, OpenAlex, Palomar Registry, LeftToSolve, and GitHub issues, repositories, and code found zero hits for any improvement to Rado's 1949 bound `f(B²) ≥ π / (8 √3)` or any Lean 4 formalization of it. Zero hits cover only those indexed public venues as of 2026-12-01 and do not rule out unpublished work.
- The upstream formalization underwent an independent cross-vendor automated audit before packaging. No independent human mathematical peer review has been performed.

## Building and verifying

Run these commands with Lean `v4.35.0`:

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json --paranoid
```
