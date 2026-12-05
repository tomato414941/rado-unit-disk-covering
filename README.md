# Radó's covering problem for congruent unit balls in `ℝ²`, `ℝ³`, `ℝ⁴`, `ℝ⁸`, and general `ℝ^d` (Lean 4)

This repository contains a standalone Lean 4.35.0 formalization of Radó's covering problem for congruent Euclidean unit balls, unified in the single Palomar Comparator-checked master theorem `RadoDiskCovering.rado_ball_covering_bounds` in `Challenge.lean` (with all thirty-one individual theorems preserved in the solution library modules). It proves that Blichfeldt's 1949 lattice lower bound is never sharp for any full-rank lattice in any dimension `d ≥ 2`, establishes explicit shrunken-lattice improvements over the classical optimal-lattice bounds in `ℝ²`, `ℝ³`, `ℝ⁴`, and `ℝ⁸`, and proves the classical upper bound `f(B^d) ≤ 1 / 2^d` for every `d ≥ 1`.

```text
Universal (∀ d ≥ 2, ∀ lattice L ⊂ ℝ^d with minimal nonzero length ≥ l₁ > 0):
  vol(B^d) / (|det L| * (4 / l₁)^d) < f(B^d) ≤ 1 / 2^d

d = 2 (hexagonal A₂):  π / (8 √3)   < 571 / 2500   = 0.2284   ≤ f(B²) ≤ 1 / 4
d = 3 (FCC D₃):        π / (24 √2)  < 9661 / 100000 ≤ 65267 π / (1500625 √2) ≤ f(B³) ≤ 1 / 8
d = 4 (Hurwitz D₄):    π² / 256     < 413 / 10000  = 0.0413   ≤ f(B⁴) ≤ 1 / 16
d = 8 (Viazovska E₈):  π⁴ / 98304   < 126 / 100000 = 0.00126  ≤ f(B⁸) ≤ 1 / 256
```

- **2D (`RadoDiskCovering`, since v1.0.0).** Richard Rado (*Some covering theorems (I)*, Proc. London Math. Soc. 51 (1949), Theorem 10) proved `f(B²) ≥ π / (8 √3) ≈ 0.226725` via Blichfeldt's principle on the hexagonal lattice of minimal spacing `4`. Improving this bound is Open Problem 2 in Gian Maria Dall'Ara and Adrian Dumitrescu, *Rado's covering problem for cubes and balls: a survey* ([`arXiv:2604.17509v3`](https://arxiv.org/abs/2604.17509), Section 7.2). The bound `571 / 2500` exceeds `π / (8 √3)` by `+0.738%` and closes `7.19%` of the gap to `1 / 4`.
- **3D (`RadoBallCovering`, since v2.0.0).** Blichfeldt's bound on the densest 3D lattice packing (FCC `D₃` at spacing `4`, covolume `32 √2`) is `π / (24 √2) ≈ 0.092560`. The exact symbolic bound `65267 π / (1500625 √2) ≈ 0.0966176` (`≥ 9661 / 100000`) improves Blichfeldt-FCC by `+4.38%` and closes `12.5%` of the gap to `1 / 8`, with zero rotational or radial discretization error.
- **Universal Blichfeldt non-sharpness, 4D `D₄`, and 8D `E₈` (`RadoLatticeCovering`, added in v3.0.0).** A unified `O(d)` Haar-averaging and zero-trigonometry cone-volume engine proves `vol(B^d) / (|det L| * (4 / l₁)^d) < f(B^d)` for every dimension `d ≥ 2` and every full-rank lattice `L ⊂ ℝ^d`. Instantiated on the optimal sphere-packing lattices `D₄` (kissing number `24`, spacing `s = 39 / 10`) and `E₈` (kissing number `240`, optimal by Viazovska 2017, spacing `s = 27 / 7`), it proves `413 / 10000 ≤ f(B⁴)` (`+7.12%` above Blichfeldt-`D₄`, closing `11.47%` of the gap to `1 / 16` and exceeding Dall'Ara-Dumitrescu's `m = 2` bound by `3.62×`) and `126 / 100000 ≤ f(B⁸)` (`+27.16%` above Blichfeldt-`E₈`, closing `9.23%` of the gap to `1 / 256` and exceeding Dall'Ara-Dumitrescu's `m = 2` bound by `6.79×`).

## Main statement (`Challenge.lean` and `comparator.json`)

For a finite set of centers `X` in `EuclideanSpace ℝ (Fin d)` and a radius `r : ℝ`, `Challenge.lean` defines five core objects directly over Mathlib (`Metric.closedBall`, `MeasureTheory.volume`, `EuclideanSpace ℝ (Fin d)`):

- `RadoDiskCovering.unionClosedBalls X r = ⋃ c ∈ X, Metric.closedBall c r`
- `RadoDiskCovering.intVec z = (WithLp.equiv 2 (Fin d → ℝ)).symm (fun k => (z k : ℝ))`
- `RadoDiskCovering.UnitBallCoveringRatio d c`: every finite set `X` of centers in `ℝ^d` has a subset `Y ⊆ X` whose closed unit balls are pairwise disjoint and satisfy
  ```text
  ENNReal.ofReal c * volume (unionClosedBalls X 1) ≤ volume (unionClosedBalls Y 1)
  ```
- `RadoDiskCovering.radoUnitBallConstant d = sSup {c : ℝ | UnitBallCoveringRatio d c}`
- `RadoDiskCovering.unitBallVol d = (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal`

The single Palomar Comparator-checked theorem in `Challenge.lean` and `comparator.json` is **`RadoDiskCovering.rado_ball_covering_bounds`** (proved in `RadoLatticeCovering/Main.lean`), which simultaneously establishes:

1. **Universal Blichfeldt non-sharpness (`∀ d ≥ 2`, every full-rank lattice `L ⊂ ℝ^d` with minimal nonzero vector length `≥ l₁ > 0`):** there exists `c` with `UnitBallCoveringRatio d c` strictly exceeding `unitBallVol d / (|det L| * (4 / l₁)^d)`, and `unitBallVol d / (|det L| * (4 / l₁)^d) < radoUnitBallConstant d`.
2. **Explicit 2D record (`A₂`):** `UnitBallCoveringRatio 2 (571 / 2500)` and `Real.pi / (8 * Real.sqrt 3) < 571 / 2500 ≤ radoUnitBallConstant 2`.
3. **Explicit 3D records (`D₃` FCC):** `UnitBallCoveringRatio 3 (65267 * Real.pi / (1500625 * Real.sqrt 2))`, `UnitBallCoveringRatio 3 (9661 / 100000)`, and `Real.pi / (24 * Real.sqrt 2) < 9661 / 100000 ≤ 65267 * Real.pi / (1500625 * Real.sqrt 2) ≤ radoUnitBallConstant 3`.
4. **Explicit 4D record (`D₄`):** `UnitBallCoveringRatio 4 (413 / 10000)` and `Real.pi ^ 2 / 256 < 413 / 10000 ≤ radoUnitBallConstant 4`.
5. **Explicit 8D record (`E₈`):** `UnitBallCoveringRatio 8 (126 / 100000)` and `Real.pi ^ 4 / 98304 < 126 / 100000 ≤ radoUnitBallConstant 8`.
6. **Classical general-dimension upper bound (`∀ d ≥ 1`):** `radoUnitBallConstant d ≤ 1 / (2 : ℝ) ^ d`.

## Individual theorems in the solution library

All thirty-one individual theorems remain proved and exported in the solution library modules:

### Planar unit disks (`RadoDiskCovering`)

1. `RadoDiskCovering.unitDiskCoveringRatio_571_2500`: `UnitDiskCoveringRatio (571 / 2500)`.
2. `RadoDiskCovering.rado_1949_bound_lt_571_2500`: `Real.pi / (8 * Real.sqrt 3) < (571 / 2500 : ℝ)`.
3. `RadoDiskCovering.le_radoUnitDiskConstant_571_2500`: `(571 / 2500 : ℝ) ≤ radoUnitDiskConstant`.
4. `RadoDiskCovering.rado_unit_disks_beats_1949`: `Real.pi / (8 * Real.sqrt 3) < radoUnitDiskConstant`.
5. `RadoDiskCovering.radoUnitDiskConstant_le_quarter`: `radoUnitDiskConstant ≤ 1 / 4`.
6. `RadoDiskCovering.unitDiskCoveringRatio_closedBalls_of_pos`: scaling invariance to congruent closed disks of every positive radius `r > 0`.
7. `RadoDiskCovering.unitDiskCoveringRatio_openBalls_of_pos`: open-disk corollary for every positive radius `r > 0`.

### 3D and general-`d` unit balls (`RadoBallCovering`)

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

### Universal Blichfeldt non-sharpness, 4D `D₄`, and 8D `E₈` (`RadoLatticeCovering`)

20. `RadoLatticeCovering.exists_unitBallCoveringRatio_gt_blichfeldt`: for all `d ≥ 2` and every full-rank lattice `L` with minimal nonzero length `≥ l₁ > 0`, there exists a valid covering ratio strictly exceeding `unitBallVol d / (|det L| * (4 / l₁)^d)`.
21. `RadoLatticeCovering.radoUnitBallConstant_gt_blichfeldt`: `unitBallVol d / (|det L| * (4 / l₁)^d) < radoUnitBallConstant d` for all `d ≥ 2` and every full-rank lattice `L`.
22. `RadoLatticeCovering.unitBallCoveringRatio_4_413_10000`: `UnitBallCoveringRatio 4 (413 / 10000)`.
23. `RadoLatticeCovering.d4_bound_lt_413_10000`: `Real.pi ^ 2 / 256 < (413 / 10000 : ℝ)`.
24. `RadoLatticeCovering.le_radoUnitBallConstant_4_413_10000`: `(413 / 10000 : ℝ) ≤ radoUnitBallConstant 4`.
25. `RadoLatticeCovering.rado_4d_beats_d4`: `Real.pi ^ 2 / 256 < radoUnitBallConstant 4`.
26. `RadoLatticeCovering.radoUnitBallConstant_4_le_sixteenth`: `radoUnitBallConstant 4 ≤ 1 / 16`.
27. `RadoLatticeCovering.unitBallCoveringRatio_8_126_100000`: `UnitBallCoveringRatio 8 (126 / 100000)`.
28. `RadoLatticeCovering.e8_bound_lt_126_100000`: `Real.pi ^ 4 / 98304 < (126 / 100000 : ℝ)`.
29. `RadoLatticeCovering.le_radoUnitBallConstant_8_126_100000`: `(126 / 100000 : ℝ) ≤ radoUnitBallConstant 8`.
30. `RadoLatticeCovering.rado_8d_beats_e8`: `Real.pi ^ 4 / 98304 < radoUnitBallConstant 8`.
31. `RadoLatticeCovering.radoUnitBallConstant_8_le_inv_256`: `radoUnitBallConstant 8 ≤ 1 / 256`.

### Scope and open questions

Determining whether `f(B²) = 1 / 4`, whether `f(B³) < 1 / 8`, whether `f(B⁴) < 1 / 16`, and instantiating the shrunken-lattice engine on the 24-dimensional Leech lattice `Λ₂₄` remain open outside this repository.

## Repository layout

- `Challenge.lean`: compact (`≤ 100` lines) Mathlib-only statement module defining the five shared core predicates/constants and stating the single Palomar Comparator-checked master theorem `RadoDiskCovering.rado_ball_covering_bounds` with `sorry`.
- `Solution.lean`: root solution module re-exporting `RadoDiskCovering`, `RadoBallCovering`, and `RadoLatticeCovering` with complete, sorry-free proofs using only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `RadoDiskCovering.lean` and `RadoDiskCovering/`:
  - `ChallengeDefs.lean`: byte-identical copy of the header and core definitions (`unionClosedBalls`, `intVec`, `UnitBallCoveringRatio`, `radoUnitBallConstant`, `unitBallVol`) matching `Challenge.lean`.
  - `Defs.lean`: planar specializations (`unionOpenBalls`, `UnitDiskCoveringRatio`, `radoUnitDiskConstant`), disjointness, planar disk area, `f(B²) ≤ 1 / 4`, scaling, and open-disk corollaries.
  - `ConflictGraph.lean`: finite conflict-graph edge-deletion lemma (`exists_indep_card_add_edges_ge`).
  - `VoronoiShell.lean`: general-dimension Voronoi homothety (`volume_unionClosedBalls_homothety`) and outer-shell bound (`volume_outerShell_le`) in `ℝ^d`.
  - `LatticeCounting.lean`: general-dimension Blichfeldt sum-`lintegral` identity (`lintegral_lattice_count_eq_volume`).
  - `HexagonalLattice.lean`: rotated shrunken hexagonal lattice, shortest-step separation, collision symmetry, and discrete-angle analytic bounds.
  - `MainBound.lean`: parametric 2D covering bound instantiated at `ℓ₀ = 99 / 25`, `M = 100000`, `K = 1000000`.
- `RadoBallCovering.lean` and `RadoBallCovering/`:
  - `Defs.lean`: `RadoBallCovering.UnitBallCoveringRatio`, `RadoBallCovering.radoUnitBallConstant`, `RadoLatticeCovering.unitBallVol`, 3D and 4D ball volumes, general-`d` upper bound `f(B^d) ≤ 1 / 2^d`, scaling, and open-ball corollaries.
  - `QuaternionRotation.lean`: Hamilton quaternion algebra on `ℝ⁴`, left and right unit-quaternion linear isometries, `quatRotMap`, measure-preserving splitting `ℝ⁴ ≃ᵐ ℝ² × ℝ²`, and exact spherical-cap volume `volume_b4_cap_eq`.
  - `FCCLattice.lean`: shrunken FCC lattice `D₃(s)` (`fccEquiv`), covolume `s³ / √2`, 12 kissing vectors (`fccKissing12`), and exact 1D Tonelli + FTC Voronoi-shell penalty bound (`sum_lintegral_voronoi_capPenalty_le`).
  - `MainBound.lean`: parametric exact 3D bound (`unitBallCoveringRatio_3_of_spacing`), instantiation at `s = 35 / 9`, symbolic bound `65267 π / (1500625 √2)`, rational bound `9661 / 100000`, `rado_3d_beats_fcc`, and `radoUnitBallConstant_3_le_eighth`.
- `RadoLatticeCovering.lean` and `RadoLatticeCovering/`:
  - `OrthogonalHaar.lean`: compactness, topological group structure, left-invariant probability Haar measure `orthHaar d` on `O(d)`, explicit Householder transitivity on `S^{d-1}`, and exact identity `orthHaar_cap_mul_volume_ball_eq_cone`.
  - `ConeVolume.lean`: volume-preserving splitting `ℝ^{d+1} → ℝ × ℝ^d`, zero-trigonometry cone-volume bound `volume_ball_cone_le`, radial collision bound `orthHaar_collision_le`, and closed-form Voronoi-shell penalty `closedShellPenalty` (`sum_lintegral_voronoi_coneCap_le`).
  - `GeneralBound.lean`: general-`d` lexicographic undirected edge splitting on `ℤ^d`, parametric shrunken-lattice engine `unitBallCoveringRatio_of_shrunkenLattice`, and universal Blichfeldt non-sharpness (`exists_unitBallCoveringRatio_gt_blichfeldt`, `radoUnitBallConstant_gt_blichfeldt`).
  - `D4AndE8.lean`: exact `B³`, `B⁴`, `B⁷`, `B⁸` volumes, lower-triangular structural `D₄` (`24` kissing vectors) and `E₈` (`240` kissing vectors) lattices, and explicit records `413 / 10000` (`4D`) and `126 / 100000` (`8D`).
  - `Main.lean`: end-to-end assembly proving the single Palomar Comparator-checked master theorem `RadoDiskCovering.rado_ball_covering_bounds`.
- `comparator.json`: Palomar Comparator configuration for `RadoDiskCovering.rado_ball_covering_bounds`.
- `formalization.yaml`: structured provenance, scope, automation, and review metadata (`version: v0.4`).
- `PROOF.md`: self-contained mathematical proof of all results with Lean declaration cross-references.

## Proof overview

See [PROOF.md](PROOF.md) for complete mathematical proofs and Lean declaration cross-reference tables.

1. **Shared general-dimension building blocks (`RadoDiskCovering`).** Finite conflict-graph edge deletion (`ConflictGraph.lean`), general-dimension Voronoi homothety `r^d · vol(U₁) ≤ vol(U_r)` (`VoronoiShell.lean`), and the Blichfeldt sum-`lintegral` lattice counting identity (`LatticeCounting.lean`).
2. **2D lower bound (`f(B²) ≥ 571 / 2500`).** Shrink the hexagonal lattice to spacing `99 / 25`, average over `10⁶` rotations, and group radii into `10⁵` telescoping shells via summation by parts.
3. **3D lower bound (`f(B³) ≥ 65267 π / (1500625 √2) ≥ 9661 / 100000`).** Average over `SO(3)` via unit quaternions in `B⁴`, apply lexicographic undirected edge splitting on shrunken FCC `D₃(35/9)`, and evaluate the exact 1D Tonelli + FTC Voronoi-shell integral.
4. **Universal Blichfeldt non-sharpness (`∀ d ≥ 2, ∀ L ⊂ ℝ^d`), 4D `D₄`, and 8D `E₈` (`RadoLatticeCovering`).** Average over `O(d)` using its left-invariant probability Haar measure `orthHaar d` and Householder reflections on `S^{d-1}`, bound the `B^{d+1}` spherical-cone volume by Fubini with zero trigonometry, and integrate the Voronoi-shell penalty to a closed form `closedShellPenalty d s = O((4 - s)^{(d + 2) / 2})`. Shrinking any lattice `L` from spacing `4` to `4 - ε` multiplies density by `(4 / (4 - ε))^d ≥ 1 + d ε / 4` while incurring only `O(ε^{(d + 1) / 2}) ⊆ O(ε^{3 / 2})` collision loss, strictly beating Blichfeldt for every `d ≥ 2`. Instantiating at `s = 39 / 10` on `D₄` and `s = 27 / 7` on `E₈` yields `413 / 10000` and `126 / 100000`.

## Prior art and provenance

Authored and maintained by Toru Tanaka. This package was extracted from the source `truth-mines` repository and ported to Lean 4.35.0 module syntax for Palomar Registry verification:

- [`TruthMines/RadoDiskCovering`](https://github.com/tomato414941/truth-mines/tree/381820e8d40190f34695b818655e2ca72e332c8c/TruthMines/RadoDiskCovering) (commit `381820e8d40190f34695b818655e2ca72e332c8c`, packaged in `v1.0.0`).
- [`TruthMines/RadoBallCovering`](https://github.com/tomato414941/truth-mines/tree/62e0c33b9e1c6a1bb46ab4f566c9cc789fd80652/TruthMines/RadoBallCovering) (commit `62e0c33b9e1c6a1bb46ab4f566c9cc789fd80652`, packaged in `v2.0.0`).
- [`TruthMines/RadoLatticeCovering`](https://github.com/tomato414941/truth-mines/tree/5ea215c1259511907a4669fc0f9955ed8c2758b1/TruthMines/RadoLatticeCovering) (commit `5ea215c1259511907a4669fc0f9955ed8c2758b1`, packaged in `v3.0.0`).

Primary literature:

- Richard Rado (*Some Covering Theorems (I)*, Proc. London Math. Soc. (2) 51 (1949), pp. 232-264, [`doi:10.1112/plms/s2-51.3.232`](https://doi.org/10.1112/plms/s2-51.3.232), Theorem 10) proved `f(B²) ≥ π / (8 √3)`.
- Maryna S. Viazovska (*The sphere packing problem in dimension 8*, Annals of Mathematics 185 (2017), pp. 991-1015, [`doi:10.4007/annals.2017.185.3.7`](https://doi.org/10.4007/annals.2017.185.3.7)) proved optimality of the `E₈` sphere packing in `ℝ⁸`.
- Gian Maria Dall'Ara and Adrian Dumitrescu ([`arXiv:2604.17509v3`](https://arxiv.org/abs/2604.17509), Section 6 and Section 7.2) pose improving `f(B²) ≥ π / (8 √3)` as Open Problem 2 and survey higher-dimensional ball covering bounds.
- Chengfei Xie and Gennian Ge ([`arXiv:2608.09744v2`](https://arxiv.org/abs/2608.09744), Theorem 1.4) and Gian Maria Dall'Ara and Adrian Dumitrescu ([`arXiv:2609.25288v2`](https://arxiv.org/abs/2609.25288), Theorem 1.1) prove combinatorial and exponential high-dimensional improvements; in dimensions `2`, `3`, `4`, and `8`, their bounds lie below the classical lattice bounds.

Prior-art checks on 2026-12-01 across arXiv, OpenAlex, Palomar Registry, LeftToSolve, and GitHub issues, repositories, and code found zero hits for universal Blichfeldt non-sharpness or shrunken-lattice improvements to `f(B²)`, `f(B³)`, `f(B⁴)`, or `f(B⁸)`, or any Lean 4 formalization thereof. Zero hits cover only those indexed public venues as of 2026-12-01 and do not rule out unpublished work.

The formalization was developed with AI assistance under human supervision by Toru Tanaka. No independent human mathematical peer review has been performed.

## Building and verifying

Run these commands with Lean `v4.35.0`:

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json --paranoid
```
