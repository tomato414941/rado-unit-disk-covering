# Improved lower bounds and universal Blichfeldt non-sharpness for Radó's covering problem on unit balls

This note gives a self-contained mathematical proof of the results formalized in Lean 4 (`v4.35.0`) in this repository, unified in the single Palomar Comparator-checked master theorem `RadoDiskCovering.rado_ball_covering_bounds` in `Challenge.lean` (proved in `RadoLatticeCovering/Main.lean`) together with all thirty-one individual theorems across the `RadoDiskCovering`, `RadoBallCovering`, and `RadoLatticeCovering` namespaces.

---

## 1. Statements and context

Let $\mathbb{R}^d$ denote `EuclideanSpace ℝ (Fin d)` equipped with its $d$-dimensional Lebesgue measure $\mu$ (`MeasureTheory.volume`), and let $\operatorname{vol}_d(B^d) := \mu(\overline{B}(0, 1)) \in \mathbb{R}_{>0}$ (`RadoLatticeCovering.unitBallVol d`). For a finite set of centers $X \subset \mathbb{R}^d$ and a radius $r \in \mathbb{R}$, define the closed-ball union (`RadoDiskCovering.unionClosedBalls`) and open-ball union (`RadoDiskCovering.unionOpenBalls`) by
$$U_r(X) := \bigcup_{c \in X} \overline{B}(c, r), \qquad U_r^\circ(X) := \bigcup_{c \in X} B(c, r).$$
A real number $c$ is a valid unit-ball covering ratio in $\mathbb{R}^d$ (`RadoBallCovering.UnitBallCoveringRatio d c`, and for $d = 2$, `RadoDiskCovering.UnitDiskCoveringRatio c`) if every finite set $X \subset \mathbb{R}^d$ admits a subset $Y \subseteq X$ such that the closed unit balls $\{\overline{B}(y, 1) : y \in Y\}$ are pairwise disjoint and satisfy
$$\operatorname{ofReal}(c) \cdot \mu(U_1(X)) \le \mu(U_1(Y)).$$
Radó's covering constants are
$$f(B^2) := \sup \{c \in \mathbb{R} : \mathrm{UnitDiskCoveringRatio}(c)\}, \qquad f(B^d) := \sup \{c \in \mathbb{R} : \mathrm{UnitBallCoveringRatio}(d, c)\}$$
(`RadoDiskCovering.radoUnitDiskConstant` and `RadoBallCovering.radoUnitBallConstant d`).

For any full-rank lattice $L : \mathbb{R}^d \simeq_L \mathbb{R}^d$ with minimal nonzero vector length $\ge \ell_1 > 0$ (on `RadoDiskCovering.intVec z`, $z \in \mathbb{Z}^d \setminus \{0\}$) and covolume $|\det L|$, rescaling $L$ to minimal spacing $4$ and averaging over translates via Blichfeldt's principle (Radó 1949) yields the classical lattice lower bound
$$f(B^d) \ge \frac{\operatorname{vol}_d(B^d)}{|\det L| \cdot (4 / \ell_1)^d}.$$
In particular, the optimal lattice sphere packings $A_2$ (hexagonal, $d = 2$), $D_3$ (FCC, $d = 3$), $D_4$ (Hurwitz, $d = 4$), and $E_8$ (optimal in $\mathbb{R}^8$ by Viazovska 2017) give the classical lower bounds $\pi / (8\sqrt{3}) \approx 0.226725$, $\pi / (24\sqrt{2}) \approx 0.092560$, $\pi^2 / 256 \approx 0.038553$, and $\pi^4 / 98304 \approx 0.0009909$. Improving the planar bound is Open Problem 2 in Gian Maria Dall'Ara and Adrian Dumitrescu (*Rado's covering problem for cubes and balls: a survey*, `arXiv:2604.17509v3`, Section 7.2).

**Theorem 1 (Improved 2D lower bound and strict separation from 1949)** (*Lean:* `RadoDiskCovering.unitDiskCoveringRatio_571_2500`, `RadoDiskCovering.rado_1949_bound_lt_571_2500`, `RadoDiskCovering.le_radoUnitDiskConstant_571_2500`, `RadoDiskCovering.rado_unit_disks_beats_1949`).
*The constant $571 / 2500 = 0.2284$ is a valid planar unit-disk covering ratio, and*
$$\frac{\pi}{8\sqrt{3}} < \frac{571}{2500} \le f(B^2).$$

**Theorem 2 (Improved 3D lower bound and strict separation from Blichfeldt-FCC)** (*Lean:* `RadoBallCovering.unitBallCoveringRatio_3_symbolic`, `RadoBallCovering.fcc_bound_lt_symbolic`, `RadoBallCovering.le_radoUnitBallConstant_3_symbolic`, `RadoBallCovering.rat_9661_100000_le_symbolic`, `RadoBallCovering.unitBallCoveringRatio_3_9661_100000`, `RadoBallCovering.fcc_bound_lt_9661_100000`, `RadoBallCovering.le_radoUnitBallConstant_3_9661_100000`, `RadoBallCovering.rado_3d_beats_fcc`).
*The constant $65267\pi / (1500625\sqrt{2}) = (1566408 / 1500625)\cdot (\pi / (24\sqrt{2})) \approx 0.0966176$ is a valid 3D unit-ball covering ratio, and*
$$\frac{\pi}{24\sqrt{2}} < \frac{9661}{100000} \le \frac{65267\,\pi}{1500625\sqrt{2}} \le f(B^3).$$

**Theorem 3 (Classical upper bounds, scaling, and open balls in $\mathbb{R}^2$ and general $\mathbb{R}^d$)** (*Lean:* `RadoDiskCovering.radoUnitDiskConstant_le_quarter`, `RadoDiskCovering.unitDiskCoveringRatio_closedBalls_of_pos`, `RadoDiskCovering.unitDiskCoveringRatio_openBalls_of_pos`, `RadoBallCovering.radoUnitBallConstant_le_inv_two_pow`, `RadoBallCovering.radoUnitBallConstant_3_le_eighth`, `RadoBallCovering.unitBallCoveringRatio_closedBalls_of_pos`, `RadoBallCovering.unitBallCoveringRatio_openBalls_of_pos`, `RadoLatticeCovering.radoUnitBallConstant_4_le_sixteenth`, `RadoLatticeCovering.radoUnitBallConstant_8_le_inv_256`).
1. *For every $d \ge 1$, $f(B^d) \le 1 / 2^d$; in particular $f(B^2) \le 1 / 4$, $f(B^3) \le 1 / 8$, $f(B^4) \le 1 / 16$, and $f(B^8) \le 1 / 256$.*
2. *Every valid unit-ball covering ratio $c$ in $\mathbb{R}^d$ holds for finite collections of congruent closed balls of any radius $r > 0$, and for $d \ge 1$ also holds for finite collections of congruent open balls of any radius $r > 0$.*

**Theorem 4 (Universal strict non-sharpness of Blichfeldt's 1949 lattice bound)** (*Lean:* `RadoLatticeCovering.exists_unitBallCoveringRatio_gt_blichfeldt`, `RadoLatticeCovering.radoUnitBallConstant_gt_blichfeldt`).
*For every dimension $d \ge 2$ and every full-rank lattice $L : \mathbb{R}^d \simeq_L \mathbb{R}^d$ with minimal nonzero vector length at least $\ell_1 > 0$, there exists a valid unit-ball covering ratio $c$ such that*
$$\frac{\operatorname{vol}_d(B^d)}{|\det L| \cdot (4 / \ell_1)^d} < c \le f(B^d).$$

**Theorem 5 (Explicit 4D $D_4$ and 8D $E_8$ shrunken-lattice bounds)** (*Lean:* `RadoLatticeCovering.unitBallCoveringRatio_4_413_10000`, `RadoLatticeCovering.d4_bound_lt_413_10000`, `RadoLatticeCovering.le_radoUnitBallConstant_4_413_10000`, `RadoLatticeCovering.rado_4d_beats_d4`, `RadoLatticeCovering.unitBallCoveringRatio_8_126_100000`, `RadoLatticeCovering.e8_bound_lt_126_100000`, `RadoLatticeCovering.le_radoUnitBallConstant_8_126_100000`, `RadoLatticeCovering.rado_8d_beats_e8`).
*In $\mathbb{R}^4$ and $\mathbb{R}^8$,*
$$\frac{\pi^2}{256} < \frac{413}{10000} \le f(B^4) \le \frac{1}{16}, \qquad \frac{\pi^4}{98304} < \frac{126}{100000} \le f(B^8) \le \frac{1}{256}.$$

---

## 2. Upper bounds, scaling, and open-ball corollaries

This section summarizes `RadoDiskCovering/Defs.lean` and `RadoBallCovering/Defs.lean`.

Two closed balls $\overline{B}(x, r)$ and $\overline{B}(y, r)$ are disjoint if and only if $\|x - y\| > 2r$ (`RadoBallCovering.disjoint_closedBall_iff`, `disjoint_closedBall_one_iff`): if $\|x - y\| \le 2r$, their midpoint $(x + y)/2$ lies in both balls, and the converse follows from the triangle inequality. In $\mathbb{R}^d$ ($d \ge 1$), $\mu(\overline{B}(c, r)) = r^d \mu(\overline{B}(0, 1))$ (`volume_closedBall_eq_pow_mul`), with explicit formulas $\mu(\overline{B}(c, r)) = \pi r^2$ in $\mathbb{R}^2$ (`volume_closedBall_two`), $\frac{4}{3}\pi r^3$ in $\mathbb{R}^3$ (`volume_closedBall_three`), and $\frac{1}{2}\pi^2 r^4$ in $\mathbb{R}^4$ (`volume_closedBall_four`). A pairwise-disjoint collection $Y$ of closed unit balls has union volume $|Y| \cdot \mu(\overline{B}(0, 1))$ (`volume_unionClosedBalls_pairwiseDisjoint`). For every $d \ge 1$, spheres have zero Haar measure, so $\mu(U_r(X)) = \mu(U_r^\circ(X))$ (`volume_unionClosedBalls_eq_unionOpenBalls`).

**Proof of Theorem 3(1)** (`unitBallCoveringRatio_le_inv_two_pow`, `radoUnitBallConstant_le_inv_two_pow`, `radoUnitDiskConstant_le_quarter`). Fix $d \ge 1$ and suppose $c > 1 / 2^d$ satisfies `UnitBallCoveringRatio d c`. Since $t \mapsto c(2 - t)^d$ is continuous and equals $c \cdot 2^d > 1$ at $t = 0$, choose $\delta \in (0, 1)$ with $c(2 - \delta)^d > 1$. Cover the compact unit ball $\overline{B}(0, 1)$ by finitely many open balls $B(x, \delta)$ with centers $x \in X \subseteq \overline{B}(0, 1)$. Any two centers in $X$ have distance at most $2$, so any pairwise-disjoint subcollection $Y \subseteq X$ has $|Y| \le 1$ and $\mu(U_1(Y)) \le \mu(\overline{B}(0, 1))$. Meanwhile, every point $p \in \overline{B}(0, 2 - \delta)$ either lies in $\overline{B}(0, 1)$ (within $\delta < 1$ of some $x \in X$) or satisfies $1 < \|p\| \le 2 - \delta$, in which case $q := p / \|p\| \in \overline{B}(0, 1)$ lies within $\delta$ of some $x \in X$, giving $\|p - x\| \le (\|p\| - 1) + \delta \le 1$. Thus $\overline{B}(0, 2 - \delta) \subseteq U_1(X)$, yielding $c (2 - \delta)^d \mu(\overline{B}(0, 1)) \le \mu(\overline{B}(0, 1))$, contradicting $c(2 - \delta)^d > 1$ since $0 < \mu(\overline{B}(0, 1)) < \infty$. Taking the supremum over valid $c$ (nonempty since $c = 0$ is witnessed by $Y = \emptyset$) gives $f(B^d) \le 1 / 2^d$. $\square$

**Proof of Theorem 3(2)** (`unitBallCoveringRatio_closedBalls_of_pos`, `unitBallCoveringRatio_openBalls_of_pos`). For any $r > 0$ and finite $X \subset \mathbb{R}^d$, apply `UnitBallCoveringRatio d c` to $r^{-1} X$ and rescale the resulting disjoint subset by $r$; Haar scaling (`Measure.addHaar_smul`) multiplies both sides by $r^d$. The open-ball version for $d \ge 1$ follows immediately from $B(x, r) \subseteq \overline{B}(x, r)$ and `volume_unionClosedBalls_eq_unionOpenBalls`. $\square$

---

## 3. Shared general-dimension building blocks

### 3.1 Finite conflict-graph edge deletion (`RadoDiskCovering/ConflictGraph.lean`)

**Lemma 3.1** (`exists_indep_card_add_edges_ge`).
*Let $V$ be a finite set, $\mathrm{adj}$ a relation on $V$, and $E$ a finite set of ordered pairs such that every distinct pair $u, v \in V$ with $\mathrm{adj}(u, v)$ satisfies $(u, v) \in E$ or $(v, u) \in E$. Then there exists $I \subseteq V$ containing no distinct $\mathrm{adj}$-related pair with $|V| \le |I| + |E|$.*

*Proof.* Induct on $|E|$. For $E = \emptyset$, take $I = V$. When inserting $(a, b)$ into $E'$, if $a \in V$, delete $a$ from $V$ (decreasing $|V|$ by $1$ and leaving $E'$ covering all remaining edges on $V \setminus \{a\}$); if $a \notin V$, $E'$ already covers all edges on $V$. $\square$

### 3.2 General-dimension Voronoi homothety (`RadoDiskCovering/VoronoiShell.lean`)

Given an indexed center family $c : \mathrm{Fin}\, n \to \mathbb{R}^d$, define the tie-broken Borel Voronoi cell (`voronoiCell`)
$$V_i := \overline{B}(c_i, 1) \cap \bigcap_{j < i} \{p : \|p - c_i\| < \|p - c_j\|\} \cap \bigcap_{j \ge i} \{p : \|p - c_i\| \le \|p - c_j\|\}.$$
The cells $V_i$ are Borel measurable (`measurableSet_voronoiCell`), pairwise disjoint (`pairwise_disjoint_voronoiCell`), and partition $U_1(X) = \bigcup_i \overline{B}(c_i, 1)$ (`iUnion_voronoiCell_eq`).

**Theorem 3.2 (General-dimension Voronoi homothety)** (`volume_unionClosedBalls_homothety`, `volume_outerShell_le`).
*For every dimension $d \in \mathbb{N}$, every finite $X \subset \mathbb{R}^d$, and every $r \in [0, 1]$,*
$$\operatorname{ofReal}(r^d) \cdot \mu(U_1(X)) \le \mu(U_r(X)).$$
*Moreover, for $d \ge 1$ (`[NeZero d]`),*
$$\mu(U_1(X) \setminus U_r^\circ(X)) \le \operatorname{ofReal}(1 - r^d) \cdot \mu(U_1(X)).$$

*Proof.* For each $i$ and $p \in V_i$, set $q := r p + (1 - r) c_i$. Then $\|q - c_i\| = r \|p - c_i\| \le r$ and $\|p - q\| = (1 - r)\|p - c_i\|$. For every index $j$, the triangle inequality gives
$$\|q - c_j\| \ge \|p - c_j\| - \|p - q\| = \|p - c_j\| - (1 - r)\|p - c_i\|.$$
Whenever $\|p - c_i\| < \|p - c_j\|$ (resp. $\le$), this yields $\|q - c_i\| = r\|p - c_i\| < \|q - c_j\|$ (resp. $\le$), so $q \in V_i \cap \overline{B}(c_i, r)$ (`homothety_maps_voronoiCell_subset`). By Haar scaling and translation invariance, the image of $V_i$ has measure $r^d \mu(V_i) \le \mu(V_i \cap \overline{B}(c_i, r))$. Summing over the disjoint cells $V_i$ gives the first inequality. For $d \ge 1$, subtracting $\mu(U_r^\circ(X)) = \mu(U_r(X)) < \infty$ from $\mu(U_1(X))$ yields the outer-shell bound. $\square$

### 3.3 General-dimension Blichfeldt counting identity (`RadoDiskCovering/LatticeCounting.lean`)

For any continuous linear equivalence $L : \mathbb{R}^d \simeq_L \mathbb{R}^d$, define the half-open fundamental parallelepiped `fundCell L := L '' [0, 1)^d`. Then $0 < \mu(\mathrm{fundCell}\, L) \le |\det L|$ (`volume_fundCell_pos`, `volume_fundCell_le`), and every point $y \in \mathbb{R}^d$ writes uniquely as $y = t + L(z)$ with $t \in \mathrm{fundCell}\, L$ and $z \in \mathbb{Z}^d$ (`existsUnique_fundCell_add_lattice`).

**Theorem 3.3 (Blichfeldt sum-`lintegral` identity)** (`lintegral_lattice_count_eq_volume`).
*For every measurable set $S \subseteq \mathbb{R}^d$ and finite integer box $B \subset \mathbb{Z}^d$ containing every $z$ for which $(\mathrm{fundCell}\, L + L(z)) \cap S \neq \emptyset$ (guaranteed to exist for bounded $S$ by `exists_finset_box_covering`),*
$$\int_{\mathrm{fundCell}\, L} \sum_{z \in B} \mathbf{1}_S(t + L(z)) \, d\mu(t) = \mu(S).$$

*Proof.* Interchange the finite sum and `lintegral`, rewrite each summand via translation invariance as $\mu(S \cap (\mathrm{fundCell}\, L + L(z)))$, and use pairwise disjointness of lattice translates of `fundCell L`. $\square$

---

## 4. Proof of Theorem 1: planar unit disks (`RadoDiskCovering`)

This section summarizes `RadoDiskCovering/HexagonalLattice.lean` and `RadoDiskCovering/MainBound.lean`.

### 4.1 Rotated shrunken hexagonal lattice and collision geometry

Let `unitVec φ` denote $(\cos \varphi, \sin \varphi) \in \mathbb{R}^2$. For $\ell > 0$ and $\theta \in \mathbb{R}$, `hexEquiv ℓ hℓ θ` is the invertible linear map sending the standard basis of $\mathbb{R}^2$ to $\ell\,\mathrm{unitVec}(\theta)$ and $\ell\,\mathrm{unitVec}(\theta + \pi/3)$. Its determinant is $\frac{\sqrt{3}}{2}\ell^2$ (`det_hexEquiv`), so $\mu(\mathrm{fundCell}(\mathrm{hexEquiv}\,\ell\,\theta)) \le \frac{\sqrt{3}}{2}\ell^2$ (`volume_fundCell_hex_le`). Every lattice vector $L(a, b)$ has squared Euclidean norm (`norm_sq_hexEquiv_intVec`)
$$\|L(a, b)\|^2 = \ell^2 (a^2 + a b + b^2).$$
Because $a^2 + ab + b^2 \neq 2$ for integers $a, b$, every nonzero $(a, b) \in \mathbb{Z}^2$ outside the six shortest steps $\pm(1, 0), \pm(0, 1), \pm(-1, 1)$ satisfies $a^2 + ab + b^2 \ge 3$ (`hex_quad_ge_three`). Writing `posStep 0 = (1, 0)`, `posStep 1 = (0, 1)`, `posStep 2 = (-1, 1)`, whenever $16 < 3\ell^2$, any two distinct $z_1, z_2 \in \mathbb{Z}^2$ with $\|L(z_2 - z_1)\| \le 4$ differ by $\pm\mathrm{posStep}\, k$ (`hex_close_pair_is_posStep`).

For any $w \in \mathbb{R}^2$, define the Borel collision set
$$\mathrm{collisionSet}(c, w) := \bigcup_{\substack{i, j \\ \|c_i - c_j\| \le 2}} \bigl(V_i \cap (V_j - w)\bigr),$$
which satisfies $\mu(\mathrm{collisionSet}(c, w)) = \mu(\mathrm{collisionSet}(c, -w))$ by translation invariance (`volume_collisionSet_neg`). Among $6K$ equally spaced angles $\varphi_a = a\pi/(3K)$, at most $\frac{6K\alpha}{\pi} + 1$ satisfy $\cos(\varphi_a - \varphi_0) \ge \cos \alpha$ for $\alpha \in [0, \pi/2]$ (`card_cos_ge_cos_le`). Using `Real.cos_bound`, $c_0 = 1004/1000$ satisfies $\cos(c_0\sqrt{2t}) \le 1 - t$ for $t \in [0, 31/1000]$ (`cos_alpha_le`).

### 4.2 Discrete rotation averaging and telescoping shells

Fix $\ell_0 := 99 / 25 = 3.96$ (`spacing`), $r_0 := \ell_0 - 3 = 24 / 25$ (`coreRadius`), $\varepsilon_0 := 4 - \ell_0 = 1 / 25$ (`shellWidth`), and $c_0 := 1004 / 1000$. Note $3\ell_0^2 = 29403 / 625 > 16$. For $M, K \ge 1$, set $r_j := r_0 + \frac{j}{M}\varepsilon_0$, $t(r) := (9 - (\ell_0 - r)^2)/(2\ell_0 r)$, and $\alpha_j := c_0\sqrt{2 t(r_j)}$.

At any $p \in U_1(X) \setminus U_{r_0}^\circ(X)$ with $p \in V_i$ and $r = \|p - c_i\| \in [r_0, 1]$, letting $s \in \{1, \dots, M\}$ be minimal with $r \le r_s$, every colliding direction $\varphi_a$ forces $\|(p + \ell_0\,\mathrm{unitVec}(\varphi_a)) - c_i\| \le 3$ and hence $\cos(\varphi_a - \varphi_0) \ge 1 - t(r) \ge \cos(\alpha_s)$, so at most $1 + \frac{6K}{\pi}\alpha_s$ of the $6K$ directions collide (`pointwise_collision_count_le`). Integrating over $p \in \mathbb{R}^2$ via Theorem 3.2 (`volume_outerShell_le`), applying summation by parts (`sum_by_parts_shells`), and using $\sum_{j=1}^M \sqrt{j} \le \frac{2}{3}(M+1)\sqrt{M+1}$ (`sum_sqrt_le`) bounds the $3K$ positive-step collision measures by $K \cdot \mathrm{penaltyFormula}(M, K) \cdot \mu(U_1(X))$ (`total_collision_volume_le`).

Averaging the conflict-graph inequality $|V(m, t)| < C + |E(m, t)|$ over $t \in \mathrm{fundCell}(L_m)$ via Theorem 3.3 and summing over $m \in \mathrm{Fin}\, K$ yields a contradiction whenever
$$\frac{\mathrm{ratio}}{\pi} \cdot \frac{\sqrt{3}}{2}\ell_0^2 + \mathrm{penaltyFormula}(M, K) \le 1$$
(`unitDiskCoveringRatio_of_param`). At $\mathrm{ratio} = 571/2500$, $M = 100000$, and $K = 1000000$, rational arithmetic with $\pi > 3.141592$ and $\sqrt{3} \le 1.732051$ verifies this inequality (`main_numerical_ineq`), and $\pi < 3.1416$, $\sqrt{3} > 1.732$ establish $\pi / (8\sqrt{3}) < 571 / 2500 \le f(B^2)$. $\square$

---

## 5. Proof of Theorem 2: 3D unit balls with zero discretization error (`RadoBallCovering`)

This section summarizes `RadoBallCovering/QuaternionRotation.lean`, `RadoBallCovering/FCCLattice.lean`, and `RadoBallCovering/MainBound.lean`.

### 5.1 Exact quaternion `B⁴` averaging on `SO(3)` (`QuaternionRotation.lean`)

Represent quaternions directly on $\mathbb{R}^4 = \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;4)$ with Hamilton multiplication `qmul` and conjugation `qconj`. By Euler's four-square identity (`qmul_norm_sq`), $\|p q\| = \|p\|\|q\|$, so left and right multiplication by any unit quaternion $p \in S^3$ define linear isometry equivalences of $\mathbb{R}^4$ (`leftMulIsometry`, `rightMulIsometry`) that preserve both the closed unit ball $B^4 = \overline{B}(0, 1)$ and 4D Lebesgue measure.

Every nonzero $q = (q_0, q_1, q_2, q_3) \in \mathbb{R}^4 \setminus \{0\}$ defines a linear isometry `quatRotMap q` of $\mathbb{R}^3$ (`quatRotLinearIsometry`) satisfying `quatRotMap (qmul p q) v = quatRotMap p (quatRotMap q v)` (`quatRotMap_mul`) and transitivity on $S^2$: every unit vector $v \in S^2$ equals `quatRotMap p e3` for some unit quaternion $p$ (`exists_unitQuat_rot_e3`).

**Theorem 5.1 (Exact quaternion `B⁴` spherical-cap volume)** (`volume_b4_cone_eq`, `volume_b4_cap_eq`).
*For any unit vectors $a, w \in S^2$ and any $c \in (-1, 1]$,*
$$\mu\bigl(\{q \in B^4 \setminus \{0\} : c \le \langle a, \mathrm{quatRotMap}\;q\;w\rangle\}\bigr) = \operatorname{ofReal}\!\left(\frac{1 - c}{2}\right) \cdot \mu(B^4).$$

*Proof.* Choose unit quaternions $p_a, p_w$ with $\mathrm{quatRotMap}\;p_a\;e_3 = a$ and $\mathrm{quatRotMap}\;p_w\;e_3 = w$. The 4D linear isometry $\Phi(q) := \overline{p_a} \cdot q \cdot p_w$ preserves $B^4 \setminus \{0\}$ and 4D Lebesgue measure, and satisfies $\langle a, \mathrm{quatRotMap}\;q\;w\rangle = \langle e_3, \mathrm{quatRotMap}\;(\Phi q)\;e_3\rangle$. For the north pole $e_3$,
$$\langle e_3, \mathrm{quatRotMap}\;q\;e_3\rangle = \frac{q_0^2 + q_3^2 - q_1^2 - q_2^2}{q_0^2 + q_1^2 + q_2^2 + q_3^2} \ge c \iff q_1^2 + q_2^2 \le \lambda (q_0^2 + q_3^2), \qquad \lambda := \frac{1 - c}{1 + c} \ge 0.$$
Since $\mu(\{0\}) = 0$, the set measure equals the measure of the cone-ball intersection $C_\lambda := \{q \in B^4 : q_1^2 + q_2^2 \le \lambda(q_0^2 + q_3^2)\}$. Under the measure-preserving coordinate splitting `split2x2` : $q \mapsto ((q_0, q_3), (q_1, q_2)) \in \mathbb{R}^2 \times \mathbb{R}^2$ (`volume_preserving_split2x2`), Tonelli integrates the 2D fiber disk area $\pi \cdot f(x)$ where $f(x) := \max(0, \min(1 - \|x\|^2, \lambda\|x\|^2))$ over $x \in \mathbb{R}^2$. For $\lambda > 0$, each superlevel set $\{x : t < f(x)\}$ is the annulus $B(0, \sqrt{1 - t}) \setminus \overline{B}(0, \sqrt{t / \lambda})$ for $0 < t < T_{\max} := \lambda / (1 + \lambda)$ (and empty for $t \ge T_{\max}$), of 2D area $\pi(1 - t \cdot (1 + \lambda)/\lambda)$. By the layer-cake formula and the fundamental theorem of calculus,
$$\mu(C_\lambda) = \pi \int_0^{T_{\max}} \pi\!\left(1 - t \frac{1 + \lambda}{\lambda}\right) dt = \frac{\pi^2}{2}\cdot\frac{\lambda}{1 + \lambda} = \frac{1 - c}{2}\,\mu(B^4). \quad\square$$

### 5.2 Shrunken FCC lattice `D₃(s)` and exact 1D Voronoi-shell integral (`FCCLattice.lean`)

For $s > 0$, define the FCC lattice continuous linear equivalence `fccEquiv s hs` on $\mathbb{R}^3$ by
$$L_s(v_0, v_1, v_2) := \frac{s}{\sqrt{2}}(v_0 + v_1,\, v_0 + v_2,\, v_1 + v_2).$$
Its covolume is $|\det L_s| = s^3 / \sqrt{2}$ (`abs_det_fccEquiv`), and for $z \in \mathbb{Z}^3$,
$$\|L_s(z)\|^2 = s^2 Q(z), \qquad Q(z) := z_0^2 + z_1^2 + z_2^2 + z_0 z_1 + z_0 z_2 + z_1 z_2 \in \mathbb{Z}_{\ge 0}$$
(`norm_sq_fccEquiv_intVec`, `fccQuadForm_nonneg`). Since $2 Q(z) = (z_0 + z_1)^2 + (z_0 + z_2)^2 + (z_1 + z_2)^2$, $Q(z) = 0 \iff z = 0$ and $Q(z) = 1$ holds on exactly the $12$ kissing vectors `fccKissing12` (`card_fccKissing12`, `mem_kissing12_of_fccQuadForm_eq_one`). Whenever $s^2 > 8$, the second FCC shell $s\sqrt{2}$ exceeds $4$, so every nonzero $z \in \mathbb{Z}^3$ with $\|L_s(z)\| \le 4$ lies in `fccKissing12` and has norm $s$ (`fcc_close_step_mem_kissing12`).

For $s \in (3, 4)$ with $s^2 > 10$, define the 3D spherical-cap collision penalty (`capPenalty`)
$$P_s(r) := \begin{cases} 0, & r \le s - 3, \\ \dfrac{9 - (s - r)^2}{4 s r}, & r > s - 3, \end{cases} \qquad P_s'(r) = \frac{(s^2 - 9)/r^2 - 1}{4 s} \ge 0 \quad (r \in (s - 3, 1]).$$
By the fundamental theorem of calculus (`capPenalty_eq_lintegral_indicator`), for every $d \in [0, 1]$,
$$P_s(d) = \int_{s - 3}^{1} P_s'(r)\,\mathbf{1}_{r < d}\,dr.$$
Summing over all Voronoi cells $V_i$, swapping the sum and integrals by Tonelli, and applying Theorem 3.2 (`volume_outerShell_le` at $d = 3$) gives (`sum_lintegral_voronoi_capPenalty_le`):
$$\sum_{i=1}^n \int_{V_i} P_s(\|p - c_i\|)\,d\mu(p) \le \left(\int_{s-3}^{1} P_s'(r)(1 - r^3)\,dr\right) \mu(U_1(X)) = \mathrm{shellPenaltyIntegral}(s)\cdot \mu(U_1(X)),$$
where evaluating the elementary antiderivative yields the exact rational function (`lintegral_capPenaltyDeriv_mul_shell`):
$$\mathrm{shellPenaltyIntegral}(s) = \frac{(4 - s)^2\bigl(36 - 16(4 - s) + (4 - s)^2\bigr)}{16 s}.$$

### 5.3 Fixed-rotation edge splitting, `B⁴` integration, and instantiation at `s = 35 / 9` (`MainBound.lean`)

Fix a finite nonempty $X \subset \mathbb{R}^3$ with indexed centers $c : \mathrm{Fin}\, n \to \mathbb{R}^3$, and let $Y_{\max} \subseteq X$ be a maximum-cardinality pairwise-disjoint subcollection of closed unit balls ($\alpha := |Y_{\max}|$). For each nonzero quaternion $q \in B^4 \setminus \{0\}$, set $L_{s, q} := \mathrm{quatRotMap}\,q \circ L_s$ (`rotFccEquiv`), which has covolume $s^3 / \sqrt{2}$, and define the Borel bad-collision sets
$$\mathrm{badCell}(q, u, i) := \{p \in V_i : \|(p - c_i) + L_{s, q}(u)\| \le 3\}, \qquad \mathrm{badSet}(q, u) := \bigcup_{i=1}^n \mathrm{badCell}(q, u, i).$$

For every shift $t \in \mathrm{fundCell}(L_{s, q})$, let $V$ be the lattice points in $U_1(X)$ and let $E_{\mathrm{dir}}$ be the directed pairs $(z, z + u)$ with $z \in V$, $u \in \mathrm{fccKissing12}$, and $t + L_{s, q}(z) \in \mathrm{badCell}(q, u, \mathrm{cellIdx}(z))$. If two distinct $z_1, z_2 \in V$ have overlapping nearest-center balls ($\|c_{i_1} - c_{i_2}\| \le 2$), then $\|L_{s, q}(z_2 - z_1)\| \le 4$, forcing $z_2 - z_1 \in \mathrm{fccKissing12}$, and both $(z_1, z_2)$ and $(z_2, z_1)$ belong to $E_{\mathrm{dir}}$. Partitioning $E_{\mathrm{dir}}$ by the strict lexicographic order `ltZ` on $\mathbb{Z}^3$ produces two disjoint edge sets $E_{\mathrm{fwd}}$ and $E_{\mathrm{bwd}}$ each covering every conflict edge. Applying Lemma 3.1 to both gives $2|V| \le 2\alpha + |E_{\mathrm{dir}}|$. Integrating over $t \in \mathrm{fundCell}(L_{s, q})$ via Theorem 3.3 yields (`fixed_rotation_bound`):
$$2\,\mu(U_1(X)) \le 2\alpha \frac{s^3}{\sqrt{2}} + \sum_{u \in \mathrm{fccKissing12}} \mu(\mathrm{badSet}(q, u)).$$

Now integrate over $q \in B^4$ (which equals $B^4 \setminus \{0\}$ almost everywhere). For each kissing vector $u$ (norm $s$) and each $p \in V_i$ with $a := p - c_i$, the condition $\|a + \mathrm{quatRotMap}\,q\,w\| \le 3$ is equivalent to an inner-product cap condition whose $B^4$ measure is exactly $P_s(\|a\|)\cdot\mu(B^4)$ by Theorem 5.1 (`volume_b4_collision_eq`). Swapping the $B^4$ and $V_i$ integrals by Tonelli (`lintegral_b4_volume_badSet_le`) and applying `sum_lintegral_voronoi_capPenalty_le` across all $12$ kissing vectors cancels $\mu(B^4) > 0$ and leaves
$$2\,\mu(U_1(X)) \le 2\alpha \frac{s^3}{\sqrt{2}} + 12\,\mathrm{shellPenaltyIntegral}(s)\,\mu(U_1(X)).$$
Multiplying by $\mu(B^3) / (s^3 / \sqrt{2}) = \frac{4}{3}\pi \sqrt{2} / s^3$ proves (`unitBallCoveringRatio_3_of_spacing`):
$$\left(\frac{4}{s}\right)^3 \bigl(1 - 6\,\mathrm{shellPenaltyIntegral}(s)\bigr)\frac{\pi}{24\sqrt{2}}\,\mu(U_1(X)) \le \alpha\cdot\frac{4}{3}\pi = \mu(U_1(Y_{\max})).$$

Evaluating at $s = 35 / 9$ (`shellPenaltyIntegral_35_9`) gives $\mathrm{shellPenaltyIntegral}(35/9) = 2773 / 408240$, hence
$$\left(\frac{36}{35}\right)^3 \left(1 - \frac{2773}{68040}\right)\frac{\pi}{24\sqrt{2}} = \frac{1566408}{1500625}\cdot\frac{\pi}{24\sqrt{2}} = \frac{65267\,\pi}{1500625\sqrt{2}}$$
(`unitBallCoveringRatio_3_symbolic`). Rational bounds on $\pi$ and $\sqrt{2}$ (`Real.pi_gt_d6`, `Real.pi_lt_d4`) verify
$$\frac{\pi}{24\sqrt{2}} < \frac{9661}{100000} \le \frac{65267\,\pi}{1500625\sqrt{2}} \le f(B^3) \le \frac{1}{8}. \quad\blacksquare$$

---

## 6. Proof of Theorems 4 and 5: universal Blichfeldt non-sharpness, 4D `D₄`, and 8D `E₈` (`RadoLatticeCovering`)

This section summarizes `RadoLatticeCovering/OrthogonalHaar.lean`, `RadoLatticeCovering/ConeVolume.lean`, `RadoLatticeCovering/GeneralBound.lean`, and `RadoLatticeCovering/D4AndE8.lean`.

### 6.1 Orthogonal group `O(d)` Haar averaging and exact cone identity (`OrthogonalHaar.lean`)

Let `Orth d := Matrix.orthogonalGroup (Fin d) ℝ`. As the closed subset $\{A : A A^\top = I\}$ inside the closed cube $[-1, 1]^{d \times d}$, `Orth d` is compact (`instCompactSpaceOrth`) and a topological group (`instIsTopologicalGroupOrth`), so it carries a left-invariant Borel probability Haar measure `orthHaar d` (`instIsProbabilityMeasureOrthHaar`, `instIsMulLeftInvariantOrthHaar`).

Given any two unit vectors $u, v \in S^{d-1}$ with $u \neq v$, the Householder reflection $H_z := I - \frac{2}{\|z\|^2} z z^\top$ for $z := u - v$ (`householderMat`) belongs to `Orth d` (`householderMat_mem_orth`) and maps $u$ to $v$. Thus `Orth d` acts transitively on $S^{d-1}$ (`exists_orth_apply_eq`).

**Theorem 6.1 (Exact `O(d)` spherical-cap to ball-cone identity)** (`orthHaar_cap_mul_volume_ball_eq_cone`).
*For every $d \ge 1$ (`[NeZero d]`), unit vectors $a, w \in S^{d-1}$, and threshold $c \in \mathbb{R}$,*
$$\mu_{O(d)}\bigl(\{g \in O(d) : c \le \langle a, g w\rangle\}\bigr) \cdot \mu(B^d) = \mu\bigl(\{q \in B^d \setminus \{0\} : c \|q\| \le q_0\}\bigr).$$

*Proof.* By transitivity on $S^{d-1}$ and left-invariance of `orthHaar d`, the measure $\mu_{O(d)}(\{g : c \le \langle a, g w\rangle\})$ depends only on $c$ and equals $\mu_{O(d)}(\{g : c \le \langle e_0, g u\rangle\})$ for any unit vector $u$. Integrating the indicator $\mathbf{1}_{c\|q\| \le \langle e_0, g q\rangle}$ over $(g, q) \in O(d) \times (B^d \setminus \{0\})$ by Tonelli gives the left-hand side when integrating $g$ first (setting $u = q / \|q\|$), and gives the right-hand side when integrating $q$ first because each $g \in O(d)$ is a linear isometry preserving $B^d \setminus \{0\}$ and Lebesgue measure (`orthToLinearIsometryEquiv`). $\square$

### 6.2 Zero-trigonometry cone-volume bound and closed-form Voronoi-shell penalty (`ConeVolume.lean`)

Work in ambient dimension $m = d + 1 \ge 2$ (`[NeZero d]`). The coordinate splitting `splitFirstRestFun d : ℝ^{d+1} → ℝ × ℝ^d` is measure-preserving (`volume_preserving_splitFirstRest`) and preserves squared norms (`norm_sq_splitFirstRest`).

**Lemma 6.2 (Zero-trigonometry `B^{d+1}` cone bound)** (`volume_ball_cone_le`).
*For every $c \in (0, 1]$,*
$$\mu\bigl(\{q \in B^{d+1} \setminus \{0\} : c \|q\| \le q_0\}\bigr) \le \operatorname{ofReal}\!\left(\frac{\operatorname{vol}_d(B^d)}{\operatorname{vol}_{d+1}(B^{d+1})}\left(\frac{(2(1 - c))^{d/2}}{d + 1} + \frac{2 \cdot 2^{d/2} (1 - c)^{(d + 2)/2}}{d + 2}\right)\right)\mu(B^{d+1}).$$

*Proof.* On $\{q \in B^{d+1} \setminus \{0\} : c\|q\| \le q_0\}$, write $q = (t, y) \in \mathbb{R} \times \mathbb{R}^d$. Then $t \in (0, 1]$ and $\|y\|^2 \le \min(1 - t^2,\, ((1 - c^2)/c^2) t^2)$. Split the Fubini $t$-integral at $t = c$: on $(0, c]$ the radial bound gives $\|y\| \le \frac{\sqrt{2(1 - c)}}{c} t$, whose $d$-ball cross-section integrates to $\frac{c}{d + 1}(2(1 - c))^{d/2}\operatorname{vol}_d(B^d)$; on $(c, 1]$ the unit-ball cap bound $\|y\| \le \sqrt{2(1 - t)}$ integrates to $\frac{2 \cdot 2^{d/2}}{d + 2}(1 - c)^{(d+2)/2}\operatorname{vol}_d(B^d)$. $\square$

For lattice spacing $s \in (3, 4)$, let $K_s := \frac{3}{s(s - 3)}$ (`capSlope s`). Whenever $a \in \mathbb{R}^{d+1}$ satisfies $s - 3 < \|a\| \le 1$ and $\|w\| = s$, the collision condition $\|a + g w\| \le 3$ forces $\langle -a / \|a\|, g (w / s)\rangle \ge c(\|a\|) := \frac{\|a\|^2 + s^2 - 9}{2 s \|a\|} > 0$ with $1 - c(\|a\|) \le K_s (\|a\| - (s - 3))$. Combining Theorem 6.1 with Lemma 6.2 bounds the $O(d + 1)$ Haar collision probability by the increasing radial majorant `coneCapBound d s ‖a‖` (`orthHaar_collision_le`), which vanishes for $\|a\| \le s - 3$.

Writing `coneCapBound d s r` on $(s - 3, 1]$ as the integral of its nonnegative derivative `coneCapDeriv d s`, swapping the Voronoi sum and the 1D integral by Tonelli, applying Theorem 3.2 (`volume_outerShell_le` in $\mathbb{R}^{d+1}$), and bounding $1 - r^{d+1} \le (d + 1)(1 - r)$ yields the closed-form Voronoi-shell penalty (`sum_lintegral_voronoi_coneCap_le`, `closedShellPenalty`):
$$\sum_{i=1}^n \int_{V_i} \mathrm{coneCapBound}(d, s, \|p - c_i\|)\,d\mu(p) \le \operatorname{ofReal}\bigl(\mathrm{closedShellPenalty}(d, s)\bigr) \cdot \mu(U_1(X)),$$
where, setting $\varepsilon := 4 - s$,
$$\mathrm{closedShellPenalty}(d, s) = \frac{\operatorname{vol}_d(B^d)}{\operatorname{vol}_{d+1}(B^{d+1})}\left(\frac{2}{d + 2}(2 K_s)^{d/2}\varepsilon^{(d + 2)/2} + \frac{4(d + 1)}{(d + 2)(d + 4)} 2^{d/2} K_s^{(d + 2)/2}\varepsilon^{(d + 4)/2}\right).$$

### 6.3 General-dimension shrunken-lattice engine and universal Blichfeldt beat (`GeneralBound.lean`)

Given any full-rank lattice $L$ in $\mathbb{R}^{d+1}$, spacing $s \in (3, 4)$, and finite kissing set $K \subset \mathbb{Z}^{d+1}$ containing every nonzero $z$ with $\|L(z)\| \le 4$ (each of exact norm $s$), rotate $L$ by $g \in O(d + 1)$ (`rotLattice`). Repeating the lexicographic undirected edge-splitting argument on $\mathbb{Z}^{d+1}$ (`ltZ`, `fixed_orth_bound`), integrating over $g \in O(d + 1)$ with `orthHaar (d + 1)`, swapping integrals by Tonelli (`lintegral_orth_volume_badSet_le`), and applying `sum_lintegral_voronoi_coneCap_le` proves the parametric theorem (`unitBallCoveringRatio_of_shrunkenLattice`):
$$\mathrm{UnitBallCoveringRatio}\!\left(d + 1,\; \left(1 - \frac{|K|}{2}\,\mathrm{closedShellPenalty}(d, s)\right)\frac{\operatorname{vol}_{d+1}(B^{d+1})}{|\det L|}\right).$$

**Proof of Theorem 4** (`exists_unitBallCoveringRatio_gt_blichfeldt`, `radoUnitBallConstant_gt_blichfeldt`). Write $d = m + 1$ with $m \ge 1$. For any full-rank lattice $L$ with minimal nonzero length $\ge \ell_1 > 0$, only finitely many nonzero integer vectors lie in $\overline{B}(0, 2\ell_1)$ (`exists_finset_norm_le`), so the kissing shell $K := \{z \neq 0 : \|L(z)\| = \ell_1\}$ is finite and strictly separated from the second shell ($\ell_2 > \ell_1$). For any $\varepsilon \in (0, 1/4]$ below $(4 - 4\ell_1/\ell_2)/2$, scaling $L$ by $s / \ell_1$ with $s := 4 - \varepsilon$ sets every kissing vector to norm $s$ and puts every other nonzero vector above norm $4$. Rescaling multiplies the Blichfeldt bound by
$$\left(1 - \frac{|K|}{2}\,\mathrm{closedShellPenalty}(m, 4 - \varepsilon)\right)\left(\frac{4}{4 - \varepsilon}\right)^{m+1}.$$
By Bernoulli's inequality (`one_add_mul_le_pow`), $(4/(4 - \varepsilon))^{m+1} \ge 1 + (m + 1)\varepsilon / 4 \ge 1 + \varepsilon / 2$ since $m + 1 \ge 2$. Meanwhile, since $m \ge 1$ gives $(m + 2)/2 \ge 3/2$, the collision penalty satisfies $\frac{|K|}{2}\,\mathrm{closedShellPenalty}(m, 4 - \varepsilon) \le C \varepsilon^{3/2}$ for an explicit constant $C \ge 0$ (`closedShellPenalty_le_const_mul_eps_sqrt`). Choosing $\varepsilon := \min\!\bigl(1/4,\, (4 - 4\ell_1/\ell_2)/2,\, 1/(32(C + 1)^2)\bigr)$ makes $(1 - C\varepsilon^{3/2})(1 + \varepsilon/2) > 1$ (`gain_product_gt_one`), strictly exceeding Blichfeldt's bound. $\square$

### 6.4 Explicit 4D `D₄` and 8D `E₈` records (`D4AndE8.lean`)

Exact unit-ball volumes $\operatorname{vol}_3(B^3) = \frac{4}{3}\pi$, $\operatorname{vol}_4(B^4) = \frac{1}{2}\pi^2$, $\operatorname{vol}_7(B^7) = \frac{16}{105}\pi^3$, and $\operatorname{vol}_8(B^8) = \frac{1}{24}\pi^4$ (`unitBallVol_three`, `unitBallVol_four`, `unitBallVol_seven`, `unitBallVol_eight`) follow from Mathlib's `EuclideanSpace.volume_closedBall`.

Both lattices are given by lower-triangular integer basis maps, so determinants follow immediately from `Matrix.det_of_isLowerTriangular`:

1. **Hurwitz lattice $D_4$ at $s = 39 / 10$.** `d4Equiv s hs` scales the integer sublattice $\{w \in \mathbb{Z}^4 : 2 \mid \sum_i w_i\}$ by $s / \sqrt{2}$, giving covolume $|\det D_4(s)| = s^4 / 2$ (`abs_det_d4Equiv`) and $\|D_4(s)(z)\|^2 = \frac{s^2}{2}\sum_i w_i^2$ (`norm_sq_d4Equiv_intVec`). Since $\sum_i w_i^2$ is even and nonzero for $z \neq 0$, for $s > 3$ every nonzero vector with norm $\le 4$ satisfies $\sum_i w_i^2 = 2$, which characterizes the $24$ two-support roots `twoSupportRoots 4 1` mapped via `d4Inv` to `d4Kissing24` (`card_d4Kissing24`, `d4_close_step_mem_kissing24`). Instantiating `unitBallCoveringRatio_of_shrunkenLattice` at $s = 39 / 10$ with rational square-root bounds and $\pi > 3.1415$ proves `UnitBallCoveringRatio 4 (413 / 10000)` (`unitBallCoveringRatio_4_413_10000`), and $\pi < 3.1416$ yields $\pi^2 / 256 < 413 / 10000 \le f(B^4) \le 1 / 16$ (`rado_4d_beats_d4`, `radoUnitBallConstant_4_le_sixteenth`).
2. **Root lattice $E_8$ at $s = 27 / 7$.** `e8Equiv s hs` scales the integer sublattice $2 E_8 = \{y \in \mathbb{Z}^8 : \forall i,\, y_i \equiv y_0 \pmod 2,\; 4 \mid \sum_i y_i\}$ by $s / (2\sqrt{2})$, giving covolume $|\det E_8(s)| = s^8 / 16$ (`abs_det_e8Equiv`) and $\|E_8(s)(z)\|^2 = \frac{s^2}{8}\sum_i y_i^2$ (`norm_sq_e8Equiv_intVec`). Because $8 \mid \sum_i y_i^2$ on $2 E_8$, for $s > 3$ every nonzero vector with norm $\le 4$ satisfies $\sum_i y_i^2 = 8$, partitioning into $112$ even roots (`twoSupportRoots 8 2`) and $128$ odd-parity roots (`e8OddRoots`, constructed bijectively from `Fin 7 → Bool`), giving `e8Kissing240` of size $240$ (`card_e8Kissing240`, `e8_close_step_mem_kissing240`). Instantiating `unitBallCoveringRatio_of_shrunkenLattice` at $s = 27 / 7$ proves `UnitBallCoveringRatio 8 (126 / 100000)` (`unitBallCoveringRatio_8_126_100000`), and $\pi < 3.1416$ yields $\pi^4 / 98304 < 126 / 100000 \le f(B^8) \le 1 / 256$ (`rado_8d_beats_e8`, `radoUnitBallConstant_8_le_inv_256`). $\blacksquare$

---

## 7. Cross-reference table

### 7.1 Challenge master theorem and planar/shared modules (`RadoDiskCovering.*`)

| Mathematical result | Lean file | Declaration (`RadoDiskCovering.*`) |
|---|---|---|
| Core challenge definitions (`U_r`, `intVec`, `UnitBallCoveringRatio`, `f(B^d)`, `vol_d(B^d)`) | `Challenge.lean`, `RadoDiskCovering/ChallengeDefs.lean` | `unionClosedBalls`, `intVec`, `UnitBallCoveringRatio`, `radoUnitBallConstant`, `unitBallVol` |
| Palomar Comparator master theorem (universal Blichfeldt non-sharpness, 2D/3D/4D/8D records, `f(B^d) ≤ 1 / 2^d`) | `Challenge.lean`, `RadoLatticeCovering/Main.lean` | `rado_ball_covering_bounds` |
| Planar definitions (`U_r°`, 2D covering ratio, `f(B²)`) and disjointness/area lemmas | `RadoDiskCovering/Defs.lean` | `unionOpenBalls`, `UnitDiskCoveringRatio`, `radoUnitDiskConstant`, `disjoint_closedBall_one_iff`, `volume_closedBall_two`, `volume_closedBall_two_one`, `volume_unionClosedBalls_pairwiseDisjoint`, `volume_unionClosedBalls_eq_unionOpenBalls` |
| Planar upper bound (`f(B²) ≤ 1 / 4`), scaling, open disks | `RadoDiskCovering/Defs.lean` | `radoUnitDiskConstant_le_quarter`, `unitDiskCoveringRatio_closedBalls_of_pos`, `unitDiskCoveringRatio_openBalls_of_pos` |
| Lemma 3.1 (conflict-graph edge deletion) | `RadoDiskCovering/ConflictGraph.lean` | `exists_indep_card_add_edges_ge` |
| Theorem 3.2 (general-dimension Voronoi homothety and shell bound) | `RadoDiskCovering/VoronoiShell.lean` | `voronoiCell`, `pairwise_disjoint_voronoiCell`, `iUnion_voronoiCell_eq`, `homothety_maps_voronoiCell_subset`, `volume_unionClosedBalls_homothety`, `volume_outerShell_le` |
| Theorem 3.3 (general-dimension Blichfeldt `lintegral` identity) | `RadoDiskCovering/LatticeCounting.lean` | `fundCell`, `volume_fundCell_pos`, `volume_fundCell_le`, `existsUnique_fundCell_add_lattice`, `exists_finset_box_covering`, `lintegral_lattice_count_eq_volume` |
| Rotated hexagonal lattice, symmetry, discrete analytic bounds | `RadoDiskCovering/HexagonalLattice.lean` | `hexEquiv`, `det_hexEquiv`, `hex_close_pair_is_posStep`, `collisionSet`, `volume_collisionSet_neg`, `card_cos_ge_cos_le`, `cos_alpha_le`, `sum_sqrt_le`, `sum_by_parts_shells` |
| Theorem 1 (`π / (8 √3) < 571 / 2500 ≤ f(B²)`) | `RadoDiskCovering/MainBound.lean` | `unitDiskCoveringRatio_of_param`, `unitDiskCoveringRatio_571_2500`, `rado_1949_bound_lt_571_2500`, `le_radoUnitDiskConstant_571_2500`, `rado_unit_disks_beats_1949` |

### 7.2 3D and general-dimension unit balls (`RadoBallCovering.*`)

| Mathematical result | Lean file | Declaration (`RadoBallCovering.*`) |
|---|---|---|
| General-`d` definitions (`UnitBallCoveringRatio`, `f(B^d)`), 3D/4D ball volumes, Theorem 3 (`f(B^d) ≤ 1 / 2^d`, scaling, open balls) | `RadoBallCovering/Defs.lean` | `UnitBallCoveringRatio`, `radoUnitBallConstant`, `volume_closedBall_three`, `volume_closedBall_four`, `unitBallCoveringRatio_le_inv_two_pow`, `radoUnitBallConstant_le_inv_two_pow`, `unitBallCoveringRatio_closedBalls_of_pos`, `unitBallCoveringRatio_openBalls_of_pos` |
| Quaternion algebra, `B⁴` isometries, `quatRotMap`, transitivity on `S²` | `RadoBallCovering/QuaternionRotation.lean` | `qmul`, `qconj`, `qmul_norm_sq`, `leftMulIsometry`, `rightMulIsometry`, `quatRotMap`, `quatRotLinearIsometry`, `exists_unitQuat_rot_e3` |
| Theorem 5.1 (exact `B⁴` cone and spherical-cap volume) | `RadoBallCovering/QuaternionRotation.lean` | `split2x2`, `volume_preserving_split2x2`, `volume_b4_cone_eq`, `volume_b4_cap_eq` |
| Shrunken FCC lattice `D₃(s)`, covolume `s³ / √2`, 12 kissing vectors | `RadoBallCovering/FCCLattice.lean` | `fccEquiv`, `abs_det_fccEquiv`, `fccQuadForm`, `norm_sq_fccEquiv_intVec`, `fccKissing12`, `card_fccKissing12`, `fcc_close_step_mem_kissing12` |
| Exact 1D Tonelli + FTC Voronoi-shell cap-penalty bound | `RadoBallCovering/FCCLattice.lean` | `capPenalty`, `capPenaltyDeriv`, `shellPenaltyIntegral`, `capPenalty_eq_lintegral_indicator`, `lintegral_capPenaltyDeriv_mul_shell`, `sum_lintegral_voronoi_capPenalty_le` |
| Parametric 3D bound and Theorem 2 (`π / (24 √2) < 9661 / 100000 ≤ 65267 π / (1500625 √2) ≤ f(B³) ≤ 1 / 8`) | `RadoBallCovering/MainBound.lean` | `unitBallCoveringRatio_3_of_spacing`, `shellPenaltyIntegral_35_9`, `unitBallCoveringRatio_3_symbolic`, `fcc_bound_lt_symbolic`, `le_radoUnitBallConstant_3_symbolic`, `rat_9661_100000_le_symbolic`, `unitBallCoveringRatio_3_9661_100000`, `fcc_bound_lt_9661_100000`, `le_radoUnitBallConstant_3_9661_100000`, `rado_3d_beats_fcc`, `radoUnitBallConstant_3_le_eighth` |

### 7.3 Universal Blichfeldt non-sharpness, 4D `D₄`, and 8D `E₈` (`RadoLatticeCovering.*`)

| Mathematical result | Lean file | Declaration (`RadoLatticeCovering.*`) |
|---|---|---|
| Core `unitBallVol` definition | `RadoBallCovering/Defs.lean` | `unitBallVol` |
| Compactness of `O(d)`, Haar measure, Householder transitivity, Theorem 6.1 | `RadoLatticeCovering/OrthogonalHaar.lean` | `Orth`, `orthHaar`, `orthApply`, `householderMat`, `exists_orth_apply_eq`, `orthHaar_cap_mul_volume_ball_eq_cone` |
| Lemma 6.2 (`B^{d+1}` cone bound), radial collision bound, closed-form Voronoi-shell penalty | `RadoLatticeCovering/ConeVolume.lean` | `splitFirstRestFun`, `volume_ball_cone_le`, `capSlope`, `coneCapBound`, `closedShellPenalty`, `orthHaar_collision_le`, `sum_lintegral_voronoi_coneCap_le` |
| Parametric general-`d` engine and Theorem 4 (universal Blichfeldt non-sharpness) | `RadoLatticeCovering/GeneralBound.lean` | `rotLattice`, `unitBallCoveringRatio_of_shrunkenLattice`, `exists_unitBallCoveringRatio_gt_blichfeldt`, `radoUnitBallConstant_gt_blichfeldt` |
| Exact `B³`, `B⁴`, `B⁷`, `B⁸` volumes, structural `D₄` (24 roots) and `E₈` (240 roots), Theorem 5 | `RadoLatticeCovering/D4AndE8.lean` | `unitBallVol_three`, `unitBallVol_four`, `unitBallVol_seven`, `unitBallVol_eight`, `twoSupportRoots`, `d4Equiv`, `abs_det_d4Equiv`, `d4Kissing24`, `card_d4Kissing24`, `d4_close_step_mem_kissing24`, `unitBallCoveringRatio_4_413_10000`, `d4_bound_lt_413_10000`, `le_radoUnitBallConstant_4_413_10000`, `rado_4d_beats_d4`, `radoUnitBallConstant_4_le_sixteenth`, `e8Equiv`, `abs_det_e8Equiv`, `e8OddRoots`, `e8Kissing240`, `card_e8Kissing240`, `e8_close_step_mem_kissing240`, `unitBallCoveringRatio_8_126_100000`, `e8_bound_lt_126_100000`, `le_radoUnitBallConstant_8_126_100000`, `rado_8d_beats_e8`, `radoUnitBallConstant_8_le_inv_256` |

---

## 8. References and verification note

- R. Rado, *Some Covering Theorems (I)*, Proc. London Math. Soc. (2) **51** (1949), 232-264, Theorem 10. [DOI: 10.1112/plms/s2-51.3.232](https://doi.org/10.1112/plms/s2-51.3.232)
- M. S. Viazovska, *The sphere packing problem in dimension 8*, Annals of Mathematics **185** (2017), 991-1015. [DOI: 10.4007/annals.2017.185.3.7](https://doi.org/10.4007/annals.2017.185.3.7)
- G. M. Dall'Ara and A. Dumitrescu, *Rado's covering problem for cubes and balls: a survey*, `arXiv:2604.17509v3` (November 2026), Section 6 and Section 7.2, Open Problem 2. [arXiv:2604.17509](https://arxiv.org/abs/2604.17509)
- C. Xie and G. Ge, *On the weighted hard-core model and Rado's covering problem for congruent Euclidean balls*, `arXiv:2608.09744v2` (August 2026), Theorem 1.4. [arXiv:2608.09744](https://arxiv.org/abs/2608.09744)
- G. M. Dall'Ara and A. Dumitrescu, *Exponential improvements in Rado's covering problem*, `arXiv:2609.25288v2` (September 2026), Theorem 1.1. [arXiv:2609.25288](https://arxiv.org/abs/2609.25288)

**Verification and disclosure.** The complete formalization in `Challenge.lean`, `Solution.lean`, `RadoDiskCovering/*.lean`, `RadoBallCovering/*.lean`, and `RadoLatticeCovering/*.lean` compiles sorry-free under Lean `v4.35.0` using only standard axioms (`propext`, `Quot.sound`, `Classical.choice`) and is configured for Palomar Comparator verification of `RadoDiskCovering.rado_ball_covering_bounds` (`comparator.json`). The proof and Lean formalization were developed with AI assistance under human supervision by Toru Tanaka; they have not yet undergone independent human peer review.
