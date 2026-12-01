# Improving Radó's 1949 unit-disk covering bound to `571 / 2500`

This note gives a self-contained mathematical proof of the results formalized in Lean 4 (`v4.35.0`) in this repository. Each definition, lemma, and theorem is linked to its declaration in the `RadoDiskCovering` namespace.

---

## 1. Statements and context

Let $\mathbb{R}^d$ denote `EuclideanSpace ℝ (Fin d)` equipped with its $d$-dimensional Lebesgue measure $\mu$ (`MeasureTheory.volume`). For a finite set of centers $X \subset \mathbb{R}^d$ and a radius $r \in \mathbb{R}$, define the closed-ball union (`RadoDiskCovering.unionClosedBalls`) and open-ball union (`RadoDiskCovering.unionOpenBalls`) by
$$U_r(X) := \bigcup_{c \in X} \overline{B}(c, r), \qquad U_r^\circ(X) := \bigcup_{c \in X} B(c, r).$$
A real number $c$ is a valid planar unit-disk covering ratio (`RadoDiskCovering.UnitDiskCoveringRatio`) if every finite set $X \subset \mathbb{R}^2$ admits a subset $Y \subseteq X$ such that the closed unit disks $\{\overline{B}(y, 1) : y \in Y\}$ are pairwise disjoint and satisfy
$$\operatorname{ofReal}(c) \cdot \mu(U_1(X)) \le \mu(U_1(Y)).$$
Radó's covering constant for congruent unit disks in $\mathbb{R}^2$ (`RadoDiskCovering.radoUnitDiskConstant`) is
$$f(B^2) := \sup \{c \in \mathbb{R} : \mathrm{UnitDiskCoveringRatio}(c)\}.$$

In 1949, Richard Rado (*Some covering theorems (I)*, Proc. London Math. Soc. 51 (1949), Theorem 10) used a hexagonal lattice of minimal spacing $4$ (fundamental covolume $8\sqrt{3}$) and Blichfeldt's averaging principle to show $f(B^2) \ge \pi / (8\sqrt{3}) \approx 0.226725$. Improving this bound is Open Problem 2 in Gian Maria Dall'Ara and Adrian Dumitrescu (*Rado's covering problem for cubes and balls: a survey*, `arXiv:2604.17509v3`, Section 7.2), and $\pi / (8\sqrt{3})$ is cited as the planar state of the art in Chengfei Xie and Gennian Ge (`arXiv:2608.09744v2`).

**Theorem 1 (Improved lower bound and strict separation from 1949)** (*Lean:* `RadoDiskCovering.unitDiskCoveringRatio_571_2500`, `RadoDiskCovering.rado_1949_bound_lt_571_2500`, `RadoDiskCovering.le_radoUnitDiskConstant_571_2500`, `RadoDiskCovering.rado_unit_disks_beats_1949`).
*The constant $571 / 2500 = 0.2284$ is a valid unit-disk covering ratio, and*
$$\frac{\pi}{8\sqrt{3}} < \frac{571}{2500} \le f(B^2).$$

**Theorem 2 (Classical upper bound, scaling, and open disks)** (*Lean:* `RadoDiskCovering.radoUnitDiskConstant_le_quarter`, `RadoDiskCovering.unitDiskCoveringRatio_closedBalls_of_pos`, `RadoDiskCovering.unitDiskCoveringRatio_openBalls_of_pos`).
1. *$f(B^2) \le 1 / 4$.*
2. *Every valid unit-disk covering ratio $c$ holds for finite collections of congruent closed disks of any radius $r > 0$, and also for finite collections of congruent open disks of any radius $r > 0$.*

---

## 2. Upper bound, scaling, and open-disk corollaries

This section summarizes `RadoDiskCovering/Defs.lean`.

Two closed unit balls $\overline{B}(x, 1)$ and $\overline{B}(y, 1)$ are disjoint if and only if $\|x - y\| > 2$ (`disjoint_closedBall_one_iff`): if $\|x - y\| \le 2$, their midpoint $(x + y)/2$ lies in both balls, and the converse follows from the triangle inequality. In $\mathbb{R}^2$, $\mu(\overline{B}(c, r)) = \pi r^2$ (`volume_closedBall_two`), so a pairwise-disjoint collection $Y$ of closed unit disks has union volume $|Y| \cdot \pi$ (`volume_unionClosedBalls_pairwiseDisjoint`). For every $d \ge 1$, spheres have zero Haar measure, so $\mu(U_r(X)) = \mu(U_r^\circ(X))$ (`volume_unionClosedBalls_eq_unionOpenBalls`).

**Proof of Theorem 2(1)** (`unitDiskCoveringRatio_le_quarter`, `radoUnitDiskConstant_le_quarter`). Suppose $c > 1 / 4$ satisfies `UnitDiskCoveringRatio c`. Set $\delta := \min(1/2, (4c - 1)/(8c)) \in (0, 1)$, so $c(2 - \delta)^2 > 1$. Cover the compact unit disk $\overline{B}(0, 1)$ by finitely many open balls $B(x, \delta)$ with centers $x \in X \subseteq \overline{B}(0, 1)$. Any two centers in $X$ have distance at most $2$, so any pairwise-disjoint subcollection $Y \subseteq X$ has $|Y| \le 1$ and $\mu(U_1(Y)) \le \pi$. Meanwhile, every point $p \in \overline{B}(0, 2 - \delta)$ either lies in $\overline{B}(0, 1)$ (within $\delta < 1$ of some $x \in X$) or satisfies $1 < \|p\| \le 2 - \delta$, in which case $q := p / \|p\| \in \overline{B}(0, 1)$ lies within $\delta$ of some $x \in X$, giving $\|p - x\| \le (\|p\| - 1) + \delta \le 1$. Thus $\overline{B}(0, 2 - \delta) \subseteq U_1(X)$, yielding $c (2 - \delta)^2 \pi \le \pi$, a contradiction. Taking the supremum over valid $c$ (nonempty since $c = 0$ is witnessed by $Y = \emptyset$) gives $f(B^2) \le 1 / 4$. $\square$

**Proof of Theorem 2(2)** (`unitDiskCoveringRatio_closedBalls_of_pos`, `unitDiskCoveringRatio_openBalls_of_pos`). For any $r > 0$ and finite $X \subset \mathbb{R}^2$, apply `UnitDiskCoveringRatio c` to $r^{-1} X$ and rescale the resulting disjoint subset by $r$; Haar scaling (`Measure.addHaar_smul`) multiplies both sides by $r^2$. The open-disk version follows immediately from $B(x, r) \subseteq \overline{B}(x, r)$ and `volume_unionClosedBalls_eq_unionOpenBalls`. $\square$

---

## 3. Standalone building blocks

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

## 4. Rotated shrunken hexagonal lattice and collision geometry

This section summarizes `RadoDiskCovering/HexagonalLattice.lean`.

Let `unitVec φ` denote $(\cos \varphi, \sin \varphi) \in \mathbb{R}^2$. For $\ell > 0$ and $\theta \in \mathbb{R}$, `hexEquiv ℓ hℓ θ` is the invertible linear map sending the standard basis of $\mathbb{R}^2$ to $\ell\,\mathrm{unitVec}(\theta)$ and $\ell\,\mathrm{unitVec}(\theta + \pi/3)$. Its determinant is $\frac{\sqrt{3}}{2}\ell^2$ (`det_hexEquiv`), so $\mu(\mathrm{fundCell}(\mathrm{hexEquiv}\,\ell\,\theta)) \le \frac{\sqrt{3}}{2}\ell^2$ (`volume_fundCell_hex_le`). Every lattice vector $L(a, b)$ has squared Euclidean norm (`norm_sq_hexEquiv_intVec`)
$$\|L(a, b)\|^2 = \ell^2 (a^2 + a b + b^2).$$
Since the integer quadratic form $a^2 + a b + b^2$ never equals $2$, every nonzero $(a, b) \in \mathbb{Z}^2$ outside the six shortest steps $\pm(1, 0), \pm(0, 1), \pm(-1, 1)$ satisfies $a^2 + a b + b^2 \ge 3$ (`hex_quad_ge_three`). Writing `posStep 0 = (1, 0)`, `posStep 1 = (0, 1)`, `posStep 2 = (-1, 1)`, we obtain:

- **Shortest-step separation** (`hex_close_pair_is_posStep`): whenever $16 < 3\ell^2$, any two distinct $z_1, z_2 \in \mathbb{Z}^2$ with $\|L(z_2 - z_1)\| \le 4$ satisfy $z_2 = z_1 + \mathrm{posStep}\, k$ or $z_1 = z_2 + \mathrm{posStep}\, k$ for some $k \in \{0, 1, 2\}$.
- **Collision sets and translation symmetry** (`collisionSet`, `volume_collisionSet_neg`): for any vector $w \in \mathbb{R}^2$, define the Borel set
  $$\mathrm{collisionSet}(c, w) := \bigcup_{\substack{i, j \\ \|c_i - c_j\| \le 2}} \bigl(V_i \cap (V_j - w)\bigr).$$
  The translation $p \mapsto p + w$ maps $\mathrm{collisionSet}(c, w)$ bijectively onto $\mathrm{collisionSet}(c, -w)$, so $\mu(\mathrm{collisionSet}(c, w)) = \mu(\mathrm{collisionSet}(c, -w))$.
- **Discrete angle counting** (`card_cos_ge_cos_le`): for every $K \ge 1$, $\alpha \in [0, \pi/2]$, and $\varphi_0 \in \mathbb{R}$, among the $6K$ equally spaced angles $\varphi_a = a \pi / (3K)$ ($a \in \mathrm{Fin}(6K)$), at most $\frac{6K\alpha}{\pi} + 1$ satisfy $\cos(\varphi_a - \varphi_0) \ge \cos \alpha$.
- **Elementary analytic estimates** (`cos_alpha_le`, `sum_sqrt_le`, `sum_by_parts_shells`):
  1. Using Mathlib's `Real.cos_bound`, for $c_0 = 1004 / 1000$ and $0 \le t \le 31 / 1000$, $\alpha = c_0 \sqrt{2 t}$ satisfies $0 \le \alpha \le \pi / 2$ and $\cos \alpha \le 1 - t$.
  2. By induction on $M$, $\sum_{j=1}^M \sqrt{j} \le \frac{2}{3}(M + 1)\sqrt{M + 1}$.
  3. For any sequences $a, r$ with $a_0 = 0$ and $r_M = 1$,
     $$\sum_{j=0}^{M-1} (a_{j+1} - a_j)(1 - r_j^2) = \sum_{j=0}^{M-1} a_{j+1}(r_{j+1}^2 - r_j^2).$$

---

## 5. Proof of Theorem 1: discrete rotation averaging and shell telescoping

This section summarizes `RadoDiskCovering/MainBound.lean`.

Fix the lattice spacing $\ell_0 := 99 / 25 = 3.96$ (`spacing`), core radius $r_0 := \ell_0 - 3 = 24 / 25$ (`coreRadius`), shell width $\varepsilon_0 := 4 - \ell_0 = 1 / 25$ (`shellWidth`, chosen so $\sqrt{\varepsilon_0} = 1/5$ is rational), and cosine factor $c_0 := 1004 / 1000$ (`cosFactor`). Note that $3\ell_0^2 = 29403 / 625 > 16$ (`spacing_sq_gt`). For $M, K \ge 1$, define the uniform radial grid $r_j := r_0 + \frac{j}{M} \varepsilon_0$ (`shellRadius M j`), the cosine deficit (`cosDeficit`)
$$t(r) := \frac{9 - (\ell_0 - r)^2}{2 \ell_0 r} \in \Bigl[0, \frac{31}{1000}\Bigr] \quad (r \in [r_0, 1]),$$
and $\alpha_j := c_0 \sqrt{2 t(r_j)}$ (`alphaShell M j`).

### 5.1 Pointwise discrete-angle bound (`pointwise_collision_count_le`)

Fix a point $p \in \mathbb{R}^2$.
- If $p \notin U_1(X)$, then $p$ belongs to no `collisionSet`.
- If $p \in U_{r_0}^\circ(X)$ with Voronoi cell $V_i$, then $r := \|p - c_i\| < \ell_0 - 3$. For any $w$ with $\|w\| = \ell_0$ and $p + w \in V_j$, the triangle inequality forces $\|c_i - c_j\| \ge \|w\| - \|p - c_i\| - \|(p + w) - c_j\| > \ell_0 - (\ell_0 - 3) - 1 = 2$, so zero directions collide.
- If $p \in U_1(X) \setminus U_{r_0}^\circ(X)$ with $p \in V_i$ and $r = \|p - c_i\| \in [r_0, 1]$, let $s \in \{1, \dots, M\}$ be minimal with $r \le r_s$, and write $c_i - p = r\,\mathrm{unitVec}(\varphi_0)$. Whenever $p \in \mathrm{collisionSet}(c, \ell_0\,\mathrm{unitVec}(\varphi_a))$, the partner $p + \ell_0\,\mathrm{unitVec}(\varphi_a) \in V_j$ satisfies $\|c_i - c_j\| \le 2$ and hence $\|(p + \ell_0\,\mathrm{unitVec}(\varphi_a)) - c_i\| \le 3$. Expanding $\|\ell_0\,\mathrm{unitVec}(\varphi_a) - r\,\mathrm{unitVec}(\varphi_0)\|^2 \le 9$ gives
  $$\cos(\varphi_a - \varphi_0) \ge 1 - t(r) \ge 1 - t(r_s) \ge \cos(\alpha_s).$$
  By `card_cos_ge_cos_le`, the number of colliding directions $a \in \mathrm{Fin}(6K)$ at $p$ is at most
  $$1 + \frac{6K}{\pi} \alpha_s = \mathbf{1}_{U_1 \setminus U_{r_0}^\circ}(p) + \sum_{j=0}^{M-1} \frac{6K}{\pi}(\alpha_{j+1} - \alpha_j) \mathbf{1}_{U_1 \setminus U_{r_j}^\circ}(p),$$
  since $p \notin U_{r_j}^\circ(X)$ for every $j < s$ and $\alpha_0 = 0$.

### 5.2 Integrating over $p$ and summing over $K$ rotations (`shell_sum_bound`, `total_collision_volume_le`)

Integrating `pointwise_collision_count_le` over $p \in \mathbb{R}^2$ using Theorem 3.2 (`volume_outerShell_le`) bounds the sum of collision measures over all $6K$ directions $\varphi_a$ by
$$\left((1 - r_0^2) + \frac{6K}{\pi} \sum_{j=0}^{M-1} (\alpha_{j+1} - \alpha_j)(1 - r_j^2)\right) \mu(U_1(X)).$$
Apply summation by parts (`sum_by_parts_shells`). On each shell $[r_j, r_{j+1}]$ of width $\Delta = \varepsilon_0 / M$, we have $r_{j+1}^2 - r_j^2 \le 2 r_{j+1} \Delta$ and $r_{j+1} \sqrt{2 t(r_{j+1})} \le \sqrt{6 / \ell_0} \sqrt{r_{j+1} - r_0} = \sqrt{6 / \ell_0} \sqrt{\Delta}\sqrt{j+1}$, because $r_{j+1}(6 - (r_{j+1} - r_0)) \le 6$. Applying `sum_sqrt_le`, $\sqrt{6/\ell_0} \le 1231 / 1000$, $\varepsilon_0 \sqrt{\varepsilon_0} = 1 / 125$, and $\pi > 3.141592$ gives an upper bound $2 K \cdot \mathrm{penaltyFormula}(M, K) \cdot \mu(U_1(X))$, where (`penaltyFormula`)
$$\mathrm{penaltyFormula}(M, K) := \frac{1 - r_0^2}{2K} + \frac{4 c_0}{3.141592} \cdot \frac{1231}{1000} \cdot \frac{1}{125} \cdot \frac{M + 1}{M}\sqrt{\frac{M + 1}{M}}.$$
Because `hexEquiv` sends the three positive shortest steps at rotations $\theta_m = m \pi / (3K)$ ($m \in \mathrm{Fin}\, K$) to half of the $6K$ directions and translation symmetry (`volume_collisionSet_neg`) equates opposite directions (`sum_six_directions_eq`), cancelling the factor of $2$ gives
$$\sum_{m=0}^{K-1} \sum_{k=0}^2 \mu\bigl(\mathrm{collisionSet}(c, L_m(\mathrm{posStep}\, k))\bigr) \le K \cdot \mathrm{penaltyFormula}(M, K) \cdot \mu(U_1(X)).$$

### 5.3 Closing the contradiction (`unitDiskCoveringRatio_of_param`, `main_numerical_ineq`)

Suppose for contradiction that some nonempty finite $X \subset \mathbb{R}^2$ admits no pairwise-disjoint $Y \subseteq X$ with $\mu(U_1(Y)) \ge \mathrm{ratio} \cdot \mu(U_1(X))$. Set $C := \operatorname{ofReal}(\mathrm{ratio}/\pi) \cdot \mu(U_1(X))$. For every rotation $m \in \mathrm{Fin}\, K$ with lattice $L_m$ and every translate $t \in \mathrm{fundCell}(L_m)$, assign each lattice point $t + L_m(z) \in U_1(X)$ to its Voronoi center. By `hex_close_pair_is_posStep`, every colliding pair among the lattice points in $U_1(X)$ is covered by the shortest-step edge set $E(m, t)$. Lemma 3.1 (`exists_indep_card_add_edges_ge`) produces an independent subset $I$ whose Voronoi centers are pairwise at distance $> 2$ (hence distinct and with pairwise-disjoint closed unit disks), so $|I| < C$ and therefore
$$|V(m, t)| < C + |E(m, t)| \qquad \text{for every } t \in \mathrm{fundCell}(L_m).$$
Integrating over $\mathrm{fundCell}(L_m)$ via Theorem 3.3 (`lintegral_lattice_count_eq_volume`) preserves the strict inequality because $\mu(\mathrm{fundCell}(L_m)) > 0$ and $\mu(U_1(X)) < \infty$. Summing over $m \in \mathrm{Fin}\, K$ and applying `total_collision_volume_le` gives
$$K \cdot \mu(U_1(X)) < K \cdot \operatorname{ofReal}\!\left(\frac{\mathrm{ratio}}{\pi} \cdot \frac{\sqrt{3}}{2}\ell_0^2 + \mathrm{penaltyFormula}(M, K)\right) \cdot \mu(U_1(X)).$$
At $\mathrm{ratio} = 571 / 2500$, $M = 100000$, and $K = 1000000$, rational arithmetic with $\pi > 3.141592$ and $\sqrt{3} \le 1.732051$ proves (`main_numerical_ineq`)
$$\frac{571 / 2500}{\pi} \cdot \frac{\sqrt{3}}{2}\ell_0^2 + \mathrm{penaltyFormula}(100000, 1000000) \le 1,$$
yielding $K \cdot \mu(U_1(X)) < K \cdot \mu(U_1(X))$, a contradiction. Finally, $\pi < 3.1416$ and $\sqrt{3} > 1.732$ establish $\pi / (8\sqrt{3}) < 571 / 2500$ (`rado_1949_bound_lt_571_2500`), and `le_csSup` concludes $\pi / (8\sqrt{3}) < 571 / 2500 \le f(B^2)$. $\blacksquare$

---

## 6. Cross-reference table

| Mathematical result | Lean file | Declaration (`RadoDiskCovering.*`) |
|---|---|---|
| Core definitions (`U_r`, `U_r°`, covering ratio, `f(B²)`) | `Challenge.lean`, `RadoDiskCovering/ChallengeDefs.lean` | `unionClosedBalls`, `unionOpenBalls`, `UnitDiskCoveringRatio`, `radoUnitDiskConstant` |
| Disjointness, disk area, equal closed/open volume | `RadoDiskCovering/Defs.lean` | `disjoint_closedBall_one_iff`, `volume_closedBall_two`, `volume_closedBall_two_one`, `volume_unionClosedBalls_pairwiseDisjoint`, `volume_unionClosedBalls_eq_unionOpenBalls` |
| Theorem 2(1) (`f(B²) ≤ 1 / 4`) | `Challenge.lean`, `RadoDiskCovering/Defs.lean` | `unitDiskCoveringRatio_le_quarter`, `bddAbove_unitDiskCoveringRatio`, `radoUnitDiskConstant_le_quarter` |
| Theorem 2(2) (arbitrary radius `r > 0` and open disks) | `Challenge.lean`, `RadoDiskCovering/Defs.lean` | `unitDiskCoveringRatio_closedBalls_of_pos`, `unitDiskCoveringRatio_openBalls_of_pos` |
| Lemma 3.1 (conflict-graph edge deletion) | `RadoDiskCovering/ConflictGraph.lean` | `exists_indep_card_add_edges_ge` |
| Theorem 3.2 (general-dimension Voronoi homothety and shell bound) | `RadoDiskCovering/VoronoiShell.lean` | `voronoiCell`, `pairwise_disjoint_voronoiCell`, `iUnion_voronoiCell_eq`, `homothety_maps_voronoiCell_subset`, `volume_unionClosedBalls_homothety`, `volume_outerShell_le` |
| Theorem 3.3 (general-dimension Blichfeldt `lintegral` identity) | `RadoDiskCovering/LatticeCounting.lean` | `fundCell`, `volume_fundCell_pos`, `volume_fundCell_le`, `existsUnique_fundCell_add_lattice`, `exists_finset_box_covering`, `lintegral_lattice_count_eq_volume` |
| Rotated hexagonal lattice and shortest-step separation | `RadoDiskCovering/HexagonalLattice.lean` | `unitVec`, `hexEquiv`, `det_hexEquiv`, `volume_fundCell_hex_le`, `norm_sq_hexEquiv_intVec`, `hex_quad_ge_three`, `posStep`, `hex_close_pair_is_posStep` |
| Collision set symmetry and discrete analytic bounds | `RadoDiskCovering/HexagonalLattice.lean` | `collisionSet`, `volume_collisionSet_neg`, `card_cos_ge_cos_le`, `cos_alpha_le`, `sum_sqrt_le`, `sum_by_parts_shells` |
| Pointwise angle bound, shell sum, and rotation total | `RadoDiskCovering/MainBound.lean` | `spacing`, `coreRadius`, `shellWidth`, `cosFactor`, `shellRadius`, `cosDeficit`, `alphaShell`, `pointwise_collision_count_le`, `penaltyFormula`, `shell_sum_bound`, `total_collision_volume_le` |
| Theorem 1 (`π / (8 √3) < 571 / 2500 ≤ f(B²)`) | `Challenge.lean`, `RadoDiskCovering/MainBound.lean` | `main_numerical_ineq`, `unitDiskCoveringRatio_of_param`, `unitDiskCoveringRatio_571_2500`, `rado_1949_bound_lt_571_2500`, `le_radoUnitDiskConstant_571_2500`, `rado_unit_disks_beats_1949` |

---

## 7. References and verification note

- R. Rado, *Some Covering Theorems (I)*, Proc. London Math. Soc. (2) **51** (1949), 232-264, Theorem 10. [DOI: 10.1112/plms/s2-51.3.232](https://doi.org/10.1112/plms/s2-51.3.232)
- G. M. Dall'Ara and A. Dumitrescu, *Rado's covering problem for cubes and balls: a survey*, `arXiv:2604.17509v3` (November 2026), Section 7.2, Open Problem 2. [arXiv:2604.17509](https://arxiv.org/abs/2604.17509)
- C. Xie and G. Ge, `arXiv:2608.09744v2` (August 2026). [arXiv:2608.09744](https://arxiv.org/abs/2608.09744)
- G. M. Dall'Ara and A. Dumitrescu, `arXiv:2609.25288v2` (September 2026), Theorem 1.1. [arXiv:2609.25288](https://arxiv.org/abs/2609.25288)

**Verification and disclosure.** The complete formalization in `Challenge.lean`, `Solution.lean`, and `RadoDiskCovering/*.lean` compiles sorry-free under Lean `v4.35.0` using only standard axioms (`propext`, `Quot.sound`, `Classical.choice`) and is configured for Palomar Comparator verification (`comparator.json`). The proof and Lean formalization were developed with AI assistance under human supervision and audited by an independent cross-vendor automated review; they have not yet undergone independent human peer review.
