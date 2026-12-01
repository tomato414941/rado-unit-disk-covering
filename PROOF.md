# Improved lower bounds for Radó's covering problem on unit disks in `ℝ²` and unit balls in `ℝ³`

This note gives a self-contained mathematical proof of the results formalized in Lean 4 (`v4.35.0`) in this repository. Each definition, lemma, and theorem is linked to its declaration in the `RadoDiskCovering` and `RadoBallCovering` namespaces.

---

## 1. Statements and context

Let $\mathbb{R}^d$ denote `EuclideanSpace ℝ (Fin d)` equipped with its $d$-dimensional Lebesgue measure $\mu$ (`MeasureTheory.volume`). For a finite set of centers $X \subset \mathbb{R}^d$ and a radius $r \in \mathbb{R}$, define the closed-ball union (`RadoDiskCovering.unionClosedBalls`) and open-ball union (`RadoDiskCovering.unionOpenBalls`) by
$$U_r(X) := \bigcup_{c \in X} \overline{B}(c, r), \qquad U_r^\circ(X) := \bigcup_{c \in X} B(c, r).$$
A real number $c$ is a valid unit-ball covering ratio in $\mathbb{R}^d$ (`RadoBallCovering.UnitBallCoveringRatio d c`, and for $d = 2$, `RadoDiskCovering.UnitDiskCoveringRatio c`) if every finite set $X \subset \mathbb{R}^d$ admits a subset $Y \subseteq X$ such that the closed unit balls $\{\overline{B}(y, 1) : y \in Y\}$ are pairwise disjoint and satisfy
$$\operatorname{ofReal}(c) \cdot \mu(U_1(X)) \le \mu(U_1(Y)).$$
Radó's covering constants are
$$f(B^2) := \sup \{c \in \mathbb{R} : \mathrm{UnitDiskCoveringRatio}(c)\}, \qquad f(B^d) := \sup \{c \in \mathbb{R} : \mathrm{UnitBallCoveringRatio}(d, c)\}$$
(`RadoDiskCovering.radoUnitDiskConstant` and `RadoBallCovering.radoUnitBallConstant d`).

In $\mathbb{R}^2$, Richard Rado (*Some covering theorems (I)*, Proc. London Math. Soc. 51 (1949), Theorem 10) used a hexagonal lattice of minimal spacing $4$ (fundamental covolume $8\sqrt{3}$) and Blichfeldt's averaging principle to show $f(B^2) \ge \pi / (8\sqrt{3}) \approx 0.226725$. Improving this bound is Open Problem 2 in Gian Maria Dall'Ara and Adrian Dumitrescu (*Rado's covering problem for cubes and balls: a survey*, `arXiv:2604.17509v3`, Section 7.2).

In $\mathbb{R}^3$, Blichfeldt's principle on the densest 3D lattice packing (the face-centered cubic lattice $D_3$ scaled to minimal spacing $4$, covolume $32\sqrt{2}$) yields the classical lower bound $f(B^3) \ge \operatorname{vol}(B^3) / (32\sqrt{2}) = \pi / (24\sqrt{2}) \approx 0.09256006$.

**Theorem 1 (Improved 2D lower bound and strict separation from 1949)** (*Lean:* `RadoDiskCovering.unitDiskCoveringRatio_571_2500`, `RadoDiskCovering.rado_1949_bound_lt_571_2500`, `RadoDiskCovering.le_radoUnitDiskConstant_571_2500`, `RadoDiskCovering.rado_unit_disks_beats_1949`).
*The constant $571 / 2500 = 0.2284$ is a valid planar unit-disk covering ratio, and*
$$\frac{\pi}{8\sqrt{3}} < \frac{571}{2500} \le f(B^2).$$

**Theorem 2 (Improved 3D lower bound and strict separation from Blichfeldt–FCC)** (*Lean:* `RadoBallCovering.unitBallCoveringRatio_3_symbolic`, `RadoBallCovering.fcc_bound_lt_symbolic`, `RadoBallCovering.le_radoUnitBallConstant_3_symbolic`, `RadoBallCovering.rat_9661_100000_le_symbolic`, `RadoBallCovering.unitBallCoveringRatio_3_9661_100000`, `RadoBallCovering.fcc_bound_lt_9661_100000`, `RadoBallCovering.le_radoUnitBallConstant_3_9661_100000`, `RadoBallCovering.rado_3d_beats_fcc`).
*The constant $65267\pi / (1500625\sqrt{2}) = (1566408 / 1500625)\cdot (\pi / (24\sqrt{2})) \approx 0.0966176$ is a valid 3D unit-ball covering ratio, and*
$$\frac{\pi}{24\sqrt{2}} < \frac{9661}{100000} \le \frac{65267\,\pi}{1500625\sqrt{2}} \le f(B^3).$$

**Theorem 3 (Classical upper bounds, scaling, and open balls in $\mathbb{R}^2$ and general $\mathbb{R}^d$)** (*Lean:* `RadoDiskCovering.radoUnitDiskConstant_le_quarter`, `RadoDiskCovering.unitDiskCoveringRatio_closedBalls_of_pos`, `RadoDiskCovering.unitDiskCoveringRatio_openBalls_of_pos`, `RadoBallCovering.radoUnitBallConstant_le_inv_two_pow`, `RadoBallCovering.radoUnitBallConstant_3_le_eighth`, `RadoBallCovering.unitBallCoveringRatio_closedBalls_of_pos`, `RadoBallCovering.unitBallCoveringRatio_openBalls_of_pos`).
1. *For every $d \ge 1$, $f(B^d) \le 1 / 2^d$; in particular $f(B^2) \le 1 / 4$ and $f(B^3) \le 1 / 8$.*
2. *Every valid unit-ball covering ratio $c$ in $\mathbb{R}^d$ holds for finite collections of congruent closed balls of any radius $r > 0$, and for $d \ge 1$ also holds for finite collections of congruent open balls of any radius $r > 0$.*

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

## 6. Cross-reference table

### 6.1 Planar unit disks and shared modules (`RadoDiskCovering.*`)

| Mathematical result | Lean file | Declaration (`RadoDiskCovering.*`) |
|---|---|---|
| Core definitions (`U_r`, `U_r°`, 2D covering ratio, `f(B²)`) | `Challenge.lean`, `RadoDiskCovering/ChallengeDefs.lean` | `unionClosedBalls`, `unionOpenBalls`, `UnitDiskCoveringRatio`, `radoUnitDiskConstant` |
| Disjointness, disk area, equal closed/open volume | `RadoDiskCovering/Defs.lean` | `disjoint_closedBall_one_iff`, `volume_closedBall_two`, `volume_closedBall_two_one`, `volume_unionClosedBalls_pairwiseDisjoint`, `volume_unionClosedBalls_eq_unionOpenBalls` |
| Planar upper bound (`f(B²) ≤ 1 / 4`), scaling, open disks | `Challenge.lean`, `RadoDiskCovering/Defs.lean` | `radoUnitDiskConstant_le_quarter`, `unitDiskCoveringRatio_closedBalls_of_pos`, `unitDiskCoveringRatio_openBalls_of_pos` |
| Lemma 3.1 (conflict-graph edge deletion) | `RadoDiskCovering/ConflictGraph.lean` | `exists_indep_card_add_edges_ge` |
| Theorem 3.2 (general-dimension Voronoi homothety and shell bound) | `RadoDiskCovering/VoronoiShell.lean` | `voronoiCell`, `pairwise_disjoint_voronoiCell`, `iUnion_voronoiCell_eq`, `homothety_maps_voronoiCell_subset`, `volume_unionClosedBalls_homothety`, `volume_outerShell_le` |
| Theorem 3.3 (general-dimension Blichfeldt `lintegral` identity) | `RadoDiskCovering/LatticeCounting.lean` | `fundCell`, `volume_fundCell_pos`, `volume_fundCell_le`, `existsUnique_fundCell_add_lattice`, `exists_finset_box_covering`, `lintegral_lattice_count_eq_volume` |
| Rotated hexagonal lattice, symmetry, discrete analytic bounds | `RadoDiskCovering/HexagonalLattice.lean` | `hexEquiv`, `det_hexEquiv`, `hex_close_pair_is_posStep`, `collisionSet`, `volume_collisionSet_neg`, `card_cos_ge_cos_le`, `cos_alpha_le`, `sum_sqrt_le`, `sum_by_parts_shells` |
| Theorem 1 (`π / (8 √3) < 571 / 2500 ≤ f(B²)`) | `Challenge.lean`, `RadoDiskCovering/MainBound.lean` | `unitDiskCoveringRatio_of_param`, `unitDiskCoveringRatio_571_2500`, `rado_1949_bound_lt_571_2500`, `le_radoUnitDiskConstant_571_2500`, `rado_unit_disks_beats_1949` |

### 6.2 3D and general-dimension unit balls (`RadoBallCovering.*`)

| Mathematical result | Lean file | Declaration (`RadoBallCovering.*`) |
|---|---|---|
| General-`d` core definitions (`UnitBallCoveringRatio`, `f(B^d)`) | `Challenge.lean`, `RadoBallCovering/ChallengeDefs.lean` | `UnitBallCoveringRatio`, `radoUnitBallConstant` |
| 3D/4D ball volumes, Theorem 3 (`f(B^d) ≤ 1 / 2^d`, scaling, open balls) | `Challenge.lean`, `RadoBallCovering/Defs.lean` | `volume_closedBall_three`, `volume_closedBall_four`, `unitBallCoveringRatio_le_inv_two_pow`, `radoUnitBallConstant_le_inv_two_pow`, `unitBallCoveringRatio_closedBalls_of_pos`, `unitBallCoveringRatio_openBalls_of_pos` |
| Quaternion algebra, `B⁴` isometries, `quatRotMap`, transitivity on `S²` | `RadoBallCovering/QuaternionRotation.lean` | `qmul`, `qconj`, `qmul_norm_sq`, `leftMulIsometry`, `rightMulIsometry`, `quatRotMap`, `quatRotLinearIsometry`, `exists_unitQuat_rot_e3` |
| Theorem 5.1 (exact `B⁴` cone and spherical-cap volume) | `RadoBallCovering/QuaternionRotation.lean` | `split2x2`, `volume_preserving_split2x2`, `volume_b4_cone_eq`, `volume_b4_cap_eq` |
| Shrunken FCC lattice `D₃(s)`, covolume `s³ / √2`, 12 kissing vectors | `RadoBallCovering/FCCLattice.lean` | `fccEquiv`, `abs_det_fccEquiv`, `fccQuadForm`, `norm_sq_fccEquiv_intVec`, `fccKissing12`, `card_fccKissing12`, `fcc_close_step_mem_kissing12` |
| Exact 1D Tonelli + FTC Voronoi-shell cap-penalty bound | `RadoBallCovering/FCCLattice.lean` | `capPenalty`, `capPenaltyDeriv`, `shellPenaltyIntegral`, `capPenalty_eq_lintegral_indicator`, `lintegral_capPenaltyDeriv_mul_shell`, `sum_lintegral_voronoi_capPenalty_le` |
| Parametric 3D bound and Theorem 2 (`π / (24 √2) < 9661 / 100000 ≤ 65267 π / (1500625 √2) ≤ f(B³) ≤ 1 / 8`) | `Challenge.lean`, `RadoBallCovering/MainBound.lean` | `unitBallCoveringRatio_3_of_spacing`, `shellPenaltyIntegral_35_9`, `unitBallCoveringRatio_3_symbolic`, `fcc_bound_lt_symbolic`, `le_radoUnitBallConstant_3_symbolic`, `rat_9661_100000_le_symbolic`, `unitBallCoveringRatio_3_9661_100000`, `fcc_bound_lt_9661_100000`, `le_radoUnitBallConstant_3_9661_100000`, `rado_3d_beats_fcc`, `radoUnitBallConstant_3_le_eighth` |

---

## 7. References and verification note

- R. Rado, *Some Covering Theorems (I)*, Proc. London Math. Soc. (2) **51** (1949), 232-264, Theorem 10. [DOI: 10.1112/plms/s2-51.3.232](https://doi.org/10.1112/plms/s2-51.3.232)
- G. M. Dall'Ara and A. Dumitrescu, *Rado's covering problem for cubes and balls: a survey*, `arXiv:2604.17509v3` (November 2026), Section 6 and Section 7.2, Open Problem 2. [arXiv:2604.17509](https://arxiv.org/abs/2604.17509)
- C. Xie and G. Ge, *On the weighted hard-core model and Rado's covering problem for congruent Euclidean balls*, `arXiv:2608.09744v2` (August 2026), Theorem 1.4. [arXiv:2608.09744](https://arxiv.org/abs/2608.09744)
- G. M. Dall'Ara and A. Dumitrescu, *Exponential improvements in Rado's covering problem*, `arXiv:2609.25288v2` (September 2026), Theorem 1.1. [arXiv:2609.25288](https://arxiv.org/abs/2609.25288)

**Verification and disclosure.** The complete formalization in `Challenge.lean`, `Solution.lean`, `RadoDiskCovering/*.lean`, and `RadoBallCovering/*.lean` compiles sorry-free under Lean `v4.35.0` using only standard axioms (`propext`, `Quot.sound`, `Classical.choice`) and is configured for Palomar Comparator verification (`comparator.json`). The proof and Lean formalization were developed with AI assistance under human supervision; they have not yet undergone independent human peer review.
