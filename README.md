# A three-dimensional counterexample to corner splitting in Fractional Planks

Aharoni, Holzman, Krivelevich, and Meshulam conjectured that replacing a cube vertex in a generating set by one point on each incident edge preserves heftiness of its convex hull. The example below disproves their Conjecture 6.4 with a finite generating set and split points in the interiors of the three edges. [Fractional Planks, §6](https://holzman.net.technion.ac.il/files/2012/09/plank.pdf#page=10)

Work in $[0,13]^3$. Heftiness is invariant under scaling the cube and its sets together. In these coordinates a fractional plank cover of $P$ is a triple of nonnegative measurable functions $f_i:[0,13]\to[0,\infty)$ with $\sum_i f_i(x_i)\ge1$ on $P$. Its normalized width is $\frac{1}{13}\sum_i\int_0^{13} f_i(t)\,dt$. A set is hefty when the infimum of these widths is one. A probability measure on $P$ with uniform coordinate marginals certifies the lower bound by integration. [Fractional Planks, Proposition 4.2](https://holzman.net.technion.ac.il/files/2012/09/plank.pdf#page=7)

## The polytope before splitting

Let $W$ be the part of the cube satisfying

$$|x_1-5|+|x_2-5|+|x_3-5|\le10.$$

For each $b=0,1,2,3$, take the segment

$$[(1,\ 5+2b,\ 11-2b),\ (5,\ 7+2b,\ 13-2b)]$$

and its two cyclic coordinate rotations. Let $S$ consist of their endpoints, the center $(5,5,5)$ of $W$, and the origin. The twelve segments lie in $W$ because both endpoints of each have cost ten in the displayed inequality. The polytope $P=\operatorname{conv} S$ contains these segments and the short diagonal $[(0,0,0),(1,1,1)]$.

Pick one of the thirteen segments uniformly and then pick a uniform point on it. Each coordinate has the following projected intervals, with each occurrence carrying probability $1/13$.

| Interval | Occurrences |
| --- | --- |
| $[0,1]$ | One |
| $[1,5]$ | Four |
| $[5,7]$, $[7,9]$, $[9,11]$, $[11,13]$ | Two each |

Each interval receives probability equal to its length divided by thirteen. Thus every marginal is uniform on $[0,13]$. Integrating any covering inequality over the thirteen segments proves that its normalized width is at least one. The constant cover has width one, so $P$ is hefty.

## The polytope after splitting

Replace the origin in $S$ by $(5,0,0)$, $(0,5,0)$, and $(0,0,5)$. Each is in the interior of its incident cube edge and has cost ten. All other points of $S$ already lie in $W$. The new convex hull $P'$ is contained in the convex set $W$.

Put

$$f_1(t)=f_2(t)=f_3(t)=\frac{8-|t-5|}{14}.$$

These functions are nonnegative on $[0,13]$. For $x\in W$, the sum of their values is at least $(24-10)/14=1$. This is a fractional plank cover of $P'$ of normalized width

$$\frac{3}{13\cdot14}\left(8\cdot13-\frac{5^2+8^2}{2}\right)=\frac{51}{52}<1.$$

This proves the disproof. Equivalently, a law with uniform marginals would have expected cost $3(5^2+8^2)/(2\cdot13)=267/26$, above the pointwise bound ten on $P'$.

## Verification

The theorem `conjecture_6_4_counterexample` formalizes the finite generating set in the paper's unit cube, the split, the lower bound for every measurable cover, and the explicit cover of width $51/52$ after splitting. Its only axioms are Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. [Lean proof](FractionalPlanksUnitCube.lean)

From the repository root, run the following with the repository's Lean toolchain.

```sh
lake exe cache get
lake build FractionalPlanksUnitCube FractionalPlanksCertificate
python3 verify.py
```

`verify.py` checks the segment supports, their projected densities, the splinter locations, and the separating width using exact rational arithmetic. The geometric proof uses convexity and one-dimensional affine changes of variables.

## Priority and the broader conjecture

The November 26, 2026 priority check compared the statement with the published paper, searched its title, all four authors, the conjecture number, and the terms “hefty” and “splitting,” and checked citing papers. No prior disproof of this exact statement was found in the sources checked. [Chambers and Mouillé](https://arxiv.org/pdf/1604.00456), [Jiang and Polyanskii](https://arxiv.org/pdf/1703.10550), [Côté and Wang](https://arxiv.org/html/2611.25237v1#S4.SS3)

In probability terminology, the same example shows that the upper copula capacity can fall from one to at most $51/52$ under a corner split. Restricting any copula to a compact set gives a measure matching on the set. Conversely, a measure matching of mass $m<1$ can be completed to a copula by adding mass $1-m$ with the normalized unused marginal measures as independent coordinates. Measure matching duality then identifies the two invariants. [Fractional Planks, §2](https://holzman.net.technion.ac.il/files/2012/09/plank.pdf#page=3), [The upper copula capacity, §4](https://arxiv.org/html/2611.25237v1#S4)


This counterexample and its formalization were developed with OpenAI Codex.
