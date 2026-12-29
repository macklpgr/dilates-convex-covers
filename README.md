# Sums of dilates and the cost of convex covers

[Hexagon 2612.10513](https://hexagonmath.org/2612.10513) · [interactive page](https://onlytheorems.com/paper/dilates-convex-covers)

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Finite checks](check/check.py) · [Lean statements](lean/Audit.lean)

Let $A$ be a finite nonempty set in an abelian group and write $K=|A+A|/|A|$. Choose $k$ elements of $A$ independently, multiply each by an integer of magnitude at most $2^k$ and add the results. How many different answers can there be?

**If $\log K\le k^B$ for $B>0$, there are at most $|A|K^{O((1+B)k)}$ answers.** The implied constant is absolute. Negative coefficients, zero and both endpoints are allowed. More generally, for $|\lambda_i|\le 2^b$ Theorem 1 gives

$$
\left|\sum_{i=1}^k\lambda_i\cdot A\right|\le |A|K^E,\qquad E\ll b+k\left(1+\frac{\log\log(3K)}{\log(2k)}\right).
$$

The [earlier paper](https://hexagonmath.org/2612.10376) gives $O(k\log k/\log\log k)$ for $b=k$ as $k$ grows, uniformly in $K$. That can be stronger at very large $K$. Bukh’s unrestricted question and polynomial Freiman–Ruzsa over the integers remain open.

Theorem 4 trades the number of translates against the size of a proper convex coset progression. Proposition 5 handles collisions in a parametrization. Theorem 6 and Proposition 7 show a limitation of a particular construction with phases, even on integer boxes. Proposition 8 gives a sufficient entropy condition at one scale. Theorem 9 characterizes polynomial convex covers using entropy at all scales on lattice slices.

## Checks

Run these commands from the repository root. Python 3 uses only the standard library. The paper can also be built by running Tectonic on the single TeX file in the source archive.

~~~sh
python3 -B check/check.py | diff - check/output.txt
(cd paper && tectonic main.tex)
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker Research Projections Audit
~~~

The Python checks use exact arithmetic on small cyclic groups, images of diamonds, digit blocks and entropy inequalities. The digit examples test identities at sizes below the asymptotic threshold of the obstruction.

The Lean package uses Lean and Mathlib 4.33.1. Under the namespace Bukh it proves the following.

- Entropy.growth_law gives the minimizing law estimate for every positive penalty. The formal distance uses addition, which is D(X,−Y) in the paper.
- count and coset_bound give counting estimates for the endpoint 2^k. The formal coset model counts the image before adding the subgroup times the subgroup size. This equals the progression size for the proper cover in Theorem 4.
- balanced_of_cover and fixed_range_of_cover assume coverTradeoff. The latter gives exponent 6C(1+B)k given the formal covering constant C. The formal premise uses powers of the true K and max(1, log(2 log(3K))). The small-doubling argument in Section 1 handles K near one.
- one_scale proves Proposition 8’s inequality. linear_of_scale derives Bukh’s bound assuming regularScale. This hypothesis remains open.

The general bit-height deduction, Fourier and geometric parts of Theorem 4, Proposition 5, the obstruction and the lattice-slice theorem are paper proofs. The last uses the theta bound in the Letwin–Reis–Rothvoss preprint.

The entropy dependencies in Projections and the set lemmas in Research/SetBounds.lean come from [Sharp leading exponents for sums of dilates](https://github.com/macklpgr/sums-of-dilates). The standalone estimate of that paper is excluded. Twelve ExactShin files retain the MIT notice for adaptations from [C3bRecord](https://github.com/Dimweaker/c3b-katz-tao-5435582-2985125).

This copy built from source with Lean 4.33.1 and the pinned Mathlib packages. Kernel replay passed for all 75 local modules including Audit. The [12 axiom reports](lean/audit-output.txt) list only propext, Classical.choice and Quot.sound.

## Contributions and use of AI

Mack Grenfell directed the work. GPT-6.3 Astra (Codex) found the arguments, drafted and wrote the paper, and prepared the Lean and Python checks. Claude Opus independently rederived Theorem 4 and ran small tests. Only that theorem had an independent AI check outside the project. No person has checked the proofs. The paper has not been peer reviewed.

The code is [MIT licensed](LICENSE). The paper is under [CC BY 4.0](paper/LICENSE).
