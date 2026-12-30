# Sums of dilates and the cost of convex covers

[Hexagon 2612.10513](https://hexagonmath.org/2612.10513) · [interactive page](https://onlytheorems.com/paper/dilates-convex-covers)

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Finite checks](check/check.py) · [Lean statements](lean/Audit.lean)

Let $A$ be a finite nonempty set in an abelian group and write $K=|A+A|/|A|$. Choose $k$ elements of $A$ independently, multiply each by an integer of magnitude at most $2^k$ and add the results. How many different answers can there be?

**If $\log K\le k^B$ for $B\ge 0$, there are at most $|A|K^{O((1+B)k)}$ answers.** The implied constant is absolute. Negative coefficients, zero and both endpoints are allowed. More generally, for $|\lambda_i|\le 2^b$ Theorem 1 gives

$$
\left|\sum_{i=1}^k\lambda_i\cdot A\right|\le |A|K^E,\qquad E\ll b+k\left(1+\frac{\log\log(3K)}{\log(2k)}\right).
$$

The [earlier paper](https://hexagonmath.org/2612.10376) gives $O(k\log k/\log\log k)$ for $b=k$ as $k$ grows, uniformly in $K$. That can be stronger at very large $K$. Bukh’s unrestricted question and polynomial Freiman–Ruzsa over the integers remain open.

Theorem 4 trades the number of translates against the size of a proper convex coset progression. Proposition 5 handles collisions in a parametrization. Theorem 6 and Proposition 7 show a limitation of a particular construction with phases, even on integer boxes. Proposition 8 gives a sufficient entropy condition at one scale. Theorem 9 characterizes polynomial convex covers using entropy at all scales on lattice slices.

## Using the proof

Import [ConvexCovers.Main](lean/ConvexCovers/Main.lean) for the sums of dilates. No covering premise remains in the following results.

- `Bukh.bit_height` proves Theorem 1 for a nonempty list and any real $b\ge 0$, with multiplier $4\cdot10^{60}$ in the displayed exponent.
- `Bukh.balanced` gives the estimate at $b=k$. Under $\log K\le k^B$, `Bukh.fixed_range` proves Corollary 2 with exponent $6\cdot10^{60}(1+B)k$. It includes the empty list, zero coefficients and both signed endpoints.
- `Bukh.count_total` proves Lemma 3 using the size of the actual image, even in the presence of collisions.

Import [ConvexCovers.Cover](lean/ConvexCovers/Cover.lean) for Theorem 4. For any doubling upper bound $K$, write $d=\log(3K)$ and $u=\log(2d)$. For $d\ge10^{20}$ and $1\le p\le u$, `Bukh.cover` proves a rank bound $10^7d$, a log translate count at most $10^7dp$ and a log size relative to $A$ at most $10^7dp\exp(u/(8p))$. It supplies a compact symmetric convex body with zero in its interior, a finite subgroup and an injective parametrization. Section 7 explains the finite proof.

`Bukh.construct_cover` allows any sufficiently large scale above the log doubling. In [ConvexCovers.Starting](lean/ConvexCovers/Starting.lean), `Bukh.starting_cover` specializes to the upper endpoint for every $K\ge2$, with enlarged scale and constant $10^{32}$. In Main, `Bukh.cover_tradeoff` proves the earlier `coverTradeoff` premise with $C=10^{60}$, including a separate subgroup argument for doubling below $3/2$.

`Bukh.one_scale` proves Proposition 8’s inequality. `Bukh.linear_of_scale` still requires `regularScale`. Proposition 5, Theorem 6, Proposition 7 and Theorem 9 have paper proofs only. The last uses the theta bound in the Letwin–Reis–Rothvoss preprint.

## Reproduction

Run from the repository root with Python 3, Tectonic and elan installed.

~~~sh
python3 -B check/check.py | diff - check/output.txt
(cd paper && SOURCE_DATE_EPOCH=1798588800 tectonic main.tex)
cd lean
export LEAN_NUM_THREADS=1
lake exe cache get
lake build
lake env lean -j1 -DwarningAsError=true Audit.lean | diff - audit-output.txt
lake env leanchecker -v ConvexCovers Projections Audit PFR
~~~

The Python examples use exact arithmetic on small cyclic groups, images of diamonds, digit blocks and entropy inequalities. The digit examples run below the asymptotic threshold of the obstruction. [Audit.lean](lean/Audit.lean) also checks the endpoint conventions.

The clean build used Lean and Mathlib 4.33.1 with the [pinned dependencies](lean/lake-manifest.json). [Kernel replay](lean/replay-output.txt) passed for all 93 local modules including Audit and 48 PFR modules. The [38 axiom reports](lean/audit-output.txt) list only `propext`, `Classical.choice` and `Quot.sound`.

## Sources and licences

[WeakPFR.lean](lean/ConvexCovers/WeakPFR.lean) adapts the proof of weak polynomial Freiman–Ruzsa over the integers from [teorth/pfr](https://github.com/teorth/pfr/tree/7d6404b79b11b1a89dd1b6f997a10b14c208c4ed), under [Apache 2.0](lean/PFR-LICENSE). The upstream automatic measure defaults introduced a `sorryAx` dependency in the audit on this toolchain. The local version drops these defaults and uses explicit measure parameters. The proof checks with the pinned PFR imports. The difference-set estimate retains a fraction $L^{-17}$ at integer rank at most $(40/\log 2)\log L$ when $|F-F|\le L|F|$.

The entropy dependencies in Projections and the set lemmas in ConvexCovers/SetBounds.lean come from [Sharp leading exponents for sums of dilates](https://github.com/macklpgr/sums-of-dilates). The standalone estimate of that paper is excluded. Twelve ExactShin files retain the MIT notice for adaptations from [C3bRecord](https://github.com/Dimweaker/c3b-katz-tao-5435582-2985125).

The original code is [MIT licensed](LICENSE). The paper is under [CC BY 4.0](paper/LICENSE).

## Contributions and use of AI

Mack Grenfell directed the work. GPT-6.3 Astra (Codex) found the arguments, wrote the original paper and prepared the checks. Claude Opus independently rederived Theorem 4 and ran small tests. Codex developed the finite proof and completed the Lean formalization for this revision. Separate Codex sessions checked proof steps and their interfaces. No person has checked the proofs. The paper has not been peer reviewed.
