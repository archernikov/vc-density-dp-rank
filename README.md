# Bounding VC density by dp-rank

This Lean 4 project proves both assertions of Theorem 1 and the proposition
in Section 10 of the working manuscript *Bounding VC density by dp-rank*
(23 December 2026).

**[Read the statement](Challenge.lean)** · [Proved declarations](Solution.lean) · [Proof guide](PROOF.md) · [Endpoint example](ENDPOINT.md) · [Verification](VERIFICATION.md) · [Metadata](formalization.yaml)

## The result

Let $p(x)$ be a consistent partial type over a named base in a complete
first-order theory $T$. The object tuple $x$ is finite. For a partitioned
formula $\varphi(x;y)$, let $\pi^*_{\varphi,p}(n)$ count the largest number
of distinct truth patterns on at most $n$ parameter tuples obtained by
realizations of $p$. Put

$$
\operatorname{vc}^*_p(\varphi)
=\inf\{e\ge 0:\ \pi^*_{\varphi,p}(n)=O(n^e)\}.
$$

**[`VC.main`](Solution.lean#L22).** If $\operatorname{dp\text{-}rk}(p)=r<\infty$, then

$$
\sup_{y,\varphi(x;y)} \operatorname{vc}^*_p(\varphi)=r.
$$

The supremum runs over all finite parameter lengths and all formulas.
There is no NIP assumption on $T$. In particular, for **each** formula
and **each** $\varepsilon>0$ there is a constant $C$ such that

$$
\pi^*_{\varphi,p}(n)\le Cn^{r+\varepsilon}\qquad(n\ge 1).
$$

The constant may depend on the formula, the type, the theory and
$\varepsilon$. [`VC.growth_of_rank`](VCdensity/DensityRank.lean#L34) proves this
estimate from the upper rank bound alone. A [single formula](VCdensity/Equivalences.lean#L325)
attains the outer supremum when the rank is finite. Its own density is
still an infimum. The statement makes no claim that $O(n^r)$ holds for
every formula.

**[`VC.home`](Solution.lean#L29).** Suppose $T$ has an infinite model and
its home sort has dp-rank $r<\infty$. Then for every $m\ge 1$,

$$
\operatorname{vc}_T(m)=mr.
$$

Here one varies an $m$-tuple and counts traces on samples of arbitrary
finite tuple length. Equivalently, $m$ is the number of parameter
variables in the primal VC-density convention. In particular the function
is $m\mapsto m$ in the dp-minimal case.

**[`VC.Endpoint.sharp`](Solution.lean#L51).** For every function
$h\colon\mathbb N\to\mathbb R$ with $h(n)\ge 1$ and $h(n)=n^{o(1)}$,
there is a countably infinite simple graph $X$ whose complete theory
is $\omega$-stable and dp-minimal. Its adjacency formula $E(x;y)$ has
dual VC-density one, yet

$$
\lim_{n\to\infty}\frac{\pi^*_{E,X}(n)}{n h(n)}=\infty.
$$

Here $\pi^*_{E,X}$ counts traces in $X$ itself. The graph can depend on $h$.
The language and formula are fixed. Taking $h=1$ gives an example with
[least integer exponent two](Solution.lean#L67). The [construction](ENDPOINT.md)
proves the rank, stability and growth assertions independently of the
density upper bound.

## Build and check

Use [Elan](https://github.com/leanprover/elan) and Git from the checkout
root. [`lean-toolchain`](lean-toolchain) selects Lean 4.36.0.
[`lake-manifest.json`](lake-manifest.json) fixes Mathlib and its eight
transitive packages. Keep that manifest for reproduction.

```sh
lake exe cache get
lake build Solution
lake build Examples
lake env lean Audit.lean | diff -u AXIOMS.txt -
```

The default `lake build` builds the solution. The cache step is optional.
For a smaller download, the [verification notes](VERIFICATION.md) give
the command that requests just the imported Mathlib modules.

On a Linux system with the Comparator sandbox available, also run

```sh
lake build Challenge
lake comparator --config=comparator.json
```

[`Challenge.lean`](Challenge.lean) imports only Mathlib. Its three intentional
`sorry` proofs let Comparator check the statements independently.
[`Solution.lean`](Solution.lean) and its imports have **no proof holes**.
Each target uses exactly `propext`, `Classical.choice` and `Quot.sound`.
The files define the same names and are compiled separately.
Import `Solution` to use the theorems.

## How to audit the statement

The [independent statement](Challenge.lean) contains all the definitions.
[`VCdensity/Basic.lean`](VCdensity/Basic.lean) gives the eight definitions
for the rank identities. [`Endpoint.lean`](Endpoint.lean) defines the graph
language, one-types over countable sets and the adjacency shatter function.

* `L : FirstOrder.Language.{0,0}` is Mathlib's one-sorted first-order
  language. Both the symbol types and the carriers of models lie in
  `Type 0`. This allows uncountable languages and models. Constants for
  the base can be included in $L$.
* `p : Set (L.Formula (Fin m))` may be infinite. `Realizes p x` imposes
  **every** formula in $p$ on the same tuple. The empty set of formulas
  specifies the full power of the home sort.
* `Depth T p r` fixes one formula and parameter arity per row, before
  quantifying over all finite lengths $n$. At each length a **single**
  array in a single model must work for every choice function
  $f:\{1,\ldots,r\}\to\{1,\ldots,n\}$. For each choice one realization
  of $p$ makes exactly the chosen cells true and all the others false.
  `HasRank T p r` means depth $r$ and absence of depth $r+1$. Depth
  zero already implies consistency.
* `Holds` evaluates a formula with fixed object and parameter coordinates.
  `traces` counts distinct subsets of sample positions. Repeating a
  parameter repeats its bit. `Growth` asks for one positive constant for
  all positive lengths, all models of $T$ and all samples.
* `dualDensity` takes the infimum of nonnegative real exponents in
  `ℝ≥0∞`, with infinity for an empty infimum. `density` then takes the
  supremum over formulas. An infinite numerical rank means unbounded
  finite depths. The numerical equality does not distinguish infinite
  cardinals.

[`VC.density_of_rank`](VCdensity/DensityRank.lean#L50) proves the uniform
version for arbitrary theories. The finite-array proof also gives
[`VC.home_rank`](VCdensity/Subadditivity.lean#L599) without needing infinitude.
This explains why the corresponding hypotheses in the compared statements
can be left unused in the proofs.

### Equivalent formulations checked in Lean

| Reader's convention | Where to look |
|---|---|
| Countably infinite ICT rows with all paths realized in one model | [`VC.depth_iff_ict`](VCdensity/Equivalences.lean#L32) |
| Count types over finite sets in one sufficiently saturated model, using eventual big-O | [`VC.has_common_model`](VCdensity/Equivalences.lean#L71), [`VC.RealizesLimits.mem_patterns_iff`](VCdensity/Equivalences.lean#L146), [`VC.RealizesLimits.density_eq_ict_sup`](VCdensity/Equivalences.lean#L357) |
| Among $r+1$ mutually indiscernible rows, one remains indiscernible over a realization | [`VC.density_le_iff_indisc`](VCdensity/Mutual.lean#L309) |
| A finite family of formulas with a common parameter arity | [`VC.jointDensity_eq`](VCdensity/Conventions.lean#L97) |
| Primal counting with $m$ parameter variables | [`VC.vcFunction_eq`](VCdensity/Conventions.lean#L147), [`VC.vcFunction_of_rank`](VCdensity/Conventions.lean#L168) |
| Numerical burden via inp-patterns, assuming NIP on the partial type | [`VC.NIPOn.density_eq_burden`](VCdensity/Burden.lean#L178) |

The library also proves [`VC.vcFunction_linear`](VCdensity/Conventions.lean#L177)
in the extended nonnegative reals, including the values at zero and infinity.
If every unary formula admits the integer exponent $k$, then every
$m$-variable formula admits exponent $mk+1$ by
[`VC.IntegerBound.arity`](VCdensity/Conventions.lean#L242).
For a type of finite rank $r$ the [least integer exponent](VCdensity/Conventions.lean#L223)
is $r$ or $r+1$.

[`Examples.lean`](Examples.lean) proves the explicit unary estimate $nk+1$
for $n$ parameter tuples of length $k$ in the empty language, applies
`VC.home` to the theory of an infinite pure set, and checks zero-length
objects and an inconsistent type. These examples are separate from the
solution's dependencies.

## Mathematical context

Kaplan, Onshuus and Usvyatsov define numerical density by an infimum on
page 18 and ask the rank-one question on page 20 of
[Additivity of the dp-rank](https://arxiv.org/pdf/1109.1601#page=20).
The parameter-arity convention follows
[Aschenbrenner, Dolich, Haskell, Macpherson and Starchenko, §3.2](https://arxiv.org/abs/1109.5438).
The question following Fact 4.9 of
[Chernikov and Jiang](https://arxiv.org/pdf/2605.18123#page=21)
uses burden in NIP theories. The bridge in [Burden.lean](VCdensity/Burden.lean)
proves the finite-depth comparison directly.

[Guingona and Hill, Definition 1.1](https://arxiv.org/pdf/1108.2554#page=2)
use a bound at the specified exponent. Their Question 1.3 in that
convention asks for the endpoint. The first two statements here concern
the numerical exponent on arbitrary samples. The third proves that
the endpoint can fail already at unary rank one.
[Johnson's earlier preprint](https://arxiv.org/abs/1108.4398) was withdrawn.
The proofs in this project take no mathematical statement from the
literature as an axiom.

## Provenance and review

This repository contains the formal proof development. The separate
working manuscript is identified by its source digest in
[`formalization.yaml`](formalization.yaml). [`PROOF.md`](PROOF.md) explains
where the Lean proof simplifies or changes its arguments.
[`ENDPOINT.md`](ENDPOINT.md) explains the explicit finite graph construction
used to prove the third statement.

The user posed the mathematical problem and requested checking,
simplification and formalization. OpenAI Codex (GPT-6) developed the
proposed mathematical proof, drafted the working manuscript, wrote the
Lean development and documentation, and ran the local checks. The record
is self-assessed. Independent human review and Palomar acceptance remain
separate steps. The [notice](NOTICE) identifies the adapted model-theoretic
and Ramsey lemmas from two related Lean projects.

Distributed under the [Apache License 2.0](LICENSE).
