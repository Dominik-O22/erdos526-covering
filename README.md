# Covering the circle with random arcs (Erdős problem 526) in Lean 4

Put arcs of lengths `a 0, a 1, a 2, …` on a circle of length 1, with independent, uniformly random centres. Which lengths make the arcs cover the
whole circle with probability 1? Dvoretzky posed the question, it is listed as [Erdős problem 526](https://www.erdosproblems.com/526), and
L. A. Shepp answered it in 1972. This repository proves Shepp's theorem in Lean 4. The statements to check are in [Challenge.lean](Challenge.lean),
which uses only Mathlib.

## What is proved

Both criteria assume that all lengths are below 1. A bound of this kind is necessary, since an arc longer than the circle covers it alone,
whatever the other lengths are. An arc of length exactly 1 misses a single point, and that case is not treated. An arc of length 0 or less is
empty.

**Integral criterion** (`Shepp.cover_iff_integral_eq_top`). The arcs cover the circle with probability 1 if and only if

```math
\int_0^{1/4} \exp\Big(\sum_{n\ge 0} \max(a_n - t,\, 0)\Big)\, dt = \infty .
```

The lengths need no order, sign, or limit. The upper limit 1/4 is a convenient fixed number.

**Shepp's series criterion** (`Shepp.cover_iff_not_summable`). Let `b 0 ≥ b 1 ≥ …` list the positive lengths in nonincreasing order. The arcs cover
the circle with probability 1 if and only if

```math
\sum_{n\ge 0} \frac{\exp(b_0 + \dots + b_n)}{(n+1)^2} = \infty .
```

**The ordered list exists** (`Shepp.exists_antitone_rearrangement`) under the hypotheses of the problem: `a n ≥ 0`, `a n → 0`, and `∑ a n = ∞`.
Such a list exists only if infinitely many lengths are positive. With finitely many, the integral is finite, so the arcs do not cover with
probability 1.

**The covering event is open** (`Shepp.isOpen_cover`), so it is measurable, and probability 1 means almost surely.

Two things are not stated here. If a criterion fails, the theorems say that the covering probability is not 1, not that it is 0. Nothing is said
about covering every point infinitely often.

## Build and check

The project uses Lean 4.35.0 and Mathlib v4.35.0, with no other direct dependency.

```
lake exe cache get
lake build
lake comparator
```

`lake build` also checks [FormalConjecturesBridge.lean](FormalConjecturesBridge.lean), which is not one of the compared files. The four theorems
use the axioms `propext`, `Classical.choice`, and `Quot.sound` only. The kernels
[gruszka](https://github.com/jasisz/gruszka) (commit `340e165`) and [nano-lean](https://github.com/sdiehl/nano-lean) (commit `a9f57bb`) accept an
export of the four theorems.

## Idea of the proof

The strategy is the classical probabilistic one. The integral criterion comes first, for arbitrary lengths. Write `E(t)` for the sum of
`max(a n - t, 0)` over all `n`, and `E_M(t)` for the sum over the first `M` arcs.

**A finite integral prevents covering** (`Shepp526/NonCover.lean`). Only finitely many arcs are then longer than 1/4. Let `L` be the length of the
part of `[0, 1/4]` that the first `M` arcs miss. Independence writes the first moment of `L` as a product over the arcs and the second as an
integral of such products, and the finite integral bounds `E[L²]` by a constant times `(E[L])²`, uniformly in `M`. The long arcs enter only through the probability that they miss one point. By the
Paley–Zygmund inequality, `L > 0` with probability at least some `δ > 0` for every `M`. The sets of missed points are compact and decrease with `M`,
so with probability at least `δ` some point is missed by all arcs.

**An infinite integral forces covering** (`Shepp526/Core.lean`). Cut every length to the interval `[0, 1/4]`. If the cut arcs cover, so do the
original ones.

- If the squares of the cut lengths have an infinite sum, then for every `ε > 0` some stage `M` and some scale `t` satisfy
  `exp(-E_M(t)) ≤ ε t`. A union bound over a grid of spacing `t/2` finishes.
- If the sum of the squares is finite, the integral stays infinite after the cut. Take a grid on a quarter of the circle. A point of the quarter
  that the first `M` arcs miss forces a grid point to be missed by slightly shorter arcs. Look at the first such grid point `g` for the shorter
  arcs. A correlation inequality, proved by induction on the arcs (`Shepp526/Correlation.lean`), says that, given this, a point `g + s` to the
  right of `g` is missed with probability at least `Q(s)/P`. Here `P` is the probability of missing one point and `Q(s)` the
  probability of missing two points at distance `s`. Integration over `s` and summation over `g` give
  `P(some grid point is missed) · ∫ Q ≤ P²/2` (`Shepp526/Window.lean`). Finite squares make `Q(s)/P²` comparable to `exp(E_M(s))`, and the integral
  of `exp(E_M)` tends to infinity.

**For ordered lengths the integral and the series diverge together** (`Shepp526/Series.lean`). Write `S_n = b 0 + ⋯ + b (n-1)`.

- On `[1/(n+5), 1/(n+4))` the first `n + 4` arcs give `E(t) ≥ S_(n+4) - 1`. These intervals are disjoint, so a divergent series forces an infinite
  integral.
- If the series converges, the lengths tend to 0. Cut the integral at the lengths. On `[b (n+1), b n)` exactly the arcs `0, …, n` are longer than `t`, so the piece has the
  closed form `(exp(T_(n+1)) - exp(T_n))/(n+1)` with `T_n = S_n - n · b n`. The numbers `T_n` increase and `T_n ≤ S_n`. Summation by parts bounds
  the sum of the pieces by a multiple of the series.

The integral does not depend on the order of the lengths or on the lengths that are not positive, which gives the series criterion for `a`.

## Relation to other formalizations

[plby/lean-proofs](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos526.lean) already
has a Lean proof of Shepp's theorem (formal authors listed there: Codex and GPT-5.6 Sol). **This repository is not independent of it.** The AI agent
that wrote the paper outline for this proof had read that code, which has no licence. The agent that wrote the proof in Lean worked from the outline
and did not open it. No proof code was copied.

- The compared statements follow plby's definitions: the same probability model, the same condition on the ordered list, and the same form of the
  series. They were written after reading those definitions.
- Both proofs use the same classical strategy, the same integral, and the same correlation induction. Here the induction runs on the product
  measure itself instead of a finite model.
- The comparison of the integral with the series is a different argument: the integral is cut at the lengths and summed by parts, where plby's code
  uses a discrete Hardy inequality and Jensen's inequality.
- The public theorems there concern covering every point infinitely often, under the hypotheses of the problem. Its internal lemmas already prove
  both directions for covering at least once with arcs of length at most 1/4: from the integral when the squares of the lengths have a finite sum,
  and separately for nonincreasing lengths when the sum is infinite. The theorems here state the integral criterion for any lengths below 1, with no
  order, sign, or limit condition.

Two open pull requests to [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures),
[#6323](https://github.com/google-deepmind/formal-conjectures/pull/6323) and
[#7076](https://github.com/google-deepmind/formal-conjectures/pull/7076), state the problem.
[FormalConjecturesBridge.lean](FormalConjecturesBridge.lean) derives the main statement `erdos_526` of each from the theorems here.
[atlas-lean](https://github.com/facebookresearch/atlas-lean/blob/869a85508ca793a804f62285b412b94760cec605/WantedExt/Probability/RandomArcCoveringErdosProblem526Wanted.lean)
has a statement without proof.

## Provenance

AI agents (Claude, in Claude Code) did the work under human direction.

- Claude Opus 5.5 wrote a paper outline, after reading plby's formalization and from its knowledge of the classical argument. It did not consult
  Shepp's paper or Kahane's book.
- A second Claude Opus 5.5 agent proved the theorem in Lean from that outline, and changed the route in places.
- Claude Sonnet 5.5 wrote the compared statements, assembled this repository, and wrote this text.
- Another Claude Opus 5.5 agent reviewed the statements and the text against the Lean and against plby's code. Its findings on wording and
  provenance are corrected here.

No human mathematician has reviewed the argument or the Lean code. The theorem is Shepp's, and nothing here is claimed to be new mathematics.

## References

- A. Dvoretzky, On covering a circle by randomly placed arcs, *Proc. Nat. Acad. Sci. USA* 42 (1956), 199–203.
- L. A. Shepp, Covering the circle with random arcs, *Israel J. Math.* 11 (1972), 328–345.
- J.-P. Kahane, *Some Random Series of Functions*, 2nd ed., Cambridge University Press, 1985, chapter 11.

Licence: Apache-2.0.
