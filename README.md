# Erdős 332 · How fast can successive gaps grow?

Javi Lopez · 27 December 2026

The project name *Er Magnific* acknowledges Magnific’s support for computation.

Mathematics and Lean development with OpenAI Codex (Astra)

Let A be the range of a strictly increasing sequence a of natural numbers. Write hᵢ = aᵢ₊₁ − aᵢ. A signed difference belongs to D(A) when infinitely many ordered pairs of elements of A realize that difference. The [question in Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/dcfa7ca3db5d975578c930a07ceb4fe03eaa857f/FormalConjectures/ErdosProblems/332.lean#L30-L58) asks for sufficient conditions making D(A) syndetic, meaning that every interval of some fixed length meets D(A).

**A criterion on three consecutive entries.** Suppose hᵢ₊₁ ≤ hᵢ + C for a fixed C. Then D(A) is syndetic **if and only if** hᵢ ≤ K arbitrarily late for some K. The test allows arbitrarily large gaps and arbitrary downward jumps. It uses no search for pairs realizing prescribed differences.

[Compared theorem](Solution.lean#L32-L75) · [Catalogue signature](Solution.lean#L77-L79) · [Standalone statement](Challenge.lean) · [Expanded checks](Audit332.lean) · [CI](https://github.com/Javilop/erdos-332-gap-threshold/actions/workflows/verify.yml)

## Why it works

The occurrence of a positive recurrent difference forces bounded gaps to return. This observation is classical. See [Stewart and Tijdeman, p. 897](https://doi.org/10.4153/CJM-1979-085-6). In the other direction, if the gaps are unbounded, start at a late return and follow the gaps to their first crossing of a prescribed large height. Each overshoot is bounded by C. Some gap in this finite window occurs infinitely often. If all gaps are bounded, start at any late point and use the first point beyond the desired distance. The same finite pigeonhole argument works. Reflection handles negative differences.

## Exactly which controls work?

Replace C by f(hᵢ), where f is a nondecreasing function from the naturals to the naturals. The criterion works for **all** sequences obeying this control exactly when f is bounded. An unbounded f permits a counterexample. It does not force each individual sequence to be a counterexample.

For each nondecreasing g tending to infinity the same threshold holds even among sequences with all three of the following properties.

* The range has upper Banach density zero.
* The reciprocals of the positive elements have divergent sum.
* For every sufficiently large N there are strictly more than N/g(N) positive elements through N.

Given an unbounded f, choose each next gap to be the next multiple of a power of two permitted by f. Eventually all gaps of this base list are divisible by any fixed power of two. Later differences stay on a coarse grid. Differences involving the finite initial segment become too sparse to fill its holes. Repeat growing prefixes of the list to force small gaps to return. Crossing to another block costs at least the last gap, which tends to infinity. Choosing the prefix lengths to grow slowly enough gives the counting and divergence conclusions. The construction depends on g.

See [the threshold proof](https://github.com/Javilop/erdos-332-syndetic-completeness/blob/a0f4047b7fef3976de205362b9b085ea607e6676/RISE.md), [the schedule](https://github.com/Javilop/erdos-332-syndetic-completeness/blob/a0f4047b7fef3976de205362b9b085ea607e6676/FREQUENCY.md) and [the Lean proof of divergence](Erdos332Proof/Harmonic332.lean).

## A single example beyond two earlier sufficient conditions

The last clause gives a set of upper Banach density zero and unbounded gaps for which the increases are at most three. Every three consecutive integers meet D(A). Yet infinitely many translates of A have pairwise finite intersections, and the set fails both alternatives of the overlapping-progression test in Formal Conjectures.

This separates the criterion from the [packing condition in §4 of the EPAD working report](https://erdosproblemaday.com/report/332) and the [formal progression hypothesis](https://github.com/google-deepmind/formal-conjectures/blob/dcfa7ca3db5d975578c930a07ceb4fe03eaa857f/FormalConjectures/ErdosProblems/332.lean#L63-L150) associated with [Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/pdf/2611.00782v1). Both earlier sufficient implications remain valid.

Concatenate blocks of triangular numbers. A long approximate arithmetic progression cannot remain inside a block, by a finite-difference estimate for near squares. Moving between blocks often enough forces the progression to span too long an interval. This rules out the progression hypothesis even after moving every point by at most one. Choose the displacements recursively so that no two perturbed triangular numbers differ by the distance between two shifts in a rapidly increasing sequence. Repeating the same displacements in every block then gives the packing obstruction.

* [Progression argument](https://github.com/Javilop/erdos-332-syndetic-completeness/blob/a0f4047b7fef3976de205362b9b085ea607e6676/SEPARATION.md) · [Lean exclusion](Erdos332Proof/Exclusion332.lean)
* [Packing argument](https://github.com/Javilop/erdos-332-syndetic-completeness/blob/a0f4047b7fef3976de205362b9b085ea607e6676/PACKING.md) · [Choice of bits](Erdos332Proof/Lacunary332.lean) · [Combined example](Erdos332Proof/Double332.lean) · [Three-term windows and intersections](Erdos332Proof/Window332.lean)

The large-count sequences, the unperturbed example with D(A) = ℤ and the displaced example are separate witnesses. The comparison does not claim optimality of the window length three or prescribe a numerical value for an excluded difference.

## Scope and provenance

This is a self-contained repackaging of the structural results in [our earlier development](https://github.com/Javilop/erdos-332-syndetic-completeness/tree/a0f4047b7fef3976de205362b9b085ea607e6676). There the top-level answer used a uniform tail predicate. Here the answer is the condition on gap increases and returns. These predicates need not coincide. The descriptive-complexity theorems are outside this comparison. The compiler checks a precise implication. Whether it fully answers the open-ended question remains for mathematical judgment.

The [catalogue snapshot](reference/332.lean.txt) is inert text. [NOTICE](NOTICE) records its licence and provenance. The proof uses Mathlib and the sources here. It does not import the proof of the catalogue's progression variant.

## Reproduction

Use Lean 4.36.0, Git and Python 3.11 or later. From a clean checkout run

    python3 -B verify.py --sources
    lake exe cache get
    lake build Challenge Solution Audit332
    lake env python3 -B verify.py
    lake env leanchecker --fresh -v Audit332

The [workflow](.github/workflows/verify.yml) limits the Mathlib cache to the required imports. Set `LEAN_NUM_THREADS=1` on a memory-constrained host. The proof closure has no placeholders. The sole `sorry` is the isolated statement slot in Challenge, which the proof never imports. [Comparator](comparator.json) checks the combined declaration without definition overrides. All 19 axiom reports are checked against the three permitted axioms. The original catalogue signature follows from the first conjunct.

For the computational assistance, authorship, source relationships and review scope see [formalization.yaml](formalization.yaml).
