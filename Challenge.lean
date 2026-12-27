/-
The recurring differences, syndeticity and progression definitions follow
FormalConjectures/ErdosProblems/332.lean at dcfa7ca3db5d975578c930a07ceb4fe03eaa857f.
Copyright (c) 2025 The Formal Conjectures Authors. Apache License 2.0.
Copyright (c) 2026 Javi Lopez. Prepared with OpenAI Codex (Astra).
-/
module
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.PSeries
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Recurring differences and the sharp threshold for increases in successive gaps

Erdős Problem 332 asks for a sufficient condition. Here a strictly increasing
enumeration has arbitrarily late small gaps and a uniform bound on the increase
from each gap to the next. Downward jumps can be arbitrary.

The condition remains meaningful for sets of zero upper Banach density. Allowing
an unbounded nondecreasing function of the current gap spoils the universal
implication even with a divergent reciprocal series and the stated counting
lower bound. A different example meets every signed window of length three,
yet it admits infinitely many translates with pairwise finite intersections
and fails the two-progression test of the Formal Conjectures variant.
This last assertion concerns applicability of the test. Its sufficiency is
a separate result.

We reproduce the progression definitions in their original namespace to fix
the precise comparison, including the normalization of the circular gap.
-/

@[expose] public section
namespace Erdos332
open Set Filter
set_option autoImplicit false

/--
The set of numbers $D(A)$ which occur infinitely often as $a_1 - a_2$ with $a_1, a_2 \in A$.
-/
noncomputable def D_A (A : Set ℕ) : Set ℤ :=
  { d : ℤ | Set.Infinite { (a, b) : ℕ × ℕ | a ∈ A ∧ b ∈ A ∧ (a : ℤ) - (b : ℤ) = d } }

/--
A set $S \subseteq \mathbb{Z}$ has bounded gaps if it is syndetic, meaning there is a uniform
bound $M$ such that every interval of length $M$ contains an element of $S$.
-/
def HasBoundedGaps (S : Set ℤ) : Prop :=
  ∃ M : ℕ, M > 0 ∧ ∀ z : ℤ, ∃ s ∈ S, z ≤ s ∧ s < z + (M : ℤ)

/-- Two finite arithmetic progressions sharing a common step scale `g`. -/
structure Block where
  a : ℤ
  b : ℤ
  p : ℤ
  q : ℤ
  L : ℤ
  R : ℤ

/-- Points of the two finite arithmetic progressions specified by `B` at step scale `g`. -/
def points (g : ℤ) (B : Block) : Set ℤ :=
  {t | (∃ i : ℤ, 0 ≤ i ∧ i ≤ B.L ∧ t = B.a + g * B.p * i) ∨
       (∃ j : ℤ, 0 ≤ j ∧ j ≤ B.R ∧ t = B.b + g * B.q * j)}

/-- `d` occurs as a cross-difference between the two progressions of `B` at step scale `g`. -/
def cross (g : ℤ) (B : Block) (d : ℤ) : Prop :=
  ∃ i j : ℤ, 0 ≤ i ∧ i ≤ B.L ∧ 0 ≤ j ∧ j ≤ B.R ∧
    (B.a + g * B.p * i) - (B.b + g * B.q * j) = d

/-- Integer formulation of the largest circular gap of the first `H`
residues `0,v,...,(H-1)v` modulo `q`. A gap bound `G` means that every
`G` consecutive integers contains one of these residues. -/
def gapCertificate (v q : ℤ) (H : ℕ) (G : ℤ) : Prop :=
  0 < G ∧ ∀ t : ℤ, ∃ j : ℕ, j < H ∧ ∃ z : ℤ,
    t ≤ v * j + q * z ∧ v * j + q * z < t + G

/-- `A` approximates the sequence of two-progression blocks `B` at scale `g` within error `C`. -/
def approximates (A : Set ℕ) (g C : ℤ) (B : ℕ → Block) : Prop :=
  ∀ n, ∀ u ∈ points g (B n), ∃ a ∈ A, |(a : ℤ) - u| ≤ C

/-- The exact integer numerator of the largest circular gap. -/
noncomputable def maxGapNumerator (v q : ℤ) (H : ℕ) : ℕ := by
  classical
  exact if h : ∃ G : ℕ, gapCertificate v q H G then Nat.find h else 0

/-- The normalized circular gap `maxGapNumerator v q H / q`. -/
noncomputable def circularGap (v q : ℤ) (H : ℕ) : ℝ := (maxGapNumerator v q H : ℝ) / q

/-- The residue `(B.a - B.b) % g` separating the two progression bases modulo `g`. -/
def residue (g : ℤ) (B : Block) : ℤ := (B.a - B.b) % g

/-- Length of the overlap between the convex hulls of the two progressions
(with optional shift `r`). -/
noncomputable def hullOverlap (g : ℤ) (B : Block) (r : ℤ := 0) : ℝ :=
  max 0 (min ((B.a : ℝ) + g * B.p * B.L) ((B.b : ℝ) + r + g * B.q * B.R) -
    max (B.a : ℝ) ((B.b : ℝ) + r))

/-- Finite circular-gap hull test for a single block `B` at scale `g` and depth `H`. -/
def finiteHullTest (g : ℤ) (H : ℕ) (B : Block) : Prop :=
  ∃ v : ℤ, B.q ∣ B.p * v - 1 ∧
    circularGap v B.q H ≤ hullOverlap g B (residue g B) / ((g : ℝ) * B.p * B.q)

/-- Regularity and approximation hypotheses for a sequence of two-progression blocks `B`. -/
def regularModels (A : Set ℕ) (g C : ℤ) (B : ℕ → Block) : Prop :=
  0 < g ∧ 0 ≤ C ∧
  (∀ n, 0 < (B n).p) ∧ (∀ n, 0 < (B n).q) ∧
  (∀ n, IsCoprime (B n).p (B n).q) ∧
  (∀ n, 0 ≤ (B n).L) ∧ (∀ n, 0 ≤ (B n).R) ∧
  Tendsto (fun n => (B n).p) atTop atTop ∧
  Tendsto (fun n => (B n).q) atTop atTop ∧
  Tendsto (fun n => min (B n).a (B n).b) atTop atTop ∧
  approximates A g C B

/-- Sufficient progression condition: regular two-progression approximations satisfying
either bounded-contact positive hull overlap or the finite circular-gap hull test. -/
def sufficientCondition (A : Set ℕ) : Prop :=
  ∃ (g C : ℤ) (B : ℕ → Block), regularModels A g C B ∧
    ((∃ (K : ℤ) (δ : ℝ), 0 < δ ∧ ∃ᶠ n in atTop,
        δ ≤ hullOverlap g (B n) / ((g : ℝ) * (B n).p * (B n).q) ∧
          ∃ r : ℤ, |r| ≤ K ∧ cross g (B n) r) ∨
      (∃ H : ℕ, 0 < H ∧ ∃ᶠ n in atTop, finiteHullTest g H (B n)))

/-- Reciprocal tolerances suffice for zero upper Banach density. -/
def BanachZero (A : Set ℕ) : Prop :=
  ∀ K : ℕ, ∃ L : ℕ, ∀ N ≥ L, ∀ z : ℕ, K * (A ∩ Ico z (z + N)).ncard ≤ N

namespace Rise

/-- Difference of two consecutive terms. All sequences to which we apply
this function are strictly increasing. -/
def gap (a : ℕ → ℕ) (i : ℕ) := a (i + 1) - a i

/-- There is a fixed bound on some gaps arbitrarily far along the sequence. -/
def returns (a : ℕ → ℕ) : Prop :=
  ∃ K : ℕ, ∀ N : ℕ, ∃ i ≥ N, gap a i ≤ K

/-- The rise from the current gap to its successor is at most f of that gap. -/
def control (f a : ℕ → ℕ) : Prop :=
  ∀ i, gap a (i + 1) ≤ gap a i + f (gap a i)

/-- The function attains arbitrarily large values. -/
def Unbounded (f : ℕ → ℕ) : Prop := ∀ M, ∃ n, M ≤ f n

/-- A strictly increasing enumeration with recurring small gaps and
uniformly bounded upward jumps. -/
def riseCondition (A : Set ℕ) : Prop :=
  ∃ (a : ℕ → ℕ) (C : ℕ), StrictMono a ∧ A = range a ∧ returns a ∧
    ∀ i, gap a (i+1) ≤ gap a i + C

end Rise

/-- The gap-rise hypothesis supplied for the original open-ended question. -/
def erdos_332.answer : Set ℕ → Prop := Rise.riseCondition

/-- Eventual count strictly above N/g(N) (written without division), and
divergent reciprocals after omitting the initial zero term. -/
def frequentHarmonic (g a : ℕ → ℕ) : Prop :=
  (∃ B, ∀ N ≥ B, N < (range a ∩ Icc 1 N).ncard * g N) ∧
  Tendsto (fun n => ∑ i ∈ Finset.range n, (1 : ℝ) / a (i+1)) atTop atTop

/-- The translate A − t, viewed as a subset of the integers. -/
def translated (A : Set ℕ) (t : ℤ) : Set ℤ :=
  {z | ∃ a ∈ A, (a : ℤ) = z + t}

open Rise

/-- The structural criterion, its exact threshold and witnesses of its scope.
Each counting gauge g is fixed before choosing the witnessing sequence.
The last existential uses a single set and a single infinite list of shifts. -/
theorem erdos_332_gap_threshold :
    (∀ A : Set ℕ, erdos_332.answer A → HasBoundedGaps (D_A A)) ∧
    (∀ (a : ℕ → ℕ) (C : ℕ), StrictMono a → control (fun _ => C) a →
      (HasBoundedGaps (D_A (range a)) ↔ returns a)) ∧
    (∀ f : ℕ → ℕ, Monotone f →
      ((∃ C : ℕ, ∀ i, f i ≤ C) ↔
       ∀ a : ℕ → ℕ, StrictMono a → control f a → BanachZero (range a) →
         (HasBoundedGaps (D_A (range a)) ↔ returns a))) ∧
    (∀ f g : ℕ → ℕ, Monotone f → Monotone g → Unbounded g →
      ((∃ C : ℕ, ∀ i, f i ≤ C) ↔
       ∀ a : ℕ → ℕ, StrictMono a → a 0 = 0 → control f a → BanachZero (range a) →
         frequentHarmonic g a → (HasBoundedGaps (D_A (range a)) ↔ returns a))) ∧
    (∀ g : ℕ → ℕ, Monotone g → Unbounded g →
      ∃ a : ℕ → ℕ, StrictMono a ∧ a 0 = 0 ∧ control (fun _ => 1) a ∧ returns a ∧
        BanachZero (range a) ∧ Unbounded (gap a) ∧ D_A (range a) = univ ∧
        frequentHarmonic g a) ∧
    (∃ a : ℕ → ℕ, StrictMono a ∧ control (fun _ => 1) a ∧ returns a ∧
       BanachZero (range a) ∧ Unbounded (gap a) ∧ D_A (range a) = univ ∧
       erdos_332.answer (range a) ∧ ¬ sufficientCondition (range a)) ∧
    (∀ f g : ℕ → ℕ, Monotone f → Unbounded f → Monotone g → Unbounded g →
       ∃ a : ℕ → ℕ, StrictMono a ∧ a 0 = 0 ∧ control f a ∧ returns a ∧
         BanachZero (range a) ∧ ¬ HasBoundedGaps (D_A (range a)) ∧ frequentHarmonic g a) ∧
    (∃ a : ℕ → ℕ, StrictMono a ∧ control (fun _ => 3) a ∧ returns a ∧
       BanachZero (range a) ∧ Unbounded (gap a) ∧ erdos_332.answer (range a) ∧
       ¬ sufficientCondition (range a) ∧
       (∀ z : ℤ, ∃ d ∈ D_A (range a), z ≤ d ∧ d < z+3) ∧
       ∃ F : ℕ → ℤ, StrictMono F ∧ ∀ i j, i ≠ j →
         F i - F j ∉ D_A (range a) ∧
         (translated (range a) (F i) ∩ translated (range a) (F j)).Finite) := by
  sorry

end Erdos332
