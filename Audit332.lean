/-
Copyright (c) 2026 Javi Lopez. Released under Apache 2.0.
Developed with OpenAI Codex (Astra).
-/
module
public import Solution

/-!
# Checks of the quantified statements for Erdős problem 332

These are deliberately expanded projections of the single compared result.
They check the orientation of the gap condition, the quantifiers for zero upper
Banach density, the order of the counting gauge and the witnesses, and the use
of a single set for both separation conclusions.
-/

@[expose] public section
namespace Erdos332
open Set Filter Rise
set_option autoImplicit false

-- Keep the original question signature accessible independently.
example (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := erdos_332 A

-- The witness pairs are ordered natural numbers and the intervals are signed.
example (A : Set ℕ) :
    (∃ (a : ℕ → ℕ) (C : ℕ), StrictMono a ∧ A = range a ∧
       (∃ K : ℕ, ∀ N : ℕ, ∃ i ≥ N, a (i + 1) - a i ≤ K) ∧
       ∀ i, a (i + 2) - a (i + 1) ≤ a (i + 1) - a i + C) →
    ∃ M : ℕ, M > 0 ∧ ∀ z : ℤ, ∃ s : ℤ,
       {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ) - (p.2 : ℤ) = s}.Infinite ∧
       z ≤ s ∧ s < z + (M : ℤ) :=
  erdos_332_gap_threshold.1 A

-- No density hypothesis is needed here.
example (a : ℕ → ℕ) (C : ℕ) (ha : StrictMono a)
    (hc : ∀ i, gap a (i + 1) ≤ gap a i + C) :
    HasBoundedGaps (D_A (range a)) ↔ ∃ K : ℕ, ∀ N : ℕ, ∃ i ≥ N, gap a i ≤ K :=
  erdos_332_gap_threshold.2.1 a C ha hc

example (f : ℕ → ℕ) (hf : Monotone f) :
    (∃ C : ℕ, ∀ i, f i ≤ C) ↔
      ∀ a : ℕ → ℕ, StrictMono a → (∀ i, gap a (i + 1) ≤ gap a i + f (gap a i)) →
        (∀ K : ℕ, ∃ L : ℕ, ∀ N ≥ L, ∀ z : ℕ, K * (range a ∩ Ico z (z + N)).ncard ≤ N) →
        (HasBoundedGaps (D_A (range a)) ↔ returns a) :=
  erdos_332_gap_threshold.2.2.1 f hf

example (f g : ℕ → ℕ) (hf : Monotone f) (hg : Monotone g) (hu : ∀ M, ∃ n, M ≤ g n) :
    (∃ C : ℕ, ∀ i, f i ≤ C) ↔
      ∀ a : ℕ → ℕ, StrictMono a → a 0 = 0 → control f a → BanachZero (range a) →
        ((∃ B, ∀ N ≥ B, N < (range a ∩ Icc 1 N).ncard * g N) ∧
          Tendsto (fun n => ∑ i ∈ Finset.range n, (1 : ℝ) / a (i+1)) atTop atTop) →
        (HasBoundedGaps (D_A (range a)) ↔ returns a) :=
  erdos_332_gap_threshold.2.2.2.1 f g hf hg hu

example (g : ℕ → ℕ) (hg : Monotone g) (hu : Unbounded g) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ a 0 = 0 ∧ control (fun _ => 1) a ∧ returns a ∧
      BanachZero (range a) ∧ Unbounded (gap a) ∧ D_A (range a) = univ ∧ frequentHarmonic g a :=
  erdos_332_gap_threshold.2.2.2.2.1 g hg hu

example : ∃ a : ℕ → ℕ, StrictMono a ∧ control (fun _ => 1) a ∧ returns a ∧
    BanachZero (range a) ∧ Unbounded (gap a) ∧ D_A (range a) = univ ∧
    riseCondition (range a) ∧ ¬ sufficientCondition (range a) :=
  erdos_332_gap_threshold.2.2.2.2.2.1

example (f g : ℕ → ℕ) (hf : Monotone f) (hu : Unbounded f) (hg : Monotone g) (hv : Unbounded g) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ a 0 = 0 ∧ control f a ∧ returns a ∧
      BanachZero (range a) ∧ ¬ HasBoundedGaps (D_A (range a)) ∧ frequentHarmonic g a :=
  erdos_332_gap_threshold.2.2.2.2.2.2.1 f g hf hu hg hv

example : ∃ a : ℕ → ℕ, StrictMono a ∧ control (fun _ => 3) a ∧ returns a ∧
    BanachZero (range a) ∧ Unbounded (gap a) ∧ riseCondition (range a) ∧
    ¬ sufficientCondition (range a) ∧
    (∀ z : ℤ, ∃ d ∈ D_A (range a), z ≤ d ∧ d < z+3) ∧
    ∃ F : ℕ → ℤ, StrictMono F ∧ ∀ i j, i ≠ j →
      F i - F j ∉ D_A (range a) ∧
      ({z : ℤ | ∃ x ∈ range a, (x : ℤ) = z + F i} ∩
       {z : ℤ | ∃ x ∈ range a, (x : ℤ) = z + F j}).Finite :=
  erdos_332_gap_threshold.2.2.2.2.2.2.2

-- The exposed bounds do not silently elaborate to these stronger or altered types.
example (a f : ℕ → ℕ) (h : control f a) : control f a := by
  fail_if_success have _changed : ∀ i, gap a (i + 1) ≤ gap a i + f i := h
  exact h

example (z : ℤ) : ∃ d ∈ D_A (range Packing.moved), z ≤ d ∧ d < z + 3 := by
  fail_if_success have _changed : ∃ d ∈ D_A (range Packing.moved), z ≤ d ∧ d < z + 2 :=
    Packing.window_three z
  exact Packing.window_three z

example (i j : ℕ) (h : i ≠ j) : (Packing.shifted i ∩ Packing.shifted j).Finite := by
  fail_if_success have _changed : Disjoint (Packing.shifted i) (Packing.shifted j) :=
    Packing.finite_intersection h
  exact Packing.finite_intersection h

#print axioms erdos_332_gap_threshold
#print axioms erdos_332
#print axioms Rise.erdos_332_rise
#print axioms Rise.necessary
#print axioms Rise.sufficient
#print axioms Rise.iff_returns
#print axioms Rise.threshold
#print axioms Rise.unbounded_counterexample
#print axioms Scheduled.frequent_positive
#print axioms Scheduled.frequent_counterexample
#print axioms Scheduled.frequent_threshold
#print axioms Separation.excluded
#print axioms Separation.separated
#print axioms Separation.excluded_near
#print axioms Packing.moved_control
#print axioms Packing.double_separation
#print axioms Packing.packing
#print axioms Packing.window_three
#print axioms Packing.finite_intersection

end Erdos332
