/-
Copyright (c) 2026 Javi Lopez. Released under Apache 2.0.
Developed with OpenAI Codex (Astra).
-/
module
public import Erdos332Proof.Harmonic332
public import Erdos332Proof.Window332

@[expose] public section
namespace Erdos332
open Set Filter
set_option autoImplicit false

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
  refine ⟨erdos_332_rise, fun _ C ha hc => iff_returns ha (C := C) hc,
    fun _ hf => threshold hf, ?_, fun _ hg hG => Scheduled.frequent_positive hg hG,
    Separation.separated, fun _ _ hf hu hg hG => Scheduled.frequent_counterexample hf hu hg hG,
    ?_⟩
  · intro f g hf hg hG
    have h := Scheduled.frequent_threshold hf hg hG
    constructor
    · exact fun hb a ha h₀ hc hz hfreq => h.mp hb a ha h₀ hc hz hfreq.1 hfreq.2
    · exact fun hp => h.mpr (fun a ha h₀ hc hz hn hd => hp a ha h₀ hc hz ⟨hn, hd⟩)
  · exact ⟨Packing.moved, Packing.moved_mono, Packing.moved_control,
      Packing.moved_returns, Separation.sparse_near Packing.moved_near, Packing.moved_unbounded,
      ⟨Packing.moved, 3, Packing.moved_mono, rfl, Packing.moved_returns, Packing.moved_control⟩,
      Separation.excluded_near Packing.moved_near, Packing.window_three,
      Packing.translations, Packing.translations_mono,
      fun _ _ h => ⟨Packing.packing h, Packing.finite_intersection h⟩⟩

/-- The original catalogue signature with the concrete gap-rise answer. -/
theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := by
  exact erdos_332_gap_threshold.1 A

end Erdos332
