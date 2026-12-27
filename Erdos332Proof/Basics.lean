/-
The recurring differences, syndeticity and progression definitions follow
FormalConjectures/ErdosProblems/332.lean at dcfa7ca3db5d975578c930a07ceb4fe03eaa857f.
Copyright (c) 2025 The Formal Conjectures Authors. Apache License 2.0.
Copyright (c) 2026 Javi Lopez. Prepared with OpenAI Codex (Astra).
-/
module
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Bounds.Lattice
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Choose

@[expose] public section

namespace Erdos332
open Set
open scoped Classical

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

def witnesses (A : Set ℕ) (d : ℤ) : Set (ℕ × ℕ) :=
  {p | p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ) - p.2 = d}

theorem mem_iff (A : Set ℕ) (d : ℤ) :
    d ∈ D_A A ↔ ∀ N : ℕ, ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ N ≤ a ∧ N ≤ b ∧ (a : ℤ) - b = d := by
  change (witnesses A d).Infinite ↔ _
  constructor
  · intro h N
    obtain ⟨⟨a,b⟩,hp,hout⟩ := h.exists_notMem_finite
      ((finite_Iic (N + d.natAbs)).prod (finite_Iic (N + d.natAbs)))
    change ¬ (a ≤ N + d.natAbs ∧ b ≤ N + d.natAbs) at hout
    change a ∈ A ∧ b ∈ A ∧ (a : ℤ) - b = d at hp
    exact ⟨a,b,hp.1,hp.2.1,by omega,by omega,hp.2.2⟩
  · intro h hfin
    obtain ⟨B,hB⟩ := (hfin.image Prod.fst).bddAbove
    obtain ⟨a,b,ha,hb,hN,_,hd⟩ := h (B+1)
    have : a ≤ B := hB ⟨(a,b),⟨ha,hb,hd⟩,rfl⟩
    omega

/-- Only individual membership queries, no recurrence predicate, occur in the matrix. -/
def window (A : Set ℕ) (M N : ℕ) (z : ℤ) : Prop :=
  ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ N ≤ a ∧ N ≤ b ∧
    z ≤ (a : ℤ) - b ∧ (a : ℤ) - b < z + M

def UniformTails (A : Set ℕ) : Prop :=
  ∃ M : ℕ, M > 0 ∧ ∀ (N : ℕ) (z : ℤ), window A M N z

theorem tails_iff (A : Set ℕ) : UniformTails A ↔ HasBoundedGaps (D_A A) := by
  constructor
  · rintro ⟨M,hM,h⟩
    refine ⟨M,hM,fun z => ?_⟩
    by_contra hn
    have small : ∀ d ∈ Ico z (z+(M : ℤ)), (witnesses A d).Finite := by
      intro d hd
      by_contra hi
      exact hn ⟨d,hi,hd.1,hd.2⟩
    obtain ⟨B,hB⟩ := (((finite_Ico z (z+(M : ℤ))).biUnion small).image Prod.fst).bddAbove
    obtain ⟨a,b,ha,hb,ha',_,hl,hu⟩ := h (B+1) z
    have bound : a ≤ B := by
      apply hB
      exact ⟨(a,b), mem_biUnion ⟨hl,hu⟩ ⟨ha,hb,rfl⟩, rfl⟩
    omega
  · rintro ⟨M,hM,h⟩
    refine ⟨M,hM,fun N z => ?_⟩
    obtain ⟨d,hd,hl,hu⟩ := h z
    obtain ⟨a,b,ha,hb,ha',hb',he⟩ := (mem_iff A d).mp hd N
    exact ⟨a,b,ha,hb,ha',hb',by omega,by omega⟩

/-- The equivalent unsigned, inclusive-window formulation in the manuscript. -/
def NaturalTails (A : Set ℕ) : Prop :=
  ∃ M : ℕ, ∀ N n : ℕ, ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ N ≤ a ∧ a < b ∧
    n ≤ b - a ∧ b - a ≤ n + M

theorem natural_iff (A : Set ℕ) : NaturalTails A ↔ HasBoundedGaps (D_A A) := by
  rw [← tails_iff]
  constructor
  · rintro ⟨M,h⟩
    refine ⟨2*M+3,by omega,fun N z => ?_⟩
    by_cases hz : 0 ≤ z
    · obtain ⟨a,b,ha,hb,hN,hab,h₁,h₂⟩ := h N z.toNat
      exact ⟨b,a,hb,ha,by omega,hN,by omega,by omega⟩
    by_cases hw : z + M ≤ 0
    · obtain ⟨a,b,ha,hb,hN,hab,h₁,h₂⟩ := h N (-z - M).toNat
      exact ⟨a,b,ha,hb,hN,by omega,by omega,by omega⟩
    · obtain ⟨a,b,ha,hb,hN,hab,h₁,h₂⟩ := h N 0
      exact ⟨b,a,hb,ha,by omega,hN,by omega,by omega⟩
  · rintro ⟨M,_,h⟩
    refine ⟨M,fun N n => ?_⟩
    obtain ⟨b,a,hb,ha,_,hN,hl,hu⟩ := h N (n+1)
    exact ⟨a,b,ha,hb,hN,by omega,by omega,by omega⟩

theorem zero_mem {A : Set ℕ} {d : ℤ} (h : d ∈ D_A A) : (0 : ℤ) ∈ D_A A := by
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨a,_,ha,_,hN,_,_⟩ := (mem_iff _ _).mp h N
  exact ⟨a,a,ha,ha,hN,hN,sub_self _⟩

/-- Reciprocal tolerances suffice for zero upper Banach density. -/
def BanachZero (A : Set ℕ) : Prop :=
  ∀ K : ℕ, ∃ L : ℕ, ∀ N ≥ L, ∀ z : ℕ, K * (A ∩ Ico z (z + N)).ncard ≤ N

end Erdos332
