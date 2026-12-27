/-
Copyright (c) 2026 Javi Lopez. Released under Apache 2.0.
Developed with OpenAI Codex (Astra).
-/
module
public import Erdos332Proof.Double332

@[expose] public section

/-! Explicit packing by translates with pairwise finite intersections,
and a length-three signed window bound for exactly the same set. -/

namespace Erdos332.Rise.Packing

open Set (range)
set_option autoImplicit false

def shifted (i : ℕ) : Set ℤ :=
  {z | ∃ a ∈ range moved, (a : ℤ) = z + translations i}

theorem finite_intersection {i j : ℕ} (h : i ≠ j) :
    (shifted i ∩ shifted j).Finite := by
  let W := witnesses (range moved) (translations i - translations j)
  have hW : W.Finite := by
    by_contra hb
    exact packing h hb
  let origin := fun p : ℕ × ℕ => (p.1 : ℤ) - translations i
  apply (hW.image origin).subset
  rintro z ⟨⟨a,ha,he⟩,⟨b,hb,hf⟩⟩
  have heq : (a : ℤ) - b = translations i - translations j := by omega
  exact ⟨(a,b),⟨ha,hb,heq⟩,by change (a : ℤ) - translations i = z; omega⟩

lemma positive_window (n : ℕ) :
    ∃ d ∈ D_A (range moved), (n : ℤ) ≤ d ∧ d < (n : ℤ)+3 := by
  refine ⟨_,recurring (Nat.lt_succ_self n),?_⟩
  have := bits_le n
  rw [tri]
  have := bits_le n.succ
  omega

theorem window_three (z : ℤ) : ∃ d ∈ D_A (range moved), z ≤ d ∧ d < z+3 := by
  by_cases hz : 0 ≤ z
  · obtain ⟨d,h,h₁,h₂⟩ := positive_window z.toNat
    exact ⟨d,h,by omega,by omega⟩
  by_cases hnear : -2 ≤ z
  · exact ⟨0,zero_mem (recurring (show 0 < 1 by decide)),by omega,by omega⟩
  obtain ⟨d,h,h₁,h₂⟩ := positive_window (-z-2).toNat
  refine ⟨-d,?_,by omega,by omega⟩
  apply (mem_iff _ _).mpr
  intro N
  obtain ⟨a,b,ha,hb,ha',hb',he⟩ := (mem_iff _ _).mp h N
  exact ⟨b,a,hb,ha,hb',ha',by omega⟩

end Erdos332.Rise.Packing
