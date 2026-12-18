import OrOption

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {a : ι → α} {w d : ι → Bool → α}

/-- Two ternary codes per owner, chosen with neither type of transposition.
External and internal coordinates may alternate between rows. -/
theorem pick [Fintype ι] (inj : Function.Injective a)
    (g : ∀ i c, Good (a i) (w i c) (d i c))
    (diff : ∀ i, w i false ≠ w i true ∨ d i false ≠ d i true)
    (one : ∀ i, w i false = w i true ∨ d i false = d i true) :
    ∃ c : ι → Bool, ∀ i j,
      ¬((w i (c i) = w j (c j) ∧ d i (c i) = a j ∧ d j (c j) = a i) ∨
        (w i (c i) = a j ∧ w j (c j) = a i ∧ d i (c i) = d j (c j))) := by
  classical
  let T (i : ι) (c : Bool) := tri (a i) (w i c) (d i c)
  let sig (i) (p : Finset α) :=
    let b := decide (p = T i true)
    parity (a i) (w i b) (d i b)
  obtain ⟨f,mem,sep⟩ := (table inj g diff one).orient sig univ
  let c (i) := decide (f i = T i true)
  have he (i) : f i = T i (c i) := by
    have := (mem i (mem_univ i)).1
    change f i ∈ ({T i false,T i true} : Finset (Finset α)) at this
    by_cases h : f i = T i true
    · simp [c,h]
    have m := (mem_insert.mp this).resolve_right (fun k => h (mem_singleton.mp k))
    simpa only [c,decide_eq_false h] using m
  have compat (i j) (eq : T i (c i) = T j (c j)) :
      parity (a i) (w i (c i)) (d i (c i)) =
      parity (a j) (w j (c j)) (d j (c j)) :=
    sep _ (mem_univ i) _ (mem_univ j) ((he i).trans (eq.trans (he j).symm))
  refine ⟨c,?_⟩
  intro i j clash
  obtain ⟨h₁,h₂,h₃⟩ := g i (c i)
  rcases clash with ⟨e,b,r⟩|⟨e,b,r⟩
  · have eq : T i (c i) = T j (c j) := by
      ext z
      simp only [T,tri,mem_insert,mem_singleton]
      grind
    apply flipB h₁ h₂ h₃
    exact (compat i j eq).trans (by rw [r,← b,← e])
  · have eq : T i (c i) = T j (c j) := by
      ext z
      simp only [T,tri,mem_insert,mem_singleton]
      grind
    apply flipA h₁ h₂ h₃
    exact (compat i j eq).trans (by rw [b,← e,← r])

end Triples

end Sauer.Exchanges
