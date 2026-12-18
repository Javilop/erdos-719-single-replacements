import OneFourth

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {a : ι → α} {w d : ι → Bool → α} {s : Finset ι}
variable {x y z : α} {i j k : ι}

lemma Rows.fixed (r : Rows a w d s) (g : Good x y z) (ix : ∀ i ∈ s, a i ≠ x)
    (small : s.card ≤ 3) : ∃ c, Solution a w d s c ∧ Miss x y z a w d s c := by
  classical
  induction s using Finset.strongInductionOn generalizing x y z with
  | _ s ih =>
    by_cases h : ∃ i ∈ s, ∃ b, swaps x y z (a i) (w i b) (d i b)
    · obtain ⟨i,hi,b,p⟩ := h
      by_cases other : ∃ j ∈ s, i ≠ j ∧ ∃ c, swaps x y z (a j) (w j c) (d j c)
      · obtain ⟨j,hj,ij,c,q⟩ := other
        exact r.fork g ix hi hj ij p q small
      obtain ⟨f,ok,m⟩ := ih _ (erase_ssubset hi) (r.sub (erase_subset _ _))
        (r.good i (!b)) (fun k hk => r.inj.ne (mem_erase.mp hk).1)
        ((card_le_card (erase_subset _ _)).trans small)
      refine ⟨_,prepend i (!b) (r.good _ _) ok m,?_⟩
      intro k hk
      by_cases ki : k = i
      · subst k
        rw [Function.update_self]
        exact p.unique g (r.switch hi b)
      exact fun q => other ⟨k,hk,Ne.symm ki,_,q⟩
    obtain ⟨f,ok⟩ := r.free
    exact ⟨f,ok,fun i hi q => h ⟨i,hi,_,q⟩⟩

/-- Either there are two options everywhere, or up to three
positions must accommodate one fixed option. -/
theorem one_short [Fintype ι] (inj : Function.Injective a)
    (g : ∀ i c, Good (a i) (w i c) (d i c))
    (one : ∀ i, w i false = w i true ∨ d i false = d i true)
    (small : Fintype.card ι ≤ 4)
    (uniq : ∀ i j, (w i false = w i true ∧ d i false = d i true) →
      (w j false = w j true ∧ d j false = d j true) → i = j) :
    ∃ c : ι → Bool, ∀ i j, ¬swaps (a i) (w i (c i)) (d i (c i))
      (a j) (w j (c j)) (d j (c j)) := by
  classical
  by_cases same : ∃ i, w i false = w i true ∧ d i false = d i true
  · obtain ⟨i,hi⟩ := same
    have r : Rows a w d (univ.erase i) := by
      refine ⟨inj,g,?_⟩
      intro j hj
      refine ⟨one _,?_⟩
      by_contra! h
      exact (mem_erase.mp hj).1 (uniq _ _ h hi)
    have n : (univ.erase i).card ≤ 3 := by
      rw [card_erase_of_mem (mem_univ i),card_univ]
      omega
    obtain ⟨c,ok,m⟩ := r.fixed (g i false) (fun j hj => inj.ne (mem_erase.mp hj).1) n
    have res := prepend (s := univ) i false (g i false) ok m
    exact ⟨_,fun j k => res j (mem_univ _) k (mem_univ _)⟩
  apply pick inj g _ one
  intro i
  by_contra! h
  exact same ⟨i,h⟩

end Triples

end Sauer.Exchanges
