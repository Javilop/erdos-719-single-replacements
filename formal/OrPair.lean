import OrHall
import OrExcess

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {a : ι → α} {t : ι → Finset (Finset α)} {s b : Finset ι} {p : Finset α}
variable {sign : ι → Finset α → Bool}

/-- A deficient family has two labels that agree on their sign
at some common triple. -/
theorem Labelled.pair (L : Labelled a t) (u : (s.biUnion t).card < s.card)
    (sig : ι → Finset α → Bool) :
    ∃ p, ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ p ∈ t i ∧ p ∈ t j ∧ sig i p = sig j p := by
  classical
  by_contra! h
  let A := s.sigma t
  let g (z : Σ _:ι, Finset α) := (z.2, sig z.1 z.2)
  have inc : A.image g ⊆ (s.biUnion t) ×ˢ (univ : Finset Bool) := by
    intro x hx
    obtain ⟨⟨i,p⟩,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨si,pi⟩ := mem_sigma.mp hi
    exact mem_product.mpr ⟨mem_biUnion.mpr ⟨i,si,pi⟩,mem_univ _⟩
  have inj : Set.InjOn g ↑A := by
    rintro ⟨i,p⟩ hi ⟨j,q⟩ hj eq
    obtain ⟨si,pi⟩ := mem_sigma.mp (show Sigma.mk i p ∈ A from hi)
    obtain ⟨sj,qj⟩ := mem_sigma.mp (show Sigma.mk j q ∈ A from hj)
    have pq : p = q := congrArg Prod.fst eq
    subst q
    have ij : i = j := by
      by_contra ne
      exact h p i si j sj ne pi qj (congrArg Prod.snd eq)
    subst j
    rfl
  have le := card_le_card inc
  rw [card_image_of_injOn inj,card_product] at le
  have ac : A.card = s.card * 2 := by simp [A,card_sigma,L.size]
  have bc : (univ : Finset Bool).card = 2 := by decide
  rw [bc] at le
  omega

theorem Labelled.rest (L : Labelled a t) (i j : ι) (dif : i ≠ j)
    (ip : p ∈ t i) (jp : p ∈ t j) (si : i ∈ s)
    (proper : ∀ b ⊆ s, b ≠ s → b.card ≤ (b.biUnion t).card) :
    Enough t (s \ {i,j}) {p} := by
  classical
  by_contra miss
  obtain ⟨d,sub,joined,lt,_⟩ := minimal miss
  have ds := sub.trans sdiff_subset
  have i0 : i ∉ d := fun v => (mem_sdiff.mp (sub v)).2 (by simp)
  have j0 : j ∉ d := fun v => (mem_sdiff.mp (sub v)).2 (by simp)
  have pd : p ∈ d.biUnion t := by
    by_contra n
    have each := proper d ds (fun e => i0 (e.symm ▸ si))
    rw [sdiff_singleton_eq_erase,erase_eq_of_notMem n] at lt
    omega
  have bd := L.room joined pd dif i0 j0 ip jp
  rw [sdiff_singleton_eq_erase,card_erase_of_mem pd] at lt
  omega

end Triples

end Sauer.Exchanges
