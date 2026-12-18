import Directions

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

/-- Reachability expressed by the absence of a separated part. -/
def Joined {β : Type*} [DecidableEq β] (t : ι → Finset β) (s : Finset ι) : Prop :=
  ∀ c ⊆ s, c.Nonempty → c ≠ s →
    ∃ p ∈ c.biUnion t, p ∈ (s \ c).biUnion t

/-- Labels on pairs of adjacent triples. An edge is named by a
distinct symbol in the intersection of its ends. -/
structure Labelled (a : ι → α) (t : ι → Finset (Finset α)) : Prop where
  inj : Function.Injective a
  size : ∀ i, (t i).card = 2
  triple : ∀ i, ∀ P ∈ t i, P.card = 3
  name : ∀ i, ∀ P ∈ t i, a i ∈ P
  near : ∀ i, ∀ P ∈ t i, ∀ Q ∈ t i, (Q \ P).card ≤ 1

variable {β : Type*} [DecidableEq β] {t : ι → Finset β} {s b : Finset ι}

omit [DecidableEq ι] in
theorem union_mono (h : b ⊆ s) : b.biUnion t ⊆ s.biUnion t := by
  intro p hp
  obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hp
  exact mem_biUnion.mpr ⟨i,h hi,ht⟩

omit [DecidableEq ι] in
theorem union_sdiff (s : Finset ι) (D : Finset β) :
    (s.biUnion fun i => t i \ D) = (s.biUnion t) \ D := by
  ext p
  simp only [mem_biUnion, mem_sdiff]
  aesop

theorem Joined.crossing (h : Joined t s)
    (A : Finset β) (sub : A ⊆ s.biUnion t) (ha : A.Nonempty)
    (proper : A ≠ s.biUnion t) :
    ∃ i ∈ s, (∃ p ∈ t i, p ∈ A) ∧ ∃ q ∈ t i, q ∉ A := by
  classical
  by_contra neg
  let c := s.filter (fun i => (t i) ⊆ A)
  have hc : c ⊆ s := filter_subset _ _
  have exti (i) (hi : i ∈ s) (p) (hp : p ∈ t i) (hpA : p ∈ A) : i ∈ c := by
    refine mem_filter.mpr ⟨hi,fun q hq => ?_⟩
    exact by_contra fun nq => neg ⟨i, hi, ⟨p,hp,hpA⟩, q,hq,nq⟩
  obtain ⟨p,hp⟩ := ha
  obtain ⟨i,hi,ht⟩ := mem_biUnion.mp (sub hp)
  have ne : c ≠ s := by
    intro e
    apply proper
    apply Subset.antisymm sub
    intro q hq
    obtain ⟨j,hj,hjt⟩ := mem_biUnion.mp hq
    exact (mem_filter.mp (show j ∈ c from e.symm ▸ hj)).2 hjt
  obtain ⟨q,hq,hn⟩ := h c hc ⟨i,exti i hi p ht hp⟩ ne
  obtain ⟨j,hj,hjt⟩ := mem_biUnion.mp hq
  obtain ⟨r,hr,hrt⟩ := mem_biUnion.mp hn
  exact (mem_sdiff.mp hr).2 (exti r (mem_sdiff.mp hr).1 q hrt ((mem_filter.mp hj).2 hjt))

end Triples

end Sauer.Exchanges
