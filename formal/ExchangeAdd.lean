import ExchangeTips

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α] [Finite ι]

variable {T U V : Finset α} {M F : Family α} {k : ℕ}

theorem replace_contacts (m : MaximalSize F M) (tf : T ∈ F)
    (P : ↥(contacts M T) → Finset α)
    (p : ∀ i, Private M F i.1 (P i))
    (avoid : ∀ i, ¬Touch (P i) T)
    (sep : ∀ i j, i ≠ j → ¬ Touch (P i) (P j)) : False := by
  let S := contacts M T
  have sm : S ⊆ M := fun _ h => (in_contact.mp h).1
  let N := S.attach.image P
  have pk : Packed N := by
    intro X hx Y hy t
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact congrArg P (by by_contra neq; exact sep _ _ neq t)
  have size : N.card = S.card := by
    have pin : Function.Injective P := by
      intro i j e
      by_contra n
      exact sep _ _ n (by rw [e];exact self_touch _)
    rw [show N = S.attach.image P from rfl,card_image_of_injective _ pin,card_attach]
  have no : ∀ X ∈ M \ S, ∀ Y ∈ N, ¬Touch X Y := by
    intro X hx Y hy hit
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨x,xt⟩ := mem_sdiff.mp hx
    exact xt (((p i).only X x hit).symm ▸ i.2)
  have both : Packed ((M \ S) ∪ N) := by
    intro X hx Y hy t
    rcases mem_union.mp hx with l|r <;> rcases mem_union.mp hy with a|b
    · exact m.2.1 _ (mem_sdiff.mp l).1 _ (mem_sdiff.mp a).1 t
    · exact (no _ l _ b t).elim
    · exact (no _ a _ r t.symm).elim
    · exact pk _ r _ b t
  have nd : Disjoint (M \ S) N := Finset.disjoint_left.mpr
    (fun _ x y => no _ x _ y (self_touch _))
  have tfar : ∀ Z ∈ (M \ S) ∪ N, ¬Touch Z T := by
    intro Z hz t
    rcases mem_union.mp hz with l|r
    · exact (mem_sdiff.mp l).2 (in_contact.mpr ⟨(mem_sdiff.mp l).1,t⟩)
    obtain ⟨i,_,rfl⟩ := mem_image.mp r
    exact avoid i t
  have nsub : N ⊆ F := image_subset_iff.mpr fun i _ => (p i).mem
  have count := m.2.2 _ (insert_subset tf (union_subset (sdiff_subset.trans m.1) nsub))
    (both.add tfar)
  have t0 : T ∉ (M \ S) ∪ N := fun h => tfar T h (self_touch _)
  rw [card_insert_of_notMem t0,card_union_of_disjoint nd,card_sdiff_of_subset sm,size] at count
  have := card_le_card sm
  omega

end Sauer.Exchanges
