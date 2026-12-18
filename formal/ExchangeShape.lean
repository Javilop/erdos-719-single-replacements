import Contacts
import TipDirections

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α] [Finite ι]

variable {T U V P Q : Finset α} {M F : Family α} {a b d e x y z w : α} {k : ℕ}

/-- A neighbor of T replaces the point a by the fresh point x. -/
structure Owner (T U : Finset α) (a x : α) : Prop where
  hole : a ∈ T
  new : x ∉ T
  eq : U = insert x (T.erase a)

lemma owner_coords (hc : U.card = T.card) (t : Touch U T) (ne : U ≠ T) :
    ∃ a x, Owner T U a x := by
  obtain ⟨a,ha,au⟩ := vanish hc.symm ne.symm
  obtain ⟨x,xu,xt⟩ := vanish hc ne
  refine ⟨a,x,ha,xt,Eq.symm ?_⟩
  refine eq_of_subset_of_card_le (insert_subset xu (t.symm.side ha au)) ?_
  rw [card_insert_of_notMem (fun p => xt (mem_of_mem_erase p)),card_erase_of_mem ha]
  have := card_pos.mpr (show T.Nonempty from ⟨a,ha⟩)
  omega

lemma Owner.mem (h : Owner T U a x) {u : α} :
    u ∈ U ↔ u = x ∨ u ≠ a ∧ u ∈ T := by rw [h.eq, mem_insert, mem_erase]

lemma Owner.hole_inj (h : Owner T U a x) (g : Owner T V a z) :
    Touch U V := by
  have hn := h.new
  have gn := g.new
  have n : x ∉ T.erase a := fun hx => hn (mem_of_mem_erase hx)
  have m : z ∉ T.erase a := fun hz => gn (mem_of_mem_erase hz)
  rw [h.eq,g.eq]
  exact touching_face (by rw [card_insert_of_notMem n,card_insert_of_notMem m])
    (card_insert_of_notMem n).symm (subset_insert _ _) (subset_insert _ _)

lemma Owner.new_inj (h : Owner T U a x) (g : Owner T V b x) : Touch U V := by
  have d : U \ V ⊆ {b} := by
    intro k hk
    simp only [mem_sdiff,h.mem,g.mem,mem_singleton] at *
    grind
  have f : V \ U ⊆ {a} := by
    intro k hk
    simp only [mem_sdiff,h.mem,g.mem,mem_singleton] at *
    grind
  exact ⟨(card_le_card d).trans (by simp),(card_le_card f).trans (by simp)⟩

lemma Owner.not_hole (h : Owner T U a x) : a ∉ U := by
  have := h.new
  have := h.hole
  rw [h.mem]
  grind

lemma Owner.fresh (h : Owner T U a x) : x ∈ U := (h.mem).mpr (Or.inl rfl)

/-- Private alternative pointing away from T. -/
structure Bent (T P : Finset α) (a x y d : α) : Prop where
  ha : a ∈ T
  hd : d ∈ T
  diff : d ≠ a
  hx : x ∉ T
  hy : y ∉ T
  yx : y ≠ x
  mem : ∀ {i}, i ∈ P ↔ i = x ∨ i = y ∨ i ∈ T ∧ i ≠ a ∧ i ≠ d

omit [DecidableEq α] in
lemma Bent.first (p : Bent T P a x y d) : x ∈ P := p.mem.mpr (Or.inl rfl)
omit [DecidableEq α] in
lemma Bent.second (p : Bent T P a x y d) : y ∈ P := p.mem.mpr (Or.inr (Or.inl rfl))
lemma Bent.away (p : Bent T P a x y d) : ¬Touch P T :=
  fun t => p.yx (t.unique p.second p.hy p.first p.hx)
omit [DecidableEq α] in
lemma Bent.miss (p : Bent T P a x y d) : a ∉ P ∧ d ∉ P := by
  have := p.hx
  have := p.hy
  have := p.ha
  have := p.hd
  rw [p.mem,p.mem]
  grind

lemma Bent.cross (p : Bent T P a x y d) (g : Owner T V b y)
    (ht : ¬Touch V P) : d ≠ b := by
  rintro rfl
  have l : V \ P ⊆ {a} := by
    intro k hk
    simp only [mem_sdiff,g.mem,p.mem] at hk
    simp only [mem_singleton]
    grind
  have r : P \ V ⊆ {x} := by
    intro k hk
    simp only [mem_sdiff,g.mem,p.mem] at hk
    simp only [mem_singleton]
    grind
  exact ht ⟨(card_le_card l).trans (by simp),(card_le_card r).trans (by simp)⟩

end Sauer.Exchanges
