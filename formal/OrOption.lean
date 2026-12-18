import OrParity

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {x y z u v : α} {a : ι → α} {w d : ι → Bool → α}

def tri (x y z : α) : Finset α := {x,y,z}

def Good (x y z : α) : Prop := x ≠ y ∧ y ≠ z ∧ x ≠ z

lemma length3 (h : Good x y z) : (tri x y z).card = 3 := by
  simp [tri,h.1,h.2.1,h.2.2]

lemma delta (h : Good x y z) (q : Good x u v)
    (diff : y ≠ u ∨ z ≠ v) (one : y = u ∨ z = v) :
    tri x y z ≠ tri x u v ∧ (tri x y z \ tri x u v).card ≤ 1 := by
  obtain ⟨a1,a2,a3⟩ := h
  obtain ⟨b1,b2,b3⟩ := q
  constructor
  · intro eq
    have ry : y ∈ tri x u v := eq ▸ (by simp [tri] : y ∈ tri x y z)
    have rz : z ∈ tri x u v := eq ▸ (by simp [tri] : z ∈ tri x y z)
    simp only [tri,mem_insert,mem_singleton] at ry rz
    grind
  · rcases one with eq|eq
    · have sub : tri x y z \ tri x u v ⊆ {z} := by
        intro i hi
        simp only [tri,mem_sdiff,mem_insert,mem_singleton] at *
        grind
      exact (card_le_card sub).trans (by simp)
    · have sub : tri x y z \ tri x u v ⊆ {y} := by
        intro i hi
        simp only [tri,mem_sdiff,mem_insert,mem_singleton] at *
        grind
      exact (card_le_card sub).trans (by simp)

def options (a : ι → α) (w d : ι → Bool → α) (i : ι) : Finset (Finset α) :=
  {tri (a i) (w i false) (d i false), tri (a i) (w i true) (d i true)}

omit [DecidableEq ι] in
lemma table (inj : Function.Injective a)
    (g : ∀ i c, Good (a i) (w i c) (d i c))
    (diff : ∀ i, w i false ≠ w i true ∨ d i false ≠ d i true)
    (one : ∀ i, w i false = w i true ∨ d i false = d i true) :
    Labelled a (options a w d) := by
  have two (i) := delta (g i false) (g i true) (diff i) (one i)
  have rev (i) := delta (g i true) (g i false)
    ((diff i).imp Ne.symm Ne.symm) ((one i).imp Eq.symm Eq.symm)
  constructor
  · exact inj
  · intro i
    simp [options,(two i).1]
  · intro i p hp
    simp only [options,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> exact length3 (g i _)
  · intro i p hp
    simp only [options,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> simp [tri]
  · intro i p hp q hq
    simp only [options,mem_insert,mem_singleton] at hp hq
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
    · simp
    · exact (rev i).2
    · exact (two i).2
    · simp

end Triples

end Sauer.Exchanges
