import OrRescue

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {M F S C : Family α} {T U V P Q : Finset α} {k r : ℕ}
variable {a b c d e f x y z : α} {A B H : Finset α}
variable {W : Finset α}

lemma Help.cut (h : Help M F U V d b c e f) : U \ V = {b,c} := by
  ext i
  have := (mem_erase.mp h.bu).2
  have := (mem_erase.mp h.cu).2
  have := h.left.add
  have := h.right.add
  simp only [mem_sdiff,h.sq i,mem_insert,mem_singleton]
  grind

lemma Help.gain (h : Help M F U V d b c e f) : V \ U = {e,f} := by
  ext i
  have := h.left.add
  have := h.right.add
  simp only [mem_sdiff,h.sq i,mem_insert,mem_singleton]
  grind

lemma Link.cut (g : Link M F U V) : (U \ V).card = 2 := by
  obtain ⟨d,b,c,e,f,h⟩ := g
  rw [h.cut,card_pair h.bc]

lemma Link.agree (m : MaximalSize F M) (sz : Uniform (r+1) F) (hv : V ∈ M)
    (le : 2 ≤ r) (fail : ¬Affordable M F V r)
    (g : Link M F U V) (l : Link M F V W) : U \ V = W \ V := by
  obtain ⟨d,b,c,e,f,h⟩ := g
  obtain ⟨d',b',c',e',f',h'⟩ := l
  have a := (different m sz hv le fail h.first h.second h.bc h'.left).2
  have t := (different m sz hv le fail h.first h.second h.bc h'.right).2
  have n := h'.ef
  rw [h.cut,h'.gain]
  ext i
  simp only [mem_insert,mem_singleton]
  grind

/-- A saving partner which itself saves retains both required faces,
provided it did not point back. -/
lemma Link.relay (m : MaximalSize F M) (sz : Uniform (r+1) F)
    (hu : U ∈ M) (hv : V ∈ M) (hw : W ∈ M)
    (le : 2 ≤ r) (fail : ¬Affordable M F V r)
    (g : Link M F U V) (l : Link M F V W) (ne : W ≠ U) :
    V \ U ⊆ W := by
  have eq := Link.agree m sz hv le fail g l
  intro i hi
  by_contra n
  obtain ⟨iv,iu⟩ := mem_sdiff.mp hi
  have ev : i ∈ V \ W := mem_sdiff.mpr ⟨iv,n⟩
  have s : U \ W ⊆ (V \ W).erase i := by
    intro x hx
    obtain ⟨xu,xw⟩ := mem_sdiff.mp hx
    refine mem_erase.mpr ⟨fun h => iu (h ▸ xu),mem_sdiff.mpr ⟨?_,xw⟩⟩
    by_contra f
    exact xw (mem_sdiff.mp (show x ∈ W \ V from eq ▸ mem_sdiff.mpr ⟨xu,f⟩)).1
  have h : (U \ W).card ≤ 1 :=
    (card_le_card s).trans (by rw [card_erase_of_mem ev,l.cut])
  have e := card_sdiff_comm ((sz _ (m.1 hw)).trans (sz _ (m.1 hu)).symm)
  exact ne (m.2.1 W hw U hu ⟨e.le.trans h,h⟩)

end Triples

end Sauer.Exchanges
