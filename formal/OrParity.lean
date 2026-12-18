import OrOrient

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

/-- An orientation of each pair. A global order is unnecessary. -/
def win (x y : α) : Bool :=
  let p : Finset α := {x,y}
  let h : p.Nonempty := ⟨x,by simp [p]⟩
  decide (h.choose = x)

lemma flip {x y : α} (d : x ≠ y) : win y x = !(win x y) := by
  let pick (p : Finset α) (h : p.Nonempty) := h.choose
  have f : (pick {x,y} (by simp) = x) ∨ (pick {x,y} (by simp) = y) := by
    simpa only [mem_insert,mem_singleton] using
      (show pick {x,y} (by simp) ∈ ({x,y} : Finset α) from Exists.choose_spec _)
  have he : pick {y,x} (by simp) = pick {x,y} (by simp) := by
    have same : ∀ (s r : Finset α) (a : s.Nonempty) (b : r.Nonempty), s = r →
        pick s a = pick r b := by rintro s r a b rfl; rfl
    exact same _ _ _ _ (by ext; simp [or_comm])
  change decide (pick {y,x} (by simp) = y) = !(decide (pick {x,y} (by simp) = x))
  rw [he]
  rcases f with f|f <;> simp [f,d,d.symm]

def parity (x y z : α) : Bool :=
  Bool.xor (Bool.xor (win x y) (win y z)) (win z x)

lemma flipA {x y z : α} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) :
    parity x y z ≠ parity y x z := by
  unfold parity
  rw [flip xy,flip yz,flip xz.symm]
  cases win x y <;> cases win y z <;> cases win z x <;> decide

lemma flipB {x y z : α} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) :
    parity x y z ≠ parity z y x := by
  unfold parity
  rw [flip xy,flip yz,flip xz.symm]
  cases win x y <;> cases win y z <;> cases win z x <;> decide

end Triples

end Sauer.Exchanges
