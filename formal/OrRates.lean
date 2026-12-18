import OrRebate

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {M F S C : Family α} {T U V P Q : Finset α} {k r : ℕ}
variable {a b c d e f x y z : α} {A B H : Finset α}

def Long (M F : Family α) (U : Finset α) :=
  ∃ d e f x, Leaf M F U d e ∧ Leaf M F U d f ∧ Leaf M F U d x ∧ e ≠ f ∧ e ≠ x ∧ f ≠ x

def bonus (M F : Family α) (U : Finset α) (r : ℕ) : ℕ :=
  if (marks M F U).card = 2 then ((r-1)/2 - 1)
  else if 3 ≤ (marks M F U).card then (r/2 - 1) else 0

def poor (M F : Family α) : Family α := by
  classical
  exact M.filter (fun U => ¬Many M F U)

def spare (M F D : Family α) : Family α := by
  classical
  exact M.filter (fun U => Long M F U ∧ U ∉ D)

lemma mem_poor : U ∈ poor M F ↔ U ∈ M ∧ ¬Many M F U := by
  classical
  exact mem_filter

lemma mem_spare : U ∈ spare M F S ↔ U ∈ M ∧ Long M F U ∧ U ∉ S := by
  classical
  exact mem_filter

lemma Leaf.low (m : MaximalSize F M) (sz : Uniform k F) (hu : U ∈ M)
    (p : Leaf M F U d e) (q : Leaf M F U d f) (ne : e ≠ f) : (marks M F U).card ≤ 1 := by
  by_contra! h
  exact other_tip p.own q.own ne
    (p.pr.unique m hu q.pr sz h p.old p.own.not_hole q.own.not_hole)

lemma no_bonus (low : (marks M F U).card ≤ 1) : bonus M F U r = 0 := by
  unfold bonus
  split_ifs <;> omega

lemma Long.pay (m : MaximalSize F M) (sz : Uniform (r+1) F) (hu : U ∈ M)
    (h : Long M F U) :
    ∃ C : Family α, Uniform r C ∧ Local M F U C ∧ C.card = 1 ∧ bonus M F U r = 0 := by
  obtain ⟨d,e,f,x,p,q,l,ef,ex,fx⟩ := h
  obtain ⟨k,s⟩ := long_book m sz hu p q l ef ex fx
  exact ⟨_,k,s,card_singleton _,no_bonus (Leaf.low m sz hu p q ef)⟩

lemma at_rate (m : MaximalSize F M) (sz : Uniform (r+1) F)
    (hu : U ∈ M) (le : 2 ≤ r) (sol : Many M F U → Affordable M F U r) (D : Family α) :
    ∃ C : Family α, Uniform r C ∧ Local M F U C ∧
       C.card + bonus M F U r + (if U ∈ spare M F D then r-1 else 0) ≤
          r + (if U ∈ poor M F then 1 else 0) := by
  by_cases s : U ∈ spare M F D
  · obtain ⟨C,c,l,n,b⟩ := Long.pay m sz hu (mem_spare.mp s).2.1
    exact ⟨C,c,l,by rw [if_pos s,n,b];omega⟩
  simp only [if_neg s,add_zero]
  by_cases h : (marks M F U).card = 2
  · obtain ⟨C,c,p,n,b⟩ := two_marks m sz hu le h
    exact ⟨C,c,p,by rw [bonus,if_pos h];omega⟩
  by_cases k : 3 ≤ (marks M F U).card
  · obtain ⟨C,c,p,b⟩ := three_marks m sz hu k
    exact ⟨C,c,p,by rw [bonus,if_neg h,if_pos k];omega⟩
  have z : bonus M F U r = 0 := no_bonus (by omega)
  by_cases g : Many M F U
  · obtain ⟨C,c,p,b⟩ := sol g
    exact ⟨C,c,p,by rw [z];omega⟩
  obtain ⟨u,p,n⟩ := full m sz hu
  exact ⟨_,u,p,by rw [z,if_pos (mem_poor.mpr ⟨hu,g⟩)];omega⟩

end Triples

end Sauer.Exchanges
