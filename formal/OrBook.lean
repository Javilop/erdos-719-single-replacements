import OrTwoMarks

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {M F S C : Family α} {T U V P Q : Finset α} {k r : ℕ}
variable {a b c d e f x y z : α} {A B H : Finset α}

structure Leaf (M F : Family α) (U : Finset α) (d y : α) : Prop where
  old : d ∈ U
  add : y ∉ U
  pr : Private M F U (insert y (U.erase d))

lemma Leaf.own (l : Leaf M F U d y) : Owner U (insert y (U.erase d)) d y :=
  ⟨l.old,l.add,rfl⟩

lemma Leaf.mark (l : Leaf M F U d y) : d ∈ marks M F U :=
  marked.mpr ⟨l.old,_,l.pr,l.own.not_hole⟩

lemma leaves (m : MaximalSize F M) (sz : Uniform k F) (hu : U ∈ M)
    (low : (marks M F U).card ≤ 1) (many : Many M F U) :
    ∃ d e f, Leaf M F U d e ∧ Leaf M F U d f ∧ e ≠ f := by
  obtain ⟨P,Q,p,q,ne⟩ := many
  obtain ⟨d,e,o⟩ := outside m sz hu p.mem p.out p.hit
  obtain ⟨c,f,g⟩ := outside m sz hu q.mem q.out q.hit
  have a : Leaf M F U d e := ⟨o.hole,o.new,o.eq ▸ p⟩
  have b : Leaf M F U c f := ⟨g.hole,g.new,g.eq ▸ q⟩
  have eq := card_le_one.mp low _ a.mark _ b.mark
  subst c
  exact ⟨d,e,f,a,b,fun h => ne (by rw [o.eq,g.eq,h])⟩

lemma pair_clear (p : Leaf M F U d e) (q : Leaf M F U d f) (ef : e ≠ f)
    (o : Owner U T b z) (db : d ≠ b) (ez : e ≠ z) (fz : f ≠ z) :
    Two M F T U :=
  ⟨_,_,p.pr,apart p.own o db ez,q.pr,apart q.own o db fz,other_tip p.own q.own ef⟩

lemma long_book (m : MaximalSize F M) (sz : Uniform (r+1) F) (hu : U ∈ M)
    (p : Leaf M F U d e) (q : Leaf M F U d f) (h : Leaf M F U d x)
    (ef : e ≠ f) (ex : e ≠ x) (fx : f ≠ x) :
    Uniform r ({U.erase d} : Family α) ∧ Local M F U {U.erase d} := by
  have szd : (U.erase d).card = r := by rw [card_erase_of_mem p.old,sz _ (m.1 hu),Nat.add_sub_cancel]
  refine ⟨by simpa [Uniform] using szd,⟨_,mem_singleton_self _,erase_subset _ _⟩,?_⟩
  intro T ht nt hit un
  obtain ⟨b,z,o⟩ := outside m sz hu ht nt hit
  have db : d ≠ b := by
    rintro rfl
    exact un ⟨_,mem_singleton_self _,by rw [o.eq];exact subset_insert _ _⟩
  left
  by_cases ez : e = z
  · subst z
    exact pair_clear q h fx o db ef.symm ex.symm
  by_cases fz : f = z
  · subst z
    exact pair_clear p h ex o db ef fx.symm
  exact pair_clear p q ef o db ez fz

lemma different (m : MaximalSize F M) (sz : Uniform (r+1) F) (hu : U ∈ M)
    (le : 2 ≤ r) (fail : ¬Affordable M F U r)
    (p : Leaf M F U d e) (q : Leaf M F U d f) (ef : e ≠ f)
    (h : Leaf M F U c x) : c = d ∧ (x = e ∨ x = f) := by
  have low : (marks M F U).card ≤ 1 := Nat.le_of_not_gt (fun z => fail (multi m sz hu le z))
  have eq := card_le_one.mp low _ h.mark _ p.mark
  subst c
  refine ⟨rfl,?_⟩
  by_contra! n
  obtain ⟨u,v⟩ := long_book m sz hu p q h ef n.1.symm n.2.symm
  exact fail ⟨_,u,v,by rw [card_singleton];omega⟩

end Triples

end Sauer.Exchanges
