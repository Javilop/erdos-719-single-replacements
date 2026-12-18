import OneDiscount

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {M F S C : Family α} {T U V P Q : Finset α} {k r : ℕ}
variable {a b c d e f x y z : α} {A B H : Finset α}
variable {g D : Finset α → Finset α} {E : Finset α → Finset α → Prop}

lemma Local.widen {p : Finset α → Prop} (h : Local M F U C) : Lenient M F U C p :=
  ⟨h.1,fun T b c d n => .inl (h.2 T b c d n)⟩

lemma Many.of_marks (m : MaximalSize F M) (sz : Uniform k F) (hu : U ∈ M)
    (ma : 2 ≤ (marks M F U).card) : Many M F U := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp ma
  obtain ⟨P,x,p,s⟩ := one_mark m sz hu ha
  obtain ⟨Q,y,q,t⟩ := one_mark m sz hu hb
  exact ⟨P,Q,p,q,unlike s t ab⟩

lemma Leaf.both (p : Leaf M F U d e) (q : Leaf M F U d f) (ne : e ≠ f) : Many M F U :=
  ⟨_,_,p.pr,q.pr,other_tip p.own q.own ne⟩

lemma Policy.price_save (m : MaximalSize F M) (sz : Uniform (r+1) F)
    (hu : U ∈ M) (le : 2 ≤ r) (j : Policy M F r g)
    (inP : S ⊆ poor M F) (sv : ∀ X ∈ S, CanSave M F X r (E X)) :
    ∃ C : Family α, Uniform r C ∧
       (U ∈ savers M g → kept U (U \ g U) ⊆ C) ∧
       (U ∈ donors M g → kept U ∅ ⊆ C) ∧
       (U ∉ savers M g → Lenient M F U C (fun T => U ∈ S ∧ E U T)) ∧
       C.card + bonus M F U r + (if U ∈ spare M F (donors M g) then r-1 else 0)
          + (if U ∈ savers M g then 1 else 0) ≤
          r + (if U ∈ donors M g then 1 else 0) + (if U ∈ poor M F \ S then 1 else 0) := by
  by_cases h : U ∈ S
  · have no := (mem_poor.mp (inP h)).2
    have low : (marks M F U).card ≤ 1 :=
      Nat.le_of_not_gt (fun a => no (Many.of_marks m sz hu a))
    have noS : U ∉ savers M g := by
      intro i
      obtain ⟨⟨d,b,c,e,f,y⟩,_⟩ := j.saved i
      exact no (y.left.both y.right y.ef)
    have noD : U ∉ donors M g := by
      intro i
      obtain ⟨V,_,d,b,c,e,f,y⟩ := j.supplied i
      exact no (y.first.both y.second y.bc)
    have noB : U ∉ spare M F (donors M g) := by
      intro i
      obtain ⟨d,e,f,x,b,c,_,ne,_⟩ := (mem_spare.mp i).2.1
      exact no (b.both c ne)
    obtain ⟨C,c,l,n⟩ := sv U h
    refine ⟨C,c,fun z => (noS z).elim,fun z => (noD z).elim,?_,?_⟩
    · intro _; simpa only [h,true_and] using l
    rw [no_bonus low,if_neg noS,if_neg noD,if_neg noB]
    omega
  obtain ⟨C,c,s,d,p,n⟩ := j.price m sz hu le
  refine ⟨C,c,s,d,fun i => (p i).widen,?_⟩
  simpa only [mem_sdiff,h,not_false_eq_true,and_true] using n

end Triples

end Sauer.Exchanges
