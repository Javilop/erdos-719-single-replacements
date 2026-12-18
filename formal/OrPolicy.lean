import OrRates

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {M F S C : Family α} {T U V P Q : Finset α} {k r : ℕ}
variable {a b c d e f x y z : α} {A B H : Finset α}
variable {g : Finset α → Finset α}

structure Policy (M F : Family α) (r : ℕ) (g : Finset α → Finset α) : Prop where
  closed : ∀ U ∈ M, g U ∈ M
  fixed : ∀ U ∈ M, g U = U → Many M F U → Affordable M F U r
  moved : ∀ U ∈ M, g U ≠ U → Link M F U (g U) ∧ ¬Affordable M F U r

lemma policy_exists (m : MaximalSize F M) (sz : Uniform (r+1) F) (le : 2 ≤ r) :
    ∃ g, Policy M F r g := by
  classical
  have ex (U) (hu : U ∈ M) : ∃ V ∈ M,
      (V = U → Many M F U → Affordable M F U r) ∧
      (V ≠ U → Link M F U V ∧ ¬Affordable M F U r) := by
    by_cases h : Many M F U → Affordable M F U r
    · exact ⟨U,hu,fun _ => h,fun v => (v rfl).elim⟩
    push Not at h
    obtain ⟨V,hv,p⟩ := link_exists m sz hu le h.2 h.1
    exact ⟨V,hv,fun e => (p.distinct e.symm).elim,fun _ => ⟨p,h.2⟩⟩
  choose! g a b c using ex
  exact ⟨g,a,b,c⟩

lemma Policy.saved (j : Policy M F r g) (hs : U ∈ savers M g) :
    Link M F U (g U) ∧ ¬Affordable M F U r :=
  j.moved U (mem_filter.mp hs).1 (mem_filter.mp hs).2.1

lemma Policy.supplied (j : Policy M F r g) (hd : U ∈ donors M g) :
    ∃ V ∈ M, Link M F V U := by
  obtain ⟨V,hv,e⟩ := mem_image.mp (mem_sdiff.mp hd).1
  subst U
  exact ⟨V,(mem_filter.mp hv).1,(j.saved hv).1⟩

lemma Policy.price (m : MaximalSize F M) (sz : Uniform (r+1) F)
    (hu : U ∈ M) (le : 2 ≤ r) (j : Policy M F r g) :
    ∃ C : Family α, Uniform r C ∧
       (U ∈ savers M g → kept U (U \ g U) ⊆ C) ∧
       (U ∈ donors M g → kept U ∅ ⊆ C) ∧
       (U ∉ savers M g → Local M F U C) ∧
       C.card + bonus M F U r + (if U ∈ spare M F (donors M g) then r-1 else 0)
          + (if U ∈ savers M g then 1 else 0) ≤
          r + (if U ∈ donors M g then 1 else 0) + (if U ∈ poor M F then 1 else 0) := by
  by_cases s : U ∈ savers M g
  · obtain ⟨l,fail⟩ := j.saved s
    obtain ⟨c,_,n⟩ := keep_size (sz _ (m.1 hu)) (sdiff_subset : U \ g U ⊆ U)
      (by rw [l.cut];exact le)
    have z : bonus M F U r = 0 := no_bonus
      (Nat.le_of_not_gt (fun k => fail (multi m sz hu le k)))
    have a : U ∉ spare M F (donors M g) := by
      intro t
      obtain ⟨C,c',p,e,_⟩ := Long.pay m sz hu (mem_spare.mp t).2.1
      exact fail ⟨C,c',p,by omega⟩
    rw [l.cut] at n
    exact ⟨_,c,fun _ => Subset.rfl,fun i => ((mem_sdiff.mp i).2 s).elim,
      fun i => (i s).elim,by rw [z,if_neg a,if_pos s];omega⟩
  by_cases d : U ∈ donors M g
  · obtain ⟨V,_,x,b,c,e,f,h⟩ := j.supplied d
    have z : bonus M F U r = 0 := no_bonus (Leaf.low m sz hu h.first h.second h.bc)
    have a : U ∉ spare M F (donors M g) := fun t => (mem_spare.mp t).2.2 d
    obtain ⟨c',p,n⟩ := full m sz hu
    exact ⟨_,c',fun i => (s i).elim,fun _ => Subset.rfl,fun _ => p,
      by rw [z,if_neg a,if_neg s,if_pos d];omega⟩
  have eq : g U = U := by by_contra f;exact d (charged j.closed hu s f)
  obtain ⟨C,c,p,n⟩ := at_rate m sz hu le (j.fixed _ hu eq) (donors M g)
  exact ⟨C,c,fun i => (s i).elim,fun i => (d i).elim,fun _ => p,by rw [if_neg s,if_neg d];omega⟩

end Triples

end Sauer.Exchanges
