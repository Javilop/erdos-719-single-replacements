import OneTotal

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

def HitsGap (A T : Finset α) : Prop := ∃ x ∈ A, x ∉ T

lemma save_pair (m : MaximalSize F M) (sz : Uniform (r+1) F) (hu : U ∈ M)
    (le : 2 ≤ r) (p : Leaf M F U d e) (sub : A ⊆ U.erase d) (num : A.card = 2) :
    CanSave M F U r (fun T => Touch U T ∧ HitsGap A T ∧ Single M F T U) := by
  let L := kept U A
  let B := insert e (U \ A)
  have au : A ⊆ U := sub.trans (erase_subset _ _)
  have n : (U \ A).card = r-1 := by rw [card_sdiff_of_subset au,sz _ (m.1 hu),num];omega
  have eb : e ∉ U \ A := fun h => p.add (mem_sdiff.mp h).1
  have bn : B.card = r := by unfold B;rw [card_insert_of_notMem eb,n];omega
  obtain ⟨un,pay,c⟩ := keep_size (sz _ (m.1 hu)) au (num.le.trans le)
  have h : L ⊆ insert B L := subset_insert _ _
  refine ⟨insert B L,?_,⟨pay.mono h,?_⟩,?_⟩
  · intro X hx
    rcases mem_insert.mp hx with rfl|a
    · exact bn
    exact un X a
  · intro T ht nt hit np
    obtain ⟨x,y,t⟩ := outside m sz hu ht nt hit
    have xa := lost t (fun w => np (w.mono h))
    have dx : d ≠ x := (mem_erase.mp (sub xa)).1.symm
    have ey : e ≠ y := by
      intro eq
      apply np
      refine ⟨_,mem_insert_self _ _,?_⟩
      intro z hz
      rcases mem_insert.mp hz with ze|j
      · exact t.mem.mpr (.inl (ze.trans eq))
      obtain ⟨zu,za⟩ := mem_sdiff.mp j
      exact t.mem.mpr (.inr ⟨fun zx => za (zx ▸ xa),zu⟩)
    have one : Single M F T U := ⟨_,p.pr,apart p.own t dx ey⟩
    exact .inr ⟨one,hit,⟨x,xa,t.not_hole⟩,one⟩
  have z := card_insert_le B L
  change L.card + A.card ≤ _ at c
  omega

end Triples

end Sauer.Exchanges
