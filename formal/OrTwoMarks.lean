import OrTop

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {M F S C : Family α} {T U V P Q : Finset α} {k r : ℕ}
variable {a b c d e f x y z : α} {A B H : Finset α}

lemma cover_exception (m : MaximalSize F M) (sz : Uniform (r+1) F)
    (hu : U ∈ M) (le : 2 ≤ r) (ma : (marks M F U).card = 2)
    (t : Top M F U y) :
    ∃ C : Family α, Uniform r C ∧ C.card+2 ≤ r ∧ 2*C.card ≤ r ∧
       ∀ T ∈ F, T ∉ M → Touch U T → ∀ d ∉ marks M F U, Owner U T d y → Pays C T := by
  by_cases eq : r = 2
  · refine ⟨∅,by simp [Uniform],by simp [le],by simp,?_⟩
    intro T ht nt hit d nm o
    exact (last m sz hu t ht nt hit o nm (ma.trans eq.symm)).elim
  obtain ⟨C,c,h,s⟩ := top_cover (sz _ (m.1 hu)) t.out
    (show U \ marks M F U ⊆ insert y U from sdiff_subset.trans (subset_insert _ _))
  rw [card_sdiff_of_subset mark_sub,sz _ (m.1 hu),ma] at s
  refine ⟨C,c,by omega,by omega,?_⟩
  intro T _ _ _ d nm o
  rw [← slice o]
  exact h _ (mem_sdiff.mpr ⟨o.hole,nm⟩)

theorem two_marks (m : MaximalSize F M) (sz : Uniform (r+1) F)
    (hu : U ∈ M) (le : 2 ≤ r) (ma : (marks M F U).card = 2) :
    ∃ C : Family α, Uniform r C ∧ Local M F U C ∧ C.card ≤ r ∧ 2*C.card ≤ r+4 := by
  obtain ⟨y,t⟩ := top_exists m sz hu ma.ge
  obtain ⟨K,hK,ks,ks',hp⟩ := cover_exception m sz hu le ma t
  let L := (marks M F U).image U.erase
  have bound : L.card ≤ 2 := card_image_le.trans ma.le
  have lc : Uniform r L := by
    intro X hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    rw [card_erase_of_mem (mark_sub ha),sz _ (m.1 hu),Nat.add_sub_cancel]
  have sub : L ⊆ L ∪ K := subset_union_left
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (marks M F U).card by omega)
  have pay : Pays L U := ⟨_,mem_image.mpr ⟨a,ha,rfl⟩,erase_subset _ _⟩
  have := card_union_le L K
  refine ⟨L ∪ K,fun X hx => (mem_union.mp hx).elim (lc X) (hK X),
      ⟨pay.mono sub,?_⟩,by omega,by omega⟩
  intro T ht nt hit un
  obtain ⟨d,z,o⟩ := outside m sz hu ht nt hit
  have nm : d ∉ marks M F U := fun h => un ((through o h).mono sub)
  have ne : y ≠ z := by
    intro e
    subst z
    exact un ((hp T ht nt hit d nm o).mono subset_union_right)
  exact Or.inl (t.available o ne (by rw [erase_eq_of_notMem nm,ma]))

theorem multi (m : MaximalSize F M) (sz : Uniform (r+1) F)
    (hu : U ∈ M) (le : 2 ≤ r) (ma : 2 ≤ (marks M F U).card) :
    Affordable M F U r := by
  rcases ma.eq_or_lt with h|h
  · obtain ⟨C,c,p,b,_⟩ := two_marks m sz hu le h.symm
    exact ⟨C,c,p,b⟩
  obtain ⟨C,c,p,b⟩ := three_marks m sz hu h
  exact ⟨C,c,p,by omega⟩

end Triples

end Sauer.Exchanges
