import OrTip

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {M F S C : Family α} {T U V P Q : Finset α} {k r : ℕ}
variable {a b c d e f x y z : α} {A B H : Finset α}

lemma back (o : Owner U T d y) : Owner T U y d := by
  refine ⟨o.fresh,o.not_hole,?_⟩
  have := o.new
  have := o.hole
  ext i
  simp only [mem_insert,mem_erase,o.mem]
  grind

/-- If only one direction is unmarked the corresponding top
member is impossible. In particular this covers the boundary k=3. -/
lemma last (m : MaximalSize F M) (sz : Uniform (r+1) F) (hu : U ∈ M)
    (t : Top M F U y) (ht : T ∈ F) (nt : T ∉ M) (hit : Touch U T)
    (o : Owner U T d y) (nm : d ∉ marks M F U) (num : (marks M F U).card = r) :
    False := by
  have eq : marks M F U = U.erase d := by
    refine eq_of_subset_of_card_le ?_ (by rw [num,card_erase_of_mem o.hole,sz _ (m.1 hu)];omega)
    intro a ha
    exact mem_erase.mpr ⟨fun h => nm (h ▸ ha),mark_sub ha⟩
  apply nm
  refine marked.mpr ⟨o.hole,T,⟨ht,nt,hit,?_⟩,o.not_hole⟩
  intro V hv vt
  obtain ⟨b,x,g⟩ := owner_coords ((sz _ (m.1 hv)).trans (sz _ ht).symm) vt
    (fun e => nt (e ▸ hv))
  rcases o.mem.mp g.hole with byy|bu
  · subst b
    exact m.2.1 _ hv _ hu (g.hole_inj (back o))
  have mb : b ∈ marks M F U := eq.symm ▸ mem_erase.mpr bu
  obtain ⟨P,p,h⟩ := t.get mb
  apply p.only _ hv
  refine touching_face ((sz _ (m.1 hv)).trans (sz _ p.mem).symm)
    (C := T.erase b) ?_ (by rw [g.eq];exact subset_insert _ _) ?_
  · rw [card_erase_of_mem g.hole,sz _ ht,sz _ (m.1 hv)]
    omega
  intro a ha
  simp only [mem_erase,o.mem] at ha
  rw [h.mem]
  grind

theorem three_marks (m : MaximalSize F M) (sz : Uniform (r+1) F)
    (hu : U ∈ M) (ma : 3 ≤ (marks M F U).card) :
    ∃ C : Family α, Uniform r C ∧ Local M F U C ∧ 2*C.card ≤ r+3 := by
  obtain ⟨y,t⟩ := top_exists m sz hu (show 2 ≤ (marks M F U).card by omega)
  obtain ⟨C,c,h,s⟩ := top_cover (sz _ (m.1 hu)) t.out Subset.rfl
  rw [card_insert_of_notMem t.out,sz _ (m.1 hu)] at s
  have pay := h y (mem_insert_self _ _)
  rw [erase_insert t.out] at pay
  refine ⟨C,c,⟨pay,?_⟩,by omega⟩
  intro T ht nt hit un
  obtain ⟨d,z,o⟩ := outside m sz hu ht nt hit
  have ne : y ≠ z := by
    intro e
    subst z
    exact un ((slice o) ▸ h d (mem_insert_of_mem o.hole))
  left
  apply t.available o ne
  by_cases h' : d ∈ marks M F U
  · rw [card_erase_of_mem h']
    omega
  rw [erase_eq_of_notMem h']
  omega

end Triples

end Sauer.Exchanges
