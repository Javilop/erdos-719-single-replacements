import OrSymbols

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {a : ι → α} {t : ι → Finset (Finset α)} {s b : Finset ι} {p : Finset α}

theorem Labelled.room (L : Labelled a t) (h : Joined t s)
    (hp : p ∈ s.biUnion t) {i j : ι} (dif : i ≠ j) (i0 : i ∉ s) (j0 : j ∉ s)
    (ip : p ∈ t i) (jp : p ∈ t j) :
    s.card < (s.biUnion t).card := by
  obtain ⟨B,hpB,hsB,bd⟩ := L.frame h hp
  have ni : a i ∉ s.image a := by
    intro e
    obtain ⟨u,hu,eq⟩ := mem_image.mp e
    exact i0 (L.inj eq ▸ hu)
  have nj : a j ∉ insert (a i) (s.image a) := by
    intro e
    rcases mem_insert.mp e with f|f
    · exact dif (L.inj f.symm)
    · obtain ⟨u,hu,eq⟩ := mem_image.mp f
      exact j0 (L.inj eq ▸ hu)
  have c := card_le_card (insert_subset (hpB (L.name j p jp))
    (insert_subset (hpB (L.name i p ip)) hsB))
  rw [card_insert_of_notMem nj, card_insert_of_notMem ni,card_image_of_injective _ L.inj] at c
  omega

/-- A connected graph of triples has excess at most one, even
on a subset of its edges. -/
theorem Labelled.excess (L : Labelled a t) (h : Joined t s) (sub : b ⊆ s) :
    b.card ≤ (b.biUnion t).card + 1 := by
  classical
  by_cases nz : b.Nonempty
  · obtain ⟨i,hi⟩ := nz
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (t i).card by rw [L.size];decide)
    have pb : p ∈ b.biUnion t := mem_biUnion.mpr ⟨i,hi,hp⟩
    let V := s.biUnion t
    let C := s.powerset.filter fun A =>
      b ⊆ A ∧ b.card + (A.biUnion t).card ≤ A.card + (b.biUnion t).card
    have non : C.Nonempty :=
      ⟨b,mem_filter.mpr ⟨mem_powerset.mpr sub,Subset.rfl,le_rfl⟩⟩
    obtain ⟨A,hA,best⟩ := exists_max_image C Finset.card non
    obtain ⟨hs,ba,ineq⟩ := mem_filter.mp hA
    have inc := mem_powerset.mp hs
    have full : A.biUnion t = V := by
      by_contra miss
      obtain ⟨j,hj,⟨w,hw,wa⟩,q,hq,nq⟩ :=
        h.crossing (A.biUnion t) (union_mono inc) ⟨p,union_mono ba pb⟩ miss
      have ja : j ∉ A := fun u => nq (mem_biUnion.mpr ⟨j,u,hq⟩)
      have del : (insert j A).biUnion t ⊆ (A.biUnion t) ∪ ((t j).erase w) := by
        intro z hz
        obtain ⟨r,hr,hzr⟩ := mem_biUnion.mp hz
        rcases mem_insert.mp hr with rfl|u
        · by_cases eq : z = w
          · exact mem_union_left _ (eq.symm ▸ wa)
          exact mem_union_right _ (mem_erase.mpr ⟨eq,hzr⟩)
        exact mem_union_left _ (mem_biUnion.mpr ⟨r,u,hzr⟩)
      have bd := (card_le_card del).trans (card_union_le _ _)
      rw [card_erase_of_mem hw,L.size] at bd
      have plus := card_insert_of_notMem ja
      have good : insert j A ∈ C := mem_filter.mpr ⟨mem_powerset.mpr
        (insert_subset hj inc),ba.trans (subset_insert _ _),by omega⟩
      have := best _ good
      omega
    obtain ⟨B,_,hsB,bd⟩ := L.frame h (union_mono sub pb)
    have card := card_le_card hsB
    rw [card_image_of_injective _ L.inj] at card
    have := card_le_card inc
    rw [full] at ineq
    change B.card ≤ V.card + 1 at bd
    omega
  rw [not_nonempty_iff_eq_empty.mp nz]
  simp

end Triples

end Sauer.Exchanges
