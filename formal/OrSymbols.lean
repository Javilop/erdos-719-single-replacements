import OrMenus

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {a : ι → α} {t : ι → Finset (Finset α)} {s b : Finset ι} {p : Finset α}

/-- Grow a proper subset of the triples from a root. Every label
is present one step before the last triple is added. -/
theorem Labelled.frame (L : Labelled a t) (h : Joined t s)
    (hp : p ∈ s.biUnion t) :
    ∃ B : Finset α, p ⊆ B ∧ s.image a ⊆ B ∧ B.card ≤ (s.biUnion t).card + 1 := by
  classical
  let V := s.biUnion t
  obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hp
  have two : 2 ≤ V.card := by
    rw [← L.size i]
    exact card_le_card fun _ h' => mem_biUnion.mpr ⟨i,hi,h'⟩
  let choices := V.powerset.filter fun A =>
    p ∈ A ∧ A.card < V.card ∧ (A.biUnion id).card ≤ A.card + 2
  have non : choices.Nonempty := by
    refine ⟨{p},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hp),?_,?_,?_⟩⟩
    · simp
    · simpa only [card_singleton] using show 1 < V.card from two
    · simp [L.triple i p ht]
  obtain ⟨A,ha,maximal⟩ := exists_max_image choices Finset.card non
  obtain ⟨step,hpA,lt,small⟩ := mem_filter.mp ha
  have sub := mem_powerset.mp step
  have near (q : Finset α) (hq : q ∉ A) (w : Finset α)
      (hw : w ∈ A) (hh : (q \ w).card ≤ 1) :
      ((insert q A).biUnion id).card ≤ (insert q A).card + 2 := by
    have cover : (insert q A).biUnion id ⊆ (A.biUnion id) ∪ (q \ w) := by
      intro x hx
      obtain ⟨z,hz,hxz⟩ := mem_biUnion.mp hx
      rcases mem_insert.mp hz with rfl|inA
      · by_cases f : x ∈ w
        · exact mem_union_left _ (mem_biUnion.mpr ⟨w, hw, f⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hxz,f⟩)
      exact mem_union_left _ (mem_biUnion.mpr ⟨z,inA,hxz⟩)
    have bd := (card_le_card cover).trans (card_union_le _ _)
    rw [card_insert_of_notMem hq]
    omega
  have one : V.card ≤ A.card+1 := by
    by_contra! l
    obtain ⟨j,hj,⟨w,hw,wa⟩,q,hq,nq⟩ :=
      h.crossing A sub ⟨p,hpA⟩ (fun e => lt.ne (congrArg card e))
    have qv : q ∈ V := mem_biUnion.mpr ⟨j,hj,hq⟩
    have c := card_insert_of_notMem nq
    have good : insert q A ∈ choices := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset qv sub),mem_insert_of_mem hpA,
        by omega,near q nq w wa (L.near _ _ hw _ hq)⟩
    have := maximal _ good
    omega
  refine ⟨A.biUnion id,(fun _ hx => mem_biUnion.mpr ⟨p,hpA,hx⟩),?_,by change _ ≤ V.card+1;omega⟩
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have sj : t j ⊆ V := fun _ h' => mem_biUnion.mpr ⟨j,hj,h'⟩
  by_contra n
  have st : t j ⊆ V \ A := by
    intro w hw
    exact mem_sdiff.mpr ⟨sj hw, fun f => n (mem_biUnion.mpr ⟨w,f,L.name j w hw⟩)⟩
  have := card_le_card st
  rw [card_sdiff_of_subset sub,L.size] at this
  omega

end Triples

end Sauer.Exchanges
