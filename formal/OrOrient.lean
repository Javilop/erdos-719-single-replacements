import OrPieces

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {a : ι → α} {t : ι → Finset (Finset α)} {s b : Finset ι} {p : Finset α}
variable {sign : ι → Finset α → Bool}

theorem Labelled.central (L : Labelled a t) (sig : ι → Finset α → Bool)
    (miss : (s.biUnion t).card < s.card)
    (small : ∀ b ⊆ s, b ≠ s → b.card ≤ (b.biUnion t).card) :
    Can t sig s ∅ := by
  classical
  obtain ⟨p,i,hi,j,_,dif,ip,jp,eq⟩ := L.pair miss sig
  obtain ⟨f,mem,inj⟩ := (L.rest i j dif ip jp hi small).assign
  let D : Finset ι := {i,j}
  let g (z) := if z ∈ D then p else f z
  have inside (z) (hz : z ∈ D) : p ∈ t z ∧ sig z p = sig i p := by
    rcases mem_insert.mp hz with rfl|e
    · exact ⟨ip,rfl⟩
    rw [mem_singleton.mp e]
    exact ⟨jp,eq.symm⟩
  have outside (z) (sz : z ∈ s) (nz : z ∉ D) : f z ∈ t z ∧ f z ≠ p := by
    obtain ⟨w,hw,wn,e⟩ := mem z (mem_sdiff.mpr ⟨sz,nz⟩)
    rw [e]
    exact ⟨hw,fun v => wn (mem_singleton.mpr v)⟩
  refine ⟨g,?_,?_⟩
  · intro z sz
    refine ⟨?_,notMem_empty _⟩
    by_cases hz : z ∈ D
    · simpa only [g, if_pos hz] using (inside z hz).1
    simpa only [g, if_neg hz] using (outside z sz hz).1
  intro u hu v hv e
  by_cases bu : u ∈ D <;> by_cases bv : v ∈ D <;> simp only [g,bu,bv,if_true,if_false] at e ⊢
  · exact (inside u bu).2.trans (inside v bv).2.symm
  · exact ((outside v hv bv).2 e.symm).elim
  · exact ((outside u hu bu).2 e).elim
  rw [inj u (mem_sdiff.mpr ⟨hu,bu⟩) v (mem_sdiff.mpr ⟨hv,bv⟩) e]

theorem Labelled.connected (L : Labelled a t) (h : Joined t s)
    (sig : ι → Finset α → Bool) : Can t sig s ∅ := by
  classical
  by_cases easy : Enough t s ∅
  · exact easy.orient sig
  obtain ⟨c,cs,_,miss,proper⟩ := minimal easy
  simp only [sdiff_empty] at miss proper
  apply (L.central sig miss proper).join
  apply Enough.orient
  intro b hb
  have sub : b ∪ c ⊆ s := union_subset (hb.trans sdiff_subset) cs
  have dis : Disjoint b c := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hb hi)).2
  have e := L.excess h sub
  rw [card_union_of_disjoint dis,union_biUnion] at e
  have diff : b.biUnion t ∪ c.biUnion t = ((b.biUnion t) \ c.biUnion t) ∪ c.biUnion t := by
    ext x
    simp
  rw [diff] at e
  have := card_union_le ((b.biUnion t) \ c.biUnion t) (c.biUnion t)
  omega

/-- Two alternatives per owner always allow an orientation with a
consistent sign at every vertex. Hall's theorem and excess counting
avoid the need to trace the theta core explicitly. -/
theorem Labelled.orient (L : Labelled a t) (sig : ι → Finset α → Bool)
    (s : Finset ι) : Can t sig s ∅ := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : Joined t s
    · exact L.connected h sig
    unfold Joined at h
    push Not at h
    obtain ⟨b,sub,nz,pr,sep⟩ := h
    have sb : b ⊂ s := ⟨sub,fun c => pr (Subset.antisymm sub c)⟩
    obtain ⟨z,hz⟩ := nz
    have sd : s \ b ⊂ s := ⟨sdiff_subset,
      fun inc => (mem_sdiff.mp (inc (sub hz))).2 hz⟩
    exact (ih b sb).join ((ih _ sd).avoid sep)

end Triples

end Sauer.Exchanges
