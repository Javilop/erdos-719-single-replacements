import Pairings

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α] [Finite ι]

open Sauer.Small
variable {M F : Family α} {U T S : Finset α} {r : ℕ}

def kept (U S : Finset α) : Family α := (U \ S).image U.erase

lemma kept_face {d : α} (hu : d ∈ U) (out : d ∉ S) :
    U.erase d ∈ kept U S :=
  mem_image.mpr ⟨d,mem_sdiff.mpr ⟨hu,out⟩,rfl⟩

lemma exposed (m : MaximalSize F M) (sz : Uniform (r+1) F)
    (hu : U ∈ M) (p : T ∈ pending F M U (kept U S)) :
    ∃ d ∈ S, d ∈ U ∧ d ∉ T := by
  obtain ⟨pr,h⟩ := mem_pending.mp p
  have ne : U ≠ T := fun e => pr.out (e ▸ hu)
  obtain ⟨d,du,dt⟩ := vanish ((sz _ (m.1 hu)).trans (sz _ pr.mem).symm) ne
  exact ⟨d,by by_contra ht;exact h ⟨_,kept_face du ht,pr.hit.side du dt⟩,du,dt⟩

lemma pending_count (m : MaximalSize F M) (sz : Uniform (r+1) F)
    (hu : U ∈ M) (en : S.Nonempty → 2 ≤ (marks M F U).card) :
    (pending F M U (kept U S)).card ≤ S.card := by
  classical
  let J := pending F M U (kept U S)
  choose d ds du dt using fun i : ↥J => exposed m sz hu i.2
  have inj : Function.Injective d := by
    intro i j hh
    have pi := (mem_pending.mp i.2).1
    have pj := (mem_pending.mp j.2).1
    exact Subtype.ext (pi.unique m hu pj sz (en ⟨d i,ds i⟩) (du i) (dt i)
      (by rw [hh];exact dt j))
  have sub : J.attach.image d ⊆ S := image_subset_iff.mpr (fun i _ => ds i)
  simpa only [card_image_of_injective _ inj, card_attach] using card_le_card sub

/-- Keep all faces except for the indicated active set. Pair the
remaining private members. -/
theorem pay_row (m : MaximalSize F M) (sz : Uniform (r+1) F) (hu : U ∈ M)
    (sub : S ⊆ U) (size : S.card ≤ r)
    (en : S.Nonempty → 2 ≤ (marks M F U).card) :
    ∃ C : Family α, Uniform r C ∧ kept U S ⊆ C ∧ Pays C U ∧
       (∀ T, Private M F U T → Pays C T) ∧
       2*C.card + S.card ≤ 2*(r+1)+1 ∧ (S = ∅ → C.card ≤ r+1) := by
  classical
  have us := sz _ (m.1 hu)
  let K := kept U S
  let J := pending F M U K
  have ks : K.card ≤ U.card - S.card :=
    card_image_le.trans (card_sdiff_of_subset sub).le
  have ku : Uniform r K := by
    intro X h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    rw [card_erase_of_mem (mem_sdiff.mp hd).1,us,Nat.add_sub_cancel]
  have pay : Pays K U := by
    have fp := card_sdiff_of_subset sub
    obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (U \ S).card by omega)
    exact ⟨U.erase d,mem_image.mpr ⟨d,hd,rfl⟩,erase_subset _ _⟩
  have un : Uniform (r+1) J := fun _ h => sz _ (mem_pending.mp h).1.mem
  obtain ⟨L,ul,cl,bl⟩ := pair_cover un
    (fun _ i _ j => (mem_pending.mp i).1.meet m hu (mem_pending.mp j).1)
  have pd : J.card ≤ S.card := pending_count m sz hu en
  have total := card_union_le K L
  have kc : K ⊆ K ∪ L := subset_union_left
  refine ⟨K ∪ L,?_,kc,pay.mono kc,?_,by omega,?_⟩
  · intro X h
    exact (mem_union.mp h).elim (ku X) (ul X)
  · intro T p
    by_cases h : Pays K T
    · exact h.mono kc
    exact Pays.mono (cl _ (mem_pending.mpr ⟨p,h⟩)) subset_union_right
  · intro e
    have emp : S.card = 0 := by rw [e,card_empty]
    omega

end Sauer.Exchanges
