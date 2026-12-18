import OrMenus

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {β : Type*} [DecidableEq β] {t : ι → Finset β} {s b : Finset ι} {D : Finset β}

def Enough (t : ι → Finset β) (s : Finset ι) (D : Finset β) : Prop :=
  ∀ c ⊆ s, c.card ≤ ((c.biUnion t) \ D).card

theorem minimal (miss : ¬Enough t s D) :
    ∃ c ⊆ s, Joined t c ∧ ((c.biUnion t) \ D).card < c.card ∧
      ∀ b ⊆ c, b ≠ c → b.card ≤ ((b.biUnion t) \ D).card := by
  classical
  let L := s.powerset.filter fun c => ((c.biUnion t) \ D).card < c.card
  unfold Enough at miss
  push Not at miss
  obtain ⟨b,hb,bd⟩ := miss
  have non : L.Nonempty := ⟨b,mem_filter.mpr ⟨mem_powerset.mpr hb,bd⟩⟩
  obtain ⟨c,hc,small⟩ := exists_min_image L Finset.card non
  have cs := mem_powerset.mp (mem_filter.mp hc).1
  have bad := (mem_filter.mp hc).2
  have each (u : Finset ι) (sub : u ⊆ c) (ne : u ≠ c) :
      u.card ≤ ((u.biUnion t) \ D).card := by
    by_contra! h
    have hu : u ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (sub.trans cs),h⟩
    exact ne (eq_of_subset_of_card_le sub (small _ hu))
  refine ⟨c,cs,?_,bad,each⟩
  intro u sub nz ne
  by_contra! none
  let E := u.biUnion t \ D
  let F := (c \ u).biUnion t \ D
  have dis : Disjoint E F := disjoint_left.mpr fun _ e f =>
    none _ (mem_sdiff.mp e).1 (mem_sdiff.mp f).1
  have union : E ∪ F ⊆ c.biUnion t \ D := by
    intro x hx
    rcases mem_union.mp hx with e|f
    · exact mem_sdiff.mpr ⟨union_mono sub (mem_sdiff.mp e).1,(mem_sdiff.mp e).2⟩
    exact mem_sdiff.mpr ⟨union_mono sdiff_subset (mem_sdiff.mp f).1,(mem_sdiff.mp f).2⟩
  have sz := card_le_card union
  rw [card_union_of_disjoint dis] at sz
  have cn : c \ u ≠ c := by
    obtain ⟨i,hi⟩ := nz
    exact fun e => (mem_sdiff.mp (show i ∈ c \ u from e.symm ▸ sub hi)).2 hi
  have left : u.card ≤ E.card := each u sub ne
  have right : (c \ u).card ≤ F.card := each _ sdiff_subset cn
  rw [card_sdiff_of_subset sub] at right
  omega

theorem Enough.assign [Inhabited β] (h : Enough t s D) :
    ∃ f : ι → β, (∀ i ∈ s, ∃ p ∈ t i, p ∉ D ∧ f i = p) ∧
      ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j := by
  classical
  let r (i : ↥s) := t i.val \ D
  have hall : ∀ b : Finset (↥s), b.card ≤ (b.biUnion r).card := by
    intro b
    have inc : b.image Subtype.val ⊆ s := by
      intro i hi
      obtain ⟨u,_,rfl⟩ := mem_image.mp hi
      exact u.property
    have bid : b.biUnion r = ((b.image Subtype.val).biUnion t) \ D := by
      ext q
      simp [r]
      aesop
    rw [bid]
    exact (card_image_of_injective b Subtype.val_injective).symm.le.trans
      (h _ inc)
  obtain ⟨g,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' r).mp hall
  refine ⟨fun i => if hi : i ∈ s then g ⟨i,hi⟩ else default,?_,?_⟩
  · intro i hi
    have good := mem_sdiff.mp (mem ⟨i,hi⟩)
    exact ⟨_,good.1,good.2,by simp [hi]⟩
  intro i hi j hj eq
  simp [hi,hj] at eq
  exact congrArg Subtype.val (inj eq)

end Triples

end Sauer.Exchanges
