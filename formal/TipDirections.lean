import Directions

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α] [Finite ι]

/-- Distinct unordered pairs within each class of identical tips. -/
theorem inside_classes (a y : ι → α) (ha : Function.Injective a)
    (D : ι → Finset α) (hd : ∀ i, a i ∉ D i)
    (ht : ∀ i, (D i).Nonempty)
    (hs : ∀ i j, y i = y j → (D i).card < 2 → (D j).card < 2 → i = j) :
    ∃ d : ι → α, (∀ i, d i ∈ D i) ∧
      ∀ i j, i ≠ j → y i = y j → d i = a j → d j ≠ a i := by
  classical
  have H (z : α) := distinct_pairs (fun i : {i // y i = z} => a i.val)
    (fun _ _ h => Subtype.ext (ha h)) (fun i => D i.val)
    (fun i => hd i.val) (fun i => ht i.val)
    (fun i j hi hj => Subtype.ext
       (hs i.val j.val (i.property.trans j.property.symm) hi hj))
  choose f hf hinj using H
  refine ⟨fun i => f (y i) ⟨i,rfl⟩,fun i => hf _ ⟨i,rfl⟩,?_⟩
  intro i j hij htip h1 h2
  change f (y i) ⟨i,rfl⟩ = a j at h1
  have hgen : ∀ z (h : y j = z), f z ⟨j,h⟩ = a i := by
    rintro _ rfl
    exact h2
  have h2' := hgen (y i) htip.symm
  apply hij
  suffices hh : (⟨i,rfl⟩ : {k // y k = y i}) = ⟨j,htip.symm⟩ from
    congrArg Subtype.val hh
  apply hinj (y i)
  change ({a i, f (y i) ⟨i,rfl⟩} : Finset α) = {a j,f (y i) ⟨j,htip.symm⟩}
  rw [h1,h2',pair_comm]

def Swapped (x y : ι → α) (i j : ι) : Prop :=
  y i = x j ∧ y j = x i

/-- Preassign different directions to the members of each mutually swapped pair. -/
theorem preassign (x y : ι → α) (hx : Function.Injective x) (hxy : ∀ i, y i ≠ x i)
    (D : ι → Finset α) (ht : ∀ i, 2 ≤ (D i).card) :
    ∃ f : ι → α, (∀ i, f i ∈ D i) ∧ ∀ i j, Swapped x y i j → f i ≠ f j := by
  classical
  let := Fintype.ofFinite ι
  let o := Fintype.equivFin ι
  choose p hp using fun i => card_pos.mp (show 0 < (D i).card by have := ht i; omega)
  let early (j i : ι) := Swapped x y i j ∧ o j < o i
  have non (i) : ∃ t ∈ D i, ∀ j, early j i → t ≠ p j := by
    by_cases h : ∃ j, early j i
    · obtain ⟨j,hj⟩ := h
      have hh := ht i
      obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((D i).erase (p j)).card by
        by_cases hm : p j ∈ D i
        · rw [card_erase_of_mem hm]; omega
        · rw [erase_eq_of_notMem hm]; omega)
      refine ⟨w,(mem_erase.mp hw).2,?_⟩
      intro k hk
      have hkj := hx (hk.1.1.symm.trans hj.1.1)
      rw [hkj]
      exact (mem_erase.mp hw).1
    · exact ⟨p i,hp i,fun j hj => (h ⟨j,hj⟩).elim⟩
  choose q hq hdiff using non
  let f (i) := if ∃ j, early j i then q i else p i
  have aux (i j) (h : early j i) : f i ≠ f j := by
    have no : ¬∃ k, early k j := by
      rintro ⟨k,hk⟩
      have hki := hx (hk.1.1.symm.trans h.1.2)
      exact (not_lt.mpr h.2.le) (hki ▸ hk.2)
    simpa only [f,if_pos (show ∃ k, early k i from ⟨j,h⟩),if_neg no] using hdiff i j h
  refine ⟨f,fun i => ?_,fun i j h => ?_⟩
  · unfold f
    split
    · exact hq i
    · exact hp i
  · rcases lt_trichotomy (o i) (o j) with hh|hh|hh
    · exact (aux j i ⟨⟨h.2,h.1⟩,hh⟩).symm
    · exact (hxy i (h.1.trans (congrArg x (o.injective hh).symm))).elim
    · exact aux i j ⟨h,hh⟩

/-- The two types of forbidden coincidences in the private exchange lemma
can be avoided simultaneously. Only two choices per row are necessary. -/
theorem choose_directions (a x y : ι → α) (ha : Function.Injective a)
    (hx : Function.Injective x) (hxy : ∀ i, y i ≠ x i)
    (D : ι → Finset α) (hd : ∀ i, a i ∉ D i)
    (ht : ∀ i, 2 ≤ (D i).card) :
    ∃ d : ι → α, (∀ i, d i ∈ D i) ∧
        (∀ i j, i ≠ j → y i = y j → d i = a j → d j ≠ a i) ∧
        ∀ i j, Swapped x y i j → d i ≠ d j := by
  classical
  obtain ⟨p,hp,hn⟩ := preassign x y hx hxy D ht
  let L (i) := if ∃ j, Swapped x y i j then ({p i} : Finset α) else D i
  have sub (i) : L i ⊆ D i := by
    unfold L
    split
    · exact singleton_subset_iff.mpr (hp i)
    · exact Subset.rfl
  have point (i) : p i ∈ L i := by
    unfold L
    split
    · simp
    · exact hp i
  have lost (i) (hi : (L i).card < 2) : ∃ j, Swapped x y i j := by
    by_contra h
    exact (not_lt.mpr (ht i)) (by simpa only [L, if_neg h] using hi)
  have short (i j) (e : y i = y j) (hi : (L i).card < 2) (hj : (L j).card < 2) :
      i = j := by
    obtain ⟨u,hu⟩ := lost i hi
    obtain ⟨v,hv⟩ := lost j hj
    have := hx (hu.1.symm.trans (e.trans hv.1))
    subst v
    exact hx (hu.2.symm.trans hv.2)
  obtain ⟨d,h,q⟩ := inside_classes a y ha L
     (fun i hi => hd i (sub i hi)) (fun i => ⟨p i, point i⟩) short
  refine ⟨d,fun i => sub i (h i),q,?_⟩
  have fix (i j) (hh : Swapped x y i j) : d i = p i := by
    have hd' := h i
    rw [show L i = {p i} from if_pos ⟨j,hh⟩] at hd'
    exact mem_singleton.mp hd'
  intro i j hh
  rw [fix i j hh, fix j i ⟨hh.2,hh.1⟩]
  exact hn i j hh

end Sauer.Exchanges
