import OrGeometry

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {T U P : Finset α} {a x : α}

theorem alternative (co : Owner T U a x) (near : Touch U P) (far : ¬Touch P T)
    (sz : U.card = T.card) (size : P.card = U.card) :
    ∃ y d, Bent T P a x y d := by
  have ne : P ≠ U := by
    intro h
    apply far
    rw [h,co.eq]
    exact touching_face (by rw [← co.eq];exact sz)
      (by rw [← co.eq, sz, card_erase_of_mem co.hole]
          have := card_pos.mpr (show T.Nonempty from ⟨a,co.hole⟩)
          omega) (subset_insert _ _) (erase_subset _ _)
  obtain ⟨y,yp,yu⟩ := vanish size ne
  obtain ⟨d,du,dp⟩ := vanish size.symm ne.symm
  have yx : y ≠ x := fun h => yu (h.symm ▸ co.fresh)
  have right : (T.erase a).card + 1 = P.card := by
    rw [card_erase_of_mem co.hole,size,sz]
    have := card_pos.mpr (show T.Nonempty from ⟨a,co.hole⟩)
    omega
  have dx : d ≠ x := by
    intro h
    apply far
    refine touching_face (size.trans sz) right ?_ (erase_subset _ _)
    intro i hi
    have inU := co.mem.mpr (Or.inr (mem_erase.mp hi))
    have inex : i ≠ x := fun e => co.new (e ▸ mem_of_mem_erase hi)
    exact near.keep du dp inU (fun e => inex (e.trans h))
  have da := (co.mem.mp du).resolve_left dx
  have yt : y ∉ T := by
    intro h
    have ya : y = a := by
      by_contra v
      exact yu (co.mem.mpr (Or.inr ⟨v,h⟩))
    apply far
    have rt : (T.erase d).card + 1 = P.card := by
      rw [card_erase_of_mem da.2,size,sz]
      have := card_pos.mpr (show T.Nonempty from ⟨d,da.2⟩)
      omega
    refine touching_face (size.trans sz) rt ?_ (erase_subset _ _)
    intro i hi
    by_cases ia : i = a
    · exact (ia.trans ya.symm).symm ▸ yp
    exact near.keep du dp (co.mem.mpr (Or.inr ⟨ia,mem_of_mem_erase hi⟩)) (mem_erase.mp hi).1
  refine ⟨y,d,co.hole,da.2,da.1,co.new,yt,yx,?_⟩
  intro i
  constructor
  · intro ip
    by_cases e : i = y
    · exact Or.inr (Or.inl e)
    have iu := near.symm.keep yp yu ip e
    rcases co.mem.mp iu with h|⟨h,g⟩
    · exact Or.inl h
    exact Or.inr (Or.inr ⟨g,h,fun u => dp (u ▸ ip)⟩)
  rintro (rfl|rfl|⟨t,h,g⟩)
  · exact near.keep du dp co.fresh dx.symm
  · exact yp
  exact near.keep du dp (co.mem.mpr (Or.inr ⟨h,t⟩)) g

end Triples

end Sauer.Exchanges
