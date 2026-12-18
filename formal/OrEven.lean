import OrPolicy

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {M F S C : Family α} {T U V P Q : Finset α} {k r : ℕ}
variable {a b c d e f x y z : α} {A B H : Finset α}
variable {g : Finset α → Finset α}

lemma paired_even {H : Finset α} (z : α → α)
    (pair : ∀ b ∈ H, z b ∈ H ∧ z b ≠ b ∧ z (z b) = b) : ∃ t, H.card = 2*t := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases h : H = ∅
    · exact ⟨0,by simp [h]⟩
    obtain ⟨b,hb⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨hc,cb,k⟩ := pair b hb
    have mem : z b ∈ H.erase b := mem_erase.mpr ⟨cb,hc⟩
    have sub := (erase_ssubset mem).trans (erase_ssubset hb)
    have size := card_erase_of_mem mem
    have size' := card_erase_of_mem hb
    have n := card_pos.mpr (show (H.erase b).Nonempty from ⟨z b,mem⟩)
    obtain ⟨t,ht⟩ := ih _ sub (by
      intro i hi
      obtain ⟨ic,ib,hi⟩ : i ≠ z b ∧ i ≠ b ∧ i ∈ H := by simpa only [mem_erase] using hi
      obtain ⟨p,q,v⟩ := pair i hi
      exact ⟨mem_erase.mpr ⟨fun eq => ib (v.symm.trans ((congrArg z eq).trans k)),
        mem_erase.mpr ⟨fun eq => ic (v.symm.trans (congrArg z eq)),p⟩⟩,q,v⟩)
    exact ⟨t+1,by omega⟩

lemma hard_even (m : MaximalSize F M) (sz : Uniform (r+1) F)
    (hu : U ∈ M) (le : 2 ≤ r) (fail : ¬Affordable M F U r) (many : Many M F U) :
    ∃ t, r = 2*t := by
  classical
  have low : (marks M F U).card ≤ 1 := Nat.le_of_not_gt (fun z => fail (multi m sz hu le z))
  obtain ⟨d,e,f,p,q,ef⟩ := leaves m sz hu low many
  have ex (b : α) (hb : b ∈ U.erase d) : ∃ c ∈ U.erase d, c ≠ b ∧
      ∃ V ∈ M, Square U V b c e f := by
    obtain ⟨V,hv,c,hc,bc,g,_⟩ := danger m sz hu le fail p q ef hb
    exact ⟨c,hc,bc.symm,V,hv,g⟩
  choose! z a b w using ex
  have pair (i) (hi : i ∈ U.erase d) : z i ∈ U.erase d ∧ z i ≠ i ∧ z (z i) = i := by
    refine ⟨a i hi,b i hi,?_⟩
    obtain ⟨V,hv,g⟩ := w i hi
    obtain ⟨W,hw,h⟩ := w _ (a i hi)
    have eq := m.2.1 V hv W hw (g.close h)
    subst W
    have zi := b _ (a i hi)
    have zv := (mem_erase.mp (a _ (a i hi))).2
    have := p.add
    have := q.add
    by_contra ne
    have hh := (g _).mpr (Or.inr (Or.inr ⟨zv,ne,zi⟩))
    rw [h _] at hh
    grind
  obtain ⟨t,ht⟩ := paired_even z pair
  rw [card_erase_of_mem p.old,sz _ (m.1 hu),Nat.add_sub_cancel] at ht
  exact ⟨t,ht⟩

lemma Policy.no_donors (m : MaximalSize F M) (sz : Uniform (r+1) F)
    (le : 2 ≤ r) (j : Policy M F r g) (ev : ∃ t, r+1 = 2*t) : donors M g = ∅ := by
  apply eq_empty_of_forall_notMem
  intro U hu
  obtain ⟨V,hv,e⟩ := mem_image.mp (mem_sdiff.mp hu).1
  obtain ⟨⟨d,b,c,x,y,h⟩,fail⟩ := j.saved hv
  have many : Many M F V :=
    ⟨_,_,h.left.pr,h.right.pr,other_tip h.left.own h.right.own h.ef⟩
  obtain ⟨t,ht⟩ := hard_even m sz (mem_filter.mp hv).1 le fail many
  obtain ⟨k,hk⟩ := ev
  omega

end Triples

end Sauer.Exchanges
