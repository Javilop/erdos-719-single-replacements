import OrKeep

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {M F S C : Family α} {T U V P Q : Finset α} {k r : ℕ}
variable {a b c d e f x y z : α} {A B H : Finset α}

lemma one_mark (m : MaximalSize F M) (sz : Uniform k F) (hu : U ∈ M)
    (ma : a ∈ marks M F U) :
    ∃ P y, Private M F U P ∧ Owner U P a y := by
  obtain ⟨au,P,h,pa⟩ := marked.mp ma
  obtain ⟨d,y,o⟩ := outside m sz hu h.mem h.out h.hit
  have e := h.hit.unique au pa o.hole o.not_hole
  exact ⟨P,y,h,e.symm ▸ o⟩

structure Top (M F : Family α) (U : Finset α) (y : α) : Prop where
  out : y ∉ U
  atMark : ∀ a ∈ marks M F U, Private M F U (insert y (U.erase a))

lemma top_exists (m : MaximalSize F M) (sz : Uniform k F) (hu : U ∈ M)
    (ma : 2 ≤ (marks M F U).card) : ∃ y, Top M F U y := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (marks M F U).card by omega)
  obtain ⟨P,y,p,h⟩ := one_mark m sz hu ha
  refine ⟨y,h.new,?_⟩
  intro b hb
  by_cases e : a = b
  · rw [← e,← h.eq]
    exact p
  obtain ⟨Q,z,q,g⟩ := one_mark m sz hu hb
  have eq : y = z := by
    by_contra ne
    exact apart h g e ne (p.meet m hu q)
  rw [eq,← g.eq]
  exact q

lemma Top.get (t : Top M F U y) (ma : a ∈ marks M F U) :
    ∃ P, Private M F U P ∧ Owner U P a y :=
  ⟨_,t.atMark a ma,mark_sub ma,t.out,rfl⟩

lemma Top.available (t : Top M F U y) (o : Owner U T d z)
    (ne : y ≠ z) (n : 2 ≤ ((marks M F U).erase d).card) : Two M F T U := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < ((marks M F U).erase d).card from n)
  obtain ⟨P,p,h⟩ := t.get (mem_erase.mp ha).2
  obtain ⟨Q,q,g⟩ := t.get (mem_erase.mp hb).2
  exact ⟨P,Q,p,apart h o (mem_erase.mp ha).1 ne,q,apart g o (mem_erase.mp hb).1 ne,
    unlike h g ab⟩

lemma slice (o : Owner U T d y) : (insert y U).erase d = T := by
  have := o.new
  have := o.hole
  ext i
  simp only [mem_erase,mem_insert,o.mem]
  grind

lemma top_cover (sz : U.card = r+1) (out : y ∉ U) (sub : A ⊆ insert y U) :
    ∃ K : Family α, Uniform r K ∧ (∀ d ∈ A, Pays K ((insert y U).erase d)) ∧
      2*K.card ≤ A.card + 1 := by
  let Z := insert y U
  let B := A.image Z.erase
  have zb : Z.card = r+1+1 := by rw [show Z = insert y U from rfl,card_insert_of_notMem out,sz]
  have un : Uniform (r+1) B := by
    intro X hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    rw [card_erase_of_mem (show d ∈ Z from sub hd),zb,Nat.add_sub_cancel]
  have touch (X) (hx : X ∈ B) (Y) (hy : Y ∈ B) : Touch X Y := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    have le (i j : α) : (Z.erase i \ Z.erase j).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      simp only [mem_sdiff,mem_erase] at ha hb
      grind
    exact ⟨le d e,le e d⟩
  obtain ⟨K,hK,p,s⟩ := Small.pair_cover un touch
  have n : B.card ≤ A.card := card_image_le
  exact ⟨K,hK,fun d hd => p _ (mem_image.mpr ⟨d,hd,rfl⟩),by omega⟩

end Triples

end Sauer.Exchanges
