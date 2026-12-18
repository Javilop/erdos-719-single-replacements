import ExchangeContacts

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α] [Finite ι]

variable {T U V P Q : Finset α} {M F : Family α} {a b d e x y z w : α} {k : ℕ}

theorem Owner.common_tip (h : Owner T U a x)
    (m : MaximalSize F M) (sz : Uniform k F) (ov : T ∈ overlap F M)
    (hu : U ∈ M) (mx : x ∈ marks M F U) :
    ∃ y, y ≠ x ∧ ∀ d ∈ (marks M F U).erase x,
      ∃ Q, Private M F U Q ∧ Bent T Q a x y d := by
  obtain ⟨ft,_,no⟩ := mem_overlap.mp ov
  obtain ⟨xu,P,p,xp⟩ := marked.mp mx
  have pq : P ≠ U := by
    intro he
    exact p.out (he.symm ▸ hu)
  obtain ⟨y,yp,yu⟩ := vanish ((sz _ p.mem).trans (sz _ (m.1 hu)).symm) pq
  have yx : y ≠ x := fun e => yu (e.symm ▸ xu)
  have yt : y ∉ T := by
    intro f
    have sub : T ⊆ P := by
      intro i it
      by_cases hi : i = y
      · exact hi.symm ▸ yp
      have ia : i ≠ a := by
        intro e
        have ya : y ≠ a := fun he => hi (e.trans he.symm)
        exact yu (h.mem.mpr (Or.inr ⟨ya,f⟩))
      exact p.hit.keep xu xp (h.mem.mpr (Or.inr ⟨ia,it⟩)) (fun e => h.new (e ▸ it))
    have same := eq_of_subset_of_card_le sub (by rw [sz _ p.mem,sz _ ft])
    exact no _ hu (same.symm ▸ p)
  refine ⟨y,yx,?_⟩
  intro d hd
  obtain ⟨dx,r⟩ := mem_erase.mp hd
  obtain ⟨du,Q,q,dq⟩ := marked.mp r
  have hh := (h.mem.mp du).resolve_left dx
  have xq := q.hit.keep du dq xu dx.symm
  have yq := q.share m hu p du dq (p.hit.keep xu xp du dx) yp yu
  refine ⟨Q,q,h.hole,hh.2,hh.1,h.new,yt,yx,?_⟩
  intro i
  constructor
  · intro iq
    by_cases f : i = y
    · exact Or.inr (Or.inl f)
    rcases h.mem.mp (q.hit.symm.keep yq yu iq f) with hx|hi
    · exact Or.inl hx
    · exact Or.inr (Or.inr ⟨hi.2,hi.1,fun e => dq (e ▸ iq)⟩)
  · rintro (rfl|rfl|⟨ht,ha,hd⟩)
    · exact xq
    · exact yq
    · exact q.hit.keep du dq (h.mem.mpr (Or.inr ⟨ha,ht⟩)) hd

end Sauer.Exchanges
