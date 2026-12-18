import OneSelection

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {M F S C : Family α} {T U V P Q : Finset α} {k r : ℕ}

def live (M F : Family α) (T : Finset α) : Family α := by
  classical
  exact (contacts M T).filter (fun U => ¬Isolated M F T U)

lemma mem_live : U ∈ live M F T ↔ U ∈ contacts M T ∧ ¬ Isolated M F T U := by
  classical
  exact mem_filter

lemma live_card (m : MaximalSize F M) (sz : Uniform k F) (ft : T ∈ F) (nt : T ∉ M) :
    (live M F T).card ≤ k := by
  classical
  let I := live M F T
  have old (i : ↥I) := in_contact.mp (mem_live.mp i.2).1
  have oc (i : ↥I) := owner_coords ((sz _ (m.1 (old i).1)).trans (sz _ ft).symm)
    (old i).2 (show i.1 ≠ T from fun e => nt (e ▸ (old i).1))
  choose a x own using oc
  have inj_a : Function.Injective a := by
    intro i j e
    have g : Owner T j.1 (a i) (x j) := by rw [e];exact own j
    exact Subtype.ext (m.2.1 _ (old i).1 _ (old j).1 ((own i).hole_inj g))
  have sub : I.attach.image a ⊆ T := image_subset_iff.mpr (fun i _ => (own i).hole)
  simpa only [card_image_of_injective _ inj_a,card_attach,sz _ ft] using card_le_card sub

theorem mixed4 (m : MaximalSize F M) (sz : Uniform k F) (ft : T ∈ F) (nt : T ∉ M)
    (small : (live M F T).card ≤ 4)
    (opts : ∀ U ∈ contacts M T, Single M F T U)
    (uniq : ∀ U ∈ contacts M T, ∀ V ∈ contacts M T, ¬Ready M F T U → ¬Ready M F T V → U = V) : False := by
  classical
  let I := contacts M T
  let S := live M F T
  have inside : S ⊆ I := fun _ h => (mem_live.mp h).1
  obtain ⟨B,hB,sep⟩ := simultaneous4 m sz ft nt inside small
    (fun U h => opts U (inside h))
    (fun U h V t p q => uniq U (inside h) V (inside t)
      (fun z => (mem_live.mp h).2 (z.resolve_left p))
      (fun z => (mem_live.mp t).2 (z.resolve_left q)))
  have ex (i : ↥I) : ∃ P, Private M F i.1 P ∧ ¬Touch P T ∧
        ((∃ h : i.1 ∈ S, P = B ⟨i.1,h⟩) ∨ ∀ V ∈ I, i.1 ≠ V →
         ∀ Q, Private M F V Q → ¬Touch Q T → ¬Touch P Q) := by
    by_cases h : i.1 ∈ S
    · exact ⟨B ⟨i.1,h⟩,(hB ⟨i.1,h⟩).1,(hB ⟨i.1,h⟩).2,.inl ⟨h,rfl⟩⟩
    have iso : Isolated M F T i.1 := by
      by_contra n
      exact h (mem_live.mpr ⟨i.2,n⟩)
    obtain ⟨P,u,v,w⟩ := iso
    exact ⟨P,u,v,.inr w⟩
  choose X hx no alt using ex
  apply replace_contacts m ft X hx no
  intro i j ij clash
  have ne : i.1 ≠ j.1 := fun e => ij (Subtype.ext e)
  rcases alt i with ⟨hi,e⟩|h
  · rcases alt j with ⟨hj,f⟩|g
    · rw [e,f] at clash
      exact sep _ _ (fun h => ne (congrArg (fun x : ↥S => x.1) h)) clash
    exact g _ i.2 ne.symm _ (hx _) (no _) clash.symm
  exact h _ j.2 ne _ (hx _) (no _) clash

end Triples

end Sauer.Exchanges
