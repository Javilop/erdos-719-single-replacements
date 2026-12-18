import OrExchange
import ExchangePay

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {M F S C : Family α} {T U V P Q : Finset α} {k r : ℕ}

def Isolated (M F : Family α) (T U : Finset α) : Prop :=
  ∃ P, Private M F U P ∧ ¬Touch P T ∧ ∀ V ∈ contacts M T, U ≠ V →
      ∀ Q, Private M F V Q → ¬Touch Q T → ¬Touch P Q

def Ready (M F : Family α) (T U : Finset α) : Prop :=
  Two M F T U ∨ Isolated M F T U

theorem mixed (m : MaximalSize F M) (sz : Uniform k F) (ft : T ∈ F) (nt : T ∉ M)
    (opts : ∀ U ∈ contacts M T, Ready M F T U) : False := by
  classical
  let I := contacts M T
  let S := I.filter (Two M F T)
  obtain ⟨B,hB,sep⟩ := simultaneous m sz ft nt (filter_subset _ I : S ⊆ I)
    (fun _ h => (mem_filter.mp h).2)
  have ex (i : ↥I) : ∃ P, Private M F i.1 P ∧ ¬Touch P T ∧
        ((∃ h : i.1 ∈ S, P = B ⟨i.1,h⟩) ∨ ∀ V ∈ I, i.1 ≠ V →
         ∀ Q, Private M F V Q → ¬Touch Q T → ¬Touch P Q) := by
    by_cases h : i.1 ∈ S
    · exact ⟨B ⟨i.1,h⟩,(hB ⟨i.1,h⟩).1,(hB ⟨i.1,h⟩).2,.inl ⟨h,rfl⟩⟩
    obtain ⟨P,u,v,w⟩ := (opts _ i.2).resolve_left (fun f => h (mem_filter.mpr ⟨i.2,f⟩))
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

def Local (M F : Family α) (U : Finset α) (C : Family α) : Prop :=
  Pays C U ∧ ∀ T ∈ F, T ∉ M → Touch U T → ¬Pays C T → Ready M F T U

lemma Local.enlarge (h : Local M F U C) (sub : C ⊆ S) : Local M F U S :=
  ⟨h.1.mono sub, fun T p q a b => h.2 T p q a (fun z => b (z.mono sub))⟩

lemma all_paid (m : MaximalSize F M) (sz : Uniform k F)
    (rows : ∀ U ∈ M, Local M F U C) : Covers F C := by
  intro T ht
  by_cases h : T ∈ M
  · exact (rows _ h).1
  by_contra un
  exact mixed m sz ht h fun U hu => (rows _ (in_contact.mp hu).1).2 T ht h (in_contact.mp hu).2 un

end Triples

end Sauer.Exchanges
