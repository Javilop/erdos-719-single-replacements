import OneMixed

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {M F S C : Family α} {T U V P Q : Finset α} {k r : ℕ}
variable {a b c d e f x y z : α} {A B H : Finset α}
variable {g D : Finset α → Finset α} {E : Finset α → Finset α → Prop}

def Lenient (M F : Family α) (U : Finset α) (C : Family α) (E : Finset α → Prop) : Prop :=
  Pays C U ∧ ∀ T ∈ F, T ∉ M → Touch U T → ¬Pays C T →
    Ready M F T U ∨ Single M F T U ∧ E T

lemma Lenient.enlarge {e : Finset α → Prop} (h : Lenient M F U C e) (sub : C ⊆ S) :
    Lenient M F U S e :=
  ⟨h.1.mono sub, fun T p q a b => h.2 T p q a (fun z => b (z.mono sub))⟩

lemma Ready.one (h : Ready M F T U) : Single M F T U := by
  rcases h with ⟨P,Q,p,q,_⟩|⟨P,p,q,_⟩ <;> exact ⟨P,p,q⟩

def GoodDiscount (M F S : Family α) (E : Finset α → Finset α → Prop) : Prop :=
   ∀ T ∈ F, T ∉ M → ∀ U ∈ S, E U T → ¬ Ready M F T U →
    (live M F T).card ≤ 4 ∧ ∀ V ∈ S, E V T → ¬ Ready M F T V → U = V

lemma use_discount (m : MaximalSize F M) (sz : Uniform k F)
    (ok : GoodDiscount M F S E)
    (rows : ∀ U ∈ M, Lenient M F U C (fun T => U ∈ S ∧ E U T)) : Covers F C := by
  intro T ht
  by_cases h : T ∈ M
  · exact (rows _ h).1
  by_contra un
  have act (U) (hu : U ∈ contacts M T) :=
    (rows _ (in_contact.mp hu).1).2 T ht h (in_contact.mp hu).2 un
  have ex (U) (hu : U ∈ contacts M T) (n : ¬ Ready M F T U) :=
    (act U hu).resolve_left n
  by_cases all : ∀ U ∈ contacts M T, Ready M F T U
  · exact mixed m sz ht h all
  push Not at all
  obtain ⟨U,hu,n⟩ := all
  obtain ⟨_,u,v⟩ := ex U hu n
  apply mixed4 m sz ht h (ok T ht h U u v n).1
  · intro V hv
    exact (act V hv).elim Ready.one And.left
  intro V hv W hw i j
  obtain ⟨_,s,t⟩ := ex V hv i
  obtain ⟨_,a,b⟩ := ex W hw j
  exact (ok T ht h V s t i).2 W a b j

def CanSave (M F : Family α) (U : Finset α) (r : ℕ) (E : Finset α → Prop) : Prop :=
   ∃ C : Family α, Uniform r C ∧ Lenient M F U C E ∧ C.card ≤ r

end Triples

end Sauer.Exchanges
