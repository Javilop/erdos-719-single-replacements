import OnePair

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

def Exposed (M F : Family α) (D : Finset α → Finset α) (U T : Finset α) : Prop :=
  Touch U T ∧ HitsGap (D U) T ∧ Single M F T U

def Selected (M F S : Family α) (D : Finset α → Finset α) : Prop :=
    S ⊆ poor M F ∧ ∀ U ∈ S, ∃ d e, Leaf M F U d e ∧ D U ⊆ U.erase d ∧ (D U).card = 2

/-- Theorem 6. The chosen rows have exactly one private replacement:
membership in poor gives at most one, and Leaf exhibits one. -/
theorem single_replacements (m : MaximalSize F M) (sz : Uniform (r+1) F)
    (le : 2 ≤ r) (pick : Selected M F S D)
    (unique : ∀ T ∈ F, T ∉ M → ∀ U ∈ S, Exposed M F D U T →
       ∀ V ∈ S, Exposed M F D V T → U = V)
    (small : ∀ T ∈ F, T ∉ M → ∀ U ∈ S, Exposed M F D U T → (live M F T).card ≤ 4) :
    ∃ C : Family α, Uniform r C ∧ Covers F C ∧ C.card + S.card ≤ r * M.card + (poor M F).card := by
  apply discounted (E := Exposed M F D) m sz le pick.1
  · intro U u
    obtain ⟨d,e,p,s,n⟩ := pick.2 U u
    exact save_pair m sz (mem_poor.mp (pick.1 u)).1 le p s n
  intro T ft nt U u h _
  exact ⟨small T ft nt U u h,fun V v i _ => unique T ft nt U u h V v i⟩

theorem single_four (m : MaximalSize F M) (sz : Uniform 4 F)
    (pick : Selected M F S D)
    (unique : ∀ T ∈ F, T ∉ M → ∀ U ∈ S, Exposed M F D U T →
       ∀ V ∈ S, Exposed M F D V T → U = V) :
    ∃ C : Family α, Uniform 3 C ∧ Covers F C ∧ C.card + S.card ≤ 3 * M.card + (poor M F).card :=
  single_replacements (r := 3) m sz (by decide) pick unique
    (fun _ ft nt _ _ _ => live_card m sz ft nt)

theorem fully_selected_four (m : MaximalSize F M) (sz : Uniform 4 F)
    (pick : Selected M F (poor M F) D)
    (unique : ∀ T ∈ F, T ∉ M → ∀ U ∈ poor M F, Exposed M F D U T →
       ∀ V ∈ poor M F, Exposed M F D V T → U = V) : Desired F M 3 := by
  obtain ⟨C,c,h,s⟩ := single_four m sz pick unique
  exact ⟨C,c,h,by omega⟩

end Triples

end Sauer.Exchanges
