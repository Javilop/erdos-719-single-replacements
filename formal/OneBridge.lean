import OneTheorem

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

def SingleTest (M F : Family α) : Prop :=
  ∃ D, Selected M F (poor M F) D ∧
   (∀ T ∈ F, T ∉ M → ∀ U ∈ poor M F, Exposed M F D U T →
       ∀ V ∈ poor M F, Exposed M F D V T → U = V) ∧
   (∀ T ∈ F, T ∉ M → ∀ U ∈ poor M F, Exposed M F D U T → (live M F T).card ≤ 4)

theorem all_selected (m : MaximalSize F M) (sz : Uniform (r+1) F)
    (le : 2 ≤ r) (test : SingleTest M F) : Desired F M r := by
  obtain ⟨D,s,u,v⟩ := test
  obtain ⟨C,c,h,t⟩ := single_replacements m sz le s u v
  exact ⟨C,c,h,by omega⟩

/-- Decomposition consequence of Theorem 6 under its full-selection
hypothesis. This does not claim that every hypergraph satisfies SingleTest. -/
theorem erdos_719_single :
    ∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    (∃ M, MaximalSize (simplices H r) M ∧ SingleTest M (simplices H r)) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r le n H ok h
  obtain ⟨M,m,g⟩ := ok
  have sz : Uniform (r+1) (simplices H r) := fun _ h' => (simplex.mp h').1
  obtain ⟨C,c,hit,cost⟩ := all_selected m sz le g
  obtain ⟨D,d,x⟩ := partition_of_packing h m.1 m.2.1
  exact ⟨D,d,by have := after_cover h c hit;omega⟩

end Triples

end Sauer.Exchanges
