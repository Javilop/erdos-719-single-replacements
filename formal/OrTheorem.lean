import OrTotal
import OrEven
import Decomposition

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

/-- Theorem 1 of Two private replacements in every rank, including
the additive allowance when some rows lack two private members.
Here r is the size of a face (the paper's k minus one). -/
theorem two_replacements (m : MaximalSize F M) (sz : Uniform (r+1) F) (le : 2 ≤ r) :
    ∃ C : Family α, Uniform r C ∧ Covers F C ∧ C.card ≤ r * M.card + (poor M F).card := by
  obtain ⟨g,j⟩ := policy_exists m sz le
  obtain ⟨C,c,h,s⟩ := Policy.estimate m sz le j
  have := payer_count M g
  exact ⟨C,c,h,by omega⟩

theorem no_poor (m : MaximalSize F M) (sz : Uniform (r+1) F)
    (le : 2 ≤ r) (many : ∀ U ∈ M, Many M F U) : Desired F M r := by
  have eq : poor M F = ∅ := by
    apply eq_empty_of_forall_notMem
    intro U hu
    exact (mem_poor.mp hu).2 (many _ (mem_poor.mp hu).1)
  obtain ⟨C,c,h,s⟩ := two_replacements m sz le
  exact ⟨C,c,h,by simpa [eq] using s⟩

def WithinBudget (M F : Family α) (r : ℕ) :=
  ∃ g, Policy M F r g ∧ (donors M g).card + (poor M F).card ≤
    (∑ U ∈ M, bonus M F U r) + (r-1) * (spare M F (donors M g)).card + (savers M g).card

theorem compensated (m : MaximalSize F M) (sz : Uniform (r+1) F)
    (le : 2 ≤ r) (budget : WithinBudget M F r) : Desired F M r := by
  obtain ⟨g,j,b⟩ := budget
  obtain ⟨C,c,h,s⟩ := Policy.estimate m sz le j
  exact ⟨C,c,h,by omega⟩

/-- Section 8. This requires a maximum packing with the indicated
replacement or cost condition. It is not the unrestricted conjecture. -/
theorem erdos_719_replacements :
    ∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    (∃ M, MaximalSize (simplices H r) M ∧
       ((∀ U ∈ M, Many M (simplices H r) U) ∨ WithinBudget M (simplices H r) r)) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r le n H ok h
  obtain ⟨M,m,g⟩ := ok
  have sz : Uniform (r+1) (simplices H r) := fun _ h' => (simplex.mp h').1
  obtain ⟨C,c,hit,cost⟩ := g.elim (no_poor m sz le) (compensated m sz le)
  obtain ⟨D,d,x⟩ := partition_of_packing h m.1 m.2.1
  exact ⟨D,d,by have := after_cover h c hit;omega⟩

end Triples

end Sauer.Exchanges
