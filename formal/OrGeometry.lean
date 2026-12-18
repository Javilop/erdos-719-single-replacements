import OrCode

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {x a : ι → α} {U : ι → Finset α} {T : Finset α} {P : ι → Bool → Finset α}
variable {y d : ι → Bool → α}

/-- Two touching substitutes avoiding the target at each owner
allow a simultaneous choice avoiding every inter-owner contact. -/
theorem geometric [Fintype ι] (co : ∀ i, Owner T (U i) (a i) (x i))
    (inj : Function.Injective a) (fresh : Function.Injective x)
    (sh : ∀ i b, Bent T (P i b) (a i) (x i) (y i b) (d i b))
    (sep : ∀ i j, i ≠ j → ∀ b, ¬Touch (U j) (P i b))
    (ne : ∀ i, P i false ≠ P i true)
    (hit : ∀ i, Touch (P i false) (P i true)) :
    ∃ b : ι → Bool, ∀ i j, i ≠ j → ¬ Touch (P i (b i)) (P j (b j)) := by
  classical
  let w (i) (b) := rename x a (y i b)
  have old (i) := (co i).hole
  have good (i c) : Good (a i) (w i c) (d i c) := by
    have xi : w i c ≠ a i := by
      intro eq
      have f : rename x a (y i c) = rename x a (x i) :=
        eq.trans (renamed fresh a i).symm
      exact (sh i c).yx (original old inj (sh i c).hy (co i).new f)
    refine ⟨xi.symm,?_,(sh i c).diff.symm⟩
    intro e
    obtain ⟨j,hj,hole⟩ := restore (sh i c).hy (sh i c).hd e
    have ji : i ≠ j := by
      intro he
      exact (sh i c).yx (hj.symm.trans (congrArg x he.symm))
    have gj : Owner T (U j) (a j) (y i c) := hj ▸ co j
    exact (sh i c).cross gj (sep i j ji c) hole.symm
  have distinct (i) : w i false ≠ w i true ∨ d i false ≠ d i true :=
    (code_diff (sh i false) (sh i true) (ne i)).imp
      (fun e h => e (original old inj (sh i false).hy (sh i true).hy h)) id
  have agree (i) : w i false = w i true ∨ d i false = d i true :=
    (code_one (sh i false) (sh i true) (hit i)).imp (congrArg (rename x a)) id
  obtain ⟨b,hb⟩ := pick inj good distinct agree
  refine ⟨b,?_⟩
  intro i j ij clash
  apply hb i j
  rcases (sh i (b i)).clash (sh j (b j)) (co i) (co j) (inj.ne ij) (fresh.ne ij)
    (sep i j ij _) (sep j i ij.symm _) clash with ⟨e,g,h⟩|⟨e,g,h⟩
  · exact Or.inl ⟨congrArg (rename x a) e,g,h⟩
  exact Or.inr ⟨(congrArg (rename x a) e).trans (renamed fresh a _),
    (congrArg (rename x a) g).trans (renamed fresh a _),h⟩

end Triples

end Sauer.Exchanges
