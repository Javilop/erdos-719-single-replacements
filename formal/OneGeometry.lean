import OneLone

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {x a : ι → α} {U : ι → Finset α} {T : Finset α} {P : ι → Bool → Finset α}
variable {y d : ι → Bool → α}

/-- A single short row among at most four, with actual private sets. -/
theorem geometric4 [Fintype ι] (co : ∀ i, Owner T (U i) (a i) (x i))
    (inj : Function.Injective a) (fresh : Function.Injective x)
    (sh : ∀ i b, Bent T (P i b) (a i) (x i) (y i b) (d i b))
    (sep : ∀ i j, i ≠ j → ∀ b, ¬Touch (U j) (P i b))
    (num : Fintype.card ι ≤ 4)
    (uniq : ∀ i j, P i false = P i true → P j false = P j true → i = j)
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
  have same (i) (eq : w i false = w i true ∧ d i false = d i true) :
      P i false = P i true := by
    by_contra v
    exact (code_diff (sh i false) (sh i true) v).elim
      (fun z => z (original old inj (sh i false).hy (sh i true).hy eq.1))
      (fun z => z eq.2)
  have agree (i) : w i false = w i true ∨ d i false = d i true :=
    (code_one (sh i false) (sh i true) (hit i)).imp (congrArg (rename x a)) id
  obtain ⟨b,hb⟩ := one_short inj good agree num
    (fun i j e f => uniq i j (same i e) (same j f))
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
