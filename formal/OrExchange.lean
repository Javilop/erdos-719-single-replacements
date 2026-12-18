import OrBent
import ExchangeAdd

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {M F S : Family α} {T U : Finset α} {k : ℕ}

def Two (M F : Family α) (T U : Finset α) : Prop :=
  ∃ P Q, Private M F U P ∧ ¬Touch P T ∧ Private M F U Q ∧ ¬Touch Q T ∧ P ≠ Q

theorem two_family (p : Two M F T U) :
    ∃ B : Bool → Finset α, (∀ c, Private M F U (B c) ∧ ¬Touch (B c) T) ∧ B false ≠ B true := by
  obtain ⟨P,Q,u,v,r,s,ne⟩ := p
  refine ⟨fun c => if c then Q else P,?_,ne⟩
  rintro (_|_)
  · exact ⟨u,v⟩
  exact ⟨r,s⟩

/-- Selection on any subcollection of owners, with the original
notion of privacy throughout. -/
theorem simultaneous (m : MaximalSize F M) (sz : Uniform k F) (ft : T ∈ F) (nt : T ∉ M)
    (sub : S ⊆ contacts M T)
    (opts : ∀ U ∈ S, Two M F T U) :
    ∃ P : ↥S → Finset α, (∀ i, Private M F i.1 (P i) ∧ ¬Touch (P i) T) ∧
      ∀ i j, i ≠ j → ¬ Touch (P i) (P j) := by
  classical
  let I := ↥S
  have old (i : I) := in_contact.mp (sub i.2)
  have size (i : I) := (sz _ (m.1 (old i).1)).trans (sz _ ft).symm
  have oc (i : I) := owner_coords (size i)
    (old i).2 (show i.1 ≠ T from fun e => nt (e ▸ (old i).1))
  choose a x own using oc
  have inj_a : Function.Injective a := by
    intro i j e
    have g : Owner T j.1 (a i) (x j) := by rw [e];exact own j
    exact Subtype.ext (m.2.1 _ (old i).1 _ (old j).1 ((own i).hole_inj g))
  have inj_x : Function.Injective x := by
    intro i j e
    have g : Owner T j.1 (a j) (x i) := by rw [e];exact own j
    exact Subtype.ext (m.2.1 _ (old i).1 _ (old j).1 ((own i).new_inj g))
  choose P pr ne using fun i : I => two_family (opts _ i.2)
  have hit (i) := (pr i false).1.meet m (old i).1 (pr i true).1
  have sep (i j : I) (ij : i ≠ j) (c : Bool) : ¬Touch j.1 (P i c) :=
    fun h => ij (Subtype.ext ((pr i c).1.only _ (old j).1 h).symm)
  choose y d h using fun i c =>
    alternative (own i) (pr i c).1.hit (pr i c).2 (size i)
      ((sz _ (pr i c).1.mem).trans (sz _ (m.1 (old i).1)).symm)
  obtain ⟨b,hb⟩ := geometric (U := fun i : I => i.1) own inj_a inj_x h sep ne hit
  exact ⟨fun i => P i (b i), fun i => pr i (b i), hb⟩

/-- Two private replacements in every rank, Lemma 2. -/
theorem exchange (m : MaximalSize F M) (sz : Uniform k F) (ft : T ∈ F) (nt : T ∉ M)
    (opts : ∀ U ∈ contacts M T, Two M F T U) : False := by
  obtain ⟨P,pr,sep⟩ := simultaneous m sz ft nt Subset.rfl opts
  exact replace_contacts m ft P (fun i => (pr i).1) (fun i => (pr i).2) sep

end Triples

end Sauer.Exchanges
