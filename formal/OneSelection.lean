import OneGeometry

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {M F S : Family α} {T U : Finset α} {k : ℕ}

def Single (M F : Family α) (T U : Finset α) :=
  ∃ P, Private M F U P ∧ ¬Touch P T

lemma choose_single (h : Single M F T U) :
    ∃ B : Bool → Finset α, (∀ c, Private M F U (B c) ∧ ¬Touch (B c) T) ∧
        (B false = B true → ¬Two M F T U) := by
  by_cases v : Two M F T U
  · obtain ⟨B,p,n⟩ := two_family v
    exact ⟨B,p,fun k => (n k).elim⟩
  obtain ⟨P,p,q⟩ := h
  exact ⟨fun _ => P,fun _ => ⟨p,q⟩,fun _ => v⟩

/-- Selection on any subcollection of owners, with the original
notion of privacy throughout. -/
theorem simultaneous4 (m : MaximalSize F M) (sz : Uniform k F) (ft : T ∈ F) (nt : T ∉ M)
    (sub : S ⊆ contacts M T)
    (card : S.card ≤ 4)
    (opts : ∀ U ∈ S, Single M F T U)
    (uniq : ∀ U ∈ S, ∀ V ∈ S, ¬Two M F T U → ¬Two M F T V → U = V) :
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
  choose P pr ne using fun i : I => choose_single (opts _ i.2)
  have hit (i) := (pr i false).1.meet m (old i).1 (pr i true).1
  have sep (i j : I) (ij : i ≠ j) (c : Bool) : ¬Touch j.1 (P i c) :=
    fun h => ij (Subtype.ext ((pr i c).1.only _ (old j).1 h).symm)
  choose y d h using fun i c =>
    alternative (own i) (pr i c).1.hit (pr i c).2 (size i)
      ((sz _ (pr i c).1.mem).trans (sz _ (m.1 (old i).1)).symm)
  obtain ⟨b,hb⟩ := geometric4 (U := fun i : I => i.1) own inj_a inj_x h sep
    (by simpa only [I,Fintype.card_coe] using card)
    (fun i j e f => Subtype.ext (uniq i.1 i.2 j.1 j.2 (ne i e) (ne j f))) hit
  exact ⟨fun i => P i (b i), fun i => pr i (b i), hb⟩

end Triples

end Sauer.Exchanges
