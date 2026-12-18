import OrRelay

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {M F S C : Family α} {T U V P Q : Finset α} {k r : ℕ}
variable {a b c d e f x y z : α} {A B H : Finset α}

lemma Link.local_of_retained (m : MaximalSize F M) (sz : Uniform (r+1) F)
    (hu : U ∈ M) (le : 2 ≤ r) (g : Link M F U V)
    (pay : kept U (U \ V) ⊆ C) (extra : ∀ i ∈ V \ U, V.erase i ∈ C) :
    Local M F U C := by
  obtain ⟨_,u,_⟩ := keep_size (sz _ (m.1 hu)) (sdiff_subset : U \ V ⊆ U) (by rw [g.cut];exact le)
  obtain ⟨d,b,c,e,f,h⟩ := g
  refine ⟨u.mono pay,?_⟩
  intro T ht nt hit un
  obtain ⟨a,z,o⟩ := outside m sz hu ht nt hit
  have v := lost (A := U \ V) o (fun p => un (p.mono pay))
  rw [h.cut,mem_insert,mem_singleton] at v
  have da : d ≠ a := by
    have := (mem_erase.mp h.bu).1
    have := (mem_erase.mp h.cu).1
    grind
  have ez : e ≠ z := by
    rintro rfl
    apply un
    refine ⟨V.erase f,extra _ (by rw [h.gain];simp),?_⟩
    intro i hi
    simp only [mem_erase,h.sq i] at hi
    rw [o.mem]
    grind
  have fz : f ≠ z := by
    rintro rfl
    apply un
    refine ⟨V.erase e,extra _ (by rw [h.gain];simp),?_⟩
    intro i hi
    simp only [mem_erase,h.sq i] at hi
    rw [o.mem]
    grind
  exact Or.inl (pair_clear h.left h.right h.ef o da ez fz)

variable {g : Finset α → Finset α}

def savers (M : Family α) (g : Finset α → Finset α) :=
  M.filter (fun U => g U ≠ U ∧ (g (g U) ≠ U ∨ win U (g U) = true))

def donors (M : Family α) (g : Finset α → Finset α) :=
  ((savers M g).image g) \ savers M g

lemma payer_count (M : Family α) (g : Finset α → Finset α) :
    (donors M g).card ≤ (savers M g).card :=
  (card_le_card sdiff_subset).trans card_image_le

lemma no_return (hu : U ∈ savers M g) (hv : g U ∈ savers M g) : g (g U) ≠ U := by
  obtain ⟨_,ne,u⟩ := mem_filter.mp hu
  obtain ⟨_,_,v⟩ := mem_filter.mp hv
  intro eq
  have x := u.resolve_left (not_not.mpr eq)
  rw [eq] at v
  have t := v.resolve_left (by simp)
  have f := flip ne
  simp [x,t] at f

lemma charged (closed : ∀ U ∈ M, g U ∈ M)
    (hu : U ∈ M) (h : U ∉ savers M g) (ne : g U ≠ U) : U ∈ donors M g := by
  have n : ¬(g (g U) ≠ U ∨ win U (g U) = true) :=
    fun p => h (mem_filter.mpr ⟨hu,ne,p⟩)
  have eq : g (g U) = U := by by_contra v;exact n (.inl v)
  have f : win U (g U) ≠ true := fun v => n (.inr v)
  have s : g U ∈ savers M g :=
    mem_filter.mpr ⟨closed U hu,by rw [eq];exact ne.symm,
      .inr (by rw [eq,flip ne.symm];simp_all)⟩
  exact mem_sdiff.mpr ⟨mem_image.mpr ⟨g U,s,eq⟩,h⟩

end Triples

end Sauer.Exchanges
