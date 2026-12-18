import OrIsolated

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {M F S C : Family α} {T U V P Q : Finset α} {k r : ℕ}
variable {a b c d e f x y z : α} {A B H : Finset α}

def Many (M F : Family α) (U : Finset α) :=
  ∃ P Q, Private M F U P ∧ Private M F U Q ∧ P ≠ Q

def Affordable (M F : Family α) (U : Finset α) (r : ℕ) :=
  ∃ C : Family α, Uniform r C ∧ Local M F U C ∧ C.card ≤ r

lemma through (o : Owner U T d y) (a : d ∈ A) :
    Pays (A.image U.erase) T :=
  ⟨_,mem_image.mpr ⟨d,a,rfl⟩,by rw [o.eq];exact subset_insert _ _⟩

lemma keep_size (sz : U.card = r+1) (sub : A ⊆ U) (le : A.card ≤ r) :
    Uniform r (kept U A) ∧ Pays (kept U A) U ∧ (kept U A).card + A.card ≤ r+1 := by
  have n := card_sdiff_of_subset sub
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (U \ A).card by omega)
  refine ⟨?_,⟨_,mem_image.mpr ⟨d,hd,rfl⟩,erase_subset _ _⟩,?_⟩
  · intro X h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    rw [card_erase_of_mem (mem_sdiff.mp ha).1,sz,Nat.add_sub_cancel]
  have z : (kept U A).card ≤ (U \ A).card := card_image_le
  omega

lemma lost (o : Owner U T d y) (n : ¬Pays (kept U A) T) : d ∈ A := by
  by_contra h
  exact n (through o (mem_sdiff.mpr ⟨o.hole,h⟩))

lemma outside (m : MaximalSize F M) (sz : Uniform k F) (hu : U ∈ M)
    (ht : T ∈ F) (nt : T ∉ M) (h : Touch U T) : ∃ d y, Owner U T d y :=
  owner_coords ((sz _ ht).trans (sz _ (m.1 hu)).symm) h.symm (fun e => nt (e.symm ▸ hu))

lemma full (m : MaximalSize F M) (sz : Uniform (r+1) F) (hu : U ∈ M) :
    Uniform r (kept U ∅) ∧ Local M F U (kept U ∅) ∧ (kept U ∅).card ≤ r+1 := by
  obtain ⟨p,q,z⟩ := keep_size (sz _ (m.1 hu)) (empty_subset U) (by simp)
  refine ⟨p,⟨q,?_⟩,by simpa using z⟩
  intro T ht nt h n
  obtain ⟨_,_,o⟩ := outside m sz hu ht nt h
  exact False.elim (notMem_empty _ (lost o n))

lemma apart (p : Owner U P a x) (t : Owner U T b y) (ne : a ≠ b) (dif : x ≠ y) :
    ¬Touch P T := by
  intro h
  have xt : x ∉ T := fun hx => (t.mem.mp hx).elim dif (fun z => p.new z.2)
  exact p.new ((h.unique p.fresh xt (p.mem.mpr (.inr ⟨ne.symm,t.hole⟩)) t.not_hole).symm ▸ t.hole)

lemma unlike (p : Owner U P a x) (q : Owner U Q b y) (ne : a ≠ b) : P ≠ Q :=
  fun h => p.not_hole (h.symm ▸ (q.mem.mpr (.inr ⟨ne,p.hole⟩)))

lemma other_tip (p : Owner U P a x) (q : Owner U Q b y) (ne : x ≠ y) : P ≠ Q := by
  intro h
  exact (q.mem.mp (show x ∈ Q from h ▸ p.fresh)).elim ne (fun f => p.new f.2)

end Triples

end Sauer.Exchanges
