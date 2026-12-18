import OrOffender

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {M F S C : Family α} {T U V P Q : Finset α} {k r : ℕ}
variable {a b c d e f x y z : α} {A B H : Finset α}

lemma danger (m : MaximalSize F M) (sz : Uniform (r+1) F) (hu : U ∈ M)
    (le : 2 ≤ r) (fail : ¬Affordable M F U r)
    (p : Leaf M F U d e) (q : Leaf M F U d f) (ef : e ≠ f)
    (hb : b ∈ U.erase d) : Offender M F U d b e f := by
  by_contra safe
  obtain ⟨nb,bu⟩ := mem_erase.mp hb
  obtain ⟨k,s,v⟩ := keep_size (sz _ (m.1 hu)) (singleton_subset_iff.mpr bu) (by simp;omega)
  rw [card_singleton] at v
  apply fail
  refine ⟨_,k,⟨s,?_⟩,by omega⟩
  intro T ht nt hit un
  obtain ⟨a,z,o⟩ := outside m sz hu ht nt hit
  have ab := mem_singleton.mp (lost o un)
  subst a
  by_cases ez : e = z
  · subst z
    exact .inr (by by_contra n;exact safe (blocked m sz hu ht nt p q ef o nb.symm n))
  by_cases fz : f = z
  · subst z
    exact .inr (by by_contra n;exact safe (blocked m sz hu ht nt q p ef.symm o nb.symm n).symm)
  exact .inl (pair_clear p q ef o nb.symm ez fz)

lemma Square.close {W : Finset α} (g : Square U V b c e f)
    (h : Square U W c x e f) : Touch V W := by
  have l : V \ W ⊆ {x} := by
    intro i hi
    simp only [mem_sdiff,g i,h i] at hi
    simp only [mem_singleton]
    grind
  have s : W \ V ⊆ {b} := by
    intro i hi
    simp only [mem_sdiff,g i,h i] at hi
    simp only [mem_singleton]
    grind
  exact ⟨(card_le_card l).trans (by simp),(card_le_card s).trans (by simp)⟩

structure Help (M F : Family α) (U V : Finset α) (d b c e f : α) : Prop where
  left : Leaf M F U d e
  right : Leaf M F U d f
  ef : e ≠ f
  bu : b ∈ U.erase d
  cu : c ∈ U.erase d
  bc : b ≠ c
  sq : Square U V b c e f
  first : Leaf M F V d b
  second : Leaf M F V d c

def Link (M F : Family α) (U V : Finset α) : Prop :=
  ∃ d b c e f, Help M F U V d b c e f

lemma link_exists (m : MaximalSize F M) (sz : Uniform (r+1) F) (hu : U ∈ M)
    (le : 2 ≤ r) (fail : ¬Affordable M F U r) (many : Many M F U) :
    ∃ V ∈ M, Link M F U V := by
  have low : (marks M F U).card ≤ 1 := Nat.le_of_not_gt (fun z => fail (multi m sz hu le z))
  obtain ⟨d,e,f,p,q,ef⟩ := leaves m sz hu low many
  have pos : 0 < (U.erase d).card := by rw [card_erase_of_mem p.old,sz _ (m.1 hu)];omega
  obtain ⟨b,hb⟩ := card_pos.mp pos
  obtain ⟨V,hv,c,hc,bc,g,fst⟩ := danger m sz hu le fail p q ef hb
  obtain ⟨W,hw,x,_,_,h,snd⟩ := danger m sz hu le fail p q ef hc
  have eq := m.2.1 V hv W hw (g.close h)
  subst W
  exact ⟨V,hv,d,b,c,e,f,p,q,ef,hb,hc,bc,g,fst,snd⟩

lemma Link.distinct (g : Link M F U V) : U ≠ V := by
  obtain ⟨d,b,c,e,f,h⟩ := g
  exact fun eq => h.first.add (eq ▸ (mem_erase.mp h.bu).2)

end Triples

end Sauer.Exchanges
