import OrBook

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {M F S C : Family α} {T U V P Q : Finset α} {k r : ℕ}
variable {a b c d e f x y z : α} {A B H : Finset α}

def Square (U V : Finset α) (b c e f : α) : Prop :=
  ∀ i, i ∈ V ↔ i = e ∨ i = f ∨ i ∈ U ∧ i ≠ b ∧ i ≠ c

def Offender (M F : Family α) (U : Finset α) (d b e f : α) :=
  ∃ V ∈ M, ∃ c ∈ U.erase d, b ≠ c ∧ Square U V b c e f ∧ Leaf M F V d b

lemma Offender.symm (h : Offender M F U d b e f) : Offender M F U d b f e := by
  obtain ⟨V,hv,c,hc,bc,g,p⟩ := h
  exact ⟨V,hv,c,hc,bc,fun i => (g i).trans (by tauto),p⟩

lemma crossing (p : Leaf M F U d e) (q : Leaf M F U d f) (ef : e ≠ f)
    (o : Owner U T b e) (db : d ≠ b) :
    Owner T (insert e (U.erase d)) d b ∧ Bent T (insert f (U.erase d)) e b f d := by
  have dt := o.mem.mpr (Or.inr ⟨db,p.old⟩)
  have := p.old
  have := q.add
  have := p.add
  have := o.hole
  have de : d ≠ e := by grind
  have ft : f ∉ T := fun h => (o.mem.mp h).elim ef.symm (fun g => q.add g.2)
  refine ⟨⟨dt,o.not_hole,?_⟩,o.fresh,dt,de,o.not_hole,ft,by grind,?_⟩
  · ext i
    simp only [mem_insert,mem_erase,o.mem]
    grind
  intro i
  simp only [mem_insert,mem_erase,o.mem]
  grind

lemma blocked (m : MaximalSize F M) (sz : Uniform k F) (hu : U ∈ M)
    (ht : T ∈ F) (nt : T ∉ M)
    (p : Leaf M F U d e) (q : Leaf M F U d f) (ef : e ≠ f)
    (o : Owner U T b e) (db : d ≠ b)
    (bad : ¬Isolated M F T U) : Offender M F U d b e f := by
  obtain ⟨u,h⟩ := crossing p q ef o db
  have nn : ¬(∀ V ∈ contacts M T, U ≠ V → ∀ Q, Private M F V Q →
      ¬Touch Q T → ¬Touch (insert f (U.erase d)) Q) :=
    fun z => bad ⟨_,q.pr,h.away,z⟩
  push Not at nn
  obtain ⟨V,hv,ne,Q,r,far,cl⟩ := nn
  obtain ⟨vm,vt⟩ := in_contact.mp hv
  have size := (sz _ (m.1 vm)).trans (sz _ ht).symm
  obtain ⟨c,x,g⟩ := owner_coords size vt (fun z => nt (z ▸ vm))
  have ec : e ≠ c := by
    rintro rfl
    exact ne (m.2.1 U hu V vm ((back o).hole_inj g))
  have bx : b ≠ x := by
    rintro rfl
    exact ne (m.2.1 U hu V vm ((back o).new_inj g))
  obtain ⟨w,a,j⟩ := alternative g r.hit far size ((sz _ r.mem).trans (sz _ (m.1 vm)).symm)
  rcases h.clash j (back o) g ec bx (fun z => ne (q.pr.only V vm z).symm)
      (fun z => ne (r.only U hu z)) cl with ⟨_,eq,_⟩|⟨fx,wb,da⟩
  · subst c
    exact (ne (p.pr.only V vm (g.hole_inj u)).symm).elim
  subst x w a
  obtain ⟨cb,cu⟩ := (o.mem.mp g.hole).resolve_left ec.symm
  have cd := j.diff.symm
  have same : Q = insert b (V.erase d) := by
    have := g.new
    have := j.hd
    ext i
    simp only [j.mem,mem_insert,mem_erase,g.mem]
    grind
  have sq : Square U V b c e f := by
    intro i
    simp only [g.mem,o.mem]
    grind
  refine ⟨V,vm,c,mem_erase.mpr ⟨cd,cu⟩,cb.symm,sq,⟨g.mem.mpr (.inr ⟨cd.symm,j.hd⟩),
    ?_,same ▸ r⟩⟩
  exact fun z => (g.mem.mp z).elim bx (fun f' => o.not_hole f'.2)

end Triples

end Sauer.Exchanges
