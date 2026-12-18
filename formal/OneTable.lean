import OneRule

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {a : ι → α} {w d : ι → Bool → α} {s : Finset ι}
variable {x y z : α} {i j k : ι}

structure Rows (a : ι → α) (w d : ι → Bool → α) (s : Finset ι) : Prop where
  inj : Function.Injective a
  good : ∀ i c, Good (a i) (w i c) (d i c)
  change : ∀ i ∈ s, nextTo (w i false) (d i false) (w i true) (d i true)

def Solution (a : ι → α) (w d : ι → Bool → α) (s : Finset ι) (c : ι → Bool) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ¬swaps (a i) (w i (c i)) (d i (c i)) (a j) (w j (c j)) (d j (c j))

def Miss (x y z : α) (a : ι → α) (w d : ι → Bool → α)
    (s : Finset ι) (c : ι → Bool) : Prop :=
  ∀ i ∈ s, ¬swaps x y z (a i) (w i (c i)) (d i (c i))

omit [DecidableEq α] [DecidableEq ι] in
lemma Rows.sub {s' : Finset ι} (r : Rows a w d s) (h : s' ⊆ s) : Rows a w d s' :=
  ⟨r.inj,r.good,fun _ p => r.change _ (h p)⟩

omit [DecidableEq α] [DecidableEq ι] in
lemma Rows.switch (r : Rows a w d s) (hi : i ∈ s) (b : Bool) :
    nextTo (w i b) (d i b) (w i (!b)) (d i (!b)) := by
  have n := r.change i hi
  cases b
  · exact n
  change nextTo (w i true) (d i true) (w i false) (d i false)
  unfold nextTo at *
  grind

lemma Rows.free (r : Rows a w d s) : ∃ c, Solution a w d s c := by
  classical
  have inj : Function.Injective (fun i : ↥s => a i) :=
    fun _ _ e => Subtype.ext (r.inj e)
  obtain ⟨p,h⟩ := pick (w := fun i : ↥s => w i) (d := fun i => d i)
    inj (fun _ => r.good _) (fun i => (r.change _ i.2).2)
    (fun i => (r.change _ i.2).1)
  let c (i : ι) := if hi : i ∈ s then p ⟨i,hi⟩ else false
  refine ⟨c,?_⟩
  intro i hi j hj
  simpa only [c,dif_pos hi,dif_pos hj,swaps] using h ⟨i,hi⟩ ⟨j,hj⟩

omit [DecidableEq α] in
lemma prepend {c : ι → Bool} (i : ι) (b : Bool) (g : Good (a i) (w i b) (d i b))
    (ok : Solution a w d (s.erase i) c) (diff : Miss (a i) (w i b) (d i b) a w d (s.erase i) c) :
    Solution a w d s (Function.update c i b) := by
  intro j hj k hk
  by_cases ji : j = i
  · subst j
    rw [Function.update_self]
    by_cases ki : k = i
    · subst k
      rw [Function.update_self]
      exact fun q => (q.ne g) rfl
    rw [Function.update_of_ne ki]
    exact diff _ (mem_erase.mpr ⟨ki,hk⟩)
  rw [Function.update_of_ne ji]
  by_cases ki : k = i
  · subst k
    rw [Function.update_self]
    exact fun q => diff _ (mem_erase.mpr ⟨ji,hj⟩) q.symm
  rw [Function.update_of_ne ki]
  exact ok _ (mem_erase.mpr ⟨ji,hj⟩) _ (mem_erase.mpr ⟨ki,hk⟩)

end Triples

end Sauer.Exchanges
