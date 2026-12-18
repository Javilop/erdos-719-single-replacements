import OneTable

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {a : ι → α} {w d : ι → Bool → α} {s : Finset ι}
variable {x y z : α} {i j k : ι}
variable {b c : Bool}

omit [DecidableEq α] [DecidableEq ι] in
lemma Rows.fourth (r : Rows a w d s) (g : Good x y z) (ix : ∀ i ∈ s, a i ≠ x)
    (hi : i ∈ s) (hj : j ∈ s) (ij : i ≠ j)
    (p : swaps x y z (a i) (w i b) (d i b)) (q : swaps x y z (a j) (w j c) (d j c))
    (hk : k ∈ s) (ki : k ≠ i) (kj : k ≠ j) :
    ∃ t, ¬swaps (a i) (w i (!b)) (d i (!b)) (a k) (w k t) (d k t) ∧
         ¬swaps (a j) (w j (!c)) (d j (!c)) (a k) (w k t) (d k t) := by
  by_cases bad : ∃ t, swaps (a i) (w i (!b)) (d i (!b)) (a k) (w k t) (d k t)
  · obtain ⟨t,h⟩ := bad
    exact ⟨!t,h.unique (r.good _ _) (r.switch hk t),
      p.four q (r.inj.ne ij) g (r.good _ _) (r.good _ _)
        (r.switch hi b) (r.switch hj c) (ix k hk) (r.inj.ne ki) (r.inj.ne kj)
        h (r.switch hk t)⟩
  push Not at bad
  by_cases h : swaps (a j) (w j (!c)) (d j (!c)) (a k) (w k false) (d k false)
  · exact ⟨!false,bad _,h.unique (r.good _ _) (r.switch hk false)⟩
  exact ⟨false,bad _,h⟩

omit [DecidableEq α] in
lemma Rows.fork (r : Rows a w d s) (g : Good x y z) (ix : ∀ i ∈ s, a i ≠ x)
    (hi : i ∈ s) (hj : j ∈ s) (ij : i ≠ j)
    (p : swaps x y z (a i) (w i b) (d i b)) (q : swaps x y z (a j) (w j c) (d j c))
    (small : s.card ≤ 3) : ∃ f, Solution a w d s f ∧ Miss x y z a w d s f := by
  classical
  let t := (s.erase i).erase j
  have n : t.card ≤ 1 := by
    have := card_erase_of_mem (show j ∈ s.erase i from mem_erase.mpr ⟨ij.symm,hj⟩)
    have := card_erase_of_mem hi
    unfold t
    omega
  have opt (k) (hk : k ∈ t) :=
    r.fourth g ix hi hj ij p q (mem_of_mem_erase (mem_of_mem_erase hk))
      (mem_erase.mp (mem_of_mem_erase hk)).1 (mem_erase.mp hk).1
  choose! f fi fj using opt
  have sol : Solution a w d t f := by
    intro k hk l hl
    have e := card_le_one.mp n k hk l hl
    subst l
    exact fun h => (h.ne (r.good _ _)) rfl
  have m1 : Miss (a j) (w j (!c)) (d j (!c)) a w d t f := fj
  have ok1 := prepend (s := s.erase i) j (!c) (r.good _ _) sol m1
  have m2 : Miss (a i) (w i (!b)) (d i (!b)) a w d (s.erase i)
      (Function.update f j (!c)) := by
    intro k hk
    by_cases h : k = j
    · subst k
      rw [Function.update_self]
      exact p.forced q (r.inj.ne ij) g (r.good _ _) (r.good _ _) (r.switch hi b) (r.switch hj c)
    rw [Function.update_of_ne h]
    exact fi _ (mem_erase.mpr ⟨h,hk⟩)
  refine ⟨_,prepend i (!b) (r.good _ _) ok1 m2,?_⟩
  intro k hk
  by_cases ki : k = i
  · subst k
    rw [Function.update_self]
    exact p.unique g (r.switch hi b)
  rw [Function.update_of_ne ki]
  by_cases kj : k = j
  · subst k
    rw [Function.update_self]
    exact q.unique g (r.switch hj c)
  exact p.third q (r.inj.ne ij) (r.inj.ne ki) (r.inj.ne kj)

end Triples

end Sauer.Exchanges
