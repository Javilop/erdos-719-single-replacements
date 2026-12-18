import OrPick
import ExchangeContacts

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {x a : ι → α} {T : Finset α} {y z : α}

open scoped Classical in
def rename (x a : ι → α) (y : α) : α :=
  if h : ∃ j, x j = y then a h.choose else y

omit [DecidableEq α] [DecidableEq ι] in
lemma renamed (hx : Function.Injective x) (a : ι → α) (i : ι) :
    rename x a (x i) = a i := by
  classical
  have h : ∃ j, x j = x i := ⟨i,rfl⟩
  rw [rename, dif_pos h]
  exact congrArg a (hx h.choose_spec)

omit [DecidableEq α] [DecidableEq ι] in
lemma original (ha : ∀ i, a i ∈ T) (inj : Function.Injective a)
    (hy : y ∉ T) (hz : z ∉ T)
    (eq : rename x a y = rename x a z) : y = z := by
  unfold rename at eq
  split at eq <;> split at eq
  · next h g => exact h.choose_spec.symm.trans ((congrArg x (inj eq)).trans g.choose_spec)
  · exact (hz (eq ▸ ha _)).elim
  · exact (hy (eq.symm ▸ ha _)).elim
  exact eq

omit [DecidableEq α] [DecidableEq ι] in
lemma restore (hy : y ∉ T) (hz : z ∈ T)
    (eq : rename x a y = z) : ∃ i, x i = y ∧ a i = z := by
  unfold rename at eq
  split at eq
  · next h => exact ⟨_,h.choose_spec,eq⟩
  · exact (hy (eq.symm ▸ hz)).elim

variable {U P Q : Finset α} {i j b f u v w e : α}

omit [DecidableEq α] in
lemma code_diff (p : Bent T P i u y b) (q : Bent T Q i u z f)
    (ne : P ≠ Q) : y ≠ z ∨ b ≠ f := by
  by_contra! h
  apply ne
  ext l
  rw [p.mem,q.mem,h.1,h.2]

lemma code_one (p : Bent T P i u y b) (q : Bent T Q i u z f)
    (hit : Touch P Q) : y = z ∨ b = f := by
  by_contra! h
  have nq : y ∉ Q := fun v => (q.mem.mp v).elim p.yx (fun a =>
    a.elim h.1 (fun e => p.hy e.1))
  have fp := p.mem.mpr (Or.inr (Or.inr ⟨q.hd,q.diff,h.2.symm⟩))
  exact p.hy ((hit.unique p.second nq fp q.miss.2).symm ▸ q.hd)

end Triples

end Sauer.Exchanges
