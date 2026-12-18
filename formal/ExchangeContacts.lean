import ExchangeShape

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α] [Finite ι]

variable {T U V P Q : Finset α} {M F : Family α} {a b d e x y z w : α}

lemma Bent.interchange (p : Bent T P a x y d) (q : Bent T Q b z w e)
    (ab : a ≠ b) (xz : x ≠ z) (db : d ≠ b) (t : Touch P Q) :
    y = z ∧ w = x ∧ (e = a ∨ d = e) := by
  have bp := p.mem.mpr (Or.inr (Or.inr ⟨q.ha,ab.symm,db.symm⟩))
  have bq := q.miss.1
  have xv := q.mem.mp (t.keep bp bq p.first (fun h => p.hx (h.symm ▸ q.ha)))
  have yv := q.mem.mp (t.keep bp bq p.second (fun h => p.hy (h.symm ▸ q.ha)))
  have wx := (xv.resolve_left xz).resolve_right (fun k => p.hx k.1)
  have yw : y ≠ w := fun f => p.yx (f.trans wx.symm)
  have yz := yv.resolve_right (fun k => (k.elim yw (fun j => p.hy j.1)))
  refine ⟨yz,wx.symm,?_⟩
  by_contra! h
  have ep := p.mem.mpr (Or.inr (Or.inr ⟨q.hd,h.1,h.2.symm⟩))
  exact q.diff (t.unique ep q.miss.2 bp bq)

/-- The only possible clashes between private rows of two owners are
a reciprocal direction inside a tip class and a tied direction across
interchanged tips. -/
theorem Bent.clash (p : Bent T P a x y d) (q : Bent T Q b z w e)
    (h : Owner T U a x) (g : Owner T V b z) (ab : a ≠ b) (xz : x ≠ z)
    (vp : ¬Touch V P) (uq : ¬Touch U Q) (t : Touch P Q) :
    (y = w ∧ d = b ∧ e = a) ∨ (y = z ∧ w = x ∧ d = e) := by
  by_cases db : d = b
  · have yz : y ≠ z := by
      intro r
      subst y
      exact p.cross g vp db
    have ea : e = a := by
      by_contra r
      exact yz (q.interchange p ab.symm xz.symm r t.symm).2.1
    have wx : w ≠ x := by
      intro r
      subst w
      exact q.cross h uq ea
    have xn : x ∉ Q := fun f => (q.mem.mp f).elim xz
      (fun hh => hh.elim wx.symm (fun b => p.hx b.1))
    have yv := q.mem.mp (t.keep p.first xn p.second p.yx)
    exact Or.inl ⟨(yv.resolve_left yz).resolve_right (fun z => p.hy z.1),db,ea⟩
  obtain ⟨h₁,h₂,h₃⟩ := p.interchange q ab xz db t
  refine Or.inr ⟨h₁,h₂,h₃.resolve_left ?_⟩
  subst w
  exact q.cross h uq

end Sauer.Exchanges
