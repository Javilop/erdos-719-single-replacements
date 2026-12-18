import OrTheorem

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {x y z a b c e f h j p q t u v w i l n o m : α}

def swaps (x y z a b c : α) : Prop :=
  (y = b ∧ z = a ∧ c = x) ∨ (y = a ∧ b = x ∧ z = c)

def nextTo (y z b c : α) : Prop :=
  (y = b ∨ z = c) ∧ (y ≠ b ∨ z ≠ c)

omit [DecidableEq α] in
lemma swaps.symm (r : swaps x y z a b c) : swaps a b c x y z := by
  unfold swaps at *
  grind

omit [DecidableEq α] in
lemma swaps.ne (r : swaps x y z a b c) (g : Good x y z) : x ≠ a := by
  unfold Good swaps at *
  grind

omit [DecidableEq α] in
lemma swaps.unique (r : swaps x y z a b c) (g : Good x y z) (s : nextTo b c p q) :
    ¬ swaps x y z a p q := by
  unfold nextTo Good swaps at *
  grind

omit [DecidableEq α] in
lemma swaps.third (r : swaps x y z a b c) (s : swaps x y z e f h)
    (ae : a ≠ e) (j0 : i ≠ a) (j1 : i ≠ e) : ¬swaps x y z i p q := by
  unfold swaps at *
  grind

/- Two forced substitutions cannot collide after each loses an
option at a common fixed choice. -/
omit [DecidableEq α] in
lemma swaps.forced (r : swaps x y z a b c) (s : swaps x y z e f h)
    (ae : a ≠ e) (g : Good x y z) (ga : Good a p q) (ge : Good e u v)
    (n1 : nextTo b c p q) (n2 : nextTo f h u v) : ¬swaps a p q e u v := by
  unfold swaps Good nextTo at *
  grind

/- A fourth label cannot lose both options to these two forced
choices. Distinct second and third symbols may be external. -/
omit [DecidableEq α] in
lemma swaps.four (r : swaps x y z a b c) (s : swaps x y z e f h)
    (ae : a ≠ e) (g : Good x y z) (ga : Good a p q) (ge : Good e u v)
    (n1 : nextTo b c p q) (n2 : nextTo f h u v)
    (ix : i ≠ x) (ia : i ≠ a) (ie : i ≠ e)
    (hit : swaps a p q i j l) (test : nextTo j l n o) :
    ¬swaps e u v i n o := by
  unfold swaps Good nextTo at *
  grind

end Triples

end Sauer.Exchanges
