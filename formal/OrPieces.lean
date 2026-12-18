import OrPair

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {a : ι → α} {t : ι → Finset (Finset α)} {s b : Finset ι} {p : Finset α}
variable {sign : ι → Finset α → Bool}
variable {D : Finset (Finset α)}

def Can (t : ι → Finset (Finset α)) (sign : ι → Finset α → Bool)
    (s : Finset ι) (D : Finset (Finset α)) : Prop :=
  ∃ f : ι → Finset α, (∀ i ∈ s, f i ∈ t i ∧ f i ∉ D) ∧
    ∀ i ∈ s, ∀ j ∈ s, f i = f j → sign i (f i) = sign j (f j)

theorem Enough.orient (h : Enough t s D) (sig : ι → Finset α → Bool) :
    Can t sig s D := by
  obtain ⟨f,mem,inj⟩ := h.assign
  refine ⟨f,?_,?_⟩
  · intro i hi
    obtain ⟨p,hp,pd,e⟩ := mem i hi
    exact e.symm ▸ And.intro hp pd
  intro i hi j hj eq
  rw [inj i hi j hj eq]

theorem Can.join (h : Can t sign b ∅)
    (k : Can t sign (s \ b) (b.biUnion t)) : Can t sign s ∅ := by
  classical
  obtain ⟨u,hu,cu⟩ := h
  obtain ⟨v,hv,cv⟩ := k
  let f (i) := if i ∈ b then u i else v i
  have sep (i) (hi : i ∈ b) (j) (hj : j ∈ s \ b) (eq : u i = v j) : False :=
    (hv j hj).2 (eq ▸ (mem_biUnion.mpr ⟨i,hi,(hu i hi).1⟩ : u i ∈ b.biUnion t))
  refine ⟨f,?_,?_⟩
  · intro i hi
    refine ⟨?_,notMem_empty _⟩
    by_cases bi : i ∈ b
    · simpa only [f, if_pos bi] using (hu i bi).1
    simpa only [f, if_neg bi] using (hv i (mem_sdiff.mpr ⟨hi,bi⟩)).1
  intro i hi j hj eq
  by_cases bi : i ∈ b <;> by_cases bj : j ∈ b <;> simp only [f,bi,bj,if_true,if_false] at eq ⊢
  · exact cu i bi j bj eq
  · exact (sep i bi j (mem_sdiff.mpr ⟨hj,bj⟩) eq).elim
  · exact (sep j bj i (mem_sdiff.mpr ⟨hi,bi⟩) eq.symm).elim
  exact cv i (mem_sdiff.mpr ⟨hi,bi⟩) j (mem_sdiff.mpr ⟨hj,bj⟩) eq

omit [DecidableEq ι] in
theorem Can.avoid (h : Can t sign b ∅)
    (sep : ∀ p ∈ D, p ∉ b.biUnion t) : Can t sign b D := by
  obtain ⟨f,hf,g⟩ := h
  exact ⟨f,fun i hi => ⟨(hf i hi).1,fun v =>
    sep _ v (mem_biUnion.mpr ⟨i,hi,(hf i hi).1⟩)⟩,g⟩

end Triples

end Sauer.Exchanges
