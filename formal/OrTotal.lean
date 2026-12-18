import OrPolicy

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α]

namespace Triples
variable [DecidableEq ι]

variable {M F S C : Family α} {T U V P Q : Finset α} {k r : ℕ}
variable {a b c d e f x y z : α} {A B H : Finset α}
variable {g : Finset α → Finset α}

lemma tally (n : ℕ) (sub : S ⊆ M) :
    (∑ U ∈ M, if U ∈ S then n else 0) = n * S.card := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,smul_eq_mul,mul_comm]

/-- Accounting with all four sources of savings. -/
theorem Policy.estimate (m : MaximalSize F M) (sz : Uniform (r+1) F)
    (le : 2 ≤ r) (j : Policy M F r g) :
    ∃ C : Family α, Uniform r C ∧ Covers F C ∧
       C.card + (∑ U ∈ M, bonus M F U r) + (r-1) * (spare M F (donors M g)).card +
         (savers M g).card ≤ r * M.card + (donors M g).card + (poor M F).card := by
  classical
  choose! K u s d p b using fun U (hu : U ∈ M) => Policy.price m sz hu le j
  let L := M.biUnion K
  have inside (U) (hu : U ∈ M) : K U ⊆ L :=
    fun _ h => mem_biUnion.mpr ⟨U,hu,h⟩
  refine ⟨L,?_,all_paid m sz ?_,?_⟩
  · intro X h
    obtain ⟨U,hu,hx⟩ := mem_biUnion.mp h
    exact u U hu X hx
  · intro U hu
    by_cases h : U ∈ savers M g
    · have hv := j.closed _ hu
      have l := (j.saved h).1
      refine l.local_of_retained m sz hu le ((s _ hu h).trans (inside _ hu)) ?_
      intro i hi
      apply inside _ hv
      have iv := (mem_sdiff.mp hi).1
      by_cases t : g U ∈ savers M g
      · obtain ⟨w,n⟩ := j.saved t
        have iw := Link.relay m sz hu hv (j.closed _ hv) le n l w (no_return h t) hi
        exact s _ hv t (kept_face iv (fun a => (mem_sdiff.mp a).2 iw))
      have a : g U ∈ donors M g := mem_sdiff.mpr ⟨mem_image.mpr ⟨U,h,rfl⟩,t⟩
      exact d _ hv a (kept_face iv (notMem_empty _))
    exact (p _ hu h).enlarge (inside _ hu)
  · have ss : savers M g ⊆ M := filter_subset _ _
    have ds : donors M g ⊆ M := by
      intro U hu
      obtain ⟨V,hv,e⟩ := mem_image.mp (mem_sdiff.mp hu).1
      exact e ▸ j.closed V (ss hv)
    have ps : poor M F ⊆ M := fun _ h => (mem_poor.mp h).1
    have ts : spare M F (donors M g) ⊆ M := fun _ h => (mem_spare.mp h).1
    have bound := sum_le_sum (s := M) (f := fun U => (K U).card + bonus M F U r +
       (if U ∈ spare M F (donors M g) then r-1 else 0) +
       (if U ∈ savers M g then 1 else 0))
       (g := fun U => r + (if U ∈ donors M g then 1 else 0) +
         (if U ∈ poor M F then 1 else 0)) b
    simp only [sum_add_distrib,tally _ ss,tally _ ds,tally _ ps,tally _ ts,one_mul,
      sum_const,smul_eq_mul] at bound
    rw [mul_comm M.card r] at bound
    have n : L.card ≤ ∑ U ∈ M, (K U).card := card_biUnion_le
    omega

end Triples

end Sauer.Exchanges
