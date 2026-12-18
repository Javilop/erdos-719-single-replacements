import Base
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting

set_option autoImplicit false
open Finset
noncomputable section
namespace Sauer.Exchanges
variable {α ι : Type*} [DecidableEq α] [Finite ι]

/-- Hall's condition with one lost incidence. Every possible representative
is seen from at most two rows. -/
theorem one_short {β : Type*} [DecidableEq β] (T : ι → Finset β)
    (ht : ∀ i, (T i).Nonempty)
    (hs : ∀ i j, (T i).card < 2 → (T j).card < 2 → i = j)
    (hu : ∀ (s : Finset ι) (p : β), (s.filter fun i => p ∈ T i).card ≤ 2) :
    ∃ f : ι → β, Function.Injective f ∧ ∀ i, f i ∈ T i := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' T).mp
  intro s
  let t := s.biUnion T
  let r (i : ι) (p : β) := p ∈ T i
  have above (i) (hi : i ∈ s) : t.bipartiteAbove r i = T i := by
    ext p
    rw [mem_bipartiteAbove]
    exact ⟨And.right, fun hp => ⟨mem_biUnion.mpr ⟨i,hi,hp⟩,hp⟩⟩
  have hhi : (∑ i ∈ s, (T i).card) ≤ t.card * 2 := by
    calc
      _ = ∑ i ∈ s, (t.bipartiteAbove r i).card :=
        sum_congr rfl fun i hi => congrArg card (above i hi).symm
      _ = ∑ p ∈ t, (s.bipartiteBelow r p).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
      _ ≤ ∑ _p ∈ t, 2 := sum_le_sum fun p _ => hu s p
      _ = _ := by simp
  have hlo : s.card * 2 ≤ (∑ i ∈ s, (T i).card) + 1 := by
    let E := s.filter fun i => (T i).card < 2
    have hc : E.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
      hs i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
    have hh : (∑ i ∈ s, 2) ≤ ∑ i ∈ s, ((T i).card + if (T i).card < 2 then 1 else 0) := by
      refine sum_le_sum fun i _ => ?_
      have := card_pos.mpr (ht i)
      split <;> omega
    rw [sum_add_distrib, ← sum_filter] at hh
    simp only [sum_const, smul_eq_mul, mul_one] at hh
    exact hh.trans (Nat.add_le_add_left hc _)
  change s.card ≤ t.card
  omega

/-- Distinct directions, counted without orientation, even if a single
row has only one choice. -/
theorem distinct_pairs (a : ι → α) (ha : Function.Injective a)
    (D : ι → Finset α) (hd : ∀ i, a i ∉ D i)
    (ht : ∀ i, (D i).Nonempty)
    (hs : ∀ i j, (D i).card < 2 → (D j).card < 2 → i = j) :
    ∃ d : ι → α, (∀ i, d i ∈ D i) ∧ Function.Injective fun i => ({a i, d i} : Finset α) := by
  classical
  let T (i : ι) := (D i).image fun x => ({a i,x} : Finset α)
  have he (i) : (T i).card = (D i).card := by
    refine card_image_of_injOn ?_
    intro x hx y _ hxy
    change ({a i,x} : Finset α) = {a i,y} at hxy
    have hxy' : x ∈ ({a i,y} : Finset α) := hxy ▸ (by simp : x ∈ ({a i,x} : Finset α))
    rcases mem_insert.mp hxy' with hx'|hx'
    · exact (hd i (hx' ▸ hx)).elim
    · exact mem_singleton.mp hx'
  have hu (s : Finset ι) (p : Finset α) : (s.filter fun i => p ∈ T i).card ≤ 2 := by
    by_cases h : (s.filter fun i => p ∈ T i).Nonempty
    · obtain ⟨j,hj⟩ := h
      obtain ⟨y,_,hy⟩ := mem_image.mp (mem_filter.mp hj).2
      have hsub : ((s.filter fun i => p ∈ T i).image a) ⊆ p := by
        intro z hz
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
        obtain ⟨x,_,hx⟩ := mem_image.mp (mem_filter.mp hi).2
        rw [← hx]
        simp
      have hh := card_le_card hsub
      rw [card_image_of_injective _ ha] at hh
      refine hh.trans ?_
      rw [← hy]
      exact (card_insert_le _ _).trans (by simp)
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp
  obtain ⟨f,hf,hm⟩ := one_short T (fun i => (ht i).image _)
    (fun i j hi hj => hs i j (he i ▸ hi) (he j ▸ hj)) hu
  choose d hd' hed using fun i => mem_image.mp (hm i)
  exact ⟨d,hd',fun i j hij => hf ((hed i).symm.trans (hij.trans (hed j)))⟩

end Sauer.Exchanges
