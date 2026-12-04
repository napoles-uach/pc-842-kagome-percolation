import Mathlib.Probability.ProductMeasure
import MeasureExhaustion

/-! Real-valued probability interface for an arbitrary Mathlib probability space. -/
namespace MathlibProbability

open MeasureTheory
open scoped BigOperators Topology

instance realMassScalars : MeasureExhaustion.MassScalars ℝ where
  refl := le_refl
  trans := le_trans
  antisymm := le_antisymm
  add_zero := add_zero
  zero_add := zero_add
  add_comm := add_comm
  add_le_add_right_iff _ _ c := add_le_add_iff_right c

private theorem event_union {Ω : Type u} (D : Nat → Set Ω) :
    (MeasureExhaustion.countableUnion D : Set Ω) = ⋃ i, D i :=
  Set.ext fun _ => Set.mem_iUnion.symm

private theorem partial_eq (v : Nat → ℝ) (n : Nat) :
    MeasureExhaustion.partialSum v n = ∑ i ∈ Finset.range n, v i := by
  induction n with
  | zero => simp [MeasureExhaustion.partialSum]
  | succ n ih => simp [MeasureExhaustion.partialSum, ih, Finset.sum_range_succ]

/-- Countable additivity of an ordinary finite measure has precisely the
least-upper-bound form demanded by the exhaustion interface. -/
private theorem sigma_add {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (D : Nat → Set Ω) (hm : ∀ i, MeasurableSet (D i))
    (hd : ∀ i j, i ≠ j → MeasureExhaustion.Disjoint (D i) (D j)) :
    MeasureExhaustion.IsSup (MeasureExhaustion.partialSum fun i => μ.real (D i))
      (μ.real (MeasureExhaustion.countableUnion D)) := by
  have disj : Pairwise (fun i j => Disjoint (D i) (D j)) :=
    fun i j hij => Set.disjoint_left.mpr (fun ⦃x⦄ hx hy => hd i j hij x hx hy)
  have hs : HasSum (fun i => μ.real (D i)) (μ.real (⋃ i, D i)) := by
    change HasSum (fun i => μ.real (D i)) (μ (⋃ i, D i)).toReal
    rw [measure_iUnion disj hm,ENNReal.tsum_toReal_eq (fun _ => measure_ne_top μ _)]
    exact (summable_measure_toReal hm disj).hasSum
  have mono : Monotone (fun n => ∑ i ∈ Finset.range n, μ.real (D i)) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right measureReal_nonneg
  have lub := isLUB_of_tendsto_atTop mono hs.tendsto_sum_nat
  rw [event_union]
  constructor
  · intro n
    rw [partial_eq]
    exact lub.1 (Set.mem_range_self n)
  · intro b hb
    apply lub.2
    rintro _ ⟨n,rfl⟩
    simpa only [partial_eq] using hb n

/-- Use the same measurable sets and the real-valued mass of a Mathlib
probability measure. No measure or infinite-product assumptions are added. -/
noncomputable def ofMeasure {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] : MeasureExhaustion.Probability Ω ℝ where
  measurable s := MeasurableSet s
  mass s := μ.real s
  emptyMeas := MeasurableSet.empty
  complMeas h := h.compl
  unionMeas h k := h.union k
  diffMeas h k := h.diff k
  seqMeas h := by rw [event_union]; exact MeasurableSet.iUnion h
  emptyMass := measureReal_empty
  unitMass := probReal_univ
  nonneg _ := measureReal_nonneg
  sigmaAdd := sigma_add μ

end MathlibProbability
