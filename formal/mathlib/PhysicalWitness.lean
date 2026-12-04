import MaskEnumeration
import MathlibCoupling
import MathlibProduct
import Mathlib.Tactic.FinCases

/-! Match the uniform bond product to the certificate at the two physical witnesses. -/
namespace PhysicalWitness

open Certificate VerifiedCell MathlibCoupling PhysicalCells
open scoped BigOperators

private theorem bounds (p : Nat) :
    ∀ e ∈ CellBonds.kagomeEdges p, e.1 < 12 ∧ e.2.1 < 12 := by
  have h : (CellBonds.kagomeEdges p).all (fun e => decide (e.1 < 12 ∧ e.2.1 < 12)) = true := rfl
  exact fun e he => of_decide_eq_true (List.all_eq_true.mp h e he)

private def edges (p : Nat) := BondLaw.boundedEdges (CellBonds.kagomeEdges p) (bounds p)

private theorem uniform_edges (p : Nat) : ∀ e ∈ edges p, e.2.2 = p := by
  have h : (edges p).all (fun e => e.2.2 == p) = true := by
    simp [edges, BondLaw.boundedEdges, CellBonds.kagomeEdges, CellBonds.slots, CellBonds.triangleRows]
  exact fun e he => beq_iff_eq.mp (List.all_eq_true.mp h e he)

private theorem same_edges (p : Nat) (b : Mask) :
    MaskEnumeration.chosen (edges p) b = chosen b := by
  unfold MaskEnumeration.chosen chosen
  apply List.map_congr_left
  intro i _
  fin_cases i <;> rfl

private theorem normalized_weight (p : Nat) (hp : p ≤ unitDen) (b : Mask) :
    maskWeight ((p:ℝ)/unitDen) b = (MaskEnumeration.weight p b : ℝ) / cellDen := by
  unfold maskWeight MaskEnumeration.weight cellDen
  push_cast
  calc
    _ = ∏ i, ((if b i then p else unitDen-p : Nat) : ℝ) / unitDen := by
      apply Finset.prod_congr rfl
      intro i _
      cases h : b i
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_sub hp]
        rw [sub_div, div_self]
        norm_num [unitDen]
      · rfl
    _ = _ := by rw [Finset.prod_div_distrib]; simp

private noncomputable def indicator (v : NetworkComparison.State Ports) : Test := by
  classical
  exact fun s => @ite Nat (s = v) (Classical.propDecidable _) 1 0

private theorem numerator (p : Nat) (hp : p ≤ unitDen) (v : NetworkComparison.State Ports) :
    blockUniform.real {u | decode ((p:ℝ)/unitDen) u = v} =
      (kagomeNumerator p (indicator v) : ℝ) / cellDen := by
  classical
  have hD : (0:ℝ) < unitDen := by norm_num [unitDen]
  have inRange : (p:ℝ)/unitDen ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hD.le,(div_le_one hD).mpr (by exact_mod_cast hp)⟩
  refine (block_observe _ inRange (fun b => state b = v)).trans ?_
  let test := fun es : List (Fin 12 × Fin 12) => indicator v (fun i j =>
    TwoTerminal.Walk (WiringSemantics.chosenEdge es) (i.castLE (by decide)) (j.castLE (by decide)))
  change _ = (BondLaw.graphMaskSum (edges p) [] test : ℝ) / cellDen
  rw [MaskEnumeration.mask_sum _ p (uniform_edges p)]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  rw [List.nil_append, same_edges]
  have value : test (chosen b) = indicator v (state b) := rfl
  rw [value]
  by_cases h : state b = v
  · simp only [if_pos h, indicator, Nat.cast_one, mul_one]
    exact normalized_weight p hp b
  · simp only [if_neg h, indicator, Nat.cast_zero, mul_zero, zero_div]

def kagomeTickets (q : TestCase) :=
  if (testPoint q).upper then (verifiedTile q).k else (verifiedTile q).m

theorem lengths (q : TestCase) : (kagomeTickets q).length = cellDen := by
  have hm : (verifiedTile q).m.length = cellDen := by
    unfold verifiedTile cellAt
    rw [tickets_length]
    apply (row_facts (pt := testPoint q) ?_).1
    cases q <;> simp only [testPoint,milestoneReport,upperReport,lowerReport,upperWitnessReport,lowerWitnessReport]
  have hk := (verifiedTile q).sameLength.symm.trans hm
  unfold kagomeTickets
  split <;> assumption

private theorem fibers (q : TestCase) (hp : (testPoint q).p ≤ unitDen) (v : NetworkComparison.State Ports) :
    MeasurableSet {u | decode (((testPoint q).p : ℝ)/unitDen) u = v} ∧
    blockUniform.real {u | decode (((testPoint q).p : ℝ)/unitDen) u = v} =
      (CylinderMass.singleMass (kagomeTickets q) v : ℝ) := by
  classical
  constructor
  · exact block_test_measurable _ (fun b => state b = v)
  · rw [numerator _ hp]
    have eq := verifiedTile_physical q (indicator v)
    have hit : ProductComparison.ticketSum (kagomeTickets q) (indicator v) =
        kagomeNumerator (testPoint q).p (indicator v) := by
      unfold kagomeTickets
      cases h : (testPoint q).upper <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at eq ⊢
      · exact congrArg Prod.fst eq
      · exact congrArg Prod.snd eq
    rw [← hit, CylinderMass.singleMass, lengths]
    push_cast
    rfl

theorem homogeneous_eq (q : TestCase) (hp : (testPoint q).p ≤ unitDen)
    (nonempty : 0 < (kagomeTickets q).length) :
    oneArm (((testPoint q).p : ℝ)/unitDen) =
      (MathlibProduct.model (kagomeTickets q) nonempty).oneArm := by
  let p : ℝ := ((testPoint q).p:ℝ)/unitDen
  let m := MathlibProduct.projected_model blockUniform (decode p) (kagomeTickets q) (fibers q hp)
  exact (oneArm_projected p).trans (MathlibProduct.oneArm_eq m _)

end PhysicalWitness
