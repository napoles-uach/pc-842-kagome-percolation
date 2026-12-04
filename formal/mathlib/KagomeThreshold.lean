import PhysicalWitness
import MathlibThreshold
import MartiniProduct

namespace KagomeThreshold

open Certificate VerifiedCell MathlibCoupling

noncomputable def critical : ℝ := sInf {p : ℝ | p ∈ Set.Icc 0 1 ∧ 0 < oneArm p}

/-- Bounds for the infimum over all real homogeneous physical bond probabilities.
The only phase inputs are the two values of the martini reference. -/
private theorem ticket_interval
    (superMartini : 0 < phaseNumerator upperWitness → 0 < (MathlibThreshold.lowLaw .upperWitness).oneArm)
    (subMartini : phaseNumerator lowerWitness < 0 → (MathlibThreshold.highLaw .lowerWitness).oneArm = 0) :
    (5236801/10000000 : ℝ) ≤ critical ∧ critical ≤ (525533999/1000000000 : ℝ) := by
  obtain ⟨percs,fails⟩ := MathlibThreshold.witness_phases superMartini subMartini
  let u : ℝ := 525533999/1000000000
  let l : ℝ := 5236801/10000000
  have hu := PhysicalWitness.homogeneous_eq .upperWitness (by decide) (by rw [PhysicalWitness.lengths]; decide)
  have hl := PhysicalWitness.homogeneous_eq .lowerWitness (by decide) (by rw [PhysicalWitness.lengths]; decide)
  have upperValue : ((testPoint .upperWitness).p : ℝ)/unitDen = u := by
    norm_num [testPoint,upperWitness,unitDen,u]
  rw [upperValue] at hu
  have lowerValue : ((testPoint .lowerWitness).p : ℝ)/unitDen = l := by norm_num [testPoint,lowerWitness,unitDen,l]
  rw [lowerValue] at hl
  have up : 0 < oneArm u := by rw [hu]; exact percs
  have down : oneArm l ≤ 0 := by rw [hl]; exact fails
  let active : Set ℝ := {p | p ∈ Set.Icc 0 1 ∧ 0 < oneArm p}
  have mem : u ∈ active := ⟨by constructor <;> norm_num [u],up⟩
  have bounded : BddBelow active := ⟨0,fun _ h => h.1.1⟩
  refine ⟨le_csInf ⟨_,mem⟩ ?_,csInf_le bounded mem⟩
  intro x hx
  by_contra! lt
  exact (not_lt_of_ge down) (hx.2.trans_le (oneArm_monotone lt.le))

/-- The two external implications are values of the published phase criterion for
    independent physical bonds of the martini lattice. No input concerns kagome. -/
theorem physical_interval
    (superMartini : 0 < phaseNumerator upperWitness → 0 < MartiniProduct.oneArm .upperWitness)
    (subMartini : phaseNumerator lowerWitness < 0 → MartiniProduct.oneArm .lowerWitness = 0) :
    (5236801/10000000 : ℝ) ≤ critical ∧ critical ≤ (525533999/1000000000 : ℝ) := by
  have upperEq : MartiniProduct.oneArm .upperWitness = (MathlibThreshold.lowLaw .upperWitness).oneArm :=
    (MartiniProduct.physical_oneArm _).trans (MathlibProduct.oneArm_eq (MartiniProduct.model .upperWitness) (MathlibThreshold.lowLaw .upperWitness))
  have lowerEq : MartiniProduct.oneArm .lowerWitness = (MathlibThreshold.highLaw .lowerWitness).oneArm :=
    (MartiniProduct.physical_oneArm _).trans (MathlibProduct.oneArm_eq (MartiniProduct.model .lowerWitness) (MathlibThreshold.highLaw .lowerWitness))
  exact ticket_interval (fun h => upperEq ▸ superMartini h) (fun h => lowerEq ▸ subMartini h)

theorem strict_interval
    (superMartini : 0 < phaseNumerator upperWitness → 0 < MartiniProduct.oneArm .upperWitness)
    (subMartini : phaseNumerator lowerWitness < 0 → MartiniProduct.oneArm .lowerWitness = 0) :
    (523680/1000000 : ℝ) < critical ∧ critical < (525534/1000000 : ℝ) := by
  obtain ⟨lo, hi⟩ := physical_interval superMartini subMartini
  exact ⟨lt_of_lt_of_le (by norm_num) lo, lt_of_le_of_lt hi (by norm_num)⟩

end KagomeThreshold

#print axioms KagomeThreshold.physical_interval
