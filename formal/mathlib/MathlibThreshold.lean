import MathlibProduct
import PhysicalCells
import PhysicalInfinity

/-!
The product measures in this file are constructed, not hypotheses. The phase
of the reference martini product is supplied by the published critical curve.
PhysicalWitness uses this comparison at the two interior witnesses to bound
the infimum over homogeneous real bond probabilities.
-/
namespace MathlibThreshold

open Certificate VerifiedCell Threshold

noncomputable def lowLaw (q : TestCase) := MathlibProduct.model (verifiedTile q).m (verifiedTile q).positive

noncomputable def highLaw (q : TestCase) :=
  MathlibProduct.model (verifiedTile q).k ((verifiedTile q).sameLength ▸ (verifiedTile q).positive)

/-- The percolating and nonpercolating phases at the two witness points follow from the
    martini phase criterion, with no externally supplied product measures. -/
theorem witness_phases
    (superMartini : 0 < phaseNumerator upperWitness → 0 < (lowLaw .upperWitness).oneArm)
    (subMartini : phaseNumerator lowerWitness < 0 → (highLaw .lowerWitness).oneArm = 0) :
    0 < (highLaw .upperWitness).oneArm ∧ (lowLaw .lowerWitness).oneArm ≤ 0 := by
  have order (q : TestCase) : (lowLaw q).oneArm ≤ (highLaw q).oneArm :=
    KagomeWindows.coordinate_infinite_order q (lowLaw q).measure (highLaw q).measure
      (fun r : Rat => (r : ℝ)) (fun h => by exact_mod_cast h)
      (lowLaw q).sample (highLaw q).sample (lowLaw q).cylinder (highLaw q).cylinder
  exact ⟨lt_of_lt_of_le (superMartini (reference_phase_sign .upperWitness)) (order .upperWitness),
    (order .lowerWitness).trans (le_of_eq (subMartini (reference_phase_sign .lowerWitness)))⟩


end MathlibThreshold
