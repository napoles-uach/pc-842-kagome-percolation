import KagomeWindows

/-!
Conditional threshold theorem. Inputs specify independent product measures
by their finite-dimensional marginals, the published martini phase criterion,
and the definition of the homogeneous kagome threshold as an infimum.
The local comparisons and the strict interior witness points are proved here.
-/
namespace Threshold

open VerifiedCell Certificate MeasureExhaustion KagomeWindows ProductComparison NetworkComparison

variable {R : Type} [LE R] [Add R] [OfNat R 0] [OfNat R 1] [MassScalars R]

omit [MassScalars R] in
/-- A model on an arbitrary probability space with the prescribed cell law. -/
structure Model (embed : Rat → R) (law : List (State Ports)) where
  Ω : Type
  measure : Probability Ω R
  sample : Ω → Sample
  cylinder : Cylinders measure embed sample law

def Model.oneArm {embed : Rat → R} {law : List (State Ports)} (m : Model embed law) : R :=
  m.measure.mass (fun ω => Exhaustion.InfiniteComponent (infiniteEdge (m.sample ω)) origin)

def parameter (pt : Point) : Rat := (pt.p : Rat) / (unitDen : Rat)

/-- Use the usual infimum characterization on rational bond probabilities in [0,1].
    For an increasing percolation event this gives the usual real threshold. -/
structure CriticalInfimum (embed : Rat → R) (percolates : Rat → Prop) (pc : R) : Prop where
  lowerBound : ∀ r, 0 ≤ r → r ≤ 1 → percolates r → pc ≤ embed r
  greatest : ∀ x, (∀ r, 0 ≤ r → r ≤ 1 → percolates r → x ≤ embed r) → x ≤ pc

/-- Both conclusions use the two certified interior points; no assumption here
    asserts a phase or a bound for kagome at either point. In each physical
    model percolation at the marked tip means positive one-arm probability
    (over the reals, equivalently: its mass is not at most zero). -/
theorem witness_bracket (embed : Rat → R) (mono : ∀ {a b}, a ≤ b → embed a ≤ embed b)
    (uM : Model embed (verifiedTile .upperWitness).m) (uK : Model embed (verifiedTile .upperWitness).k)
    (lK : Model embed (verifiedTile .lowerWitness).m) (lM : Model embed (verifiedTile .lowerWitness).k)
    (superMartini : 0 < phaseNumerator upperWitness → ¬ uM.oneArm ≤ 0)
    (subMartini : phaseNumerator lowerWitness < 0 → lM.oneArm ≤ 0)
    (percolates : Rat → Prop)
    (atUpper : percolates (parameter upperWitness) ↔ ¬ uK.oneArm ≤ 0)
    (atLower : percolates (parameter lowerWitness) ↔ ¬ lK.oneArm ≤ 0)
    (increasing : ∀ r s, 0 ≤ r → r ≤ s → s ≤ 1 → percolates r → percolates s)
    (pc : R) (critical : CriticalInfimum embed percolates pc) :
    embed (parameter lowerWitness) ≤ pc ∧ pc ≤ embed (parameter upperWitness) := by
  have hu := coordinate_infinite_order .upperWitness uM.measure uK.measure embed mono
    uM.sample uK.sample uM.cylinder uK.cylinder
  have hl := coordinate_infinite_order .lowerWitness lK.measure lM.measure embed mono
    lK.sample lM.sample lK.cylinder lM.cylinder
  have hs : 0 < phaseNumerator upperWitness := reference_phase_sign .upperWitness
  have hb : phaseNumerator lowerWitness < 0 := reference_phase_sign .lowerWitness
  have up : percolates (parameter upperWitness) :=
    atUpper.mpr (fun zero => superMartini hs (MassScalars.trans hu zero))
  have down : ¬ percolates (parameter lowerWitness) :=
    fun h => atLower.mp h (MassScalars.trans hl (subMartini hb))
  constructor
  · apply critical.greatest
    intro r hr _ active
    apply mono
    by_cases ordered : parameter lowerWitness ≤ r
    · exact ordered
    · have smaller := Rat.le_of_lt (Rat.not_le.mp ordered)
      exact False.elim (down (increasing r _ hr smaller (by decide +kernel) active))
  · exact critical.lowerBound _ (by decide +kernel) (by decide +kernel) up

theorem witness_decimals :
    parameter lower = 523680/1000000 ∧ parameter lowerWitness = 5236801/10000000 ∧
    parameter upperWitness = 525533999/1000000000 ∧ parameter upper = 525534/1000000 ∧
    parameter lower < parameter lowerWitness ∧ parameter upperWitness < parameter upper := by
  decide +kernel

end Threshold
