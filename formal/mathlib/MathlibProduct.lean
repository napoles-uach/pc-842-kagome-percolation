import Mathlib.Probability.ProductMeasure
import CylinderMass
import Threshold
import MathlibProbability

/-! Existence and finite-dimensional law of the countably infinite independent
cell-state field. The local measure counts the tickets giving each partition;
the countable product is mathlib's Kolmogorov product measure. -/
namespace MathlibProduct

open MeasureTheory NetworkComparison VerifiedCell KagomeWindows CylinderMass
open scoped ENNReal BigOperators

/-- The discrete space of possible six-port relations. -/
@[ext] structure Outcome where
  state : State Ports

instance : MeasurableSpace Outcome := ⊤
instance : MeasurableSingletonClass Outcome := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private noncomputable def rawTickets : List (State Ports) → Measure Outcome
  | [] => 0
  | i :: rest => Measure.dirac ⟨i⟩ + rawTickets rest

private theorem rawTickets_univ (law : List (State Ports)) :
    rawTickets law Set.univ = (law.length : ℝ≥0∞) := by
  induction law with
  | nil => simp [rawTickets]
  | cons i rest ih => simp [rawTickets, Measure.add_apply, ih, add_comm]

private theorem rawTickets_singleton (law : List (State Ports)) (v : State Ports) :
    rawTickets law {⟨v⟩} = (countWhere law (· = v) : ℝ≥0∞) := by
  classical
  induction law with
  | nil => simp [rawTickets, countWhere]
  | cons x xs ih =>
    rw [rawTickets, Measure.add_apply, ih]
    have count : countWhere (x :: xs) (· = v) =
        (if x = v then 1 else 0) + countWhere xs (· = v) := by
      simp [countWhere]
    rw [count]
    by_cases h : x = v
    · subst x
      simp
    · have ne : (⟨x⟩ : Outcome) ≠ ⟨v⟩ := fun eq => h (congrArg Outcome.state eq)
      simp [Set.indicator, ne, h]

noncomputable def ticketMeasure (law : List (State Ports)) : Measure Outcome :=
  (law.length : ℝ≥0∞)⁻¹ • rawTickets law

theorem ticketMeasure_probability (law : List (State Ports)) (nonempty : 0 < law.length) :
    IsProbabilityMeasure (ticketMeasure law) := by
  constructor
  rw [ticketMeasure, Measure.smul_apply, rawTickets_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Nat.ne_of_gt nonempty) (by simp)

theorem ticketMeasure_singleton (law : List (State Ports)) (v : State Ports) :
    (ticketMeasure law).real {⟨v⟩} = (singleMass law v : ℝ) := by
  rw [measureReal_def, ticketMeasure, Measure.smul_apply, rawTickets_singleton, smul_eq_mul]
  simp [singleMass, div_eq_mul_inv, mul_comm]

/-- Assign prescribed values consistently to a list of distinct coordinates. -/
private theorem extend_assignment {ι : Type} (coords : List ι) (distinct : coords.Nodup)
    (row : List (State Ports)) (length_eq : row.length = coords.length) :
    ∃ t : ι → State Ports, coords.map t = row := by
  classical
  induction coords generalizing row with
  | nil =>
    have hr : row = [] := List.length_eq_zero_iff.mp length_eq
    exact ⟨fun _ _ _ => False, hr.symm⟩
  | cons i coords ih =>
    cases row with
    | nil => simp at length_eq
    | cons x row =>
      obtain ⟨avoid, unique⟩ := List.nodup_cons.mp distinct
      obtain ⟨t, ht⟩ := ih unique row (by simpa using length_eq)
      let u := fun j => if j = i then x else t j
      have same : coords.map u = coords.map t := by
        apply List.map_congr_left
        intro j hj
        have ne : j ≠ i := fun eq => avoid (eq ▸ hj)
        simp [u, ne]
      exact ⟨u, by simp [u, show (coords.map (fun j => if j = i then x else t j)) = row
        from same.trans ht]⟩

/-- Product measure coordinates are sampled directly as cell relations. -/
def readField {ι : Type} (w : ι → Outcome) : ι → State Ports := fun i => (w i).state

private theorem named_tuple {ι X : Type} [DecidableEq ι]
    (decode : X → State Ports) (coords : List ι) (t : ι → State Ports) :
    {w : ι → X | coords.map (fun i => decode (w i)) = coords.map t} =
      Set.pi (coords.toFinset : Set ι) (fun i => {x | decode x = t i}) := by
  ext w
  simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe, List.mem_toFinset,
    List.map_inj_left]

private theorem real_iid_product (law : List (State Ports)) (xs : List (State Ports)) :
    (iidWeight law xs : ℝ) = (xs.map (fun i => (singleMass law i : ℝ))).prod := by
  induction xs with
  | nil => simp [iidWeight]
  | cons x xs ih => simp [iidWeight, ih]

/-- Project independent blocks through an arbitrary six-port decoder. Only
the measurable fibers of one block and their individual masses enter. -/
theorem projected_tuple {ι X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (decode : X → State Ports) (law : List (State Ports))
    (fibers : ∀ v, MeasurableSet {x | decode x = v} ∧
      μ.real {x | decode x = v} = (singleMass law v : ℝ))
    (coords : List ι) (distinct : coords.Nodup) (row : List (State Ports))
    (len : row.length = coords.length) :
    MeasurableSet {w : ι → X | coords.map (fun i => decode (w i)) = row} ∧
    (Measure.infinitePi (fun _ : ι => μ)).real {w | coords.map (fun i => decode (w i)) = row} =
      (iidWeight law row : ℝ) := by
  classical
  obtain ⟨t, rfl⟩ := extend_assignment coords distinct row len
  rw [named_tuple]
  constructor
  · exact MeasurableSet.pi coords.toFinset.finite_toSet.countable (fun i _ => (fibers (t i)).1)
  · rw [measureReal_def, Measure.infinitePi_pi _ (fun i _ => (fibers (t i)).1), ENNReal.toReal_prod]
    rw [List.prod_toFinset _ distinct, real_iid_product]
    simp only [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro i _
    exact (fibers (t i)).2

/-- The ordered tuple at arbitrary distinct coordinates has the product
of its normalized ticket probabilities. -/
theorem infinitePi_tuple {ι : Type} (law : List (State Ports)) (nonempty : 0 < law.length)
    (coords : List ι) (distinct : coords.Nodup) (row : List (State Ports))
    (len : row.length = coords.length) :
    MeasurableSet {w : ι → Outcome | coords.map (readField w) = row} ∧
    (Measure.infinitePi (fun _ : ι => ticketMeasure law)).real
      {w | coords.map (readField w) = row} = (iidWeight law row : ℝ) := by
  letI := ticketMeasure_probability law nonempty
  apply projected_tuple (ticketMeasure law) Outcome.state law _ coords distinct row len
  intro v
  have eq : {x : Outcome | x.state = v} = {⟨v⟩} := by
    ext x
    exact ⟨Outcome.ext, congrArg Outcome.state⟩
  rw [eq]
  exact ⟨measurableSet_singleton _, ticketMeasure_singleton law v⟩

/-- The windows use distinct centers. Specifying the single-block fibers
therefore proves every elementary cylinder of the projected kagome field. -/
theorem projected_iid {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (decode : X → State Ports) (law : List (State Ports))
    (fibers : ∀ v, MeasurableSet {x | decode x = v} ∧
      μ.real {x | decode x = v} = (singleMass law v : ℝ)) :
    IidAtoms (MathlibProbability.ofMeasure (Measure.infinitePi (fun _ : KagomeGeometry.Point => μ)))
      (fun r : Rat => (r : ℝ)) (fun w c => decode (w c)) law := by
  intro n row len
  exact projected_tuple μ decode law fibers (centers n) (centers_nodup n) row len

/-- A product of blocks projected to partitions defines a full cell model
as soon as its one-block partition probabilities match the ticket law. -/
noncomputable def projected_model {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (decode : X → State Ports) (law : List (State Ports))
    (fibers : ∀ v, MeasurableSet {x | decode x = v} ∧
      μ.real {x | decode x = v} = (singleMass law v : ℝ)) :
    Threshold.Model (fun r : Rat => (r : ℝ)) law := by
  let prob := MathlibProbability.ofMeasure (Measure.infinitePi (fun _ : KagomeGeometry.Point => μ))
  refine { Ω := KagomeGeometry.Point → X, measure := prob, sample := fun w c => decode (w c),
           cylinder := ?_ }
  exact cylinders_from_iid_atoms prob (fun r : Rat => (r : ℝ)) (by simp)
    (fun _ _ => Rat.cast_add _ _) _ law (projected_iid μ decode law fibers)

/-- The boxes used in the exhaustion read distinct centers. -/
theorem center_atoms (law : List (State Ports)) (positive : 0 < law.length)
    (n : Nat) (row : List (State Ports)) (len : row.length = (centers n).length) :
    MeasurableSet {w : KagomeGeometry.Point → Outcome | read n (readField w) = row} ∧
    (Measure.infinitePi (fun _ : KagomeGeometry.Point => ticketMeasure law)).real
      {w | read n (readField w) = row} = (iidWeight law row : ℝ) :=
  infinitePi_tuple law positive (centers n) (centers_nodup n) row len

/-- Canonical i.i.d. six-terminal field. The ambient probability space and
its finite-dimensional laws are constructed from the local ticket list. -/
noncomputable def model (law : List (State Ports)) (positive : 0 < law.length) :
    Threshold.Model (fun r : Rat => (r : ℝ)) law := by
  letI := ticketMeasure_probability law positive
  let μ := Measure.infinitePi (fun _ : KagomeGeometry.Point => ticketMeasure law)
  let prob := MathlibProbability.ofMeasure μ
  refine { Ω := KagomeGeometry.Point → Outcome, measure := prob, sample := readField, cylinder := ?_ }
  apply cylinders_from_iid_atoms prob (fun r : Rat => (r : ℝ)) (by simp)
    (fun _ _ => Rat.cast_add _ _) readField law
  intro n xs len
  exact center_atoms law positive n xs len

/-- The probability of an infinite component depends only on the box laws.
This compares the projected one-arm events even on different sample spaces. -/
theorem oneArm_eq {law : List (State Ports)}
    (m₁ m₂ : Threshold.Model (fun r : Rat => (r : ℝ)) law) :
    m₁.oneArm = m₂.oneArm := by
  have box (m : Threshold.Model (fun r : Rat => (r : ℝ)) law) (n : Nat) :
      m.measure.measurable (fun w => Exhaustion.ReachesOutside (infiniteEdge (m.sample w)) origin (balls n)) ∧
      m.measure.mass (fun w => Exhaustion.ReachesOutside (infiniteEdge (m.sample w)) origin (balls n)) =
        (ProductComparison.probability (List.replicate (centers n).length law) (window origin n).connected : ℝ) := by
    have eq : (fun w => Exhaustion.ReachesOutside (infiniteEdge (m.sample w)) origin (balls n)) =
        (fun w => (window origin n).connected (read n (m.sample w)) = true) :=
      funext fun w => propext (fixed_firstExit n (m.sample w))
    rw [eq]
    exact m.cylinder n _
  have le (a b : Threshold.Model (fun r : Rat => (r : ℝ)) law) : a.oneArm ≤ b.oneArm := by
    apply MeasureExhaustion.compare_infinite_components a.measure b.measure
      (fun w => infiniteEdge (a.sample w)) (fun w => infiniteEdge (b.sample w))
      origin balls balls_grow balls_cover
    · exact fun n => (box a n).1
    · exact fun n => (box b n).1
    · intro n
      rw [(box a n).2, (box b n).2]
  exact le_antisymm (le m₁ m₂) (le m₂ m₁)

end MathlibProduct
