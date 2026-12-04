import MathlibProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import PhysicalCells
import PhysicalInfinity

/-! Independent Bernoulli bonds with distinct rational open probabilities inside a martini cell. -/
namespace MartiniProduct

open Certificate BondLaw PhysicalCells VerifiedCell NetworkComparison MeasureTheory
open scoped BigOperators ENNReal

/-- A Bernoulli law with numerator `p` and the certificate's denominator. -/
noncomputable def coin (p : Nat) : Measure Bool :=
  (unitDen : ℝ≥0∞)⁻¹ • ((p : ℝ≥0∞) • Measure.dirac true + ((unitDen-p : Nat) : ℝ≥0∞) • Measure.dirac false)

theorem coin_probability (p : Nat) (hp : p ≤ unitDen) : IsProbabilityMeasure (coin p) := by
  constructor
  have sum : (p : ℝ≥0∞) + ((unitDen-p : Nat) : ℝ≥0∞) = (unitDen : ℝ≥0∞) := by
    exact_mod_cast Nat.add_sub_of_le hp
  simp only [coin, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul, mul_one]
  rw [sum]
  exact ENNReal.inv_mul_cancel (by norm_num [unitDen]) (by simp)

theorem coin_singleton (p : Nat) (b : Bool) :
    (coin p).real {b} = ((if b then p else unitDen-p : Nat) : ℝ) / unitDen := by
  unfold coin
  generalize unitDen - p = q
  cases b <;> simp [measureReal_def, Measure.smul_apply, Measure.add_apply, div_eq_mul_inv,mul_comm]

/-- Independent physical bonds of one cell, in exactly the order of its edge list. -/
noncomputable def bondMeasure {n : Nat} (edges : List (VertexEdge n)) : Measure (Fin edges.length → Bool) :=
  Measure.pi fun i => coin (edges.get i).2.2

theorem bond_probability {n : Nat} (es : List (VertexEdge n)) (valid : ∀ e ∈ es, e.2.2 ≤ unitDen) :
    IsProbabilityMeasure (bondMeasure es) := by
  letI (i : Fin es.length) : IsProbabilityMeasure (coin (es.get i).2.2) :=
    coin_probability _ (valid _ (List.get_mem _ _))
  unfold bondMeasure
  infer_instance

def selected {n : Nat} : (es : List (VertexEdge n)) → (Fin es.length → Bool) → List (Fin n × Fin n)
  | [], _ => []
  | e::es, b => (if b 0 then [(e.1,e.2.1)] else []) ++ selected es (fun i => b i.succ)

private def natWeight {n : Nat} (es : List (VertexEdge n)) (b : Fin es.length → Bool) : Nat :=
  ∏ i, if b i then (es.get i).2.2 else unitDen-(es.get i).2.2

private theorem singleton_mass {n : Nat} (es : List (VertexEdge n)) (valid : ∀ e ∈ es, e.2.2 ≤ unitDen)
    (b : Fin es.length → Bool) : (bondMeasure es).real {b} = (natWeight es b : ℝ) / (unitDen:ℝ)^es.length := by
  letI (i : Fin es.length) : IsProbabilityMeasure (coin (es.get i).2.2) :=
    coin_probability _ (valid _ (List.get_mem _ _))
  rw [← Set.univ_pi_singleton b, measureReal_def, bondMeasure, Measure.pi_pi, ENNReal.toReal_prod]
  conv_lhs => arg 2; ext i; rw [← measureReal_def, coin_singleton]
  simp [natWeight, Finset.prod_div_distrib]

private theorem split_cube {m : Nat} (F : (Fin (m+1) → Bool) → Nat) :
    ∑ b, F b = (∑ b : Fin m → Bool, F (Fin.cons false b)) +
      (∑ b : Fin m → Bool, F (Fin.cons true b)) := by
  let e := Fin.consEquiv (fun _ : Fin (m+1) => Bool)
  rw [← e.sum_comp F, Fintype.sum_prod_type]
  simp [e, Fin.consEquiv, add_comm]

private theorem mask_sum {n : Nat} (es : List (VertexEdge n)) (acc : List (Fin n × Fin n))
    (test : List (Fin n × Fin n) → Nat) :
    graphMaskSum es acc test = ∑ b, natWeight es b * test (acc ++ selected es b) := by
  induction es generalizing acc with
  | nil => simp [graphMaskSum,selected,natWeight]
  | cons e es ih =>
    obtain ⟨a,z,t⟩ := e
    rw [graphMaskSum, ih acc, ih (acc ++ [(a,z)])]
    refine Eq.trans ?_ (split_cube (m := es.length) (fun b => natWeight ((a,z,t)::es) b * test (acc ++ selected ((a,z,t)::es) b))).symm
    simp [selected,natWeight,Fin.prod_univ_succ,Finset.mul_sum,List.append_assoc,Nat.mul_assoc]

open scoped Classical in
/-- For every predicate of the open bonds, the product Bernoulli probability
is the certificate's exact numerator divided by the number of tickets. -/
theorem bond_event {n : Nat} (es : List (VertexEdge n)) (valid : ∀ e ∈ es, e.2.2 ≤ unitDen)
    (test : List (Fin n × Fin n) → Prop) :
    (bondMeasure es).real {b | test (selected es b)} =
      (graphMaskSum es [] (fun openEdges => if test openEdges then 1 else 0) : ℝ) / (unitDen:ℝ)^es.length := by
  classical
  letI := bond_probability es valid
  have set_eq : {b | test (selected es b)} =
      ((Finset.univ.filter fun b => test (selected es b) : Finset (Fin es.length → Bool)) : Set _) := by ext; simp
  rw [set_eq, ← sum_measureReal_singleton, Finset.sum_filter, mask_sum]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : test (selected es b) <;> simp [h, singleton_mass es valid]

private theorem bounds (s t : Nat) :
    ∀ e ∈ CellBonds.martiniEdges s t, e.1 < 15 ∧ e.2.1 < 15 := by
  have h : (CellBonds.martiniEdges s t).all (fun e => decide (e.1 < 15 ∧ e.2.1 < 15)) = true := rfl
  exact fun e he => of_decide_eq_true (List.all_eq_true.mp h e he)

def edges (s t : Nat) := boundedEdges _ (bounds s t)

private theorem valid_edges (s t : Nat) (hs : s ≤ unitDen) (ht : t ≤ unitDen) :
    ∀ e ∈ edges s t, e.2.2 ≤ unitDen := by
  have h : (edges s t).all (fun e => decide (e.2.2 = s ∨ e.2.2 = t)) = true := by
    simp [edges,boundedEdges,CellBonds.martiniEdges,CellBonds.slots,CellBonds.martiniRows,
      CellBonds.starRows,CellBonds.triangleRows,KagomeGeometry.evenSlot]
  intro e he
  rcases of_decide_eq_true (List.all_eq_true.mp h e he) with eq | eq
  · simpa only [eq] using hs
  · simpa only [eq] using ht

def decode (s t : Nat) (b : Fin (edges s t).length → Bool) : State Ports := fun i j =>
  TwoTerminal.Walk (WiringSemantics.chosenEdge (selected (edges s t) b))
    (i.castLE (by decide)) (j.castLE (by decide))

def tickets (q : TestCase) := if (testPoint q).upper then (verifiedTile q).m else (verifiedTile q).k

private theorem verified_count (q : TestCase) (test : PhysicalCells.Test) :
    ProductComparison.ticketSum (tickets q) test = martiniNumerator (testPoint q).s (testPoint q).t test := by
  have eq := verifiedTile_physical q test
  cases h : (testPoint q).upper
  · simpa [tickets,h] using congrArg Prod.snd eq
  · simpa [tickets,h] using congrArg Prod.fst eq

private theorem tickets_length (q : TestCase) : (tickets q).length = cellDen := by
  have good : (certificate (testPoint q)).normalised = true := by
    cases q <;> simp only [testPoint,milestoneReport,upperReport,lowerReport,upperWitnessReport,lowerWitnessReport]
  have h := row_facts good
  unfold tickets
  split
  · change (VerifiedCell.tickets (rowsAt _) Row.lowWeight).length = _
    rw [VerifiedCell.tickets_length,h.1]
  · change (VerifiedCell.tickets (rowsAt _) Row.highWeight).length = _
    rw [VerifiedCell.tickets_length,h.2.1]

private theorem admissible (q : TestCase) : (testPoint q).s ≤ unitDen ∧ (testPoint q).t ≤ unitDen := by
  cases q <;> decide

instance (q : TestCase) : IsProbabilityMeasure (bondMeasure (edges (testPoint q).s (testPoint q).t)) :=
  bond_probability _ (valid_edges _ _ (admissible q).1 (admissible q).2)

/-- At every certified reference point the product of eighteen physical Bernoulli
bonds gives exactly the ticket probabilities of the six-terminal partitions. -/
theorem fibers (q : TestCase) (v : State Ports) :
    MeasurableSet {b | decode (testPoint q).s (testPoint q).t b = v} ∧
    (bondMeasure (edges (testPoint q).s (testPoint q).t)).real
      {b | decode (testPoint q).s (testPoint q).t b = v} = (CylinderMass.singleMass (tickets q) v : ℝ) := by
  classical
  constructor
  · exact Set.Countable.measurableSet (Set.to_countable _)
  · let test : PhysicalCells.Test := fun r => @ite Nat (r = v) (Classical.propDecidable _) 1 0
    have count := verified_count q test
    have counted : CylinderMass.countWhere (tickets q) (· = v) =
        ProductComparison.ticketSum (tickets q) test := rfl
    have weight := bond_event (edges (testPoint q).s (testPoint q).t)
      (valid_edges _ _ (admissible q).1 (admissible q).2)
      (fun es => (fun i j : Ports => TwoTerminal.Walk (WiringSemantics.chosenEdge es)
        (i.castLE (by decide)) (j.castLE (by decide))) = v)
    change _ = (martiniNumerator (testPoint q).s (testPoint q).t test : ℝ) / (unitDen:ℝ)^18 at weight
    refine weight.trans ?_
    simp only [CylinderMass.singleMass, Rat.cast_div, Rat.cast_natCast, tickets_length, counted, count,
      cellDen, Nat.cast_pow, Rat.cast_pow]

/-- This model samples independent bonds on every martini cell; a local state
is connectivity through the open bonds between the six boundary terminals. -/
noncomputable def model (q : TestCase) : Threshold.Model (fun r : Rat => (r:ℝ)) (tickets q) :=
  MathlibProduct.projected_model (bondMeasure (edges (testPoint q).s (testPoint q).t))
    (decode (testPoint q).s (testPoint q).t) (tickets q) (fibers q)

abbrev Sample (q : TestCase) := KagomeGeometry.Point → Fin (edges (testPoint q).s (testPoint q).t).length → Bool

/-- Actual selected physical edges of every reference cell. -/
def bonds (q : TestCase) (ω : Sample q) : PhysicalInfinity.Bonds 15 :=
  fun c a b => (a,b) ∈ selected (edges (testPoint q).s (testPoint q).t) (ω c)

def activeEvent (q : TestCase) : Set (Sample q) :=
  {ω | Exhaustion.InfiniteComponent (PhysicalInfinity.physicalEdge PhysicalInfinity.martini (bonds q ω))
      (Sum.inl KagomeWindows.origin)}

/-- The physical infinite-cluster event is a countable intersection of measurable box events. -/
theorem activeEvent_measurable (q : TestCase) : MeasurableSet (activeEvent q) := by
  let cellSample (ω : Sample q) := (model q).sample ω
  let box (n : Nat) := {ω : Sample q | (KagomeWindows.window KagomeWindows.origin n).connected
    (KagomeWindows.read n (cellSample ω)) = true}
  have eq : activeEvent q = ⋂ n : Nat, box n := by
    ext ω
    rw [Set.mem_iInter]
    apply (PhysicalInfinity.martini_infinite (bonds q ω)).trans
    apply (Exhaustion.outside_all_balls_iff_infinite _ _ KagomeWindows.balls KagomeWindows.balls_grow
      KagomeWindows.balls_cover).symm.trans
    exact forall_congr' (fun n => KagomeWindows.fixed_firstExit n (cellSample ω))
  rw [eq]
  exact MeasurableSet.iInter (fun n => ((model q).cylinder n (KagomeWindows.window KagomeWindows.origin n).connected).1)

/-- Probability of an infinite open component of the marked martini vertex,
with independent rational Bernoulli bonds on the coordinate graph. -/
noncomputable def oneArm (q : TestCase) : ℝ :=
  (Measure.infinitePi (fun _ : KagomeGeometry.Point => bondMeasure (edges (testPoint q).s (testPoint q).t))).real
    (activeEvent q)

theorem physical_oneArm (q : TestCase) : oneArm q = (model q).oneArm := by
  apply congrArg (Measure.real (Measure.infinitePi (fun _ : KagomeGeometry.Point =>
    bondMeasure (edges (testPoint q).s (testPoint q).t))))
  ext ω
  exact PhysicalInfinity.martini_infinite (bonds q ω)

end MartiniProduct
