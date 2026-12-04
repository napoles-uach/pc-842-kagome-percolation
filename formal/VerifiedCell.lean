import NetworkComparison
import WiringSemantics
import PartitionCoverage
import NumericalBounds

/-! The ticket lists specify rational laws mathematically. The checker uses
    integer weights throughout and never allocates a list of length 10^162. -/
namespace VerifiedCell

open Certificate TwoTerminal NetworkComparison ProductComparison Classical

abbrev Ports := Fin 6

def relation (labels : Labels) (a b : Ports) : Prop := labels[a.val]! = labels[b.val]!

def tickets (rows : List Row) (weight : Row → Nat) : List (State Ports) :=
  rows.flatMap fun r => List.replicate (weight r) (relation r.labels)

theorem tickets_length (rows : List Row) (weight : Row → Nat) :
    (tickets rows weight).length = (rows.map weight).sum := by
  induction rows with
  | nil => rfl
  | cons r rest _ => simp [tickets]

def rowsAt (pt : Point) := jointRows pt (kagomeLaw pt.p) (martiniLaw pt.s pt.t)

theorem row_facts {pt : Point} (good : (certificate pt).normalised = true) :
    ((rowsAt pt).map Row.lowWeight).sum = cellDen ∧
    ((rowsAt pt).map Row.highWeight).sum = cellDen ∧
    ∀ r ∈ rowsAt pt, validLabels r.labels = true := by
  change (((rowsAt pt).map Row.lowWeight).sum == cellDen && _ && _ && _ && _) = true at good
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at good
  exact ⟨good.1.1.1.1, good.1.1.1.2, good.1.1.2⟩

def cellAt (pt : Point) (good : (certificate pt).normalised = true) : Cell (State Ports) :=
  { m := tickets (rowsAt pt) Row.lowWeight
    k := tickets (rowsAt pt) Row.highWeight
    sameLength := by rw [tickets_length, tickets_length, (row_facts good).1, (row_facts good).2.1]
    positive := by rw [tickets_length, (row_facts good).1]; decide }

private theorem hits_cons_rows (r : Row) (rows : List Row) (weight : Row → Nat)
    (event : State Ports → Prop) :
    hits (tickets (r :: rows) weight) event =
      (if event (relation r.labels) then weight r else 0) + hits (tickets rows weight) event := by
  classical
  change _ = (if _ then _ else _) + _
  by_cases h : event (relation r.labels)
  · simp [hits, tickets, List.filter_append, h]
  · simp [hits, tickets, List.filter_append, h]

theorem difference_eq_margin (rows : List Row) (w : Labels) (a b : Nat)
    (event : State Ports → Prop)
    (semantic : ∀ r ∈ rows, event (relation r.labels) ↔
      (wireTogether w r.labels)[a]! = (wireTogether w r.labels)[b]!) :
    (hits (tickets rows Row.highWeight) event : Int) - hits (tickets rows Row.lowWeight) event =
      margin (joinedRows rows w) a b := by
  classical
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    have h := semantic r (.head _)
    specialize ih (fun x hx => semantic x (List.mem_cons_of_mem _ hx))
    rw [hits_cons_rows, hits_cons_rows]
    change _ = if _ then _ + margin (joinedRows rows w) a b else margin (joinedRows rows w) a b
    by_cases yes : event (relation r.labels)
    · simp [yes, h.mp yes, ← ih, Int.natCast_add]
      omega
    · have no : ¬ (wireTogether w r.labels)[a]! = (wireTogether w r.labels)[b]! := fun eq => yes (h.mpr eq)
      simp [yes, no, ih]

private theorem moveMarks (W : Wiring Ports) (lab : Labels) {i j a b : Ports}
    (ia : W.rel i a) (jb : W.rel j b) :
    Walk (Wire W id (relation lab)) i j ↔ Walk (Wire W id (relation lab)) a b := by
  have extend {u v c d : Ports} (cu : W.rel c u) (vd : W.rel v d)
      (walk : Walk (Wire W id (relation lab)) u v) : Walk (Wire W id (relation lab)) c d :=
    .snoc (appendWalk (.snoc .nil (.inl cu)) walk) (.inl vd)
  exact ⟨extend (W.symm ia) jb, extend ia (W.symm jb)⟩

private theorem swapMarks (W : Wiring Ports) (lab : Labels) (a b : Ports) :
    Walk (Wire W id (relation lab)) a b ↔ Walk (Wire W id (relation lab)) b a := by
  have sym : ∀ ⦃u v⦄, Wire W id (relation lab) u v → Wire W id (relation lab) v u := by
    intro u v huv
    rcases huv with h | h
    · exact .inl (W.symm h)
    · exact .inr (Eq.symm h)
  exact ⟨reverseWalk sym, reverseWalk sym⟩

/-- The integer margin in the executable table gives the exact order of ticket
    counts for an arbitrary mathematical wiring and any pair of distinct blocks. -/
theorem all_wired_comparisons (pt : Point) (least : Int) (good : (certificate pt).normalised = true)
    (reported : (certificate pt).minimum = some least) (pos : 0 < least)
    (W : Wiring Ports) (i j : Ports) (distinct : ¬ W.rel i j) :
    hits (cellAt pt good).m (fun I => Walk (Wire W id I) i j) <
      hits (cellAt pt good).k (fun I => Walk (Wire W id I) i j) := by
  obtain ⟨w, hw, sizeW, labW, reprBool⟩ := PartitionCoverage.all_wirings W
  obtain ⟨a,b,ab,aa,bb,orientation⟩ := PartitionCoverage.marked_pair_covered W w labW i j distinct
  have abMember : (a.val,b.val) ∈ markedPairs w := by
    apply List.mem_flatMap.mpr
    exact ⟨a.val, List.mem_range.mpr a.isLt,
      List.mem_map.mpr ⟨b.val, List.mem_filter.mpr ⟨List.mem_range.mpr b.isLt,
        by simp [ab, aa, bb]⟩, rfl⟩⟩
  have marginPos := positiveForMarks pt least reported pos hw abMember
  let event := fun I : State Ports => Walk (Wire W id I) i j
  have counts := difference_eq_margin (rowsAt pt) w a.val b.val event (by
    intro row member
    have valid := (row_facts good).2.2 row member
    simp only [validLabels, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at valid
    have bounds (t : Ports) := valid.2 t.val (List.mem_range.mpr t.isLt)
    have semantics := WiringSemantics.wireTogether_correct W sizeW valid.1
      (fun t => (bounds t).1) (fun t => (bounds t).2)
      (fun u v => (beq_iff_eq.symm).trans (reprBool u v)) a b
    refine Iff.trans ?_ semantics.symm
    rcases orientation with ⟨ia,jb⟩ | ⟨ib,ja⟩
    · exact moveMarks W row.labels ia jb
    · exact (moveMarks W row.labels ib ja).trans (swapMarks W row.labels b a))
  change 0 < margin (joinedRows (rowsAt pt) w) a.val b.val at marginPos
  rw [← counts] at marginPos
  change hits (tickets (rowsAt pt) Row.lowWeight) event < hits (tickets (rowsAt pt) Row.highWeight) event
  omega

inductive TestCase where
  | milestone | upper | lower | upperWitness | lowerWitness

def testPoint : TestCase → Point
  | .milestone => milestone
  | .upper => upper
  | .lower => lower
  | .upperWitness => upperWitness
  | .lowerWitness => lowerWitness

def testMinimum : TestCase → Int
  | .milestone => milestoneMargin
  | .upper => upperMargin
  | .lower => lowerMargin
  | .upperWitness => upperWitnessMargin
  | .lowerWitness => lowerWitnessMargin

private theorem dataVerified (q : TestCase) :
    (certificate (testPoint q)).normalised = true ∧
    (certificate (testPoint q)).minimum = some (testMinimum q) ∧ 0 < testMinimum q := by
  cases q with
  | milestone => simp only [testPoint, testMinimum, milestoneReport]; decide
  | upper => simp only [testPoint, testMinimum, upperReport]; decide
  | lower => simp only [testPoint, testMinimum, lowerReport]; decide
  | upperWitness => simp only [testPoint, testMinimum, upperWitnessReport]; decide
  | lowerWitness => simp only [testPoint, testMinimum, lowerWitnessReport]; decide

def verifiedTile (q : TestCase) : Cell (State Ports) := cellAt (testPoint q) (dataVerified q).1

theorem verifiedOrder (q : TestCase) (W : Wiring Ports) (i j : Ports) (distinct : ¬ W.rel i j) :
    hits (verifiedTile q).m (fun I => Walk (Wire W id I) i j) <
    hits (verifiedTile q).k (fun I => Walk (Wire W id I) i j) :=
  all_wired_comparisons _ _ (dataVerified q).1 (dataVerified q).2.1 (dataVerified q).2.2 W i j distinct

/-- The only network-specific input is the deterministic decomposition at a cell.
    The ordering hypothesis of finite_network_probability_le is discharged by
    the concrete 18-bond certificate, for every exterior equivalence relation. -/
theorem finite_flower_network {V : Type} (q : TestCase) (n : Nat)
    (port : Nat → Ports → V) (source target : V) (event : List (State Ports) → Bool)
    (exterior : ∀ (before after : List (Cell (State Ports))) (cell : Cell (State Ports)),
      List.replicate n (verifiedTile q) = before ++ cell :: after →
      ∀ (left right : List (State Ports)), left.length = before.length →
      right.length = after.length → ∃ E : Wiring V, ∀ I : State Ports,
        (event (left ++ I :: right) = true ↔ Walk (Step E (port before.length) I) source target)) :
    probability (List.replicate n (verifiedTile q).m) event ≤
    probability (List.replicate n (verifiedTile q).k) event := by
  have h := finite_network_probability_le (List.replicate n (verifiedTile q)) port source target
    event exterior (by
      intro cell mem W i j distinct
      have eq := (List.mem_replicate.mp mem).2
      subst cell
      exact Nat.le_of_lt (verifiedOrder q W i j distinct))
  simpa only [List.map_replicate] using h

/-- The numerator of the published martini polynomial F(s,t) over D^6. -/
def phaseNumerator (pt : Point) : Int :=
  let s : Int := pt.s
  let t : Int := pt.t
  let d : Int := unitDen
  2*s^3*t^3 - 3*s^3*t^2*d - 3*s^2*t^3*d + 3*s^2*t^2*d^2 + 3*s^2*t*d^3 - d^6

/-- Independent kernel computation of the polynomial sign at each reference. -/
theorem reference_phase_sign (q : TestCase) :
    if (testPoint q).upper then 0 < phaseNumerator (testPoint q)
    else phaseNumerator (testPoint q) < 0 := by cases q <;> decide +kernel

/-- The generator enumeration and the published polynomial have identical
    integer numerators for every reference used in the comparison. -/
theorem reference_matches_generator (q : TestCase) :
    (certificate (testPoint q)).criticalExcess = phaseNumerator (testPoint q) := by
  cases q with
  | milestone => rw [testPoint, milestoneReport]; decide +kernel
  | upper => rw [testPoint, upperReport]; decide +kernel
  | lower => rw [testPoint, lowerReport]; decide +kernel
  | upperWitness => rw [testPoint, upperWitnessReport]; decide +kernel
  | lowerWitness => rw [testPoint, lowerWitnessReport]; decide +kernel

/-- Witnesses lie strictly inside the stated interval; phase transfer at these
    two rational points suffices without an additional continuity estimate. -/
theorem interior_witnesses :
    lower.p < lowerWitness.p ∧ lowerWitness.p < upperWitness.p ∧ upperWitness.p < upper.p := by
  decide +kernel

end VerifiedCell
