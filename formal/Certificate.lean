import CellBonds

/-!
Exact six-port certificate for PC-842. Every bond uses the common denominator
one billion. Integer addition and multiplication suffice for all probabilities.
Labels are ordered by the least vertex in their component, with ports first.
-/
namespace Certificate

abbrev Labels := Array Nat
abbrev Mass := Std.HashMap Labels Nat
def unitDen : Nat := 1000000000
def cellDen : Nat := unitDen ^ 18

def link (state : Labels) (a b : Nat) : Labels := Id.run do
  let x := state[a]!
  let y := state[b]!
  if x == y then return state
  let small := min x y
  let large := max x y
  return state.map fun v => if v == large then small else v

def addMass (law : Mass) (state : Labels) (weight : Nat) : Mass :=
  law.insert state (law.getD state 0 + weight)

/-- Propagate the two independent outcomes of each edge. -/
def edgeLaw (n : Nat) (edges : List (Nat × Nat × Nat)) : Mass := Id.run do
  let mut law : Mass := (∅ : Mass).insert (List.range n).toArray 1
  for (a,b,p) in edges do
    let mut next : Mass := {}
    for (state,w) in law do
      next := addMass next state (w * (unitDen - p))
      next := addMass next (link state a b) (w * p)
    law := next
  return law

def restrictLaw (law : Mass) (ports : Nat) : Mass := Id.run do
  let mut result : Mass := {}
  for (state, weight) in law do
    result := addMass result (state.extract 0 ports) weight
  return result

@[irreducible] def kagomeLaw (p : Nat) : Mass :=
  restrictLaw (edgeLaw 12 (CellBonds.kagomeEdges p)) 6

@[irreducible] def martiniLaw (s t : Nat) : Mass :=
  restrictLaw (edgeLaw 15 (CellBonds.martiniEdges s t)) 6

/-- Extend a partition by placing a new port in any existing block or a singleton. -/
def partitions : Nat → List Labels
  | 0 => [#[]]
  | n+1 => (partitions n).flatMap fun w =>
    ((List.range n).filter fun a => w[a]! == a).map (fun a => w.push a) ++ [w.push n]

def wireTogether (outside inside : Labels) : Labels := Id.run do
  let mut result := outside
  for i in [:inside.size] do
    result := link result i inside[i]!
  return result

structure Point where
  p : Nat
  s : Nat
  t : Nat
  upper : Bool
deriving Repr, DecidableEq

def milestone : Point := ⟨526000000,808000000,524300000,true⟩
def upper : Point := ⟨525534000,808000000,524278000,true⟩
def lower : Point := ⟨523680000,807960000,524330000,false⟩

def upperWitness : Point := { upper with p := 525533999 }
def lowerWitness : Point := { lower with p := 523680100 }

/-- All six edges of the martini generator; the three arm ends are ports. -/
def critical (pt : Point) : Int :=
  let law := restrictLaw (edgeLaw 6 [(0,3,pt.s),(1,4,pt.s),(2,5,pt.s),
                    (3,4,pt.t),(4,5,pt.t),(5,3,pt.t)]) 3
  (law.getD #[0,0,0] 0 : Int) - (law.getD #[0,1,2] 0 : Int)

structure Result where
  support : Nat
  normalised : Bool
  markedCases : Nat
  minimum : Option Int
  criticalExcess : Int
deriving Repr, DecidableEq

abbrev WiredTable := List (Labels × Int)

structure Row where
  labels : Labels
  lowWeight : Nat
  highWeight : Nat

def jointRows (pt : Point) (k m : Mass) : List Row :=
  k.toList.map fun (lab,v) =>
    let mv := m.getD lab 0
    if pt.upper then ⟨lab, mv, v⟩ else ⟨lab, v, mv⟩

def joinedRows (rows : List Row) (w : Labels) : WiredTable :=
  rows.map fun row =>
    (wireTogether w row.labels, (row.highWeight : Int) - row.lowWeight)

def joinedWeights (pt : Point) (k m : Mass) (w : Labels) : WiredTable :=
  joinedRows (jointRows pt k m) w

def margin (table : WiredTable) (a b : Nat) : Int :=
  table.foldr (fun (lab,d) z => if lab[a]! == lab[b]! then d+z else z) 0

def validLabels (v : Labels) : Bool :=
  v.size == 6 && (List.range 6).all fun i => v[i]! < 6 && v[v[i]!]! == v[i]!

def markedPairs (w : Labels) : List (Nat × Nat) :=
  (List.range 6).flatMap fun a => ((List.range 6).filter fun b =>
    a < b && w[a]! == a && w[b]! == b).map fun b => (a,b)

def allMargins (pt : Point) (k m : Mass) : List Int :=
  (partitions 6).flatMap fun w =>
    let table := joinedWeights pt k m w
    (markedPairs w).map fun (a,b) => margin table a b

def certificate (pt : Point) : Result := Id.run do
  let k := kagomeLaw pt.p
  let m := martiniLaw pt.s pt.t
  let rows := jointRows pt k m
  let norm := (rows.map Row.lowWeight).sum == cellDen && (rows.map Row.highWeight).sum == cellDen &&
    rows.all (fun r => validLabels r.labels) && k.size == m.size &&
    k.toList.all (fun (lab,_) => m.contains lab)
  let margins := allMargins pt k m
  return ⟨k.size, norm, margins.length, margins.min?, critical pt⟩

/-- A positive minimum in the computed report implies positivity for every
    enumerated partition and each pair of its marked block representatives. -/
theorem positiveForMarks (pt : Point) (least : Int)
    (computed : (certificate pt).minimum = some least) (positive : 0 < least)
    {w : Labels} (hw : w ∈ partitions 6) {a b : Nat} (hab : (a,b) ∈ markedPairs w) :
    0 < margin (joinedWeights pt (kagomeLaw pt.p) (martiniLaw pt.s pt.t) w) a b := by
  let k := kagomeLaw pt.p
  let m := martiniLaw pt.s pt.t
  have mem : margin (joinedWeights pt k m w) a b ∈ allMargins pt k m := by
    apply List.mem_flatMap.mpr
    exact ⟨w, hw, List.mem_map.mpr ⟨(a,b), hab, rfl⟩⟩
  have h : (allMargins pt k m).min? = some least := computed
  exact Int.lt_of_lt_of_le positive ((List.min?_eq_some_iff.mp h).2 _ mem)

end Certificate
