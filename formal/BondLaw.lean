import WiringSemantics

/-! Exact numerator interpretation of the hash-map dynamic program for bonds. -/
namespace BondLaw

open Certificate

abbrev Edge := Nat × Nat × Nat

def weighted (rows : List (Labels × Nat)) (f : Labels → Nat) : Nat :=
  (rows.map (fun row => row.2 * f row.1)).sum

def observe (m : Mass) (f : Labels → Nat) : Nat := weighted m.toList f

private theorem insert_observe (m : Mass) (k : Labels) (v : Nat) (f : Labels → Nat) :
    observe (m.insert k v) f =
      v * f k + weighted (m.toList.filter (fun row => decide (k ≠ row.1))) f := by
  simpa [observe, weighted] using ((Std.HashMap.toList_insert_perm (m := m) (k := k) (v := v)).map
    (fun row => row.2 * f row.1)).sum_nat

private theorem split_key (m : Mass) (k : Labels) (f : Labels → Nat) :
    observe m f = m.getD k 0 * f k +
      weighted (m.toList.filter (fun row => decide (k ≠ row.1))) f := by
  by_cases present : k ∈ m
  · have unchanged : (m.insert k (m.getD k 0)).Equiv m := by
      apply Std.HashMap.Equiv.of_forall_getElem?_eq
      intro l
      by_cases eq : k = l
      · subst l
        simp only [Std.HashMap.getElem?_insert_self]
        exact (Std.HashMap.getElem?_eq_some_getD present).symm
      · simp [Std.HashMap.getElem?_insert, eq]
    have same := (unchanged.toList_perm.map (fun row => row.2 * f row.1)).sum_nat
    exact same.symm.trans (insert_observe m k _ f)
  · have filt : m.toList.filter (fun row => decide (k ≠ row.1)) = m.toList := by
      apply List.filter_eq_self.mpr
      rintro ⟨key,value⟩ member
      have neq : k ≠ key := by
        rintro rfl
        have hit := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp member
        exact present (Std.HashMap.getElem?_eq_some_iff.mp hit).choose
      simpa using neq
    rw [filt, Std.HashMap.getD_eq_fallback present, Nat.zero_mul, Nat.zero_add]
    rfl

/-- Updating an existing key and inserting a new key both add precisely
the incoming mass to every weighted observation. -/
theorem observe_addMass (m : Mass) (k : Labels) (weight : Nat) (f : Labels → Nat) :
    observe (addMass m k weight) f = observe m f + weight * f k := by
  rw [addMass, insert_observe, split_key m k f, Nat.add_mul]
  omega

private def delta (key state : Labels) : Nat := if state = key then 1 else 0

private theorem weighted_zero (rows : List (Labels × Nat)) (f : Labels → Nat)
    (h : ∀ r ∈ rows, f r.1 = 0) : weighted rows f = 0 := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change r.2 * f r.1 + weighted rs f = 0
    rw [h r List.mem_cons_self, Nat.mul_zero, Nat.zero_add]
    exact ih (fun x hx => h x (List.mem_cons_of_mem r hx))

theorem observe_delta (m : Mass) (key : Labels) : observe m (delta key) = m.getD key 0 := by
  rw [split_key m key, weighted_zero]
  · simp [delta]
  · intro row hr
    have h := (List.mem_filter.mp hr).2
    have ne : key ≠ row.1 := by simpa using h
    simp [delta, Ne.symm ne]

private def update (m : Mass) (e : Edge) : Mass :=
  m.toList.foldl (fun acc row => addMass
    (addMass acc row.1 (row.2 * (unitDen - e.2.2)))
    (link row.1 e.1 e.2.1) (row.2 * e.2.2)) ∅

private theorem update_test (m : Mass) (e : Edge) (f : Labels → Nat) :
    observe (update m e) f = observe m (fun s =>
      (unitDen-e.2.2) * f s + e.2.2 * f (link s e.1 e.2.1)) := by
  let g := fun s => (unitDen-e.2.2) * f s + e.2.2 * f (link s e.1 e.2.1)
  have run (rows : List (Labels × Nat)) (start : Mass) :
      observe (rows.foldl (fun acc row => addMass
        (addMass acc row.1 (row.2 * (unitDen - e.2.2)))
        (link row.1 e.1 e.2.1) (row.2 * e.2.2)) start) f =
      observe start f + weighted rows g := by
    induction rows generalizing start with
    | nil => simp [weighted]
    | cons row rows ih =>
      rw [List.foldl_cons, ih, observe_addMass, observe_addMass]
      change _ = observe start f + (row.2 * g row.1 + weighted rows g)
      simp only [g, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  simpa [g, update, observe, weighted] using run m.toList ∅

private theorem edgeLaw_fold (n : Nat) (edges : List Edge) :
    edgeLaw n edges = edges.foldl update ((∅ : Mass).insert (List.range n).toArray 1) := by
  let m0 : Mass := (∅ : Mass).insert (List.range n).toArray 1
  let raw (e : Edge) (m : Mass) : Id (ForInStep Mass) := do
    let (a,b,p) := e
    let mut next : Mass := {}
    for (s,w) in m do
      next := addMass next s (w*(unitDen-p))
      next := addMass next (link s a b) (w*p)
    return .yield next
  change Id.run (forIn edges m0 raw) = _
  have body : raw = fun e m => pure (f := Id) (.yield (update m e)) := by
    funext e m
    obtain ⟨a,b,p⟩ := e
    dsimp only [raw]
    rw [Std.HashMap.forIn_eq_forIn_toList]
    change (ForInStep.yield (Id.run (forIn m.toList (∅ : Mass) (fun row acc => pure (f := Id)
      (.yield (addMass (addMass acc row.1 (row.2 * (unitDen-p))) (link row.1 a b) (row.2*p))))))) = _
    rw [List.forIn_pure_yield_eq_foldl]
    rfl
  rw [body, List.forIn_pure_yield_eq_foldl]
  rfl

/-- A binary choice at each edge, with integer factors unitDen-p and p for
the closed and open branches. Each leaf is the corresponding bond mask,
weighted by the product of all its branch factors. -/
def maskSum : List Edge → Labels → (Labels → Nat) → Nat
  | [], s, f => f s
  | (a,b,p) :: rest, s, f =>
    (unitDen-p) * maskSum rest s f + p * maskSum rest (link s a b) f

private theorem after_edges (edges : List Edge) (m : Mass) (f : Labels → Nat) :
    observe (edges.foldl update m) f = observe m (fun s => maskSum edges s f) := by
  induction edges generalizing m with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, ih, update_test]
    obtain ⟨a,b,p⟩ := e
    rfl

theorem edgeLaw_observe (n : Nat) (edges : List Edge) (f : Labels → Nat) :
    observe (edgeLaw n edges) f = maskSum edges (List.range n).toArray f := by
  rw [edgeLaw_fold, after_edges]
  change observe ((∅ : Mass).insert _ 1) _ = _
  rw [insert_observe]
  simp [weighted]

/-- The value actually looked up for each key is exactly its independent
bond-mask numerator. For p ≤ unitDen the probability denominator is
unitDen raised to the number of edges. -/
theorem edgeLaw_key (n : Nat) (edges : List Edge) (key : Labels) :
    (edgeLaw n edges).getD key 0 =
      maskSum edges (List.range n).toArray (fun s => if s = key then 1 else 0) := by
  rw [← observe_delta, edgeLaw_observe]
  rfl

theorem restrictLaw_observe (m : Mass) (ports : Nat) (f : Labels → Nat) :
    observe (restrictLaw m ports) f = observe m (fun s => f (s.extract 0 ports)) := by
  have run (rows : List (Labels × Nat)) (start : Mass) :
      observe (rows.foldl (fun acc row => addMass acc (row.1.extract 0 ports) row.2) start) f =
      observe start f + weighted rows (fun s => f (s.extract 0 ports)) := by
    induction rows generalizing start with
    | nil => simp [weighted]
    | cons row rows ih =>
      rw [List.foldl_cons, ih, observe_addMass]
      exact Nat.add_assoc ..
  change observe (Id.run (forIn m (∅ : Mass) (fun row acc => pure (f := Id)
    (.yield (addMass acc (row.1.extract 0 ports) row.2))))) f = _
  rw [Std.HashMap.forIn_eq_forIn_toList (m := m)]
  change observe (Id.run (forIn m.toList (∅ : Mass) (fun row acc => pure (f := Id)
    (.yield (addMass acc (row.1.extract 0 ports) row.2))))) f = _
  rw [List.forIn_pure_yield_eq_foldl]
  simpa [observe, weighted] using run m.toList ∅

theorem restricted_edgeLaw_key (n ports : Nat) (edges : List Edge) (key : Labels) :
    (restrictLaw (edgeLaw n edges) ports).getD key 0 =
      maskSum edges (List.range n).toArray (fun s => if s.extract 0 ports = key then 1 else 0) := by
  rw [← observe_delta, restrictLaw_observe, edgeLaw_observe]
  rfl

/-- Valid edge numerators give total mask weight exactly the product of the
denominators, regardless of the initial label state. -/
theorem maskSum_total (edges : List Edge) (s : Labels)
    (valid : ∀ e ∈ edges, e.2.2 ≤ unitDen) :
    maskSum edges s (fun _ => 1) = unitDen ^ edges.length := by
  induction edges generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b,p⟩ := e
    have hp : p ≤ unitDen := valid _ List.mem_cons_self
    have tail := fun e he => valid e (List.mem_cons_of_mem _ he)
    rw [maskSum, ih _ tail, ih _ tail, ← Nat.add_mul, Nat.sub_add_cancel hp, List.length_cons,
      Nat.pow_succ, Nat.mul_comm]

theorem edgeLaw_total (n : Nat) (edges : List Edge) (valid : ∀ e ∈ edges, e.2.2 ≤ unitDen) :
    observe (edgeLaw n edges) (fun _ => 1) = unitDen ^ edges.length := by
  rw [edgeLaw_observe]
  exact maskSum_total _ _ valid

theorem restricted_edgeLaw_total (n ports : Nat) (edges : List Edge)
    (valid : ∀ e ∈ edges, e.2.2 ≤ unitDen) :
    observe (restrictLaw (edgeLaw n edges) ports) (fun _ => 1) = unitDen ^ edges.length := by
  rw [restrictLaw_observe]
  exact edgeLaw_total n edges valid

abbrev VertexEdge (n : Nat) := Fin n × Fin n × Nat

private def forget {n : Nat} (e : VertexEdge n) : Edge := (e.1.val, e.2.1.val, e.2.2)

/-- Re-express the actual natural-number edge list with well-typed vertices. -/
def boundedEdges {n : Nat} (edges : List Edge)
    (valid : ∀ e ∈ edges, e.1 < n ∧ e.2.1 < n) : List (VertexEdge n) :=
  edges.attach.map (fun e => (⟨e.val.1, (valid _ e.property).1⟩,
    ⟨e.val.2.1, (valid _ e.property).2⟩, e.val.2.2))

private theorem forget_bounded {n : Nat} (edges : List Edge)
    (valid : ∀ e ∈ edges, e.1 < n ∧ e.2.1 < n) :
    (boundedEdges edges valid).map forget = edges := by
  simp only [boundedEdges, List.map_map]
  exact List.attach_map_subtype_val edges

/-- Direct open/closed enumeration on a graph, recording the selected *edges*
at each leaf. It performs no hash-table or connectivity-label operations. -/
def graphMaskSum {n : Nat} : List (VertexEdge n) → List (Fin n × Fin n) →
    (List (Fin n × Fin n) → Nat) → Nat
  | [], chosen, test => test chosen
  | (a,b,p) :: rest, chosen, test =>
    (unitDen-p) * graphMaskSum rest chosen test +
      p * graphMaskSum rest (chosen ++ [(a,b)]) test

private theorem masks_agree {n : Nat} (edges : List (VertexEdge n))
    (chosen : List (Fin n × Fin n)) (f : Labels → Nat) :
    maskSum (edges.map forget) (WiringSemantics.chosenLabels chosen) f =
      graphMaskSum edges chosen (fun es => f (WiringSemantics.chosenLabels es)) := by
  induction edges generalizing chosen with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b,p⟩ := e
    simp only [List.map_cons, forget, maskSum, graphMaskSum]
    have step : link (WiringSemantics.chosenLabels chosen) a.val b.val =
        WiringSemantics.chosenLabels (chosen ++ [(a,b)]) := by
      simp [WiringSemantics.chosenLabels, List.foldl_append]
    rw [step, ih, ih]

/-- The exact dynamic-programming sum can be evaluated independently by
enumerating all edge masks and paying the label test at each selected graph. -/
theorem bond_masks {n : Nat} (edges : List Edge)
    (valid : ∀ e ∈ edges, e.1 < n ∧ e.2.1 < n) (f : Labels → Nat) :
    observe (edgeLaw n edges) f = graphMaskSum (boundedEdges edges valid) []
      (fun es => f (WiringSemantics.chosenLabels es)) := by
  rw [edgeLaw_observe]
  have h := masks_agree (boundedEdges edges valid) [] f
  rw [forget_bounded] at h
  exact h

/-- Equality in *all* reported labels has the law of graph reachability
on the original labeled vertices under independent bond choices. -/
theorem edgeLaw_graph_distribution {n : Nat} (edges : List Edge)
    (valid : ∀ e ∈ edges, e.1 < n ∧ e.2.1 < n)
    (test : (Fin n → Fin n → Prop) → Nat) :
    observe (edgeLaw n edges) (fun s => test (fun i j => s[i.val]! = s[j.val]!)) =
      graphMaskSum (boundedEdges edges valid) []
        (fun es => test (TwoTerminal.Walk (WiringSemantics.chosenEdge es))) := by
  rw [bond_masks edges valid]
  apply congrArg (graphMaskSum _ [])
  funext es
  exact congrArg test (funext (fun i => funext (fun j =>
    propext (WiringSemantics.chosenLabels_correct es i j))))

/-- The same law on the first k terminals after restricting the map. The graph
test still uses walks through *all* n vertices, including all internal ones. -/
theorem restricted_graph_distribution {n k : Nat} (ports : k ≤ n) (edges : List Edge)
    (valid : ∀ e ∈ edges, e.1 < n ∧ e.2.1 < n)
    (test : (Fin k → Fin k → Prop) → Nat) :
    observe (restrictLaw (edgeLaw n edges) k)
      (fun s => test (fun i j => s[i.val]! = s[j.val]!)) =
      graphMaskSum (boundedEdges edges valid) [] (fun es => test (fun i j =>
        TwoTerminal.Walk (WiringSemantics.chosenEdge es) (i.castLE ports) (j.castLE ports))) := by
  rw [restrictLaw_observe, bond_masks edges valid]
  apply congrArg (graphMaskSum _ [])
  funext es
  apply congrArg test
  funext i j
  apply propext
  let s := WiringSemantics.chosenLabels es
  have hs : s.size = n := WiringSemantics.chosenLabels_size es
  have port_eq (v : Fin k) : (s.extract 0 k)[v.val]! = s[v.val]! := by
    rw [getElem!_pos (s.extract 0 k) v.val (by simp [hs, Nat.min_eq_left ports]),
      Array.getElem_extract, getElem!_pos s v.val (by rw [hs]; omega)]
    simp
  change (s.extract 0 k)[i.val]! = (s.extract 0 k)[j.val]! ↔ _
  rw [port_eq, port_eq]
  exact WiringSemantics.chosenLabels_correct es (i.castLE ports) (j.castLE ports)

end BondLaw
