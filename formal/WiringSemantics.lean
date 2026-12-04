import Certificate
import TwoTerminal

/-! Correctness of the label merging loop used by the exact PC-842 certificate. -/
namespace WiringSemantics

open Certificate TwoTerminal

private def mergeLabel (x y u : Nat) : Nat :=
  if x = y then u else if u = max x y then min x y else u

private theorem merge_iff (x y u v : Nat) :
    mergeLabel x y u = mergeLabel x y v ↔ u = v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  unfold mergeLabel
  by_cases h : x ≤ y
  · simp only [Nat.min_eq_left h, Nat.max_eq_right h]
    grind
  · have h' : y ≤ x := by omega
    simp only [Nat.min_eq_right h', Nat.max_eq_left h']
    grind

private theorem link_size (w : Labels) (a b : Nat) : (link w a b).size = w.size := by
  by_cases h : w[a]! = w[b]! <;> simp [link, h]

private theorem link_value (w : Labels) (a b i : Nat) (hi : i < w.size) :
    (link w a b)[i]! = mergeLabel w[a]! w[b]! w[i]! := by
  by_cases h : w[a]! = w[b]!
  · simp [link, mergeLabel, h]
  · simp only [link, mergeLabel, beq_iff_eq, h, ↓reduceIte, Id.run, pure]
    rw [getElem!_pos (w.map _) i (by simpa using hi), Array.getElem_map, getElem!_pos w i hi]

private def codeWiring (n : Nat) (w : Labels) : Wiring (Fin n) where
  rel i j := w[i.val]! = w[j.val]!
  refl _ := rfl
  symm := Eq.symm
  trans := Eq.trans

private def refines {n : Nat} (w : Labels) (W : Wiring (Fin n)) : Prop :=
  ∀ i j, w[i.val]! = w[j.val]! → W.rel i j

/-- Identifying two labels generates exactly the required extra equation
between equivalence classes. Characterization by all containing wirings avoids
any assumptions on how often a path crosses a previously merged block. -/
private theorem link_refines {n : Nat} (w : Labels) (hw : w.size = n)
    (a b : Fin n) (W : Wiring (Fin n)) :
    refines (link w a.val b.val) W ↔ refines w W ∧ W.rel a b := by
  have eqv (i j : Fin n) :
      (link w a.val b.val)[i.val]! = (link w a.val b.val)[j.val]! ↔
      w[i.val]! = w[j.val]! ∨ (w[i.val]! = w[a.val]! ∧ w[j.val]! = w[b.val]!) ∨
      (w[i.val]! = w[b.val]! ∧ w[j.val]! = w[a.val]!) := by
    rw [link_value w _ _ i.val (hw ▸ i.isLt), link_value w _ _ j.val (hw ▸ j.isLt)]
    apply merge_iff
  constructor
  · intro h
    exact ⟨fun i j hij => h i j ((eqv i j).mpr (.inl hij)),
      h a b ((eqv a b).mpr (.inr (.inl ⟨rfl, rfl⟩)))⟩
  · rintro ⟨base, ab⟩ i j eq
    rcases (eqv i j).mp eq with same | ⟨ia, jb⟩ | ⟨ib, ja⟩
    · exact base i j same
    · exact W.trans (base i a ia) (W.trans ab (W.symm (base j b jb)))
    · exact W.trans (base i b ib) (W.trans (W.symm ab) (W.symm (base j a ja)))

private def applyLinks {n : Nat} (target : Fin n → Fin n) (w : Labels) (ports : List (Fin n)) :
    Labels :=
  ports.foldl (fun acc i => link acc i.val (target i).val) w

private theorem fold_refines {n : Nat} (target : Fin n → Fin n) (ports : List (Fin n))
    (w : Labels) (hw : w.size = n) (W : Wiring (Fin n)) :
    refines (applyLinks target w ports) W ↔ refines w W ∧ ∀ i ∈ ports, W.rel i (target i) := by
  induction ports generalizing w with
  | nil => simp [applyLinks]
  | cons i rest ih =>
    change refines (applyLinks target (link w i.val (target i).val) rest) W ↔ _
    rw [ih _ ((link_size w _ _).trans hw), link_refines w hw]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨⟨base, head⟩, tail⟩
      exact ⟨base, fun j hj => hj.elim (fun eq => eq.symm ▸ head) (tail j)⟩
    · rintro ⟨base, all⟩
      exact ⟨⟨base, all i (Or.inl rfl)⟩, fun j hj => all j (.inr hj)⟩

/-- The actual range in wireTogether executes these six merges in this order. -/
private theorem wire_loop (w inside : Labels) (hi : inside.size = 6)
    (bounded : ∀ i : Fin 6, inside[i.val]! < 6) :
    wireTogether w inside =
      applyLinks (fun i : Fin 6 => ⟨inside[i.val]!, bounded i⟩) w (List.finRange 6) := by
  simp only [wireTogether, hi, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run]
  have ports : List.range' 0 6 = (List.finRange 6).map Fin.val := by decide
  change (List.range' 0 6).foldl (fun acc i => link acc i inside[i]!) w = _
  rw [ports, List.foldl_map]
  rfl

/-- Equality of the merged labels is exactly walk connectivity for the
exterior relation together with the internal label equivalence. The inner
label must point to a valid fixed representative of its own block. -/
theorem wireTogether_correct {w inside : Labels} (W : Wiring (Fin 6))
    (hw : w.size = 6) (hi : inside.size = 6)
    (bounded : ∀ i : Fin 6, inside[i.val]! < 6)
    (fixed : ∀ i : Fin 6, inside[inside[i.val]!]! = inside[i.val]!)
    (rep : ∀ i j : Fin 6, w[i.val]! = w[j.val]! ↔ W.rel i j) (a b : Fin 6) :
    (wireTogether w inside)[a.val]! = (wireTogether w inside)[b.val]! ↔
      Walk (Wire W id (fun i j : Fin 6 => inside[i.val]! = inside[j.val]!)) a b := by
  let t := fun i : Fin 6 => (⟨inside[i.val]!, bounded i⟩ : Fin 6)
  let s := wireTogether w inside
  let edge := Wire W id (fun i j : Fin 6 => inside[i.val]! = inside[j.val]!)
  let reach : Wiring (Fin 6) := exteriorOf edge (by
    intro i j h
    exact h.elim (fun ext => Or.inl (W.symm ext)) (fun inner => Or.inr inner.symm))
  have universal (Q : Wiring (Fin 6)) : refines s Q ↔ refines w Q ∧ ∀ i, Q.rel i (t i) := by
    rw [show s = applyLinks t w (List.finRange 6) from wire_loop w inside hi bounded,
      fold_refines t _ w hw]
    simp
  have toWalk : refines s reach := (universal reach).mpr
    ⟨fun i j h => Walk.snoc .nil (Or.inl ((rep i j).mp h)),
      fun i => Walk.snoc .nil (Or.inr (fixed i).symm)⟩
  have all := (universal (codeWiring 6 s)).mp (fun _ _ h => h)
  constructor
  · exact toWalk a b
  · intro walk
    induction walk with
    | nil => rfl
    | @snoc i j _ step ih =>
      change s[a.val]! = s[j.val]!
      apply ih.trans
      rcases step with outside | insideEq
      · exact all.1 i j ((rep i j).mpr outside)
      · have eqTarget : t i = t j := Fin.ext insideEq
        have fromI : s[i.val]! = s[(t i).val]! := all.2 i
        have fromJ : s[j.val]! = s[(t j).val]! := all.2 j
        rw [eqTarget] at fromI
        exact fromI.trans fromJ.symm

/-- Apply the label merger to the open edges, in sampling order. -/
def chosenLabels {n : Nat} (openEdges : List (Fin n × Fin n)) : Labels :=
  openEdges.foldl (fun acc e => link acc e.1.val e.2.val) (List.range n).toArray

theorem chosenLabels_size {n : Nat} (edges : List (Fin n × Fin n)) :
    (chosenLabels edges).size = n := by
  have keep (es : List (Fin n × Fin n)) (w : Labels) :
      (es.foldl (fun acc e => link acc e.1.val e.2.val) w).size = w.size := by
    induction es generalizing w with
    | nil => rfl
    | cons e es ih => rw [List.foldl_cons, ih, link_size]
  rw [chosenLabels, keep]
  simp

/-- The undirected graph consisting exactly of the selected edges. -/
def chosenEdge {n : Nat} (openEdges : List (Fin n × Fin n)) (i j : Fin n) : Prop :=
  (i,j) ∈ openEdges ∨ (j,i) ∈ openEdges

/-- Each terminal label in a realized bond mask identifies precisely its graph
component. General in both the number of vertices and the list of bonds. -/
theorem chosenLabels_correct {n : Nat} (openEdges : List (Fin n × Fin n)) (a b : Fin n) :
    (chosenLabels openEdges)[a.val]! = (chosenLabels openEdges)[b.val]! ↔
      Walk (chosenEdge openEdges) a b := by
  let s := chosenLabels openEdges
  have fold_all (es : List (Fin n × Fin n)) (w : Labels) (hw : w.size = n)
      (Q : Wiring (Fin n)) :
      refines (es.foldl (fun acc e => link acc e.1.val e.2.val) w) Q ↔
        refines w Q ∧ ∀ e ∈ es, Q.rel e.1 e.2 := by
    induction es generalizing w with
    | nil => simp
    | cons e es ih =>
      rw [List.foldl_cons, ih _ ((link_size w _ _).trans hw), link_refines w hw]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨⟨base, head⟩, tail⟩
        exact ⟨base, fun j hj => hj.elim (fun eq => eq.symm ▸ head) (tail j)⟩
      · rintro ⟨base, all⟩
        exact ⟨⟨base, all e (Or.inl rfl)⟩, fun j hj => all j (.inr hj)⟩
  have universal (Q : Wiring (Fin n)) : refines s Q ↔ ∀ e ∈ openEdges, Q.rel e.1 e.2 := by
    change refines (openEdges.foldl _ _) Q ↔ _
    rw [fold_all openEdges _ (by simp)]
    have discrete (i : Fin n) : (List.range n).toArray[i.val]! = i.val := by
      rw [getElem!_pos (List.range n).toArray i.val (by simp)]
      simp
    constructor
    · exact And.right
    · intro he
      refine ⟨fun i j h => ?_, he⟩
      rw [discrete i, discrete j] at h
      have eq : i = j := Fin.ext h
      exact eq ▸ Q.refl i
  let R := chosenEdge openEdges
  let reach : Wiring (Fin n) := exteriorOf R (fun _ _ h => h.elim Or.inr Or.inl)
  have sound := (universal reach).mpr (fun e he => Walk.snoc .nil (Or.inl he))
  have gen := (universal (codeWiring n s)).mp (fun _ _ h => h)
  constructor
  · exact sound a b
  · intro path
    induction path with
    | nil => rfl
    | @snoc i j _ edge ih =>
      exact ih.trans (edge.elim (fun h => gen (i,j) h) (fun h => (gen (j,i) h).symm))

end WiringSemantics
