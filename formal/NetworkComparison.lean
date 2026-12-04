import TwoTerminal
import ProductComparison

/-!
The two hypotheses of `finite_network_probability_le` have independent meanings.
Holding all cells except one fixed gives a deterministic exterior whose union
with that cell realizes the two-terminal event. A local certificate compares
marked connections for every wiring of the ports. The latter hypothesis refers
only to a cell's ticket lists, and does not depend on the size of the network.
-/

namespace NetworkComparison

open TwoTerminal ProductComparison

abbrev State (T : Type) := T → T → Prop

/-- Restrict exterior connectivity to the attachment vertices of one cell. -/
def portWiring {T V : Type} (E : Wiring V) (port : T → V) : Wiring T where
  rel a b := E.rel (port a) (port b)
  refl a := E.refl (port a)
  symm := E.symm
  trans := E.trans

/-- Counting successful tickets agrees with summing their zero-one indicators. -/
private theorem count_as_hits {α : Type} (tickets : List α) (f : α → Bool) :
    ticketSum tickets (fun t => if f t then 1 else 0) =
      hits tickets (fun t => f t = true) := by
  classical
  induction tickets with
  | nil => rfl
  | cons t ts ih =>
    cases ht : f t <;> simp [ticketSum, hits, ht] at ih ⊢ <;> omega

/-- Finite independent M and K products on a network with marked vertices
`source` and `target`. The cell at index `i` attaches via `port i`.
For an event of reaching the boundary, `target` can be a wired boundary vertex.
The fixed exterior may depend on *all the other states*, but must serve every
possible state of the selected cell. -/
theorem finite_network_probability_le {T V : Type}
    (cells : List (Cell (State T))) (port : Nat → T → V)
    (source target : V) (event : List (State T) → Bool)
    (fixedExterior : ∀ (before after : List (Cell (State T))) (cell : Cell (State T)),
      cells = before ++ cell :: after →
      ∀ (left right : List (State T)), left.length = before.length →
      right.length = after.length → ∃ E : Wiring V, ∀ I : State T,
        (event (left ++ I :: right) = true ↔ Walk (Step E (port before.length) I) source target))
    (wiringOrder : ∀ cell ∈ cells, ∀ (W : Wiring T) (a b : T), ¬ W.rel a b →
      hits cell.m (fun I => Walk (Wire W id I) a b) ≤
      hits cell.k (fun I => Walk (Wire W id I) a b)) :
    probability (cells.map Cell.m) event ≤ probability (cells.map Cell.k) event := by
  apply finite_product_probability_le
  intro before after cell split left right hl hr
  obtain ⟨E, realizes⟩ := fixedExterior before after cell split left right hl hr
  have member : cell ∈ cells := by simp [split]
  have compare := compareFixedExterior E (port before.length) cell.m cell.k cell.sameLength
    (wiringOrder cell member (portWiring E (port before.length))) source target
  unfold indicator
  rw [count_as_hits, count_as_hits, hits_congr cell.m realizes, hits_congr cell.k realizes]
  exact compare

end NetworkComparison
