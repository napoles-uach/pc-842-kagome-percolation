import Std

/-!
A finite rational law is a nonempty list of equally likely tickets. Repeated states
give the corresponding state greater mass. A cell stores the M and K ticket lists
with the same denominator. Independent sampling gives each tuple of tickets the
same weight, even when several tuples describe the same state configuration.

For `finite_product_probability_le`, the caller supplies a Boolean event on the
list of cell states and the local counts in `LocalComparison`. For each split at
a cell the hypothesis fixes a state for every other cell and compares *only the
tickets of this one cell*. No ordering or coupling of the state type is required.
-/

namespace ProductComparison

variable {α : Type u}

/-- The two local laws for a cell, written with a common positive denominator. -/
structure Cell (α : Type u) where
  m : List α
  k : List α
  sameLength : m.length = k.length
  positive : 0 < m.length

/-- Sum over tickets, including all multiplicities. -/
def ticketSum (xs : List α) (f : α → Nat) : Nat :=
  (xs.map f).sum

/-- Iterated summation over independently chosen tickets, one list per cell. -/
def productSum : List (List α) → (List α → Nat) → Nat
  | [], f => f []
  | xs :: rest, f => ticketSum xs (fun x => productSum rest (fun r => f (x :: r)))

/-- Total number of ticket tuples. The empty product has exactly one tuple. -/
def totalTickets : List (List α) → Nat
  | [] => 1
  | xs :: rest => xs.length * totalTickets rest

def indicator (event : List α → Bool) (states : List α) : Nat :=
  if event states then 1 else 0

/-- Exact probability when each ticket list is nonempty. -/
def probability (laws : List (List α)) (event : List α → Bool) : Rat :=
  (productSum laws (indicator event) : Rat) / (totalTickets laws : Rat)

/-- The outside states `left` and `right` are fixed, in cell order. -/
def LocalComparison (cells : List (Cell α)) (event : List α → Bool) : Prop :=
  ∀ (before after : List (Cell α)) (cell : Cell α),
    cells = before ++ cell :: after →
    ∀ (left right : List α), left.length = before.length → right.length = after.length →
      ticketSum cell.m (fun x => indicator event (left ++ x :: right)) ≤
      ticketSum cell.k (fun x => indicator event (left ++ x :: right))

private theorem ticketSum_mono (xs : List α) {f g : α → Nat}
    (h : ∀ x, f x ≤ g x) : ticketSum xs f ≤ ticketSum xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

private theorem ticketSum_add (xs : List α) (f g : α → Nat) :
    ticketSum xs (fun x => f x + g x) = ticketSum xs f + ticketSum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x + g x) + ticketSum xs _ = (f x + ticketSum xs f) + (g x + ticketSum xs g)
    rw [ih]
    omega

private theorem ticketSum_zero (xs : List α) : ticketSum xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (Nat.zero_add _).trans ih

private theorem productSum_zero (laws : List (List α)) :
    productSum laws (fun _ => 0) = 0 := by
  induction laws with
  | nil => rfl
  | cons xs laws ih =>
    simp only [productSum, ih, ticketSum_zero]

private theorem productSum_add (laws : List (List α)) (f g : List α → Nat) :
    productSum laws (fun r => f r + g r) = productSum laws f + productSum laws g := by
  induction laws generalizing f g with
  | nil => rfl
  | cons xs laws ih =>
    simp only [productSum]
    change ticketSum xs (fun x => productSum laws
      (fun r => f (x :: r) + g (x :: r))) = _
    exact (congrArg (ticketSum xs) (funext (fun x =>
      ih (fun r => f (x :: r)) (fun r => g (x :: r))))).trans (ticketSum_add xs _ _)

/-- Interchanging the sum over a single cell with the sum over all later cells. -/
private theorem interchange (xs : List α) (laws : List (List α)) (f : α → List α → Nat) :
    ticketSum xs (fun x => productSum laws (f x)) =
      productSum laws (fun r => ticketSum xs (fun x => f x r)) := by
  induction xs with
  | nil => exact (productSum_zero laws).symm
  | cons x xs ih =>
    change productSum laws (f x) + ticketSum xs _ =
      productSum laws (fun r => f x r + ticketSum xs (fun y => f y r))
    rw [productSum_add, ih]

private theorem productSum_mono (laws : List (List α)) {f g : List α → Nat}
    (h : ∀ r : List α, r.length = laws.length → f r ≤ g r) :
    productSum laws f ≤ productSum laws g := by
  induction laws generalizing f g with
  | nil => exact h [] rfl
  | cons xs laws ih =>
    apply ticketSum_mono
    intro x
    apply ih
    intro r hr
    exact h (x :: r) (by simp [hr])

/-- Each induction step compares M and K on the remaining cells with the first
state fixed, then changes the first cell after fixing all remaining states. -/
theorem finite_product_count_le (cells : List (Cell α)) (event : List α → Bool)
    (localOrder : LocalComparison cells event) :
    productSum (cells.map Cell.m) (indicator event) ≤
      productSum (cells.map Cell.k) (indicator event) := by
  induction cells generalizing event with
  | nil => exact Nat.le_refl _
  | cons cell cells ih =>
    simp only [List.map_cons, productSum]
    apply Nat.le_trans (m := ticketSum cell.m
      (fun x => productSum (cells.map Cell.k) (fun r => indicator event (x :: r))))
    · apply ticketSum_mono
      intro x
      apply ih (fun r => event (x :: r))
      intro before after inner split left right hl hr
      exact localOrder (cell :: before) after inner (by simp [split]) (x :: left) right
        (by simp [hl]) hr
    · rw [interchange cell.m (cells.map Cell.k) (fun x r => indicator event (x :: r)),
          interchange cell.k (cells.map Cell.k) (fun x r => indicator event (x :: r))]
      apply productSum_mono
      intro r hr
      exact localOrder [] cells cell rfl [] r rfl (by simpa using hr)

private theorem totalTickets_eq (cells : List (Cell α)) :
    totalTickets (cells.map Cell.m) = totalTickets (cells.map Cell.k) := by
  induction cells with
  | nil => rfl
  | cons cell cells ih => simp [totalTickets, ih, cell.sameLength]

private theorem totalTickets_pos (cells : List (Cell α)) :
    0 < totalTickets (cells.map Cell.m) := by
  induction cells with
  | nil => exact Nat.zero_lt_one
  | cons cell cells ih => exact Nat.mul_pos cell.positive ih

/-- Exact comparison of event probabilities in the two finite products. -/
theorem finite_product_probability_le (cells : List (Cell α)) (event : List α → Bool)
    (localOrder : LocalComparison cells event) :
    probability (cells.map Cell.m) event ≤ probability (cells.map Cell.k) event := by
  rw [probability, probability, ← totalTickets_eq cells, Rat.div_def, Rat.div_def]
  apply Rat.mul_le_mul_of_nonneg_right
  · exact Rat.natCast_le_natCast.mpr (finite_product_count_le cells event localOrder)
  · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (totalTickets_pos cells)))

end ProductComparison
