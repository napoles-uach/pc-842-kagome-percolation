import MeasureExhaustion
import FiniteLayout

/-!
The countable product enters through its cylinder laws. For each finite window
the states read from the infinite sample must have the law of independent cells.
This is an equality of probabilities for *every* Boolean observable of those
cells. It does not prescribe any comparison between the two infinite models.
-/
namespace InfiniteComparison

open TwoTerminal NetworkComparison ProductComparison VerifiedCell MeasureExhaustion

/-- A finite arrangement of cells. A common target can wire the boundary tips. -/
structure Window (V : Type) where
  cells : Nat
  base : V → V → Prop
  port : Nat → Ports → V
  source : V
  target : V

noncomputable def Window.connected (w : Window V) :=
  FiniteLayout.connected w.base w.port w.source w.target

/-- Model-specific inputs: finite marginals of the product measure and an
    equivalence of events in each realization identifying the first exit. -/
structure Restriction {Ω S V R : Type} [LE R] [Add R] [OfNat R 0] [OfNat R 1]
    (μ : Probability Ω R) (embed : Rat → R) (edges : Ω → S → S → Prop)
    (origin : S) (balls : Nat → List S) (windows : Nat → Window V)
    (law : List (State Ports)) where
  read : Nat → Ω → List (State Ports)
  cylinder : ∀ n (f : List (State Ports) → Bool),
    μ.measurable (fun ω => f (read n ω) = true) ∧
    μ.mass (fun ω => f (read n ω) = true) =
      embed (probability (List.replicate (windows n).cells law) f)
  firstExit : ∀ n ω, Exhaustion.ReachesOutside (edges ω) origin (balls n) ↔
    (windows n).connected (read n ω) = true

private theorem box_events {Ω S V R : Type} [LE R] [Add R] [OfNat R 0] [OfNat R 1]
    {μ : Probability Ω R} {embed : Rat → R} {edges : Ω → S → S → Prop}
    {origin : S} {balls : Nat → List S} {windows : Nat → Window V} {law : List (State Ports)}
    (h : Restriction μ embed edges origin balls windows law) (n : Nat) :
    μ.measurable (fun ω => Exhaustion.ReachesOutside (edges ω) origin (balls n)) ∧
    μ.mass (fun ω => Exhaustion.ReachesOutside (edges ω) origin (balls n)) =
      embed (probability (List.replicate (windows n).cells law) (windows n).connected) := by
  have eq : (fun ω => Exhaustion.ReachesOutside (edges ω) origin (balls n)) =
      fun ω => (windows n).connected (h.read n ω) = true :=
    funext fun ω => propext (h.firstExit n ω)
  rw [eq]
  exact h.cylinder n (windows n).connected

/-- Infinite one-arm order for any two product models realizing the certified
    cells in the same windows. The certificate and finite-layout theorem supply
    the comparisons for every window. No numerical/order premise is required. -/
theorem certified_infinite_order {Ω Γ S V R : Type} [LE R] [Add R] [OfNat R 0] [OfNat R 1]
    [MassScalars R] (q : TestCase) (μ : Probability Ω R) (ν : Probability Γ R)
    (embed : Rat → R) (monotone : ∀ {a b}, a ≤ b → embed a ≤ embed b)
    (e : Ω → S → S → Prop) (f : Γ → S → S → Prop) (origin : S)
    (balls : Nat → List S) (grow : ∀ m n, m ≤ n → ∀ x, x ∈ balls m → x ∈ balls n)
    (cover : ∀ x : S, ∃ n, x ∈ balls n) (windows : Nat → Window V)
    (lowModel : Restriction μ embed e origin balls windows (verifiedTile q).m)
    (highModel : Restriction ν embed f origin balls windows (verifiedTile q).k) :
    μ.mass (fun ω => Exhaustion.InfiniteComponent (e ω) origin) ≤
      ν.mass (fun ω => Exhaustion.InfiniteComponent (f ω) origin) := by
  apply compare_infinite_components μ ν e f origin balls grow cover
  · exact fun n => (box_events lowModel n).1
  · exact fun n => (box_events highModel n).1
  · intro n
    rw [(box_events lowModel n).2, (box_events highModel n).2]
    exact monotone (FiniteLayout.finite_flower_connectivity q (windows n).cells (windows n).base
      (windows n).port (windows n).source (windows n).target)

end InfiniteComparison
