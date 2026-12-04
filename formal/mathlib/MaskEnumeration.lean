import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import PhysicalCells

/-! A physical mask indexed in the order of the cell's bond list. -/
namespace MaskEnumeration

open BondLaw Certificate
open scoped BigOperators

def ends {n : Nat} (edge : VertexEdge n) : Fin n × Fin n := (edge.1,edge.2.1)

def chosen {n : Nat} (edges : List (VertexEdge n)) (b : Fin edges.length → Bool) :=
  ((List.finRange edges.length).filter b).map (fun i => ends (edges.get i))

def weight {m : Nat} (p : Nat) (b : Fin m → Bool) : Nat :=
  ∏ i, if b i then p else unitDen-p

private theorem choose_cons {n : Nat} (e : VertexEdge n) (edges : List (VertexEdge n))
    (bit : Bool) (b : Fin edges.length → Bool) :
    chosen (e::edges) (Fin.cons bit b) = (if bit then [ends e] else []) ++ chosen edges b := by
  cases bit <;> simp [chosen, List.finRange_succ, List.filter_map, Function.comp_def]

private theorem weight_cons {m : Nat} (p : Nat) (bit : Bool) (b : Fin m → Bool) :
    weight p (Fin.cons bit b) = (if bit then p else unitDen-p) * weight p b := by
  simp [weight, Fin.prod_univ_succ]

private theorem split_cube {m : Nat} (F : (Fin (m+1) → Bool) → Nat) :
    ∑ b, F b = (∑ b : Fin m → Bool, F (Fin.cons false b)) +
      (∑ b : Fin m → Bool, F (Fin.cons true b)) := by
  let e := Fin.consEquiv (fun _ : Fin (m+1) => Bool)
  rw [← e.sum_comp F, Fintype.sum_prod_type]
  simp [e, Fin.consEquiv, add_comm]

/-- Every multiplicity is the product of the open and closed bond weights in
    that mask. Edges are kept in their input order, including at all leaves. -/
theorem mask_sum {n : Nat} (es : List (VertexEdge n)) (p : Nat)
    (uniform : ∀ e ∈ es, e.2.2 = p) (acc : List (Fin n × Fin n))
    (test : List (Fin n × Fin n) → Nat) :
    graphMaskSum es acc test =
      ∑ b : Fin es.length → Bool, weight p b * test (acc ++ chosen es b) := by
  induction es generalizing acc with
  | nil => simp [graphMaskSum, chosen, weight]
  | cons e es ih =>
    obtain ⟨a,z,t⟩ := e
    have eq := uniform _ (.head _)
    change t = p at eq
    subst t
    have rest := fun e (h : e ∈ es) => uniform e (List.mem_cons_of_mem _ h)
    rw [graphMaskSum, ih rest acc, ih rest (acc ++ [(a,z)])]
    refine Eq.trans ?_ (split_cube (m := es.length) (fun b => weight p b * test (acc ++ chosen ((a,z,p) :: es) b))).symm
    simp only [choose_cons, weight_cons, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      List.append_assoc, List.singleton_append, ends]
    simp [Finset.mul_sum, Nat.mul_assoc]

end MaskEnumeration
