import BondLaw
import VerifiedCell

/-! Observable equality between the certificate's tickets and the original
18 independent Bernoulli bond choices in each physical cell. -/
namespace PhysicalCells

open Certificate VerifiedCell BondLaw ProductComparison TwoTerminal

private theorem kagome_bounds (p : Nat) :
    ∀ e ∈ CellBonds.kagomeEdges p, e.1 < 12 ∧ e.2.1 < 12 := by
  have h : (CellBonds.kagomeEdges p).all
      (fun e => decide (e.1 < 12 ∧ e.2.1 < 12)) = true := by
    rfl
  exact fun e he => of_decide_eq_true (List.all_eq_true.mp h e he)

private theorem martini_bounds (s t : Nat) :
    ∀ e ∈ CellBonds.martiniEdges s t, e.1 < 15 ∧ e.2.1 < 15 := by
  have h : (CellBonds.martiniEdges s t).all
      (fun e => decide (e.1 < 15 ∧ e.2.1 < 15)) = true := by
    rfl
  exact fun e he => of_decide_eq_true (List.all_eq_true.mp h e he)

abbrev Test := NetworkComparison.State Ports → Nat

/-- Numerator obtained by enumerating the 18 bonds of the Kagome cell. -/
def kagomeNumerator (p : Nat) (test : Test) : Nat :=
  graphMaskSum (boundedEdges _ (kagome_bounds p)) [] (fun es => test (fun i j =>
    Walk (WiringSemantics.chosenEdge es) (i.castLE (by decide)) (j.castLE (by decide))))

/-- Numerator obtained by enumerating the 18 bonds of the Martini cell. -/
def martiniNumerator (s t : Nat) (test : Test) : Nat :=
  graphMaskSum (boundedEdges _ (martini_bounds s t)) [] (fun es => test (fun i j =>
    Walk (WiringSemantics.chosenEdge es) (i.castLE (by decide)) (j.castLE (by decide))))

theorem kagomeLaw_physical (p : Nat) (test : Test) :
    observe (kagomeLaw p) (fun key => test (relation key)) = kagomeNumerator p test := by
  unfold kagomeLaw
  exact restricted_graph_distribution (by decide) _ (kagome_bounds p) test

theorem martiniLaw_physical (s t : Nat) (test : Test) :
    observe (martiniLaw s t) (fun key => test (relation key)) = martiniNumerator s t test := by
  unfold martiniLaw
  exact restricted_graph_distribution (by decide) _ (martini_bounds s t) test

private theorem ticket_observation (rows : List Row) (weight : Row → Nat) (test : Test) :
    ticketSum (tickets rows weight) test =
      (rows.map (fun r => weight r * test (relation r.labels))).sum := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    simp only [tickets, List.flatMap_cons, ticketSum, List.map_append, List.map_replicate,
      List.sum_append, List.sum_replicate_nat, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

private theorem perm_of_inclusion {α : Type} [DecidableEq α] (xs ys : List α)
    (nx : xs.Nodup) (len : xs.length = ys.length) (sub : ∀ a ∈ xs, a ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have h : ys = [] := List.length_eq_zero_iff.mp len.symm
    subst ys
    exact List.Perm.nil
  | cons x xs ih =>
    have hx : x ∈ ys := sub x List.mem_cons_self
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨hx, ih (ys.erase x) (List.nodup_cons.mp nx).2 ?_ ?_⟩
    · rw [List.length_erase_of_mem hx]
      simp only [List.length_cons] at len
      omega
    · intro y hy
      have ne : y ≠ x := fun eq => (List.nodup_cons.mp nx).1 (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub y (List.mem_cons_of_mem _ hy))

private theorem observe_keys (m : Mass) (f : Labels → Nat) :
    observe m f = (m.keys.map (fun lab => m.getD lab 0 * f lab)).sum := by
  rw [← Std.HashMap.map_fst_toList_eq_keys, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨lab,v⟩ mem
  have entry := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem
  have hm := (Std.HashMap.getElem?_eq_some_iff.mp entry).choose
  have eq := (Std.HashMap.getElem?_eq_some_getD (fallback := 0) hm).symm.trans entry
  exact congrArg (fun t => t * f lab) (Option.some.inj eq).symm

private theorem support_permutation (k m : Mass) (size : k.size = m.size)
    (common : ∀ r ∈ k.toList, m.contains r.1 = true) : k.keys.Perm m.keys := by
  apply perm_of_inclusion _ _ Std.HashMap.nodup_keys
  · simpa only [Std.HashMap.length_keys] using size
  · intro lab mem
    have hk : lab ∈ k := Std.HashMap.mem_keys.mp mem
    have listed : (lab, k.getD lab 0) ∈ k.toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (Std.HashMap.getElem?_eq_some_getD hk)
    exact Std.HashMap.mem_keys.mpr (common _ listed)

private theorem keys_perm {pt : Point} (good : (certificate pt).normalised = true) :
    (kagomeLaw pt.p).keys.Perm (martiniLaw pt.s pt.t).keys := by
  change (((rowsAt pt).map Row.lowWeight).sum == cellDen && _ && _ && _ && _) = true at good
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at good
  apply support_permutation _ _ good.1.2
  rintro ⟨lab,v⟩ hv
  exact good.2 _ hv

private theorem reweight (k m : Mass) (perm : k.keys.Perm m.keys) (f : Labels → Nat) :
    (k.toList.map (fun row => m.getD row.1 0 * f row.1)).sum = observe m f := by
  rw [observe_keys]
  have h := (perm.map (fun lab => m.getD lab 0 * f lab)).sum_nat
  rw [← Std.HashMap.map_fst_toList_eq_keys (m := k), List.map_map] at h
  exact h

private theorem verified_good (q : TestCase) : (certificate (testPoint q)).normalised = true := by
  cases q <;> simp only [testPoint, milestoneReport, upperReport, lowerReport,
    upperWitnessReport, lowerWitnessReport]

private theorem joint_observations (pt : Point) (k m : Mass) (perm : k.keys.Perm m.keys) (test : Test) :
    (ticketSum (tickets (jointRows pt k m) Row.lowWeight) test,
     ticketSum (tickets (jointRows pt k m) Row.highWeight) test) =
     (if pt.upper then
       (observe m (fun lab => test (relation lab)), observe k (fun lab => test (relation lab)))
      else
       (observe k (fun lab => test (relation lab)), observe m (fun lab => test (relation lab)))) := by
  rw [ticket_observation, ticket_observation]
  let f := fun lab => test (relation lab)
  have h := reweight k m perm f
  cases flag : pt.upper <;> simp only [jointRows, flag, Bool.false_eq_true, ↓reduceIte,
    List.map_map, Function.comp_def] <;> first | exact Prod.ext rfl h | exact Prod.ext h rfl

/-- At each verified parameter triple the low and high ticket laws are the
physical cell laws in the indicated order, for every observable of the
entire six-terminal connectivity relation. Taking a zero-one observable
and dividing by cellDen gives the corresponding probabilities. -/
theorem verifiedTile_physical (q : TestCase) (test : Test) :
    (ticketSum (verifiedTile q).m test, ticketSum (verifiedTile q).k test) =
      (if (testPoint q).upper then
        (martiniNumerator (testPoint q).s (testPoint q).t test, kagomeNumerator (testPoint q).p test)
      else
        (kagomeNumerator (testPoint q).p test, martiniNumerator (testPoint q).s (testPoint q).t test)) := by
  simp only [verifiedTile, cellAt, rowsAt]
  rw [joint_observations _ _ _ (keys_perm (verified_good q)), kagomeLaw_physical, martiniLaw_physical]

end PhysicalCells
