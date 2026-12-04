import Exhaustion

/-!
Countable additivity is expressed in its order form for nonnegative masses:
the mass of a disjoint countable union is the least upper bound of its finite
partial sums. No topology, limits, infinite-component probabilities or
continuity assumptions occur in the measure interface. The value type may be
the real numbers with their usual order and addition. This file does not
construct product measures.
-/

namespace MeasureExhaustion

abbrev Event (Ω : Type u) := Ω → Prop

def complement (A : Event Ω) : Event Ω := fun x => ¬ A x
def union (A B : Event Ω) : Event Ω := fun x => A x ∨ B x
def countableUnion (D : Nat → Event Ω) : Event Ω := fun x => ∃ n, D n x
def countableInter (A : Nat → Event Ω) : Event Ω := fun x => ∀ n, A n x
def Disjoint (A B : Event Ω) := ∀ x, A x → B x → False
def Increasing (A : Nat → Event Ω) := ∀ n x, A n x → A (n+1) x
def Decreasing (A : Nat → Event Ω) := ∀ n x, A (n+1) x → A n x

def partialSum {R : Type v} [Add R] [OfNat R 0] (v : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => partialSum v n + v n

/-- The order characterization of the sum of a series of nonnegative masses. -/
structure IsSup {R : Type v} [LE R] (seq : Nat → R) (value : R) : Prop where
  bound : ∀ n, seq n ≤ value
  least : ∀ bound, (∀ n, seq n ≤ bound) → value ≤ bound

/-- Scalar laws used below. They hold in any linearly ordered additive
commutative group, in particular the reals; no completeness axiom is needed. -/
class MassScalars (R : Type v) [LE R] [Add R] [OfNat R 0] where
  refl : ∀ a : R, a ≤ a
  trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  antisymm : ∀ {a b : R}, a ≤ b → b ≤ a → a = b
  add_zero : ∀ a : R, a + 0 = a
  zero_add : ∀ a : R, 0 + a = a
  add_comm : ∀ a b : R, a + b = b + a
  add_le_add_right_iff : ∀ a b c : R, a + c ≤ b + c ↔ a ≤ b

variable {Ω : Type u} {Γ : Type w} {R : Type v}
variable [LE R] [Add R] [OfNat R 0] [OfNat R 1] [MassScalars R]

/-- A probability measure on a sigma algebra of events. Finite closure is
included for convenience. The only axiom for sums of measures is sigmaAdd. -/
structure Probability (Ω : Type u) (R : Type v) [LE R] [Add R] [OfNat R 0] [OfNat R 1] where
  measurable : Event Ω → Prop
  mass : Event Ω → R
  emptyMeas : measurable (fun _ => False)
  complMeas : ∀ {A}, measurable A → measurable (complement A)
  unionMeas : ∀ {A B}, measurable A → measurable B → measurable (union A B)
  diffMeas : ∀ {A B}, measurable A → measurable B → measurable (fun x => A x ∧ ¬ B x)
  seqMeas : ∀ {D : Nat → Event Ω}, (∀ i, measurable (D i)) → measurable (countableUnion D)
  emptyMass : mass (fun _ => False) = 0
  unitMass : mass (fun _ => True) = 1
  nonneg : ∀ {A}, measurable A → (0 : R) ≤ mass A
  sigmaAdd : ∀ (D : Nat → Event Ω), (∀ i, measurable (D i)) →
    (∀ i j, i ≠ j → Disjoint (D i) (D j)) →
    IsSup (partialSum (fun i => mass (D i))) (mass (countableUnion D))

private theorem event_ext {A B : Event Ω} (h : ∀ x, A x ↔ B x) : A = B :=
  funext fun x => propext (h x)

private def pairEvents (A B : Event Ω) : Nat → Event Ω
  | 0 => A
  | 1 => B
  | _+2 => fun _ => False

/-- Finite additivity follows from the series for A, B, ∅, ∅, ... . -/
theorem add_disjoint (μ : Probability Ω R) {A B : Event Ω}
    (ma : μ.measurable A) (mb : μ.measurable B) (hd : Disjoint A B) :
    μ.mass (union A B) = μ.mass A + μ.mass B := by
  let D := pairEvents A B
  have md : ∀ n, μ.measurable (D n) := by
    intro n
    cases n with
    | zero => exact ma
    | succ n => cases n with
      | zero => exact mb
      | succ _ => exact μ.emptyMeas
  have dd : ∀ i j, i ≠ j → Disjoint (D i) (D j) := by
    intro i j hij x hx hy
    match i, j with
    | 0, 0 | 1, 1 => exact hij rfl
    | 0, 1 => exact hd x hx hy
    | 1, 0 => exact hd x hy hx
    | _+2, _ => exact hx
    | _, _+2 => exact hy
  have unions : countableUnion D = union A B := by
    apply event_ext
    intro x
    constructor
    · rintro ⟨n, hn⟩
      match n with
      | 0 => exact Or.inl hn
      | 1 => exact Or.inr hn
      | _+2 => exact hn.elim
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  let v := fun n => μ.mass (D n)
  have stable : ∀ n, partialSum v (n + 2) = μ.mass A + μ.mass B := by
    intro n
    induction n with
    | zero => exact congrArg (· + μ.mass B) (MassScalars.zero_add (μ.mass A))
    | succ n ih =>
      change partialSum v (n+2) + μ.mass (fun _ => False) = _
      rw [ih, μ.emptyMass, MassScalars.add_zero]
  have sup := μ.sigmaAdd D md dd
  rw [unions] at sup
  apply MassScalars.antisymm
  · apply sup.least
    intro n
    match n with
    | 0 =>
      have ax := μ.nonneg ma
      have bx := (MassScalars.add_le_add_right_iff _ _ (μ.mass A)).mpr (μ.nonneg mb)
      rw [MassScalars.zero_add, MassScalars.add_comm (μ.mass B)] at bx
      exact MassScalars.trans ax bx
    | 1 =>
      change 0 + μ.mass A ≤ _
      rw [MassScalars.zero_add, MassScalars.add_comm (μ.mass A) (μ.mass B)]
      have h := (MassScalars.add_le_add_right_iff _ _ (μ.mass A)).mpr (μ.nonneg mb)
      simpa only [MassScalars.zero_add] using h
    | n+2 => exact (stable n) ▸ MassScalars.refl _
  · have h := sup.bound 2
    change partialSum v 2 ≤ _ at h
    rwa [stable 0] at h

private def increments (A : Nat → Event Ω) : Nat → Event Ω
  | 0 => A 0
  | n+1 => fun x => A (n+1) x ∧ ¬ A n x

private theorem incr_subset {A : Nat → Event Ω} (grow : Increasing A)
    {i j : Nat} (hij : i ≤ j) (x : Ω) (h : A i x) : A j x := by
  induction hij with
  | refl => exact h
  | step _ ih => exact grow _ x ih

private theorem increment_in (A : Nat → Event Ω) (i : Nat) (x : Ω)
    (h : increments A i x) : A i x := by
  cases i with
  | zero => exact h
  | succ _ => exact h.1

private theorem disjoint_increments {A : Nat → Event Ω} (grow : Increasing A)
    {i j : Nat} (hij : i < j) : Disjoint (increments A i) (increments A j) := by
  intro x hi hj
  cases j with
  | zero => omega
  | succ k => exact hj.2 (incr_subset grow (by omega) x (increment_in A i x hi))

/-- Increasing unions are suprema, by the countable disjoint decomposition into
first-entry events. This is a theorem, not a measure axiom. -/
theorem continuity_below (μ : Probability Ω R) (A : Nat → Event Ω)
    (meas : ∀ n, μ.measurable (A n)) (grow : Increasing A) :
    IsSup (fun n => μ.mass (A n)) (μ.mass (countableUnion A)) := by
  classical
  let D := increments A
  have md : ∀ n, μ.measurable (D n) := by
    intro n
    cases n with
    | zero => exact meas 0
    | succ k => exact μ.diffMeas (meas _) (meas k)
  have dd : ∀ i j, i ≠ j → Disjoint (D i) (D j) := by
    intro i j hij x hi hj
    by_cases h : i < j
    · exact disjoint_increments grow h x hi hj
    · exact disjoint_increments grow (i := j) (j := i) (by omega) x hj hi
  have unions : countableUnion D = countableUnion A := by
    apply event_ext
    intro x
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, increment_in A n x hn⟩
    · rintro ⟨n, hn⟩
      induction n with
      | zero => exact ⟨0, hn⟩
      | succ k ih =>
        by_cases hk : A k x
        · exact ih hk
        · exact ⟨k+1, hn, hk⟩
  have prefix_mass : ∀ n, partialSum (fun i => μ.mass (D i)) (n+1) = μ.mass (A n) := by
    intro n
    induction n with
    | zero => exact MassScalars.zero_add _
    | succ k ih =>
      change partialSum (fun i => μ.mass (D i)) (k+1) + μ.mass (D (k+1)) = _
      rw [ih, ← add_disjoint μ (meas k) (md (k+1)) (fun _ h hd => hd.2 h)]
      apply congrArg μ.mass
      apply event_ext
      intro x
      constructor
      · rintro (h | h)
        · exact grow k x h
        · exact h.1
      · intro h
        by_cases hx : A k x
        · exact Or.inl hx
        · exact Or.inr ⟨h, hx⟩
  have sup := μ.sigmaAdd D md dd
  rw [unions] at sup
  constructor
  · intro n
    exact (prefix_mass n) ▸ sup.bound (n+1)
  · intro b hb
    apply sup.least
    intro n
    cases n with
    | zero => exact MassScalars.trans (μ.nonneg (meas 0)) (hb 0)
    | succ k => exact (prefix_mass k) ▸ hb k

private theorem complement_sum (μ : Probability Ω R) {A : Event Ω} (ma : μ.measurable A) :
    μ.mass A + μ.mass (complement A) = 1 := by
  classical
  rw [← add_disjoint μ ma (μ.complMeas ma) (fun _ h hn => hn h)]
  have h : union A (complement A) = fun _ => True := by
    apply event_ext
    intro x
    exact ⟨fun _ => trivial, fun _ => Classical.em (A x)⟩
  rw [h, μ.unitMass]

omit [OfNat R 1] in
private theorem reverse_sums {a b c d : R} (sum : a+c = b+d) (ab : a ≤ b) : d ≤ c := by
  apply (MassScalars.add_le_add_right_iff _ _ b).mp
  rw [MassScalars.add_comm d b, ← sum, MassScalars.add_comm c b]
  exact (MassScalars.add_le_add_right_iff _ _ c).mpr ab

private theorem union_complements (A : Nat → Event Ω) :
    countableUnion (fun n => complement (A n)) = complement (countableInter A) := by
  classical
  apply event_ext
  intro x
  simp only [countableUnion, complement, countableInter, Classical.not_forall]

omit [MassScalars R] in
private theorem inter_meas (μ : Probability Ω R) (A : Nat → Event Ω)
    (ma : ∀ n, μ.measurable (A n)) : μ.measurable (countableInter A) := by
  classical
  have h := μ.complMeas (μ.seqMeas (fun n => μ.complMeas (ma n)))
  rw [union_complements] at h
  have twice : complement (complement (countableInter A)) = countableInter A :=
    event_ext (fun x => Classical.not_not)
  exact twice ▸ h

/-- Comparing every event of two decreasing exhaustions compares their
intersections, even when the two measures live on different sample spaces. -/
theorem compare_decreasing (μ : Probability Ω R) (ν : Probability Γ R)
    (A : Nat → Event Ω) (B : Nat → Event Γ)
    (ma : ∀ n, μ.measurable (A n)) (mb : ∀ n, ν.measurable (B n))
    (da : Decreasing A) (db : Decreasing B)
    (compare : ∀ n, μ.mass (A n) ≤ ν.mass (B n)) :
    μ.mass (countableInter A) ≤ ν.mass (countableInter B) := by
  have sa := continuity_below μ (fun n => complement (A n)) (fun n => μ.complMeas (ma n))
    (fun n x hx h => hx (da n x h))
  have sb := continuity_below ν (fun n => complement (B n)) (fun n => ν.complMeas (mb n))
    (fun n x hx h => hx (db n x h))
  rw [union_complements] at sa sb
  have hc : ν.mass (complement (countableInter B)) ≤ μ.mass (complement (countableInter A)) :=
    sb.least _ (fun n => MassScalars.trans (reverse_sums
      ((complement_sum μ (ma n)).trans (complement_sum ν (mb n)).symm) (compare n)) (sa.bound n))
  apply reverse_sums (a := ν.mass (complement (countableInter B)))
    (b := μ.mass (complement (countableInter A))) _ hc
  rw [MassScalars.add_comm (ν.mass _), MassScalars.add_comm (μ.mass _),
    complement_sum ν (inter_meas ν B mb), complement_sum μ (inter_meas μ A ma)]

/-- Comparison for the actual events that the root components are infinite.
Finite one-arm order is the input; no bound on an infinite event is assumed. -/
theorem compare_infinite_components {V : Type} (μ : Probability Ω R) (ν : Probability Γ R)
    (e : Ω → V → V → Prop) (f : Γ → V → V → Prop) (o : V) (balls : Nat → List V)
    (grow : ∀ m n, m ≤ n → ∀ x, x ∈ balls m → x ∈ balls n)
    (cover : ∀ x : V, ∃ n, x ∈ balls n)
    (me : ∀ n, μ.measurable (fun w => Exhaustion.ReachesOutside (e w) o (balls n)))
    (mf : ∀ n, ν.measurable (fun w => Exhaustion.ReachesOutside (f w) o (balls n)))
    (cmp : ∀ n, μ.mass (fun w => Exhaustion.ReachesOutside (e w) o (balls n)) ≤
      ν.mass (fun w => Exhaustion.ReachesOutside (f w) o (balls n))) :
    μ.mass (fun w => Exhaustion.InfiniteComponent (e w) o) ≤
      ν.mass (fun w => Exhaustion.InfiniteComponent (f w) o) := by
  let A : Nat → Event Ω := fun n w => Exhaustion.ReachesOutside (e w) o (balls n)
  let B : Nat → Event Γ := fun n w => Exhaustion.ReachesOutside (f w) o (balls n)
  have dec {edge : V → V → Prop} {n : Nat} :
      Exhaustion.ReachesOutside edge o (balls (n+1)) → Exhaustion.ReachesOutside edge o (balls n) := by
    rintro ⟨x, path, out⟩
    exact ⟨x, path, fun hin => out (grow n (n+1) (by omega) x hin)⟩
  have ha : countableInter A = fun w => Exhaustion.InfiniteComponent (e w) o :=
    event_ext (fun w => Exhaustion.outside_all_balls_iff_infinite (e w) o balls grow cover)
  have hb : countableInter B = fun w => Exhaustion.InfiniteComponent (f w) o :=
    event_ext (fun w => Exhaustion.outside_all_balls_iff_infinite (f w) o balls grow cover)
  rw [← ha, ← hb]
  exact compare_decreasing μ ν A B me mf (fun _ _ => dec) (fun _ _ => dec) cmp

end MeasureExhaustion
