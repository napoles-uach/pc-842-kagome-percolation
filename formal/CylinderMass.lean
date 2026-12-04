import KagomeWindows

/-! Elementary coordinate cylinders determine all finite-box observables. -/
namespace CylinderMass

open ProductComparison MeasureExhaustion VerifiedCell NetworkComparison KagomeWindows

noncomputable def countWhere (xs : List α) (p : α → Prop) : Nat := by
  classical
  exact (xs.map (fun x => if p x then 1 else 0)).sum

private theorem count_congr (xs : List α) {p q : α → Prop}
    (agree : ∀ x ∈ xs, p x ↔ q x) : countWhere xs p = countWhere xs q := by
  classical
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  rw [propext (agree x hx)]

private theorem count_cons (x : α) (xs : List α) (p : α → Prop) :
    countWhere (x :: xs) p = (@ite _ (p x) (Classical.propDecidable _) 1 0) + countWhere xs p := by
  classical
  simp only [countWhere, List.map_cons, List.sum_cons]

private theorem count_false (xs : List α) : countWhere xs (fun _ => False) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [count_cons, ih]

private theorem count_union (xs : List α) (p q : α → Prop)
    (disj : ∀ x, p x → q x → False) :
    countWhere xs (fun x => p x ∨ q x) = countWhere xs p + countWhere xs q := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [count_cons, count_cons, count_cons]
    by_cases hp : p x
    · have hq : ¬ q x := disj x hp
      simp [hp, hq, ih, Nat.add_assoc]
    · by_cases hq : q x <;> simp [hp, hq, ih] <;> omega

private theorem sets_equal {p q : α → Prop} (h : ∀ x, p x ↔ q x) : p = q :=
  funext fun x => propext (h x)

/-- A finite union argument. The distinct point outcomes need only be covered
by keys. The list may contain duplicates, which the proof handles by disjoint
decomposition. The reference list uses multiplicity for rational weights. -/
theorem finite_observables_from_atoms {Ω α R : Type} [LE R] [Add R] [OfNat R 0] [OfNat R 1]
    [MassScalars R] (μ : Probability Ω R) (read : Ω → α) (keys reference : List α)
    (cover : ∀ w, read w ∈ keys) (refCover : ∀ x ∈ reference, x ∈ keys)
    (scale : Nat → R) (zero : scale 0 = 0) (add : ∀ a b, scale (a+b) = scale a + scale b)
    (atoms : ∀ x ∈ keys, μ.measurable (fun w => read w = x) ∧
      μ.mass (fun w => read w = x) = scale (countWhere reference (· = x)))
    (p : α → Prop) :
    μ.measurable (fun w => p (read w)) ∧
    μ.mass (fun w => p (read w)) = scale (countWhere reference p) := by
  classical
  have finite (xs : List α) (sub : ∀ x ∈ xs, x ∈ keys) (f : α → Prop) :
      μ.measurable (fun w => f (read w) ∧ read w ∈ xs) ∧
      μ.mass (fun w => f (read w) ∧ read w ∈ xs) =
        scale (countWhere reference (fun x => f x ∧ x ∈ xs)) := by
    induction xs generalizing f with
    | nil => simpa only [List.not_mem_nil, and_false, count_false, zero] using
        And.intro μ.emptyMeas μ.emptyMass
    | cons a xs ih =>
      have sub' := fun x hx => sub x (List.mem_cons_of_mem a hx)
      by_cases ha : f a
      · let tail := fun x => (f x ∧ x ≠ a) ∧ x ∈ xs
        have eq : (fun x => f x ∧ x ∈ a :: xs) = fun x => x = a ∨ tail x := by
          apply sets_equal
          intro x
          by_cases same : x = a <;> simp [same, ha, tail]
        have eqw := congrArg (fun g : α → Prop => fun w => g (read w)) eq
        change (fun w => f (read w) ∧ read w ∈ a :: xs) = union (fun w => read w = a)
          (fun w => tail (read w)) at eqw
        have disj : ∀ x, x = a → tail x → False := fun _ eq' h => h.1.2 eq'
        obtain ⟨measA, massA⟩ := atoms a (sub a List.mem_cons_self)
        obtain ⟨measT, massT⟩ := ih sub' (fun x => f x ∧ x ≠ a)
        rw [eqw, eq, count_union reference _ _ disj, add]
        exact ⟨μ.unionMeas measA measT, (add_disjoint μ measA measT
          (fun w => disj (read w))).trans (by rw [massA, massT])⟩
      · have eq : (fun x => f x ∧ x ∈ a :: xs) = fun x => f x ∧ x ∈ xs := by
          apply sets_equal
          intro x
          by_cases same : x = a <;> simp [same, ha]
        have eqw := congrArg (fun g : α → Prop => fun w => g (read w)) eq
        change (fun w => f (read w) ∧ read w ∈ a :: xs) = (fun w => f (read w) ∧ read w ∈ xs) at eqw
        rw [eqw, eq]
        exact ih sub' f
  have h := finite keys (fun _ x => x) p
  have eqw : (fun w => p (read w) ∧ read w ∈ keys) = fun w => p (read w) :=
    sets_equal fun w => and_iff_left (cover w)
  have eqc := count_congr reference (p := fun x => p x ∧ x ∈ keys) (q := p)
    (fun x hx => and_iff_left (refCover x hx))
  rwa [eqw, eqc] at h

/-- Cartesian product of ticket lists. Multiple tickets can produce the same
tuple of observable cell states. -/
def worlds : List (List α) → List (List α)
  | [] => [[]]
  | law :: rest => law.flatMap (fun x => (worlds rest).map (x :: ·))

private theorem sumWorlds (laws : List (List α)) (f : List α → Nat) :
    productSum laws f = ((worlds laws).map f).sum := by
  induction laws generalizing f with
  | nil => simp [productSum, worlds]
  | cons law rest ih =>
    simp only [productSum, worlds, List.map_flatMap, List.map_map]
    change ((law.map (fun x => productSum rest (fun xs => f (x :: xs)))).sum) = _
    induction law with
    | nil => rfl
    | cons x law ih' =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append]
      rw [ih', ih]
      rfl

private theorem world_length {laws : List (List α)} {xs : List α} (h : xs ∈ worlds laws) :
    xs.length = laws.length := by
  induction laws generalizing xs with
  | nil => simpa [worlds] using h
  | cons x rest ih =>
    rcases List.mem_flatMap.mp h with ⟨a,_,hs⟩
    rcases List.mem_map.mp hs with ⟨r,hr,rfl⟩
    simp [ih hr]

private def subsets : List α → List (List α)
  | [] => [[]]
  | x :: xs => subsets xs ++ (subsets xs).map (x :: ·)

private theorem filter_subset (xs : List α) (p : α → Bool) : xs.filter p ∈ subsets xs := by
  induction xs with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    cases h : p x <;> simp [subsets, h, ih]

private def pairs : List (Ports × Ports) := (List.finRange 6).flatMap fun i => (List.finRange 6).map (i, ·)

private noncomputable def relations : List (State Ports) :=
  (subsets pairs).map (fun es i j => (i,j) ∈ es)

private theorem all_relations (s : State Ports) : s ∈ relations := by
  classical
  let p := fun e : Ports × Ports => decide (s e.1 e.2)
  apply List.mem_map.mpr
  refine ⟨pairs.filter p, filter_subset pairs p, ?_⟩
  funext i j
  apply propext
  simp [p, pairs]

private theorem words_cover {α : Type} (alphabet : List α) (cover : ∀ x, x ∈ alphabet)
    (row : List α) : row ∈ worlds (List.replicate row.length alphabet) := by
  induction row with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    rw [List.length_cons, List.replicate_succ, worlds]
    exact List.mem_flatMap.mpr ⟨x, cover x, List.mem_map.mpr ⟨xs, ih, rfl⟩⟩

private theorem counts_as_sum (laws : List (List α)) (f : List α → Bool) :
    productSum laws (indicator f) = countWhere (worlds laws) (fun xs => f xs = true) := by
  classical
  rw [sumWorlds]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  cases hx : f x <;> simp [indicator, hx]

/-- Only the probability of each exact tuple is specified. Length-matching
tuples with zero probability are included. -/
def Elementary {Ω R : Type} [LE R] [Add R] [OfNat R 0] [OfNat R 1]
    (μ : Probability Ω R) (embed : Rat → R) (sample : Ω → Sample) (law : List (State Ports)) : Prop :=
  ∀ n (xs : List (State Ports)), xs.length = (centers n).length →
    μ.measurable (fun w => read n (sample w) = xs) ∧
    μ.mass (fun w => read n (sample w) = xs) =
      embed ((countWhere (worlds (List.replicate xs.length law)) (· = xs) : Rat) /
        (totalTickets (List.replicate xs.length law) : Rat))

/-- Finite additivity promotes the elementary equalities to all Boolean
observables. The rational embedding only needs to preserve addition and zero. -/
theorem cylinders_from_elementary {Ω R : Type} [LE R] [Add R] [OfNat R 0] [OfNat R 1]
    [MassScalars R] (μ : Probability Ω R) (embed : Rat → R) (emb0 : embed 0 = 0)
    (embAdd : ∀ x y, embed (x+y) = embed x + embed y) (sample : Ω → Sample)
    (law : List (State Ports)) (ha : Elementary μ embed sample law) : Cylinders μ embed sample law := by
  intro n f
  let k := (centers n).length
  let keys := worlds (List.replicate k relations)
  let ls := List.replicate k law
  let ref := worlds ls
  let scale := fun z : Nat => embed ((z : Rat) / (totalTickets ls : Rat))
  have cover (xs : List (State Ports)) (h : xs.length = k) : xs ∈ keys := by
    simpa only [keys, ← h] using words_cover relations all_relations xs
  have hz : scale 0 = 0 := by simp [scale, Rat.div_def, emb0]
  have hadd (a b : Nat) : scale (a+b) = scale a + scale b := by
    simp [scale, Rat.div_def, Rat.natCast_add, Rat.add_mul, embAdd]
  have hm := finite_observables_from_atoms μ (fun w => read n (sample w)) keys ref
    (fun w => cover _ (by simp [KagomeWindows.read, k])) (fun x hx => cover x (by simpa [ls] using world_length hx))
    scale hz hadd (fun x hx => by
      have len : x.length = k := by simpa [keys] using world_length hx
      simpa only [len] using ha n x len) (fun xs => f xs = true)
  have cmp := counts_as_sum ls f
  refine ⟨hm.1, ?_⟩
  change _ = embed ((productSum ls (indicator f) : Rat) / (totalTickets ls : Rat))
  rw [cmp]
  exact hm.2

private theorem count_append (xs ys : List α) (pred : α → Prop) :
    countWhere (xs ++ ys) pred = countWhere xs pred + countWhere ys pred := by
  simp [countWhere, List.sum_append]

private theorem count_map (xs : List α) (f : α → β) (pred : β → Prop) :
    countWhere (xs.map f) pred = countWhere xs (fun x => pred (f x)) := by
  simp [countWhere, List.map_map, Function.comp_def]

private theorem prepend_count (law : List α) (tails : List (List α)) (v : α) (vs : List α) :
    countWhere (law.flatMap (fun x => tails.map (x :: ·))) (· = v :: vs) =
      countWhere law (· = v) * countWhere tails (· = vs) := by
  classical
  induction law with
  | nil => exact (Nat.zero_mul _).symm
  | cons x law ih =>
    rw [List.flatMap_cons, count_append, count_map, ih, count_cons, Nat.add_mul]
    by_cases eq : x = v
    · subst x
      simp only [↓reduceIte, Nat.one_mul]
      exact congrArg (· + _) (count_congr tails (p := fun t => v :: t = v :: vs)
        (q := fun t => t = vs) (fun t _ => by simp))
    · simp only [if_neg eq, Nat.zero_mul, Nat.zero_add]
      have impossible : (fun t => x :: t = v :: vs) = (fun _ => False) :=
        sets_equal fun t => by simp [eq]
      rw [impossible, count_false, Nat.zero_add]

/-- Probability of one cell state under the list of equally weighted tickets. -/
noncomputable def singleMass (law : List α) (v : α) : Rat :=
  (countWhere law (· = v) : Rat) / (law.length : Rat)

/-- Product of the individual state probabilities in a fully specified tuple. -/
noncomputable def iidWeight (law : List α) : List α → Rat
  | [] => 1
  | x :: xs => singleMass law x * iidWeight law xs

theorem iidWeight_eq_tuple_mass (law : List α) (xs : List α) :
    iidWeight law xs =
      (countWhere (worlds (List.replicate xs.length law)) (· = xs) : Rat) /
      (totalTickets (List.replicate xs.length law) : Rat) := by
  classical
  induction xs with
  | nil =>
    have h : countWhere ([[]] : List (List α)) (· = []) = 1 := by simp [countWhere]
    change 1 = (countWhere ([[]] : List (List α)) (· = []) : Rat) / 1
    rw [h, Rat.natCast_ofNat, Rat.div_def]
    exact (Rat.mul_inv_cancel 1 (by decide)).symm
  | cons v vs ih =>
    simp only [iidWeight, ih, singleMass, List.length_cons, List.replicate_succ, worlds,
      totalTickets, prepend_count, Rat.natCast_mul, Rat.div_def, Rat.inv_mul_rev]
    have leftComm (a b c : Rat) : a * (b * c) = b * (a * c) := by
      rw [← Rat.mul_assoc, Rat.mul_comm a b, Rat.mul_assoc]
    simp only [Rat.mul_assoc, Rat.mul_comm, leftComm]

/-- Standard independent cylinder assumption: the mass of each specified
tuple is the product of its one-cell masses. No other finite events are tested. -/
def IidAtoms {Ω R : Type} [LE R] [Add R] [OfNat R 0] [OfNat R 1]
    (μ : Probability Ω R) (embed : Rat → R) (sample : Ω → Sample) (law : List (State Ports)) : Prop :=
  ∀ n (xs : List (State Ports)), xs.length = (centers n).length →
    μ.measurable (fun w => read n (sample w) = xs) ∧
    μ.mass (fun w => read n (sample w) = xs) = embed (iidWeight law xs)

theorem cylinders_from_iid_atoms {Ω R : Type} [LE R] [Add R] [OfNat R 0] [OfNat R 1]
    [MassScalars R] (μ : Probability Ω R) (embed : Rat → R) (emb0 : embed 0 = 0)
    (embAdd : ∀ x y, embed (x+y) = embed x + embed y) (sample : Ω → Sample)
    (law : List (State Ports)) (atoms : IidAtoms μ embed sample law) : Cylinders μ embed sample law := by
  apply cylinders_from_elementary μ embed emb0 embAdd sample law
  intro n xs size
  simpa only [← iidWeight_eq_tuple_mass] using atoms n xs size

theorem coordinate_infinite_order_from_iid_atoms {Ω Γ R : Type} [LE R] [Add R] [OfNat R 0] [OfNat R 1]
    [MassScalars R] (q : TestCase) (μ : Probability Ω R) (ν : Probability Γ R)
    (embed : Rat → R) (mono : ∀ {a b}, a ≤ b → embed a ≤ embed b)
    (emb0 : embed 0 = 0) (embAdd : ∀ x y, embed (x+y) = embed x + embed y)
    (low : Ω → Sample) (high : Γ → Sample)
    (lo : IidAtoms μ embed low (verifiedTile q).m) (hi : IidAtoms ν embed high (verifiedTile q).k) :
    μ.mass (fun w => Exhaustion.InfiniteComponent (infiniteEdge (low w)) origin) ≤
      ν.mass (fun w => Exhaustion.InfiniteComponent (infiniteEdge (high w)) origin) :=
  coordinate_infinite_order q μ ν embed mono low high
    (cylinders_from_iid_atoms μ embed emb0 embAdd low _ lo)
    (cylinders_from_iid_atoms ν embed emb0 embAdd high _ hi)

end CylinderMass
