import VerifiedCell

namespace FiniteLayout

open TwoTerminal NetworkComparison ProductComparison VerifiedCell

/-- Every supplied link is treated as undirected. Certified partition tickets
already are symmetric, so this extension changes no positive-mass realization. -/
def undirected {V : Type} (r : V → V → Prop) (x y : V) : Prop := r x y ∨ r y x

def embedded {T V : Type} (p : T → V) (r : T → T → Prop) (x y : V) : Prop :=
  ∃ a b, x = p a ∧ y = p b ∧ r a b

/-- Edges contributed by a consecutive list of cell states, starting at index k. -/
def layers {T V : Type} (port : Nat → T → V) (k : Nat) :
    List (State T) → V → V → Prop
  | [], _, _ => False
  | I::rest, x, y => embedded (port k) (undirected I) x y ∨ layers port (k+1) rest x y

def full {T V : Type} (base : V → V → Prop) (port : Nat → T → V)
    (states : List (State T)) (x y : V) : Prop :=
  undirected base x y ∨ layers port 0 states x y

noncomputable def connected {T V : Type} (base : V → V → Prop) (port : Nat → T → V)
    (source target : V) (states : List (State T)) : Bool :=
  @decide (Walk (full base port states) source target) (Classical.propDecidable _)

theorem layers_append {T V : Type} (port : Nat → T → V) (k : Nat)
    (left right : List (State T)) (x y : V) :
    layers port k (left ++ right) x y ↔
      layers port k left x y ∨ layers port (k+left.length) right x y := by
  induction left generalizing k with
  | nil => simp [layers]
  | cons a left ih =>
    simp [layers,ih,Nat.add_assoc,Nat.add_comm 1,or_assoc]

theorem layers_symm {T V : Type} (port : Nat → T → V) (k : Nat) (l : List (State T))
    {x y : V} (h : layers port k l x y) : layers port k l y x := by
  induction l generalizing k with
  | nil => exact h.elim
  | cons a l ih =>
    rcases h with ⟨i,j,rfl,rfl,hij⟩ | rest
    · exact Or.inl ⟨j,i,rfl,rfl,hij.symm⟩
    · exact Or.inr (ih (k+1) rest)

/-- The remaining cells keep their original indices across the removed cell. -/
def remainder {T V : Type} (base : V → V → Prop) (port : Nat → T → V)
    (left right : List (State T)) (x y : V) : Prop :=
  undirected base x y ∨ layers port 0 left x y ∨ layers port (left.length+1) right x y

theorem remainder_symm {T V : Type} (base : V → V → Prop) (port : Nat → T → V)
    (left right : List (State T)) {x y : V} (h : remainder base port left right x y) :
    remainder base port left right y x := by
  rcases h with h | h | h
  · exact .inl h.symm
  · exact .inr (.inl (layers_symm _ _ _ h))
  · exact .inr (.inr (layers_symm _ _ _ h))

def outside {T V : Type} (base : V → V → Prop) (port : Nat → T → V)
    (left right : List (State T)) : Wiring V :=
  exteriorOf (remainder base port left right) (fun ⦃_ _⦄ h => remainder_symm base port left right h)

/-- Explicit construction of a fixed exterior, valid for arbitrary input states
when each cell relation is interpreted as undirected. -/
theorem remove_one {T V : Type} (base : V → V → Prop) (port : Nat → T → V)
    (left right : List (State T)) (I : State T) (source target : V) :
    connected base port source target (left ++ I::right) = true ↔
    Walk (Step (outside base port left right) (port left.length) (undirected I)) source target := by
  have eq : full base port (left ++ I::right) =
      RawStep (port left.length) (remainder base port left right) (undirected I) := by
    funext x y
    apply propext
    simp [full,layers_append,layers,RawStep,remainder,embedded]
    grind
  simp only [connected,decide_eq_true_eq,eq]
  exact contractExterior _ _ (fun ⦃_ _⦄ h => remainder_symm base port left right h) _ _ _

private theorem ticket_undirected (rows : List Certificate.Row) (w : Certificate.Row → Nat)
    {I : State Ports} (h : I ∈ tickets rows w) : undirected I = I := by
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp h
  obtain ⟨_,heq⟩ := List.mem_replicate.mp hr
  subst I
  funext a b
  apply propext
  exact ⟨fun h => h.elim id Eq.symm, Or.inl⟩

theorem verified_ticket_undirected (q : TestCase) (I : State Ports)
    (h : I ∈ (verifiedTile q).m ∨ I ∈ (verifiedTile q).k) : undirected I = I := by
  rcases h with h | h
  · exact ticket_undirected _ Certificate.Row.lowWeight h
  · exact ticket_undirected _ Certificate.Row.highWeight h

private theorem count_on_tickets {α : Type} (law : List α) (f : α → Bool) (g : α → Prop)
    (same : ∀ a ∈ law, f a = true ↔ g a) :
    ticketSum law (fun a => if f a then 1 else 0) = hits law g := by
  classical
  induction law with
  | nil => rfl
  | cons a rest ih =>
    have ha := same a (.head _)
    have hr := ih (fun i hi => same i (List.mem_cons_of_mem _ hi))
    cases hf : f a
    · have hg : ¬ g a := fun yes => by have := ha.mpr yes; simp_all
      simpa [ticketSum,hits,hf,hg] using hr
    · have hg := ha.mp hf
      simp [ticketSum,hits,hf,hg] at hr ⊢
      omega

/-- Arbitrary finite lists of copies of the certified flower. Ports may be
identified, and deterministic links may wire several exits to a common target.
All other cell states induce the needed exterior without an additional premise. -/
theorem finite_flower_connectivity {V : Type} (q : TestCase) (n : Nat)
    (base : V → V → Prop) (port : Nat → Ports → V) (source target : V) :
    probability (List.replicate n (verifiedTile q).m) (connected base port source target) ≤
    probability (List.replicate n (verifiedTile q).k) (connected base port source target) := by
  let cells := List.replicate n (verifiedTile q)
  have result := finite_product_probability_le cells (connected base port source target)
  suffices localOrder : LocalComparison cells (connected base port source target) by
    simpa [cells] using result localOrder
  intro before after cell split left right hl _
  have mem : cell ∈ cells := by simp [split]
  have sameCell := (List.mem_replicate.mp mem).2
  subst cell
  let E := outside base port left right
  let predicate := fun I => Walk (Step E (port left.length) I) source target
  let event := fun I => connected base port source target (left ++ I::right)
  have agree (I : State Ports) (h : I ∈ (verifiedTile q).m ∨ I ∈ (verifiedTile q).k) :
      event I = true ↔ predicate I := by
    simpa [event,predicate,E,verified_ticket_undirected q I h] using
      remove_one base port left right I source target
  change ticketSum _ (fun I => if event I then 1 else 0) ≤ ticketSum _ (fun I => if event I then 1 else 0)
  rw [count_on_tickets _ event predicate (fun I h => agree I (.inl h)),
      count_on_tickets _ event predicate (fun I h => agree I (.inr h))]
  exact compareFixedExterior E (port left.length) _ _ (verifiedTile q).sameLength
    (fun a b h => Nat.le_of_lt (verifiedOrder q (portWiring E (port left.length)) a b h))
    source target

end FiniteLayout
