import Std

/-!
# Two-terminal substitution: the deterministic interface

Run with: lean +leanprover/lean4:v4.32.2 formal/TwoTerminal.lean
An exterior reachability relation is reflexive, symmetric and transitive.
A cell communicates with the exterior only at vertices specified by port.
All paths are finite, but their length and the number of cell re-entries
are unrestricted. The types of vertices and ports are arbitrary.

For the probability comparison, finite rational laws are represented by
lists of equally weighted outcomes (repeat a state according to its weight).
Comparing laws with a common denominator amounts to comparing counts. This
file treats a fixed exterior. It does not construct the infinite product
measure or verify the numerical PC-842 certificate.
-/
namespace TwoTerminal

inductive Walk {α : Type} (r : α → α → Prop) (x : α) : α → Prop where
  | nil : Walk r x x
  | snoc {y z : α} : Walk r x y → r y z → Walk r x z

theorem appendWalk {r : α → α → Prop} {x y z : α}
    (h : Walk r x y) (k : Walk r y z) : Walk r x z := by
  induction k with
  | nil => exact h
  | snoc _ step ih => exact .snoc ih step

structure Wiring (V : Type) where
  rel : V → V → Prop
  refl : ∀ x, rel x x
  symm : ∀ {x y}, rel x y → rel y x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z

variable {V T : Type} (E : Wiring V) (port : T → V)

abbrev Wire (I : T → T → Prop) (a b : T) : Prop :=
  E.rel (port a) (port b) ∨ I a b

inductive Step (I : T → T → Prop) : V → V → Prop where
  | outside {x y} : E.rel x y → Step I x y
  | inside {a b} : I a b → Step I (port a) (port b)

theorem liftWire {I : T → T → Prop} {a b : T}
    (h : Walk (Wire E port I) a b) : Walk (Step E port I) (port a) (port b) := by
  induction h with
  | nil => exact .nil
  | snoc _ edge ih =>
    cases edge with
    | inl e => exact .snoc ih (.outside e)
    | inr i => exact .snoc ih (.inside i)

/-- A connected pair is connected in the exterior alone, or via a walk on ports
    bracketed by its first and last exterior connections. -/
theorem decompose {I : T → T → Prop} {x y : V} :
    Walk (Step E port I) x y ↔ E.rel x y ∨
      ∃ a b, E.rel x (port a) ∧ Walk (Wire E port I) a b ∧ E.rel (port b) y := by
  constructor
  · intro h
    induction h with
    | nil => exact .inl (E.refl _)
    | snoc _ edge ih =>
      cases edge with
      | outside e =>
        rcases ih with xy | ⟨a, b, xa, w, by'⟩
        · exact .inl (E.trans xy e)
        · exact .inr ⟨a, b, xa, w, E.trans by' e⟩
      | @inside a b i =>
        rcases ih with xa | ⟨c, d, xc, w, da⟩
        · exact .inr ⟨a, b, xa, .snoc .nil (.inr i), E.refl _⟩
        · exact .inr ⟨c, b, xc, .snoc (.snoc w (.inl da)) (.inr i), E.refl _⟩
  · intro h
    rcases h with xy | ⟨a, b, xa, w, by'⟩
    · exact .snoc .nil (.outside xy)
    · exact .snoc (appendWalk (.snoc .nil (.outside xa)) (liftWire E port w)) (.outside by')

/-- Any two ports in the respective exterior components may represent the endpoints. -/
theorem marked {I : T → T → Prop} {x y : V} {a b : T}
    (xa : E.rel x (port a)) (by' : E.rel (port b) y) :
    Walk (Step E port I) x y ↔ Walk (Wire E port I) a b := by
  constructor
  · intro h
    rcases (decompose E port).mp h with xy | ⟨c, d, xc, w, dy⟩
    · exact .snoc .nil (.inl (E.trans (E.symm xa) (E.trans xy (E.symm by'))))
    · have ac := E.trans (E.symm xa) xc
      have db := E.trans dy (E.symm by')
      exact .snoc (appendWalk (.snoc .nil (.inl ac)) w) (.inl db)
  · intro w
    exact (decompose E port).mpr (.inr ⟨a, b, xa, w, by'⟩)

noncomputable def hits (states : List α) (event : α → Prop) : Nat := by
  classical
  exact (states.filter (fun i => decide (event i))).length

theorem hits_congr (states : List α) {f g : α → Prop} (h : ∀ i, f i ↔ g i) :
    hits states f = hits states g := by
  have eq : f = g := funext fun i => propext (h i)
  rw [eq]

theorem hits_true (states : List α) : hits states (fun _ => True) = states.length := by
  classical
  simp [hits]

theorem hits_false (states : List α) : hits states (fun _ => False) = 0 := by
  classical
  simp [hits]

/-- Comparing distinct exterior blocks suffices for arbitrary marked vertices. -/
theorem compareFixedExterior (first second : List (T → T → Prop))
    (denom : first.length = second.length)
    (order : ∀ a b, ¬ E.rel (port a) (port b) →
      hits first (fun I => Walk (Wire E port I) a b) ≤
      hits second (fun I => Walk (Wire E port I) a b)) (x y : V) :
    hits first (fun I => Walk (Step E port I) x y) ≤
    hits second (fun I => Walk (Step E port I) x y) := by
  classical
  by_cases connected : E.rel x y
  · have yes : ∀ I, Walk (Step E port I) x y ↔ True :=
      fun _ => ⟨fun _ => trivial, fun _ => .snoc .nil (.outside connected)⟩
    rw [hits_congr first yes, hits_congr second yes, hits_true, hits_true, denom]
    exact Nat.le_refl _
  · by_cases touch : ∃ a b, E.rel x (port a) ∧ E.rel (port b) y
    · obtain ⟨a, b, xa, by'⟩ := touch
      have separate : ¬ E.rel (port a) (port b) :=
        fun ab => connected (E.trans xa (E.trans ab by'))
      have equiv : ∀ I, Walk (Step E port I) x y ↔ Walk (Wire E port I) a b :=
        fun _ => marked E port xa by'
      rw [hits_congr first equiv, hits_congr second equiv]
      exact order a b separate
    · have no : ∀ I, Walk (Step E port I) x y ↔ False := by
        intro I
        constructor
        · intro h
          rcases (decompose E port).mp h with xy | ⟨a, b, xa, _, by'⟩
          · exact connected xy
          · exact touch ⟨a, b, xa, by'⟩
        · intro h
          exact h.elim
      rw [hits_congr first no, hits_congr second no, hits_false, hits_false]
      exact Nat.le_refl _

/-- Raw exterior edges generate the wiring of a fixed exterior realization. -/
theorem reverseWalk {r : α → α → Prop} (sym : ∀ ⦃a b⦄, r a b → r b a)
    {x y : α} (h : Walk r x y) : Walk r y x := by
  induction h with
  | nil => exact .nil
  | snoc _ edge ih => exact appendWalk (.snoc .nil (sym edge)) ih

def exteriorOf (r : V → V → Prop) (sym : ∀ ⦃a b⦄, r a b → r b a) : Wiring V where
  rel := Walk r
  refl _ := .nil
  symm := reverseWalk sym
  trans := appendWalk

def RawStep (r : V → V → Prop) (I : T → T → Prop) (x y : V) : Prop :=
  r x y ∨ ∃ a b, x = port a ∧ y = port b ∧ I a b

/-- Contracting exterior paths to exterior connections preserves all full-network
    paths in both directions. A cell state I records which of its ports connect. -/
theorem contractExterior (r : V → V → Prop) (sym : ∀ ⦃a b⦄, r a b → r b a)
    (I : T → T → Prop) (x y : V) :
    Walk (RawStep port r I) x y ↔ Walk (Step (exteriorOf r sym) port I) x y := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | snoc _ edge ih =>
      rcases edge with e | ⟨a, b, rfl, rfl, inner⟩
      · exact .snoc ih (.outside (.snoc .nil e))
      · exact .snoc ih (.inside inner)
  · intro h
    induction h with
    | nil => exact .nil
    | snoc _ edge ih =>
      cases edge with
      | outside path =>
        have embed {s t : V} (p : Walk r s t) : Walk (RawStep port r I) s t := by
          induction p with
          | nil => exact .nil
          | snoc _ edge ih => exact .snoc ih (.inl edge)
        exact appendWalk ih (embed path)
      | inside inner => exact .snoc ih (.inr ⟨_, _, rfl, rfl, inner⟩)


end TwoTerminal
