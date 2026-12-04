import Std

namespace Exhaustion

variable {V : Type u}

/-- A finite walk starting at `o`, built by adjoining an edge at its end. -/
inductive Walk (edge : V → V → Prop) (o : V) : V → Prop where
  | nil : Walk edge o o
  | snoc {x y : V} : Walk edge o x → edge x y → Walk edge o y

theorem Walk.mono {e f : V → V → Prop} {o x : V}
    (h : Walk e o x) (sub : ∀ a b, e a b → f a b) : Walk f o x := by
  induction h with
  | nil => exact .nil
  | snoc _ hxy ih => exact .snoc ih (sub _ _ hxy)

/-- The component contains a vertex outside the specified finite list. -/
def ReachesOutside (edge : V → V → Prop) (o : V) (s : List V) : Prop :=
  ∃ x, Walk edge o x ∧ x ∉ s

/-- No finite list contains the entire component of the root. -/
def InfiniteComponent (edge : V → V → Prop) (o : V) : Prop :=
  ¬ ∃ s : List V, ∀ x, Walk edge o x → x ∈ s

/-- Every finite list fits inside one member of an increasing exhaustion. -/
theorem finite_list_fits (balls : Nat → List V)
    (growing : ∀ m n, m ≤ n → ∀ x, x ∈ balls m → x ∈ balls n)
    (cover : ∀ x : V, ∃ n, x ∈ balls n) (s : List V) :
    ∃ n, ∀ x, x ∈ s → x ∈ balls n := by
  induction s with
  | nil => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨m, ha⟩ := cover a
    obtain ⟨n, hs⟩ := ih
    refine ⟨max m n, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact growing m _ (Nat.le_max_left _ _) _ ha
    · exact growing n _ (Nat.le_max_right _ _) _ (hs x hxs)

theorem outside_all_balls_iff_infinite (edge : V → V → Prop) (o : V)
    (balls : Nat → List V)
    (growing : ∀ m n, m ≤ n → ∀ x, x ∈ balls m → x ∈ balls n)
    (cover : ∀ x : V, ∃ n, x ∈ balls n) :
    (∀ n, ReachesOutside edge o (balls n)) ↔ InfiniteComponent edge o := by
  classical
  constructor
  · rintro h ⟨s, hs⟩
    obtain ⟨n, hn⟩ := finite_list_fits balls growing cover s
    obtain ⟨x, hx, hout⟩ := h n
    exact hout (hn x (hs x hx))
  · intro h n
    apply Classical.byContradiction
    intro hnone
    apply h
    refine ⟨balls n, ?_⟩
    intro x hx
    apply Classical.byContradiction
    exact fun hout => hnone ⟨x, hx, hout⟩

/-- A prefix staying inside `s`, followed by a single edge leaving `s`. -/
def FirstExit (edge : V → V → Prop) (o : V) (s : List V) : Prop :=
  ∃ a b, Walk (fun x y => edge x y ∧ y ∈ s) o a ∧
    a ∈ s ∧ edge a b ∧ b ∉ s

private theorem inside_or_first_exit {edge : V → V → Prop} {o x : V}
    {s : List V} (ho : o ∈ s) (h : Walk edge o x) :
    (Walk (fun a b => edge a b ∧ b ∈ s) o x ∧ x ∈ s) ∨ FirstExit edge o s := by
  classical
  induction h with
  | nil => exact Or.inl ⟨.nil, ho⟩
  | @snoc a b _ hab ih =>
    rcases ih with ⟨walkIn, ha⟩ | exit
    · by_cases hb : b ∈ s
      · exact Or.inl ⟨.snoc walkIn ⟨hab, hb⟩, hb⟩
      · exact Or.inr ⟨a, b, walkIn, ha, hab, hb⟩
    · exact Or.inr exit

theorem outside_iff_first_exit {edge : V → V → Prop} {o : V} {s : List V}
    (ho : o ∈ s) : ReachesOutside edge o s ↔ FirstExit edge o s := by
  constructor
  · rintro ⟨x, hx, hout⟩
    rcases inside_or_first_exit ho hx with ⟨_, hin⟩ | exit
    · exact False.elim (hout hin)
    · exact exit
  · rintro ⟨a, b, walkIn, _, hab, hb⟩
    exact ⟨b, .snoc (walkIn.mono (fun _ _ h => h.1)) hab, hb⟩

end Exhaustion
