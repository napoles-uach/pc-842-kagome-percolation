import Geometry

namespace KagomeGeometry

/-- Contracting each white triangle gives a bipartite honeycomb. In these
integer coordinates each white cell is adjacent to three black sites. -/
inductive Decorated where
  | black (x y : Int)
  | white (x y : Int) (corner : Corner)
  deriving DecidableEq, Repr

def blackNeighbour (x y : Int) : Corner → Point
  | .first => (x,y) | .second => (x,y+1) | .third => (x+1,y)

/-- The triangle decoration of the white sublattice of honeycomb. -/
def decoratedBond : Decorated → Decorated → Prop
  | .white x y i, .white u v j => x = u ∧ y = v ∧ i ≠ j
  | .white x y i, .black u v | .black u v, .white x y i => (u,v) = blackNeighbour x y i
  | .black .., .black .. => False

def encode : Decorated → MartiniVertex
  | .white x y k => .inl (vertexAt (.b x y) k)
  | .black x y => .inr (.a x y)

/-- The active sites exclude removed Kagome holes and centres of retained triangles. -/
def active : MartiniVertex → Prop
  | .inl p => site p
  | .inr f => keepFamily f = false

private theorem same_white_vertex (x y u v : Int) (i j : Corner) :
    vertexAt (.b x y) i = vertexAt (.b u v) j ↔ x = u ∧ y = v ∧ i = j := by
  cases i <;> cases j <;> simp [vertexAt] <;> omega

theorem encoding_injective {v w : Decorated} (h : encode v = encode w) : v = w := by
  cases v <;> cases w <;> simp_all [encode, same_white_vertex]

theorem active_iff_encoded (v : MartiniVertex) : active v ↔ ∃ z, encode z = v := by
  constructor
  · cases v with
    | inl p =>
      cases p with | mk x y =>
        intro h
        change site (x,y) at h
        simp [site] at h
        by_cases hx : x%2 = 0
        · refine ⟨.white (x/2-1) (y/2) .third, ?_⟩
          simp [encode, vertexAt]
          omega
        · by_cases hy : y%2 = 0
          · refine ⟨.white (x/2) (y/2-1) .second, ?_⟩
            simp [encode, vertexAt]
            omega
          · refine ⟨.white (x/2) (y/2) .first, ?_⟩
            simp [encode, vertexAt]
            omega
    | inr f =>
      cases f with
      | a x y => exact fun _ => ⟨.black x y, rfl⟩
      | b x y => simp [active, keepFamily]
  · rintro ⟨z,rfl⟩
    cases z with
    | black x y => rfl
    | white x y k => cases k <;> simp [active, encode, site, vertexAt] <;> omega

private theorem white_on_b (x y u v : Int) (i : Corner) :
    onFace (.b u v) (vertexAt (.b x y) i) ↔ x=u ∧ y=v := by
  cases i <;> simp [onFace, vertexAt] <;> omega

private theorem white_on_a (x y u v : Int) (i : Corner) :
    onFace (.a u v) (vertexAt (.b x y) i) ↔ (u,v) = blackNeighbour x y i := by
  cases i <;> simp [onFace, vertexAt, blackNeighbour] <;> omega

private theorem split_faces (P : Face → Prop) :
    (∃ f, P f) ↔ (∃ x y, P (.a x y)) ∨ (∃ x y, P (.b x y)) := by
  constructor
  · rintro ⟨f,h⟩
    cases f with
    | a x y => exact Or.inl ⟨x,y,h⟩
    | b x y => exact Or.inr ⟨x,y,h⟩
  · rintro (⟨x,y,h⟩ | ⟨x,y,h⟩) <;> exact ⟨_,h⟩

/-- The encoding is a graph isomorphism onto active Martini vertices. A
retained-triangle edge joins two white corners and a spoke joins black to white. -/
theorem decorated_honeycomb_iso (v w : Decorated) :
    (∃ f, patch (keepFamily f) f (encode v) (encode w)) ↔ decoratedBond v w := by
  rw [split_faces]
  cases v <;> cases w <;>
    simp [patch, keepFamily, decoratedBond, encode, white_on_b, white_on_a,
          same_white_vertex] <;> grind

/-- The retained links are precisely the ones between two white corners. -/
def triangleLink : Decorated → Decorated → Bool
  | .white .., .white .. => true
  | _, _ => false

private theorem patch_label {f : Face} {v w : Decorated}
    (h : patch (keepFamily f) f (encode v) (encode w)) :
    keepFamily f = triangleLink v w := by
  cases f <;> cases v <;> cases w <;> simp_all [keepFamily, patch, encode, triangleLink]

/-- The graph isomorphism also preserves the two independent-edge parameter
labels: every triangle side has parameter t, and every spoke has parameter s. -/
theorem weighted_martini_iso {Weight : Type} (s t value : Weight) (v w : Decorated) :
    (∃ c i, colour c = 0 ∧ patch (evenSlot i) (cellFace c i) (encode v) (encode w) ∧
       value = (if evenSlot i then t else s)) ↔
    (decoratedBond v w ∧ value = (if triangleLink v w then t else s)) := by
  constructor
  · rintro ⟨c,i,hc,hpatch,hvalue⟩
    have hf : patch (keepFamily (cellFace c i)) (cellFace c i) (encode v) (encode w) :=
      (keep_orientation c i).1 ▸ hpatch
    have hlab := (keep_orientation c i).1.symm.trans (patch_label hf)
    exact ⟨(decorated_honeycomb_iso v w).mp ⟨_,hf⟩, hlab ▸ hvalue⟩
  · rintro ⟨hbond,hvalue⟩
    obtain ⟨f,hf⟩ := (decorated_honeycomb_iso v w).mpr hbond
    obtain ⟨c,i,hc,hface,_⟩ := unique_selected_cell f
    subst f
    have hlab := (keep_orientation c i).1.symm.trans (patch_label hf)
    exact ⟨c,i,hc,(keep_orientation c i).1 ▸ hf,hlab.symm ▸ hvalue⟩

/-- Every physical Martini link occupies a single selected cell, including spokes. -/
theorem unique_martini_cell {c d : Point} {i j : Slot} {v w : MartiniVertex}
    (hc : colour c = 0) (hd : colour d = 0)
    (h1 : patch (evenSlot i) (cellFace c i) v w)
    (h2 : patch (evenSlot j) (cellFace d j) v w) : c = d ∧ i = j := by
  have face_eq : cellFace c i = cellFace d j := by
    cases v <;> cases w <;> simp [patch] at h1 h2
    · exact unique_face_of_two_sites h1.2.1 h1.2.2.1 h1.2.2.2 h2.2.2.1 h2.2.2.2
    · exact h1.2.1.symm.trans h2.2.1
    · exact h1.2.1.symm.trans h2.2.1
  obtain ⟨_,_,_,_,hu⟩ := unique_selected_cell (cellFace d j)
  obtain ⟨hc',hi'⟩ := hu c i hc face_eq
  obtain ⟨hd',hj'⟩ := hu d j hd rfl
  exact ⟨hc'.trans hd'.symm,hi'.trans hj'.symm⟩

end KagomeGeometry
