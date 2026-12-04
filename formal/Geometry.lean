import Std

namespace KagomeGeometry

abbrev Point := Int × Int

/-- Directions in the order (1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1). -/
inductive Slot where | s0 | s1 | s2 | s3 | s4 | s5
  deriving DecidableEq, Repr

open Slot

def step : Slot → Point
  | s0 => (1,0) | s1 => (0,1) | s2 => (-1,1)
  | s3 => (-1,0) | s4 => (0,-1) | s5 => (1,-1)

def prev : Slot → Slot
  | s0 => s5 | s1 => s0 | s2 => s1 | s3 => s2 | s4 => s3 | s5 => s4

def opposite : Slot → Slot
  | s0 => s3 | s1 => s4 | s2 => s5 | s3 => s0 | s4 => s1 | s5 => s2

def add (a b : Point) : Point := (a.1+b.1, a.2+b.2)

/-- A hole indexed by c is at (2*c.x,2*c.y) on the physical lattice. -/
def hole (c : Point) : Point := (2*c.1,2*c.2)
def colour (c : Point) : Int := (c.1-c.2)%3
def site (p : Point) : Prop := p.1%2 ≠ 0 ∨ p.2%2 ≠ 0
def ring (c : Point) (i : Slot) := add (hole c) (step i)
def displacement (i : Slot) := add (step (prev i)) (step i)
def tip (c : Point) (i : Slot) := add (hole c) (displacement i)
def neighbour (c : Point) (i : Slot) := add c (displacement i)

/-- The two triangle families are indexed by the lower left of a coarse rhombus. -/
inductive Face where | a (x y : Int) | b (x y : Int)
  deriving DecidableEq, Repr

inductive Corner where | first | second | third
  deriving DecidableEq, Repr

/-- The three (coarse) hexagon centres of a face. -/
def centreAt : Face → Corner → Point
  | .a x y, .first => (x,y)
  | .b x y, .first => (x+1,y+1)
  | .a x y, .second | .b x y, .second => (x+1,y)
  | .a x y, .third | .b x y, .third => (x,y+1)

/-- The corresponding Kagome sites in the physical integer coordinates. -/
def vertexAt : Face → Corner → Point
  | .a x y, .first | .b x y, .first => (2*x+1,2*y+1)
  | .a x y, .second => (2*x,2*y+1)
  | .a x y, .third  => (2*x+1,2*y)
  | .b x y, .second => (2*x+1,2*y+2)
  | .b x y, .third  => (2*x+2,2*y+1)

def onFace (f : Face) (p : Point) : Prop :=
  p = vertexAt f .first ∨ p = vertexAt f .second ∨ p = vertexAt f .third

def cellFace (c : Point) : Slot → Face
  | s0 => .b c.1 (c.2-1) | s1 => .a c.1 c.2
  | s2 => .b (c.1-1) c.2 | s3 => .a (c.1-1) c.2
  | s4 => .b (c.1-1) (c.2-1) | s5 => .a c.1 (c.2-1)

def faceSlot : Face → Corner → Slot
  | .a .., .first => s1 | .a .., .second => s3 | .a .., .third => s5
  | .b .., .first => s4 | .b .., .second => s2 | .b .., .third => s0

def cellCorner : Slot → Corner
  | s0 | s5 => .third | s1 | s4 => .first | s2 | s3 => .second

theorem face_from_corner (f : Face) (k : Corner) :
    cellFace (centreAt f k) (faceSlot f k) = f := by
  cases f <;> cases k <;> simp [cellFace, centreAt, faceSlot]

theorem corner_from_cell (c : Point) (i : Slot) :
    centreAt (cellFace c i) (cellCorner i) = c ∧
    faceSlot (cellFace c i) (cellCorner i) = i := by
  cases c <;> cases i <;> simp [cellFace, centreAt, faceSlot, cellCorner]

theorem three_colours (f : Face) (r : Int) (hr : 0 ≤ r ∧ r < 3) :
    ∃ k, colour (centreAt f k) = r ∧ ∀ j, colour (centreAt f j) = r → j = k := by
  by_cases hfirst : colour (centreAt f .first) = r
  · refine ⟨.first, hfirst, ?_⟩
    intro j hj
    cases f <;> cases j <;> simp_all [colour, centreAt] <;> omega
  · by_cases hsecond : colour (centreAt f .second) = r
    · refine ⟨.second, hsecond, ?_⟩
      intro j hj
      cases f <;> cases j <;> simp_all [colour, centreAt] <;> omega
    · refine ⟨.third, ?_, ?_⟩
      · cases f <;> simp_all [colour, centreAt] <;> omega
      · intro j hj
        cases j <;> simp_all

/-- Every face, at every lattice coordinate, occurs at exactly one selected cell and slot. -/
theorem unique_selected_cell (f : Face) :
    ∃ c i, colour c = 0 ∧ cellFace c i = f ∧
      ∀ d j, colour d = 0 → cellFace d j = f → d = c ∧ j = i := by
  obtain ⟨k, hcol, unique⟩ := three_colours f 0 (by decide)
  refine ⟨centreAt f k, faceSlot f k, hcol, face_from_corner f k, ?_⟩
  intro d j hd hface
  have hc := corner_from_cell d j
  rw [hface] at hc
  have hj := unique (cellCorner j) (hc.1 ▸ hd)
  rw [hj] at hc
  exact ⟨hc.1.symm, hc.2.symm⟩

theorem local_vertices (c p : Point) (i : Slot) :
    onFace (cellFace c i) p ↔
      p = tip c i ∨ p = ring c (prev i) ∨ p = ring c i := by
  cases c with | mk x y =>
    cases p with | mk a b =>
      cases i <;> simp [onFace, cellFace, vertexAt, tip, ring, hole, add,
                        displacement, prev, step] <;> omega

/-- The coordinate criterion in the independent verifier: two equal lowest y-coordinates. -/
def up (c : Point) (i : Slot) : Prop :=
  let a := (tip c i).2
  let b := (ring c (prev i)).2
  let d := (ring c i).2
  (a=b ∧ a<d) ∨ (a=d ∧ a<b) ∨ (b=d ∧ b<a)

theorem global_orientation (c : Point) (i : Slot) :
    up c i ↔ i = s0 ∨ i = s2 ∨ i = s4 := by
  cases i <;> simp [up, tip, ring, hole, add, displacement, step, prev] <;> omega

theorem neighbour_selected (c : Point) (i : Slot) :
    neighbour c i ≠ c ∧ colour (neighbour c i) = colour c ∧
    tip c i = tip (neighbour c i) (opposite i) := by
  cases c with | mk x y =>
    cases i <;> simp [neighbour, tip, colour, hole, add, displacement,
                      opposite, step, prev] <;> omega

/-- A ring site belongs to a single colour-zero cell. -/
theorem ring_shared {c d : Point} {i j : Slot} (hc : colour c = 0)
    (hd : colour d = 0) (h : ring c i = ring d j) : c = d ∧ i = j := by
  cases c <;> cases d <;> cases i <;> cases j <;>
    simp_all [ring, colour, hole, add, step] <;> omega

theorem ring_not_tip {c d : Point} {i j : Slot} (hc : colour c = 0)
    (hd : colour d = 0) : ring c i ≠ tip d j := by
  cases c <;> cases d <;> cases i <;> cases j <;>
    simp_all [ring, tip, colour, hole, add, displacement, step, prev] <;> omega

/-- A terminal occurs precisely twice, with opposing port labels. -/
theorem shared_terminal_iff {c d : Point} {i j : Slot} (hc : colour c = 0)
    (hd : colour d = 0) :
    tip c i = tip d j ↔
    (c = d ∧ i = j) ∨ (d = neighbour c i ∧ j = opposite i) := by
  cases c <;> cases d <;> cases i <;> cases j <;>
    simp_all [neighbour, tip, colour, hole, add, displacement, opposite, step, prev] <;> omega

/-- Three directions suffice, with symmetry added in `near`. -/
def forward (p q : Point) : Prop :=
  (q.1=p.1+1 ∧ q.2=p.2) ∨ (q.1=p.1 ∧ q.2=p.2+1) ∨
  (q.1=p.1-1 ∧ q.2=p.2+1)

def near (p q : Point) : Prop := forward p q ∨ forward q p

/-- Exact undirected edge relation of the coordinate definition of Kagome. -/
def bond (p q : Point) := site p ∧ site q ∧ near p q

theorem bond_symmetric {p q : Point} (h : bond p q) : bond q p :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

private theorem forward_face {p q : Point} (hp : site p) (hq : site q)
    (hpq : forward p q) : ∃ f, onFace f p ∧ onFace f q := by
  cases p with | mk x y =>
    cases q with | mk z w =>
      by_cases hx : x%2 = 0 <;> by_cases hy : y%2 = 0 <;>
        rcases hpq with h | h | h <;>
        simp [site] at hp hq <;> simp at h <;>
        first
        | exact False.elim (by omega)
        | solve | refine ⟨.a (x/2) (y/2), ?_⟩
                  simp [onFace, vertexAt]
                  omega
        | solve | refine ⟨.b (x/2) (y/2), ?_⟩
                  simp [onFace, vertexAt]
                  omega
        | solve | refine ⟨.b (x/2-1) (y/2), ?_⟩
                  simp [onFace, vertexAt]
                  omega

theorem face_of_bond {p q : Point} (h : bond p q) : ∃ f, onFace f p ∧ onFace f q := by
  obtain ⟨hp, hq, hdir | hdir⟩ := h
  · exact forward_face hp hq hdir
  · obtain ⟨f, hfq, hfp⟩ := forward_face hq hp hdir
    exact ⟨f, hfp, hfq⟩

theorem bond_of_face {f : Face} {p q : Point} (hp : onFace f p) (hq : onFace f q)
    (hne : p ≠ q) : bond p q := by
  cases f <;> rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    simp_all [bond, site, near, forward, vertexAt] <;> omega

theorem unique_face_of_two_sites {f g : Face} {p q : Point} (hne : p ≠ q)
    (hfp : onFace f p) (hfq : onFace f q) (hgp : onFace g p) (hgq : onFace g q) :
    f = g := by
  cases f <;> cases g <;>
    rcases hfp with rfl | rfl | rfl <;> rcases hfq with rfl | rfl | rfl <;>
    simp_all [onFace, vertexAt] <;> omega

theorem all_three_cliques_are_faces {p q r : Point}
    (hpq : bond p q) (hpr : bond p r) (hqr : bond q r) :
    ∃ f, onFace f p ∧ onFace f q ∧ onFace f r := by
  obtain ⟨f, hp, hq⟩ := face_of_bond hpq
  refine ⟨f, hp, hq, ?_⟩
  cases r <;> cases f <;>
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    simp_all [bond, site, near, forward, onFace, vertexAt] <;> omega

/-- A centre borders a triangle if its physical hole is next to two different corners. -/
def borders (c : Point) (f : Face) : Prop :=
  ∃ i j : Corner, i ≠ j ∧ near (hole c) (vertexAt f i) ∧ near (hole c) (vertexAt f j)

theorem bordering_holes (c : Point) (f : Face) :
    borders c f ↔ c = centreAt f .first ∨ c = centreAt f .second ∨ c = centreAt f .third := by
  constructor
  · rintro ⟨i, j, hne, hi, hj⟩
    cases c <;> cases f <;> cases i <;> cases j <;>
      simp_all [near, forward, hole, vertexAt, centreAt] <;> omega
  · rintro (rfl | rfl | rfl)
    · refine ⟨.second, .third, by decide, ?_, ?_⟩ <;>
        cases f <;> simp [near, forward, hole, vertexAt, centreAt] <;> omega
    · refine ⟨.first, .third, by decide, ?_, ?_⟩ <;>
        cases f <;> simp [near, forward, hole, vertexAt, centreAt] <;> omega
    · refine ⟨.first, .second, by decide, ?_, ?_⟩ <;>
        cases f <;> simp [near, forward, hole, vertexAt, centreAt] <;> omega

/-- The selected cells partition exactly the bonds of the coordinate graph. -/
theorem selected_cell_bonds (p q : Point) :
    bond p q ↔ p ≠ q ∧ ∃ c i, colour c = 0 ∧
      onFace (cellFace c i) p ∧ onFace (cellFace c i) q ∧
      ∀ d j, colour d = 0 → onFace (cellFace d j) p → onFace (cellFace d j) q →
        d = c ∧ j = i := by
  constructor
  · intro h
    have hne : p ≠ q := by
      rintro rfl
      have hd := h.2.2
      simp [near, forward] at hd
      omega
    obtain ⟨f, hp, hq⟩ := face_of_bond h
    obtain ⟨c, i, hcol, hface, hu⟩ := unique_selected_cell f
    refine ⟨hne, c, i, hcol, hface ▸ hp, hface ▸ hq, ?_⟩
    intro d j hd hdp hdq
    exact hu d j hd (unique_face_of_two_sites hne hdp hdq hp hq)
  · rintro ⟨hne, c, i, _, hp, hq, _⟩
    exact bond_of_face hp hq hne

/-- Old sites plus a potential star centre indexed by its triangle. -/
abbrev MartiniVertex := Sum Point Face

/-- Three sides when `keep` holds, or three spokes to a new centre otherwise. -/
def patch (keep : Bool) (f : Face) (v w : MartiniVertex) : Prop :=
  match v, w with
  | .inl p, .inl q => keep = true ∧ p ≠ q ∧ onFace f p ∧ onFace f q
  | .inl p, .inr g | .inr g, .inl p => keep = false ∧ g = f ∧ onFace f p
  | .inr _, .inr _ => False

def evenSlot : Slot → Bool
  | s0 | s2 | s4 => true
  | s1 | s3 | s5 => false

/-- Physical up triangles are the b family, as their two lower ordinates agree. -/
def keepFamily : Face → Bool
  | .a .. => false
  | .b .. => true

theorem keep_orientation (c : Point) (i : Slot) :
    keepFamily (cellFace c i) = evenSlot i ∧ (evenSlot i = true ↔ up c i) := by
  rw [global_orientation]
  cases i <;> simp [keepFamily, evenSlot, cellFace]

/-- The local rule for each selected cell reconstructs the global oriented star replacement. -/
theorem martini_from_cells (v w : MartiniVertex) :
    (∃ f, patch (keepFamily f) f v w) ↔
    ∃ c i, colour c = 0 ∧ patch (evenSlot i) (cellFace c i) v w := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨c, i, hcol, hface, _⟩ := unique_selected_cell f
    refine ⟨c, i, hcol, ?_⟩
    rw [← (keep_orientation c i).1, hface]
    exact hf
  · rintro ⟨c, i, _, hf⟩
    exact ⟨cellFace c i, (keep_orientation c i).1 ▸ hf⟩

end KagomeGeometry
