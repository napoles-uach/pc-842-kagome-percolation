import Geometry

namespace CellBonds

open KagomeGeometry
open KagomeGeometry.Slot

abbrev Row := Nat × Nat × Nat

def slots := [s0,s1,s2,s3,s4,s5]

def ix : Slot → Nat
  | s0 => 0 | s1 => 1 | s2 => 2 | s3 => 3 | s4 => 4 | s5 => 5

def decodeSlot : Nat → Slot
  | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | _ => s5

def u (i : Slot) := ix i
def v (i : Slot) := 6 + ix i
def star (i : Slot) := 12 + ix i / 2

def triangleRows (w : Nat) (i : Slot) : List Row :=
  [(u i, v (prev i), w), (u i, v i, w), (v (prev i), v i, w)]

def starRows (w : Nat) (i : Slot) : List Row :=
  [(star i, u i, w), (star i, v (prev i), w), (star i, v i, w)]

def martiniRows (s t : Nat) (i : Slot) : List Row :=
  if evenSlot i then triangleRows t i else starRows s i

def kagomeEdges (p : Nat) : List (Nat × Nat × Nat) := slots.flatMap (triangleRows p)

def martiniEdges (s t : Nat) : List (Nat × Nat × Nat) := slots.flatMap (martiniRows s t)

theorem kagome_length (p : Nat) : (kagomeEdges p).length = 18 := rfl
theorem martini_length (s t : Nat) : (martiniEdges s t).length = 18 := rfl

/-- Projection to unordered endpoint pairs checks simplicity even when weights coincide. -/
def endpoints (row : Row) : Nat × Nat := (min row.1 row.2.1, max row.1 row.2.1)

theorem kagome_nodup (p : Nat) : ((kagomeEdges p).map endpoints).Nodup := by
  change ((kagomeEdges 0).map endpoints).Nodup
  decide

theorem martini_nodup (s t : Nat) : ((martiniEdges s t).map endpoints).Nodup := by
  change ((martiniEdges 0 0).map endpoints).Nodup
  decide

/-- The integer coordinates of one of the original twelve sites, relative to its hole. -/
def offset (n : Nat) : Point :=
  if n < 6 then displacement (decodeSlot n) else step (decodeSlot (n-6))

def kagomeAt (c : Point) (n : Nat) : Point := add (hole c) (offset n)

def starSlot (n : Nat) : Slot :=
  if n = 12 then s1 else if n = 13 then s3 else s5

def martiniAt (c : Point) (n : Nat) : MartiniVertex :=
  if n < 12 then .inl (kagomeAt c n) else .inr (cellFace c (starSlot n))

@[simp] theorem kagome_u (c : Point) (i : Slot) : kagomeAt c (u i) = tip c i := by
  cases i <;> rfl

@[simp] theorem kagome_v (c : Point) (i : Slot) : kagomeAt c (v i) = ring c i := by
  cases i <;> rfl

@[simp] theorem martini_u (c : Point) (i : Slot) :
    martiniAt c (u i) = .inl (tip c i) := by cases i <;> rfl

@[simp] theorem martini_v (c : Point) (i : Slot) :
    martiniAt c (v i) = .inl (ring c i) := by cases i <;> rfl

theorem martini_star (c : Point) (i : Slot) (h : evenSlot i = false) :
    martiniAt c (star i) = .inr (cellFace c i) := by
  cases i <;> first | rfl | contradiction

theorem kagome_faithful (c : Point) {a b : Nat} (ha : a < 12) (hb : b < 12)
    (h : kagomeAt c a = kagomeAt c b) : a = b := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  have ho : offset a = offset b := by
    apply Prod.ext <;> simp [kagomeAt,add] at hx hy <;> assumption
  have hh : ∀ i j : Fin 12, offset i.val = offset j.val → i.val = j.val := by decide
  exact hh ⟨a,ha⟩ ⟨b,hb⟩ ho

private theorem face_injective (c : Point) {i j : Slot} (h : cellFace c i = cellFace c j) :
    i = j := by cases i <;> cases j <;> simp_all [cellFace] <;> omega

theorem martini_faithful (c : Point) {a b : Nat} (ha : a < 15) (hb : b < 15)
    (h : martiniAt c a = martiniAt c b) : a = b := by
  by_cases hla : a < 12 <;> by_cases hlb : b < 12 <;> simp_all [martiniAt]
  · exact kagome_faithful c hla hlb h
  · have hs := face_injective c h
    have hh : ∀ i j : Fin 15, 12 ≤ i.val → 12 ≤ j.val →
        starSlot i.val = starSlot j.val → i.val = j.val := by decide
    exact hh ⟨a,ha⟩ ⟨b,hb⟩ (by omega) (by omega) hs

/-- Undirected membership in a list of weighted bonds after mapping indices to graph sites. -/
def realizes {V : Type} (atSite : Nat → V) (x y : V) (value : Nat) : List Row → Prop
  | [] => False
  | (a,b,w)::rest =>
      (w = value ∧ ((atSite a = x ∧ atSite b = y) ∨ (atSite b = x ∧ atSite a = y))) ∨
      realizes atSite x y value rest

private theorem distinct_corners (c : Point) (i : Slot) :
    tip c i ≠ ring c (prev i) ∧ tip c i ≠ ring c i ∧ ring c (prev i) ≠ ring c i := by
  cases i <;> simp [tip,ring,hole,displacement,add,step,prev] <;> omega

theorem kagome_rows_exact (c : Point) (i : Slot) (x y : Point) (p w : Nat) :
    realizes (kagomeAt c) x y w (triangleRows p i) ↔
    p = w ∧ x ≠ y ∧ onFace (cellFace c i) x ∧ onFace (cellFace c i) y := by
  have hd := distinct_corners c i
  rw [local_vertices, local_vertices]
  simp [realizes,triangleRows]
  grind

theorem martini_rows_exact (c : Point) (i : Slot) (x y : MartiniVertex) (s t w : Nat) :
    realizes (martiniAt c) x y w (martiniRows s t i) ↔
    (if evenSlot i then t else s) = w ∧ patch (evenSlot i) (cellFace c i) x y := by
  have hd := distinct_corners c i
  cases he : evenSlot i <;> cases x <;> cases y <;>
    simp [martiniRows, he, realizes, triangleRows, starRows, patch,
          martini_star, local_vertices] <;> grind

private theorem realizes_append {V : Type} (atSite : Nat → V) (x y : V) (w : Nat)
    (a b : List Row) :
    realizes atSite x y w (a ++ b) ↔ realizes atSite x y w a ∨ realizes atSite x y w b := by
  induction a with
  | nil => simp [realizes]
  | cons row rest ih =>
    obtain ⟨m,n,v⟩ := row
    simp [realizes,ih,or_assoc]

private theorem realizes_slots {V : Type} (atSite : Nat → V) (x y : V) (w : Nat)
    (f : Slot → List Row) (ss : List Slot) :
    realizes atSite x y w (ss.flatMap f) ↔ ∃ i, i ∈ ss ∧ realizes atSite x y w (f i) := by
  induction ss with
  | nil => simp [realizes]
  | cons a ss ih => simp [List.flatMap_cons,realizes_append,ih]

private theorem mem_slots (i : Slot) : i ∈ slots := by cases i <;> decide

/-- Complete edge-list semantics for an arbitrary Kagome cell. -/
theorem kagome_edges_exact (c x y : Point) (p w : Nat) :
    realizes (kagomeAt c) x y w (kagomeEdges p) ↔
    p = w ∧ x ≠ y ∧ ∃ i, onFace (cellFace c i) x ∧ onFace (cellFace c i) y := by
  simp [kagomeEdges,realizes_slots,mem_slots,kagome_rows_exact]

/-- Complete edge-list semantics for an arbitrary Martini cell. -/
theorem martini_edges_exact (c : Point) (x y : MartiniVertex) (s t w : Nat) :
    realizes (martiniAt c) x y w (martiniEdges s t) ↔
    ∃ i, (if evenSlot i then t else s) = w ∧ patch (evenSlot i) (cellFace c i) x y := by
  simp [martiniEdges,realizes_slots,mem_slots,martini_rows_exact]

/-- Over all selected cells the labelled lists represent exactly the physical Kagome bonds. -/
theorem infinite_kagome_from_rows (x y : Point) (p : Nat) :
    (∃ c, colour c = 0 ∧ realizes (kagomeAt c) x y p (kagomeEdges p)) ↔ bond x y := by
  constructor
  · rintro ⟨c, _, hr⟩
    obtain ⟨_, hne, i, hx, hy⟩ := (kagome_edges_exact c x y p p).mp hr
    exact bond_of_face hx hy hne
  · intro h
    obtain ⟨hne,c,i,hc,hx,hy,_⟩ := (selected_cell_bonds x y).mp h
    exact ⟨c,hc,(kagome_edges_exact c x y p p).mpr ⟨rfl,hne,i,hx,hy⟩⟩

/-- Over all selected cells the Martini lists implement the globally oriented,
weighted star substitution, with no additional or missing links. -/
theorem infinite_martini_from_rows (x y : MartiniVertex) (s t w : Nat) :
    (∃ c, colour c = 0 ∧ realizes (martiniAt c) x y w (martiniEdges s t)) ↔
    ∃ f, (if keepFamily f then t else s) = w ∧ patch (keepFamily f) f x y := by
  constructor
  · rintro ⟨c,_,hr⟩
    obtain ⟨i,hw,hp⟩ := (martini_edges_exact c x y s t w).mp hr
    exact ⟨cellFace c i, (keep_orientation c i).1 ▸ hw, (keep_orientation c i).1 ▸ hp⟩
  · rintro ⟨f,hw,hp⟩
    obtain ⟨c,i,hc,hface,_⟩ := unique_selected_cell f
    subst f
    rw [(keep_orientation c i).1] at hw hp
    exact ⟨c,hc,(martini_edges_exact c x y s t w).mpr ⟨i,hw,hp⟩⟩

end CellBonds
