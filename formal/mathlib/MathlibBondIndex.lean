import MathlibCoupling

namespace MathlibCoupling

open MeasureTheory KagomeGeometry VerifiedCell PhysicalInfinity

/-- The unordered physical pair represented by one numbered bond of the cell. -/
def represents (c : Point) (k : Fin 18) (x y : Point) : Prop :=
  let a := kagome.chart c (edgeAt k).1
  let b := kagome.chart c (edgeAt k).2
  (a=x ∧ b=y) ∨ (a=y ∧ b=x)

private theorem in_list {V : Type} (atSite : Nat → V) (x y : V) (rows : List CellBonds.Row) :
    CellBonds.realizes atSite x y 0 rows ↔
    ∃ r ∈ rows, r.2.2=0 ∧ ((atSite r.1=x ∧ atSite r.2.1=y) ∨
                               (atSite r.1=y ∧ atSite r.2.1=x)) := by
  induction rows with
  | nil => simp [CellBonds.realizes]
  | cons row rows ih =>
    obtain ⟨a,b,w⟩ := row
    simp [CellBonds.realizes,ih]
    grind

private theorem realized_iff_represents (c x y : Point) :
    CellBonds.realizes (CellBonds.kagomeAt c) x y 0 (CellBonds.kagomeEdges 0) ↔
    ∃ k, represents c k x y := by
  rw [in_list]
  constructor
  · rintro ⟨r,hr,_,ends⟩
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hr
    let k : Fin 18 := ⟨i,(CellBonds.kagome_length 0) ▸ hi⟩
    have eq : rowAt k = r := he
    refine ⟨k,?_⟩
    change (CellBonds.kagomeAt c (rowAt k).1=x ∧ CellBonds.kagomeAt c (rowAt k).2.1=y) ∨
      (CellBonds.kagomeAt c (rowAt k).1=y ∧ CellBonds.kagomeAt c (rowAt k).2.1=x)
    rw [eq]
    exact ends
  · rintro ⟨k,h⟩
    have weight : ∀ k : Fin 18, (rowAt k).2.2 = 0 := by decide
    exact ⟨rowAt k,List.getElem_mem _,weight k,h⟩

private theorem coord_unique {c d : Point} {k l : Fin 18} {x y : Point}
    (hc : colour c=0) (hd : colour d=0) (hk : represents c k x y) (hl : represents d l x y) :
    c=d ∧ k=l := by
  have assemble (a : Point) {j} (h : represents a j x y) :=
    (CellBonds.kagome_edges_exact a x y 0 0).mp ((realized_iff_represents _ _ _).mpr ⟨j,h⟩)
  obtain ⟨_,hne,i,ix,iy⟩ := assemble c hk
  obtain ⟨_,_,j,jx,jy⟩ := assemble d hl
  have faces := unique_face_of_two_sites hne ix iy jx jy
  obtain ⟨_,_,_,_,unique⟩ := unique_selected_cell (cellFace d j)
  have eq := (unique c i hc faces).1.trans (unique d j hd rfl).1.symm
  subst d
  refine ⟨rfl,?_⟩
  have canon : ∀ k l : Fin 18,
      ((edgeAt k).1 = (edgeAt l).1 ∧ (edgeAt k).2 = (edgeAt l).2) ∨
      ((edgeAt k).1 = (edgeAt l).2 ∧ (edgeAt k).2 = (edgeAt l).1) → k=l := by decide
  apply canon
  rcases hk with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases hl with ⟨ha',hb'⟩ | ⟨ha',hb'⟩
  · exact .inl ⟨kagome.injective c _ _ (ha.trans ha'.symm), kagome.injective c _ _ (hb.trans hb'.symm)⟩
  · exact .inr ⟨kagome.injective c _ _ (ha.trans hb'.symm), kagome.injective c _ _ (hb.trans ha'.symm)⟩
  · exact .inr ⟨kagome.injective c _ _ (ha.trans hb'.symm), kagome.injective c _ _ (hb.trans ha'.symm)⟩
  · exact .inl ⟨kagome.injective c _ _ (ha.trans ha'.symm), kagome.injective c _ _ (hb.trans hb'.symm)⟩

/-- The coordinates indexed by selected centres and slots enumerate precisely the
geometric lattice bonds, with one index per unordered physical bond. -/
theorem bond_indices (x y : Point) :
    bond x y ↔ ∃ c k, colour c=0 ∧ represents c k x y ∧
     ∀ d l, colour d=0 → represents d l x y → d=c ∧ l=k := by
  rw [← CellBonds.infinite_kagome_from_rows x y 0]
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨k,hk⟩ := (realized_iff_represents _ _ _).mp h
    exact ⟨c,k,hc,hk,fun d l hd hl => coord_unique hd hc hl hk⟩
  · rintro ⟨c,k,hc,hk,_⟩
    exact ⟨c,hc,(realized_iff_represents _ _ _).mpr ⟨k,hk⟩⟩

private theorem mask_at (b : Mask) (i j : Fin 12) :
    maskEdge b i j ↔ ∃ k, b k = true ∧ edgeAt k = (i,j) := by
  simp [maskEdge,chosen]

private theorem physical_indices (p : ℝ) (ω : Sample) (x y : Point) :
    physicalEdge kagome (bonds p ω) x y ↔
    ∃ c k, colour c=0 ∧ represents c k x y ∧ ω c k ≤ p := by
  constructor
  · rintro ⟨c,hc,i,j,hx,hy,he | he⟩
    · obtain ⟨k,hbit,hk⟩ := (mask_at _ _ _).mp he
      exact ⟨c,k,hc,Or.inl ⟨(congrArg (fun z => kagome.chart c z.1) hk).trans hx,
          (congrArg (fun z => kagome.chart c z.2) hk).trans hy⟩,of_decide_eq_true hbit⟩
    · obtain ⟨k,hbit,hk⟩ := (mask_at _ _ _).mp he
      exact ⟨c,k,hc,Or.inr ⟨(congrArg (fun z => kagome.chart c z.1) hk).trans hy,
          (congrArg (fun z => kagome.chart c z.2) hk).trans hx⟩,of_decide_eq_true hbit⟩
  · rintro ⟨c,k,hc,⟨hx,hy⟩ | ⟨hx,hy⟩,ht⟩
    · exact ⟨c,hc,_,_,hx,hy,Or.inl ((mask_at _ _ _).mpr ⟨k,decide_eq_true ht,rfl⟩)⟩
    · exact ⟨c,hc,_,_,hy,hx,Or.inr ((mask_at _ _ _).mpr ⟨k,decide_eq_true ht,rfl⟩)⟩

/-- Probability p holds for an arbitrary actual lattice edge specified by two
physical sites, without a cell index or an identification hypothesis. -/
theorem physical_bond_mass (p : ℝ) (hp : p ∈ Set.Icc 0 1) (x y : Point) (edge : bond x y) :
    law.real {ω | physicalEdge kagome (bonds p ω) x y} = p := by
  obtain ⟨c,k,hc,hk,unique⟩ := (bond_indices x y).mp edge
  have eq : {ω | physicalEdge kagome (bonds p ω) x y} = {ω : Sample | ω c k ≤ p} := by
    ext ω
    rw [Set.mem_setOf_eq,Set.mem_setOf_eq,physical_indices]
    constructor
    · rintro ⟨d,l,hd,hl,hbound⟩
      obtain ⟨rfl,rfl⟩ := unique d l hd hl
      exact hbound
    · exact fun h => ⟨c,k,hc,hk,h⟩
  rw [eq]
  exact single_bond_mass p hp c k

end MathlibCoupling
