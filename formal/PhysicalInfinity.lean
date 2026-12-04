import KagomeWindows

namespace PhysicalInfinity

open KagomeGeometry
open VerifiedCell NetworkComparison
open KagomeWindows

/-- A cell chart has n physical vertices, with its first six indices as ports.
Two distinct selected cells can share an image point only at port indices. -/
structure Atlas (V : Type) (n : Nat) where
  six : 6 ≤ n
  chart : Point → Fin n → V
  place : Point → V
  recover : V → Point
  leftInv : ∀ t, recover (place t) = t
  atPort : ∀ c (i : Ports), chart c (i.castLE six) = place (attach c i)
  injective : ∀ c (a b : Fin n), chart c a = chart c b → a = b
  overlap : ∀ c d (a b : Fin n), colour c = 0 → colour d = 0 → c ≠ d →
    chart c a = chart d b → a.val < 6 ∧ b.val < 6

abbrev Bonds (n : Nat) := Point → Fin n → Fin n → Prop

def localEdge (R : Bonds n) (c : Point) (a b : Fin n) : Prop := R c a b ∨ R c b a

/-- Paths use all the open physical bonds, including ones incident to internal vertices. -/
def physicalEdge (L : Atlas V n) (R : Bonds n) (x y : V) : Prop :=
  ∃ c, colour c = 0 ∧ ∃ a b, L.chart c a = x ∧ L.chart c b = y ∧ localEdge R c a b

/-- The same six-terminal observable as in BondLaw.restricted_graph_distribution. -/
def projected (L : Atlas V n) (R : Bonds n) : Sample :=
  fun c i j => TwoTerminal.Walk (localEdge R c) (i.castLE L.six) (j.castLE L.six)

private theorem trans {e : A → A → Prop} {x y z : A} (h : Exhaustion.Walk e x y)
    (k : Exhaustion.Walk e y z) : Exhaustion.Walk e x z := by
  induction k with
  | nil => exact h
  | snoc _ edge ih => exact .snoc ih edge

private theorem lift_local (L : Atlas V n) (R : Bonds n) {c : Point} (hc : colour c = 0)
    {a b : Fin n} (h : TwoTerminal.Walk (localEdge R c) a b) :
    Exhaustion.Walk (physicalEdge L R) (L.chart c a) (L.chart c b) := by
  induction h with
  | nil => exact .nil
  | @snoc y z _ edge ih => exact .snoc ih ⟨c,hc,y,z,rfl,rfl,edge⟩

theorem expand_walk (L : Atlas V n) (R : Bonds n) {p q : Point}
    (h : Exhaustion.Walk (infiniteEdge (projected L R)) p q) :
    Exhaustion.Walk (physicalEdge L R) (L.place p) (L.place q) := by
  induction h with
  | nil => exact .nil
  | snoc _ step ih =>
    obtain ⟨c,hc,i,j,rfl,rfl,inner⟩ := step
    have raw : projected L R c i j := inner.elim id (TwoTerminal.reverseWalk
      (fun ⦃_ _⦄ he => Or.symm (show localEdge R c _ _ from he)))
    have path := lift_local L R hc raw
    rw [L.atPort, L.atPort] at path
    exact trans ih path

/-- A physical walk ends with a single-cell suffix following a reachable port.
This invariant permits arbitrarily many changes and returns to the same cell. -/
theorem last_cell (L : Atlas V n) (R : Bonds n) {x : V}
    (h : Exhaustion.Walk (physicalEdge L R) (L.place origin) x) :
    ∃ c, colour c = 0 ∧ ∃ a : Ports, ∃ b : Fin n,
      Exhaustion.Walk (infiniteEdge (projected L R)) origin (attach c a) ∧
      TwoTerminal.Walk (localEdge R c) (a.castLE L.six) b ∧ L.chart c b = x := by
  induction h with
  | nil =>
    exact ⟨(0,0),rfl,0,(0 : Ports).castLE L.six,.nil,.nil,L.atPort _ _⟩
  | @snoc x y _ edge ih =>
    obtain ⟨c,hc,a,b,reach,tail,finish⟩ := ih
    obtain ⟨d,hd,j,k,hj,hk,he⟩ := edge
    have joint := finish.trans hj.symm
    by_cases eq : c = d
    · subst d
      have same := L.injective c b j joint
      subst j
      exact ⟨c,hc,a,k,reach,.snoc tail he,hk⟩
    · obtain ⟨hb,hj6⟩ := L.overlap c d b j hc hd eq joint
      let u : Ports := ⟨b.val,hb⟩
      let v : Ports := ⟨j.val,hj6⟩
      have hu : u.castLE L.six = b := Fin.ext rfl
      have hv : v.castLE L.six = j := Fin.ext rfl
      have samePlace : attach c u = attach d v := by
        have eqp : L.place (attach c u) = L.place (attach d v) := by
          rw [← L.atPort,← L.atPort,hu,hv]
          exact joint
        simpa only [L.leftInv] using congrArg L.recover eqp
      have connection : projected L R c a u := by
        unfold projected
        rw [hu]
        exact tail
      have projectedStep : infiniteEdge (projected L R) (attach c a) (attach c u) :=
        ⟨c,hc,a,u,rfl,rfl,.inl connection⟩
      have walk := Exhaustion.Walk.snoc reach projectedStep
      rw [samePlace] at walk
      refine ⟨d,hd,v,k,walk,?_,hk⟩
      rw [hv]
      exact .snoc .nil he

theorem physical_iff_projected (L : Atlas V n) (R : Bonds n) :
    Exhaustion.InfiniteComponent (physicalEdge L R) (L.place origin) ↔
    Exhaustion.InfiniteComponent (infiniteEdge (projected L R)) origin := by
  constructor
  · rintro physical ⟨finite,contains⟩
    obtain ⟨N,hN⟩ := Exhaustion.finite_list_fits balls balls_grow balls_cover finite
    apply physical
    refine ⟨(centers N).flatMap (fun c => (List.finRange n).map (L.chart c)),?_⟩
    intro x hx
    obtain ⟨c,hc,a,b,reach,_,finish⟩ := last_cell L R hx
    have member := hN _ (contains _ reach)
    have cell := ((mem_balls N _).mp member).2 c (CellBonds.decodeSlot a.val) hc rfl
    exact List.mem_flatMap.mpr ⟨c,cell,List.mem_map.mpr ⟨b,by simp,finish⟩⟩
  · rintro projectedInf ⟨finite,contains⟩
    apply projectedInf
    refine ⟨finite.map L.recover,?_⟩
    intro t ht
    exact List.mem_map.mpr ⟨L.place t,contains _ (expand_walk L R ht),L.leftInv t⟩

private theorem kagome_overlap {c d : Point} (hc : colour c = 0) (hd : colour d = 0)
    (ne : c ≠ d) {a b : Nat}
    (h : CellBonds.kagomeAt c a = CellBonds.kagomeAt d b) : a < 6 ∧ b < 6 := by
  by_cases aa : a < 6 <;> by_cases bb : b < 6 <;>
    simp [CellBonds.kagomeAt,CellBonds.offset,aa,bb] at h
  · exact ⟨aa,bb⟩
  · exact False.elim (ring_not_tip hd hc h.symm)
  · exact False.elim (ring_not_tip hc hd h)
  · exact False.elim (ne (ring_shared hc hd h).1)

def kagome : Atlas Point 12 where
  six := by decide
  chart c i := CellBonds.kagomeAt c i.val
  place := id
  recover := id
  leftInv _ := rfl
  atPort c i := by
    simp [CellBonds.kagomeAt,CellBonds.offset,i.isLt,attach,tip]
  injective c a b h := Fin.ext (CellBonds.kagome_faithful c a.isLt b.isLt h)
  overlap _ _ _ _ hc hd ne h := kagome_overlap hc hd ne h

def martini : Atlas MartiniVertex 15 where
  six := by decide
  chart c i := CellBonds.martiniAt c i.val
  place := Sum.inl
  recover
    | .inl p => p
    | .inr _ => (0,0)
  leftInv _ := rfl
  atPort c i := by
    have h12 : i.val < 12 := by omega
    simp [CellBonds.martiniAt,CellBonds.kagomeAt,CellBonds.offset,i.isLt,h12,attach,tip]
  injective c a b h := Fin.ext (CellBonds.martini_faithful c a.isLt b.isLt h)
  overlap c d a b hc hd ne h := by
    change CellBonds.martiniAt c a.val = CellBonds.martiniAt d b.val at h
    by_cases ha : a.val < 12 <;> by_cases hb : b.val < 12 <;>
      simp [CellBonds.martiniAt,ha,hb] at h
    · exact kagome_overlap hc hd ne h
    · obtain ⟨_,_,_,_,unique⟩ := unique_selected_cell (cellFace d (CellBonds.starSlot b.val))
      exact False.elim (ne ((unique _ _ hc h).1.trans (unique _ _ hd rfl).1.symm))

/-- Both identities are pathwise, for every assignment of local physical links. -/
theorem kagome_infinite (R : Bonds 12) :
    Exhaustion.InfiniteComponent (physicalEdge kagome R) origin ↔
    Exhaustion.InfiniteComponent (infiniteEdge (projected kagome R)) origin :=
  physical_iff_projected kagome R

theorem martini_infinite (R : Bonds 15) :
    Exhaustion.InfiniteComponent (physicalEdge martini R) (Sum.inl origin) ↔
    Exhaustion.InfiniteComponent (infiniteEdge (projected martini R)) origin :=
  physical_iff_projected martini R

/-- A mask on physical coordinates restricts the allowed bonds in each cell.
Giving just one orientation for an open undirected bond is sufficient. -/
def fromMask (L : Atlas V n) (shape : Point → V → V → Prop) (opened : V → V → Prop) :
    Bonds n := fun c i j =>
  shape c (L.chart c i) (L.chart c j) ∧ FiniteLayout.undirected opened (L.chart c i) (L.chart c j)

private theorem mask_coordinates (L : Atlas V n) (shape : Point → V → V → Prop)
    (sym : ∀ c x y, shape c x y → shape c y x)
    (covered : ∀ c x y, shape c x y → ∃ a b, L.chart c a = x ∧ L.chart c b = y)
    (opened : V → V → Prop) (x y : V) :
    physicalEdge L (fromMask L shape opened) x y ↔
    (∃ c, colour c = 0 ∧ shape c x y) ∧ FiniteLayout.undirected opened x y := by
  constructor
  · rintro ⟨c,hc,a,b,rfl,rfl,⟨h,hop⟩ | ⟨h,hop⟩⟩
    · exact ⟨⟨c,hc,h⟩,hop⟩
    · exact ⟨⟨c,hc,sym _ _ _ h⟩,hop.symm⟩
  · rintro ⟨⟨c,hc,h⟩,hop⟩
    obtain ⟨a,b,rfl,rfl⟩ := covered _ _ _ h
    exact ⟨c,hc,a,b,rfl,rfl,.inl ⟨h,hop⟩⟩

def kagomeShape (c x y : Point) : Prop :=
  x ≠ y ∧ ∃ i, onFace (cellFace c i) x ∧ onFace (cellFace c i) y

private theorem chart_face (c : Point) (i : Slot) (x : Point) (hx : onFace (cellFace c i) x) :
    ∃ a : Fin 12, kagome.chart c a = x := by
  rw [local_vertices] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨⟨CellBonds.u i,by cases i <;> decide⟩,CellBonds.kagome_u c i⟩
  · exact ⟨⟨CellBonds.v (prev i),by cases i <;> decide⟩,CellBonds.kagome_v c (prev i)⟩
  · exact ⟨⟨CellBonds.v i,by cases i <;> decide⟩,CellBonds.kagome_v c i⟩

theorem kagome_mask_edges (opened : Point → Point → Prop) (x y : Point) :
    physicalEdge kagome (fromMask kagome kagomeShape opened) x y ↔
      bond x y ∧ FiniteLayout.undirected opened x y := by
  rw [mask_coordinates kagome kagomeShape]
  · rw [← CellBonds.infinite_kagome_from_rows x y 0]
    simp [CellBonds.kagome_edges_exact,kagomeShape]
  · rintro c a b ⟨ne,i,ha,hb⟩
    exact ⟨ne.symm,i,hb,ha⟩
  · rintro c a b ⟨_,i,ha,hb⟩
    obtain ⟨p,hp⟩ := chart_face c i a ha
    obtain ⟨q,hq⟩ := chart_face c i b hb
    exact ⟨p,q,hp,hq⟩

def martiniShape (c : Point) (x y : MartiniVertex) : Prop :=
  ∃ i, patch (evenSlot i) (cellFace c i) x y

def martiniBond (x y : MartiniVertex) : Prop := ∃ f, patch (keepFamily f) f x y

private theorem martini_old (c : Point) (i : Slot) (x : Point) (h : onFace (cellFace c i) x) :
    ∃ a : Fin 15, martini.chart c a = .inl x := by
  obtain ⟨a,ha⟩ := chart_face c i x h
  refine ⟨a.castLE (by decide : 12 ≤ 15),?_⟩
  change (if a.val < 12 then Sum.inl (CellBonds.kagomeAt c a.val) else _) = _
  simp [a.isLt]
  exact ha

private theorem martini_star (c : Point) (i : Slot) (h : evenSlot i = false) :
    ∃ a : Fin 15, martini.chart c a = .inr (cellFace c i) := by
  exact ⟨⟨CellBonds.star i,by cases i <;> decide⟩,CellBonds.martini_star c i h⟩

theorem martini_mask_edges (opened : MartiniVertex → MartiniVertex → Prop) (x y : MartiniVertex) :
    physicalEdge martini (fromMask martini martiniShape opened) x y ↔
      martiniBond x y ∧ FiniteLayout.undirected opened x y := by
  rw [mask_coordinates martini martiniShape]
  · unfold martiniBond
    rw [martini_from_cells]
    simp only [martiniShape]
    grind
  · rintro c x y ⟨i,h⟩
    refine ⟨i,?_⟩
    cases x <;> cases y <;> simp [patch] at * <;> grind
  · rintro c x y ⟨i,h⟩
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        obtain ⟨a,ha⟩ := martini_old c i x h.2.2.1
        obtain ⟨b,hb⟩ := martini_old c i y h.2.2.2
        exact ⟨a,b,ha,hb⟩
      | inr y =>
        obtain ⟨a,ha⟩ := martini_old c i x h.2.2
        obtain ⟨b,hb⟩ := martini_star c i h.1
        exact ⟨a,b,ha,h.2.1.symm ▸ hb⟩
    | inr x =>
      cases y with
      | inl y =>
        obtain ⟨a,ha⟩ := martini_star c i h.1
        obtain ⟨b,hb⟩ := martini_old c i y h.2.2
        exact ⟨a,b,h.2.1.symm ▸ ha,hb⟩
      | inr _ => exact False.elim h

/-- Pathwise equality for every open/closed assignment on the coordinate Kagome lattice. -/
theorem kagome_bond_infinite (opened : Point → Point → Prop) :
    Exhaustion.InfiniteComponent (fun x y => bond x y ∧ FiniteLayout.undirected opened x y) origin ↔
    Exhaustion.InfiniteComponent (infiniteEdge (projected kagome (fromMask kagome kagomeShape opened))) origin := by
  have he := funext (fun x => funext (fun y => propext (kagome_mask_edges opened x y)))
  rw [← he]
  exact kagome_infinite _

/-- Pathwise equality for every open/closed assignment on the oriented Martini lattice. -/
theorem martini_bond_infinite (opened : MartiniVertex → MartiniVertex → Prop) :
    Exhaustion.InfiniteComponent (fun x y => martiniBond x y ∧ FiniteLayout.undirected opened x y)
        (Sum.inl origin) ↔
    Exhaustion.InfiniteComponent (infiniteEdge (projected martini (fromMask martini martiniShape opened))) origin := by
  have he := funext (fun x => funext (fun y => propext (martini_mask_edges opened x y)))
  rw [← he]
  exact martini_infinite _

end PhysicalInfinity
