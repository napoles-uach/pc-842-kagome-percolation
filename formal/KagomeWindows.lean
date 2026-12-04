import InfiniteComparison
import CellBonds

namespace KagomeWindows

open KagomeGeometry
open NetworkComparison VerifiedCell
open TwoTerminal

def axis (n : Nat) : List Int := (List.range (2*n+1)).map fun (a : Nat) => (a : Int) - n

def square (n : Nat) : List Point :=
  (axis n).flatMap fun x => (axis n).map fun y => (x,y)

def bounded (n : Nat) (p : Point) : Prop :=
  -(n:Int) ≤ p.1 ∧ p.1 ≤ n ∧ -(n:Int) ≤ p.2 ∧ p.2 ≤ n

theorem mem_axis (n : Nat) (x : Int) : x ∈ axis n ↔ -(n:Int) ≤ x ∧ x ≤ n := by
  simp [axis]
  constructor
  · rintro ⟨a,ha,rfl⟩
    omega
  · intro h
    exact ⟨(x+n).toNat, by omega, by omega⟩

theorem mem_square (n : Nat) (p : Point) : p ∈ square n ↔ bounded n p := by
  cases p with | mk a b => simp [square,mem_axis,bounded,and_assoc]; grind

def centers (n : Nat) := (square (n+2)).filter fun c => colour c == 0

theorem mem_centers (n : Nat) (c : Point) :
    c ∈ centers n ↔ bounded (n+2) c ∧ colour c = 0 := by
  simp [centers,mem_square]

theorem centers_grow {m n : Nat} (h : m ≤ n) {c : Point} (hc : c ∈ centers m) :
    c ∈ centers n := by
  rw [mem_centers] at hc ⊢
  exact ⟨by unfold bounded at *; omega, hc.2⟩

private theorem bound_any (p : Point) : ∃ n : Nat, bounded n p := by
  refine ⟨p.1.natAbs+p.2.natAbs, ?_⟩
  cases p with | mk a b => cases a <;> cases b <;> simp [bounded] <;> omega

theorem centers_and_neighbours (c : Point) (hc : colour c = 0) :
    ∃ n, c ∈ centers n ∧ ∀ i, neighbour c i ∈ centers n := by
  obtain ⟨n,hn⟩ := bound_any c
  refine ⟨n,(mem_centers _ _).mpr ⟨by unfold bounded at *; omega,hc⟩,?_⟩
  intro i
  apply (mem_centers _ _).mpr
  refine ⟨?_,(neighbour_selected c i).2.1.trans hc⟩
  cases i <;> simp [neighbour,displacement,prev,step,add,bounded] at * <;> omega

/-- Only sites whose incident selected centres have all entered are interior.
The extra coordinate bound gives finite lists even for isolated nonterminals. -/
noncomputable def balls (n : Nat) : List Point := by
  classical
  exact (square (2*n+6)).filter fun p =>
    decide (∀ c i, colour c = 0 → tip c i = p → c ∈ centers n)

theorem mem_balls (n : Nat) (p : Point) : p ∈ balls n ↔
    bounded (2*n+6) p ∧ ∀ c i, colour c = 0 → tip c i = p → c ∈ centers n := by
  classical
  simp [balls,mem_square]

theorem balls_grow (m n : Nat) (h : m ≤ n) (p : Point) (hp : p ∈ balls m) :
    p ∈ balls n := by
  rw [mem_balls] at hp ⊢
  exact ⟨by unfold bounded at *; omega, fun c i hc hi => centers_grow h (hp.2 c i hc hi)⟩

theorem balls_cover (p : Point) : ∃ n, p ∈ balls n := by
  obtain ⟨n,hn⟩ := bound_any p
  refine ⟨n,(mem_balls _ _).mpr ⟨by unfold bounded at *; omega,?_⟩⟩
  rintro c i hc rfl
  apply (mem_centers _ _).mpr
  refine ⟨?_,hc⟩
  cases i <;> simp [tip,displacement,prev,step,add,hole,bounded] at * <;> omega

/-- Outputs of a finite box are exactly tips shared with an omitted neighbour. -/
theorem boundary_iff_omitted (n : Nat) {c : Point} (hc : c ∈ centers n) (i : Slot) :
    tip c i ∉ balls n ↔ neighbour c i ∉ centers n := by
  classical
  obtain ⟨hb,hcol⟩ := (mem_centers n c).mp hc
  have tipBound : bounded (2*n+6) (tip c i) := by
    cases i <;> simp [tip,displacement,prev,step,add,hole,bounded] at * <;> omega
  obtain ⟨_,hcolour,hshared⟩ := neighbour_selected c i
  constructor
  · intro out inside
    apply out
    apply (mem_balls _ _).mpr
    refine ⟨tipBound,?_⟩
    intro d j hd h
    rcases (shared_terminal_iff hcol hd).mp h.symm with ⟨eq,_⟩ | ⟨eq,_⟩
    · exact eq ▸ hc
    · exact eq.symm ▸ inside
  · intro out inside
    exact out (((mem_balls _ _).mp inside).2 (neighbour c i) (opposite i)
      (hcolour.trans hcol) hshared.symm)

def attach (c : Point) (i : Ports) := tip c (CellBonds.decodeSlot i.val)

abbrev Sample := Point → State Ports

def infiniteEdge (s : Sample) (x y : Point) : Prop :=
  ∃ c, colour c = 0 ∧ FiniteLayout.embedded (attach c) (FiniteLayout.undirected (s c)) x y

def finiteEdge (s : Sample) (n : Nat) (x y : Point) : Prop :=
  ∃ c ∈ centers n, FiniteLayout.embedded (attach c) (FiniteLayout.undirected (s c)) x y

theorem all_edges_from_interior (n : Nat) (s : Sample) {x y : Point} (hx : x ∈ balls n) :
    infiniteEdge s x y ↔ finiteEdge s n x y := by
  constructor
  · rintro ⟨c,hc,a,b,ha,hb,hstate⟩
    have hmem := ((mem_balls n x).mp hx).2 c (CellBonds.decodeSlot a.val) hc ha.symm
    exact ⟨c,hmem,a,b,ha,hb,hstate⟩
  · rintro ⟨c,hc,hp⟩
    exact ⟨c,((mem_centers n c).mp hc).2,hp⟩

/-- First-exit localization is independent of the geometry and of local laws. -/
theorem local_first_exit {V : Type} (global inner : V → V → Prop) (o : V) (ball : List V)
    (sub : ∀ x y, inner x y → global x y)
    (atInterior : ∀ x ∈ ball, ∀ y, global x y → inner x y) :
    Exhaustion.ReachesOutside global o ball ↔ ∃ x, Walk inner o x ∧ x ∉ ball := by
  classical
  constructor
  · rintro ⟨x,hwalk,hout⟩
    have h : (Walk inner o x ∧ x ∈ ball) ∨ ∃ z, Walk inner o z ∧ z ∉ ball := by
      clear hout
      induction hwalk with
      | nil =>
        by_cases h : o ∈ ball
        · exact .inl ⟨.nil,h⟩
        · exact .inr ⟨o,.nil,h⟩
      | @snoc x y _ edge ih =>
        rcases ih with ⟨inside,hx⟩ | escaped
        · have hy := Walk.snoc inside (atInterior x hx y edge)
          by_cases h : y ∈ ball
          · exact .inl ⟨hy,h⟩
          · exact .inr ⟨y,hy,h⟩
        · exact .inr escaped
    exact h.elim (fun a => False.elim (hout a.2)) id
  · rintro ⟨x,h,hout⟩
    refine ⟨x,?_,hout⟩
    clear hout
    induction h with
    | nil => exact .nil
    | snoc _ edge ih => exact .snoc ih (sub _ _ edge)

def outlet (n : Nat) (p : Point) : Prop :=
  ∃ c ∈ centers n, ∃ i, p = tip c i ∧ neighbour c i ∉ centers n

def boundaryBase (n : Nat) : Option Point → Option Point → Prop
  | some p, none => outlet n p
  | _, _ => False

def port (n k : Nat) (i : Ports) : Option Point :=
  some (attach ((centers n)[k]?.getD (0,0)) i)

def window (o : Point) (n : Nat) : InfiniteComparison.Window (Option Point) where
  cells := (centers n).length
  base := boundaryBase n
  port := port n
  source := some o
  target := none

def read (n : Nat) (s : Sample) := (centers n).map s

private theorem mapped_layers {A T V : Type} (attachAt : A → T → V) (states : A → State T)
    (p : Nat → T → V) (k : Nat) (ls : List A) (x y : V)
    (align : ∀ (j : Nat) (hj : j < ls.length), p (k+j) = attachAt (ls[j])) :
    FiniteLayout.layers p k (ls.map states) x y ↔
    ∃ a ∈ ls, FiniteLayout.embedded (attachAt a) (FiniteLayout.undirected (states a)) x y := by
  induction ls generalizing k with
  | nil => simp [FiniteLayout.layers]
  | cons a ls ih =>
    have ha : p k = attachAt a := by
      have h := align 0 (by simp)
      rw [Nat.add_zero] at h
      exact h
    have tailAlign (j : Nat) (hj : j < ls.length) : p (k+1+j) = attachAt (ls[j]) := by
      have h := align (j+1) (by simpa using hj)
      simpa [Nat.add_assoc,Nat.add_comm 1] using h
    simp [FiniteLayout.layers,ha,ih (k+1) tailAlign]

private theorem window_layers (n : Nat) (s : Sample) (x y : Option Point) :
    FiniteLayout.layers (port n) 0 (read n s) x y ↔
    ∃ c ∈ centers n, FiniteLayout.embedded (fun i => some (attach c i))
      (FiniteLayout.undirected (s c)) x y := by
  apply mapped_layers (fun c i => some (attach c i)) s (port n) 0 (centers n)
  intro j hj
  funext i
  simp [port, List.getElem?_eq_getElem hj]

private theorem window_inner (n : Nat) (s : Sample) (x y : Point) :
    FiniteLayout.full (boundaryBase n) (port n) (read n s) (some x) (some y) ↔ finiteEdge s n x y := by
  simp [FiniteLayout.full,FiniteLayout.undirected,boundaryBase,window_layers,finiteEdge,
    FiniteLayout.embedded]

private theorem window_ghost (n : Nat) (s : Sample) (x : Point) :
    FiniteLayout.full (boundaryBase n) (port n) (read n s) (some x) none ↔ outlet n x := by
  simp [FiniteLayout.full,FiniteLayout.undirected,boundaryBase,window_layers,FiniteLayout.embedded]

/-- A wired-boundary walk reaches its first ghost through a genuine outlet.
No restrictions on edges departing from a ghost are required. -/
theorem wire_first_exit {V : Type} (net : Option V → Option V → Prop) (inner : V → V → Prop)
    (exitAt : V → Prop) (o : V)
    (ss : ∀ x y, net (some x) (some y) ↔ inner x y)
    (sn : ∀ x, net (some x) none ↔ exitAt x) :
    Walk net (some o) none ↔ ∃ x, Walk inner o x ∧ exitAt x := by
  constructor
  · intro h
    have invariant (v : Option V) (hv : Walk net (some o) v) :
        (∃ x, v = some x ∧ Walk inner o x) ∨ ∃ x, Walk inner o x ∧ exitAt x := by
      induction hv with
      | nil => exact .inl ⟨o,rfl,.nil⟩
      | @snoc a b _ e ih =>
        rcases ih with ⟨x,rfl,pth⟩ | esc
        · cases b with
          | none => exact .inr ⟨x,pth,(sn x).mp e⟩
          | some y => exact .inl ⟨y,rfl,.snoc pth ((ss x y).mp e)⟩
        · exact .inr esc
    rcases invariant none h with ⟨_,no,_⟩ | esc
    · contradiction
    · exact esc
  · rintro ⟨x,path,exit⟩
    apply Walk.snoc (y := some x) (z := none) _ ((sn x).mpr exit)
    clear exit
    induction path with
    | nil => exact .nil
    | snoc _ e ih => exact .snoc ih ((ss _ _).mpr e)

private theorem reachable_outlet (n : Nat) (s : Sample) {o x : Point} (ho : o ∈ balls n)
    (h : Walk (finiteEdge s n) o x) (hx : x ∉ balls n) : outlet n x := by
  cases h with
  | nil => exact False.elim (hx ho)
  | snoc _ e =>
    obtain ⟨c,hc,_,b,_,hb,_⟩ := e
    subst x
    exact ⟨c,hc,_,rfl,(boundary_iff_omitted n hc _).mp hx⟩

/-- Actual first-exit event equality for every assignment of six-terminal relations. -/
theorem firstExit (n : Nat) (s : Sample) (o : Point) (ho : o ∈ balls n) :
    Exhaustion.ReachesOutside (infiniteEdge s) o (balls n) ↔
    (window o n).connected (read n s) = true := by
  rw [local_first_exit (infiniteEdge s) (finiteEdge s n) o (balls n)
    (fun _ _ ⟨c,hc,hs⟩ => ⟨c,((mem_centers n c).mp hc).2,hs⟩)
    (fun _ hx _ e => (all_edges_from_interior n s hx).mp e)]
  change _ ↔ FiniteLayout.connected (boundaryBase n) (port n) (some o) none (read n s) = true
  simp only [FiniteLayout.connected,decide_eq_true_eq]
  rw [wire_first_exit _ _ _ _ (window_inner n s) (window_ghost n s)]
  constructor
  · rintro ⟨x,h,hx⟩
    exact ⟨x,h,reachable_outlet n s ho h hx⟩
  · rintro ⟨x,h,c,hc,i,rfl,hout⟩
    exact ⟨_,h,(boundary_iff_omitted n hc i).mpr hout⟩

def origin : Point := tip (0,0) .s0

theorem origin_in_all (n : Nat) : origin ∈ balls n := by
  apply (mem_balls _ _).mpr
  constructor
  · simp [origin,tip,displacement,step,prev,hole,add,bounded]
    omega
  · intro c i hc he
    have zeroCol : colour (0,0) = 0 := rfl
    rcases (shared_terminal_iff zeroCol hc).mp he.symm with ⟨eq,_⟩ | ⟨eq,_⟩
    · subst c
      apply (mem_centers _ _).mpr
      simp [bounded,colour]
      omega
    · rw [eq]
      apply (mem_centers _ _).mpr
      simp [bounded,colour,neighbour,displacement,step,prev,add]
      omega

/-- The fixed origin is a shared terminal for every window, including the initial box. -/
theorem fixed_firstExit (n : Nat) (s : Sample) :
    Exhaustion.ReachesOutside (infiniteEdge s) origin (balls n) ↔
      (window origin n).connected (read n s) = true := firstExit n s origin (origin_in_all n)

private theorem axis_nodup (n : Nat) : (axis n).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ List.nodup_range
  intro a b hab heq
  change (a : Int)-n = (b : Int)-n at heq
  omega

private theorem rectangle_nodup {xs ys : List Int} (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap (fun x => ys.map fun y => (x,y))).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hx
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨List.pairwise_map.mpr (List.Pairwise.imp (fun h eq => h (congrArg Prod.snd eq)) hy),
      ih ht,?_⟩
    intro p hp q hq eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,hb,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
    have he : a = b := congrArg Prod.fst eq
    exact ha (he ▸ hb)

/-- Reading a window never samples the same centre twice. -/
theorem centers_nodup (n : Nat) : (centers n).Nodup :=
  List.Pairwise.filter _ (rectangle_nodup (axis_nodup _) (axis_nodup _))

open MeasureExhaustion ProductComparison InfiniteComparison

/-- The remaining probabilistic input for a coordinate sample is precisely its
finite-dimensional independent law, tested on all observables of a box. -/
def Cylinders {Ω R : Type} [LE R] [Add R] [OfNat R 0] [OfNat R 1]
    (μ : Probability Ω R) (embed : Rat → R) (sample : Ω → Sample) (law : List (State Ports)) : Prop :=
  ∀ n (f : List (State Ports) → Bool),
    μ.measurable (fun ω => f (read n (sample ω)) = true) ∧
    μ.mass (fun ω => f (read n (sample ω)) = true) =
      embed (probability (List.replicate (centers n).length law) f)

def restriction {Ω R : Type} [LE R] [Add R] [OfNat R 0] [OfNat R 1]
    (μ : Probability Ω R) (embed : Rat → R) (sample : Ω → Sample) (law : List (State Ports))
    (cyl : Cylinders μ embed sample law) :
    Restriction μ embed (fun ω => infiniteEdge (sample ω)) origin balls (window origin) law where
  read n ω := read n (sample ω)
  cylinder := cyl
  firstExit n ω := fixed_firstExit n (sample ω)

/-- Infinite-component comparison on the concrete terminal graph. Only the
product measure, its cylinder laws and the ordered embedding of rationals remain inputs. -/
theorem coordinate_infinite_order {Ω Γ R : Type} [LE R] [Add R] [OfNat R 0] [OfNat R 1]
    [MassScalars R] (q : TestCase) (μ : Probability Ω R) (ν : Probability Γ R)
    (embed : Rat → R) (mono : ∀ {a b}, a ≤ b → embed a ≤ embed b)
    (low : Ω → Sample) (high : Γ → Sample)
    (lowLaw : Cylinders μ embed low (verifiedTile q).m)
    (highLaw : Cylinders ν embed high (verifiedTile q).k) :
    μ.mass (fun ω => Exhaustion.InfiniteComponent (infiniteEdge (low ω)) origin) ≤
    ν.mass (fun ω => Exhaustion.InfiniteComponent (infiniteEdge (high ω)) origin) :=
  certified_infinite_order q μ ν embed mono _ _ origin balls balls_grow balls_cover
    (window origin) (restriction μ embed low _ lowLaw) (restriction ν embed high _ highLaw)

end KagomeWindows
