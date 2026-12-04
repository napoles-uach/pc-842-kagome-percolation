import MathlibProbability
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PhysicalInfinity

/-! Shared uniform coordinates for homogeneous Kagome bond percolation. -/
namespace MathlibCoupling

open MeasureTheory Set KagomeGeometry VerifiedCell
open scoped BigOperators

abbrev Mask := Fin 18 → Bool
abbrev Block := Fin 18 → ℝ
abbrev Sample := Point → Block

noncomputable def uniform : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure uniform where
  measure_univ := by simp [uniform,Real.volume_Ioc]

noncomputable def blockUniform : Measure Block := Measure.pi fun _ : Fin 18 => uniform
noncomputable instance : IsProbabilityMeasure blockUniform := by unfold blockUniform; infer_instance

noncomputable def law : Measure Sample := Measure.infinitePi fun _ : Point => blockUniform
noncomputable instance : IsProbabilityMeasure law := by unfold law; infer_instance

noncomputable def bits (p : ℝ) (u : Block) : Mask := fun k => decide (u k ≤ p)

noncomputable def maskWeight (p : ℝ) (b : Mask) : ℝ := ∏ i, if b i then p else 1-p

private def strip (p : ℝ) (openBit : Bool) : Set ℝ :=
  if openBit then Iic p else (Iic p)ᶜ

private theorem strip_meas (p : ℝ) (b : Bool) : MeasurableSet (strip p b) := by
  cases b <;> simp [strip]

private theorem strip_prob (p : ℝ) (hp : p ∈ Icc 0 1) (b : Bool) :
    uniform.real (strip p b) = if b then p else 1-p := by
  have interval : Iic p ∩ Ioc 0 1 = Ioc 0 p := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Ioc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hp.2⟩⟩
  have hit : uniform.real (Iic p) = p := by
    rw [measureReal_def, uniform, Measure.restrict_apply measurableSet_Iic, interval,
        Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hp.1]
  cases b
  · change uniform.real (Iic p)ᶜ = 1-p
    rw [probReal_compl_eq_one_sub measurableSet_Iic,hit]
  · simpa [strip] using hit

private theorem fiber_rectangle (p : ℝ) (b : Mask) :
    {u : Block | bits p u = b} = Set.pi univ (fun i => strip p (b i)) := by
  ext u
  simp only [Set.mem_setOf_eq,Set.mem_pi,Set.mem_univ,true_implies]
  constructor
  · intro h i
    rw [← h]
    by_cases yes : u i ≤ p <;> simp [bits,strip,yes]
    exact lt_of_not_ge yes
  · intro h
    funext i
    have hi := h i
    cases hb : b i <;> simp [strip,hb] at hi <;> simp [bits,hi,not_le.mpr]

theorem mask_measurable (p : ℝ) (b : Mask) : MeasurableSet {u : Block | bits p u = b} := by
  rw [fiber_rectangle]
  exact MeasurableSet.pi (Set.to_countable _) (fun i _ => strip_meas _ _)

theorem mask_mass (p : ℝ) (hp : p ∈ Icc 0 1) (b : Mask) :
    blockUniform.real {u : Block | bits p u = b} = maskWeight p b := by
  rw [fiber_rectangle,measureReal_def,blockUniform,Measure.pi_pi,ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact strip_prob p hp (b i)

private noncomputable def part (p : ℝ) (test : Mask → Prop) (b : Mask) : Set Block := by
  classical
  exact if test b then {u | bits p u = b} else ∅

private theorem partition (p : ℝ) (test : Mask → Prop) :
    {u : Block | test (bits p u)} = ⋃ b, part p test b := by
  classical
  ext u
  simp only [mem_setOf_eq,mem_iUnion]
  constructor
  · intro h
    exact ⟨bits p u,by simp [part,h]⟩
  · rintro ⟨b,h⟩
    by_cases ht : test b
    · have eq : bits p u = b := by simpa [part,ht] using h
      exact eq ▸ ht
    · simp [part,ht] at h

private theorem part_meas (p : ℝ) (test : Mask → Prop) (b : Mask) :
    MeasurableSet (part p test b) := by
  classical
  by_cases h : test b
  · simpa only [part,if_pos h] using mask_measurable p b
  · simp [part,h]

theorem block_test_measurable (p : ℝ) (test : Mask → Prop) :
    MeasurableSet {u : Block | test (bits p u)} := by
  rw [partition]
  exact MeasurableSet.iUnion (part_meas p test)

open scoped Classical in
theorem block_observe (p : ℝ) (hp : p ∈ Icc 0 1) (test : Mask → Prop) :
    blockUniform.real {u | test (bits p u)} =
      ∑ b : Mask, if test b then maskWeight p b else 0 := by
  classical
  have hd : Pairwise (fun b d => Disjoint (part p test b) (part p test d)) := by
    intro b d h
    by_cases hb : test b <;> by_cases hd : test d <;> simp [part,hb,hd]
    exact Set.disjoint_left.mpr (fun ⦃_⦄ e f => h (e.symm.trans f))
  rw [partition, measureReal_iUnion_fintype hd (part_meas p test)]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : test b <;> simp [part,h,mask_mass p hp]

def rowAt (k : Fin 18) : Nat × Nat × Nat :=
  (CellBonds.kagomeEdges 0)[k.val]'(by rw [CellBonds.kagome_length];exact k.isLt)

private theorem row_bounds (k : Fin 18) : (rowAt k).1 < 12 ∧ (rowAt k).2.1 < 12 := by
  have hh : (CellBonds.kagomeEdges 0).all (fun r => decide (r.1 < 12 ∧ r.2.1 < 12)) = true := rfl
  exact of_decide_eq_true (List.all_eq_true.mp hh _ (List.getElem_mem _))

def edgeAt (k : Fin 18) : Fin 12 × Fin 12 :=
  (⟨(rowAt k).1,(row_bounds k).1⟩,⟨(rowAt k).2.1,(row_bounds k).2⟩)

def chosen (b : Mask) : List (Fin 12 × Fin 12) :=
  ((List.finRange 18).filter (fun k => b k)).map edgeAt

def maskEdge (b : Mask) (a z : Fin 12) : Prop := (a,z) ∈ chosen b

def state (b : Mask) (i j : Ports) : Prop :=
  TwoTerminal.Walk (WiringSemantics.chosenEdge (chosen b))
    (i.castLE (by decide : 6 ≤ 12)) (j.castLE (by decide : 6 ≤ 12))

noncomputable def decode (p : ℝ) (u : Block) := state (bits p u)

noncomputable def bonds (p : ℝ) (ω : Sample) : PhysicalInfinity.Bonds 12 :=
  fun c => maskEdge (bits p (ω c))

theorem decode_eq_projected (p : ℝ) (ω : Sample) :
    PhysicalInfinity.projected PhysicalInfinity.kagome (bonds p ω) = fun c => decode p (ω c) := rfl

def activeEvent (p : ℝ) : Set Sample := fun ω =>
  Exhaustion.InfiniteComponent (PhysicalInfinity.physicalEdge PhysicalInfinity.kagome (bonds p ω))
    KagomeWindows.origin

noncomputable def oneArm (p : ℝ) := law.real (activeEvent p)

private theorem open_le {p q : ℝ} (hpq : p ≤ q) (u : Block) {a z : Fin 12}
    (h : maskEdge (bits p u) a z) : maskEdge (bits q u) a z := by
  obtain ⟨k,hk,he⟩ := List.mem_map.mp h
  obtain ⟨hm,cond⟩ := List.mem_filter.mp hk
  have half : u k ≤ p := of_decide_eq_true cond
  exact List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨hm,decide_eq_true (half.trans hpq)⟩,he⟩

theorem event_monotone : Monotone activeEvent := by
  intro p q hpq ω fromP tooSmall
  apply fromP
  obtain ⟨xs,hxs⟩ := tooSmall
  refine ⟨xs,fun x h => hxs x (h.mono ?_)⟩
  intro x y e
  obtain ⟨c,hc,a,b,hx,hy,he | he⟩ := e
  · exact ⟨c,hc,a,b,hx,hy,.inl (open_le hpq (ω c) he)⟩
  · exact ⟨c,hc,a,b,hx,hy,.inr (open_le hpq (ω c) he)⟩

theorem oneArm_monotone : Monotone oneArm :=
  fun _ _ hpq => measureReal_mono (event_monotone hpq)

private theorem count_exists {Ω A : Type*} [MeasurableSpace Ω] [Countable A]
    (P : A → Ω → Prop) (h : ∀ a, MeasurableSet {ω | P a ω}) :
    MeasurableSet {ω | ∃ a, P a ω} := by
  have eq : {ω | ∃ a, P a ω} = ⋃ a, {ω | P a ω} := Set.ext fun _ => Set.mem_iUnion.symm
  rw [eq]
  exact MeasurableSet.iUnion h

private theorem count_forall {Ω A : Type*} [MeasurableSpace Ω] [Countable A]
    (P : A → Ω → Prop) (h : ∀ a, MeasurableSet {ω | P a ω}) :
    MeasurableSet {ω | ∀ a, P a ω} := by
  have eq : {ω | ∀ a, P a ω} = ⋂ a, {ω | P a ω} := Set.ext fun _ => Set.mem_iInter.symm
  rw [eq]
  exact MeasurableSet.iInter h

private theorem const_set {Ω : Type*} [MeasurableSpace Ω] (P : Prop) :
    MeasurableSet { _ω : Ω | P } := by
  by_cases h : P <;> simp [h]

private theorem edge_meas (p : ℝ) (x y : Point) :
    MeasurableSet {ω | PhysicalInfinity.physicalEdge PhysicalInfinity.kagome (bonds p ω) x y} := by
  apply count_exists
  intro c
  apply (const_set (Ω := Sample) (colour c = 0)).inter
  apply count_exists
  intro a
  apply count_exists
  intro b
  apply (const_set (Ω := Sample) (PhysicalInfinity.kagome.chart c a = x)).inter
  apply (const_set (Ω := Sample) (PhysicalInfinity.kagome.chart c b = y)).inter
  change MeasurableSet ((fun ω : Sample => ω c) ⁻¹' {u : Block |
    maskEdge (bits p u) a b ∨ maskEdge (bits p u) b a})
  exact (measurable_pi_apply (X := fun _ : Point => Block) c) (block_test_measurable p
    (fun z => maskEdge z a b ∨ maskEdge z b a))

private def steps {Ω V : Type} (e : Ω → V → V → Prop) (o : V) : Nat → Ω → V → Prop
  | 0, _, x => o=x
  | n+1, ω, x => ∃ y, steps e o n ω y ∧ e ω y x

private theorem walk_steps {Ω V : Type} (e : Ω → V → V → Prop) (ω : Ω) (o x : V) :
    Exhaustion.Walk (e ω) o x ↔ ∃ n, steps e o n ω x := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨0,rfl⟩
    | snoc _ edge ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n+1,_,hn,edge⟩
  · rintro ⟨n,hn⟩
    induction n generalizing x with
    | zero => change o = x at hn; subst x; exact .nil
    | succ n ih =>
      obtain ⟨y,previous,edge⟩ := hn
      exact .snoc (ih y previous) edge

private theorem walk_measurable {Ω V : Type} [MeasurableSpace Ω] [Countable V]
    (e : Ω → V → V → Prop) (h : ∀ x y, MeasurableSet {ω | e ω x y}) (o x : V) :
    MeasurableSet {ω | Exhaustion.Walk (e ω) o x} := by
  simp only [walk_steps]
  apply count_exists
  intro n
  induction n generalizing x with
  | zero => exact const_set (Ω := Ω) (o=x)
  | succ n ih =>
    apply count_exists
    intro y
    exact (ih y).inter (h y x)

/-- The infinite-component event is measurable on the physical bond product. -/
theorem active_measurable (p : ℝ) : MeasurableSet (activeEvent p) := by
  let e := fun ω => PhysicalInfinity.physicalEdge PhysicalInfinity.kagome (bonds p ω)
  have eq : activeEvent p = {ω | ∀ n, Exhaustion.ReachesOutside (e ω) KagomeWindows.origin
      (KagomeWindows.balls n)} := Set.ext (fun ω =>
    (Exhaustion.outside_all_balls_iff_infinite _ _ _ KagomeWindows.balls_grow KagomeWindows.balls_cover).symm)
  rw [eq]
  apply count_forall
  intro n
  apply count_exists
  intro x
  exact (walk_measurable e (edge_meas p) _ x).inter (const_set (Ω := Sample) (x ∉ KagomeWindows.balls n))

/-- Complete patterns on distinct cells have independent Bernoulli probabilities. -/
theorem finite_patterns (p : ℝ) (hp : p ∈ Icc 0 1) (cells : Finset Point)
    (pattern : Point → Mask) :
    law.real (Set.pi (cells : Set Point) (fun c => {u : Block | bits p u = pattern c})) =
      ∏ c ∈ cells, maskWeight p (pattern c) := by
  rw [measureReal_def,law,Measure.infinitePi_pi _ (fun c _ => mask_measurable p (pattern c)),
    ENNReal.toReal_prod]
  exact Finset.prod_congr rfl (fun c _ => mask_mass p hp (pattern c))

/-- This is the physical probability read through the certified terminal statistic. -/
theorem oneArm_projected (p : ℝ) :
    oneArm p = law.real {ω | Exhaustion.InfiniteComponent
      (KagomeWindows.infiniteEdge (fun c => decode p (ω c))) KagomeWindows.origin} := by
  unfold oneArm
  apply congrArg law.real
  ext ω
  exact PhysicalInfinity.kagome_infinite (bonds p ω)

/-- Each individual coordinate opens with probability p, including p=0 and p=1. -/
theorem single_bond_mass (p : ℝ) (hp : p ∈ Icc 0 1) (c : Point) (k : Fin 18) :
    law.real {ω : Sample | ω c k ≤ p} = p := by
  have inner := measurePreserving_eval (fun _ : Fin 18 => uniform) k
  have outer := measurePreserving_eval_infinitePi (fun _ : Point => blockUniform) c
  have eval : MeasurePreserving (fun ω : Sample => ω c k) law uniform := inner.comp outer
  exact (eval.measureReal_preimage measurableSet_Iic.nullMeasurableSet).trans
    (strip_prob p hp true)

end MathlibCoupling
