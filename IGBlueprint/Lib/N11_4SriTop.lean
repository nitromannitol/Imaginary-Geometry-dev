import IGBlueprint.Lib.N3_2ChartData
import IGBlueprint.Lib.N11_4RgdFam
import IGBlueprint.Lib.N11_4ShkSig
import IGBlueprint.Lib.N11_4RfcExc

/-! # Node 11.4, `CodeStep`: conditions on all points of the boundary are Borel

`all_gd`: a condition on all points of a σ-compact space is Borel in the parameter if it is a Gδ set. `all_ray`: so for the picture of an interval of a ray under
a chart, and two curves. `all_line`: the same for a closed condition on the whole line. `all_half`: a curve does not enter the picture of the half plane. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sri
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
local instance : LocallyCompactSpace H := N1_1.isOpen_H.locallyCompactSpace

theorem all_gd {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] [SigmaCompactSpace Y] {p : X → Y → Prop}
    (h : IsGδ {z : X × Y | p z.1 z.2}) : MeasurableSet {x | ∀ y, p x y} := by
  obtain ⟨f, hf, e⟩ := h.eq_iInter_nat
  have e1 : {x | ∀ y, p x y} = ⋂ n, {x | ∀ y, (x, y) ∈ f n} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    have h1 : ∀ y, p x y ↔ ∀ n, (x, y) ∈ f n := fun y => by
      have := Set.ext_iff.1 e (x, y)
      simpa only [mem_iInter, mem_ofPred_eq] using this
    exact ⟨fun h n y => (h1 y).1 (h y) n, fun h y => (h1 y).2 fun n => h n y⟩
  rw [e1]
  exact MeasurableSet.iInter fun n => all_open (p := fun x y => (x, y) ∈ f n) (hf n)

/-- Two curves and a chart. -/
abbrev Dat := Curve × Curve × BankMap

/-- Two curves, as paths with their clock, and a point. -/
abbrev Tst := RawCurve × RawCurve × Sph

/-- What is tested at the point `v` of the line. -/
def tst (x : Dat) (v : ℝ) : Tst := (x.1.rep, x.2.1.rep, fillChart x.2.2 (realPt v))

theorem tst_eq (x : Dat) (v : ℝ) : tst x v = (x.1.rep, x.2.1.rep, x.2.2 (wallPt v)) := by
  unfold tst; rw [fill_at _ (N9_8.realPt_mem_closure_half v)]; rfl

theorem meas_raw : Measurable fun x : Dat => ((x.1.rep, x.2.1.rep, x.2.2) : RawCurve × RawCurve × BankMap) :=
  (CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk ((CurveRepMeasurable.measurable_rep.comp measurable_snd.fst).prodMk measurable_snd.snd)

/-- **A Gδ condition on the picture of an open interval of a ray.** -/
theorem all_ray {G : Set Tst} (hG : IsGδ G) (t : Side) (p q : ℝ) : MeasurableSet {x : Dat | ∀ r ∈ Ioo p q, tst x (t.sign * r) ∈ G} := by
  let : LocallyCompactSpace (Ioo p q) := isOpen_Ioo.locallyCompactSpace
  have h := all_gd (X := RawCurve × RawCurve × BankMap) (Y := Ioo p q) (p := fun x r => (x.1, x.2.1, x.2.2 (wallPt (t.sign * r))) ∈ G)
    (hG.preimage (f := fun z : (RawCurve × RawCurve × BankMap) × Ioo p q => (z.1.1, z.1.2.1, z.1.2.2 (wallPt (t.sign * z.2)))) (by fun_prop))
  refine (congrArg MeasurableSet (Set.ext fun x => ?_)).mp (meas_raw h)
  exact ⟨fun h r hr => by rw [tst_eq]; exact h ⟨r, hr⟩, fun h r => by have := h r r.2; rwa [tst_eq] at this⟩

/-- **A closed condition on a set of points of the line.** -/
theorem all_line {G : Set Tst} (hG : IsClosed G) (S : Set ℝ) : MeasurableSet {x : Dat | ∀ v ∈ S, tst x v ∈ G} := by
  have h := all_closed (X := RawCurve × RawCurve × BankMap) (Y := S) (p := fun x r => (x.1, x.2.1, x.2.2 (wallPt r)) ∈ G)
    fun r => hG.preimage (f := fun z : RawCurve × RawCurve × BankMap => (z.1, z.2.1, z.2.2 (wallPt r))) (by fun_prop)
  refine (congrArg MeasurableSet (Set.ext fun x => ?_)).mp (meas_raw h)
  exact ⟨fun h r hr => by rw [tst_eq]; exact h ⟨r, hr⟩, fun h r => by have := h r r.2; rwa [tst_eq] at this⟩

theorem trace_rep (c : Curve) : c.trace = range c.rep := N11_4Rfc.trace_rep c

/-- The point is on the first curve. -/
def on₁ : Set Tst := {z | z.2.2 ∈ range z.1}
/-- The point is on the second curve. -/
def on₂ : Set Tst := {z | z.2.2 ∈ range z.2.1}

theorem closed_on₁ : IsClosed on₁ := closed_hits (f := fun z : Tst => z.1) (g := fun z => z.2.2) (by fun_prop) (by fun_prop)
theorem closed_on₂ : IsClosed on₂ := closed_hits (f := fun z : Tst => z.2.1) (g := fun z => z.2.2) (by fun_prop) (by fun_prop)

theorem mem_on₁ {x : Dat} {v : ℝ} : tst x v ∈ on₁ ↔ fillChart x.2.2 (realPt v) ∈ x.1.trace := by rw [trace_rep]; rfl
theorem mem_on₂ {x : Dat} {v : ℝ} : tst x v ∈ on₂ ↔ fillChart x.2.2 (realPt v) ∈ x.2.1.trace := by rw [trace_rep]; rfl

/-- **A curve does not enter the picture of the half plane.** -/
theorem all_half : MeasurableSet {x : Curve × BankMap | ∀ p ∈ half, fillChart x.2 p ∉ x.1.trace} := by
  have h := all_open (X := RawCurve × BankMap) (Y := H) (p := fun x z => x.2 (upperPt z) ∉ range x.1)
    (closed_hits (f := fun z : (RawCurve × BankMap) × H => z.1.1) (g := fun z => z.1.2 (upperPt z.2)) (by fun_prop) (by fun_prop)).isOpen_compl
  refine (congrArg MeasurableSet (Set.ext fun x => ?_)).mp
    (((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk measurable_snd : Measurable fun x : Curve × BankMap => (x.1.rep, x.2)) h)
  constructor
  · rintro h _ ⟨z, hz, rfl⟩
    rw [fill_at _ (subset_closure (N6_6.pt_mem_half hz)), trace_rep]; exact h ⟨z, hz⟩
  · intro h z
    have := h (pt z) (N6_6.pt_mem_half z.2)
    rwa [fill_at _ (subset_closure (N6_6.pt_mem_half z.2)), trace_rep] at this

/-- The picture of the half plane is in the half plane. -/
theorem all_up : MeasurableSet {F : BankMap | ∀ p ∈ half, fillChart F p ∈ half} := by
  have h := all_open (X := BankMap) (Y := H) (p := fun x z => x (upperPt z) ∈ half) (N1_1.isOpen_half.preimage (by fun_prop))
  refine (congrArg MeasurableSet (Set.ext fun x => ?_)).mp h
  constructor
  · rintro h _ ⟨z, hz, rfl⟩
    rw [fill_at _ (subset_closure (N6_6.pt_mem_half hz))]; exact h ⟨z, hz⟩
  · intro h z
    have := h (pt z) (N6_6.pt_mem_half z.2)
    rwa [fill_at _ (subset_closure (N6_6.pt_mem_half z.2))] at this

/-- A curve lies in the picture of the closed half plane. -/
theorem all_in : MeasurableSet {x : Curve × BankMap | x.1.trace ⊆ fillChart x.2 '' closure half} := by
  have h := all_closed (X := RawCurve × BankMap) (Y := unitInterval) (p := fun x u => x.1 u ∈ range x.2)
    fun u => closed_hits (f := fun x : RawCurve × BankMap => x.2) (g := fun x => x.1 u) (by fun_prop) (by fun_prop)
  refine (congrArg MeasurableSet (Set.ext fun x => ?_)).mp
    (((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk measurable_snd : Measurable fun x : Curve × BankMap => (x.1.rep, x.2)) h)
  have e : fillChart x.2 '' closure half = range x.2 := by
    ext p
    exact ⟨fun ⟨z, hz, e⟩ => ⟨⟨z, hz⟩, (fill_at _ hz).symm.trans e⟩, fun ⟨z, e⟩ => ⟨z, z.2, (fill_at _ z.2).trans e⟩⟩
  show (∀ u, x.1.rep u ∈ range x.2) ↔ x.1.trace ⊆ fillChart x.2 '' closure half
  rw [e, trace_rep]
  exact ⟨fun h => by rintro _ ⟨u, rfl⟩; exact h u, fun h u => h ⟨u, rfl⟩⟩

end IGBlueprint.Lib.N11_4Sri
