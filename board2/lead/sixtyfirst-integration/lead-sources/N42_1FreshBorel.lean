import IGBlueprint.Lib.N42_1RecordOperations
import IGBlueprint.Lib.N14_1Meas
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N19_2

/-! A fresh local curve has a Borel test in the actual old chart code.
Countably many closed positive-time tails of the local curve avoid the
entire old trace. This includes the terminal contact. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Topology
open scoped Classical

namespace IGBlueprint.Lib.N42_1FreshBorel

open N42_1ChartRead N42_1RecordOperations
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty K := ⟨⟨pole,N1_1.pole_mem_closure_half⟩⟩

abbrev Input := C(K,Sph) × Curve × Curve

/-- The total chart evaluation is continuous on its actual closed domain. -/
theorem eval_continuousOn (F : C(K,Sph)) : ContinuousOn (eval F) (closure half) := by
  rw [continuousOn_iff_continuous_restrict]
  convert F.continuous using 1
  funext z
  simp [eval,z.2]

/-- Positive-time local tails must miss the old curve under the same
continuous chart code. -/
def freshTest (p : Input) : Prop :=
  ∀ n : ℕ, Disjoint (mapCurve p.1 (p.2.1.part (1/((n:ℝ)+2)) 1)).trace p.2.2.trace

/-- No measurable selection of a fresh chart, nor limit of its graph
values, is required for the accumulated trace test. -/
theorem measurableSet_freshTest : MeasurableSet {p : Input | freshTest p} := by
  have hdis : MeasurableSet {p : Curve × Curve | Disjoint p.1.trace p.2.trace} :=
    N14_1.measurableSet_disjoint_window (a:=0) (b:=1) zero_lt_one
  rw [show {p : Input | freshTest p} = ⋂ n : ℕ, {p : Input |
    Disjoint (mapCurve p.1 (p.2.1.part (1/((n:ℝ)+2)) 1)).trace p.2.2.trace} by ext p; simp [freshTest]]
  apply MeasurableSet.iInter
  intro n
  exact ((measurable_mapCurve.comp (measurable_fst.prodMk
    ((N17_2Step.measurable_part measurable_const measurable_const).comp measurable_snd.fst))).prodMk
      measurable_snd.snd) hdis

/-- For a simple local curve rooted at zero in the closed half-plane,
the Borel test means exactly that every other local point maps outside
the preceding physical trace. -/
theorem freshTest_iff {F : C(K,Sph)} {q old : Curve} (htr : q.trace⊆closure half)
    (hS : q.Simple) (h0 : q.start=realPt 0) : freshTest (F,q,old) ↔
      ∀ z∈q.trace,z≠realPt 0 → eval F z∉old.trace := by
  have ht (n : ℕ) : (mapCurve F (q.part (1/((n:ℝ)+2)) 1)).trace =
      eval F '' (q.run '' Icc (1/((n:ℝ)+2)) 1) := by
    have hpos : (0:ℝ)≤1/((n:ℝ)+2) := by positivity
    have hle : (1:ℝ)/((n:ℝ)+2)≤1 := by
      apply (div_le_one (by positivity)).2
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hpart := N15_1.trace_part q hpos hle le_rfl
    have hpart' : (q.part (1/((n:ℝ)+2)) 1).trace⊆closure half := by
      rw [hpart]
      exact (image_mono (fun t ht => ⟨hpos.trans ht.1,ht.2⟩ : Icc (1/((n:ℝ)+2)) 1 ⊆ unitInterval)).trans htr
    rw [mapCurve_eq (eval_continuousOn F) (fun z=>by simp [eval,z.2]) hpart',
      N19_2.trace_map_eq hpart' (eval_continuousOn F),hpart]
  constructor
  · intro h z hz hne hOld
    obtain ⟨t,ht',rfl⟩ := hz
    have hpos : 0<t := lt_of_le_of_ne ht'.1 (fun he=>hne (by rw [←he];exact h0))
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hpos
    have hn' : 1/((n:ℝ)+2)≤1/((n:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have hh := h n
    rw [ht n] at hh
    exact Set.disjoint_left.1 hh ⟨q.run t,⟨t,⟨hn'.trans hn.le,ht'.2⟩,rfl⟩,rfl⟩ hOld
  · intro h n
    change Disjoint (mapCurve F (q.part (1/((n:ℝ)+2)) 1)).trace old.trace
    rw [ht n]
    apply Set.disjoint_left.2
    rintro _ ⟨_,⟨t,ht',rfl⟩,rfl⟩ hOld
    have hpos : 0<t := (by positivity : 0<1/((n:ℝ)+2)).trans_le ht'.1
    have hti : t∈unitInterval := ⟨hpos.le,ht'.2⟩
    have hne : q.run t≠realPt 0 := fun he => hpos.ne' (hS hti unitInterval.zero_mem (he.trans h0.symm))
    exact h (q.run t) ⟨t,hti,rfl⟩ hne hOld

end IGBlueprint.Lib.N42_1FreshBorel

#print axioms IGBlueprint.Lib.N42_1FreshBorel.eval_continuousOn
#print axioms IGBlueprint.Lib.N42_1FreshBorel.measurableSet_freshTest
#print axioms IGBlueprint.Lib.N42_1FreshBorel.freshTest_iff
