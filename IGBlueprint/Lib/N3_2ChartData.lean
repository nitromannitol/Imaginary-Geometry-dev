import IGBlueprint.Lib.N3_2ChartGraph

/-! A chart is witnessed by a continuous function on the closed half-sphere
and a holomorphic function on the open half-plane. Each condition is Borel. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace IGBlueprint.Lib.N3_2
open IGBlueprint
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
local instance : LocallyCompactSpace H := N1_1.isOpen_H.locallyCompactSpace

abbrev ChartData := RawCurve × BankMap × UpperMap

def upperPt (z : H) : BankDomain := ⟨pt z,subset_closure (N6_6.pt_mem_half z.2)⟩
def wallPt (x : ℝ) : BankDomain := ⟨realPt x,N9_8.realPt_mem_closure_half x⟩

@[fun_prop] theorem continuous_upperPt : Continuous upperPt :=
  (OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _
@[fun_prop] theorem continuous_wallPt : Continuous wallPt :=
  N4_5ZE.continuous_realPt.subtype_mk _

def chartDataSet (s : Side) : Set ChartData :=
  {w | Function.Injective w.2.1 ∧
    DifferentiableOn ℂ (upperVal w.2.2) H ∧
    (∀ z : H, w.2.1 (upperPt z) = pt (w.2.2 z)) ∧
    (∀ z : H, w.2.1 (upperPt z) ∈ half) ∧
    (∀ z : H, w.2.1 (upperPt z) ∉ range w.1) ∧
    (∀ t : s.ray, w.2.1 (wallPt t) ∉ half) ∧
    (∀ t : s.ray, w.2.1 (wallPt t) ∉ range w.1) ∧
    (∀ t : s.opp.ray, w.2.1 (wallPt t) ∈ range w.1) ∧
    w.2.1 (wallPt 0) ∈ range w.1 ∧
    w.2.1 ⟨pole,N17_2Chart.pole_mem⟩ ∈ range w.1 ∧
    w.2.1 (wallPt s.sign) = realPt s.sign}

theorem ray_open (s : Side) : IsOpen s.ray :=
  isOpen_lt continuous_const (continuous_const.mul continuous_id)

theorem chartDataSet_borel (s : Side) : MeasurableSet (chartDataSet s) := by
  letI : LocallyCompactSpace s.ray := (ray_open s).locallyCompactSpace
  letI : LocallyCompactSpace s.opp.ray := (ray_open s.opp).locallyCompactSpace
  unfold chartDataSet
  simp only [setOf_and]
  refine (bankMap_injective.preimage measurable_snd.fst).inter
    ((analytic_closed.measurableSet.preimage measurable_snd.snd).inter
      ((all_closed ?_).inter ((all_open ?_).inter ((all_open ?_).inter
        ((all_closed ?_).inter ((all_open ?_).inter ((all_closed ?_).inter
          ((closed_hits ?_ ?_).measurableSet.inter ((closed_hits ?_ ?_).measurableSet.inter
            (isClosed_eq (by fun_prop) continuous_const).measurableSet)))))))))
  · intro z
    exact isClosed_eq (by fun_prop) (OnePoint.continuous_coe.comp (by fun_prop))
  · exact N1_1.isOpen_half.preimage (by fun_prop)
  · exact (closed_hits (f := fun w : ChartData × H => w.1.1)
      (g := fun w => w.1.2.1 (upperPt w.2)) (by fun_prop) (by fun_prop)).isOpen_compl
  · intro t
    exact (N1_1.isOpen_half.preimage (by fun_prop : Continuous
      fun w : ChartData => w.2.1 (wallPt t))).isClosed_compl
  · exact (closed_hits (f := fun w : ChartData × s.ray => w.1.1)
      (g := fun w => w.1.2.1 (wallPt w.2)) (by fun_prop) (by fun_prop)).isOpen_compl
  · intro t
    exact closed_hits (f := fun w : ChartData => w.1) (g := fun w => w.2.1 (wallPt t))
      (by fun_prop) (by fun_prop)
  all_goals fun_prop

def fillChart (f : BankMap) (z : Sph) :=
  if h : z ∈ closure half then f ⟨z,h⟩ else pole

theorem fill_at (f : BankMap) {z : Sph} (h : z ∈ closure half) :
    fillChart f z = f ⟨z,h⟩ := dif_pos h

theorem fill_cont (f : BankMap) : ContinuousOn (fillChart f) (closure half) := by
  rw [continuousOn_iff_continuous_restrict]
  exact f.continuous.congr fun z => (fill_at f z.2).symm

theorem fill_inj {f : BankMap} (hf : Function.Injective f) :
    InjOn (fillChart f) (closure half) := by
  intro x hx y hy e
  rw [fill_at f hx,fill_at f hy] at e
  exact congrArg Subtype.val (hf e)

end IGBlueprint.Lib.N3_2
