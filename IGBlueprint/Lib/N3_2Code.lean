import IGBlueprint.Lib.N3_2Select
import IGBlueprint.Lib.N3_2Reflect
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.CurveRepMeasurable

/-! A measurable code of a simple chord missing the positive real ray. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ComplexConjugate
namespace IGBlueprint.Lib.N3_2
open IGBlueprint QuantumZipper.CA

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace BankDomain := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

def Free (c : Curve) := c.Simple ∧ halfChord c ∧ Disjoint c.realTrace Side.right.ray

theorem measurable_off (s : Side) : MeasurableSet {c : Curve | Disjoint c.realTrace s.ray} := by
  letI : LocallyCompactSpace s.ray := (ray_open s).locallyCompactSpace
  have h : MeasurableSet {r : RawCurve | ∀ t : s.ray, realPt t ∉ range r} :=
    all_open (closed_hits (f := fun w : RawCurve × s.ray => w.1)
      (g := fun w => realPt w.2) (by fun_prop)
        (N6_6.isEmbedding_realPt.continuous.comp (by fun_prop))).isOpen_compl
  convert h.preimage CurveRepMeasurable.measurable_rep using 1
  ext c
  change Disjoint c.realTrace s.ray ↔ ∀ t : s.ray, realPt t ∉ range c.rep
  rw [← N7_1C.trace_eq_range, Set.disjoint_left]
  exact ⟨fun a y hy => a hy y.2,fun a _ hx hy => a ⟨_,hy⟩ hx⟩

theorem measurable_free : MeasurableSet {c | Free c} := by
  convert N4_5I.measurableSet_good.inter (measurable_off .right) using 1
  ext c
  exact ⟨fun h => ⟨⟨h.1,h.2.1.1,h.2.1.2.1,h.2.1.2.2,
    N6_6Rec.rec_of_simple h.1 h.2.1.1 h.2.1.2.1 h.2.1.2.2⟩,h.2.2⟩,
    fun h => ⟨h.1.1,⟨h.1.2.1,h.1.2.2.1,h.1.2.2.2.1⟩,h.2⟩⟩

theorem Free.spec {c : Curve} (hc : Free c) : N9_8.ispec c 1 (incident c 1) :=
  N9_8.incident_spec (N6_6Pocket.exists_ispec hc.1 hc.2.1.1 hc.2.1.2.1 hc.2.1.2.2
    (fun h => Set.disjoint_left.1 hc.2.2 h (by norm_num [Side.ray,Side.sign])))

theorem wall_eq {s : Side} {c : Curve} {p : Pocket} (hp : N9_8.ispec c s.sign p) :
    fillChart (wallChart s c) = p.chart := by
  funext z
  by_cases hz : z ∈ closure half
  · exact wallChart_spec hp hz
  · rw [fillChart,dif_neg hz,hp.2.2.2.1 z hz]

def diskCode (c : Curve) : N3_1.Self :=
  if h : Free c then ⟨_,disk_self h.spec⟩ else
    ⟨padChart id,padChart_self (fun _ _ => differentiableAt_id) (fun _ x => x)
      rfl ⟨1,one_pos,by simp⟩⟩

theorem diskCode_eq {c : Curve} (h : Free c) {p : Pocket} (hp : N9_8.ispec c 1 p) :
    (diskCode c).val = padChart (schwarzReflect (localCoord p.chart)) := by
  have e := (wall_eq (s := .right) h.spec).symm.trans (wall_eq (s := .right) hp)
  rw [diskCode,dif_pos h]
  change padChart (schwarzReflect (localCoord (incident c 1).chart)) = _
  rw [e]

theorem measurable_fill (s : Side) (z : Sph) :
    Measurable fun c => fillChart (wallChart s c) z := by
  by_cases hz : z ∈ closure half
  · simp only [fillChart,dif_pos hz]
    exact (continuous_eval_const (⟨z,hz⟩ : BankDomain)).measurable.comp (measurable_wallChart s)
  · simp only [fillChart,dif_neg hz]
    exact measurable_const

theorem measurable_diskCode : Measurable diskCode := by
  classical
  suffices hm : Measurable (fun c => (diskCode c).val) from hm.subtype_mk
  refine Measurable.of_eval fun z => ?_
  have h (w : ℂ) : Measurable fun c =>
      schwarzReflect (localCoord (fillChart (wallChart .right c))) w := by
    unfold schwarzReflect
    split_ifs
    · exact N1_1.measurable_value.comp (measurable_fill _ _)
    · exact Complex.continuous_conj.measurable.comp
        (N1_1.measurable_value.comp (measurable_fill _ _))
  have hm : Measurable fun c =>
      padChart (schwarzReflect (localCoord (fillChart (wallChart .right c)))) z := by
    unfold padChart
    split_ifs
    · have a := h (toSlit z)
      unfold toDisk N76.cay N76.csq
      exact (measurable_const.sub (a.pow_const _)).div (measurable_const.add (a.pow_const _))
    · exact measurable_const
  have hi : Measurable (fun c => if Free c then
      padChart (schwarzReflect (localCoord (fillChart (wallChart .right c)))) z else padChart id z) :=
    Measurable.ite measurable_free hm measurable_const
  convert hi using 1
  funext c
  by_cases hc : Free c
  · simp only [if_pos hc,diskCode_eq hc hc.spec,wall_eq (s := .right) hc.spec]
  · simp [hc,diskCode]

end IGBlueprint.Lib.N3_2
