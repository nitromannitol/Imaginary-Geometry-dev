import IGBlueprint.S79GaussianData
import IGBlueprint.Lib.N79_1CrossSets
import IGBlueprint.Lib.N79_1CurveMap
import IGBlueprint.Lib.N10_7Launch
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Polish

/-!
# `StepMeas` of 79.1: the reading maps as points of a Polish space

A reading map matters only on a closed strip and is continuous there, so it is the restriction of a point of `C(ℂ,ℂ)` (`ex_code`). The conditions
which `StepGood` puts on such maps are Borel in this space, also the condition that one curve is the image of another one (`meas_image`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Dlt

open IGBlueprint IGBlueprint.Lib

abbrev Rd := C(ℂ, ℂ)

instance : MeasurableSpace Rd := borel Rd
instance : BorelSpace Rd := ⟨rfl⟩

theorem rd_standard : StandardBorelSpace Rd := inferInstance

/-- The closed strip. -/
def cs (m : ℝ) : Set ℂ := {w | w.re ∈ Icc 0 m}

/-- The open strip. -/
def os (m : ℝ) : Set ℂ := {w | w.re ∈ Ioo 0 m}

theorem isOpen_os (m : ℝ) : IsOpen (os m) := isOpen_Ioo.preimage Complex.continuous_re
theorem isClosed_cs (m : ℝ) : IsClosed (cs m) := isClosed_Icc.preimage Complex.continuous_re
theorem os_sub (m : ℝ) : os m ⊆ cs m := fun _ h => ⟨h.1.le, h.2.le⟩

theorem cs_sub {m : ℝ} (hm : 0 < m) : cs m ⊆ closure (os m) := by
  have e : os m = Complex.re ⁻¹' Ioo 0 m := rfl
  rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
  exact subset_rfl

def proj (m : ℝ) (w : ℂ) : ℂ := (max 0 (min m w.re) : ℝ) + w.im * Complex.I

theorem continuous_proj (m : ℝ) : Continuous (proj m) := by
  unfold proj
  fun_prop

theorem proj_mem {m : ℝ} (hm : 0 ≤ m) (w : ℂ) : proj m w ∈ cs m := by
  show (proj m w).re ∈ Icc 0 m
  simp [proj, hm]

theorem proj_eq {m : ℝ} {w : ℂ} (hw : w ∈ cs m) : proj m w = w := by
  apply Complex.ext
  · simp [proj, min_eq_right hw.2, max_eq_right hw.1]
  · simp [proj]

/-- A map which is continuous on the closed strip is a point of `Rd` there. -/
theorem ex_code {m : ℝ} (hm : 0 ≤ m) {Φ : ℂ → ℂ} (h : ContinuousOn Φ (cs m)) : ∃ f : Rd, EqOn f Φ (cs m) :=
  ⟨⟨Φ ∘ proj m, h.comp_continuous (continuous_proj m) (proj_mem hm)⟩, fun w hw => by
    show Φ (proj m w) = Φ w
    rw [proj_eq hw]⟩

variable {Ω : Type*} [MeasurableSpace Ω]

theorem meas_eval {f : Ω → Rd} {w : Ω → ℂ} (hf : Measurable f) (hw : Measurable w) : Measurable fun x => f x (w x) :=
  (continuous_eval (F := Rd)).measurable.comp (hf.prodMk hw)

theorem meas_closed (S T : Set ℂ) (hT : IsClosed T) : MeasurableSet {f : Rd | MapsTo f S T} := by
  have e : {f : Rd | MapsTo f S T} = ⋂ w ∈ S, {f : Rd | f w ∈ T} := by
    ext f; simp only [mem_iInter]; exact Iff.rfl
  rw [e]
  exact (isClosed_biInter fun w _ => hT.preimage (ContinuousEvalConst.continuous_eval_const w)).measurableSet

theorem meas_open {S T : Set ℂ} (hS : IsOpen S) (hT : IsOpen T) : MeasurableSet {f : Rd | MapsTo f S T} := by
  obtain ⟨F, hF, -, hu, -⟩ := hS.exists_iUnion_isClosed
  have hc : ∀ n k : ℕ, IsCompact (F n ∩ Metric.closedBall (0 : ℂ) k) := fun n k => (isCompact_closedBall _ _).inter_left (hF n)
  have e : {f : Rd | MapsTo f S T} = ⋂ n : ℕ, ⋂ k : ℕ, {f : Rd | MapsTo f (F n ∩ Metric.closedBall (0 : ℂ) k) T} := by
    ext f
    simp only [mem_iInter]
    constructor
    · intro h n k w hw
      exact h (hu ▸ mem_iUnion.2 ⟨n, hw.1⟩)
    · intro h w hw
      rw [← hu] at hw
      obtain ⟨n, hn⟩ := mem_iUnion.1 hw
      obtain ⟨k, hk⟩ := exists_nat_ge ‖w‖
      exact h n k ⟨hn, mem_closedBall_zero_iff.2 hk⟩
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun k => (ContinuousMap.isOpen_setOfPred_mapsTo (hc n k) hT).measurableSet

theorem meas_comp (S : Set ℂ) {f g k : Ω → Rd} (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) :
    MeasurableSet {x | EqOn (f x ∘ g x) (k x) S} := by
  have h : IsClosed {z : Rd × Rd × Rd | EqOn (z.1 ∘ z.2.1) z.2.2 S} := by
    have e : {z : Rd × Rd × Rd | EqOn (z.1 ∘ z.2.1) z.2.2 S} = ⋂ w ∈ S, {z : Rd × Rd × Rd | z.1 (z.2.1 w) = z.2.2 w} := by
      ext f; simp only [mem_iInter]; exact Iff.rfl
    rw [e]
    refine isClosed_biInter fun w _ => isClosed_eq ?_ ?_
    · exact (continuous_eval (F := Rd)).comp (continuous_fst.prodMk ((ContinuousEvalConst.continuous_eval_const w).comp continuous_snd.fst))
    · exact (ContinuousEvalConst.continuous_eval_const w).comp continuous_snd.snd
  exact (hf.prodMk (hg.prodMk hk)) h.measurableSet

/-! ### The image of a curve -/

theorem map_congr' {C : Curve} {f g : Sph → Sph} (h : EqOn f g C.trace) : C.map f = C.map g := by
  unfold Curve.map Curve.ofFun
  congr 1
  congr 1
  funext g'
  refine propext (forall_congr' fun s => ?_)
  rw [Function.comp_apply, Function.comp_apply, h ⟨s, s.2, rfl⟩]

section
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

/-- Meeting a closed set is measurable in the curve. -/
theorem meets_closed {C : Set Sph} (hC : IsClosed C) : MeasurableSet {c : Curve | (c.trace ∩ C).Nonempty} := by
  have he : {c : Curve | (c.trace ∩ C).Nonempty} = (Curve.rep ⁻¹' {p : RawCurve | ∀ u, p u ∈ Cᶜ})ᶜ := by
    ext c
    simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, not_forall, not_not]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
      refine ⟨⟨t, ht⟩, ?_⟩
      unfold Curve.run at h
      rwa [dif_pos ht] at h
    · rintro ⟨u, h⟩
      refine ⟨c.run u, ⟨(u : ℝ), u.2, rfl⟩, ?_⟩
      unfold Curve.run
      rwa [dif_pos u.2]
  rw [he]
  have ho : IsOpen {p : RawCurve | ∀ u, p u ∈ Cᶜ} := by
    have h := ContinuousMap.isOpen_setOfPred_mapsTo (X := unitInterval) (Y := Sph) (isCompact_univ) hC.isOpen_compl
    simpa only [mapsTo_univ_iff] using h
  exact (CurveRepMeasurable.measurable_rep ho.measurableSet).compl

def finiteCurves : Set Curve := {C | OnePoint.infty ∉ C.trace}

theorem meas_finite : MeasurableSet finiteCurves := by
  have e : finiteCurves = {c : Curve | (c.trace ∩ {OnePoint.infty}).Nonempty}ᶜ := by
    ext c
    simp only [finiteCurves, mem_compl_iff, inter_singleton_nonempty]
    exact Iff.rfl
  rw [e]
  exact (meets_closed isClosed_singleton).compl

theorem rep_ne {C : Curve} (hC : C ∈ finiteCurves) (s : unitInterval) : C.rep s ≠ OnePoint.infty := fun h =>
  hC ⟨s, s.2, by rw [CurveMeas.run_rep C s.2]; exact h⟩

theorem cont_rep {C : Curve} (hC : C ∈ finiteCurves) : Continuous fun s => value (C.rep s) := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  have h : ContinuousAt value (C.rep s) := by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (rep_ne hC s)
    rw [← hz]
    exact OnePoint.continuousAt_coe.2 continuousAt_id
  exact h.comp C.rep.continuous.continuousAt

def img (q : Rd × finiteCurves) : RawCurve := ⟨fun s => pt (q.1 (value (q.2.1.rep s))),
  OnePoint.continuous_coe.comp (q.1.continuous.comp (cont_rep q.2.2))⟩

theorem img_eq (q : Rd × finiteCurves) : Curve.ofRaw (img q) = q.2.1.map fun x => pt (q.1 (value x)) := by
  unfold Curve.map Curve.ofFun
  congr 1
  have hex : ∃ g : RawCurve, ∀ s : unitInterval, g s = ((fun x => pt (q.1 (value x))) ∘ q.2.1.run) s :=
    ⟨img q, fun s => by
      show pt (q.1 (value (q.2.1.rep s))) = pt (q.1 (value (q.2.1.run s)))
      rw [CurveMeas.run_rep q.2.1 s.2]⟩
  refine ContinuousMap.ext fun s => ?_
  refine Eq.trans ?_ (Classical.epsilon_spec hex s).symm
  show pt (q.1 (value (q.2.1.rep s))) = pt (q.1 (value (q.2.1.run s)))
  rw [CurveMeas.run_rep q.2.1 s.2]

theorem meas_img : Measurable fun q : Rd × finiteCurves => q.2.1.map fun x => pt (q.1 (value x)) := by
  have h : Measurable img := by
    refine ContinuousMap.measurable_iff_eval.2 fun s => ?_
    have h1 : Measurable fun C : Curve => value (C.rep s) :=
      N79_1Cross.measurable_value.comp ((ContinuousEvalConst.continuous_eval_const s).measurable.comp CurveRepMeasurable.measurable_rep)
    exact OnePoint.continuous_coe.measurable.comp (meas_eval measurable_fst (h1.comp (measurable_subtype_coe.comp measurable_snd)))
  simp only [← img_eq]
  exact CurveBorel.continuous_ofRaw.measurable.comp h

/-- `A` is the image of the finite curve `C`. -/
theorem meas_image {A C : Ω → Curve} {f : Ω → Rd} (hA : Measurable A) (hC : Measurable C) (hf : Measurable f) :
    MeasurableSet {x | C x ∈ finiteCurves ∧ A x = (C x).map fun q => pt (f x (value q))} := by
  have hF : MeasurableSet {x | C x ∈ finiteCurves} := hC meas_finite
  have hg : Measurable fun x : {x | C x ∈ finiteCurves} => ((f x.1, ⟨C x.1, x.2⟩) : Rd × finiteCurves) :=
    (hf.comp measurable_subtype_coe).prodMk ((hC.comp measurable_subtype_coe).subtype_mk)
  have h := measurableSet_eq_fun (hA.comp measurable_subtype_coe) (meas_img.comp hg)
  have h2 := hF.subtype_image h
  convert h2 using 1
  ext x
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩
  · rintro ⟨⟨y, h1⟩, h2, rfl⟩; exact ⟨h1, h2⟩

/-- The curves in the strip `0 ≤ re < m`. -/
theorem meas_trace (m : ℝ) : MeasurableSet {C : Curve | C.trace ⊆ pt '' {z : ℂ | z.re ∈ Ico 0 m}} := by
  have o1 : IsOpen (pt '' {z : ℂ | z.re < 0}) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_re continuous_const)
  have o2 : IsOpen (pt '' {z : ℂ | z.re < m}) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_re continuous_const)
  have e : {C : Curve | C.trace ⊆ pt '' {z : ℂ | z.re ∈ Ico 0 m}} = {c : Curve | ¬ Disjoint c.trace (pt '' {z : ℂ | z.re < 0})}ᶜ ∩
      {c : Curve | (c.trace ∩ (pt '' {z : ℂ | z.re < m})ᶜ).Nonempty}ᶜ := by
    ext c
    constructor
    · refine fun h => ⟨fun h1 => h1 (disjoint_left.2 fun q hq hq' => ?_), fun ⟨q, hq, hq'⟩ => ?_⟩
      · obtain ⟨z, hz, rfl⟩ := h hq
        obtain ⟨z', hz', e⟩ := hq'
        rw [OnePoint.coe_injective e] at hz'
        exact absurd hz.1 (not_le.2 hz')
      · obtain ⟨z, hz, rfl⟩ := h hq
        exact hq' ⟨z, hz.2, rfl⟩
    · rintro ⟨h1, h2⟩ q hq
      have h3 : q ∈ pt '' {z : ℂ | z.re < m} := by
        by_contra h; exact h2 ⟨q, hq, h⟩
      obtain ⟨z, hz, rfl⟩ := h3
      refine ⟨z, ⟨?_, hz⟩, rfl⟩
      by_contra h
      exact h1 (not_disjoint_iff.2 ⟨pt z, hq, z, not_le.1 h, rfl⟩)
  rw [e]
  exact (N10_7.measurableSet_trace_meets o1).compl.inter (meets_closed o2.isClosed_compl).compl

end
end IGBlueprint.Lib.N79_1Dlt
