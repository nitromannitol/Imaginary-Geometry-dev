import IGBlueprint.Lib.N77_5RayMeas
import IGBlueprint.Lib.N36_2FinLnk
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.SphereTopology

/-!
# Node 77.5: the outer time, and the measurability of the retained data

The outer time is the first time of the curve at the inversion of a tip of the capacity ray of the
inverted reversed curve. On proper curves with stub geometry it lies strictly inside the curve, and
it is measurable for every completed law.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_5RayMeas

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5RayCode

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

/-! ## The inverted reversed curve -/

theorem invert_pt (w : ℂ) : invert (pt w) = if w = 0 then pole else pt w⁻¹ := rfl

theorem invert_ne_zero (q : Sph) : invert q = pt 0 → q = pole := by
  intro h
  induction q using OnePoint.rec with
  | infty => rfl
  | coe w =>
    change invert (pt w) = pt 0 at h
    rw [invert_pt] at h
    split_ifs at h with hw
    · exact absurd h (OnePoint.infty_ne_coe 0)
    · exact absurd (OnePoint.coe_injective h) (inv_ne_zero hw)

theorem invert_zero : invert (pt 0) = pole := by rw [invert_pt, if_pos rfl]

theorem invert_pole : invert pole = pt 0 := rfl

/-- The inverted reversed curve runs through the inverted points backwards. -/
theorem invertedReverse_run {A : Curve} (h : A.start ≠ A.finish) :
    ∃ e : unitInterval ≃o unitInterval, ∀ t : unitInterval,
      (invertedReverse A).run (e t) = invert (A.run (1 - t)) := by
  have nA := N36_2Fin.rep_nc h
  have n1 : N36_2Fin.NC fun s => A.run (1 + (0 - 1) * s) := fun a ha b hb hab => by
    by_contra hn
    push Not at hn
    obtain ⟨t, h2, h3⟩ := nA (1 - b) ⟨by linarith [hb.2], by linarith [hb.1]⟩ (1 - a)
      ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
    have h4 := hn (1 - t) ⟨by linarith [h2.2], by linarith [h2.1]⟩
    have h5 := hn b ⟨hab.le, le_rfl⟩
    rw [show (1 : ℝ) + (0 - 1) * (1 - t) = t by ring] at h4
    rw [show (1 : ℝ) + (0 - 1) * b = 1 - b by ring] at h5
    rw [show (1 : ℝ) + (0 - 1) * a = 1 - a by ring] at h4 h5
    exact h3 (h4.trans h5.symm)
  have c1 : Continuous fun s : ℝ => A.run (1 + (0 - 1) * s) :=
    (N17_2Window.continuous_run A).comp (by fun_prop)
  obtain ⟨e₁, h1⟩ := N36_2Fin.run_iso c1.continuousOn n1
  have h1' : ∀ t : unitInterval, A.rev.run (e₁ t) = A.run (1 - t) := by
    intro t
    refine (h1 t).trans ?_
    show A.run (1 + (0 - 1) * (t : ℝ)) = A.run (1 - t)
    congr 1
    ring
  have h0 : e₁ 0 = 0 := by
    have := e₁.map_bot
    exact this
  have h11 : e₁ 1 = 1 := by
    have := e₁.map_top
    exact this
  have hrev : A.rev.start ≠ A.rev.finish := by
    intro hc
    have a0 := h1' 0
    have a1 := h1' 1
    rw [h0] at a0
    rw [h11] at a1
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, sub_self] at a0 a1
    exact h (a1.symm.trans (hc.symm.trans a0))
  have nrev := N36_2Fin.rep_nc hrev
  have hinj : Function.Injective invert :=
    Function.Involutive.injective Lib.SphereTopology.invert_invert
  have n2 : N36_2Fin.NC (invert ∘ A.rev.run) := fun a ha b hb hab => by
    obtain ⟨t, t1, t2⟩ := nrev a ha b hb hab
    exact ⟨t, t1, fun e => t2 (hinj e)⟩
  have c2 : Continuous (invert ∘ A.rev.run) :=
    Lib.SphereTopology.continuous_invert.comp (N17_2Window.continuous_run _)
  obtain ⟨e₂, h2⟩ := N36_2Fin.run_iso c2.continuousOn n2
  refine ⟨e₁.trans e₂, fun t => ?_⟩
  show (invertedReverse A).run (e₂ (e₁ t)) = _
  refine (h2 (e₁ t)).trans ?_
  show invert (A.rev.run (e₁ t)) = _
  rw [h1' t]

theorem iso_mem_Ioo (e : unitInterval ≃o unitInterval) {t : unitInterval}
    (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) : ((e t : unitInterval) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have h0 : (0 : unitInterval) < t := ht.1
  have h1 : t < (1 : unitInterval) := ht.2
  have e0 : e 0 = 0 := e.map_bot
  have e1 : e 1 = 1 := e.map_top
  have a := e.strictMono h0
  have b := e.strictMono h1
  rw [e0] at a
  rw [e1] at b
  exact ⟨a, b⟩

theorem proper_ne {A : Curve} (hA : A ∈ properCurves) : A.start ≠ A.finish := by
  rw [hA.1, hA.2.1]
  exact OnePoint.coe_ne_infty 0

theorem proper_invertedReverse {A : Curve} (hA : A ∈ properCurves) :
    invertedReverse A ∈ properCurves := by
  obtain ⟨e, he⟩ := invertedReverse_run (proper_ne hA)
  have hs : (invertedReverse A).start = pt 0 := by
    have h := he 0
    rw [show e 0 = 0 from e.map_bot] at h
    simp only [Set.Icc.coe_zero, sub_zero] at h
    exact h.trans ((congrArg invert hA.2.1).trans invert_pole)
  have hf : (invertedReverse A).finish = pole := by
    have h := he 1
    rw [show e 1 = 1 from e.map_top] at h
    simp only [Set.Icc.coe_one, sub_self] at h
    exact h.trans ((congrArg invert hA.1).trans invert_zero)
  refine ⟨hs, hf, Set.disjoint_left.2 ?_⟩
  rintro q ⟨u, hu, rfl⟩ hq
  set v : unitInterval := e.symm ⟨u, hu.1.le, hu.2.le⟩ with hv
  have hvI : (v : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    iso_mem_Ioo e.symm (t := ⟨u, hu.1.le, hu.2.le⟩) hu
  have h := he v
  rw [hv, e.apply_symm_apply] at h
  have hmem : A.run (1 - v) ∈ A.openTrace :=
    ⟨1 - v, ⟨by linarith [hvI.2], by linarith [hvI.1]⟩, rfl⟩
  refine hA.2.2.le_bot ⟨hmem, ?_⟩
  change (invertedReverse A).run u = pt 0 ∨ (invertedReverse A).run u = pole at hq
  change A.run (1 - v) = pt 0 ∨ A.run (1 - v) = pole
  have hb : (invertedReverse A).run u = invert (A.run (1 - v)) := h
  rcases hq with hq | hq
  · exact Or.inr (invert_ne_zero _ (hb.symm.trans hq))
  · refine Or.inl ?_
    have h2 := congrArg invert (hb.symm.trans hq)
    rwa [Lib.SphereTopology.invert_invert, invert_pole] at h2

/-! ## Where the times lie -/

theorem capTime_mem {A : Curve} (h : stubGeometry A) (s : ℝ) :
    (coordinateRay A).capTime A s ∈ Ioo (0 : ℝ) 1 := by
  have hm : StrictMono ((coordinateRay A).capTime A) := h.2.2.2.1
  have h0 : ∀ u, 0 ≤ (coordinateRay A).capTime A u := fun u =>
    Real.sInf_nonneg fun t ht => ht.1.1
  have h1 : ∀ u, (coordinateRay A).capTime A u ≤ 1 := by
    intro u
    obtain ⟨t, ht⟩ := prefix_nonempty h u
    exact le_trans (csInf_le ⟨0, fun v hv => hv.1.1⟩ ht) ht.1.2
  exact ⟨(h0 (s - 1)).trans_lt (hm (by linarith)), (hm (by linarith : s < s + 1)).trans_le (h1 _)⟩

/-- The tip at a level is a point of the curve other than its ends. -/
theorem tip_on_curve {B : Curve} (hB : B ∈ properCurves) (h : stubGeometry B) (s : ℝ) :
    ∃ t ∈ Ioo (0 : ℝ) 1, B.run t = pt ((coordinateRay B).η s) := by
  have hg : (coordinateRay B).generated := h.2.1
  obtain ⟨t, ht⟩ := prefix_nonempty h s
  have hrun : B.run t = pt ((coordinateRay B).η s) := by
    rw [← N31_6.finish_part B 0 t, ht.2, N27_1.PrefixState.finish_prefixTo hg]
  have hc := capTime_mem h s
  have hle : (coordinateRay B).capTime B s ≤ t := csInf_le ⟨0, fun v hv => hv.1.1⟩ ht
  refine ⟨t, ⟨hc.1.trans_le hle, lt_of_le_of_ne ht.1.2 fun h1 => ?_⟩, hrun⟩
  have hpole : B.run t = pole := by
    rw [h1]
    exact hB.2.1
  rw [hrun] at hpole
  exact OnePoint.coe_ne_infty _ hpole

/-- The outer time, as a function of the curve. -/
def outerAt (A : Curve) (t : ℝ) : ℝ :=
  A.firstTime {invert (pt ((coordinateRay (invertedReverse A)).η t))}

theorem outerAt_mem {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry (invertedReverse A))
    (t : ℝ) : outerAt A t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨e, he⟩ := invertedReverse_run (proper_ne hA)
  obtain ⟨u, hu, hrun⟩ := tip_on_curve (proper_invertedReverse hA) h t
  set v : unitInterval := e.symm ⟨u, hu.1.le, hu.2.le⟩ with hv
  have hvI : (v : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    iso_mem_Ioo e.symm (t := ⟨u, hu.1.le, hu.2.le⟩) hu
  have h1 := he v
  rw [hv, e.apply_symm_apply] at h1
  have hz : A.run (1 - v) = invert (pt ((coordinateRay (invertedReverse A)).η t)) := by
    have h2 := congrArg invert (h1.symm.trans hrun)
    rwa [Lib.SphereTopology.invert_invert] at h2
  unfold outerAt Curve.firstTime
  set z := invert (pt ((coordinateRay (invertedReverse A)).η t)) with hzdef
  set S : Set ℝ := insert 1 {t ∈ unitInterval | A.run t ∈ ({z} : Set Sph)} with hS
  have hcl : IsClosed S := by
    refine (isClosed_singleton.union ?_)
    exact isClosed_Icc.inter (isClosed_singleton.preimage (N17_2Window.continuous_run A))
  have hbd : BddBelow S := by
    refine ⟨0, fun x hx => ?_⟩
    rcases hx with rfl | hx
    · exact zero_le_one
    · exact hx.1.1
  have hmem : (1 : ℝ) - v ∈ S :=
    Or.inr ⟨⟨by linarith [hvI.2], by linarith [hvI.1]⟩, hz⟩
  have hin := hcl.csInf_mem ⟨_, hmem⟩ hbd
  have hlt : sInf S < 1 := (csInf_le hbd hmem).trans_lt (by linarith [hvI.1])
  have hz0 : z ≠ pt 0 := by
    intro h0
    rw [hzdef] at h0
    exact OnePoint.coe_ne_infty _ (invert_ne_zero _ h0)
  rcases hin with h1' | h1'
  · exact absurd h1' hlt.ne
  · refine ⟨lt_of_le_of_ne h1'.1.1 fun h0 => ?_, hlt⟩
    have h2 : A.run (sInf S) = z := h1'.2
    rw [← h0] at h2
    exact hz0 (h2.symm.trans hA.1)

/-! ## Measurability -/

theorem continuous_invertedReverse : Continuous invertedReverse :=
  (N17_2Chart.continuous_mapCurve Lib.SphereTopology.continuous_invert).comp
    N17_2Rev.continuous_rev

/-- The outer time in a Borel form. -/
def outerMap (t : ℝ) (A : Curve) : ℝ :=
  A.firstTime {invert (pt (tipMap t (invertedReverse A)))}

/-- The first visit of a curve to a point which depends measurably on the curve. -/
theorem measurable_firstTime_comp {g : Curve → Sph} (hg : Measurable g) :
    Measurable fun A : Curve => A.firstTime {g A} := by
  have h := N14_1.measurable_firstTime_point.comp (measurable_id.prodMk hg)
  simpa only [Function.comp_def, id_eq] using h

theorem measurable_invert_pt {f : Curve → ℂ} (hf : Measurable f) :
    Measurable fun A : Curve => invert (pt (f A)) :=
  Lib.SphereTopology.continuous_invert.measurable.comp (OnePoint.continuous_coe.measurable.comp hf)

theorem measurable_outerMap (t : ℝ) : Measurable (outerMap t) :=
  measurable_firstTime_comp (measurable_invert_pt
    ((measurable_tipMap t).comp continuous_invertedReverse.measurable))

theorem outerMap_eq {A : Curve} (hA : A ∈ properCurves) (h : stubGeometry (invertedReverse A))
    (t : ℝ) : outerMap t A = outerAt A t := by
  unfold outerMap outerAt
  rw [tipMap_eq (proper_invertedReverse hA) h]

section
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  (P : Measure Ω) [IsFiniteMeasure P] {A : Ω → Curve} (hA : Measurable A)
  (h : ∀ᵐ x ∂P, A x ∈ properCurves ∧ stubGeometry (A x) ∧ stubGeometry (invertedReverse (A x)))
include hA h

theorem aemeasurable_capTime (s : ℝ) :
    AEMeasurable (fun x => (coordinateRay (A x)).capTime (A x) s) P := by
  refine (aemeasurable_capMap P hA s (h.mono fun x hx => ⟨hx.1, hx.2.1⟩)).congr ?_
  filter_upwards [h] with x hx using capMap_eq hx.1 hx.2.1 s

theorem aemeasurable_outerAt (t : ℝ) : AEMeasurable (fun x => outerAt (A x) t) P := by
  refine ((measurable_outerMap t).comp hA).aemeasurable.congr ?_
  filter_upwards [h] with x hx using outerMap_eq hx.1 hx.2.2 t

theorem aemeasurable_orderedPrefix (s : ℝ) :
    AEMeasurable (fun x => orderedPrefix (A x) s) P := by
  refine ((measurable_prefMap s).comp hA).aemeasurable.congr ?_
  filter_upwards [h] with x hx using prefMap_eq hx.1 hx.2.1 s

theorem aemeasurable_orderedPrefix_reverse (t : ℝ) :
    AEMeasurable (fun x => orderedPrefix (invertedReverse (A x)) t) P := by
  refine ((measurable_prefMap t).comp
    (continuous_invertedReverse.measurable.comp hA)).aemeasurable.congr ?_
  filter_upwards [h] with x hx using prefMap_eq (proper_invertedReverse hx.1) hx.2.2 t

theorem aemeasurable_turns (s t : ℝ) :
    AEMeasurable (fun x => middleTurns (A x) ((coordinateRay (A x)).capTime (A x) s)
      (outerAt (A x) t)) P := by
  have hc := aemeasurable_capTime P hA h s
  have ho := aemeasurable_outerAt P hA h t
  refine (measurable_turnsMap hA hc.measurable_mk ho.measurable_mk).aemeasurable.congr ?_
  filter_upwards [h, hc.ae_eq_mk, ho.ae_eq_mk] with x hx h1 h2
  rw [← h1, ← h2]
  exact turnsMap_eq hx.1 (capTime_mem hx.2.1 s) (outerAt_mem hx.1 hx.2.2 t)

theorem nullMeasurableSet_singleTip (s : ℝ) : NullMeasurableSet {x | singleTip (A x) s} P := by
  have hz : AEMeasurable (fun x => pt (tipMap s (A x))) P :=
    (OnePoint.continuous_coe.measurable.comp ((measurable_tipMap s).comp hA)).aemeasurable
  have hc := aemeasurable_capMap P hA s (h.mono fun x hx => ⟨hx.1, hx.2.1⟩)
  refine (nullMeasurableSet_once P hA hz hc).congr ?_
  filter_upwards [h] with x hx
  refine propext ?_
  change (A x).times (pt (tipMap s (A x))) = {capMap s (A x)} ↔ singleTip (A x) s
  rw [tipMap_eq hx.1 hx.2.1, capMap_eq hx.1 hx.2.1]
  rfl

theorem nullMeasurableSet_singleTip_reverse (t : ℝ) :
    NullMeasurableSet {x | singleTip (invertedReverse (A x)) t} P := by
  have hB : Measurable fun x => invertedReverse (A x) :=
    continuous_invertedReverse.measurable.comp hA
  have hz : AEMeasurable (fun x => pt (tipMap t (invertedReverse (A x)))) P :=
    (OnePoint.continuous_coe.measurable.comp ((measurable_tipMap t).comp hB)).aemeasurable
  have hc := aemeasurable_capMap P hB t
    (h.mono fun x hx => ⟨proper_invertedReverse hx.1, hx.2.2⟩)
  refine (nullMeasurableSet_once P hB hz hc).congr ?_
  filter_upwards [h] with x hx
  have hBp := proper_invertedReverse hx.1
  refine propext ?_
  change (invertedReverse (A x)).times (pt (tipMap t (invertedReverse (A x)))) =
    {capMap t (invertedReverse (A x))} ↔ singleTip (invertedReverse (A x)) t
  rw [tipMap_eq hBp hx.2.2, capMap_eq hBp hx.2.2]
  rfl

theorem nullMeasurableSet_cap_lt_outer (s t : ℝ) :
    NullMeasurableSet {x | (coordinateRay (A x)).capTime (A x) s < outerAt (A x) t} P := by
  have hc := aemeasurable_capTime P hA h s
  have ho := aemeasurable_outerAt P hA h t
  refine (measurableSet_lt hc.measurable_mk ho.measurable_mk).nullMeasurableSet.congr ?_
  filter_upwards [hc.ae_eq_mk, ho.ae_eq_mk] with x h1 h2
  refine propext ?_
  change hc.mk _ x < ho.mk _ x ↔ _
  rw [← h1, ← h2]

end

end IGBlueprint.Lib.N77_5RayMeas

#print axioms IGBlueprint.Lib.N77_5RayMeas.aemeasurable_turns
#print axioms IGBlueprint.Lib.N77_5RayMeas.nullMeasurableSet_singleTip_reverse
