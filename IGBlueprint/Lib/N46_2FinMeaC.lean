import IGBlueprint.Lib.N46_2FinMeaB
import IGBlueprint.Lib.N46_2FinLocE
import IGBlueprint.Lib.N74_1Sep

/-!
# Node 46.2: the slit chart of a curve in normal form

`rawOf c`: the curve moved so that its start is `∞`. `tame_slit`: the slit chart moved in the same way is `Tame`.
`slit_val`: hence the slit chart is read from the Borel chart `boxOf c`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.SphereTopology (toPole toPole_apply_pt)
open IGBlueprint.Lib.N3_2 (BankMap fillChart)

/-- The curve moved so that its start is `∞`. -/
def rawOf (c : Curve) : RawCurve := ⟨fun t => toPole (value c.start) (c.rep t),
  (toPole _).continuous.comp c.rep.continuous⟩

theorem start_rep (c : Curve) : c.start = c.rep 0 := N1_2.run_eq_rep c 0
theorem finish_rep (c : Curve) : c.finish = c.rep 1 := N1_2.run_eq_rep c 1

theorem trace_rep (c : Curve) : c.trace = range c.rep := N77_3Fin.trace_range c

theorem rep_inj {c : Curve} (hs : c.Simple) : Function.Injective c.rep := fun a b h =>
  Subtype.ext (hs a.2 b.2 (by rw [N1_2.run_eq_rep, N1_2.run_eq_rep]; exact h))

theorem start_fin {c : Curve} (hp : pole ∉ c.trace) : pt (value c.start) = c.start := by
  refine pt_val fun h => hp ?_
  rw [trace_rep, ← h, start_rep]; exact ⟨0, rfl⟩

theorem raw_range (c : Curve) : range (rawOf c) = toPole (value c.start) '' c.trace := by
  rw [trace_rep, ← range_comp]; rfl

theorem raw_inj {c : Curve} (hs : c.Simple) : Function.Injective (rawOf c) := (toPole _).injective.comp (rep_inj hs)

theorem raw_zero {c : Curve} (hp : pole ∉ c.trace) : rawOf c 0 = pole := by
  show toPole _ (c.rep 0) = _
  rw [← start_rep, ← start_fin hp]; exact SphereTopology.toPole_self _

theorem toPole_pole' (s : ℂ) : toPole s pole = pt 0 := SphereRiemann.toPole_pole s

theorem raw_miss {c : Curve} (hp : pole ∉ c.trace) : pt 0 ∉ range (rawOf c) := by
  rw [raw_range]
  rintro ⟨x, hx, h⟩
  rw [← toPole_pole' (value c.start)] at h
  exact hp ((toPole _).injective h ▸ hx)

/-- The moved chart is normalized. -/
theorem tame_slit {c : Curve} (hp : pole ∉ c.trace) {f : SphereMap} (hf : Slit c f) :
    Tame (rawOf c) (toPole (value c.start) ∘ f) := by
  obtain ⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7, h8, z₁, hz₁, hz1, hz2⟩ := hf
  set s := value c.start with hsd
  have hst : pt s ∈ c.trace := by rw [start_fin hp, trace_rep, start_rep]; exact ⟨0, rfl⟩
  have himg : (range (rawOf c))ᶜ = toPole s '' c.traceᶜ := by
    rw [raw_range, image_compl_eq (toPole s).bijective]
  have hreg : IsRegion (range (rawOf c))ᶜ := by
    rw [himg]; exact ⟨(toPole s).isOpenMap _ h2.1, h2.2.image _ (toPole s).continuous.continuousOn⟩
  refine ⟨⟨⟨⟨h1, hreg, ?_, (toPole s).continuous.comp_continuousOn h4, ?_⟩,
    (toPole s).continuous.comp_continuousOn h6⟩, ?_, ?_⟩, z₁, hz₁, hz1, ?_⟩
  · rw [himg]; exact ((toPole s).injective.injOn.bijOn_image).comp h3
  · -- holomorphy, with a removable point over infinity
    rintro z hz -
    have hz' : z ∈ H := N17_2Chart.mem_half.1 hz
    have hns : ∀ v ∈ H, f (pt v) ≠ pt s := fun v hv h => h3.mapsTo ⟨v, hv, rfl⟩ (h ▸ hst)
    have hoff : ∀ v ∈ H, f (pt v) ≠ pole → DifferentiableAt ℂ (localCoord (toPole s ∘ f)) v := fun v hv hvp => by
      have hd := h5 v ⟨v, hv, rfl⟩ hvp
      have hne : localCoord f v - s ≠ 0 := fun h => hns v hv (by
        rw [← pt_val hvp]; exact congrArg pt (sub_eq_zero.1 h))
      refine ((hd.sub_const s).inv hne).congr_of_eventuallyEq ?_
      have hca : ContinuousAt (fun v => f (pt v)) v :=
        (h4.continuousAt (h1.1.mem_nhds ⟨v, hv, rfl⟩)).comp OnePoint.continuous_coe.continuousAt
      filter_upwards [hca.eventually_ne hvp, hca.eventually_ne (hns v hv)] with w hw1 hw2
      show value (toPole s (f (pt w))) = (localCoord f w - s)⁻¹
      have hw3 : f (pt w) = pt (localCoord f w) := (pt_val hw1).symm
      rw [hw3, HydroBdry.toPole_pt fun h => hw2 (by rw [hw3]; exact congrArg pt (sub_eq_zero.1 h))]
      rfl
    by_cases hzp : f (pt z) = pole
    · have honly : ∀ v ∈ H, v ≠ z → f (pt v) ≠ pole := fun v hv hvz h =>
        hvz (OnePoint.coe_injective (h3.injOn ⟨v, hv, rfl⟩ hz (h.trans hzp.symm)))
      have hca : ContinuousAt (localCoord (toPole s ∘ f)) z := by
        refine ContinuousAt.comp (g := value) (f := fun v : ℂ => toPole s (f (pt v))) (contAt_value ?_) ?_
        · rw [hzp, toPole_pole']; exact OnePoint.coe_ne_infty _
        · exact (toPole s).continuous.continuousAt.comp
            ((h4.continuousAt (h1.1.mem_nhds hz)).comp OnePoint.continuous_coe.continuousAt)
      refine ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (QuantumZipper.isOpen_H.mem_nhds hz')).1 ⟨fun v hv => ?_, hca⟩).differentiableAt
        (QuantumZipper.isOpen_H.mem_nhds hz')
      exact (hoff v hv.1 (honly v hv.1 hv.2)).differentiableWithinAt
    · exact hoff z hz' hzp
  · rw [Function.comp_apply, h7, start_rep]; rfl
  · rw [Function.comp_apply, h8, finish_rep]; rfl
  · rw [Function.comp_apply, hz2, toPole_pole']

/-- The Borel chart of the moved curve. -/
def boxOf (c : Curve) : BankMap := exists_tameChart.choose (rawOf c)

theorem box_eq {c : Curve} (hs : c.Simple) (hp : pole ∉ c.trace) :
    EqOn (fillChart (boxOf c)) (toPole (value c.start) ∘ c.slitChart) (closure half) :=
  exists_tameChart.choose_spec.2 _ _ (raw_inj hs) (raw_zero hp) (raw_miss hp) (tame_slit hp (slit_spec hs hp))

/-- The finite part of the inversion. -/
def kap (q : Sph) : ℂ := (value q)⁻¹

theorem kap_eq (q : Sph) : kap q = value (invert q) := by
  induction q using OnePoint.rec with
  | infty => show (0 : ℂ)⁻¹ = 0; simp
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      show (0 : ℂ)⁻¹ = value (invert (pt 0))
      rw [SphereTopology.invert_pt_zero]; simp [value, pole]
    · show z⁻¹ = value (invert (pt z))
      rw [SphereTopology.invert_pt_of_ne hz]; rfl

theorem kap_cont {q : Sph} (hq : q ≠ pt 0) : ContinuousAt kap q := by
  have e : kap = value ∘ invert := funext kap_eq
  rw [e]
  refine ContinuousAt.comp (contAt_value fun h => hq ?_) SphereTopology.invertHomeo.continuous.continuousAt
  have h1 : SphereTopology.invertHomeo q = SphereTopology.invertHomeo (pt 0) := h.trans SphereTopology.invert_pt_zero.symm
  exact SphereTopology.invertHomeo.injective h1

theorem slit_pole {c : Curve} (hs : c.Simple) (hp : pole ∉ c.trace) {q : Sph} (hq : q ∈ closure half) :
    c.slitChart q = pole ↔ fillChart (boxOf c) q = pt 0 := by
  rw [box_eq hs hp hq, Function.comp_apply, ← toPole_pole' (value c.start), (toPole _).injective.eq_iff]

/-- **The slit chart from the Borel chart.** -/
theorem slit_val {c : Curve} (hs : c.Simple) (hp : pole ∉ c.trace) {q : Sph} (hq : q ∈ closure half)
    (hf : c.slitChart q ≠ pole) : value (c.slitChart q) = value c.start + kap (fillChart (boxOf c) q) := by
  rw [box_eq hs hp hq, Function.comp_apply]
  obtain ⟨w, hw⟩ : ∃ w, c.slitChart q = pt w := ⟨_, (pt_val hf).symm⟩
  rw [hw, kap_eq]
  by_cases h : w = value c.start
  · rw [← h, SphereTopology.toPole_self]
    show w = w + (0 : ℂ); rw [add_zero]
  · rw [HydroBdry.toPole_pt (sub_ne_zero.2 h), SphereTopology.invert_pt_of_ne (inv_ne_zero (sub_ne_zero.2 h)), inv_inv]
    show w = value c.start + (w - value c.start)
    ring

/-! ### Measurability -/

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem measurable_sphere_ite {Ω : Type} [MeasurableSpace Ω] {s : Ω → ℂ} {q : Ω → Sph} (hs : Measurable s)
    (hq : Measurable q) : Measurable fun x => toPole (s x) (q x) := by
  classical
  have e : (fun x => toPole (s x) (q x)) = fun x => if q x = pole then pt 0 else
      invert (pt (value (q x) - s x)) := by
    funext x
    split_ifs with h
    · rw [h, toPole_pole']
    · rw [← toPole_apply_pt, pt_val h]
  rw [e]
  refine Measurable.ite (hq (measurableSet_singleton _)) measurable_const ?_
  exact SphereTopology.invertHomeo.continuous.measurable.comp
    (PathMeasurable.measurable_pt.comp ((N1_1.measurable_value.comp hq).sub hs))

theorem measurable_start : Measurable fun c : Curve => value c.start := by
  have e : (fun c : Curve => value c.start) = fun c => value (c.rep 0) := funext fun c => by rw [start_rep]
  rw [e]
  exact N1_1.measurable_value.comp ((ContinuousMap.measurable_eval 0).comp CurveRepMeasurable.measurable_rep)

theorem measurable_box : Measurable boxOf := by
  refine exists_tameChart.choose_spec.1.comp (ContinuousMap.measurable_iff_eval.2 fun t => ?_)
  exact measurable_sphere_ite measurable_start
    ((ContinuousMap.measurable_eval t).comp CurveRepMeasurable.measurable_rep)

end IGBlueprint.Lib.N46_2Fin
