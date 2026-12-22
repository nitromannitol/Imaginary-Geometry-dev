import IGBlueprint.S40Dictionary
import IGBlueprint.S05
import IGBlueprint.S04Local
import IGBlueprint.Lib.N4_1ClosedCurveMap
import IGBlueprint.Lib.N4_1StopFacts
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N2_3Phys
import IGBlueprint.Lib.PathMeasurable

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

/-! Images of a generated stage and of its finite segments under a chart continuous on the closed half plane. -/

theorem MappedStage (a : Stage) (ha : a.generated) (f : SphereMap) (hf : ContinuousOn f (closure half)) :
    (a.path.map f).start = f (pt 0) ∧
    ∀ t : ℝ≥0, ((a.segment t).map f).start = f (pt 0) ∧
      ((a.segment t).map f).finish = f (pt (a.η t)) ∧
      ((a.segment t).map f).trace ⊆ (a.path.map f).trace ∧
      (a.life = t → (a.path.map f).trace ⊆ ((a.segment t).map f).trace) := by
  have hends : ∀ g : ℝ → Sph, ContinuousOn g unitInterval →
      (Curve.ofFun g).start = g 0 ∧ (Curve.ofFun g).finish = g 1 := by
    intro g hg
    let p : RawCurve := ⟨fun u => g u, continuousOn_iff_continuous_restrict.1 hg⟩
    have hp : Curve.ofFun g = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw (fun u => rfl)
    rw [hp]
    exact ⟨N4_3Rep.start_ofRaw p, N4_3Rep.finish_ofRaw p⟩
  have hγ : ContinuousOn a.fromTime unitInterval :=
    PathMeasurable.fromTime_continuousOn_good (PathMeasurable.good_of_generated ha)
  have hγm : MapsTo a.fromTime unitInterval (closure half) := fun u _ => N2_3.fromTime_mem ha u
  have key : ∀ s : ℝ≥0, pt (a.η s) = a.fromTime ((s:ℝ)/(1+s)) := by
    intro s
    have h1 : (0:ℝ) < 1 + s := by positivity
    have h2 : (s:ℝ)/(1+s) < 1 := (div_lt_one h1).2 (by linarith)
    have h4 : 1 - (s:ℝ)/(1+s) = 1/(1+s) := by
      rw [eq_div_iff h1.ne', sub_mul, div_mul_cancel₀ _ h1.ne']
      ring
    have h3 : (s:ℝ)/(1+s) / (1 - (s:ℝ)/(1+s)) = s := by
      rw [h4, div_div_div_cancel_right₀ h1.ne', div_one]
    rw [Stage.fromTime, if_pos h2, h3, Real.toNNReal_coe]
  have hfr : ∀ s : ℝ≥0, (s:ℝ)/(1+s) ∈ unitInterval := fun s =>
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have h0 : a.fromTime 0 = pt 0 := by
    have := key 0
    simp only [NNReal.coe_zero, zero_div] at this
    rw [← this, N4_1.eta_zero ha]
  have hpath : a.path.map f = Curve.ofFun (f ∘ a.fromTime) :=
    N4_1.map_ofFun_closed isClosed_closure.isCompact hf hγ hγm
  have hfγ : ContinuousOn (f ∘ a.fromTime) unitInterval := hf.comp hγ hγm
  refine ⟨?_, fun t => ?_⟩
  · rw [hpath, (hends _ hfγ).1]
    exact congrArg f h0
  let δ : ℝ → Sph := fun u => pt (a.η ((t:ℝ)*u).toNNReal)
  have hδeq : ∀ u, δ u =
      a.fromTime ((((t:ℝ)*u).toNNReal : ℝ)/(1+(((t:ℝ)*u).toNNReal : ℝ))) := fun u => key _
  have hδ : ContinuousOn δ unitInterval := by
    have hs : Continuous fun u : ℝ => ((((t:ℝ)*u).toNNReal : ℝ)) :=
      NNReal.continuous_coe.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id))
    have hfrac : Continuous fun u : ℝ =>
        (((t:ℝ)*u).toNNReal : ℝ)/(1+(((t:ℝ)*u).toNNReal : ℝ)) :=
      hs.div (continuous_const.add hs) (fun u => by positivity)
    exact (hγ.comp hfrac.continuousOn (fun u _ => hfr _)).congr (fun u _ => hδeq u)
  have hδm : MapsTo δ unitInterval (closure half) := fun u hu => by
    rw [hδeq u]
    exact hγm (hfr _)
  have hfδ : ContinuousOn (f ∘ δ) unitInterval := hf.comp hδ hδm
  have hseg : (a.segment t).map f = Curve.ofFun (f ∘ δ) :=
    N4_1.map_ofFun_closed isClosed_closure.isCompact hf hδ hδm
  have h1δ : δ 1 = pt (a.η t) := by
    show pt (a.η ((t:ℝ)*1).toNNReal) = _
    rw [mul_one, Real.toNNReal_coe]
  have h0δ : δ 0 = pt 0 := by
    show pt (a.η ((t:ℝ)*0).toNNReal) = _
    rw [mul_zero, Real.toNNReal_zero, N4_1.eta_zero ha]
  refine ⟨?_, ?_, ?_, fun hl => ?_⟩
  · rw [hseg, (hends _ hfδ).1]
    exact congrArg f h0δ
  · rw [hseg, (hends _ hfδ).2]
    exact congrArg f h1δ
  · rw [hpath, hseg, N4_1.trace_ofFun_closed hfδ, N4_1.trace_ofFun_closed hfγ]
    rintro _ ⟨u, _, rfl⟩
    exact ⟨_, hfr (((t:ℝ)*u).toNNReal), (congrArg f (hδeq u)).symm⟩
  · rw [hpath, hseg, N4_1.trace_ofFun_closed hfδ, N4_1.trace_ofFun_closed hfγ]
    rintro _ ⟨r, hr, rfl⟩
    have hlt : a.life.toNNReal = t := by rw [hl, ENNReal.toNNReal_coe]
    have hex : ∃ u ∈ unitInterval, δ u = a.fromTime r := by
      by_cases hr1 : r < 1
      · have hγr : a.fromTime r = pt (a.η (r/(1-r)).toNNReal) := if_pos hr1
        by_cases hts : t ≤ (r/(1-r)).toNNReal
        · refine ⟨1, unitInterval.one_mem, ?_⟩
          rw [h1δ, hγr, ha.2.2.1 (r/(1-r)).toNNReal (by rw [hl]; exact ENNReal.coe_le_coe.2 hts), hlt]
        · rw [not_le] at hts
          have ht0 : (0:ℝ) < t := NNReal.coe_pos.2 (lt_of_le_of_lt bot_le hts)
          refine ⟨((r/(1-r)).toNNReal : ℝ)/t,
            ⟨by positivity, (div_le_one ht0).2 (NNReal.coe_le_coe.2 hts.le)⟩, ?_⟩
          rw [hγr]
          show pt (a.η ((t:ℝ)*(((r/(1-r)).toNNReal : ℝ)/t)).toNNReal) = _
          rw [mul_div_cancel₀ _ ht0.ne', Real.toNNReal_coe]
      · have hr' : r = 1 := le_antisymm hr.2 (not_lt.1 hr1)
        refine ⟨1, unitInterval.one_mem, ?_⟩
        rw [h1δ, hr']
        rw [Stage.fromTime, if_neg (lt_irrefl _), Stage.endPoint,
          if_neg (by rw [hl]; exact ENNReal.coe_ne_top), hlt]
    obtain ⟨u, hu, e⟩ := hex
    exact ⟨u, hu, congrArg f e⟩

end IGBlueprint.Lib.N40_1
