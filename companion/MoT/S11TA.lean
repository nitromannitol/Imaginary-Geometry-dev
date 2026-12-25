import IGBlueprint.Lib.N24_1FinCrv
import IGBlueprint.Lib.N7_2FinLife
import IGBlueprint.S76WeldingData
import MoT.S10Sg
import MoT.S03S2A
import MoT.Anc11Def
import MoT.S11GDef
import MoT.SrfGroup

/-!
# 11.T, part A: adding a constant in the zoom; the rescaled chord

* `zoomScale_shift`, `zoom_shift`: adding `c` to the field is adding `c` to the height;
* `trace`, `chordZoom`: versions of the trace and of the rescaled chord which are Borel in the chord and the scale together;
* `stage_scale`: the law of the chord is invariant under dilations; `prod_zoom`: so a chord rescaled by an independent random scale is
  again a chord and is independent of the scale.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsVagueLimitOnR)
open scoped NNReal ENNReal Real Classical

namespace MoT.S11T

open Anc

/-! ## Adding a constant -/

theorem shift_shift {U : Window} (h : Fld U) (a b : ℝ) : shift (shift h a) b = shift h (a + b) := by
  refine S03S2.fext fun φ => ?_
  simp only [S03F1.shift_eval]; ring

theorem shift_zero {U : Window} (h : Fld U) : shift h 0 = h := by
  refine S03S2.fext fun φ => ?_
  simp only [S03F1.shift_eval]; ring

theorem qLenOn_eq {γ : ℝ} {I : Set ℝ} (hI : IsOpen I) {h : HField} {ν : Measure ℝ} (H : IsVagueLimitOnR I (lenSeq γ h) ν) :
    qLenOn γ I h = ν := by
  have he : ∃ ν, IsVagueLimitOnR I (lenSeq γ h) ν := ⟨ν, H⟩
  have h1 : qLenOn γ I h = he.choose := dite_eq_left he
  rw [h1]
  exact QuantumZipper.LocalRule.isVagueLimitOnR_unique hI he.choose_spec H

/-- The length of `h + c`, for every field: the default value `0` is kept. -/
theorem qLenOn_shift {γ : ℝ} {I : Set ℝ} (hI : IsOpen I) (h : HField) (c : ℝ) :
    qLenOn γ I (shift h c) = ENNReal.ofReal (Real.exp (γ / 2 * c)) • qLenOn γ I h := by
  by_cases he : ∃ ν, IsVagueLimitOnR I (lenSeq γ h) ν
  · obtain ⟨ν, hν⟩ := he
    rw [qLenOn_eq hI hν, qLenOn_eq hI (S10.limit_shift hν c)]
  · have he' : ¬∃ ν, IsVagueLimitOnR I (lenSeq γ (shift h c)) ν := by
      rintro ⟨ν, hν⟩
      have := S10.limit_shift hν (-c)
      rw [shift_shift, add_neg_cancel, shift_zero] at this
      exact he ⟨_, this⟩
    have e1 : qLenOn γ I h = 0 := dite_eq_right he
    have e2 : qLenOn γ I (shift h c) = 0 := dite_eq_right he'
    rw [e1, e2, smul_zero]

/-- **The constant goes into the height**: the scale. -/
theorem zoomScale_shift (γ : ℝ) (s : Side) (r b c : ℝ) (h : HField) :
    zoomScale γ (.len s) r b (shift h c) = zoomScale γ (.len s) r (b + c) h := by
  have hI : IsOpen {x : ℝ | x ≠ 0 ∧ (x : ℂ) ∈ Metric.ball (0 : ℂ) r} :=
    isOpen_compl_singleton.inter (Metric.isOpen_ball.preimage Complex.continuous_ofReal)
  have key : ∀ a, (Gauge.len s).size γ (Metric.ball 0 r) (shift h c) a = ENNReal.ofReal (Real.exp (-(Gauge.len s).rate γ * b)) ↔
      (Gauge.len s).size γ (Metric.ball 0 r) h a = ENNReal.ofReal (Real.exp (-(Gauge.len s).rate γ * (b + c))) := by
    intro a
    have e1 : (Gauge.len s).size γ (Metric.ball 0 r) (shift h c) a =
        ENNReal.ofReal (Real.exp (γ / 2 * c)) * (Gauge.len s).size γ (Metric.ball 0 r) h a := by
      show qLenOn γ _ (shift h c) _ = _ * qLenOn γ _ h _
      rw [qLenOn_shift hI, Measure.smul_apply, smul_eq_mul]
    have e2 : ENNReal.ofReal (Real.exp (-(Gauge.len s).rate γ * b)) =
        ENNReal.ofReal (Real.exp (γ / 2 * c)) * ENNReal.ofReal (Real.exp (-(Gauge.len s).rate γ * (b + c))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; show -(γ / 2) * b = γ / 2 * c + -(γ / 2) * (b + c); ring
    rw [e1, e2]
    exact ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
  unfold zoomScale scaleOf
  simp only [key]

/-- **The constant goes into the height**: the zoom. -/
theorem zoom_shift (γ : ℝ) (s : Side) (r b c : ℝ) (h : HField) (h0 : 0 < zoomScale γ (.len s) r (b + c) h) :
    zoom γ (.len s) r b (shift h c) = zoom γ (.len s) r (b + c) h := by
  unfold zoom rescale
  rw [zoomScale_shift]
  have e : chg γ hWin (mulChart (zoomScale γ (.len s) r (b + c) h : ℂ)) (shift h c) =
      shift (chg γ hWin (mulChart (zoomScale γ (.len s) r (b + c) h : ℂ)) h) c :=
    S03S2.chg_add γ (conf_mul_half h0) h continuousOn_const
  rw [e, shift_shift, add_comm c b]

/-! ## Borel versions -/

theorem stE (t : ℝ≥0) : Measurable fun a : Stage => a.η t :=
  (measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp Lib.N2_6.measurable_stageObs))

theorem meas_contTrace : MeasurableSet {a : Stage | Continuous a.η} := by
  have h : Measurable fun a : Stage => decide (Continuous a.η) :=
    measurable_snd.comp (measurable_snd.comp Lib.N2_6.measurable_stageObs)
  have e : {a : Stage | Continuous a.η} = (fun a : Stage => decide (Continuous a.η)) ⁻¹' {true} := by ext a; simp
  rw [e]; exact h (measurableSet_singleton _)

/-- The trace where it is continuous, else `0`. -/
def trace (p : ℝ≥0 × Stage) : ℂ := if Continuous p.2.η then p.2.η p.1 else 0

theorem measurable_trace : Measurable trace := by
  refine measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ≥0) (a : Stage) => trace (t, a)) (fun a => ?_) fun t => ?_
  · by_cases h : Continuous a.η
    · simp [trace, h]
    · simp [trace, h, continuous_const]
  · exact Measurable.ite meas_contTrace (stE t) measurable_const

/-- `S11G.zoom` for continuous traces. -/
def chordZoom (p : Stage × ℝ) (u : ℝ≥0∞) : Sph :=
  if u = ⊤ then pole else pt (trace ((p.2 ^ 2 * u.toReal).toNNReal, p.1) / p.2)

theorem measurable_chordZoom : Measurable chordZoom := by
  refine measurable_pi_iff.2 fun u => ?_
  by_cases h : u = ⊤
  · simp [chordZoom, h]
  · simp only [chordZoom, h, ite_false]
    refine Lib.PathMeasurable.measurable_pt.comp (Measurable.div (measurable_trace.comp (Measurable.prodMk ?_ measurable_fst))
      (Complex.measurable_ofReal.comp measurable_snd))
    exact ((measurable_snd.pow_const 2).mul_const _).real_toNNReal

theorem chordZoom_eq {a : Stage} (h : Continuous a.η) (ε : ℝ) : chordZoom (a, ε) = S11G.zoom a ε := by
  funext u; simp [chordZoom, S11G.zoom, trace, h]

/-! ## Dilations of the chord -/

variable {k l r : ℝ}

theorem ordered_adj (l r : ℝ) (hl : -2 < l) (hr : -2 < r) : (Word.adjacent l r).ordered := (Lib.N7_1.legal_adj hl hr).1

theorem stage_prob (hk : 0 < k) (hl : -2 < l) (hr : -2 < r) : IsProbabilityMeasure (stageLaw k (.adjacent l r)) :=
  Lib.StageLaw.isProbabilityMeasure_stageLaw hk (ordered_adj l r hl hr)

/-- **Scale invariance of the chord.** -/
theorem stage_scale (hk : 0 < k) (hl : -2 < l) (hr : -2 < r) {c : ℝ≥0} (hc : c ≠ 0) :
    (stageLaw k (.adjacent l r)).map (Lib.N61_1.sdil c) = stageLaw k (.adjacent l r) := by
  have ho := ordered_adj l r hl hr
  have h := Lib.N61_1.isStageLaw_sdil hc (Lib.N2_6.isStageLaw_stageLaw hk ho)
  have e : Lib.N61_1.wdil (√(c : ℝ))⁻¹ (Word.adjacent l r) = .adjacent l r := by simp [Lib.N61_1.wdil, Word.adjacent]
  rw [e] at h
  exact Lib.N2_3.isStageLaw_unique hk ho h (Lib.N2_6.isStageLaw_stageLaw hk ho)

theorem zoom_sdil {ε : ℝ} (hε : 0 < ε) (a : Stage) : S11G.zoom (Lib.N61_1.sdil (ε ^ 2).toNNReal a) 1 = S11G.zoom a ε := by
  funext u
  unfold S11G.zoom
  split_ifs with h
  · rfl
  · congr 1
    show (((√((ε ^ 2).toNNReal : ℝ))⁻¹ : ℝ) : ℂ) * a.η ((ε ^ 2).toNNReal * (1 ^ 2 * u.toReal).toNNReal) / ((1 : ℝ) : ℂ) = _
    rw [Real.coe_toNNReal _ (by positivity), Real.sqrt_sq hε.le, ← Real.toNNReal_mul (by positivity), one_pow, one_mul,
      Complex.ofReal_one, div_one, Complex.ofReal_inv, div_eq_inv_mul]

theorem measurable_zoom (ε : ℝ) : Measurable fun a : Stage => S11G.zoom a ε := by
  refine measurable_pi_iff.2 fun u => ?_
  by_cases h : u = ⊤
  · simp [S11G.zoom, h]
  · simp only [S11G.zoom, h, ite_false]
    exact Lib.PathMeasurable.measurable_pt.comp ((stE _).div_const _)

theorem zoom_law (hk : 0 < k) (hl : -2 < l) (hr : -2 < r) {ε : ℝ} (hε : 0 < ε) :
    (stageLaw k (.adjacent l r)).map (fun a => S11G.zoom a ε) = (stageLaw k (.adjacent l r)).map fun a => S11G.zoom a 1 := by
  have hc : (ε ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  conv_rhs => rw [← stage_scale hk hl hr hc]
  rw [Measure.map_map (measurable_zoom 1) (Lib.N61_1.measurable_sdil hc)]
  congr 1; funext a; exact (zoom_sdil hε a).symm

/-- Almost every chord is a simple curve in continuous time, from `0` to `∞`. -/
theorem stage_simple (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) : ∀ᵐ a ∂stageLaw k (.adjacent l r),
    Continuous a.η ∧ Function.Injective a.η ∧ a.η 0 = 0 ∧ Tendsto (pt ∘ a.η) atTop (𝓝 pole) := by
  have hw := Lib.N7_1.legal_adj hl hr
  filter_upwards [Lib.N7_2Fin.ae_facts hk (Lib.N5_2.ready_of_legal hw)] with a ha
  obtain ⟨-, hg, hs, -, -, hlife⟩ := ha
  have hlt := hlife hw
  refine ⟨continuousOn_univ.1 <| hg.1.2.1.mono fun u _ => ?_, fun u v huv => ?_, hg.1.1, hg.2.2.2 hlt⟩
  · show (u : ℝ≥0∞) ≤ a.life
    rw [hlt]; exact le_top
  · exact hs.1 (show (u : ℝ≥0∞) < a.life by rw [hlt]; exact ENNReal.coe_lt_top)
      (show (v : ℝ≥0∞) < a.life by rw [hlt]; exact ENNReal.coe_lt_top) huv

/-- **A chord rescaled by an independent random scale** is a chord, independent of the data `x` which give the scale. -/
theorem prod_zoom (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → Y} (hg : Measurable g) {ε : X → ℝ} (hε : Measurable ε) (h0 : ∀ᵐ x ∂μ, 0 < ε x) :
    (μ.prod (stageLaw k (.adjacent l r))).map (fun p => (g p.1, chordZoom (p.2, ε p.1))) =
      (μ.map g).prod ((stageLaw k (.adjacent l r)).map fun a => S11G.zoom a 1) := by
  have := stage_prob hk.1 hl hr
  have h1 := (Measure.isProbabilityMeasure_map_iff (μ := μ) hg.aemeasurable).2 inferInstance
  have h2 := (Measure.isProbabilityMeasure_map_iff (μ := stageLaw k (.adjacent l r)) (measurable_zoom 1).aemeasurable).2 inferInstance
  have hm : Measurable fun p : X × Stage => (g p.1, chordZoom (p.2, ε p.1)) :=
    (hg.comp measurable_fst).prodMk (measurable_chordZoom.comp (measurable_snd.prodMk (hε.comp measurable_fst)))
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.prod_apply hs, lintegral_map (measurable_measure_prodMk_left hs) hg]
  refine lintegral_congr_ae (h0.mono fun x hx => ?_)
  show stageLaw k (.adjacent l r) {a | (g x, chordZoom (a, ε x)) ∈ s} =
    ((stageLaw k (.adjacent l r)).map fun a => S11G.zoom a 1) (Prod.mk (g x) ⁻¹' s)
  have hs' : MeasurableSet (Prod.mk (g x) ⁻¹' s) := measurable_prodMk_left hs
  rw [← zoom_law hk.1 hl hr hx, Measure.map_apply (measurable_zoom _) hs']
  refine measure_congr ((stage_simple hk hl hr).mono fun a ha => ?_)
  show ((g x, chordZoom (a, ε x)) ∈ s) = ((g x, S11G.zoom a (ε x)) ∈ s)
  rw [chordZoom_eq ha.1]

end MoT.S11T
