import MoT.S11ZA2D
import MoT.S11ZA2E

/-!
# 11.Za2: the zoom of the model law at one root (text `13-roots.tex` 46 to 68, first part of Lemma 11.1)

The proof is shorter than in the plan. On one sample space the model `G - θ log|z|` is equal, on the half-disk of radius `1`, to the last-zero
chart of the wedge with drift `Q - θ` (4.L4 (c)). So the zoom of the model is, off the event that the wedge has length at most `e^{-γb/2}` on
the fixed radius `δ`, the wedge plus `b` in its unit chart, on radius `R`. For every `b` the latter has exactly the law of the wedge in its unit
chart (level invariance). The probability of the event goes to `0` since the wedge has positive length on radius `δ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV (tvDist)
open scoped NNReal ENNReal Real Classical

namespace MoT.S11ZA2

open Anc S04L4

variable {γ : ℝ}

/-- **The wedge plus a constant, in its unit chart**, has the law of the wedge in its unit chart; here for the last-zero chart. -/
theorem unit_law (hγ : γ ∈ Ioo 0 2) {d : ℝ} (hd : 0 < d) (s : Side) (b : ℝ) :
    Smp.map (fun p => unitChart γ (.len s) (shift (lzF γ d p) b)) = unitWedge γ (wt γ d) (.len s) := by
  have hF := measurable_fieldOf (U := hWin) γ
  have hU := measurable_unit γ s
  have hUb : Measurable fun q : C(ℝ, ℝ) × HField => unitChart γ (.len s) (shift (fieldOf γ q) b) := hU.comp ((measurable_shift b).comp hF)
  have hc : ∀ T : ℝ, Conf (mulChart (Real.exp T)) hWin hWin := conf_dil .strip
  have h1 : Smp.map (fun p => unitChart γ (.len s) (shift (lzF γ d p) b)) =
      (muZ d).map fun q => unitChart γ (.len s) (shift (fieldOf γ q) b) := by
    have h := Measure.map_map (μ := Smp) hUb (mp_lz d).measurable
    rw [(mp_lz d).map_eq] at h
    exact h.symm
  have h2 : (muZ d).map (fun q => unitChart γ (.len s) (shift (fieldOf γ q) b)) =
      (muF d).map fun q => unitChart γ (.len s) (shift (fieldOf γ q) b) := by
    rw [← (mp_back hd).map_eq, Measure.map_map hUb (mp_back hd).measurable]
    refine Measure.map_congr ?_
    filter_upwards [ae_goodZ hγ hd, Measure.quasiMeasurePreserving_fst.ae (ae_tme_Z 2 d)] with q hq ht
    show _ = unitChart γ (.len s) (shift (fieldOf γ (back q)) b)
    rw [fieldOf_back ht, show shift (chg γ hWin (mulChart (Real.exp (fz q.1))) (fieldOf γ q)) b =
      chg γ hWin (mulChart (Real.exp (fz q.1))) (shift (fieldOf γ q) b) from (S03S2.chg_add γ (hc _) _ continuousOn_const).symm]
    exact (unit_dil hγ (hq.shift b) (Real.exp_pos _) s).symm
  have hs : MeasurePreserving (fun q : C(ℝ, ℝ) × HField => (rec (-b) q.1, dil hWin (tau (-b) q.1) q.2)) (muF d) (muF d) :=
    mp_skew .strip (mp_rec two_pos hd.le (-b)) (measurable_tau (-b))
  have h3 : (muF d).map (fun q => unitChart γ (.len s) (shift (fieldOf γ q) b)) = (muF d).map fun q => unitChart γ (.len s) (fieldOf γ q) := by
    have hUF : Measurable fun q : C(ℝ, ℝ) × HField => unitChart γ (.len s) (fieldOf γ q) := hU.comp hF
    conv_rhs => rw [← hs.map_eq, Measure.map_map hUF hs.measurable]
    refine Measure.map_congr ?_
    filter_upwards [ae_goodF hγ hd.le, Measure.quasiMeasurePreserving_fst.ae (ae_tme_F zero_le_two d)] with q hq ht
    show _ = unitChart γ (.len s) (fieldOf γ (shR (tau (-b) q.1, -b, q.1), dil hWin (tau (-b) q.1) q.2))
    rw [← fieldOf_chart γ .strip ht, neg_neg]
    exact (unit_dil hγ (hq.shift b) (Real.exp_pos _) s).symm
  rw [h1, h2, h3]
  unfold unitWedge
  rw [thick_eq hγ, Measure.map_map hU hF]
  rfl

/-- A positive random size is small with small probability. -/
theorem tendsto_bad {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ≥0∞} (hf : Measurable f)
    (h0 : ∀ᵐ ω ∂P, 0 < f ω) {g : ℝ → ℝ≥0∞} (hg : Tendsto g atTop (𝓝 0)) : Tendsto (fun b => P {ω | f ω ≤ g b}) atTop (𝓝 0) := by
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) atTop (A := ∅) (As := fun b => {ω | f ω ≤ g b})
    MeasurableSet.empty (fun b => measurableSet_le hf measurable_const) (by
      filter_upwards [h0] with ω hω
      filter_upwards [hg.eventually (gt_mem_nhds hω)] with b hb
      exact ⟨fun h => absurd hb (not_lt.2 h), fun h => absurd h (notMem_empty ω)⟩)
  rwa [measure_empty] at h

theorem tendsto_size (hγ : γ ∈ Ioo 0 2) : Tendsto (fun b : ℝ => ENNReal.ofReal (Real.exp (-(γ / 2) * b))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun b : ℝ => -(γ / 2) * b) atTop atBot := tendsto_id.const_mul_atTop_of_neg (by linarith [hγ.1])
  have := ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp h1)
  rwa [ENNReal.ofReal_zero] at this

/-- The event on which the zoom is not yet the wedge has small probability. -/
theorem tendsto_event (hγ : γ ∈ Ioo 0 2) {d : ℝ} (hd : 0 < d) (s : Side) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun b : ℝ => Smp {p | len γ s (lzF γ d p) δ ≤ ENNReal.ofReal (Real.exp (-(γ / 2) * b))}) atTop (𝓝 0) := by
  have h1 : Measurable fun h : HField => len γ s h δ :=
    (Measure.measurable_coe (measurableSet_bk s δ)).comp ((S03A2M.choice_borel γ).2 hWin _ (flat _ open0)).1
  refine tendsto_bad (h1.comp (measurable_lzF γ d)) ?_ (tendsto_size hγ)
  filter_upwards [ae_good_lz hγ hd] with p hp
  have h2 : (0 : ℝ) < δ / 2 := by linarith
  exact zero_le.trans_lt ((hp.grow s).mono h2 hδ (by linarith))

theorem wt_eq (hγ : γ ∈ Ioo 0 2) (θ : ℝ) : wt γ (Q γ - θ) = γ ^ 2 + 2 - γ * θ := by
  have := hγ.1.ne'
  unfold wt Q QuantumZipper.Qc; field_simp; ring

/-- The scale does not depend on the radius from which it is read. -/
theorem scale_local {s : Side} {h : HField} (H : Lm γ h) {r ρ b : ℝ} (hρ : ρ ≤ r) (h1 : zoomScale γ (.len s) r b h < ρ)
    (h2 : zoomScale γ (.len s) r b h < 1) : zoomScale γ (.len s) ρ b h = zoomScale γ (.len s) r b h := by
  set m := ENNReal.ofReal (Real.exp (-(Gauge.len s).rate γ * b)) with hm
  set S := lev ((Gauge.len s).size γ (Metric.ball 0 r) h) (ENNReal.ofReal r) m with hS
  set S' := lev ((Gauge.len s).size γ (Metric.ball 0 ρ) h) (ENNReal.ofReal ρ) m with hS'
  have e : zoomScale γ (.len s) r b h = if S.Nonempty then sInf S else 1 := rfl
  have e' : zoomScale γ (.len s) ρ b h = if S'.Nonempty then sInf S' else 1 := rfl
  have hne : S.Nonempty := by
    by_contra hn
    rw [e, ite_eq_right hn] at h2
    exact lt_irrefl _ h2
  rw [e, ite_eq_left hne] at h1
  have hmem : ∀ a, a ∈ S' ↔ a ∈ S ∧ a < ρ := fun a => by
    constructor
    · rintro ⟨h0, ha, hA⟩
      have ha := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0.le).1 ha
      have har := ha.trans_le hρ
      rw [size_ball H ha] at hA
      exact ⟨⟨h0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0.le).2 har, by rw [size_ball H har]; exact hA⟩, ha⟩
    · rintro ⟨⟨h0, ha, hA⟩, haρ⟩
      have ha := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0.le).1 ha
      rw [size_ball H ha] at hA
      exact ⟨h0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0.le).2 haρ, by rw [size_ball H haρ]; exact hA⟩
  have hb : BddBelow S := ⟨0, fun a ha => ha.1.le⟩
  have hb' : BddBelow S' := ⟨0, fun a ha => ha.1.le⟩
  obtain ⟨a, ha, haρ⟩ := exists_lt_of_csInf_lt hne h1
  have hne' : S'.Nonempty := ⟨a, (hmem a).2 ⟨ha, haρ⟩⟩
  rw [e, e', ite_eq_left hne, ite_eq_left hne']
  refine le_antisymm (le_csInf hne fun x hx => ?_) (csInf_le_csInf hb hne' fun x hx => ((hmem x).1 hx).1)
  rcases lt_or_ge x ρ with hxρ | hxρ
  · exact csInf_le hb' ((hmem x).2 ⟨hx, hxρ⟩)
  · exact (csInf_le hb' ((hmem a).2 ⟨ha, haρ⟩)).trans (haρ.le.trans hxρ)

/-- **11.Za2, the model law at one root.** For `G - θ log|z|`, `θ < Q`: the scale of the zoom tends to `0` in probability; it does not
depend on the gauge radius (`ρ` in place of `r`, `ρ ≤ r`) as soon as it is below `ρ` and not the default value `1`; the zoom tends in total
variation on every bounded window to the wedge of weight `k + 2 - γθ` in the chart in which the gauge is one. Text `13-roots.tex` 46 to 68. -/
theorem zoom_model {γ θ : ℝ} (hγ : γ ∈ Ioo 0 2) (hθ : θ < Q γ) (s : Side) {r : ℝ} (hr : 0 < r) :
    (∀ ρ > 0, Tendsto (fun b => modelH θ {h | ρ ≤ zoomScale γ (.len s) r b h}) atTop (𝓝 0)) ∧
    (∀ ρ ∈ Ioc 0 r, ∀ᵐ h ∂modelH θ, ∀ b : ℝ, zoomScale γ (.len s) r b h < ρ →
      0 < zoomScale γ (.len s) r b h ∧
        (zoomScale γ (.len s) r b h < 1 → zoomScale γ (.len s) ρ b h = zoomScale γ (.len s) r b h)) ∧
    ∀ R > 0, Tendsto (fun b => tvDist ((modelH θ).map fun h => near R (zoom γ (.len s) r b h))
      ((unitWedge γ (γ ^ 2 + 2 - γ * θ) (.len s)).map (near R))) atTop (𝓝 0) := by
  have hd : 0 < Q γ - θ := sub_pos.2 hθ
  have hM := modF_law θ
  have hC := ae_couple hγ hθ
  refine ⟨fun ρ hρ => ?_, fun ρ hρ => ?_, fun R hR => ?_⟩
  · have hδ : 0 < min (1 / 2) (min r ρ) := lt_min (by norm_num) (lt_min hr hρ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_event hγ hd s hδ) (fun b => zero_le) fun b => ?_
    have hS : MeasurableSet {h : HField | ρ ≤ zoomScale γ (.len s) r b h} := measurableSet_le measurable_const (measurable_zoomScale γ s r b)
    show modelH θ {h | ρ ≤ zoomScale γ (.len s) r b h} ≤ _
    rw [← hM.2, Measure.map_apply_of_aemeasurable hM.1 hS]
    refine measure_mono_ae ?_
    filter_upwards [hC] with p hp (h1 : ρ ≤ zoomScale γ (.len s) r b (modF θ p))
    by_contra hn
    have h2 := (zoom_near (r := r) (R := 1) hp.2.1 hp.1 hp.2.2 hδ ((min_le_left _ _).trans_lt (by norm_num))
      ((min_le_right _ _).trans (min_le_left _ _)) one_pos (by rw [one_mul]; exact (min_le_left _ _).trans (by norm_num)) (not_le.1 hn)).1
    exact absurd (h2.trans_le ((min_le_right _ _).trans (min_le_right _ _))) (not_lt.2 h1)
  · have h1 : ∀ᵐ h ∂modelH θ, Lm γ h := by
      rw [← hM.2]
      refine (ae_map_iff hM.1 ?_).2 (hC.mono fun p hp => hp.2.1)
      exact ((S03A2M.choice_borel γ).2 hWin _ (flat _ open0)).2
    filter_upwards [h1] with h hh b hb
    exact ⟨zoomScale_pos γ s r b h, scale_local hh hρ.2 hb⟩
  · have hδ : 0 < min (1 / 2) (min r R⁻¹) := lt_min (by norm_num) (lt_min hr (inv_pos.2 hR))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_event hγ hd s hδ) (fun b => zero_le) fun b => ?_
    have hn : Measurable (near R : HField → Fld (ballWin hWin R)) := S11ZG.measurable_near R
    have hZ : Measurable fun h : HField => near R (zoom γ (.len s) r b h) := hn.comp (measurable_zoom γ s r b)
    have hU : Measurable fun p => unitChart γ (.len s) (shift (lzF γ (Q γ - θ) p) b) :=
      (measurable_unit γ s).comp ((measurable_shift b).comp (measurable_lzF γ _))
    show tvDist ((modelH θ).map fun h => near R (zoom γ (.len s) r b h)) ((unitWedge γ (γ ^ 2 + 2 - γ * θ) (.len s)).map (near R)) ≤ _
    rw [← hM.2, AEMeasurable.map_map_of_aemeasurable hZ.aemeasurable hM.1, ← wt_eq hγ θ, ← unit_law hγ hd s b, Measure.map_map hn hU]
    refine QuantumZipper.D3Plus.tvDist_map_le_of_ae_eq_off (hZ.comp_aemeasurable hM.1) (hn.comp hU).aemeasurable _ ?_
    filter_upwards [hC] with p hp hb
    refine (zoom_near hp.2.1 hp.1 hp.2.2 hδ ((min_le_left _ _).trans_lt (by norm_num)) ((min_le_right _ _).trans (min_le_left _ _)) hR ?_
      (not_le.1 hb)).2
    calc R * min (1 / 2) (min r R⁻¹) ≤ R * R⁻¹ := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hR.le
      _ = 1 := mul_inv_cancel₀ hR.ne'

end MoT.S11ZA2
