import IGBlueprint.Lib.N56_8FinArcA
import IGBlueprint.Lib.N56_6FinTre

/-!
# Node 56.8: the arcs of an ordinary ray

`ae_arc_ge`: almost surely every arc of the trace of a ray has dimension at least `1 + q/8`. The argument of `N56_6FinTre`, restarted at
every rational time and for all short windows.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_8Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_4Fin
open OneRad OneLaw ChartRad ChartProc ChartInst RadTransfer RadSew WinDet GapPath SW
open IGBlueprint.Lib.N73_1Fin (st)

variable {q ρ μ w x : ℝ}

/-- The law of the gap at the cut `s`. -/
theorem gap_law_at (hq : 0 < q) (hρ : -2 < ρ) (s : ℝ) : (wpLaw q ρ μ).map (fun a => a.X s) = gapLaw q ρ μ := by
  have hst0 : Measurable fun a : PlaneRay => st s a := N73_1Fin.measurable_st s
  have := (N73_1Fin.wp_law μ hq hρ).1
  have h6 := N73_1Fin.wp_state (μ := μ) hq hρ s
  have hg1 := (N20_0.gapLaw_probability (μ := μ) hq hρ).1
  have hU : uniformPhase univ = 1 := by
    have h7 : (wpLaw q ρ μ).map (st s) univ = 1 := by
      rw [Measure.map_apply hst0 MeasurableSet.univ, preimage_univ]; exact measure_univ
    rw [h6, ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := gapLaw q ρ μ), mul_one] at h7
    exact h7
  have h9 := congrArg (fun Q : Measure (ℂ × ℝ) => Q.map Prod.snd) h6
  change ((wpLaw q ρ μ).map (st s)).map Prod.snd = (uniformPhase.prod (gapLaw q ρ μ)).map Prod.snd at h9
  rw [Measure.map_map measurable_snd hst0, Measure.map_snd_prod, hU, one_smul] at h9
  exact h9

/-- From a start with an interior gap the event `WinEv c d` fails. -/
theorem ae_not_winEv {c : ℝ} (hc0 : 0 < c) (hq : flowing q) (hρ : -2 < ρ) (hx : x ∈ Ioo 0 (2*π)) {d : ℝ} (hd0 : 0 ≤ d) (hd : d < 1 + q/8) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, r.W ∉ WinEv c d := by
  have hx' := Ioo_subset_Icc_self hx
  have hpi := Real.pi_pos
  filter_upwards [N56_6Fin.ae_radial_ge (μ := μ) (w := w) hq hρ hx', ae_coverTip_injective (μ := μ) (w := w) hq hρ hx',
    ChartInst.ae_valid_radial (μ := μ) (w := w) hq.1 hρ hx', N38_6Fin.gap_moves (μ := μ) (w := w) hq.1 hρ hx'] with r hr hc hv hg hmem
  have htip : Continuous (radialTip r.W) := continuousOn_univ.1 (hv.2.1.mono fun t _ => show (t : ℝ≥0∞) < r.life by
    rw [hv.1]; exact ENNReal.coe_lt_top)
  have hgi : r.V 0 0 - r.W 0 ∈ Ioo 0 (2 * π) := by
    have h : r.V 0 0 - r.W 0 = x := hg.2.1
    rw [h]; exact hx
  have hW : Continuous fun v : ℝ => |r.W v.toNNReal - r.W 0| := ((hc.1.cont.comp continuous_real_toNNReal).sub continuous_const).abs
  have h0 : ∀ᶠ v in 𝓝 (0 : ℝ), |r.W v.toNNReal - r.W 0| < π/9 := hW.continuousAt.eventually_lt continuousAt_const (by simp; positivity)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.1 h0
  obtain ⟨T,hT,hT'⟩ := exists_rat_btwn (show 0 < min δ (min c (π/16)) from lt_min hδ (lt_min hc0 (by positivity)))
  have hosc : ∀ v ∈ Icc (0:ℝ) T, |r.W v.toNNReal - r.W 0| < π/9 := fun v hv => hδ' (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hv.1]; exact hv.2.trans_lt (hT'.trans_le (min_le_left _ _)))
  have hTπ : (T : ℝ) ≤ π/16 := hT'.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hTc : (T : ℝ) ≤ c := hT'.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h1 := dim_of_win hd0 hc.1.cont hc.1.gen0 htip hmem (by exact_mod_cast hT) hTc fun s hs => (hosc s hs).le
  have h2 := hr hgi T hT hTπ fun v hv => (hosc v hv).trans (by linarith)
  exact absurd (h2.trans h1) (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hq.1])).2 hd))

/-- An event for all starts with an interior gap holds for the reciprocal radial path of the ray. -/
theorem ae_inward_at (hq : 0 < q) (hρ : -2 < ρ) {S : Set Angle} (hS : MeasurableSet S)
    (s : ℝ) (hr : ∀ w x, x ∈ Ioo (0 : ℝ) (2*π) → ∀ᵐ r ∂OneRadial q ρ (-μ) w x, r.W ∈ S) :
    ∀ᵐ a ∂wpLaw q ρ μ, (a.inward s).W ∈ S := by
  have hgapI : ∀ᵐ a ∂wpLaw q ρ μ, a.X s ∈ Ioo 0 (2 * π) := by
    have h1 : gapLaw q ρ μ ≪ volume.restrict (Ioo 0 (2 * π)) :=
      (Measure.smul_absolutelyContinuous).trans (withDensity_absolutelyContinuous _ _)
    have h2 : ∀ᵐ y ∂gapLaw q ρ μ, y ∈ Ioo 0 (2 * π) := h1.ae_le (ae_restrict_mem measurableSet_Ioo)
    rw [← gap_law_at hq hρ s] at h2
    exact ae_of_ae_map (measurable_snd.comp (N73_1Fin.measurable_st s)).aemeasurable h2
  obtain ⟨-,hgen,hall⟩ := N73_1Fin.wp_law μ hq hρ
  obtain ⟨-,-,-,-,-,-,hK⟩ := hall s
  let B : Set Radial := Radial.W ⁻¹' Sᶜ
  have hBm : MeasurableSet B := N20_1R.measurable_W hS.compl
  have h1 := hK univ B MeasurableSet.univ hBm
  have hnull : wpLaw q ρ μ {a | a.inward s ∈ B} = 0 := by
    have he : {a : PlaneRay | a.inward s ∈ B} = {a | a.record ρ s ∈ univ ∧ a.inward s ∈ B} := by ext a; simp
    rw [he]
    refine h1.trans ?_
    rw [preimage_univ,Measure.restrict_univ,lintegral_congr_ae (g := fun _ => 0) ?_,lintegral_zero]
    filter_upwards [hgapI] with a hX
    have hx : a.v s+2*π-a.w s ∈ Ioo 0 (2*π) := by
      unfold PlaneRay.v
      constructor <;> linarith [hX.1,hX.2]
    have hm := N20_1R.measurable_W
    calc radial q (-μ) (CircleWord.reciprocal (a.w s) (a.v s) ρ) B
      _ = ((radial q (-μ) (CircleWord.reciprocal (a.w s) (a.v s) ρ)).map Radial.W) Sᶜ :=
        (Measure.map_apply hm hS.compl).symm
      _ = ((OneRadial q ρ (-μ) (a.w s) (a.v s+2*π-a.w s)).map Radial.W) Sᶜ := by
        rw [N20_1R.REC q ρ (-μ) (a.w s) (a.v s) hρ (Ioo_subset_Icc_self hx)]
      _ = OneRadial q ρ (-μ) (a.w s) (a.v s+2*π-a.w s) (Radial.W ⁻¹' Sᶜ) := Measure.map_apply hm hS.compl
      _ = 0 := by
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [hr (a.w s) _ hx] with r h1 h2
        exact h2 h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with a ha
  by_contra hn
  exact ha hn

/-- The interior trace of the reciprocal path is not larger than the ray. -/
theorem dimH_le_arc {e : PlaneRay} (he : e.generated) (hne : ∀ t, e.η t ≠ 0) (s : ℝ) (A : Set ℝ≥0) :
    dimH (radialTip (e.inward s).W '' A ∩ D) ≤ dimH (e.η '' ((fun v : ℝ≥0 => s + v) '' A)) := by
  have h1 := (N24_5Ray.atTip_of_generated he s).1
  have hd := N24_5Ray.differentiableOn_recip h1 (N24_5Ray.zero_mem_trace e s)
  have hi := N24_5Ray.injOn_recip h1 (N24_5Ray.zero_mem_trace e s)
  have hrec : ∀ v, N24_5Ray.recip (e.inv s) (radialTip (e.inward s).W v) = (e.η (s + v))⁻¹ := fun v => by
    have hstep : e.inv s (pt (radialTip (e.inward s).W v)) = pt (e.η (s+v)) :=
      ((he (s+v)).2.2.2 s (by linarith [v.coe_nonneg])).2.2.2 v le_rfl |>.2.1
    rw [N24_5Ray.recip_apply,hstep]; rfl
  let V : Set ℂ := D ∩ N24_5Ray.recip (e.inv s) ⁻¹' {0}ᶜ
  have hV : IsOpen V := hd.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton
  have hsub : radialTip (e.inward s).W '' A ∩ D ⊆ V := by
    rintro _ ⟨⟨v,-,rfl⟩,hD⟩
    exact ⟨hD,by rw [mem_preimage,hrec]; exact inv_ne_zero (hne _)⟩
  refine (N52_1Fin.le_dimH_image (φ := fun z => (N24_5Ray.recip (e.inv s) z)⁻¹) hV ((hd.mono inter_subset_left).inv fun z hz => hz.2)
    (fun z hz w hw h => hi hz.1 hw.1 (inv_injective h)) hsub).trans (dimH_mono ?_)
  rintro _ ⟨_,⟨⟨v,hv,rfl⟩,-⟩,rfl⟩
  exact ⟨s + v,⟨v,hv,rfl⟩,by simp only [hrec,inv_inv]⟩

/-- **Every arc of a ray has the dimension of the trace.** -/
theorem ae_arc_ge {p : Seed} (hp : p.good) (hq4 : p.q < 4) :
    ∀ᵐ e ∂p.rayLaw, ∀ s s' : ℝ, s < s' → ENNReal.ofReal (1 + p.q/8) ≤ dimH (e.η '' Icc s s') := by
  have hq : flowing p.q := ⟨hp.1,hq4⟩
  have hP := N24_5.planeLaw_rayLaw hp
  have h1 : ∀ (m n : ℕ) (s : ℚ), ∀ᵐ e ∂p.rayLaw, (e.inward s).W ∈ (WinEv (1/((n:ℝ)+1)) (1 + p.q/8*(1-1/((m:ℝ)+1))))ᶜ := fun m n s => by
    have h2 : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
    have h3 : 1/((m:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [(m.cast_nonneg : (0:ℝ) ≤ m)])
    have h4 : 0 < p.q/8 := by linarith [hp.1]
    exact ae_inward_at hp.1 hp.2 (measurableSet_winEv _ _).compl s fun w x hx => ae_not_winEv (by positivity) hq hp.2 hx
      (by have := mul_nonneg h4.le (sub_nonneg.2 h3); linarith) (by have := mul_pos h4 h2; linarith)
  filter_upwards [ae_all_iff.2 fun m => ae_all_iff.2 fun n => ae_all_iff.2 (h1 m n),hP.2.1,ae_nonzero_rayLaw hp] with e h1 he hne s s' hss
  obtain ⟨a,ha1,ha2⟩ := exists_rat_btwn hss
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.2 ha2)
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (1 + p.q/8*(1-1/((m:ℝ)+1)))) atTop (𝓝 (ENNReal.ofReal (1+p.q/8))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1:ℝ)).const_mul (p.q/8)).const_add (1:ℝ)
  refine le_of_tendsto' hlim fun m => ?_
  by_contra hlt
  obtain ⟨hWc,hvalid,hlife⟩ := N29_1.inward_good_at he.1 (a : ℝ)
  refine h1 m n a (mem_winEv ?_ hWc (fun v => hvalid.2 v (by rw [hlife]; exact ENNReal.coe_lt_top)) ?_ fun T hT hTc hosc =>
    (dimH_le_arc he.1 hne a _).trans ((dimH_mono (image_mono ?_)).trans (not_le.1 hlt).le))
  · have h3 : 1/((m:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [(m.cast_nonneg : (0:ℝ) ≤ m)])
    have := mul_nonneg (by linarith [hp.1] : 0 ≤ p.q/8) (sub_nonneg.2 h3)
    linarith
  · have h : {v : ℝ≥0 | (v : ℝ≥0∞) < (e.inward a).life} = univ := by ext v; simp [hlife]
    exact continuousOn_univ.1 (h ▸ hvalid.1)
  · rintro _ ⟨v,hv,rfl⟩
    have hv' : (v : ℝ) ≤ T := hv
    exact ⟨by have := v.coe_nonneg; show s ≤ a + (v : ℝ); linarith,by show (a : ℝ) + v ≤ s'; linarith⟩

end IGBlueprint.Lib.N56_8Fin
