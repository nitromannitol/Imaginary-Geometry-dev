import IGBlueprint.Lib.N1_1Localization
import IGBlueprint.Lib.N1_1LocalGap

/-! Realizing the one-mark law from the two smooth-test martingale identities. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff
open IGBlueprint InteractingSLE InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.PocketTraversal

variable {μ : Measure Curve} [IsProbabilityMeasure μ] {E : Set Curve}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Curve)}
    {x b σ : ℝ}

def observed (E : Set Curve) (x : ℝ) (c : Curve) : ℝ → ℝ :=
  E.indicator (fun c s => VE E x c s.toNNReal - WE E c s.toNNReal) c

theorem observed_formula (hx : 0 ≤ x) (hE : ∀ c ∈ E, GoodD c) (b : ℝ)
    (c : Curve) (t : ℝ≥0) :
    control (observed E x) t c = E.indicator
      (fun d => |VE E x d t - WE E d t - x| + |(VE E x d t - x) / 2|) c ∧
    corrected b (observed E x c) t = E.indicator
      (fun d => VE E x d t - WE E d t - x - b * ((VE E x d t - x) / 2)) c := by
  by_cases h : c ∈ E
  · obtain ⟨hg,hd,hL⟩ := hE c h
    obtain ⟨_,hv,_,_,he,_⟩ := mark_fields_stageE h hg hd hL hx
    have e := he t
    simp only [div_eq_mul_inv,intervalIntegral.integral_const_mul] at e
    simp only [control,corrected,observed,indicator_of_mem h,Real.toNNReal_coe,
      Real.toNNReal_zero,hv,WE_zero h hd hL,sub_zero]
    have hi : (∫ s in (0 : ℝ)..t, (VE E x c s.toNNReal - WE E c s.toNNReal)⁻¹) =
        (VE E x c t - x) / 2 := by linarith
    simp only [div_eq_mul_inv,intervalIntegral.integral_const_mul,hi]
    norm_num
  · simp [control,observed,corrected,h,indicator_of_notMem]

omit [IsProbabilityMeasure μ] in
theorem observed_good (hx : 0 ≤ x) (hE : ∀ c ∈ E, GoodD c) (hae : ∀ᵐ c ∂μ, c ∈ E) :
    ∀ᵐ c ∂μ, Continuous (observed E x c) ∧ (∀ s, 0 ≤ observed E x c s) ∧
      (∀ᵐ s ∂volume, 0 ≤ s → 0 < observed E x c s) ∧ observed E x c 0 = x ∧
      ∀ t : ℝ≥0, IntervalIntegrable (fun s => (observed E x c s)⁻¹) volume 0 t := by
  filter_upwards [hae] with c h
  obtain ⟨hg,hd,hL⟩ := hE c h
  obtain ⟨hc,hv,hle,hi,_,hnull⟩ := mark_fields_stageE h hg hd hL hx
  simp only [observed,indicator_of_mem h]
  refine ⟨(hc.sub (continuous_WE _ _)).comp continuous_real_toNNReal,
    fun _ => sub_nonneg.mpr (hle _),?_,by simp [hv,WE_zero h hd hL],hi⟩
  refine ae_iff.mpr (measure_mono_null ?_ hnull)
  intro s hs
  by_contra hbad
  exact hs fun hpos => sub_pos.mpr ((hle _).lt_of_ne fun e => hbad ⟨hpos,e⟩)

theorem positive_of_corrected {X : Curve → ℝ → ℝ}
    (hg : ∀ᵐ c ∂μ, Continuous (X c) ∧ (∀ s, 0 ≤ X c s) ∧
      (∀ᵐ s ∂volume, 0 ≤ s → 0 < X c s) ∧ X c 0 = 0)
    (hM : IsLocalMartingale (fun (t : ℝ≥0) c => corrected b (X c) t) 𝓕 μ) : 0 < b := by
  refine positive_drift_of_adjacent (X := fun (t : ℝ≥0) c => X c t)
    (A := fun (t : ℝ≥0) c => ∫ s in (0 : ℝ)..t, (X c s)⁻¹)
    hM (Eventually.of_forall fun _ => by simp [corrected]) ?_ ?_ ?_
  · exact hg.mono fun c h => h.1.comp NNReal.continuous_coe
  · filter_upwards [hg] with c h t
    refine ⟨h.2.1 _,intervalIntegral.integral_nonneg t.2
      (fun s _ => inv_nonneg.mpr (h.2.1 _)),?_⟩
    simp only [corrected,h.2.2.2,sub_zero,div_eq_mul_inv,intervalIntegral.integral_const_mul,
      sub_add_cancel]
  · filter_upwards [hg] with c h
    by_contra! hn
    have hnull : volume (Icc (0 : ℝ) 1) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp h.2.2.1)
      intro s hs hpos
      have hle := hn s.toNNReal
      rw [Real.coe_toNNReal _ hs.1] at hle
      exact (hpos hs.1).not_ge hle
    simp [Real.volume_Icc] at hnull

theorem from_cutoffs (hx : 0 ≤ x) (hb : 0 < x → 0 < b) (hE : ∀ c ∈ E, GoodD c)
    (hae : ∀ᵐ c ∂μ, c ∈ E) (hE0 : MeasurableSet[𝓕 0] E)
    (hw : Adapted 𝓕 (fun t c => WE E c t)) (hv : Adapted 𝓕 (fun t c => VE E x c t))
    (hm : ∀ k n, Martingale (fun t c =>
      correctedTest b σ n (observed E x c) (cap (observed E x) k t c)) 𝓕 μ)
    (hq : ∀ k n, Martingale (fun t c =>
      correctedTest b σ n (observed E x c) (cap (observed E x) k t c) ^ 2 -
      testClock σ n (observed E x c) (cap (observed E x) k t c)) 𝓕 μ) :
    GapData μ E x σ (b - 2) := by
  have hctrl : StronglyAdapted 𝓕 (control (observed E x)) := by
    intro t
    let : MeasurableSpace Curve := 𝓕 t
    rw [show control (observed E x) t = _ from funext fun c => (observed_formula hx hE b c t).1]
    exact (((((hv t).sub (hw t)).sub measurable_const).abs.add
      (((hv t).sub measurable_const).div_const _).abs).indicator
      (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t) E hE0)).stronglyMeasurable
  have hctrl' (c) : Continuous (control (observed E x) · c) := by
    simp_rw [fun t => (observed_formula hx hE b c t).1]
    by_cases h : c ∈ E
    · simp only [indicator_of_mem h]
      exact (((continuous_VE _ _ _).sub (continuous_WE _ _)).sub continuous_const).abs.add
        (((continuous_VE _ _ _).sub continuous_const).div_const _).abs
    · simp only [indicator_of_notMem h]
      exact continuous_const
  let M := fun (t : ℝ≥0) c => corrected b (observed E x c) t
  have ha : StronglyAdapted 𝓕 M := by
    intro t
    let : MeasurableSpace Curve := 𝓕 t
    rw [show M t = _ from funext fun c => (observed_formula hx hE b c t).2]
    exact (((((hv t).sub (hw t)).sub measurable_const).sub
      (measurable_const.mul (((hv t).sub measurable_const).div_const _))).indicator
      (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t) E hE0)).stronglyMeasurable
  have hc (c) : Continuous (M · c) := by
    unfold M
    simp_rw [fun t => (observed_formula hx hE b c t).2]
    by_cases h : c ∈ E
    · simp only [indicator_of_mem h]
      exact (((continuous_VE _ _ _).sub (continuous_WE _ _)).sub continuous_const).sub
        (continuous_const.mul (((continuous_VE _ _ _).sub continuous_const).div_const _))
    · simp only [indicator_of_notMem h]
      exact continuous_const
  obtain ⟨hM,hQ⟩ := local_pair b σ x hx (observed E x)
    (observed_good hx hE hae) hctrl hctrl' ha hc hm hq
  have hb' : 0 < b := by
    rcases hx.eq_or_lt with rfl | hp
    · exact positive_of_corrected ((observed_good (le_refl 0) hE hae).mono fun c h =>
        ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩) hM
    · exact hb hp
  refine gapData_of_local hx hb' (hae.mono fun c h => ⟨h,hE c h⟩) hw hv ha hc
    (fun _ => by simp [M,corrected]) hM hQ ?_
  filter_upwards [hae] with c h t
  obtain ⟨hg,hd,hL⟩ := hE c h
  have hv0 := (mark_fields_stageE h hg hd hL hx).2.1
  simp only [M,corrected,observed,indicator_of_mem h,Real.toNNReal_coe,Real.toNNReal_zero,
    hv0,WE_zero h hd hL]
  ring

/-- The adjacent law forces a positive Bessel drift. The same argument for positive
marks now works even with negative log drift and repeated visits to zero. -/
theorem oneBody_of_cutoff_problem {G : ℝ → Measure Curve} (hσ : 0 ≤ σ)
    (h : ∀ x, 0 ≤ x → IsProbabilityMeasure (G x) ∧
      ∃ (E : Set Curve) (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Curve)),
      (∀ c ∈ E, GoodD c) ∧ (∀ᵐ c ∂G x, c ∈ E) ∧ MeasurableSet[F 0] E ∧
      Adapted F (fun t c => WE E c t) ∧ Adapted F (fun t c => VE E x c t) ∧
      (∀ k n, Martingale (fun t c =>
        correctedTest b σ n (observed E x c) (cap (observed E x) k t c)) F (G x)) ∧
      (∀ k n, Martingale (fun t c =>
        correctedTest b σ n (observed E x c) (cap (observed E x) k t c) ^ 2 -
        testClock σ n (observed E x c) (cap (observed E x) k t c)) F (G x))) :
    OneBody .right G (σ^2) (b - 2) := by
  have hρ : -2 < b - 2 := by
    obtain ⟨hP,E,F,hg,he,h0,hw,hv,hm,hq⟩ := h 0 le_rfl
    exact weight_of_adjacent_gap (he.mono fun c hc => ⟨hc,hg c hc⟩)
      (from_cutoffs le_rfl (fun hp => False.elim (lt_irrefl _ hp)) hg he h0 hw hv hm hq)
  apply oneBody_right_of_gap hσ hρ
  intro x hx
  obtain ⟨hP,E,F,hg,he,h0,hw,hv,hm,hq⟩ := h x hx
  have hd := from_cutoffs hx (fun _ => by linarith) hg he h0 hw hv hm hq
  refine ⟨E,F.le 0 E h0,fun c hc => (hg c hc).2.1,he.mono fun c hc =>
    ⟨hc,(hg c hc).1,(hg c hc).2.2⟩,hd,fun hz => ?_⟩
  subst σ
  exact deterministic_of_zero_noise hx hρ (he.mono fun c hc => ⟨hc,hg c hc⟩) hd

end IGBlueprint.Lib.N1_1.GapCutoff
