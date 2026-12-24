import IGBlueprint.Lib.N78_KmvOff
import IGBlueprint.Lib.N37_3Carry

/-!
# Node 78.1, the Markov step: functions which are not the density of a distribution

`regular hWin f` is `Classical.epsilon` of `N φ = ∫ f φ`. When no such `N` exists (`¬ Rep f`) its value does not depend on `f` (`regular_junk`).
`sg p` is harmonic off `p`, tends to zero on the wall, and `m + sg p` is not the density of a distribution (`not_rep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Mst

open IGBlueprint IGBlueprint.Lib.N78_Kmn IGBlueprint.Lib.N78_Kmv

/-- `f` is the density of a distribution on the half plane. -/
def Rep (f : ℂ → ℝ) : Prop := ∃ N : HField, ∀ φ : HTest, N φ = ∫ z, f z * φ z

theorem rep_spec {f : ℂ → ℝ} (h : Rep f) (φ : HTest) : regular hWin f φ = ∫ z, f z * φ z :=
  Classical.epsilon_spec (p := fun N : HField => ∀ φ : HTest, N φ = ∫ z, f z * φ z) h φ

theorem rep_harm {f : ℂ → ℝ} (h : Harmonic H f) : Rep f := ⟨_, N25_2.regular_apply (N37_3Cy.locInt_harmH h)⟩

/-- The value of `regular` at a function which is no density does not depend on the function. -/
theorem regular_junk {f f' : ℂ → ℝ} (h : ¬ Rep f) (h' : ¬ Rep f') : regular hWin f = regular hWin f' := by
  have e : (fun N : HField => ∀ φ : HTest, N φ = ∫ z, f z * φ z) = fun N : HField => ∀ φ : HTest, N φ = ∫ z, f' z * φ z :=
    funext fun N => propext ⟨fun a => (h ⟨N, a⟩).elim, fun a => (h' ⟨N, a⟩).elim⟩
  unfold regular
  exact congrArg Classical.epsilon e

/-- The singular part. -/
def pol (p z : ℂ) : ℝ := (((z - p) ^ 4)⁻¹).re

theorem exists_eta : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ ζ ∈ ball (1 : ℂ) η, 1 / 2 < ((ζ ^ 4)⁻¹).re := by
  have hc : ContinuousAt (fun ζ : ℂ => ((ζ ^ 4)⁻¹).re) 1 :=
    Complex.continuous_re.continuousAt.comp ((by fun_prop : ContinuousAt (fun ζ : ℂ => ζ ^ 4) 1).inv₀ (by norm_num))
  have h1 : ∀ᶠ ζ in 𝓝 (1 : ℂ), 1 / 2 < ((ζ ^ 4)⁻¹).re := hc.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff_ball.1 h1
  exact ⟨min η (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num), fun ζ hζ => h ζ (ball_subset_ball (min_le_left _ _) hζ)⟩

/-- On a small disc beside `p` the singular part is large. -/
theorem pol_large {η : ℝ} (hη : ∀ ζ ∈ ball (1 : ℂ) η, 1 / 2 < ((ζ ^ 4)⁻¹).re) {p z : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : z ∈ ball (p + r) (η * r)) : (r ^ 4)⁻¹ / 2 ≤ pol p z := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have h1 : (z - p) / r ∈ ball (1 : ℂ) η := by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have e : (z - p) / r - 1 = (z - (p + r)) / r := by field_simp; ring
    rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_iff₀ hr]
    exact hz
  have h2 := hη _ h1
  have e : ((z - p) ^ 4)⁻¹ = (((r ^ 4)⁻¹ : ℝ) : ℂ) * (((z - p) / r) ^ 4)⁻¹ := by
    push_cast
    rw [div_pow, inv_div, ← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero 4 hr'), one_div]
  unfold pol
  rw [e, Complex.re_ofReal_mul]
  have h3 : 0 < (r ^ 4)⁻¹ := by positivity
  nlinarith

/-- The singular part is not integrable at `p`. -/
theorem pol_not_int (p : ℂ) {δ : ℝ} (hδ : 0 < δ) : ¬ IntegrableOn (pol p) (ball p δ) := by
  intro hi
  obtain ⟨η, hη0, hη1, hη⟩ := exists_eta
  set I := ∫ z in ball p δ, |pol p z| with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_ball fun _ _ => abs_nonneg _
  have key : ∀ r : ℝ, 0 < r → r < δ / 2 → Real.pi * η ^ 2 / 2 ≤ I * r ^ 2 := fun r hr hrδ => by
    have hsub : ball (p + r) (η * r) ⊆ ball p δ := fun z hz => by
      rw [mem_ball] at hz ⊢
      have h1 := dist_triangle z (p + r) p
      have h2 : dist (p + (r : ℂ)) p = r := by rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le]
      nlinarith
    have h1 : ∫ _ in ball (p + r) (η * r), (r ^ 4)⁻¹ / 2 ≤ ∫ z in ball (p + r) (η * r), |pol p z| :=
      setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) (IntegrableOn.mono_set (f := fun z => |pol p z|) hi.abs hsub) measurableSet_ball
        fun z hz => (pol_large hη hr hz).trans (le_abs_self _)
    have h2 : ∫ z in ball (p + r) (η * r), |pol p z| ≤ I :=
      setIntegral_mono_set hi.abs (.of_forall fun _ => abs_nonneg _) hsub.eventuallyLE
    have hv : volume.real (ball (p + (r : ℂ)) (η * r)) = (η * r) ^ 2 * Real.pi := by
      rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (by positivity)]
      rfl
    rw [setIntegral_const, hv, smul_eq_mul] at h1
    have h3 := h1.trans h2
    have h4 : (η * r) ^ 2 * Real.pi * ((r ^ 4)⁻¹ / 2) = Real.pi * η ^ 2 / 2 / r ^ 2 := by
      field_simp
    rw [h4, div_le_iff₀ (by positivity)] at h3
    exact h3
  have hlim : Tendsto (fun r : ℝ => I * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => I * r ^ 2) (𝓝 0) (𝓝 (I * 0 ^ 2)) := (by fun_prop : Continuous fun r : ℝ => I * r ^ 2).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have h5 : Real.pi * η ^ 2 / 2 ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with r hr using key r hr.1 hr.2
  have : 0 < Real.pi * η ^ 2 / 2 := by positivity
  linarith

/-- A test which is one near a point. -/
theorem exists_one {p : ℂ} (hp : p ∈ H) : ∃ φ : HTest, ∃ δ : ℝ, 0 < δ ∧ closedBall p δ ⊆ H ∧ ∀ z ∈ ball p δ, φ z = 1 := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 QuantumZipper.isOpen_H p hp
  let f : ContDiffBump p := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  refine ⟨⟨f, f.contDiff, f.hasCompactSupport, ?_⟩, ρ / 4, by positivity, (closedBall_subset_ball (by linarith)).trans hb, fun z hz => ?_⟩
  · rw [f.tsupport_eq]
    exact (closedBall_subset_ball (by show ρ / 2 < ρ; linarith)).trans hb
  · exact f.one_of_mem_closedBall (ball_subset_closedBall hz)

/-- **A continuous function plus the singular part is not the density of a distribution.** -/
theorem not_rep {k : ℂ → ℝ} (hk : ContinuousOn k H) {p : ℂ} (hp : p ∈ H) : ¬ Rep fun z => k z + pol p z := by
  rintro ⟨N, hN⟩
  have hint : ∀ (φ : HTest) (δ : ℝ), 0 < δ → closedBall p δ ⊆ H → (∀ z ∈ ball p δ, φ z = 1) → N φ = 0 := fun φ δ hδ hH h1 => by
    rw [hN]
    refine integral_undef fun hi => pol_not_int p hδ ?_
    have h2 : IntegrableOn (fun z => k z + pol p z) (ball p δ) :=
      hi.integrableOn.congr_fun (fun z hz => by simp only [h1 z hz, mul_one]) measurableSet_ball
    have h3 : IntegrableOn k (ball p δ) := ((hk.mono hH).integrableOn_compact (isCompact_closedBall p δ)).mono_set ball_subset_closedBall
    exact (h2.sub h3).congr_fun (fun z _ => by simp) measurableSet_ball
  obtain ⟨φ, δ, hδ, hH, h1⟩ := exists_one hp
  have hO : IsOpen (H \ {p}) := QuantumZipper.isOpen_H.sdiff isClosed_singleton
  have hc : ContinuousOn (fun z => k z + pol p z) (H \ {p}) := (hk.mono sdiff_subset).add
    (Complex.continuous_re.comp_continuousOn (ContinuousOn.inv₀ (by fun_prop) fun z hz => pow_ne_zero 4 (sub_ne_zero.2 hz.2)))
  have h0 : EqOn (fun z => k z + pol p z) (fun _ => 0) (H \ {p}) := by
    refine eq_of_bumps hO sdiff_subset hc continuousOn_const fun n i hB => ?_
    set χ := bmp n (TopologicalSpace.denseSeq ℂ i) with hχ
    have hpn : p ∉ tsupport χ := fun h => (hB (bmp_supp n _ h)).2 rfl
    obtain ⟨ε, hε, hεb⟩ := Metric.isOpen_iff.1 (isClosed_tsupport χ).isOpen_compl p hpn
    have h2 : N (φ + χ) = 0 := hint _ (min δ ε) (lt_min hδ hε) ((closedBall_subset_closedBall (min_le_left _ _)).trans hH) fun z hz => by
      show φ z + χ z = 1
      rw [h1 z (ball_subset_ball (min_le_left _ _) hz), image_eq_zero_of_notMem_tsupport (hεb (ball_subset_ball (min_le_right _ _) hz)), add_zero]
    rw [map_add, hint φ δ hδ hH h1, zero_add, hN] at h2
    rw [h2]
    simp
  -- a continuous function is bounded near `p`
  obtain ⟨η, hη0, -, hη⟩ := exists_eta
  have hlim : Tendsto (fun r : ℝ => p + (r : ℂ)) (𝓝[>] 0) (𝓝 p) := by
    have : Tendsto (fun r : ℝ => p + (r : ℂ)) (𝓝 0) (𝓝 (p + ((0 : ℝ) : ℂ))) := (by fun_prop : Continuous fun r : ℝ => p + (r : ℂ)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hk' : Tendsto (fun r : ℝ => k (p + r)) (𝓝[>] 0) (𝓝 (k p)) := (hk.continuousAt (QuantumZipper.isOpen_H.mem_nhds hp)).tendsto.comp hlim
  have hbig : Tendsto (fun r : ℝ => (r ^ 4)⁻¹ / 2) (𝓝[>] 0) atTop := by
    refine Tendsto.atTop_div_const (by norm_num) (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
    · have : Tendsto (fun r : ℝ => r ^ 4) (𝓝 0) (𝓝 (0 ^ 4)) := (by fun_prop : Continuous fun r : ℝ => r ^ 4).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact pow_pos (mem_Ioi.1 hr) 4
  obtain ⟨r, hr, h3, h4, h5⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    ((hlim.eventually (QuantumZipper.isOpen_H.mem_nhds hp)).and
      ((hk'.eventually (lt_mem_nhds (sub_one_lt (k p)))).and (hbig.eventually_ge_atTop (1 - k p))))).exists
  have hr0 : 0 < r := hr
  have h6 := pol_large hη hr0 (mem_ball_self (x := p + (r : ℂ)) (by positivity : 0 < η * r))
  have h7 : k (p + r) + pol p (p + r) = 0 := h0 ⟨h3, fun h => hr0.ne' (by simpa using h)⟩
  linarith

/-- The singular part, reflected at the wall. -/
def sg (p z : ℂ) : ℝ := pol p z - pol (starRingEnd ℂ p) z

theorem conj_out {p : ℂ} (hp : p ∈ H) {z : ℂ} (hz : 0 ≤ z.im) : z - starRingEnd ℂ p ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  have h2 : 0 < p.im := hp
  simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at h1
  linarith

theorem pol_harm {p z : ℂ} (h : z - p ≠ 0) : InnerProductSpace.HarmonicAt (pol p) z :=
  AnalyticAt.harmonicAt_re (f := fun z => ((z - p) ^ 4)⁻¹) ((by fun_prop : AnalyticAt ℂ (fun z => (z - p) ^ 4) z).inv (pow_ne_zero 4 h))

theorem sg_harm {p : ℂ} (hp : p ∈ H) : Harmonic (H \ {p}) (sg p) := fun _ hz =>
  (pol_harm (sub_ne_zero.2 hz.2)).sub (pol_harm (conj_out hp (le_of_lt hz.1)))

theorem not_rep_sg {m : ℂ → ℝ} (hm : Harmonic H m) {p : ℂ} (hp : p ∈ H) : ¬ Rep fun z => m z + sg p z := by
  have h := not_rep (k := fun z => m z - pol (starRingEnd ℂ p) z)
    (fun z hz => ((hm z hz).1.continuousAt.sub (pol_harm (conj_out hp (le_of_lt hz))).1.continuousAt).continuousWithinAt) hp
  have e : (fun z => m z - pol (starRingEnd ℂ p) z + pol p z) = fun z => m z + sg p z := funext fun z => by unfold sg; ring
  rwa [e] at h

/-- The singular part tends to zero on the wall. -/
theorem sg_wall {p : ℂ} (hp : p ∈ H) (t : ℝ) : Tendsto (sg p) (𝓝[H] (t : ℂ)) (𝓝 0) := by
  have ht : (t : ℂ) - p ≠ 0 := fun h => by
    have h1 := congrArg Complex.im h
    have h2 : 0 < p.im := hp
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im] at h1
    linarith
  have h1 : ContinuousAt (sg p) t := (pol_harm ht).1.continuousAt.sub (pol_harm (conj_out hp (by simp))).1.continuousAt
  have h2 : sg p t = 0 := by
    unfold sg pol
    have e : (((t : ℂ) - starRingEnd ℂ p) ^ 4)⁻¹ = starRingEnd ℂ ((((t : ℂ) - p) ^ 4)⁻¹) := by
      simp only [map_inv₀, map_pow, map_sub, Complex.conj_ofReal]
    rw [e, Complex.conj_re, sub_self]
  have h3 := h1.tendsto
  rw [h2] at h3
  exact h3.mono_left nhdsWithin_le_nhds

end IGBlueprint.Lib.N78_Mst
