import IGBlueprint.Lib.N33_1FinIChr

/-!
# Node 33.1: the shift law in the disk

`dtf_harm`: a field harmonic off the hull is harmonic in the domain of the disk. `Rig.shift_disk`: the characters of the
disk field shift by `lc` along the Dirichlet directions which survive at the clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (fwdMap fwdHull logDerivFwd)
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N24_2Fin IGBlueprint.Lib.N21_2Fin

theorem trn_harm : Harmonic D trn := fun z hz => by
  have h1 : 1 - z ∈ Complex.slitPlane := Or.inl (by
    have h2 := (Complex.abs_re_le_norm z).trans_lt (mem_D.1 hz)
    have h3 := (abs_lt.1 h2).2
    simp; exact h3)
  have h2 : AnalyticAt ℂ (fun z : ℂ => (π / 2 * Complex.I - 2 * Complex.log (1 - z))) z :=
    analyticAt_const.sub (analyticAt_const.mul ((analyticAt_const.sub analyticAt_id).clog h1))
  refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun x => ?_)).2 h2.harmonicAt_im
  simp [trn, Complex.log_im, Complex.mul_im]

variable {K : ℝ} {w : Word} {u : ℂ}

/-- A field harmonic off the hull is harmonic in the domain of the disk. -/
theorem dtf_harm {W : ℝ → ℝ} {τ : ℝ} (h : Blow W u τ) (t : ℝ≥0) {k : HField}
    (hk : IsHarmonicDistOn k (H \ fwdHull W (tm W u t))) :
    HarmonicDist (diskTargetField K u k) (radialDomain (rW W u) t) := by
  have hu : u ∈ H := h.mem
  obtain ⟨v, hv, hr⟩ := hk
  have hO' : IsOpen (radialDomain (rW W u) t) :=
    RadGen.isOpen_radialDomain (h.rW_cont.comp continuous_real_toNNReal).continuousOn
  have hmem : ∀ z ∈ radialDomain (rW W u) t, lch u z ∈ H \ fwdHull W (tm W u t) := fun z hz => by
    have hD := Blow.dom_sub t hz
    rw [show lch u z = dh u z from localCoord_diskToHalf hD]
    exact ⟨dh_mem hu hD, (h.dom_iff t hD).1 hz⟩
  have hd : ∀ z ∈ radialDomain (rW W u) t, AnalyticAt ℂ (lch u) z := fun z hz =>
    lch_diff.analyticAt (dWin.isOpen.mem_nhds (by
      show z ∈ points dWin; rw [points_dWin]; exact Blow.dom_sub t hz))
  have hH : Harmonic (radialDomain (rW W u) t) fun z => v (lch u z) + -chi K * trn z := fun z hz =>
    (N4_1.harmonicAt_comp (hv _ (hmem z hz)) (hd z hz)).add
      (N21_3.harmonicAt_const_mul (trn_harm z (Blow.dom_sub t hz)) _)
  refine ⟨_, hH, fun φ hφ => ?_⟩
  obtain ⟨ψ, hp, hs⟩ := push_ex hu φ
  rw [dtf_apply hu K hp, hr ψ (dom_test h t hs hφ), hp.integral lch_diff (lch_inj hu) (lch_maps hu)]
  have hint : ∀ {f : ℂ → ℝ}, ContinuousOn f (tsupport (φ : ℂ → ℝ)) → Integrable fun z => f z * φ z := fun {f} hf => by
    have hon : IntegrableOn (fun z => f z * φ z) (tsupport (φ : ℂ → ℝ)) :=
      (hf.mul φ.continuous.continuousOn).integrableOn_compact φ.hasCompactSupport
    exact (integrableOn_iff_integrable_of_support_subset fun z hz => by
      by_contra h0
      exact hz (by show f z * φ z = 0; rw [image_eq_zero_of_notMem_tsupport h0, mul_zero])).1 hon
  have hc : ContinuousOn (fun z => v (lch u z)) (tsupport (φ : ℂ → ℝ)) := fun z hz =>
    ((HarmonicAt.analyticAt (hv _ (hmem z (hφ hz)))).continuousAt.comp (f := lch u)
      (hd z (hφ hz)).continuousAt).continuousWithinAt
  rw [← integral_add (hint hc) (hint ((trn_cont K).mono φ.tsupport_subset))]
  exact integral_congr_ae (ae_of_all _ fun z => by ring)

/-- A known factor leaves the conditional character. -/
theorem cond_pull {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : G ≤ mΩ) {F Y : Ω → ℝ} {g : Ω → ℂ} (hF : Measurable[G] F) (hY : Measurable Y)
    (h : P[fun ω => cis (Y ω) | G] =ᵐ[P] g) : P[fun ω => cis (F ω) * cis (Y ω) | G] =ᵐ[P] fun ω => cis (F ω) * g ω := by
  have hf : Measurable[G] fun ω => cis (F ω) := measurable_cis'.comp hF
  have hi : Integrable (fun ω => cis (F ω) * cis (Y ω)) P :=
    (integrable_cisf hY).bdd_mul (hf.mono hG le_rfl).aestronglyMeasurable (ae_of_all _ fun _ => (norm_cis1 _).le)
  have h2 := condExp_bilin_of_aestronglyMeasurable_left (m := G) (μ := P) (.mul ℝ ℂ)
    hf.stronglyMeasurable.aestronglyMeasurable hi (integrable_cisf hY)
  filter_upwards [h2, h] with ω h2 h3
  refine Eq.trans h2 ?_
  show cis (F ω) * P[fun ω => cis (Y ω) | G] ω = _
  rw [h3]

/-- The shift law from a local split. -/
theorem shift_of_green {Ω : Type} {F G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (h1 : F ≤ G) (h2 : G ≤ mΩ) {X M : Ω → DiskField} (hX : Measurable X) {A : Ω → Set ℂ}
    (hO : ∀ ω, IsOpen (A ω)) (hAD : ∀ ω, A ω ⊆ D) (h3 : ∀ᵐ ω ∂P, HarmonicDist (M ω) (A ω))
    (h4 : ∀ φ : DiskTest, P[fun ω => cis (X ω φ) | G] =ᵐ[P] fun ω => charGaussian (M ω φ) (greenCov (A ω) φ φ)) :
    ShiftLaw P F X A := by
  intro φ ψ E hE hs
  have hE' : MeasurableSet[G] E := h1 _ hE
  have hi : ∀ φ : DiskTest, Integrable (fun ω => cis (X ω φ)) P := fun φ =>
    integrable_cisf ((N25_2.measurable_eval φ).comp hX)
  rw [← setIntegral_condExp h2 (hi _) hE', ← setIntegral_condExp h2 (hi _) hE', ← integral_const_mul]
  refine setIntegral_congr_ae (h2 _ hE') ?_
  filter_upwards [h4 (φ + dirTest ψ), h4 φ, h3, hs] with ω e1 e2 e3 e4 hx
  have hsub : tsupport ψ ⊆ A ω := e4 hx
  have hAD : (⟨_, hO ω⟩ : Window) ≤ dWin := fun z hz => by
    show z ∈ points dWin
    rw [points_dWin]; exact hAD ω hz
  have h5 := cov_quad hAD hsub φ
  change greenCov (A ω) _ _ = greenCov (A ω) _ _ + _ + _ at h5
  rw [e1, e2, h5, map_add, harmonic_dir (hO ω) e3 hsub, add_zero]
  unfold charGaussian lc
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast; ring

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {G : Filtration ℝ≥0 mΩ} {a : Ω → Stage} {b : Ω → ℝ≥0 → ℝ} {τ : Ω → ℝ} {h : Ω → HField}

/-- **The shift law in the disk.** -/
theorem Rig.shift_disk (R : Rig K w u P G a b τ h) (t : ℝ≥0) :
    ShiftLaw P (R.Fil t) (fun ω => diskTargetField K u (h ω)) fun ω => (rad (a ω).toDrive w u).dom t := by
  have := R.prob
  have hu : u ∈ H := R.imu
  obtain ⟨h₁, hm, hh, hc⟩ := R.loc (sg a u t) (R.sg_stop t)
  have hle : (R.sg_stop t).measurableSpace ⊔ observed h₁ ≤ mΩ := sup_le (R.Fil.le t) hm.comap_le
  have hmG : Measurable[(R.sg_stop t).measurableSpace ⊔ observed h₁] h₁ :=
    (Measurable.of_comap_le (m₁ := observed h₁) le_rfl).mono le_sup_right le_rfl
  refine shift_of_green (G := (R.sg_stop t).measurableSpace ⊔ observed h₁) (M := fun ω => diskTargetField K u (h₁ ω))
    (le_sup_left (a := (R.sg_stop t).measurableSpace)) hle ((measurable_diskTargetField K hu).comp R.meas) (fun ω => ?_)
    (fun ω z hz => Blow.dom_sub t hz) ?_ fun φ => ?_
  · exact RadGen.isOpen_radialDomain ((R.blow ω).rW_cont.comp continuous_real_toNNReal).continuousOn
  · filter_upwards [hh] with ω h1
    rw [R.sg_coe] at h1
    exact dtf_harm (R.blow ω) t h1
  · obtain ⟨ψ, hp, hs⟩ := push_ex hu φ
    set c := ∫ z, -chi K * trn z * φ z with hcd
    have hY : Measurable fun ω => (h ω - h₁ ω) ψ :=
      ((N25_2.measurable_eval ψ).comp R.meas).sub ((N25_2.measurable_eval ψ).comp hm)
    have e : (fun ω => cis (diskTargetField K u (h ω) φ)) = fun ω => cis (h₁ ω ψ + c) * cis ((h ω - h₁ ω) ψ) := by
      funext ω
      rw [dtf_apply hu K hp, ← cis_add']
      congr 1
      show _ = _ + (h ω ψ - h₁ ω ψ)
      ring
    have e3 : (fun ω => cis ((h ω - h₁ ω) ψ)) = fun ω => Complex.exp (Complex.I * ((h ω - h₁ ω) ψ : ℂ)) := by
      funext ω; unfold cis; rw [mul_comm]
    have h1 := hc ψ
    rw [← e3] at h1
    have h2 := cond_pull (F := fun ω => h₁ ω ψ + c) hle (((N25_2.measurable_eval ψ).comp hmG).add_const c) hY h1
    show P[fun ω => cis (diskTargetField K u (h ω) φ) | _] =ᵐ[P] _
    rw [e]
    filter_upwards [h2] with ω h2
    refine Eq.trans h2 ?_
    show cis (h₁ ω ψ + c) * _ = _
    rw [R.sg_coe, show QuantumZipper.zeroGFFTestCov _ ψ ψ = _ from green_hull (R.blow ω) t hp hp, dtf_apply hu K hp]
    unfold charGaussian cis
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    show _ = Complex.exp (_ - ((greenCov (radialDomain (rW (a ω).realDriver u) t) φ φ : ℝ) : ℂ) / 2)
    congr 1
    push_cast; ring

end IGBlueprint.Lib.N33_1Fin
