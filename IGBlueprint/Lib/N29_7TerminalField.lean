import IGBlueprint.Lib.N29_7TerminalMean

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric TopologicalSpace
open scoped ENNReal Real Classical NNReal

/-! Node 29.7, terminal field: a.s. local uniform convergence of the
harmonic means of the conditional fields. -/
namespace IGBlueprint.Lib.N29_7.Mean
open IGBlueprint IGBlueprint.Lib InteractingSLE.GFF LQGMetric

/-- The radial bump of radius `r` around `z`, as a plane test. -/
def planeBump {r : ℝ} (hr : 0 < r) (z : ℂ) : PlaneTest :=
  InteractingSLE.GFF.bumpTest (D := ⊤) z hr (subset_univ _)

theorem planeBump_coe {r : ℝ} (hr : 0 < r) (z : ℂ) : ⇑(planeBump hr z) = bumpFun z r := rfl

theorem continuous_planeBump {r : ℝ} (hr : 0 < r) : Continuous (planeBump hr) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let S := closedBall x₀ 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K : Compacts ℂ := ⟨closedBall 0 (‖x₀‖ + r + 2), isCompact_closedBall _ _⟩
  let g : PlaneTest := planeBump hr 0
  have hshift (x y : ℂ) : bumpFun x r y = g (y + -x) := by
    change bumpFun x r y = bumpFun 0 r (y + -x)
    unfold bumpFun
    rw [sub_zero, sub_eq_add_neg]
  have hs : ∀ x : S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y => g (y + -(x : ℂ)) :=
    fun x => g.contDiff.comp (contDiff_id.add contDiff_const)
  have hK : ∀ x : S, ∀ y ∉ (K : Set ℂ), g (y + -(x : ℂ)) = 0 := by
    intro x y hy
    rw [← hshift]
    apply bumpFun_eq_zero hr
    have hx : ‖(x : ℂ) - x₀‖ ≤ 1 := by rw [← dist_eq_norm]; exact mem_closedBall.1 x.2
    have hy' : ‖x₀‖ + r + 2 < ‖y‖ := by simpa [K] using hy
    have hx' : ‖(x : ℂ)‖ ≤ ‖x₀‖ + 1 := by
      have := norm_le_norm_add_norm_sub' (x : ℂ) x₀
      linarith
    rw [dist_eq_norm]
    have := norm_sub_norm_le y (x : ℂ)
    linarith
  have hD : ∀ i : ℕ, Continuous fun p : S × ℂ =>
      iteratedFDeriv ℝ i (fun y => g (y + -(p.1 : ℂ))) p.2 := by
    intro i
    simp_rw [iteratedFDeriv_comp_add_right]
    exact (g.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_snd.add (continuous_subtype_val.comp continuous_fst).neg)
  have hc := continuous_testFamK K (fun (x : S) y => g (y + -(x : ℂ))) hs hK hD
  have e : (fun x : S => planeBump hr x) = ofSuppC K ∘ testFamK K _ hs hK := by
    funext x
    ext y
    exact hshift x y
  have h2 : Continuous fun x : S => planeBump hr x := by
    rw [e]; exact (ofSuppC K).continuous.comp hc
  exact (continuousOn_iff_continuous_domRestrict.2 h2).continuousAt
    (closedBall_mem_nhds _ one_pos)

theorem measurable_field_apply (φ : PlaneTest) : Measurable fun h : PlaneField => h φ :=
  measurable_distOn_apply φ

/-- **The terminal harmonic limit on one disc.** -/
theorem field_limit {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Filtration ℕ mΩ) (H : Ω → PlaneField) (hH : Measurable H)
    (M : ℕ → Ω → PlaneField) (hM : ∀ n, Measurable[F n] (M n))
    (v : ℕ → PlaneTest → Ω → ℝ) (hv : ∀ n φ x, 0 ≤ v n φ x)
    (h : ∀ n (φ : PlaneTest) (c : ℝ), condExp (F n) P (fun x => cis (c * H x φ))
      =ᵐ[P] fun x => charGaussian (c * M n x φ) (c ^ 2 * v n φ x))
    (w : ℂ) {r : ℝ} (hr : 0 < r) (S0 : Set Ω) (hS0 : MeasurableSet[F 0] S0)
    (Φ : PlaneTest) (C0 : ℝ) (hC0 : 0 ≤ C0)
    (hdom : ∀ᵐ x ∂P, x ∈ S0 → ∀ z ∈ closedBall w (3 * r), v 0 (planeBump hr z) x ≤ C0 * v 0 Φ x)
    (g : ℕ → Ω → ℂ → ℝ) :
    ∀ᵐ x ∂P, x ∈ S0 → (∀ n, InnerProductSpace.HarmonicOnNhd (g n x) (ball w (4 * r))) →
      (∀ n, ∀ z ∈ closedBall w (3 * r), M n x (planeBump hr z) = g n x z * (r ^ 2 * bumpMass)) →
      ∃ f, TendstoUniformlyOn (fun n => g n x) f atTop (closedBall w r) ∧
        InnerProductSpace.HarmonicOnNhd f (ball w r) := by
  set ρ := planeBump hr with hρ
  set K := closedBall w (3 * r) with hK
  set ν := volume.restrict K with hν
  have : IsFiniteMeasure ν := ⟨by
    rw [hν, Measure.restrict_apply_univ]
    exact (isCompact_closedBall _ _).measure_lt_top⟩
  have hle (n : ℕ) : F n ≤ mΩ := F.le n
  have hM0 (n : ℕ) : Measurable[F n] (M 0) := (hM 0).mono (F.mono (Nat.zero_le n)) le_rfl
  set Y : Ω → ℂ → ℝ := fun x z => H x (ρ z) - M 0 x (ρ z) with hY
  set d : ℕ → Ω → ℂ → ℝ := fun n x z => M n x (ρ z) - M 0 x (ρ z) with hd
  -- joint measurability of a field evaluated at a moving bump
  have hjoint (m : MeasurableSpace Ω) (X : Ω → PlaneField) (hX : Measurable[m] X) :
      @Measurable (Ω × ℂ) ℝ (@Prod.instMeasurableSpace Ω ℂ m _) _ (fun p => X p.1 (ρ p.2)) := by
    letI : MeasurableSpace Ω := m
    have h1 : Measurable (Function.uncurry fun (z : ℂ) (x : Ω) => X x (ρ z)) :=
      (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (u := fun (z : ℂ) (x : Ω) => X x (ρ z))
        (fun x => (X x).continuous.comp (continuous_planeBump hr))
        (fun z => ((measurable_field_apply (ρ z)).comp hX).stronglyMeasurable)).measurable
    exact h1.comp measurable_swap
  have hYm : Measurable (Function.uncurry Y) := (hjoint mΩ H hH).sub
    (hjoint mΩ (M 0) ((hM 0).mono (hle 0) le_rfl))
  have hdm (n : ℕ) : @Measurable (Ω × ℂ) ℝ (@Prod.instMeasurableSpace Ω ℂ (F n) _) _
      (Function.uncurry (d n)) := by
    letI : MeasurableSpace Ω := F n
    exact (hjoint (F n) (M n) (hM n)).sub (hjoint (F n) (M 0) (hM0 n))
  have hid (n : ℕ) (z : ℂ) (c : ℝ) : condExp (F n) P (fun x => cis (c * Y x z))
      =ᵐ[P] fun x => charGaussian (c * d n x z) (c ^ 2 * v n (ρ z) x) := by
    set q : Ω → ℂ := fun x => Complex.exp (-((c * M 0 x (ρ z) : ℝ) : ℂ) * Complex.I) with hq
    have hqm : Measurable[F n] q :=
      Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
        (((measurable_field_apply (ρ z)).comp (hM0 n)).const_mul c)).neg.mul_const Complex.I)
    have hsplit : (fun x => cis (c * Y x z))
        = fun x => ContinuousLinearMap.mul ℝ ℂ (cis (c * H x (ρ z))) (q x) := by
      funext x
      rw [ContinuousLinearMap.mul_apply']
      simp only [cis, hq, hY]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hfm : Measurable fun x => cis (c * H x (ρ z)) :=
      Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
        (((measurable_field_apply (ρ z)).comp hH).const_mul c)).mul_const Complex.I)
    have hfi : Integrable (fun x => cis (c * H x (ρ z))) P := by
      refine Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
      unfold cis
      rw [Complex.norm_exp_ofReal_mul_I]
    have hfgi : Integrable
        (fun x => ContinuousLinearMap.mul ℝ ℂ (cis (c * H x (ρ z))) (q x)) P := by
      rw [← hsplit]
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x => ?_)
      · exact (Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
          ((hYm.comp (measurable_id.prodMk measurable_const)).const_mul c)).mul_const
            Complex.I)).aestronglyMeasurable
      · unfold cis
        rw [Complex.norm_exp_ofReal_mul_I]
    have hpull := condExp_bilin_of_stronglyMeasurable_right (μ := P) (m := F n)
      (ContinuousLinearMap.mul ℝ ℂ) (f := fun x => cis (c * H x (ρ z))) (g := q)
      hqm.stronglyMeasurable hfgi hfi
    rw [hsplit]
    filter_upwards [hpull, h n (ρ z) c] with x hx hx'
    rw [hx, ContinuousLinearMap.mul_apply', hx']
    simp only [charGaussian, hq, hd]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  -- the variance at time zero is bounded on events of the past
  set V : Ω → ℝ := fun x => -2 * Real.log ‖condExp (F 0) P (fun x => cis (H x Φ)) x‖ with hVdef
  have hVm : Measurable[F 0] V :=
    (Real.measurable_log.comp stronglyMeasurable_condExp.norm.measurable).const_mul _
  have hVv : V =ᵐ[P] v 0 Φ := by
    filter_upwards [h 0 Φ 1] with x hx
    simp only [one_mul, one_pow] at hx
    simp only [hVdef, hx, norm_charGaussian, Real.log_exp]
    ring
  have hcut (L : ℕ) : ∀ᵐ x ∂P, x ∈ S0 ∩ {x | V x ≤ L} →
      (∃ C : ℝ, ∀ n, ∫⁻ z, ENNReal.ofReal (d n x z ^ 2) ∂ν ≤ ENNReal.ofReal C) ∧
      ∀ᵐ z ∂ν, ∃ l, Tendsto (fun n => d n x z) atTop (𝓝 l) := by
    refine cut_bound F ν Y d (fun n z x => v n (ρ z) x) hYm hdm (fun n z x => hv _ _ _) hid
      (fun z x => sub_self _) (hS0.inter (measurableSet_le hVm measurable_const))
      (L := C0 * L) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (isClosed_closedBall (x := w) (ε := 3 * r)).measurableSet]
      with z hz
    filter_upwards [hdom, hVv] with x hx hx' hxA
    refine (hx hxA.1 z hz).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [← hx']
    exact hxA.2
  filter_upwards [ae_all_iff.2 hcut] with x hx hxS hg hrep
  obtain ⟨L, hL⟩ := exists_nat_ge (V x)
  obtain ⟨⟨C, hC⟩, hl⟩ := hx L ⟨hxS, hL⟩
  set m := r ^ 2 * bumpMass with hm
  have hm0 : 0 < m := mul_pos (pow_pos hr 2) bumpMass_pos
  have hrel (n : ℕ) (z : ℂ) (hz : z ∈ K) : g n x z - g 0 x z = d n x z / m := by
    simp only [hd]
    rw [hrep n z hz, hrep 0 z hz, ← sub_mul, mul_div_cancel_right₀ _ hm0.ne']
  have hKb : K ⊆ ball w (4 * r) := closedBall_subset_ball (by linarith)
  obtain ⟨f, hf, hfh⟩ := harmonic_uniform_limit w hr (fun n z => g n x z - g 0 x z)
    (fun n z hz => (hg n z hz).sub (hg 0 z hz)) (C := C / m ^ 2) (fun n => by
      have e : ∫⁻ z in K, ENNReal.ofReal ((g n x z - g 0 x z) ^ 2)
          = ∫⁻ z in K, ENNReal.ofReal (d n x z ^ 2) * ENNReal.ofReal (m ^ 2)⁻¹ := by
        refine setLIntegral_congr_fun isClosed_closedBall.measurableSet fun z hz => ?_
        rw [hrel n z hz, div_pow, div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _)]
      rw [e, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, div_eq_mul_inv,
        ENNReal.ofReal_mul' (inv_nonneg.2 (sq_nonneg _))]
      exact mul_le_mul' (hC n) le_rfl) (by
      filter_upwards [hl, ae_restrict_mem (μ := volume) (isClosed_closedBall (x := w) (ε := 3 * r)).measurableSet]
        with z hz hzK
      obtain ⟨l, hz⟩ := hz
      exact ⟨l / m, (hz.div_const m).congr fun n => (hrel n z hzK).symm⟩)
  have hsub : closedBall w r ⊆ ball w (4 * r) := closedBall_subset_ball (by linarith)
  refine ⟨fun z => f z + g 0 x z, ?_, fun z hz => (hfh z hz).add
    (hg 0 z (ball_subset_ball (by linarith) hz))⟩
  rw [Metric.tendstoUniformlyOn_iff] at hf ⊢
  intro ε hε
  filter_upwards [hf ε hε] with n hn z hz
  have h1 := hn z hz
  rw [Real.dist_eq] at h1 ⊢
  have e : f z + g 0 x z - g n x z = f z - (g n x z - g 0 x z) := by ring
  rwa [e]

end IGBlueprint.Lib.N29_7.Mean
