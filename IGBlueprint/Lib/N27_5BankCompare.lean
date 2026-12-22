import IGBlueprint.Lib.N27_5BankDefs
import IGBlueprint.Lib.N26_6Base

/-! 27.5 banks: two samples with one chart and equal reads have the same
boundary constants. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem halfDisk_convex : Convex ℝ (halfDisk 1) := by
  unfold halfDisk
  refine Convex.inter ?_ (convex_ball _ _)
  exact convex_halfSpace_gt Complex.imLm.isLinear 0

theorem isOpen_halfDisk : IsOpen (halfDisk 1) := by
  unfold halfDisk
  exact (isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball

theorem flat_subset_closure : flat ⊆ closure (halfDisk 1) := by
  rintro _ ⟨x, hx, rfl⟩
  have h : Tendsto (fun e : ℝ => (x : ℂ) + (e : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have hc : Continuous fun e : ℝ => (x : ℂ) + (e : ℂ) * Complex.I := by fun_prop
    have := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h ?_
  have hopen : ∀ᶠ e : ℝ in 𝓝[>] 0, (x : ℂ) + (e : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) 1 := by
    refine h.eventually (Metric.isOpen_ball.mem_nhds ?_)
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.2 hx
  filter_upwards [hopen, self_mem_nhdsWithin] with e he hpos
  refine ⟨?_, he⟩
  show 0 < ((x : ℂ) + (e : ℂ) * Complex.I).im
  simpa using hpos

theorem chordDomain_preconnected : IsPreconnected chordDomain := by
  have h : IsPreconnected (halfDisk 1 ×ˢ halfDisk 1) :=
    (halfDisk_convex.prod halfDisk_convex).isPreconnected
  refine h.subset_closure ?_ ?_
  · rintro ⟨z, w⟩ ⟨hz, hw⟩
    exact ⟨Or.inl hz, Or.inl hw, fun _ => hz⟩
  · rintro ⟨z, w⟩ ⟨hz, hw, -⟩
    rw [closure_prod_eq]
    exact ⟨hz.elim (fun h => subset_closure h) (fun h => flat_subset_closure h),
      hw.elim (fun h => subset_closure h) (fun h => flat_subset_closure h)⟩

/-- Two lifts of one chord angle differ by one integer number of turns. -/
theorem chordLift_sub {f : ℂ → ℂ} {Λ Λ' : ℂ → ℂ → ℝ} (h : ChordLift f Λ)
    (h' : ChordLift f Λ') :
    ∃ N : ℤ, ∀ p ∈ chordDomain, Λ p.1 p.2 - Λ' p.1 p.2 = N * (2 * π) := by
  set g : ℂ × ℂ → ℝ := fun p => (Λ p.1 p.2 - Λ' p.1 p.2) / (2 * π) with hg
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have hint : ∀ p ∈ chordDomain, ∃ n : ℤ, g p = n := by
    intro p hp
    obtain ⟨h0, h1⟩ := h.2 p hp
    obtain ⟨-, h2⟩ := h'.2 p hp
    have hn : (‖chord f p‖ : ℂ) ≠ 0 := by
      simpa using h0
    have hc : cis (Λ p.1 p.2) = cis (Λ' p.1 p.2) := mul_left_cancel₀ hn (h1.symm.trans h2)
    unfold cis at hc
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hc
    refine ⟨n, ?_⟩
    have hi := congrArg Complex.im hn
    simp at hi
    simp only [hg]
    rw [div_eq_iff hπ]
    linarith
  have hcont : ContinuousOn g chordDomain := (h.1.sub h'.1).div_const _
  have hconst : ∀ p ∈ chordDomain, ∀ p' ∈ chordDomain, g p = g p' := by
    intro p hp p' hp'
    by_contra hne
    obtain ⟨n, hn⟩ := hint p hp
    obtain ⟨n', hn'⟩ := hint p' hp'
    have key : ∀ (a b : ℂ × ℂ), a ∈ chordDomain → b ∈ chordDomain → ∀ k l : ℤ,
        g a = k → g b = l → k < l → False := by
      intro a b ha hb k l hk hl hkl
      have hm : ((k : ℝ) + 1/2) ∈ Icc (g a) (g b) := by
        rw [hk, hl]
        have : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
        exact ⟨by linarith, by linarith⟩
      obtain ⟨c, hc, hce⟩ := chordDomain_preconnected.intermediate_value ha hb hcont hm
      obtain ⟨j, hj⟩ := hint c hc
      rw [hj] at hce
      have h1 : ((2 * j : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      have h2 : 2 * j = 2 * k + 1 := by exact_mod_cast h1
      omega
    rcases lt_trichotomy n n' with hlt | heq | hlt
    · exact key p p' hp hp' n n' hn hn' hlt
    · exact hne (by rw [hn, hn', heq])
    · exact key p' p hp' hp n' n hn' hn hlt
  have h0 : ((Complex.I / 2 : ℂ), (Complex.I / 2 : ℂ)) ∈ chordDomain := by
    have : (Complex.I / 2 : ℂ) ∈ halfDisk 1 := by
      refine ⟨?_, ?_⟩
      · show 0 < (Complex.I / 2 : ℂ).im
        norm_num
      · rw [mem_ball_zero_iff]
        norm_num
    exact ⟨Or.inl this, Or.inl this, fun _ => this⟩
  obtain ⟨N, hN⟩ := hint _ h0
  refine ⟨N, fun p hp => ?_⟩
  have := (hconst p hp _ h0).trans hN
  simp only [hg] at this
  rwa [div_eq_iff hπ] at this

theorem testFn_continuous {ψ : ℝ → ℝ} (hψ : smoothReal ψ) (n : ℕ) : Continuous (testFn ψ n) := by
  have hb := (N26_6.bumpIn_spec).1.continuous
  have hp := hψ.continuous
  unfold testFn
  fun_prop

theorem testFn_eventually {ψ : ℝ → ℝ} (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ioo (-1) 1) :
    ∀ᶠ n in atTop, ∃ K ⊆ halfDisk 1, IsCompact K ∧ ∀ z, z ∉ K → testFn ψ n z = 0 := by
  have hb := N26_6.bumpIn_spec
  obtain ⟨r, hr1, hr⟩ : ∃ r < (1 : ℝ), tsupport ψ ⊆ Metric.ball 0 r := by
    have : tsupport ψ ⊆ Metric.ball (0 : ℝ) 1 := fun x hx => by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact abs_lt.2 (hs hx)
    obtain ⟨r, hr, h⟩ := exists_lt_subset_ball (isClosed_tsupport ψ) this
    exact ⟨r, hr, h⟩
  have h0 : Tendsto (fun n : ℕ => r ^ 2 + ((1/2 : ℝ) ^ n) ^ 2) atTop (𝓝 (r ^ 2 + 0 ^ 2)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).pow 2).const_add _
  by_cases hr0 : 0 ≤ r
  swap
  · refine Eventually.of_forall fun n => ⟨∅, empty_subset _, isCompact_empty, fun z _ => ?_⟩
    have : ψ z.re = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h => ?_
      have := mem_ball_zero_iff.1 (hr h)
      exact hr0 ((norm_nonneg _).trans this.le)
    simp [testFn, this]
  have hlt : r ^ 2 + 0 ^ 2 < 1 := by nlinarith
  filter_upwards [h0.eventually_lt_const hlt] with n hn
  set d : ℝ := (2 : ℝ) ^ n with hd
  have hd0 : 0 < d := by positivity
  have hhalf : (1/2 : ℝ) ^ n = 1 / d := by rw [hd, div_pow, one_pow]
  set K : Set ℂ := {z | z.re ∈ Icc (-r) r ∧ z.im ∈ Icc (1 / (2 * d)) (1 / d)} with hK
  refine ⟨K, ?_, ?_, ?_⟩
  · intro z hz
    have hi : 0 < z.im := lt_of_lt_of_le (by positivity) hz.2.1
    refine ⟨hi, ?_⟩
    rw [mem_ball_zero_iff]
    have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have h1 : z.re ^ 2 ≤ r ^ 2 := by nlinarith [hz.1.1, hz.1.2]
    have h2 : z.im ^ 2 ≤ (1 / d) ^ 2 := by
      exact pow_le_pow_left₀ hi.le hz.2.2 2
    rw [hhalf] at hn
    nlinarith [norm_nonneg z]
  · have : K = Complex.equivRealProdCLM.symm '' (Icc (-r) r ×ˢ Icc (1 / (2 * d)) (1 / d)) := by
      ext z
      constructor
      · intro hz
        exact ⟨(z.re, z.im), ⟨hz.1, hz.2⟩, by
          apply Complex.equivRealProdCLM.injective
          simp⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        exact ⟨ha, hb⟩
    rw [this]
    exact (isCompact_Icc.prod isCompact_Icc).image (Complex.equivRealProdCLM.symm).continuous
  · intro z hz
    by_contra h
    unfold testFn at h
    have h1 : ψ z.re ≠ 0 := fun e => h (by rw [e]; ring)
    have h2 : bumpIn (Ioo (1/2) 1) (d * z.im) ≠ 0 := fun e => h (by rw [← hd, e]; ring)
    have m1 := mem_ball_zero_iff.1 (hr (subset_tsupport ψ h1))
    have m2 := hb.2.2.1 (subset_tsupport _ h2)
    rw [Real.norm_eq_abs] at m1
    refine hz ⟨⟨(abs_le.1 m1.le).1, (abs_le.1 m1.le).2⟩, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [m2.1]
    · rw [le_div_iff₀ hd0]
      nlinarith [m2.2]

theorem integral_testFn (ψ : ℝ → ℝ) (n : ℕ) : ∫ z, testFn ψ n z = ∫ x, ψ x := by
  have hb := N26_6.bumpIn_spec
  have h := Complex.volume_preserving_equiv_real_prod.symm
  rw [← h.integral_comp Complex.measurableEquivRealProd.symm.measurableEmbedding (testFn ψ n)]
  have e : (fun p : ℝ × ℝ => testFn ψ n (Complex.measurableEquivRealProd.symm p)) =
      fun p => ψ p.1 * ((2 : ℝ) ^ n * bumpIn (Ioo (1/2) 1) ((2 : ℝ) ^ n * p.2)) := by
    funext p
    simp [testFn, Complex.measurableEquivRealProd_symm_apply, mul_assoc]
  rw [e, Measure.volume_eq_prod,
    integral_prod_mul (f := ψ) (g := fun y => (2 : ℝ) ^ n * bumpIn (Ioo (1/2) 1) ((2 : ℝ) ^ n * y))]
  rw [integral_const_mul, Measure.integral_comp_mul_left, hb.2.2.2.2]
  have : (0 : ℝ) < 2 ^ n := by positivity
  rw [abs_of_pos (inv_pos.2 this), smul_eq_mul, mul_one, mul_inv_cancel₀ this.ne', mul_one]

theorem compare_banks {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (O : Window)
    (a : View X) (b : View Y) (k : ℝ) (x : X) (y : Y) (f : ℂ → ℂ) (m n : ℤ)
    (dir dir' : Bool) (τ τ' : ℝ → ℝ)
    (hread : a.read O x = b.read O y)
    (hx : BankData a O k x m dir τ f) (hy : BankData b O k y n dir' τ' f) :
    ∀ z ∈ Ioo (-1 : ℝ) 1, ∀ z' ∈ Ioo (-1 : ℝ) 1, z < z' →
      chi k * argSel (a.line x m) dir τ z z' + bankConst k (a.line x m) dir =
        chi k * argSel (b.line y n) dir' τ' z z' + bankConst k (b.line y n) dir' := by
  obtain ⟨Λ, hΛ, hb1, ht⟩ := hx
  obtain ⟨Λ', hΛ', hb2, ht'⟩ := hy
  obtain ⟨N, hN⟩ := chordLift_sub hΛ hΛ'
  set c := bankConst k (a.line x m) dir with hc
  set c' := bankConst k (b.line y n) dir' with hc'
  have hbump := N26_6.bumpIn_spec
  set ψ : ℝ → ℝ := bumpIn (Ioo (1/2) 1) with hψ
  have hsub : tsupport ψ ⊆ Ioo (-1) 1 :=
    hbump.2.2.1.trans (Ioo_subset_Ioo (by norm_num) le_rfl)
  have h1 := ht ψ hbump.1 hbump.2.1 hsub
  have h2 := ht' ψ hbump.1 hbump.2.1 hsub
  rw [← hread] at h2
  have h3 := h2.sub h1
  have hev : ∀ᶠ n' in atTop,
      (pullAdd (hCap 1) f (fun _ => 0) (a.read O x) (bankTest (hCap 1) ψ n')
          - ∫ z, (chi k * Λ' z z + c') * testFn ψ n' z)
        - (pullAdd (hCap 1) f (fun _ => 0) (a.read O x) (bankTest (hCap 1) ψ n')
          - ∫ z, (chi k * Λ z z + c) * testFn ψ n' z)
        = chi k * (N * (2 * π)) + c - c' := by
    filter_upwards [testFn_eventually hbump.2.1 hsub] with n' hn'
    obtain ⟨K, hKs, hK, hz⟩ := hn'
    have hint : ∀ (L : ℂ → ℂ → ℝ) (e : ℝ), ChordLift f L →
        Integrable (fun z => (chi k * L z z + e) * testFn ψ n' z) := by
      intro L e hL
      have hd : ContinuousOn (fun z : ℂ => L z z) (halfDisk 1) := by
        refine hL.1.comp (continuousOn_id.prodMk continuousOn_id) fun z hz => ?_
        exact ⟨Or.inl hz, Or.inl hz, fun _ => hz⟩
      have hcont : ContinuousOn (fun z => (chi k * L z z + e) * testFn ψ n' z) K :=
        (((hd.const_smul (chi k)).add continuousOn_const).mono hKs).mul
          (testFn_continuous hbump.1 n').continuousOn
      refine (integrableOn_iff_integrable_of_support_subset fun z hzz => ?_).1
        (hcont.integrableOn_compact hK)
      by_contra hmem
      exact hzz (by simp [hz z hmem])
    have hsum : (∫ z, (chi k * Λ z z + c) * testFn ψ n' z)
        - (∫ z, (chi k * Λ' z z + c') * testFn ψ n' z)
        = chi k * (N * (2 * π)) + c - c' := by
      rw [← integral_sub (hint Λ c hΛ) (hint Λ' c' hΛ')]
      have e : (fun z => (chi k * Λ z z + c) * testFn ψ n' z
          - (chi k * Λ' z z + c') * testFn ψ n' z)
          = fun z => (chi k * (N * (2 * π)) + c - c') * testFn ψ n' z := by
        funext z
        by_cases hm : z ∈ K
        · have hzd := hKs hm
          have := hN (z, z) ⟨Or.inl hzd, Or.inl hzd, fun _ => hzd⟩
          simp only at this
          rw [← this]
          ring
        · simp [hz z hm]
      rw [e, integral_const_mul, integral_testFn, hψ, hbump.2.2.2.2, mul_one]
    linear_combination hsum
  have h0 : chi k * (N * (2 * π)) + c - c' = 0 := by
    have := h3.congr' hev
    rw [sub_zero] at this
    exact (tendsto_nhds_unique this tendsto_const_nhds).symm
  intro z hz z' hz' hzz
  have hmem : ((z : ℂ), (z' : ℂ)) ∈ chordDomain := by
    refine ⟨Or.inr ⟨z, hz, rfl⟩, Or.inr ⟨z', hz', rfl⟩, fun e => ?_⟩
    exact absurd (Complex.ofReal_injective e) hzz.ne
  have hd := hN _ hmem
  simp only at hd
  rw [← hb1 z hz z' hz' hzz, ← hb2 z hz z' hz' hzz]
  linear_combination h0 + chi k * hd

end IGBlueprint.Lib.N27_5
