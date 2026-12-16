import IGBlueprint.Fields
import IGBlueprint.Geometry
import InteractingSLE.Spec.Sobolev.Thin

/-!
# Node 4.7: restriction off a thin slit is injective on `H^{-s}` fields

The printed argument (IG.tex 1566-1576): on a compact piece of dimension `< 2 - 2s`, cutoffs of
vanishing `H^s` norm equal to one near the piece exist, so an `H^{-s}` distribution supported on
the piece annihilates every test. Leo's `InteractingSLE.Sobolev` provides the cutoffs
(`exists_small_cutoff`) and the multiplication bound (`sobolevSq_mul_le`) for the Fourier norm
`sobolevSq` with Mathlib's normalization; `sobIG_le` compares it with the package's norm
(frequency `ξ` without the factor `2π`).

* `eq_zero_of_dimH_lt`: an `H^{-s}` field (package form `NegSob`) vanishing off a relatively closed
  set of dimension `< 2 - 2s` is zero.
* `eq_of_restrict_eq`: two such fields with equal restrictions off such a set are equal.
-/

noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal ContDiff Real

namespace IGBlueprint.Lib.N4_7

open IGBlueprint InteractingSLE.Sobolev LQGMetric FourierTransform

/-- The squared Sobolev norm of `S04Path.sobolevSq`, written out. -/
def sobIG (s : ℝ) (φ : ℂ → ℝ) : ℝ :=
  ∫ ξ : ℂ, (1 + ‖ξ‖^2)^s * ‖∫ z : ℂ, (φ z : ℂ) * cis (-(ξ.re*z.re + ξ.im*z.im))‖^2

/-- The local `H^{-s}` condition of `S04Path.NegSobolev`, written out. -/
def NegSob {U : Window} (s : ℝ) (h : Fld U) : Prop :=
  ∀ K ⊆ points U, IsCompact K → ∃ C : ℝ, 0 < C ∧ ∀ φ : Test U, tsupport φ ⊆ K →
    (h φ)^2 ≤ C * sobIG s φ

/-! ### Normalization of the Fourier transform -/

theorem inner_eq_fourier (ψ : ℂ → ℝ) (ξ : ℂ) :
    ∫ z : ℂ, (ψ z : ℂ) * cis (-(ξ.re * z.re + ξ.im * z.im)) =
      𝓕 (cplx ψ) ((2 * π)⁻¹ • ξ) := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hπ : (2 * π) * (2 * π)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have e : -2 * π * inner ℝ z ((2 * π)⁻¹ • ξ) = -(ξ.re * z.re + ξ.im * z.im) := by
    rw [real_inner_smul_right, Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linear_combination (-(ξ.re * z.re + ξ.im * z.im)) * hπ
  simp only [e, cis, cplx, smul_eq_mul]
  ring

theorem sobIG_le {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {s : ℝ}
    (hs : 0 ≤ s) :
    ENNReal.ofReal (sobIG s ψ) ≤
      ENNReal.ofReal ((2 * π) ^ 2 * (4 * π ^ 2) ^ s) * sobolevSq s ψ := by
  have hc := continuous_fourier_cplx hψ hψc
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have e1 : sobIG s ψ = ∫ ξ : ℂ, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (cplx ψ) ((2 * π)⁻¹ • ξ)‖ ^ 2 := by
    unfold sobIG
    simp_rw [inner_eq_fourier]
  have hFc : Continuous fun ξ : ℂ => (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (cplx ψ) ((2 * π)⁻¹ • ξ)‖ ^ 2 :=
    ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ => Or.inr hs).mul
      ((hc.comp (continuous_const_smul _)).norm.pow 2)
  rw [e1, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ξ => by positivity)
    hFc.aestronglyMeasurable]
  refine ENNReal.ofReal_toReal_le.trans ?_
  rw [lintegral_eq_mul_lintegral_smul
      (fun ξ : ℂ => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (cplx ψ) ((2 * π)⁻¹ • ξ)‖ ^ 2))
      (ENNReal.measurable_ofReal.comp hFc.measurable) hπ,
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 * π) ^ 2), mul_assoc]
  gcongr
  have hm : Measurable fun ξ : ℂ => ENNReal.ofReal (‖𝓕 (cplx ψ) ξ‖ ^ 2 * sobWeight s ξ) :=
    ENNReal.measurable_ofReal.comp ((hc.norm.pow 2).mul (continuous_sobWeight s)).measurable
  rw [sobolevSq, ← lintegral_const_mul _ hm]
  refine lintegral_mono fun η => ?_
  rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (4 * π ^ 2) ^ s)]
  apply ENNReal.ofReal_le_ofReal
  simp only [inv_smul_smul₀ hπ.ne', sobWeight]
  have hw : (1 + ‖(2 * π) • η‖ ^ 2) ^ s ≤ (4 * π ^ 2) ^ s * (1 + ‖η‖ ^ 2) ^ s := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hπ]
    nlinarith [Real.pi_gt_three, sq_nonneg ‖η‖]
  calc (1 + ‖(2 * π) • η‖ ^ 2) ^ s * ‖𝓕 (cplx ψ) η‖ ^ 2
      ≤ (4 * π ^ 2) ^ s * (1 + ‖η‖ ^ 2) ^ s * ‖𝓕 (cplx ψ) η‖ ^ 2 := by gcongr
    _ = (4 * π ^ 2) ^ s * (‖𝓕 (cplx ψ) η‖ ^ 2 * (1 + ‖η‖ ^ 2) ^ s) := by ring

/-! ### Thin sets support no `H^{-s}` field -/

/-- **A thin set supports no `H^{-s}` field** (IG.tex 1568-1576), in the package's form. -/
theorem eq_zero_of_dimH_lt {U : Window} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {E : Set ℂ}
    (hE : closure E ∩ points U ⊆ E) (hdim : dimH E < ENNReal.ofReal (2 - 2 * s))
    {T : Fld U} (hT : NegSob s T) (hsupp : ∀ φ : Test U, Disjoint (tsupport φ) E → T φ = 0) :
    T = 0 := by
  refine ContinuousLinearMap.ext fun φ => ?_
  change T φ = 0
  set K₀ := tsupport φ with hK₀def
  have hK₀ : IsCompact K₀ := φ.hasCompactSupport
  have hK₀U : K₀ ⊆ points U := φ.tsupport_subset
  set E₀ := E ∩ K₀
  have hE₀eq : E₀ = closure E ∩ K₀ := by
    refine Subset.antisymm (inter_subset_inter_left _ subset_closure) fun x hx => ⟨?_, hx.2⟩
    exact hE ⟨hx.1, hK₀U hx.2⟩
  have hE₀ : IsCompact E₀ := by rw [hE₀eq]; exact hK₀.inter_left isClosed_closure
  have hH : μH[2 - 2 * s] E₀ = 0 := by
    have h := hausdorffMeasure_of_dimH_lt (s := E₀) (d := (2 - 2 * s).toNNReal)
      (lt_of_le_of_lt (dimH_mono inter_subset_left) hdim)
    rwa [Real.coe_toNNReal _ (by linarith)] at h
  obtain ⟨C, hC, hcut⟩ := exists_small_cutoff hs0 hs1 hE₀ hH
  obtain ⟨ζ, -, hζ1⟩ := exists_cutoff_testOn hK₀ hK₀U
  obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  obtain ⟨L, hL⟩ := exists_lipschitz_of_contDiff φ.contDiff φ.hasCompactSupport
  have hM' : ∀ x, |φ x| ≤ M := fun x => by rw [← Real.norm_eq_abs]; exact hM x
  obtain ⟨CK, hCK, hbd⟩ := hT K₀ hK₀U hK₀
  set A := ENNReal.ofReal ((2 * π) ^ 2 * (4 * π ^ 2) ^ s)
  set B := ENNReal.ofReal (M ^ 2) + (ENNReal.ofReal (gagConst s))⁻¹ * (ENNReal.ofReal (2 * M ^ 2) +
    ENNReal.ofReal (2 * max 1 (4 * M ^ 2)) * gagJ s L)
  have hB : B ≠ ⊤ := by
    have hc : ENNReal.ofReal (gagConst s) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact gagConst_pos s
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.2 hc) (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (gagJ_lt_top hs0 hs1 L).ne⟩)⟩
  have key : ∀ δ : ℝ, 0 < δ → ENNReal.ofReal (T φ ^ 2) ≤
      (ENNReal.ofReal CK * A * B * C) * ENNReal.ofReal δ := by
    intro δ hδ
    obtain ⟨v, hv, -, ⟨O, hO, hE₀O, hvO⟩, hvC⟩ := hcut δ hδ
    have hψ : ContDiff ℝ ∞ (fun x => φ x * v x) := φ.contDiff.mul hv
    set χ₁ := mulTest ζ hψ
    have hχ₁ : ∀ x, χ₁ x = φ x * v x := by
      intro x
      rw [mulTest_apply]
      by_cases hx : x ∈ K₀
      · rw [hζ1 hx, Pi.one_apply, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx]; ring
    have hχ₂ : T (φ - χ₁) = 0 := by
      refine hsupp _ (Set.disjoint_left.2 fun x hx hxE => ?_)
      have hsub : support (⇑(φ - χ₁)) ⊆ K₀ := fun y hy => by
        by_contra h
        apply hy
        change φ y - χ₁ y = 0
        rw [hχ₁, image_eq_zero_of_notMem_tsupport h]; ring
      have hxK : x ∈ K₀ := closure_minimal hsub (isClosed_tsupport _) hx
      have hxO : x ∈ O := hE₀O ⟨hxE, hxK⟩
      have hzero : ⇑(φ - χ₁) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hO.mem_nhds hxO] with y hy
        change φ y - χ₁ y = 0
        rw [hχ₁, hvO hy, Pi.one_apply]; ring
      exact (notMem_tsupport_iff_eventuallyEq.2 hzero) hx
    have hTφ : T φ = T χ₁ := by
      have : φ = χ₁ + (φ - χ₁) := (add_sub_cancel χ₁ φ).symm
      conv_lhs => rw [this, map_add, hχ₂, add_zero]
    have hχf : (⇑χ₁ : ℂ → ℝ) = fun x => φ x * v x := funext hχ₁
    have hsupχ : tsupport χ₁ ⊆ K₀ := by rw [hχf]; exact tsupport_mul_subset_left
    rw [hTφ]
    calc ENNReal.ofReal (T χ₁ ^ 2) ≤ ENNReal.ofReal (CK * sobIG s χ₁) :=
          ENNReal.ofReal_le_ofReal (hbd χ₁ hsupχ)
      _ = ENNReal.ofReal CK * ENNReal.ofReal (sobIG s (fun x => φ x * v x)) := by
          rw [ENNReal.ofReal_mul hCK.le, hχf]
      _ ≤ ENNReal.ofReal CK * (A * sobolevSq s (fun x => φ x * v x)) := by
          gcongr
          exact sobIG_le hψ φ.hasCompactSupport.mul_right hs0.le
      _ ≤ ENNReal.ofReal CK * (A * (B * (l2Sq v + gagSq s v))) := by
          gcongr
          exact sobolevSq_mul_le φ.contDiff φ.hasCompactSupport hv hM' hL hs0 hs1.le
      _ ≤ ENNReal.ofReal CK * (A * (B * (C * ENNReal.ofReal δ))) := by gcongr
      _ = ENNReal.ofReal CK * A * B * C * ENNReal.ofReal δ := by ring
  have hK : ENNReal.ofReal CK * A * B * C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) hB) hC
  have h0 := eq_zero_of_le_mul_ofReal hK key
  rw [ENNReal.ofReal_eq_zero] at h0
  nlinarith [sq_nonneg (T φ)]

/-- Two `H^{-s}` fields that agree off a thin relatively closed set agree. -/
theorem eq_of_dimH_lt {U : Window} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {E : Set ℂ}
    (hE : closure E ∩ points U ⊆ E) (hdim : dimH E < ENNReal.ofReal (2 - 2 * s))
    {T S : Fld U} (hT : NegSob s T) (hS : NegSob s S)
    (h : ∀ φ : Test U, Disjoint (tsupport φ) E → T φ = S φ) : T = S := by
  have hTS : NegSob s (T - S) := by
    intro K hK hKc
    obtain ⟨C₁, hC₁, h₁⟩ := hT K hK hKc
    obtain ⟨C₂, hC₂, h₂⟩ := hS K hK hKc
    refine ⟨2 * C₁ + 2 * C₂, by positivity, fun φ hφ => ?_⟩
    rw [ContinuousLinearMap.sub_apply]
    nlinarith [h₁ φ hφ, h₂ φ hφ, sq_nonneg (T φ + S φ)]
  have := eq_zero_of_dimH_lt hs0 hs1 hE hdim hTS fun φ hφ => by
    rw [ContinuousLinearMap.sub_apply, h φ hφ, sub_self]
  exact sub_eq_zero.1 this

/-! ### Restrictions -/

theorem asTest_apply {U V : Window} (hVU : V ≤ U) (φ : Test V) (z : ℂ) :
    asTest U φ z = φ z := by
  have hex : ∃ ψ : Test U, ∀ z, ψ z = φ z :=
    ⟨TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := V) (Ω₂ := U) φ, fun z => by
      simp [TestFunction.monoCLM_apply, hVU]⟩
  exact Classical.epsilon_spec hex z

theorem restrictField_apply {U V : Window} (hVU : V ≤ U) (h : Fld U) (φ : Test V) :
    restrictField V h φ = h (asTest U φ) := by
  have hex : ∃ k : Fld V, ∀ φ : Test V, k φ = h (asTest U φ) := by
    refine ⟨h.comp (TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := V) (Ω₂ := U)),
      fun φ => ?_⟩
    show h _ = h _
    congr 1
    ext z
    rw [asTest_apply hVU]
    simp [TestFunction.monoCLM_apply, hVU]
  exact Classical.epsilon_spec hex φ

/-- **Restriction off a thin slit is injective** on `H^{-s}` fields (`0 < s < 1`): the
uniqueness behind the inverse `R` of node 4.7 (`slitRecord K h` records this restriction). -/
theorem eq_of_restrict_eq {U : Window} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {K : Set ℂ}
    (hKo : IsOpen (points U \ K)) (hdim : dimH K < ENNReal.ofReal (2 - 2 * s))
    {h₁ h₂ : Fld U} (hN₁ : NegSob s h₁) (hN₂ : NegSob s h₂)
    (heq : restrictField (win (points U \ K)) h₁ = restrictField (win (points U \ K)) h₂) :
    h₁ = h₂ := by
  set V := win (points U \ K) with hVdef
  have hV : points V = points U \ K := by
    show interior (points U \ K) = points U \ K
    exact hKo.interior_eq
  have hVU : V ≤ U := fun z hz => (interior_subset hz : z ∈ points U \ K).1
  refine eq_of_dimH_lt hs0 hs1 (E := K) ?_ hdim hN₁ hN₂ fun φ hφ => ?_
  · rintro x ⟨hxc, hxU⟩
    by_contra hxK
    obtain ⟨y, hyU, hyK⟩ := mem_closure_iff.1 hxc _ hKo ⟨hxU, hxK⟩
    exact hyU.2 hyK
  · have hsub : tsupport φ ⊆ (V : Set ℂ) := fun z hz => by
      show z ∈ points V
      rw [hV]
      exact ⟨φ.tsupport_subset hz, Set.disjoint_left.1 hφ hz⟩
    let φV : Test V := ⟨φ, φ.contDiff, φ.hasCompactSupport, hsub⟩
    have e : asTest U φV = φ := by
      ext z
      rw [asTest_apply hVU]
      rfl
    have h1 := restrictField_apply hVU h₁ φV
    have h2 := restrictField_apply hVU h₂ φV
    rw [e] at h1 h2
    rw [← h1, ← h2, heq]

end IGBlueprint.Lib.N4_7
