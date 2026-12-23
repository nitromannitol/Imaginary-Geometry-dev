import IGBlueprint.Lib.N25_5FinPoint
import IGBlueprint.Lib.N25_5FinRefl
import IGBlueprint.Lib.N25_5BankTests

/-! # Node 25.5, a bank missed by later observations

Proof. Write `X₁ = h - M₁` and `X = h - M`; then `M - M₁ = X₁ - X`. Given the respective
conditioning both are zero boundary fields, on the open set `A` of the first observation and on the
smaller open set `B` of the union. The chart is known to both conditionings, so tests can be chosen
through it. For tests in the chart within distance `e` of the bank, bounded by `T`, the Green
variances on `A` and on `B` are both at most `2π e² ∫ψ²`. Hence, on the event that the image of the
half disk stays in `B`, where `M - M₁` is a harmonic function,
* its point values in the chart have bounded second moments up to the bank, so it is integrable;
* its dyadic transverse readings at the bank tend to zero almost surely (Borel--Cantelli).
The weak reflection of 26.6 gives the odd harmonic extension. Nothing is needed from 4.1 or 25.1:
the two decompositions are hypotheses of the statement. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Function
open scoped ENNReal ComplexConjugate
open IGBlueprint LQGMetric IGBlueprint.Lib.N26_2 IGBlueprint.Lib.N26_6

namespace IGBlueprint.Lib.N25_5Fin

open N25_5BankRectangle N25_5BankTests

/-- A sequence of random squares with summable means tends to zero almost surely. -/
theorem ae_tendsto_zero {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {E : Set Ω}
    {I : ℕ → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, ∃ Z : Ω → ℝ≥0∞, AEMeasurable Z P ∧ ∫⁻ x, Z x ∂P ≤ 4 * ENNReal.ofReal (C * (1 / 2) ^ n) ∧
      ∀ᵐ x ∂P, x ∈ E → Z x = ENNReal.ofReal (I n x ^ 2)) :
    ∀ᵐ x ∂P, x ∈ E → Tendsto (fun n => I n x) atTop (𝓝 0) := by
  choose Z hZm hZi hZe using h
  have hsum : Summable fun n : ℕ => C * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  have hfin : ∫⁻ x, ∑' n, Z n x ∂P ≠ ⊤ := by
    rw [lintegral_tsum hZm]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hZi)
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hZm) hfin, ae_all_iff.2 hZe] with x h1 h2 hE
  have h3 : Tendsto (fun n => Z n x) atTop (𝓝 0) := by
    have := ENNReal.tendsto_cofinite_zero_of_tsum_ne_top h1.ne
    rwa [Nat.cofinite_eq_atTop] at this
  have h4 : Tendsto (fun n => I n x ^ 2) atTop (𝓝 0) := by
    have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
    rw [ENNReal.toReal_zero] at h5
    refine h5.congr fun n => ?_
    rw [comp_apply, h2 n hE, ENNReal.toReal_ofReal (sq_nonneg _)]
  have h6 := (Real.continuous_sqrt.tendsto 0).comp h4
  rw [Real.sqrt_zero] at h6
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 (h6.congr fun n => ?_)
  rw [comp_apply, Real.sqrt_sq_eq_abs, comp_apply]

variable {Ω : Type} {G₁ G mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {b : Background} {h M₁ M : Ω → Fld b.U} {A B : Ω → Window} {f : Ω → ℂ → ℂ} {r : ℝ}

/-- The compact rectangle around the support of the dyadic test. -/
def bankBox (ρ d : ℝ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Icc (-ρ) ρ ×ˢ Icc (1 / (4 * d)) (2 / d))

theorem mem_bankBox {ρ d : ℝ} {z : ℂ} :
    z ∈ bankBox ρ d ↔ z.re ∈ Icc (-ρ) ρ ∧ z.im ∈ Icc (1 / (4 * d)) (2 / d) := Iff.rfl

theorem isCompact_bankBox (ρ d : ℝ) : IsCompact (bankBox ρ d) := by
  have h : bankBox ρ d = Complex.equivRealProdCLM.symm '' (Icc (-ρ) ρ ×ˢ Icc (1 / (4 * d)) (2 / d)) := by
    rw [ContinuousLinearEquiv.image_symm_eq_preimage]
    rfl
  rw [h]
  exact (isCompact_Icc.prod isCompact_Icc).image (ContinuousLinearEquiv.continuous _)

/-- **One dyadic transverse reading at the bank tends to zero.** -/
theorem Setup.bank_tendsto (H : Setup G₁ G mΩ P b h M₁ M A B f r) {ψ : ℝ → ℝ} (hψ : smoothReal ψ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hψS : tsupport ψ ⊆ Ioo (-ρ) ρ) :
    ∀ᵐ x ∂P, x ∈ {x | MapsTo (f x) (halfDisk r) (points (B x))} →
      Tendsto (fun n => against (hvalue (M x - M₁ x) ∘ f x) (bankTest (hCap r) ψ n)) atTop (𝓝 0) := by
  obtain ⟨T₁, hT₁⟩ := (isCompact_Icc (a := -ρ) (b := ρ)).exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  obtain ⟨T₂, hT₂⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    bb_spec.1.continuous.continuousOn
  have hb1 : ∀ x, |ψ x| ≤ |T₁| + 1 := fun x => by
    by_cases hx : x ∈ Icc (-ρ) ρ
    · have := hT₁ x hx
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self T₁]
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hx (Ioo_subset_Icc_self (hψS h')), abs_zero]
      positivity
  have hb2 : ∀ t, |bb t| ≤ |T₂| + 1 := fun t => by
    by_cases ht : t ∈ Icc (1 / 2 : ℝ) 1
    · have := hT₂ t ht
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self T₂]
    · rw [bb_spec.2.1 t fun h' => ht (Ioo_subset_Icc_self h'), abs_zero]
      positivity
  set S₀ : ℝ := (|T₁| + 1) * (|T₂| + 1) with hS₀
  have hS₀0 : 0 < S₀ := by positivity
  set ρ₂ : ℝ := (2 * ρ + r) / 3 with hρ₂
  set ρ₃ : ℝ := (ρ + 2 * r) / 3 with hρ₃
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 / (2:ℝ) ^ m < (r - ρ₃) / 2 := by
    have hlim : Tendsto (fun n : ℕ => 2 * ((1:ℝ) / 2) ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1:ℝ) / 2) (by norm_num) (by norm_num)).const_mul 2
      rwa [mul_zero] at this
    obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds (show 0 < (r - ρ₃) / 2 by rw [hρ₃]; linarith))).exists
    exact ⟨m, by rwa [one_div, inv_pow, ← div_eq_mul_inv] at hm⟩
  have hd1 : ∀ n : ℕ, 2 / (2:ℝ) ^ (n + m) ≤ 2 / (2:ℝ) ^ m := fun n =>
    div_le_div_of_nonneg_left zero_le_two (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_add_left m n))
  refine (ae_tendsto_zero (P := P) (E := {x | MapsTo (f x) (halfDisk r) (points (B x))})
    (I := fun n x => against (hvalue (M x - M₁ x) ∘ f x) (bankTest (hCap r) ψ (n + m)))
    (C := 128 * Real.pi * S₀ ^ 2 * ρ₃) (by have : 0 < ρ₃ := by rw [hρ₃]; linarith
                                           positivity) fun n => ?_).mono
    fun x hx hE => (tendsto_add_atTop_iff_nat m).1 (hx hE)
  set d : ℝ := (2:ℝ) ^ (n + m) with hd
  have hd0 : 0 < d := by positivity
  have hdm : 2 / d < (r - ρ₃) / 2 := (hd1 n).trans_lt hm
  have hρ30 : 0 < ρ₃ := by rw [hρ₃]; linarith
  have hsupp : tsupport (gb bb ψ d) ⊆ interior (bankBox ρ₂ d) := by
    have hopen : IsOpen {z : ℂ | z.re ∈ Ioo (-ρ₂) ρ₂ ∧ z.im ∈ Ioo (1 / (4 * d)) (2 / d)} :=
      (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
    refine Subset.trans ?_ (interior_maximal (fun z hz =>
      mem_bankBox.2 ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩) hopen)
    intro z hz
    obtain ⟨h1, h2⟩ := transverse_support hd0 hψS hz
    have h3 := hψS h1
    have h4 : 1 / (4 * d) < 1 / (2 * d) := by
      apply one_div_lt_one_div_of_lt <;> linarith
    have h5 : d⁻¹ < 2 / d := by rw [← one_div]; gcongr; norm_num
    exact ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, h4.trans_le h2.1, h2.2.trans_lt h5⟩
  have hbox : bankBox ρ₂ d ⊆ bankRect (-ρ₃) ρ₃ (2 / d) := fun z hz => by
    obtain ⟨h1, h2⟩ := mem_bankBox.1 hz
    refine ⟨⟨?_, ?_⟩, ?_, h2.2⟩
    · change -ρ₃ < z.re; linarith [h1.1]
    · change z.re ≤ ρ₃; linarith [h1.2]
    · change 0 < z.im; exact (by positivity : 0 < 1 / (4 * d)).trans_le h2.1
  obtain ⟨Z, h1, h2, h3⟩ := H.exists_reading (isCompact_bankBox ρ₂ d) (a := -ρ₃) (c := ρ₃) (e := 2 / d)
    (s := (r + ρ₃) / 2) (T := S₀ * d) (by linarith) (by positivity) (by rw [hρ₃]; linarith) hbox
    (bankRect_subset_ball hρ30.le (by positivity) (by linarith)) (transverse_smooth hψ d)
    (transverse_compact hρ.le hd0 hψS) hsupp (by positivity) (fun w => by
      show |ψ w.re * d * bb (d * w.im)| ≤ _
      rw [abs_mul, abs_mul, abs_of_pos hd0]
      calc |ψ w.re| * d * |bb (d * w.im)| ≤ (|T₁| + 1) * d * (|T₂| + 1) := by
            gcongr
            · exact hb1 _
            · exact hb2 _
        _ = S₀ * d := by rw [hS₀]; ring)
  refine ⟨Z, h1, h2.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _), ?_⟩
  · have e1 : 2 * Real.pi * (2 / d) ^ 2 * ((2 * (S₀ * d)) ^ 2 * ((ρ₃ - -ρ₃) * (2 / d))) =
        128 * Real.pi * S₀ ^ 2 * ρ₃ * (1 / d) := by
      field_simp
      ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [one_div_pow, hd]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_add_right n m))
  · filter_upwards [h3] with x hx hE
    rw [hx hE]
    have hinv : ρ + ((2:ℝ) ^ (n + m))⁻¹ < r := by
      have : ((2:ℝ) ^ (n + m))⁻¹ ≤ 2 / d := by rw [← one_div]; gcongr; norm_num
      linarith
    congr 2
    show _ = ∫ z, hvalue (M x - M₁ x) (f x z) * (bankTest (hCap r) ψ (n + m) : ℂ → ℝ) z
    rw [bankTest_exact hρ.le hψ hψS hinv]

/-- The transverse trace of a test of the disk is supported well inside the diameter. -/
theorem trace_support {ψ : ℂ → ℝ} (hψ : smooth ψ) (hψs : tsupport ψ ⊆ ball (0 : ℂ) r) (hr : 0 < r) :
    smoothReal (dI ψ) ∧ ∃ ρ, 0 < ρ ∧ ρ < r ∧ tsupport (dI ψ) ⊆ Ioo (-ρ) ρ := by
  refine ⟨((contDiff_infty_iff_fderiv.1 hψ).2.comp Complex.ofRealCLM.contDiff).clm_apply contDiff_const, ?_⟩
  obtain ⟨ρ₀, hρr, hρ⟩ := exists_lt_subset_ball (isClosed_tsupport ψ) hψs
  refine ⟨(max ρ₀ 0 + r) / 2, by linarith [le_max_right ρ₀ 0], by linarith [max_lt hρr hr], ?_⟩
  have h1 : tsupport (dI ψ) ⊆ Icc (-(max ρ₀ 0)) (max ρ₀ 0) := closure_minimal (fun x hx => by
    have h2 : |x| ≤ max ρ₀ 0 := by
      by_contra h'
      refine hx ?_
      have hxt : (x : ℂ) ∉ tsupport ψ := fun h2 => by
        have h3 := mem_ball_zero_iff.1 (hρ h2)
        rw [Complex.norm_real, Real.norm_eq_abs] at h3
        exact h' (h3.le.trans (le_max_left _ _))
      show fderiv ℝ ψ (x : ℂ) Complex.I = 0
      rw [fderiv_of_notMem_tsupport ℝ hxt]
      rfl
    exact abs_le.1 h2) isClosed_Icc
  exact h1.trans fun x hx => ⟨by linarith [hx.1, max_lt hρr hr], by linarith [hx.2, max_lt hρr hr]⟩

theorem oddAcross_mono {u r : ℝ} (hu : u ≤ r) {g : ℂ → ℝ} (h : oddAcross r g) : oddAcross u g := by
  obtain ⟨v, h1, h2, h3⟩ := h
  exact ⟨v, fun z hz => h1 z (ball_subset_ball hu hz), fun z hz => h2 ⟨hz.1, ball_subset_ball hu hz.2⟩,
    fun z hz => h3 z (ball_subset_ball hu hz)⟩

/-- **25.5**, with no open input: the exact frozen statement of `IGBlueprint.n25_5`. -/
theorem n25_5_of {Ω : Type} (G₁ G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (b : Background) (h M₁ M : Ω → Fld b.U) (A B : Ω → Window)
    (f : Ω → ℂ → ℂ) (r : ℝ)
    (hp : IsProbabilityMeasure P) (hg : G₁ ≤ G) (ha : G ≤ mΩ)
    (hs : ∀ᵐ x ∂P, B x ≤ A x ∧ A x ≤ b.U)
    (hm₁ : SplitMean b P G₁ h A M₁) (hm : SplitMean b P G h B M)
    (hc : Recorded P G₁ f) (hf : ∀ᵐ x ∂P, bankChart (points (A x)) r (f x)) :
    ∀ᵐ x ∂P, MapsTo (f x) (halfDisk r) (points (B x)) →
      ∀ u ∈ Ioo 0 r, oddAcross u (hvalue (M x - M₁ x) ∘ f x) := by
  have H : Setup G₁ G mΩ P b h M₁ M A B f r := ⟨hg, ha, hs, hm₁, hm, hc, hf⟩
  obtain ⟨x₀, hx₀⟩ := hf.exists
  have hr : 0 < r := hx₀.1
  let V : TopologicalSpace.Opens ℂ := ⟨ball 0 r, isOpen_ball⟩
  have hall : ∀ᵐ x ∂P, ∀ j : ℕ × ℕ, x ∈ {x | MapsTo (f x) (halfDisk r) (points (B x))} →
      Tendsto (fun n => against (hvalue (M x - M₁ x) ∘ f x)
        (bankTest (hCap r) (dI (oddPart (distGen V j))) n)) atTop (𝓝 0) := ae_all_iff.2 fun j => by
    obtain ⟨h1, -, h3⟩ := oddPart_mem (r := r) (φ := distGen V j)
      ⟨(distGen V j).contDiff, (distGen V j).hasCompactSupport, (distGen V j).tsupport_subset⟩
    obtain ⟨h4, ρ, h5, h6, h7⟩ := trace_support h1 h3 hr
    exact H.bank_tendsto h4 h5 h6 h7
  filter_upwards [H.harmonic, H.integrable hr, hall] with x h1 h2 h3 hE u hu
  exact oddAcross_mono hu.2.le (oddAcross_of_countable hr (h1 hE) (h2 hE) fun j => h3 j hE)

end IGBlueprint.Lib.N25_5Fin
