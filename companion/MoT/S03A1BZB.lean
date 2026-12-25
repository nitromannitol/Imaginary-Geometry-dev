import MoT.S03A1BU

/-!
# A1b, part ZB: a second approximation with the same limit

`dyadic_of`: if the densities `cdens` are close in mean, with a rate, to the densities `dens` whose averaged rule has the limit `m`,
then almost surely the measures `cdens` at the scales `k log 2` tend vaguely to `m`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open IGBlueprint.Lib.N76_1VagueLocal IGBlueprint.Lib.N76_1VagueCertificate
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

/-! ## Two sequences in one -/

def mix {A : Type} (a b : ℕ → A) (n : ℕ) : A := if Even n then a (n / 2) else b (n / 2)

theorem half_top : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun n hn => by omega⟩

theorem mix_ev {A : Type} {a b : ℕ → A} {p : A → Prop} (ha : ∀ᶠ n in atTop, p (a n)) (hb : ∀ᶠ n in atTop, p (b n)) :
    ∀ᶠ n in atTop, p (mix a b n) := by
  filter_upwards [half_top.eventually ha, half_top.eventually hb] with n h1 h2
  unfold mix; split_ifs <;> assumption

theorem mix_even {A : Type} (a b : ℕ → A) (n : ℕ) : mix a b (2 * n) = a n := by
  unfold mix; rw [ite_eq_left (even_two_mul n)]; congr 1; omega

theorem mix_odd {A : Type} (a b : ℕ → A) (n : ℕ) : mix a b (2 * n + 1) = b n := by
  unfold mix; rw [ite_eq_right (by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one n)]; congr 1; omega

theorem even_top : Tendsto (fun n : ℕ => 2 * n) atTop atTop := tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩
theorem odd_top : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩

variable {Ω X : Type} [MeasurableSpace Ω] [MetricSpace X] [ProperSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
variable {P : Measure Ω} {ν : Measure X} [SFinite ν]

/-- **A random vague limit exists** as soon as, almost surely for each compact set and for each test function, the masses are finite and
the integrals converge. -/
theorem vague_of {O : Set X} (hO : IsOpen O) {μs : Ω → ℕ → Measure X}
    (H1 : ∀ K ⊆ O, IsCompact K → ∀ᵐ ω ∂P, ∀ᶠ j in atTop, μs ω j K < ⊤)
    (H2 : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ O → ∀ᵐ ω ∂P, ∃ l, Tendsto (fun j => ∫ t, f t ∂μs ω j) atTop (𝓝 l)) :
    ∀ᵐ ω ∂P, ∃ μ, LocalVague O (μs ω) μ := by
  obtain ⟨K, hK, hKO, hKm, hKi, -, hKe⟩ := exists_compact_cover hO
  have h1 : ∀ n, ∀ᵐ ω ∂P, ∀ᶠ j in atTop, μs ω j (K n) < ⊤ := fun n => H1 (K n) (hKO n) (hK n)
  have h2 : ∀ n, ∀ f : X → ℝ, Continuous f → tsupport f ⊆ K n → ∀ᵐ ω ∂P, ∃ l, Tendsto (fun j => ∫ t, f t ∂μs ω j) atTop (𝓝 l) := fun n f hf hfK =>
    H2 f hf ((hK n).of_isClosed_subset (isClosed_tsupport f) hfK) (hfK.trans (hKO n))
  choose T hTc hT1 hT2 using fun n => exists_dense_compact (U := O) (hK n)
  have h3 : ∀ᵐ ω ∂P, ∀ n, ∀ f ∈ T n, ∃ l, Tendsto (fun j => ∫ t, f t ∂μs ω j) atTop (𝓝 l) :=
    ae_all_iff.2 fun n => (ae_ball_iff (hTc n)).2 fun f hf => h2 n f (hT1 n f hf).1.1 (hT1 n f hf).2
  have h4 : ∀ n, ∃ φ : X → ℝ, Continuous φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ K (n + 1) ∧ (∀ z, 0 ≤ φ z) ∧ ∀ z ∈ K n, 1 ≤ φ z := fun n => by
    obtain ⟨φ, a1, a2, a3, a4⟩ := exists_continuous_one_zero_of_isCompact (hK n) (isOpen_interior (s := K (n + 1))).isClosed_compl
      (disjoint_compl_right_iff_subset.2 (hKi n))
    refine ⟨φ, φ.continuous, a3, ?_, fun z => (a4 z).1, fun z hz => (a1 hz).ge⟩
    refine closure_minimal (fun z hz => ?_) (hK (n + 1)).isClosed
    by_contra hn
    exact hz (a2 fun h => hn (interior_subset h))
  choose φ b1 b2 b3 b4 b5 using h4
  have h5 : ∀ᵐ ω ∂P, ∀ n, ∃ l, Tendsto (fun j => ∫ t, φ n t ∂μs ω j) atTop (𝓝 l) := ae_all_iff.2 fun n => h2 (n + 1) (φ n) (b1 n) (b3 n)
  filter_upwards [ae_all_iff.2 h1, h3, h5] with ω c1 c3 c5
  have fin : ∀ A, IsCompact A → A ⊆ O → ∀ᶠ j in atTop, μs ω j A < ⊤ := fun A hA hAO => by
    obtain ⟨n, hn⟩ := hKe A hAO hA
    filter_upwards [c1 n] with j hj using (measure_mono hn).trans_lt hj
  refine exists_localVague_of_tendsto hO fin fun f hf hfc hfO => ?_
  obtain ⟨n, hn⟩ := hKe _ hfO hfc
  refine tendsto_of_approx (hK n) (c1 n) hf hfc hn (b1 n) (b2 n) ?_ (b4 n) (b5 n) (c5 n) fun η hη => ?_
  · filter_upwards [c1 (n + 1)] with j hj using (measure_mono (b3 n)).trans_lt hj
  · obtain ⟨g, hg, hfg⟩ := hT2 n f ⟨hf, hfc, hfO⟩ hn η hη
    exact ⟨g, (hT1 n g hg).1.1, (hT1 n g hg).1.2.1, (hT1 n g hg).2, hfg, c3 n g hg⟩

theorem ae_zero_l1 {Z : ℕ → Ω → ℝ} (hZ : ∀ n, Integrable (Z n) P) {c : ℕ → ℝ} (hc : Summable c) (h : ∀ n, ∫ ω, |Z n ω| ∂P ≤ c n) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 0) := by
  have hc0 : ∀ n, 0 ≤ c n := fun n => (integral_nonneg fun ω => abs_nonneg _).trans (h n)
  have m : ∀ n, AEMeasurable (fun ω => ‖Z n ω‖ₑ) P := fun n => (hZ n).aestronglyMeasurable.enorm
  have h1 : ∫⁻ ω, ∑' n, ‖Z n ω‖ₑ ∂P ≠ ⊤ := by
    rw [lintegral_tsum m]
    refine ne_top_of_le_ne_top (b := ∑' n, ENNReal.ofReal (c n)) ?_ (ENNReal.tsum_le_tsum fun n => ?_)
    · rw [← ENNReal.ofReal_tsum_of_nonneg hc0 hc]; exact ENNReal.ofReal_ne_top
    · rw [← ofReal_integral_norm_eq_lintegral_enorm (hZ n)]; exact ENNReal.ofReal_le_ofReal (h n)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum m) h1] with ω hω
  exact tendsto_zero_iff_enorm_tendsto_zero.2 (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne)

theorem exp_dyadic (k : ℕ) : Real.exp (-(k * Real.log 2)) = ((2 : ℝ) ^ k)⁻¹ := by
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]

/-- The integral of a test function against a density on its support. -/
theorem int_dens {μ : Measure X} {f : X → ℝ} {D : X → ℝ} (hD : Measurable D) (hD0 : ∀ t, 0 ≤ D t)
    (h : μ.restrict (tsupport f) = (ν.restrict (tsupport f)).withDensity fun t => ENNReal.ofReal (D t)) :
    ∫ t, f t ∂μ = ∫ t, f t * D t ∂ν := by
  have e1 : ∫ t, f t ∂μ = ∫ t, f t ∂μ.restrict (tsupport f) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => image_eq_zero_of_notMem_tsupport ht).symm
  have e2 : ∫ t, f t * D t ∂ν = ∫ t in tsupport f, f t * D t ∂ν :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]).symm
  rw [e1, e2, h, integral_withDensity_eq_integral_toReal_smul hD.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hD0 t)]; ring

/-- **The same limit along dyadic scales.** -/
theorem dyadic_of [IsProbabilityMeasure P] {O : Set X} (hO : IsOpen O) {r : ℝ} (hr : 0 < r) {dens : Ω → ℝ → X → ℝ} {μs : Ω → ℕ → Measure X}
    (R : Rep P ν O r dens) (hA : Avg ν O dens μs) {m : Ω → Measure X} (hm : ∀ᵐ ω ∂P, LocalVague O (μs ω) (m ω))
    {cdens : Ω → ℝ → X → ℝ} (c0 : ∀ ω s t, 0 ≤ cdens ω s t) {loc : Ω → ℝ → Measure X}
    (hc : ∀ K ⊆ O, IsCompact K → ∃ C s₁, 0 ≤ C ∧ ∀ s ≥ s₁, Alt P ν K C r s (fun ω t => cdens ω s t) (fun ω t => dens ω s t) ∧
      ∀ ω, (loc ω (Real.exp (-s))).restrict K = (ν.restrict K).withDensity fun t => ENNReal.ofReal (cdens ω s t)) :
    ∀ᵐ ω ∂P, dyadicVague O (loc ω) (m ω) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have top : ∀ s₁ : ℝ, ∀ᶠ k : ℕ in atTop, s₁ ≤ k * Real.log 2 := fun s₁ =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const hl2).eventually_ge_atTop s₁
  have F : ∀ K ⊆ O, IsCompact K → ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, loc ω ((2 : ℝ) ^ k)⁻¹ K < ⊤ := fun K hK hKc => by
    obtain ⟨C, s₁, -, h1⟩ := hc K hK hKc
    have h2 : ∀ᵐ ω ∂P, ∀ k : ℕ, s₁ ≤ k * Real.log 2 → loc ω ((2 : ℝ) ^ k)⁻¹ K < ⊤ := by
      rw [ae_all_iff]; intro k
      by_cases hk : s₁ ≤ k * Real.log 2
      swap
      · exact ae_of_all _ fun ω h => absurd h hk
      obtain ⟨h3, h4⟩ := h1 _ hk
      filter_upwards [h3.int] with ω hω _
      have e := congrArg (fun μ : Measure X => μ univ) (h4 ω)
      simp only [Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at e
      rw [← exp_dyadic, e]
      exact hω.lintegral_lt_top
    filter_upwards [h2] with ω hω
    filter_upwards [top s₁] with k hk using hω k hk
  have L : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ O →
      ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => ∫ t, f t ∂loc ω ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 (∫ t, f t ∂m ω)) := fun f hf hfc hfO => by
    obtain ⟨i1, C, s₀, hC, h1⟩ := R.conv hA hm hf hfc hfO
    obtain ⟨C', s₁, hC', h2⟩ := hc _ hfO hfc
    obtain ⟨A, hA0, hfA⟩ := bdd_test hf hfc
    obtain ⟨N, hN⟩ := eventually_atTop.1 (top (max s₀ s₁))
    have h3 : ∀ s ≥ max s₀ s₁, Integrable (fun ω => ∫ x, f x * cdens ω s x ∂ν) P ∧
        ∫ ω, |(∫ x, f x * cdens ω s x ∂ν) - ∫ x, f x ∂m ω| ∂P ≤ (C + A * C') * Real.exp (-(r * s)) := fun s hs => by
      obtain ⟨a, -⟩ := h2 s ((le_max_right _ _).trans hs)
      refine h1 s ((le_max_left _ _).trans hs) _ (A * C') (by positivity) a.meas (a.int.mono fun ω hω => ?_) ?_
      · exact hω.bdd_mul hf.aestronglyMeasurable (ae_of_all _ fun t => hfA t)
      · rw [mul_assoc]; exact scale_l1 a.close hf.measurable hA0 hfA
    have hs : Summable fun k : ℕ => (C + A * C') * Real.exp (-(r * (((k + N : ℕ) : ℝ) * Real.log 2))) := by
      refine Summable.mul_left _ ?_
      have h4 := (summable_nat_add_iff N).2 (summable_geometric_of_lt_one (Real.exp_pos (-(r * Real.log 2))).le
        (Real.exp_lt_one_iff.2 (by have := mul_pos hr hl2; linarith)))
      refine h4.congr fun k => ?_
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h5 := ae_zero_l1 (P := P) (Z := fun k ω => (∫ x, f x * cdens ω (((k + N : ℕ) : ℝ) * Real.log 2) x ∂ν) - ∫ x, f x ∂m ω)
      (fun k => (h3 _ (hN _ (Nat.le_add_left _ _))).1.sub i1) hs fun k => (h3 _ (hN _ (Nat.le_add_left _ _))).2
    filter_upwards [h5] with ω hω
    refine (tendsto_add_atTop_iff_nat N).1 ?_
    have h6 := hω.add_const (∫ t, f t ∂m ω)
    rw [zero_add] at h6
    refine h6.congr fun k => ?_
    have hk := hN (k + N) (Nat.le_add_left _ _)
    obtain ⟨a, b⟩ := h2 _ ((le_max_right _ _).trans hk)
    rw [sub_add_cancel, ← exp_dyadic]
    exact (int_dens (a.meas.comp measurable_prodMk_left) (c0 ω _) (b ω)).symm
  have V := vague_of (P := P) hO (μs := fun ω => mix (μs ω) fun k => loc ω ((2 : ℝ) ^ k)⁻¹) (fun K hK hKc => by
      filter_upwards [hm, F K hK hKc] with ω h1 h2 using mix_ev (p := fun μ : Measure X => μ K < ⊤) (h1.2.2.1 K hK hKc) h2)
    fun f hf hfc hfO => by
      filter_upwards [hm, L f hf hfc hfO] with ω h1 h2
      exact ⟨∫ t, f t ∂m ω, fun S hS => mix_ev (p := fun μ : Measure X => ∫ t, f t ∂μ ∈ S) (h1.2.2.2 f hf hfc hfO hS) (h2 hS)⟩
  filter_upwards [hm, V] with ω h1 ⟨μ, h2⟩
  have e1 : LocalVague O (μs ω) μ := ⟨h2.1, h2.2.1, fun K hK hKc => (even_top.eventually (h2.2.2.1 K hK hKc)).mono fun n hn => by
    rwa [mix_even] at hn, fun f hf hfc hfO => ((h2.2.2.2 f hf hfc hfO).comp even_top).congr fun n => by
      simp only [Function.comp, mix_even]⟩
  rw [Lib.N76_1Fin.localVague_unique hO h1 e1]
  exact ⟨h2.1, h2.2.1, fun K hK hKc => (odd_top.eventually (h2.2.2.1 K hK hKc)).mono fun n hn => by
    rwa [mix_odd] at hn, fun f hf hfc hfO => ((h2.2.2.2 f hf hfc hfO).comp odd_top).congr fun n => by
      simp only [Function.comp, mix_odd]⟩

end MoT.S03A1B
