import IGBlueprint.Lib.N76_1FinDiffuse
import MoT.S03A1BN
import MoT.S03A1BDef

/-!
# A1b, part O: the vague limit and the end bands
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.N76_1VagueLocal IGBlueprint.Lib.N76_1VagueCertificate
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
variable {P : Measure Ω} {ν : Measure X} [SFinite ν] {K : Set X} {s₀ N C r : ℝ} {D : Ω → ℝ → X → ℝ}

/-- **The end bands vanish.** -/
theorem Dn.bands (H : Dn P ν K s₀ N C r D) (M : ℕ) : ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ *
    ∫⁻ s in ends M (2 ^ j), ∫⁻ t in K, ENNReal.ofReal (D ω s t) ∂ν) atTop (𝓝 0) := by
  have := H.prob
  have hm : Measurable fun p : (Ω × ℝ) × X => ENNReal.ofReal (D p.1.1 p.1.2 p.2) := H.meas.ennreal_ofReal
  have hm' : Measurable fun p : Ω × ℝ => ∫⁻ t in K, ENNReal.ofReal (D p.1 p.2 t) ∂ν := hm.lintegral_prod_right'
  set F : ℕ → Ω → ℝ≥0∞ := fun j ω => ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends M (2 ^ j), ∫⁻ t in K, ENNReal.ofReal (D ω s t) ∂ν with hF
  have hFm : ∀ j, Measurable (F j) := fun j => hm'.lintegral_prod_right'.const_mul _
  obtain ⟨j₀, hj₀⟩ := exists_nat_ge (s₀ + M)
  set A : ℝ≥0∞ := ENNReal.ofReal N * ν K * ENNReal.ofReal (4 * M) with hA
  have hAf : A ≠ ⊤ := (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top H.fK) ENNReal.ofReal_lt_top).ne
  have hb : ∀ j, ∫⁻ ω, F (j + j₀) ω ∂P ≤ A * ((2 : ℝ≥0∞)⁻¹) ^ j := fun j => by
    have h1 : (j₀ : ℝ) ≤ 2 ^ (j + j₀) := by
      have : (j + j₀ : ℕ) < 2 ^ (j + j₀) := Nat.lt_two_pow_self
      have h2 : ((j + j₀ : ℕ) : ℝ) < ((2 ^ (j + j₀) : ℕ) : ℝ) := Nat.cast_lt.2 this
      push_cast at h2
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hs0 := H.s0
    have hsub : ∀ s ∈ ends M (2 ^ (j + j₀)), s₀ ≤ s := by
      rintro s (hs | hs)
      · linarith [hs.1]
      · linarith [hs.1]
    have hme : MeasurableSet (ends M (2 ^ (j + j₀))) := measurableSet_Icc.union measurableSet_Icc
    have hv : (volume : Measure ℝ) (ends M (2 ^ (j + j₀))) ≤ ENNReal.ofReal (4 * M) := by
      refine (measure_union_le _ _).trans ?_
      rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc ∫⁻ ω, F (j + j₀) ω ∂P = ((2 : ℝ≥0∞) ^ (j + j₀))⁻¹ * ∫⁻ s in ends M (2 ^ (j + j₀)), ∫⁻ ω, (∫⁻ t in K, ENNReal.ofReal (D ω s t) ∂ν) ∂P := by
          simp only [hF]
          rw [lintegral_const_mul _ hm'.lintegral_prod_right',
            lintegral_lintegral_swap (f := fun ω s => ∫⁻ t in K, ENNReal.ofReal (D ω s t) ∂ν) hm'.aemeasurable]
      _ ≤ ((2 : ℝ≥0∞) ^ (j + j₀))⁻¹ * (ENNReal.ofReal N * ν K * ENNReal.ofReal (4 * M)) := by
          refine mul_le_mul_right ((setLIntegral_mono' hme fun s hs => H.mass (hsub s hs)).trans ?_) _
          rw [setLIntegral_const]; exact mul_le_mul_right hv _
      _ ≤ A * ((2 : ℝ≥0∞)⁻¹) ^ j := by
          rw [mul_comm, ← ENNReal.inv_pow]
          refine mul_le_mul_right (ENNReal.inv_le_inv.2 ?_) _
          exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  have hsum : ∑' j, ∫⁻ ω, F (j + j₀) ω ∂P ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top hAf (ENNReal.inv_ne_top.2 ?_)
    rw [ENNReal.one_sub_inv_two]; exact ENNReal.inv_ne_zero.2 (by norm_num)
  rw [← lintegral_tsum fun j => (hFm _).aemeasurable] at hsum
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum fun j => hFm _) hsum] with ω hω
  exact (tendsto_add_atTop_iff_nat j₀).1 (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne)

/-- The averaged rule has the density `D` on `K`, for all large `j`. -/
def Ag (μs : ℕ → Measure X) (ν : Measure X) (K : Set X) (D : ℝ → X → ℝ) : Prop :=
  ∀ᶠ j in atTop, (μs j).restrict K = (ν.restrict K).withDensity fun t =>
    ENNReal.ofReal (((2 ^ j : ℕ) : ℝ)⁻¹ * ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * (2 ^ j : ℕ) : ℝ), D s t)

theorem Dn.avm (H : Dn P ν K s₀ N C r D) (ω : Ω) (j : ℕ) :
    Measurable fun t => ((2 ^ j : ℕ) : ℝ)⁻¹ * ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * (2 ^ j : ℕ) : ℝ), D ω s t := by
  have hle : ((2 ^ j : ℕ) : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by linarith [(Nat.cast_nonneg (2 ^ j) : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ))]
  have hm : Measurable fun p : ℝ × X => D ω p.1 p.2 := H.meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  simp_rw [intervalIntegral.integral_of_le hle]
  exact (hm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc ((2 ^ j : ℕ) : ℝ) (2 * (2 ^ j : ℕ) : ℝ)))).measurable.const_mul _

theorem Dn.fin (H : Dn P ν K s₀ N C r D) {μs : Ω → ℕ → Measure X} (hA : ∀ ω, Ag (μs ω) ν K (D ω)) :
    ∀ᵐ ω ∂P, ∀ᶠ j in atTop, μs ω j K < ⊤ := by
  filter_upwards [H.ae_fin] with ω hω
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge s₀
  filter_upwards [hA ω, eventually_ge_atTop N₀] with j h1 hj
  have hj1 : s₀ ≤ ((2 ^ j : ℕ) : ℝ) := hN₀.trans (Nat.cast_le.2 (hj.trans (Nat.lt_two_pow_self).le))
  have hle : ((2 ^ j : ℕ) : ℝ) ≤ 2 * ((2 ^ j : ℕ) : ℝ) := by linarith [(Nat.cast_nonneg (2 ^ j) : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ))]
  have hm : Measurable fun p : ℝ × X => ENNReal.ofReal (D ω p.1 p.2) :=
    (H.meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  have e : μs ω j K = (μs ω j).restrict K univ := by rw [Measure.restrict_apply_univ]
  rw [e, h1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h2 : ∀ t, ENNReal.ofReal (((2 ^ j : ℕ) : ℝ)⁻¹ * ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * (2 ^ j : ℕ) : ℝ), D ω s t) ≤
      ENNReal.ofReal ((2 ^ j : ℕ) : ℝ)⁻¹ * ∫⁻ s in Ioc ((2 ^ j : ℕ) : ℝ) (2 * (2 ^ j : ℕ) : ℝ), ENNReal.ofReal (D ω s t) := fun t => by
    rw [ENNReal.ofReal_mul (by positivity), intervalIntegral.integral_of_le hle]
    refine mul_le_mul_right ?_ _
    have h3 := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Ioc ((2 ^ j : ℕ) : ℝ) (2 * (2 ^ j : ℕ) : ℝ))) fun s => D ω s t
    simp only [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (H.nonneg _ _ _)] at h3
    exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans h3
  refine (lintegral_mono h2).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [lintegral_lintegral_swap (f := fun t s => ENNReal.ofReal (D ω s t)) (hm.comp measurable_swap).aemeasurable]
  exact hω _ hj1

/-- The limits of the averaged rule for one function which vanishes off `K`. -/
theorem Dn.lim_meas (H : Dn P ν K s₀ N C r D) {μs : Ω → ℕ → Measure X} (hA : ∀ ω, Ag (μs ω) ν K (D ω)) {f : X → ℝ}
    (hf : Measurable f) {A : ℝ} (hA0 : 0 < A) (hf1 : ∀ t, |f t| ≤ A) (hfK : ∀ t ∉ K, f t = 0) :
    ∃ V : Ω → ℝ, Measurable V ∧
      (∀ s ≥ s₀, ∫⁻ ω, ‖(∫ t in K, f t * D ω s t ∂ν) - V ω‖ₑ ∂P ≤ ENNReal.ofReal (A * cR C r * Real.exp (-(r * s)))) ∧
      ∀ᵐ ω ∂P, Tendsto (fun j => ∫ t, f t ∂μs ω j) atTop (𝓝 (V ω)) := by
  obtain ⟨V, hV, h1, h2⟩ := H.lim (f := fun t => f t / A) (hf.div_const A) fun t => by
    rw [abs_div, abs_of_pos hA0, div_le_one hA0]; exact hf1 t
  refine ⟨fun ω => A * V ω, hV.const_mul A, fun s hs => ?_, ?_⟩
  · have e : ∀ ω, ‖(∫ t in K, f t * D ω s t ∂ν) - A * V ω‖ₑ = ENNReal.ofReal A * ‖(∫ t in K, f t / A * D ω s t ∂ν) - V ω‖ₑ := fun ω => by
      rw [← abs_of_pos hA0, ← Real.norm_eq_abs, ofReal_norm, ← enorm_mul, Real.norm_eq_abs, abs_of_pos hA0, mul_sub,
        ← integral_const_mul]
      congr 3
      funext t; field_simp
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc, ENNReal.ofReal_mul hA0.le]
    exact mul_le_mul_right (h1 s hs) _
  · filter_upwards [h2] with ω h3
    refine (h3.const_mul A).congr' ?_
    filter_upwards [hA ω] with j hj
    have e1 : ∫ t, f t ∂μs ω j = ∫ t, f t ∂(μs ω j).restrict K :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hfK).symm
    rw [e1, hj, integral_withDensity_eq_integral_toReal_smul (H.avm ω j).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have h0 : 0 ≤ ((2 ^ j : ℕ) : ℝ)⁻¹ * ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * (2 ^ j : ℕ) : ℝ), D ω s t :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith [(Nat.cast_nonneg (2 ^ j) : (0 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ))])
        fun s _ => H.nonneg _ _ _)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal h0]
    field_simp

end MoT.S03A1B

namespace MoT.S03A1B

variable {Ω X : Type} [MeasurableSpace Ω] [MetricSpace X] [ProperSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
variable {P : Measure Ω} {ν : Measure X} [SFinite ν]

/-- On each compact part of `O` the averaged rule has a density with a mean rate. -/
def Loc (P : Measure Ω) (ν : Measure X) (O : Set X) (r : ℝ) (μs : Ω → ℕ → Measure X) : Prop :=
  ∀ K ⊆ O, IsCompact K → ∃ (s₀ N C : ℝ) (D : Ω → ℝ → X → ℝ), Dn P ν K s₀ N C r D ∧ ∀ ω, Ag (μs ω) ν K (D ω)

theorem bdd_test {f : X → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) : ∃ A > 0, ∀ t, |f t| ≤ A := by
  obtain ⟨A, hA⟩ := hf.bounded_above_of_compact_support hc
  exact ⟨|A| + 1, by positivity, fun t => (hA t).trans (by linarith [le_abs_self A])⟩

/-- **The averaged rule has a vague limit, almost surely.** -/
theorem Loc.vague {O : Set X} (hO : IsOpen O) {r : ℝ} {μs : Ω → ℕ → Measure X} (H : Loc P ν O r μs) :
    ∀ᵐ ω ∂P, ∃ μ, LocalVague O (μs ω) μ := by
  obtain ⟨K, hK, hKO, hKm, hKi, -, hKe⟩ := exists_compact_cover hO
  have h1 : ∀ n, ∀ᵐ ω ∂P, ∀ᶠ j in atTop, μs ω j (K n) < ⊤ := fun n => by
    obtain ⟨s₀, N, C, D, hD, hA⟩ := H (K n) (hKO n) (hK n)
    exact hD.fin hA
  have h2 : ∀ n, ∀ f : X → ℝ, Continuous f → tsupport f ⊆ K n → ∀ᵐ ω ∂P, ∃ l, Tendsto (fun j => ∫ t, f t ∂μs ω j) atTop (𝓝 l) := fun n f hf hfK => by
    obtain ⟨s₀, N, C, D, hD, hA⟩ := H (K n) (hKO n) (hK n)
    have hc : HasCompactSupport f := (hK n).of_isClosed_subset (isClosed_tsupport f) hfK
    obtain ⟨A, hA0, hf1⟩ := bdd_test hf hc
    obtain ⟨V, -, -, h⟩ := hD.lim_meas hA hf.measurable hA0 hf1 fun t ht => image_eq_zero_of_notMem_tsupport fun h => ht (hfK h)
    filter_upwards [h] with ω hω using ⟨_, hω⟩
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

end MoT.S03A1B
