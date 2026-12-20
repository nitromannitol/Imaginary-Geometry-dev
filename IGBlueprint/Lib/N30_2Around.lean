import IGBlueprint.S30Access

/-!
# The window seen from a seed has proper data (hypothesis H1 of report 022)

For a bounded background `b`, the translated window `around b.U z` with the translated harmonic
mean `m (· + z) + c` satisfies `properData`. Admissibility of test measures (`ZBAdmissible`) is
invariant under translation: a test, its energy and its pairing translate together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N30_2Around

open IGBlueprint QuantumZipper

/-! ## The dual norm as a supremum over plane tests (as in `Lib.N30_4Green`) -/

/-- The Dirichlet energy on the plane. -/
def E0 (f : ℂ → ℝ) : ℝ := dirichletEnergyOn univ f

lemma energy_of_tsupport {W : Set ℂ} {f : ℂ → ℝ} (h : tsupport f ⊆ W) :
    dirichletEnergyOn W f = E0 f := by
  unfold E0 dirichletEnergyOn
  rw [setIntegral_univ, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro z hz
  have : fderiv ℝ f z = 0 := by
    by_contra hne
    exact hz (h (support_fderiv_subset ℝ (Function.mem_support.2 hne)))
  simp [this]

/-- Smooth tests with compact support and positive energy. -/
def S : Set (ℂ → ℝ) := {f | f ∈ zeroSpace univ ∧ 0 < E0 f}

/-- The term of the supremum. -/
def c (μ : Measure ℂ) (f : ℂ → ℝ) : ℝ≥0∞ := ENNReal.ofReal ((∫ x, f x ∂μ) ^ 2 / E0 f)

lemma dualNormSq_eq (W : Set ℂ) (μ : Measure ℂ) :
    dualNormSq W (zeroSpace W) μ = ⨆ f ∈ S, ⨆ (_ : tsupport f ⊆ W), c μ f := by
  unfold dualNormSq
  refine le_antisymm (iSup₂_le fun f hf => ?_) (iSup₂_le fun f hf => iSup_le fun hW => ?_)
  · obtain ⟨hfz, hpos⟩ := hf
    have hE := energy_of_tsupport hfz.2.2
    refine le_iSup₂_of_le f ⟨⟨hfz.1, hfz.2.1, subset_univ _⟩, hE ▸ hpos⟩
      (le_iSup_of_le hfz.2.2 ?_)
    rw [hE]; exact le_rfl
  · have hE := energy_of_tsupport hW
    refine le_iSup₂_of_le f ⟨⟨hf.1.1, hf.1.2.1, hW⟩, by rw [hE]; exact hf.2⟩ ?_
    rw [hE]; exact le_rfl

/-! ## Translation -/

lemma E0_translate (f : ℂ → ℝ) (a : ℂ) : E0 (fun w => f (w + a)) = E0 f := by
  unfold E0 dirichletEnergyOn
  rw [setIntegral_univ, setIntegral_univ]
  congr 1
  simp_rw [fderiv_comp_add_right]
  exact integral_add_right_eq_self (fun x => ‖fderiv ℝ f x‖ ^ 2) a

lemma tsupport_translate (f : ℂ → ℝ) (a : ℂ) :
    tsupport (fun w => f (w + a)) = (· + a) ⁻¹' tsupport f := by
  have : (fun w => f (w + a)) = f ∘ (Homeomorph.addRight a) := rfl
  rw [this, tsupport, Function.support_comp_eq_preimage, ← Homeomorph.preimage_closure]
  rfl

lemma mem_S_translate {f : ℂ → ℝ} (hf : f ∈ S) (a : ℂ) : (fun w => f (w + a)) ∈ S :=
  ⟨⟨hf.1.1.comp (contDiff_id.add contDiff_const),
    hf.1.2.1.comp_isClosedEmbedding (Homeomorph.addRight a).isClosedEmbedding, subset_univ _⟩,
    by rw [E0_translate]; exact hf.2⟩

lemma integral_testMeasPos {ρ : ℂ → ℝ} (hρ : Measurable ρ) (f : ℂ → ℝ) :
    ∫ x, f x ∂(testMeasPos ρ) = ∫ x, (ρ x).toNNReal • f x :=
  integral_withDensity_eq_integral_smul hρ.real_toNNReal f

lemma testMeasPos_translate_apply (ρ : ℂ → ℝ) (a : ℂ) {s : Set ℂ} (hs : MeasurableSet s) :
    testMeasPos (fun x => ρ (x + a)) ((· + a) ⁻¹' s) = testMeasPos ρ s := by
  unfold testMeasPos
  rw [withDensity_apply _ ((measurable_add_const a) hs), withDensity_apply _ hs,
    ← lintegral_indicator ((measurable_add_const a) hs), ← lintegral_indicator hs]
  have : ((· + a) ⁻¹' s).indicator (fun x => ENNReal.ofReal (ρ (x + a))) =
      fun x => s.indicator (fun y => ENNReal.ofReal (ρ y)) (x + a) := by
    funext x
    simp only [indicator, mem_preimage]
  rw [this]
  exact lintegral_add_right_eq_self (fun y => s.indicator (fun y => ENNReal.ofReal (ρ y)) y) a

/-- **Admissibility of a test measure is invariant under translation.** -/
theorem admissible_translate {A : Set ℂ} (a : ℂ) {ρ : ℂ → ℝ} (hρ : Measurable ρ)
    (h : IsAdmissibleDual A (zeroSpace A) (testMeasPos ρ)) :
    IsAdmissibleDual ((· + a) ⁻¹' A) (zeroSpace ((· + a) ⁻¹' A))
      (testMeasPos (fun x => ρ (x + a))) := by
  obtain ⟨hfin, ⟨K, hK, hKA, hK0⟩, hdn⟩ := h
  refine ⟨⟨?_⟩, ⟨(· + a) ⁻¹' K, (Homeomorph.addRight a).isCompact_preimage.2 hK, ?_, ?_⟩, ?_⟩
  · rw [← preimage_univ (f := (· + a)), testMeasPos_translate_apply _ _ MeasurableSet.univ]
    exact measure_lt_top _ _
  · have := (Homeomorph.addRight a).preimage_closure A
    intro x hx
    have h1 : x ∈ (Homeomorph.addRight a) ⁻¹' closure A := hKA hx
    rw [this] at h1
    exact h1
  · rw [← preimage_compl, testMeasPos_translate_apply _ _ hK.isClosed.measurableSet.compl]
    exact hK0
  · refine lt_of_le_of_lt ?_ hdn
    rw [dualNormSq_eq, dualNormSq_eq]
    refine iSup₂_le fun f hf => iSup_le fun hsub => ?_
    refine le_iSup₂_of_le (fun w => f (w + -a)) (mem_S_translate hf (-a)) (le_iSup_of_le ?_ ?_)
    · rw [tsupport_translate]
      intro w hw
      have := hsub hw
      simpa using this
    · unfold c
      rw [E0_translate, integral_testMeasPos hρ,
        integral_testMeasPos (ρ := fun x => ρ (x + a)) (hρ.comp (measurable_add_const a))]
      have := integral_add_right_eq_self (μ := (volume : Measure ℂ))
        (fun y => (ρ y).toNNReal • f (y + -a)) a
      simp only [add_neg_cancel_right] at this
      rw [this]

/-- **`ZBAdmissible` is invariant under translation.** -/
theorem zbAdmissible_translate {U V : TopologicalSpace.Opens ℂ} (a : ℂ)
    (hU : LQGMetric.ZBAdmissible U) (hV : (V : Set ℂ) = (· + a) ⁻¹' (U : Set ℂ)) :
    LQGMetric.ZBAdmissible V := by
  intro φ
  have hts : tsupport (fun x => φ (x + -a)) ⊆ U := by
    rw [tsupport_translate]
    intro w hw
    have h1 := φ.tsupport_subset hw
    rw [hV] at h1
    simpa using h1
  let ψ : LQGMetric.TestOn U :=
    ⟨fun x => φ (x + -a), φ.contDiff.comp (contDiff_id.add contDiff_const),
      φ.hasCompactSupport.comp_isClosedEmbedding (Homeomorph.addRight (-a)).isClosedEmbedding, hts⟩
  have hψ : ∀ x, ψ (x + a) = φ x := fun x => by
    show φ (x + a + -a) = φ x
    rw [add_neg_cancel_right]
  have hcont : Continuous (ψ : ℂ → ℝ) := ψ.contDiff.continuous
  obtain ⟨h1, h2⟩ := hU ψ
  have e1 := admissible_translate a hcont.measurable h1
  have e2 := admissible_translate (ρ := fun x => -ψ x) a hcont.measurable.neg h2
  simp only [hψ] at e1 e2
  rw [← hV] at e1 e2
  exact ⟨e1, e2⟩

/-! ## The window seen from a seed -/

lemma points_around {U : Window} (hU : U ≠ ⊤) (z : ℂ) :
    points (around U z) = (· + z) ⁻¹' points U := by
  have ho : IsOpen ((· + z) ⁻¹' points U) := U.2.preimage (continuous_id.add continuous_const)
  simp only [around, hU, ↓reduceIte, points, win]
  exact ho.interior_eq

lemma harmonicAt_comp_add_const {f : ℂ → ℝ} {z a : ℂ}
    (h : InnerProductSpace.HarmonicAt f (z + a)) :
    InnerProductSpace.HarmonicAt (fun w => f (w + a)) z := by
  have hΔ : Laplacian.laplacian (fun w => f (w + a)) =
      fun w => Laplacian.laplacian f (w + a) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    funext w
    simp only [iteratedFDeriv_comp_add_right]
  refine ⟨h.1.comp z (contDiffAt_id.add contDiffAt_const), ?_⟩
  rw [hΔ]
  exact h.2.comp_tendsto ((continuous_id.add continuous_const).tendsto z)

/-- **H1**: the window seen from a seed, with the translated mean, has proper data. -/
theorem properData_around {U : Window} {m : ℂ → ℝ} {z : ℂ} (c : ℝ)
    (hG : Greenian U) (hU : U ≠ ⊤) (hc : IsConnected (points U)) (hm : Harmonic (points U) m)
    (hz : z ∈ points U) :
    properData (around U z) (fun w => m (w + z) + c) := by
  have hp := points_around hU z
  have h0 : (0 : ℂ) ∈ points (around U z) := by rw [hp]; simpa using hz
  refine ⟨⟨⟨0, h0⟩, zbAdmissible_translate z hG.2 hp⟩, ?_, h0, ?_, ?_⟩
  · rw [hp]
    exact (Homeomorph.addRight z).isConnected_preimage.2 hc
  · intro htop
    apply hU
    have : points (around U z) = univ := by rw [htop]; rfl
    rw [hp] at this
    ext w
    simp only [TopologicalSpace.Opens.coe_top, mem_univ, iff_true]
    have := this ▸ mem_univ (w - z)
    simpa [points] using this
  · intro x hx
    rw [hp] at hx
    exact (harmonicAt_comp_add_const (hm _ hx)).add (InnerProductSpace.harmonicAt_const c)

/-- **H1 for a survey**: the hypothesis `hprop` of cards 022, 06 and 075 holds. -/
theorem hprop_of_samples {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (d : Survey n)
    {P : Measure Ω} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray} (hf : d.samples P h γ) :
    d.b.U ≠ ⊤ → ∀ l, properData (around d.b.U (d.z l))
      (fun w => d.b.m (w + d.z l) + d.θ l * d.p.σ) := by
  intro hU l
  obtain ⟨-, -, -, ⟨hfits, -, -, hsam, -⟩⟩ := hf
  obtain ⟨hval, hconn, -⟩ := hfits
  rcases hval with ⟨hG, -, hm, -⟩ | ⟨hU', -⟩
  · exact properData_around _ hG hU hconn hm (hsam l).1
  · exact absurd hU' hU

end IGBlueprint.Lib.N30_2Around
