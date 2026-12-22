import IGBlueprint.Lib.N4_1ShareApprox
import IGBlueprint.Lib.N4_1KernelMean

/-! # Node 4.1, fact 7: from the active window to the whole middle cap

* `integral_cis_gauss`, `integral_abs_gauss`: a centred Gaussian variable.
* `cut`: multiplication by a smooth cutoff, as a linear map of test functions.
* **`ac_of_active_noise`**: two laws of fields on `m` which are limits of cutoff readings of the
  fields on `E` plus one common independent noise are comparable, if the laws on `E` are. All
  hypotheses are on the characteristic functions. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff

namespace IGBlueprint.Lib.N4_1Field

open IGBlueprint IGBlueprint.Lib.N4_1 LQGMetric

/-! ### Centred Gaussian variables -/

section Gauss

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem integral_cis_gauss (hX : HasGaussianLaw X P) (h0 : ∫ x, X x ∂P = 0) (a : ℝ) :
    ∫ x, cis (X x + a) ∂P = charGaussian a (Var[X; P]) := by
  have hm : AEMeasurable X P := hX.aemeasurable
  have h1 : ∫ x, cis (X x + a) ∂P = cis a * charFun (P.map X) 1 := by
    rw [charFun_apply_real, integral_map hm (by fun_prop), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [cis, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [h1, hX.map_eq_gaussianReal, charFun_gaussianReal, h0, cis, charGaussian, ← Complex.exp_add]
  congr 1
  rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
  push_cast; ring

theorem integral_abs_gauss (hX : HasGaussianLaw X P) (h0 : ∫ x, X x ∂P = 0) :
    Integrable X P ∧ ∫ x, ‖X x‖ ∂P ≤ √(Var[X; P]) := by
  have h2 : MemLp X 2 P := hX.memLp_two
  refine ⟨h2.integrable (by norm_num), ?_⟩
  have hv : Var[X; P] = ∫ x, ‖X x‖ ^ 2 ∂P := by
    rw [variance_of_integral_eq_zero hX.aemeasurable h0]
    simp
  refine Real.le_sqrt_of_sq_le ?_
  rw [hv]
  have hn : MemLp (fun x => ‖X x‖) 2 P := h2.norm
  have := variance_nonneg (fun x => ‖X x‖) P
  rw [variance_eq_sub hn] at this
  simpa using this

end Gauss

/-! ### Cutoffs -/

section Cut

variable {m E : Window}

/-- The restriction of `ρ χ` to `E`, for a cutoff `ρ` supported in `E`. -/
def cut (ρ : ℂ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρE : tsupport ρ ⊆ E) : Test m →ₗ[ℝ] Test E where
  toFun χ := ⟨fun z => ρ z * χ z, hρ.mul χ.contDiff, χ.hasCompactSupport.mul_left,
    (tsupport_mul_subset_left (f := ρ) (g := χ)).trans hρE⟩
  map_add' χ ψ := by ext z; exact mul_add _ _ _
  map_smul' c χ := by ext z; exact mul_left_comm _ _ _

theorem cut_apply (ρ : ℂ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρE : tsupport ρ ⊆ E) (χ : Test m) (z : ℂ) :
    cut ρ hρ hρE χ z = ρ z * χ z := rfl

/-- A sequence of cutoffs supported in an open set and increasing to its indicator. -/
theorem exists_cutoffs (E : Window) : ∃ ρ : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ ∞ (ρ n)) ∧
    (∀ n, tsupport (ρ n) ⊆ E) ∧ (∀ n z, 0 ≤ ρ n z ∧ ρ n z ≤ 1) ∧
    ∀ z ∈ points E, ∀ᶠ n in atTop, ρ n z = 1 := by
  have : LocallyCompactSpace E := E.isOpen.locallyCompactSpace
  let K := CompactExhaustion.choice E
  have hK (n : ℕ) : IsCompact ((↑) '' K n : Set ℂ) := (K.isCompact n).image continuous_subtype_val
  have hKE (n : ℕ) : ((↑) '' K n : Set ℂ) ⊆ E := by rintro _ ⟨x, -, rfl⟩; exact x.2
  choose χ h01 h1 using fun n => InteractingSLE.Sobolev.exists_cutoff_testOn (hK n) (hKE n)
  refine ⟨fun n => χ n, fun n => (χ n).contDiff, fun n => (χ n).tsupport_subset, h01, ?_⟩
  intro z hz
  obtain ⟨n, hn⟩ := K.exists_mem ⟨z, hz⟩
  filter_upwards [eventually_ge_atTop n] with k hk
  exact h1 k ⟨⟨z, hz⟩, K.subset hk hn, rfl⟩

end Cut

/-! ### The limit in the tests -/

theorem testWave_eq (J : Finset CoordJ) (u x : CoordJ → ℝ) :
    testWave J u x = cis (∑ j ∈ J, u j * x j) := by
  rw [testWave, cis, mul_comm]

theorem charGaussian_mul (a b v w : ℝ) :
    charGaussian a v * charGaussian b w = charGaussian (a + b) (v + w) := by
  rw [charGaussian, charGaussian, charGaussian, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- The finite combination of the generating tests. -/
def fin (m : Window) (J : Finset CoordJ) (u : CoordJ → ℝ) : Test m := ∑ j ∈ J, u j • comb m j

theorem apply_fin {m : Window} (T : Fld m) (J : Finset CoordJ) (u : CoordJ → ℝ) :
    T (fin m J u) = ∑ j ∈ J, u j * T (comb m j) := by
  rw [fin, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]

theorem ac_of_active_noise {m E : Window} {μ ν : Measure (Fld m)} {α β : Measure (Fld E)}
    {P : Measure (CoordJ → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure P] (h : α ≪ β)
    {R : ℕ → Test m →ₗ[ℝ] Test E} {a v' v : Test E → ℝ} {a₀ v₀' v₀ M w : Test m → ℝ}
    (hα : ∀ φ : Test E, ∫ T : Fld E, cis (T φ) ∂α = charGaussian (a φ) (v' φ))
    (hβ : ∀ φ : Test E, ∫ T : Fld E, cis (T φ) ∂β = charGaussian 0 (v φ))
    (hβi : ∀ φ : Test E, Integrable (fun T : Fld E => T φ) β ∧ ∫ T : Fld E, ‖T φ‖ ∂β ≤ √(v φ))
    (hP : ∀ J u, ∫ y, testWave J u y ∂P = charGaussian (M (fin m J u)) (w (fin m J u)))
    (hcau : ∀ χ : Test m, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N,
      v (R n χ - R k χ) ≤ ε)
    (ha : ∀ χ : Test m, Tendsto (fun n => a (R n χ)) atTop (𝓝 (a₀ χ)))
    (hv' : ∀ χ : Test m, Tendsto (fun n => v' (R n χ)) atTop (𝓝 (v₀' χ)))
    (hv : ∀ χ : Test m, Tendsto (fun n => v (R n χ)) atTop (𝓝 (v₀ χ)))
    (hμ : ∀ J u, ∫ T : Fld m, cis (T (fin m J u)) ∂μ =
      charGaussian (a₀ (fin m J u) + M (fin m J u)) (v₀' (fin m J u) + w (fin m J u)))
    (hν : ∀ J u, ∫ T : Fld m, cis (T (fin m J u)) ∂ν =
      charGaussian (M (fin m J u)) (v₀ (fin m J u) + w (fin m J u))) : μ ≪ ν := by
  have hR (n : ℕ) (T : Fld E) (J : Finset CoordJ) (u : CoordJ → ℝ) :
      testWave J u (fun j => T (R n (comb m j))) = cis (T (R n (fin m J u))) := by
    rw [testWave_eq, fin, map_sum, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, smul_eq_mul]
  have hc : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := N4_1Kernel.continuous_charGaussian
  refine ac_of_approximate_tests (f := fun n T j => T (R n (comb m j))) (P := P) h
    (fun n => Measurable.of_eval fun j => N25_2.measurable_eval _) (fun n j => (hβi _).1)
    ?_ ?_ ?_
  · intro j ε hε
    obtain ⟨N, hN⟩ := hcau (comb m j) (ε ^ 2) (by positivity)
    refine ⟨N, fun n hn k hk => ?_⟩
    have h1 := (hβi (R n (comb m j) - R k (comb m j))).2
    simp only [map_sub] at h1
    refine h1.trans ((Real.sqrt_le_sqrt (hN n hn k hk)).trans ?_)
    rw [Real.sqrt_sq hε.le]
  · intro J u
    simp only [hR, hP]
    have e : ∀ T : Fld m, testWave J u (pairJ m T) = cis (T (fin m J u)) := fun T => by
      rw [testWave_eq, apply_fin]; rfl
    simp only [e]
    rw [hμ, ← charGaussian_mul]
    refine Tendsto.mul_const _ ?_
    simp only [hα]
    exact (hc.tendsto _).comp ((ha (fin m J u)).prodMk_nhds (hv' (fin m J u)))
  · intro J u
    simp only [hR, hP]
    have e : ∀ T : Fld m, testWave J u (pairJ m T) = cis (T (fin m J u)) := fun T => by
      rw [testWave_eq, apply_fin]; rfl
    simp only [e]
    rw [hν, ← zero_add (M (fin m J u)), ← charGaussian_mul, zero_add]
    refine Tendsto.mul_const _ ?_
    simp only [hβ]
    exact (hc.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (hv (fin m J u)))

end IGBlueprint.Lib.N4_1Field
