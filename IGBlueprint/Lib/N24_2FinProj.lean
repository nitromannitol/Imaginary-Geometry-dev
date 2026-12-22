import IGBlueprint.Lib.N24_2FinRat
import IGBlueprint.Lib.N4_1Proj

/-!
# Node 24.2: the projection test and the shift by Dirichlet directions

`ShiftLaw P G h A`: over the events of `G` on which the support of `ψ` survives, adding the
Dirichlet direction `dirTest ψ` multiplies the characters of the field by `lc φ ψ`.
`shift_of_proj` derives it from the frozen `ProjectionTest`, and `proj_of_shift` is the converse.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N24_2Fin

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin LQGMetric
open QuantumZipper (zeroSpace dirichletEnergyOn)
open QuantumZipper.K3 (gradFeat)
open N30_2AmbientCov (ambientRiesz)

/-! ### The pairing of Dirichlet directions -/

theorem test_zs' (ψ : DiskTest) : (ψ : ℂ → ℝ) ∈ zeroSpace (dWin : Set ℂ) :=
  ⟨ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset⟩

theorem aR_dir (ψ : DiskTest) : ambientRiesz dWin (dirTest ψ) = gradFeat (dWin : Set ℂ) ψ := by
  have h := N26_1Fin.ambientRiesz_lap diskWin_admissible (le_refl dWin) ⟨ψ, test_zs' ψ⟩
  rw [← h]
  congr 1
  exact N26_1Fin.asTest_negLap ⟨ψ, test_zs' ψ⟩

theorem dirTest_add (f g : DiskTest) : dirTest (f + g) = dirTest f + dirTest g := by
  rw [← N21_1Sealed.dirCLM_apply, ← N21_1Sealed.dirCLM_apply, ← N21_1Sealed.dirCLM_apply, map_add]

theorem dirTest_smul (c : ℝ) (f : DiskTest) : dirTest (c • f) = c • dirTest f := by
  rw [← N21_1Sealed.dirCLM_apply, ← N21_1Sealed.dirCLM_apply, map_smul]

theorem int_dir (f g : DiskTest) :
    ∫ z, f z * dirTest g z = ⟪gradFeat (dWin : Set ℂ) f, gradFeat (dWin : Set ℂ) g⟫ := by
  rw [← aR_dir g, real_inner_comm, N26_1Fin.inner_aR diskWin_admissible le_rfl _ (test_zs' f)]

theorem dirPair_eq (f g : DiskTest) : dirPair (points dWin) f g = ∫ z, f z * dirTest g z := by
  have he : ∀ f : DiskTest, energy (points dWin) f = ‖gradFeat (dWin : Set ℂ) f‖ ^ 2 := fun f =>
    N26_1Fin.energy_eq_norm (test_zs' f)
  have hs : gradFeat (dWin : Set ℂ) (f + g : DiskTest) =
      gradFeat (dWin : Set ℂ) f + gradFeat (dWin : Set ℂ) g := by
    rw [← aR_dir, ← aR_dir, ← aR_dir, dirTest_add, N26_1Fin.ambientRiesz_add diskWin_admissible le_rfl]
  have h1 : energy (points dWin) ((f : ℂ → ℝ) + g) = energy (points dWin) (f + g : DiskTest) := rfl
  unfold dirPair
  rw [h1, he, he, he, hs, int_dir, norm_add_sq_real]
  ring

theorem lc_zero (φ : DiskTest) : lc φ 0 = 1 := by
  unfold lc
  simp

theorem dirTest_zero : dirTest (0 : DiskTest) = 0 := by
  rw [← N21_1Sealed.dirCLM_apply, map_zero]

theorem eq_zero_of_energy {ψ : DiskTest} (h : ∫ z, ψ z * dirTest ψ z = 0) : ψ = 0 := by
  have h1 : dirichletEnergyOn (dWin : Set ℂ) ψ = 0 := by
    rw [int_dir, real_inner_self_eq_norm_sq] at h
    exact (N26_1Fin.energy_eq_norm (test_zs' ψ)).trans h
  have h2 := QuantumZipper.K3.zeroSpace_eq_zero_of_energy_zero dWin.isOpen (test_zs' ψ).1
    (test_zs' ψ).2.1 (test_zs' ψ).2.2 h1
  ext z
  by_cases hz : z ∈ (dWin : Set ℂ)
  · exact h2 z hz
  · exact image_eq_zero_of_notMem_tsupport fun h => hz (ψ.tsupport_subset h)

/-! ### Coefficients and remainder -/

theorem reg_test (w φ : DiskTest) : regular dWin w φ = ∫ z, w z * φ z :=
  N25_2.regular_apply (w.continuous.continuousOn.locallyIntegrableOn dWin.isOpen.measurableSet) φ

theorem reg_dir {m : ℂ → ℝ} (hm : Harmonic D m) (ψ : DiskTest) : regular dWin m (dirTest ψ) = 0 := by
  have h1 : LocallyIntegrableOn m D := InnerProductSpace.HarmonicOnNhd.continuousOn hm
    |>.locallyIntegrableOn RadGen.isOpen_D.measurableSet
  rw [N25_2.regular_apply (φ := dirTest ψ) (by rw [points_diskWin]; exact h1)]
  exact N21_1Sealed.against_dirTest_zero hm ψ

variable {n : ℕ} (v : Fin n → DiskTest) {m : ℂ → ℝ}

theorem coeff_eq (hm : Harmonic D m) (T : DiskField) (i : Fin n) :
    coefficients v m T i = T (dirTest (v i)) := by
  rw [coefficients, _root_.sub_apply, reg_dir hm, sub_zero]

theorem rem_eq (hm : Harmonic D m) (T : DiskField) (φ : DiskTest) :
    remainder v m T φ = T φ - ∑ i, T (dirTest (v i)) * ∫ z, v i z * φ z := by
  simp only [remainder, coeff_eq v hm]
  rw [_root_.sub_apply, _root_.sum_apply]
  simp only [_root_.smul_apply, smul_eq_mul, reg_test]

/-- The combination `Σ uᵢ vᵢ`. -/
def cmb (u : Fin n → ℝ) : DiskTest := ∑ i, u i • v i

/-- The test whose value on the field is the remainder at `φ`. -/
def p0 (φ : DiskTest) : DiskTest := φ - ∑ i, (∫ z, v i z * φ z) • dirTest (v i)

theorem dir_cmb (u : Fin n → ℝ) : dirTest (cmb v u) = ∑ i, u i • dirTest (v i) := by
  unfold cmb
  rw [← N21_1Sealed.dirCLM_apply, map_sum]
  simp only [map_smul, N21_1Sealed.dirCLM_apply]

theorem T_p0 (hm : Harmonic D m) (T : DiskField) (φ : DiskTest) : T (p0 v φ) = remainder v m T φ := by
  rw [rem_eq v hm]
  simp only [p0, map_sub, map_sum, map_smul, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem T_cmb (hm : Harmonic D m) (T : DiskField) (u : Fin n → ℝ) :
    T (dirTest (cmb v u)) = ∑ i, u i * coefficients v m T i := by
  rw [dir_cmb]
  simp only [map_sum, map_smul, smul_eq_mul, coeff_eq v hm]

theorem int_cmb (u : Fin n → ℝ) (χ : DiskTest) :
    ∫ z, cmb v u z * χ z = ∑ i, u i * ∫ z, v i z * χ z := by
  have h : ∀ z, cmb v u z * χ z = ∑ i, u i * (v i z * χ z) := fun z => by
    have : cmb v u z = ∑ i, u i * v i z := by
      unfold cmb
      rw [_root_.sum_apply]; rfl
    rw [this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  simp only [h]
  rw [integral_finsetSum _ fun i _ => (N26_1Fin.integrable_mul χ (v i).continuous).const_mul _]
  simp only [integral_const_mul]

theorem int_lin (w : DiskTest) (u : Fin n → ℝ) :
    ∫ z, w z * (∑ i, u i • dirTest (v i) : DiskTest) z = ∑ i, u i * ∫ z, w z * dirTest (v i) z := by
  rw [← reg_test, map_sum]
  simp only [map_smul, smul_eq_mul, reg_test]

theorem lc_cmb (hv : OrthonormalTests v) (u : Fin n → ℝ) (φ : DiskTest) :
    lc (p0 v φ) (cmb v u) = ((Real.exp (-(∑ i, u i ^ 2) / 2) : ℝ) : ℂ) := by
  have ho : ∀ i j, ∫ z, v i z * dirTest (v j) z = if i = j then 1 else 0 := fun i j => by
    rw [← dirPair_eq]; exact hv i j
  have h1 : ∫ z, cmb v u z * dirTest (cmb v u) z = ∑ i, u i ^ 2 := by
    rw [int_cmb, dir_cmb]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [int_lin]
    simp only [ho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have h2 : ∫ z, cmb v u z * p0 v φ z = 0 := by
    rw [int_cmb]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∫ z, v i z * p0 v φ z = 0 := by
      rw [← reg_test, p0, map_sub, reg_test, reg_test, int_lin]
      simp only [ho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self]
    rw [this, mul_zero]
  unfold lc
  rw [h1, h2, sub_zero]

theorem tsupport_cmb {A : Set ℂ} (u : Fin n → ℝ) (h : ∀ i, tsupport (v i) ⊆ A) :
    tsupport (cmb v u) ⊆ A := by
  have hc : IsClosed (⋃ i, tsupport (v i)) := isClosed_iUnion_of_finite fun i => isClosed_tsupport _
  refine (closure_minimal (fun z hz => ?_) hc).trans (iUnion_subset h)
  by_contra hne
  refine hz ?_
  unfold cmb
  rw [_root_.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  show u i * v i z = 0
  rw [image_eq_zero_of_notMem_tsupport fun h' => hne (mem_iUnion.2 ⟨i, h'⟩), mul_zero]

/-! ### The two forms of the test -/

/-- Adding a surviving Dirichlet direction multiplies the characters by `lc`. -/
def ShiftLaw {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (G : MeasurableSpace Ω) (h : Ω → DiskField)
    (A : Ω → Set ℂ) : Prop :=
  ∀ (φ ψ : DiskTest) (E : Set Ω), MeasurableSet[G] E → (∀ᵐ ω ∂P, ω ∈ E → tsupport ψ ⊆ A ω) →
    ∫ ω in E, cis (h ω (φ + dirTest ψ)) ∂P = lc φ ψ * ∫ ω in E, cis (h ω φ) ∂P

theorem measurable_cis' : Measurable cis := continuous_cis.measurable

theorem cis_add' (x y : ℝ) : cis (x + y) = cis x * cis y := N21_2.cis_add x y

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]

/-- A conditionally Gaussian coordinate is integrated out. -/
theorem proj_cis {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ) {E : Set Ω}
    (hE : MeasurableSet[G] E) {Y R : Ω → ℝ} (hY : Measurable Y) (hR : Measurable[G] R) {u : ℝ}
    (hc : ∀ᵐ ω ∂P, ω ∈ E → P[fun ω => cis (u * Y ω) | G] ω = charGaussian 0 (u ^ 2)) :
    ∫ ω in E, cis (u * Y ω + R ω) ∂P = charGaussian 0 (u ^ 2) * ∫ ω in E, cis (R ω) ∂P := by
  have hEm : MeasurableSet E := hG _ hE
  have hKm : Measurable[G] (E.indicator fun ω => cis (R ω)) := (measurable_cis'.comp hR).indicator hE
  have hKb : ∀ ω, ‖E.indicator (fun ω => cis (R ω)) ω‖ ≤ 1 := fun ω =>
    (norm_indicator_le_norm_self _ _).trans (N22_1Fin.norm_cis _).le
  have hcm : Measurable fun ω => cis (u * Y ω) := measurable_cis'.comp (hY.const_mul u)
  have hci : Integrable (fun ω => cis (u * Y ω)) P :=
    Integrable.of_bound hcm.aestronglyMeasurable 1 (ae_of_all _ fun y => (N22_1Fin.norm_cis _).le)
  have hKc : Integrable (fun ω => E.indicator (fun ω => cis (R ω)) ω * cis (u * Y ω)) P :=
    Integrable.of_bound ((hKm.mono hG le_rfl).mul hcm).aestronglyMeasurable 1 (ae_of_all _ fun y => by
      rw [norm_mul, N22_1Fin.norm_cis, mul_one]; exact hKb y)
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (m := G) (μ := P) (.mul ℝ ℂ)
    hKm.stronglyMeasurable.aestronglyMeasurable hKc hci
  have h1 : ∫ ω, E.indicator (fun ω => cis (R ω)) ω * cis (u * Y ω) ∂P =
      ∫ ω, E.indicator (fun ω => cis (R ω)) ω * charGaussian 0 (u ^ 2) ∂P := by
    rw [← integral_condExp hG]
    refine integral_congr_ae ?_
    filter_upwards [hpull, hc] with ω h2 h3
    have h2' : P[fun ω => E.indicator (fun ω => cis (R ω)) ω * cis (u * Y ω) | G] ω =
      E.indicator (fun ω => cis (R ω)) ω * P[fun ω => cis (u * Y ω) | G] ω := h2
    rw [h2']
    by_cases hω : ω ∈ E
    · rw [h3 hω]
    · rw [indicator_of_notMem hω, zero_mul, zero_mul]
  rw [← integral_indicator hEm, ← integral_indicator hEm]
  have e1 : E.indicator (fun ω => cis (u * Y ω + R ω)) =
      fun ω => E.indicator (fun ω => cis (R ω)) ω * cis (u * Y ω) := by
    funext ω
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω, indicator_of_mem hω, cis_add', mul_comm]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, zero_mul]
  rw [e1, h1, integral_mul_const, mul_comm]

/-- **The shift law from the projection test.** -/
theorem shift_of_proj {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ) {h : Ω → DiskField}
    (hh : Measurable h) {A : Ω → Set ℂ} {m : ℂ → ℝ} (hm : Harmonic D m) (hPT : ProjectionTest P G h m A) :
    ShiftLaw P G h A := by
  intro φ ψ E hE hEA
  set e := ∫ z, ψ z * dirTest ψ z with he
  have he0 : 0 ≤ e := by rw [he, int_dir, real_inner_self_eq_norm_sq]; positivity
  rcases eq_or_lt_of_le he0 with h0 | hpos
  · rw [eq_zero_of_energy h0.symm, dirTest_zero, lc_zero, add_zero, one_mul]
  set c := Real.sqrt e with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 hpos
  have hc2 : c ^ 2 = e := Real.sq_sqrt he0
  let vv : Fin 1 → DiskTest := fun _ => c⁻¹ • ψ
  have hon : OrthonormalTests vv := fun i j => by
    rw [ite_eq_left (Subsingleton.elim i j), dirPair_eq]
    show ∫ z, (c⁻¹ * ψ z) * dirTest (c⁻¹ • ψ) z = 1
    have : ∀ z, (c⁻¹ * ψ z) * dirTest (c⁻¹ • ψ) z = c⁻¹ ^ 2 * (ψ z * dirTest ψ z) := fun z => by
      rw [dirTest_smul]
      show c⁻¹ * ψ z * (c⁻¹ * dirTest ψ z) = _
      ring
    simp only [this]
    rw [integral_const_mul, ← he, ← hc2]
    field_simp
  let Y : Ω → ℝ := fun ω => h ω (dirTest (c⁻¹ • ψ))
  let R : Ω → ℝ := fun ω => remainder vv m (h ω) φ
  have hrm : Measurable (remainder vv m ∘ h) := (N4_1.measurable_remainder vv m).comp hh
  have hG' : G ⊔ observed (remainder vv m ∘ h) ≤ mΩ := sup_le hG hrm.comap_le
  have hYm : Measurable Y := (N25_2.measurable_eval _).comp hh
  have hRm : Measurable[G ⊔ observed (remainder vv m ∘ h)] R :=
    ((N25_2.measurable_eval φ).comp (comap_measurable (remainder vv m ∘ h))).mono le_sup_right le_rfl
  have hE' : MeasurableSet[G ⊔ observed (remainder vv m ∘ h)] E := (le_sup_left (a := G)) _ hE
  have hEm : MeasurableSet E := hG _ hE
  -- the coefficient given the record and the remainder
  have hcond : ∀ u : ℝ, ∀ᵐ ω ∂P, ω ∈ E → P[fun ω => cis (u * Y ω) |
      G ⊔ observed (remainder vv m ∘ h)] ω = charGaussian 0 (u ^ 2) := by
    intro u
    filter_upwards [hPT 1 vv hon fun _ => u, hEA] with ω h1 h2 hω
    have h3 := h1 fun _ => (tsupport_smul_subset_right (fun _ => c⁻¹) (ψ : ℂ → ℝ)).trans (h2 hω)
    simp only [Fin.sum_univ_one, coeff_eq vv hm] at h3
    exact h3
  have hint : ∀ u : ℝ, ∫ ω in E, cis (u * Y ω + R ω) ∂P =
      charGaussian 0 (u ^ 2) * ∫ ω in E, cis (R ω) ∂P := fun u => proj_cis hG' hE' hYm hRm (hcond u)
  set β := c⁻¹ * ∫ z, ψ z * φ z with hβ
  have hβ' : ∫ z, (c⁻¹ • ψ) z * φ z = β := by
    rw [hβ, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => mul_assoc c⁻¹ (ψ z) (φ z))
  have hφ : ∀ ω, h ω φ = β * Y ω + R ω := fun ω => by
    show _ = β * Y ω + remainder vv m (h ω) φ
    rw [rem_eq vv hm, Fin.sum_univ_one]
    show _ = β * Y ω + (h ω φ - Y ω * ∫ z, (c⁻¹ • ψ) z * φ z)
    rw [hβ']; ring
  have hψ : ∀ ω, h ω (φ + dirTest ψ) = (c + β) * Y ω + R ω := fun ω => by
    have : h ω (dirTest ψ) = c * Y ω := by
      show _ = c * h ω (dirTest (c⁻¹ • ψ))
      rw [dirTest_smul, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
    rw [map_add, hφ, this]; ring
  simp only [hφ, hψ]
  rw [hint, hint, ← mul_assoc]
  congr 1
  have hcβ : c * β = ∫ z, ψ z * φ z := by rw [hβ, ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
  unfold lc charGaussian
  rw [← hcβ, ← he, ← hc2, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast; ring

end IGBlueprint.Lib.N24_2Fin
