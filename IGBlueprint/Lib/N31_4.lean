import IGBlueprint.S31NetsData

/-!
# Helpers for node 31.4 (absolute pinning)

The Dirichlet form on test functions, the Legendre form of the dual Dirichlet norm, and
the fact that a mass one test function of arbitrarily small dual Dirichlet norm exists in a
Greenian window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Distributions

namespace IGBlueprint.Lib.N31_4

variable {U : TopologicalSpace.Opens ℂ}

/-- Partial derivative of `f` along `v` at `z`. -/
def pd (f : ℂ → ℝ) (v z : ℂ) : ℝ := fderiv ℝ f z v

/-- The Dirichlet inner product `(2π)⁻¹ ∫ ∇f·∇g` over the plane. -/
def ip (f g : ℂ → ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ z, (pd f 1 z * pd g 1 z + pd f Complex.I z * pd g Complex.I z)

lemma norm_sq_clm (L : ℂ →L[ℝ] ℝ) : ‖L‖ ^ 2 = L 1 ^ 2 + L Complex.I ^ 2 := by
  set a := (InnerProductSpace.toDual ℝ ℂ).symm L with ha
  have hL : ∀ v, L v = inner ℝ a v := fun v => by
    rw [ha, InnerProductSpace.toDual_symm_apply]
  have hn : ‖L‖ = ‖a‖ := by rw [ha, LinearIsometryEquiv.norm_map]
  rw [hn, hL 1, hL Complex.I, Complex.inner, Complex.inner, Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

lemma clm_eq_zero_of (L : ℂ →L[ℝ] ℝ) (h1 : L 1 = 0) (hI : L Complex.I = 0) : L = 0 := by
  have : ‖L‖ ^ 2 = 0 := by rw [norm_sq_clm, h1, hI]; ring
  exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp this)

section Test

variable (φ : 𝓓(U, ℝ))

lemma contDiff_top : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ : ℂ → ℝ) := φ.contDiff

lemma differentiable : Differentiable ℝ (φ : ℂ → ℝ) :=
  (contDiff_top φ).differentiable (by simp)

lemma continuous_fderiv : Continuous (fderiv ℝ (φ : ℂ → ℝ)) :=
  (contDiff_top φ).continuous_fderiv (by simp)

lemma continuous_pd (v : ℂ) : Continuous (pd φ v) :=
  (continuous_fderiv φ).clm_apply continuous_const

lemma hasCompactSupport_pd (v : ℂ) : HasCompactSupport (pd φ v) :=
  (φ.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) (by simp)

lemma pd_eq_zero_of_notMem (v z : ℂ) (hz : z ∉ (U : Set ℂ)) : pd φ v z = 0 := by
  have : z ∉ tsupport (fderiv ℝ (φ : ℂ → ℝ)) := fun h => hz (φ.tsupport_subset
    (tsupport_fderiv_subset ℝ h))
  simp [pd, image_eq_zero_of_notMem_tsupport this]

lemma integrable_pd_mul (ψ : 𝓓(U, ℝ)) (v w : ℂ) :
    Integrable (fun z => pd φ v z * pd ψ w z) :=
  ((continuous_pd φ v).mul (continuous_pd ψ w)).integrable_of_hasCompactSupport
    ((hasCompactSupport_pd φ v).mul_right)

lemma integrable_ipd (ψ : 𝓓(U, ℝ)) :
    Integrable (fun z => pd φ 1 z * pd ψ 1 z + pd φ Complex.I z * pd ψ Complex.I z) :=
  (integrable_pd_mul φ ψ 1 1).add (integrable_pd_mul φ ψ _ _)

end Test

lemma pd_add (φ ψ : 𝓓(U, ℝ)) (v z : ℂ) : pd ⇑(φ + ψ) v z = pd φ v z + pd ψ v z := by
  simp only [pd, TestFunction.coe_add]
  rw [fderiv_add ((differentiable φ) z) ((differentiable ψ) z)]
  rfl

lemma pd_smul (c : ℝ) (φ : 𝓓(U, ℝ)) (v z : ℂ) : pd ⇑(c • φ) v z = c * pd φ v z := by
  simp only [pd, TestFunction.coe_smul]
  rw [fderiv_const_smul ((differentiable φ) z)]
  rfl

lemma pd_neg (φ : 𝓓(U, ℝ)) (v z : ℂ) : pd ⇑(-φ) v z = - pd φ v z := by
  have : -φ = (-1 : ℝ) • φ := by simp
  rw [this, pd_smul]; ring

lemma pd_sub (φ ψ : 𝓓(U, ℝ)) (v z : ℂ) : pd ⇑(φ - ψ) v z = pd φ v z - pd ψ v z := by
  rw [sub_eq_add_neg, pd_add, pd_neg]; ring

lemma ip_comm (f g : ℂ → ℝ) : ip f g = ip g f := by
  unfold ip; congr 1
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

lemma ip_add_left (φ ψ χ : 𝓓(U, ℝ)) : ip ⇑(φ + ψ) χ = ip φ χ + ip ψ χ := by
  unfold ip
  rw [← mul_add, ← integral_add (integrable_ipd φ χ) (integrable_ipd ψ χ)]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun z => ?_); simp only [pd_add]; ring

lemma ip_smul_left (c : ℝ) (φ χ : 𝓓(U, ℝ)) : ip ⇑(c • φ) χ = c * ip φ χ := by
  unfold ip
  rw [mul_left_comm, ← integral_const_mul (μ := (volume : Measure ℂ)) c]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun z => ?_); simp only [pd_smul]; ring

lemma ip_sub_left (φ ψ χ : 𝓓(U, ℝ)) : ip ⇑(φ - ψ) χ = ip φ χ - ip ψ χ := by
  have : φ - ψ = φ + (-1 : ℝ) • ψ := by simp [sub_eq_add_neg]
  rw [this, ip_add_left, ip_smul_left]; ring

lemma ip_add_right (φ ψ χ : 𝓓(U, ℝ)) : ip χ ⇑(φ + ψ) = ip χ φ + ip χ ψ := by
  rw [ip_comm, ip_add_left, ip_comm φ, ip_comm ψ]

lemma ip_smul_right (c : ℝ) (φ χ : 𝓓(U, ℝ)) : ip χ ⇑(c • φ) = c * ip χ φ := by
  rw [ip_comm, ip_smul_left, ip_comm]

lemma ip_sub_right (φ ψ χ : 𝓓(U, ℝ)) : ip χ ⇑(φ - ψ) = ip χ φ - ip χ ψ := by
  rw [ip_comm, ip_sub_left, ip_comm φ, ip_comm ψ]

lemma ip_self_eq (φ : 𝓓(U, ℝ)) :
    ip φ φ = (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ (φ : ℂ → ℝ) z‖ ^ 2 := by
  unfold ip; congr 1; refine integral_congr_ae (Eventually.of_forall fun z => ?_); beta_reduce; rw [norm_sq_clm]; simp only [pd]; ring

lemma ip_self_nonneg (φ : 𝓓(U, ℝ)) : 0 ≤ ip φ φ := by
  rw [ip_self_eq]
  exact mul_nonneg (by positivity) (integral_nonneg fun z => by positivity)

lemma energy_eq (φ : 𝓓(U, ℝ)) :
    QuantumZipper.dirichletEnergyOn (U : Set ℂ) φ = ip φ φ := by
  rw [ip_self_eq, QuantumZipper.dirichletEnergyOn]
  congr 1
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  have h1 := pd_eq_zero_of_notMem φ 1 z hz
  have hI := pd_eq_zero_of_notMem φ Complex.I z hz
  rw [norm_sq_clm]; simp only [pd] at h1 hI; rw [h1, hI]; ring

lemma eq_zero_of_ip_self (φ : 𝓓(U, ℝ)) (h : ip φ φ = 0) : φ = 0 := by
  have hpos : (0 : ℝ) < (2 * π)⁻¹ := by positivity
  rw [ip_self_eq] at h
  have hint : ∫ z, ‖fderiv ℝ (φ : ℂ → ℝ) z‖ ^ 2 = 0 := by
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hpos.ne'
    · exact h
  have hzero : ∀ z, fderiv ℝ (φ : ℂ → ℝ) z = 0 := by
    by_contra hne
    obtain ⟨z, hz⟩ := not_forall.mp hne
    have hc : Continuous fun z => ‖fderiv ℝ (φ : ℂ → ℝ) z‖ ^ 2 :=
      (continuous_fderiv φ).norm.pow 2
    have hcs : HasCompactSupport fun z => ‖fderiv ℝ (φ : ℂ → ℝ) z‖ ^ 2 :=
      (φ.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => ‖L‖ ^ 2)
        (by simp)
    have := hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) hcs
      (fun z => by positivity) (x := z) (by simpa using hz)
    linarith
  have hconst := is_const_of_fderiv_eq_zero (differentiable φ) hzero
  ext z
  rw [hconst z 0]
  by_contra h0
  have hsupp : Function.support (φ : ℂ → ℝ) = univ := by
    ext w; simp only [Function.mem_support, mem_univ, iff_true]; rw [hconst w 0]; exact h0
  have hcomp : IsCompact (univ : Set ℂ) := by
    have := φ.hasCompactSupport.isCompact
    rw [tsupport, hsupp, closure_univ] at this
    exact this
  exact noncompact_univ ℂ hcomp

/-! ## The Laplacian test function -/

/-- Derivative along `v`, as a map of test functions. -/
def D (v : ℂ) : 𝓓(U, ℝ) →L[ℝ] 𝓓(U, ℝ) := TestFunction.lineDerivCLM ℝ (n := ⊤) (k := ⊤) v

lemma D_apply (v : ℂ) (φ : 𝓓(U, ℝ)) (z : ℂ) : D v φ z = pd φ v z := by
  rw [D, TestFunction.lineDerivCLM_apply_of_le (by simp),
    ((differentiable φ) z).lineDeriv_eq_fderiv]
  rfl

lemma ibp (f g : 𝓓(U, ℝ)) (v : ℂ) :
    ∫ z, f z * pd g v z = - ∫ z, pd f v z * g z := by
  have h1 : Integrable (fun x => fderiv ℝ (f : ℂ → ℝ) x v * g x) :=
    ((continuous_pd f v).mul g.continuous).integrable_of_hasCompactSupport
      ((hasCompactSupport_pd f v).mul_right)
  have h2 : Integrable (fun x => f x * fderiv ℝ (g : ℂ → ℝ) x v) :=
    (f.continuous.mul (continuous_pd g v)).integrable_of_hasCompactSupport
      (f.hasCompactSupport.mul_right)
  have h3 : Integrable (fun x => f x * g x) :=
    (f.continuous.mul g.continuous).integrable_of_hasCompactSupport
      (f.hasCompactSupport.mul_right)
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun x _ => (differentiable f) x) (fun x _ => (differentiable g) x)

lemma integral_pd (g : 𝓓(U, ℝ)) (v : ℂ) : ∫ z, pd g v z = 0 := by
  have h1 : Integrable (fun x => fderiv ℝ (fun _ : ℂ => (1 : ℝ)) x v * g x) := by
    simp
  have h2 : Integrable (fun x => (fun _ : ℂ => (1 : ℝ)) x * fderiv ℝ (g : ℂ → ℝ) x v) := by
    simp only [one_mul]
    exact (continuous_pd g v).integrable_of_hasCompactSupport (hasCompactSupport_pd g v)
  have h3 : Integrable (fun x => (fun _ : ℂ => (1 : ℝ)) x * g x) := by
    simpa using g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun x _ => differentiableAt_const _) (fun x _ => (differentiable g) x)
  simpa [pd] using this

/-- The test function `-(2π)⁻¹ Δχ`. -/
def lap (χ : 𝓓(U, ℝ)) : 𝓓(U, ℝ) :=
  (-(2 * π)⁻¹) • (D 1 (D 1 χ) + D Complex.I (D Complex.I χ))

lemma lap_apply (χ : 𝓓(U, ℝ)) (z : ℂ) :
    lap χ z = -(2 * π)⁻¹ * (pd (D 1 χ) 1 z + pd (D Complex.I χ) Complex.I z) := by
  simp only [lap, TestFunction.coe_smul, TestFunction.coe_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, D_apply]

lemma integral_mul_lap (f χ : 𝓓(U, ℝ)) : ∫ z, f z * lap χ z = ip f χ := by
  have e : ∀ z, f z * lap χ z = -(2 * π)⁻¹ *
      (f z * pd (D 1 χ) 1 z + f z * pd (D Complex.I χ) Complex.I z) := by
    intro z; rw [lap_apply]; ring
  have i1 : Integrable (fun z => f z * pd (D 1 χ) 1 z) :=
    (f.continuous.mul (continuous_pd _ 1)).integrable_of_hasCompactSupport
      (f.hasCompactSupport.mul_right)
  have i2 : Integrable (fun z => f z * pd (D Complex.I χ) Complex.I z) :=
    (f.continuous.mul (continuous_pd _ _)).integrable_of_hasCompactSupport
      (f.hasCompactSupport.mul_right)
  simp_rw [e]
  rw [integral_const_mul, integral_add i1 i2, ibp, ibp, ip]
  simp_rw [D_apply]
  rw [integral_add (integrable_pd_mul f χ 1 1) (integrable_pd_mul f χ _ _)]
  ring

lemma integral_lap (χ : 𝓓(U, ℝ)) : ∫ z, lap χ z = 0 := by
  simp_rw [lap_apply]
  rw [integral_const_mul, integral_add ((continuous_pd _ 1).integrable_of_hasCompactSupport
      (hasCompactSupport_pd _ 1)) ((continuous_pd _ _).integrable_of_hasCompactSupport
      (hasCompactSupport_pd _ _)), integral_pd, integral_pd]
  ring

/-! ## The dual Dirichlet norm and its Legendre form -/

lemma ip_zero_left (g : ℂ → ℝ) : ip (0 : ℂ → ℝ) g = 0 := by
  simp [ip, pd]

lemma mem_zeroSpace (φ : 𝓓(U, ℝ)) : (φ : ℂ → ℝ) ∈ QuantumZipper.zeroSpace (U : Set ℂ) :=
  ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩

/-- The test function of an element of the zero space. -/
def toTest (f : ℂ → ℝ) (hf : f ∈ QuantumZipper.zeroSpace (U : Set ℂ)) : 𝓓(U, ℝ) :=
  ⟨f, hf.1, hf.2.1, hf.2.2⟩

lemma coe_toTest (f : ℂ → ℝ) (hf : f ∈ QuantumZipper.zeroSpace (U : Set ℂ)) :
    ((toTest f hf : 𝓓(U, ℝ)) : ℂ → ℝ) = f := rfl

/-- The squared dual Dirichlet norm on `U`. -/
abbrev Nd (U : TopologicalSpace.Opens ℂ) (μ : Measure ℂ) : ℝ≥0∞ :=
  QuantumZipper.dualNormSq (U : Set ℂ) (QuantumZipper.zeroSpace (U : Set ℂ)) μ

lemma ofReal_le_Nd (μ : Measure ℂ) (χ : 𝓓(U, ℝ)) (hE : 0 < ip χ χ) :
    ENNReal.ofReal ((∫ z, χ z ∂μ) ^ 2 / ip χ χ) ≤ Nd U μ := by
  have hmem : (χ : ℂ → ℝ) ∈ {f ∈ QuantumZipper.zeroSpace (U : Set ℂ) |
      0 < QuantumZipper.dirichletEnergyOn (U : Set ℂ) f} := ⟨mem_zeroSpace χ, by rwa [energy_eq]⟩
  have := le_iSup₂ (f := fun f (_ : f ∈ {f ∈ QuantumZipper.zeroSpace (U : Set ℂ) |
      0 < QuantumZipper.dirichletEnergyOn (U : Set ℂ) f}) =>
        ENNReal.ofReal ((∫ x, f x ∂μ) ^ 2 / QuantumZipper.dirichletEnergyOn (U : Set ℂ) f))
    (χ : ℂ → ℝ) hmem
  unfold Nd QuantumZipper.dualNormSq
  rw [← energy_eq χ]
  exact this

lemma sq_le_Nd (μ : Measure ℂ) (hN : Nd U μ ≠ ⊤) (χ : 𝓓(U, ℝ)) :
    (∫ z, χ z ∂μ) ^ 2 ≤ (Nd U μ).toReal * ip χ χ := by
  rcases (ip_self_nonneg χ).lt_or_eq with hE | hE
  · have h := (ENNReal.ofReal_le_iff_le_toReal hN).mp (ofReal_le_Nd μ χ hE)
    rwa [div_le_iff₀ hE] at h
  · have h0 : χ = 0 := eq_zero_of_ip_self χ hE.symm
    subst h0
    simp [ip_zero_left]

lemma legendre_le_Nd (μ : Measure ℂ) (hN : Nd U μ ≠ ⊤) (χ : 𝓓(U, ℝ)) :
    2 * ∫ z, χ z ∂μ - ip χ χ ≤ (Nd U μ).toReal := by
  rcases (ip_self_nonneg χ).lt_or_eq with hE | hE
  · have h := (ENNReal.ofReal_le_iff_le_toReal hN).mp (ofReal_le_Nd μ χ hE)
    refine le_trans ?_ h
    rw [le_div_iff₀ hE]
    nlinarith [sq_nonneg (∫ z, χ z ∂μ - ip χ χ)]
  · have h0 : χ = 0 := eq_zero_of_ip_self χ hE.symm
    subst h0
    simp [ip_zero_left]

lemma exists_legendre_ge (μ : Measure ℂ) (hN : Nd U μ ≠ ⊤) (x : ℝ) (hx : x < (Nd U μ).toReal) :
    ∃ χ : 𝓓(U, ℝ), x ≤ 2 * ∫ z, χ z ∂μ - ip χ χ := by
  rcases lt_or_ge x 0 with hx0 | hx0
  · exact ⟨0, by simp [ip_zero_left]; linarith⟩
  have h1 : ENNReal.ofReal x < Nd U μ := (ENNReal.ofReal_lt_iff_lt_toReal hx0 hN).mpr hx
  obtain ⟨f, hf⟩ := lt_iSup_iff.mp h1
  obtain ⟨hfm, hf⟩ := lt_iSup_iff.mp hf
  have hlt := (ENNReal.ofReal_lt_ofReal_iff'.mp hf).1
  let χ := toTest f hfm.1
  have hcoe : (χ : ℂ → ℝ) = f := rfl
  have hE : QuantumZipper.dirichletEnergyOn (U : Set ℂ) f = ip f f := by
    rw [← hcoe, energy_eq]
  have hEpos : 0 < ip f f := hE ▸ hfm.2
  refine ⟨((∫ z, f z ∂μ) / ip f f) • χ, ?_⟩
  rw [ip_smul_left, ip_smul_right, TestFunction.coe_smul]
  simp only [Pi.smul_apply, smul_eq_mul, hcoe]
  rw [integral_const_mul]
  rw [hE] at hlt
  have : 2 * ((∫ z, f z ∂μ) / ip f f * ∫ z, f z ∂μ) -
      (∫ z, f z ∂μ) / ip f f * ((∫ z, f z ∂μ) / ip f f * ip f f) =
      (∫ z, f z ∂μ) ^ 2 / ip f f := by
    field_simp; ring
  rw [this]; exact hlt.le

/-! ## Minimization of the Dirichlet functional -/

lemma exists_almost_rep (L : 𝓓(U, ℝ) → ℝ) (Ladd : ∀ f g, L (f + g) = L f + L g)
    (Lsmul : ∀ (c : ℝ) f, L (c • f) = c * L f) (M : ℝ) (hM : 0 ≤ M)
    (hL : ∀ f, L f ^ 2 ≤ M * ip f f) (δ : ℝ) (hδ : 0 < δ) :
    ∃ χ : 𝓓(U, ℝ), ∀ f : 𝓓(U, ℝ), (L f - ip f χ) ^ 2 ≤ δ * ip f f := by
  set J : 𝓓(U, ℝ) → ℝ := fun χ => ip χ χ - 2 * L χ with hJ
  have hbdd : ∀ χ, -M ≤ J χ := by
    intro χ
    have h1 := hL χ
    have h2 := ip_self_nonneg χ
    simp only [hJ]
    nlinarith [sq_nonneg (M - ip χ χ), sq_nonneg (2 * L χ - M - ip χ χ)]
  have hB : BddBelow (range J) := ⟨-M, by rintro _ ⟨χ, rfl⟩; exact hbdd χ⟩
  obtain ⟨_, ⟨χ, rfl⟩, hχ⟩ := exists_lt_of_csInf_lt (range_nonempty J)
    (lt_add_of_pos_right (sInf (range J)) hδ)
  refine ⟨χ, fun f => ?_⟩
  have hge : ∀ t : ℝ, sInf (range J) ≤ J (χ + t • f) := fun t => csInf_le hB ⟨_, rfl⟩
  have hexp : ∀ t : ℝ, J (χ + t • f) =
      J χ + 2 * t * (ip f χ - L f) + t ^ 2 * ip f f := by
    intro t
    simp only [hJ]
    rw [ip_add_left, ip_add_right, ip_add_right, ip_smul_left, ip_smul_left, ip_smul_right,
      ip_smul_right, Ladd, Lsmul, ip_comm χ f]
    ring
  rcases (ip_self_nonneg f).lt_or_eq with hE | hE
  · have h := hge (-(ip f χ - L f) / ip f f)
    rw [hexp] at h
    have key : 2 * (-(ip f χ - L f) / ip f f) * (ip f χ - L f) +
        (-(ip f χ - L f) / ip f f) ^ 2 * ip f f = -((ip f χ - L f) ^ 2 / ip f f) := by
      field_simp; ring
    rw [add_assoc, key] at h
    have : (ip f χ - L f) ^ 2 / ip f f ≤ δ := by linarith
    rw [div_le_iff₀ hE] at this
    nlinarith [this]
  · have h0 : f = 0 := eq_zero_of_ip_self f hE.symm
    subst h0
    have hL0 : L 0 = 0 := by simpa using Lsmul 0 0
    have : ((0 : 𝓓(U, ℝ)) : ℂ → ℝ) = 0 := rfl
    rw [hL0, this, ip_zero_left]
    simp [ip_zero_left]

/-! ## The two halves of a test function -/

section Halves

open QuantumZipper

lemma measurable_pos (φ : 𝓓(U, ℝ)) : Measurable fun z => Real.toNNReal (φ z) :=
  φ.continuous.measurable.real_toNNReal

lemma measurable_neg (φ : 𝓓(U, ℝ)) : Measurable fun z => Real.toNNReal (-φ z) :=
  φ.continuous.measurable.neg.real_toNNReal

lemma integral_testMeasPos (φ : 𝓓(U, ℝ)) (g : ℂ → ℝ) :
    ∫ z, g z ∂(testMeasPos φ) = ∫ z, max (φ z) 0 * g z := by
  have := integral_withDensity_eq_integral_smul (μ := (volume : Measure ℂ)) (measurable_pos φ) g
  simp only [NNReal.smul_def, Real.coe_toNNReal', smul_eq_mul] at this
  exact this

lemma integral_testMeasNeg (φ : 𝓓(U, ℝ)) (g : ℂ → ℝ) :
    ∫ z, g z ∂(testMeasNeg φ) = ∫ z, max (-φ z) 0 * g z := by
  have := integral_withDensity_eq_integral_smul (μ := (volume : Measure ℂ)) (measurable_neg φ) g
  simp only [NNReal.smul_def, Real.coe_toNNReal', smul_eq_mul] at this
  exact this

lemma integrable_testMeasPos (φ χ : 𝓓(U, ℝ)) : Integrable (χ : ℂ → ℝ) (testMeasPos φ) := by
  show Integrable _ ((volume : Measure ℂ).withDensity
    fun z => ((Real.toNNReal (φ z) : ℝ≥0) : ℝ≥0∞))
  rw [integrable_withDensity_iff_integrable_smul (measurable_pos φ)]
  simp only [NNReal.smul_def, Real.coe_toNNReal', smul_eq_mul]
  exact ((φ.continuous.max continuous_const).mul χ.continuous).integrable_of_hasCompactSupport
    (χ.hasCompactSupport.mul_left)

lemma integrable_testMeasNeg (φ χ : 𝓓(U, ℝ)) : Integrable (χ : ℂ → ℝ) (testMeasNeg φ) := by
  show Integrable _ ((volume : Measure ℂ).withDensity
    fun z => ((Real.toNNReal (-φ z) : ℝ≥0) : ℝ≥0∞))
  rw [integrable_withDensity_iff_integrable_smul (measurable_neg φ)]
  simp only [NNReal.smul_def, Real.coe_toNNReal', smul_eq_mul]
  exact ((φ.continuous.neg.max continuous_const).mul χ.continuous).integrable_of_hasCompactSupport
    (χ.hasCompactSupport.mul_left)

lemma integral_mul_eq (φ g : 𝓓(U, ℝ)) :
    ∫ z, g z * φ z = ∫ z, g z ∂(testMeasPos φ) - ∫ z, g z ∂(testMeasNeg φ) := by
  rw [integral_testMeasPos, integral_testMeasNeg, ← integral_sub]
  · congr 1; ext z
    rcases le_total (φ z) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · exact ((φ.continuous.max continuous_const).mul g.continuous).integrable_of_hasCompactSupport
      (g.hasCompactSupport.mul_left)
  · exact ((φ.continuous.neg.max continuous_const).mul g.continuous).integrable_of_hasCompactSupport
      (g.hasCompactSupport.mul_left)

lemma integral_add_test (μ : Measure ℂ) (hμ : ∀ χ : 𝓓(U, ℝ), Integrable (χ : ℂ → ℝ) μ)
    (χ ψ : 𝓓(U, ℝ)) : ∫ z, (χ + ψ) z ∂μ = ∫ z, χ z ∂μ + ∫ z, ψ z ∂μ := by
  simp only [TestFunction.coe_add, Pi.add_apply]
  exact integral_add (hμ χ) (hμ ψ)

lemma integral_sub_test (μ : Measure ℂ) (hμ : ∀ χ : 𝓓(U, ℝ), Integrable (χ : ℂ → ℝ) μ)
    (χ ψ : 𝓓(U, ℝ)) : ∫ z, (χ - ψ) z ∂μ = ∫ z, χ z ∂μ - ∫ z, ψ z ∂μ := by
  simp only [TestFunction.coe_sub, Pi.sub_apply]
  exact integral_sub (hμ χ) (hμ ψ)

lemma Nd_two (μ : Measure ℂ) : Nd U (μ + μ) = 4 * Nd U μ := by
  rw [← two_smul ℝ≥0∞ μ]
  unfold Nd dualNormSq
  simp_rw [ENNReal.mul_iSup]
  refine iSup_congr fun f => iSup_congr fun _ => ?_
  rw [integral_smul_measure, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  simp only [ENNReal.toReal_ofNat, smul_eq_mul]
  ring

lemma Nd_add_le (μ ν : Measure ℂ) (hμ : ∀ χ : 𝓓(U, ℝ), Integrable (χ : ℂ → ℝ) μ)
    (hν : ∀ χ : 𝓓(U, ℝ), Integrable (χ : ℂ → ℝ) ν) :
    Nd U (μ + ν) ≤ 2 * Nd U μ + 2 * Nd U ν := by
  unfold Nd dualNormSq
  refine iSup₂_le fun f hf => ?_
  have hE := hf.2
  have i1 : Integrable f μ := hμ (toTest f hf.1)
  have i2 : Integrable f ν := hν (toTest f hf.1)
  rw [integral_add_measure i1 i2]
  set E := dirichletEnergyOn (U : Set ℂ) f
  set a := ∫ x, f x ∂μ
  set b := ∫ x, f x ∂ν
  calc ENNReal.ofReal ((a + b) ^ 2 / E)
      ≤ ENNReal.ofReal (2 * (a ^ 2 / E) + 2 * (b ^ 2 / E)) := by
        apply ENNReal.ofReal_le_ofReal
        have key : 2 * (a ^ 2 / E) + 2 * (b ^ 2 / E) - (a + b) ^ 2 / E = (a - b) ^ 2 / E := by
          field_simp; ring
        have : 0 ≤ (a - b) ^ 2 / E := div_nonneg (sq_nonneg _) hE.le
        linarith
    _ = 2 * ENNReal.ofReal (a ^ 2 / E) + 2 * ENNReal.ofReal (b ^ 2 / E) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
        simp
    _ ≤ _ := by
        gcongr
        · exact le_iSup₂ (f := fun f (_ : f ∈ {f ∈ zeroSpace (U : Set ℂ) |
            0 < dirichletEnergyOn (U : Set ℂ) f}) =>
              ENNReal.ofReal ((∫ x, f x ∂μ) ^ 2 / dirichletEnergyOn (U : Set ℂ) f)) f hf
        · exact le_iSup₂ (f := fun f (_ : f ∈ {f ∈ zeroSpace (U : Set ℂ) |
            0 < dirichletEnergyOn (U : Set ℂ) f}) =>
              ENNReal.ofReal ((∫ x, f x ∂ν) ^ 2 / dirichletEnergyOn (U : Set ℂ) f)) f hf

lemma cov_eq (φ : 𝓓(U, ℝ)) :
    zeroGFFTestCov (U : Set ℂ) φ φ =
      2 * (Nd U (testMeasPos φ)).toReal + 2 * (Nd U (testMeasNeg φ)).toReal
        - (Nd U (testMeasPos φ + testMeasNeg φ)).toReal := by
  unfold zeroGFFTestCov dualCov
  have h1 := Nd_two (U := U) (testMeasPos φ)
  have h2 := Nd_two (U := U) (testMeasNeg φ)
  unfold Nd at h1 h2 ⊢
  rw [h1, h2, add_comm (testMeasNeg φ) (testMeasPos φ), ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp only [ENNReal.toReal_ofNat]
  ring

lemma cov_le (φ : 𝓓(U, ℝ)) (hp : Nd U (testMeasPos φ) ≠ ⊤) (hn : Nd U (testMeasNeg φ) ≠ ⊤)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : ∀ χ : 𝓓(U, ℝ), (∫ z, χ z * φ z) ^ 2 ≤ δ * ip χ χ) :
    zeroGFFTestCov (U : Set ℂ) φ φ ≤ δ := by
  have hip := integrable_testMeasPos φ
  have hin := integrable_testMeasNeg φ
  have hC : Nd U (testMeasPos φ + testMeasNeg φ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (Nd_add_le _ _ hip hin)
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) hp,
      ENNReal.mul_ne_top (by simp) hn⟩
  rw [cov_eq]
  set A := (Nd U (testMeasPos φ)).toReal
  set B := (Nd U (testMeasNeg φ)).toReal
  set C := (Nd U (testMeasPos φ + testMeasNeg φ)).toReal
  suffices h : 2 * A + 2 * B ≤ C + δ by linarith
  by_contra hcon
  push Not at hcon
  set ε := (2 * A + 2 * B - C - δ) / 8 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨χ, hχ⟩ := exists_legendre_ge (testMeasPos φ) hp (A - ε) (by linarith)
  obtain ⟨ψ, hψ⟩ := exists_legendre_ge (testMeasNeg φ) hn (B - ε) (by linarith)
  have h1 := legendre_le_Nd (testMeasPos φ + testMeasNeg φ) hC (χ + ψ)
  rw [integral_add_measure (hip _) (hin _), integral_add_test _ hip, integral_add_test _ hin] at h1
  have h2 := hδ (χ - ψ)
  rw [integral_mul_eq, integral_sub_test _ hip, integral_sub_test _ hin] at h2
  have hE : ip ⇑(χ + ψ) ⇑(χ + ψ) + ip ⇑(χ - ψ) ⇑(χ - ψ) = 2 * ip χ χ + 2 * ip ψ ψ := by
    rw [ip_add_left, ip_add_right, ip_add_right, ip_sub_left, ip_sub_right, ip_sub_right,
      ip_comm ψ χ]
    ring
  have hEm := ip_self_nonneg (χ - ψ)
  change _ ≤ C at h1
  set a := ∫ z, χ z ∂(testMeasPos φ) - ∫ z, ψ z ∂(testMeasPos φ) -
    (∫ z, χ z ∂(testMeasNeg φ) - ∫ z, ψ z ∂(testMeasNeg φ))
  have h4 : 2 * a - ip ⇑(χ - ψ) ⇑(χ - ψ) ≤ δ := by
    nlinarith [sq_nonneg (a - δ), sq_nonneg (δ - ip ⇑(χ - ψ) ⇑(χ - ψ)),
      sq_nonneg (2 * a - δ - ip ⇑(χ - ψ) ⇑(χ - ψ))]
  linarith

end Halves

/-! ## A mass one test function of small dual norm -/

section Small

open QuantumZipper

lemma exists_small (hadm : ∀ φ : 𝓓(U, ℝ), Nd U (testMeasPos φ) ≠ ⊤ ∧ Nd U (testMeasNeg φ) ≠ ⊤)
    (φ0 : 𝓓(U, ℝ)) (h1 : ∫ z, φ0 z = 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ φ : 𝓓(U, ℝ), ∫ z, φ z = 1 ∧ zeroGFFTestCov (U : Set ℂ) φ φ ≤ δ := by
  have hint : ∀ f : 𝓓(U, ℝ), Integrable (fun z => f z * φ0 z) := fun f =>
    (f.continuous.mul φ0.continuous).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  set L : 𝓓(U, ℝ) → ℝ := fun f => ∫ z, f z * φ0 z with hL
  have Ladd : ∀ f g, L (f + g) = L f + L g := by
    intro f g
    simp only [hL, TestFunction.coe_add, Pi.add_apply, add_mul]
    exact integral_add (hint f) (hint g)
  have Lsmul : ∀ (c : ℝ) f, L (c • f) = c * L f := by
    intro c f
    simp only [hL, TestFunction.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul c _
  set M := 2 * ((Nd U (testMeasPos φ0)).toReal + (Nd U (testMeasNeg φ0)).toReal) with hMdef
  have hM : 0 ≤ M := by positivity
  have hLb : ∀ f, L f ^ 2 ≤ M * ip f f := by
    intro f
    have e := integral_mul_eq φ0 f
    have a1 := sq_le_Nd _ (hadm φ0).1 f
    have a2 := sq_le_Nd _ (hadm φ0).2 f
    simp only [hL]
    rw [e, hMdef]
    nlinarith [sq_nonneg (∫ z, f z ∂testMeasPos φ0 + ∫ z, f z ∂testMeasNeg φ0)]
  obtain ⟨χ, hχ⟩ := exists_almost_rep L Ladd Lsmul M hM hLb δ hδ
  refine ⟨φ0 - lap χ, ?_, ?_⟩
  · simp only [TestFunction.coe_sub, Pi.sub_apply]
    rw [integral_sub (φ0.continuous.integrable_of_hasCompactSupport φ0.hasCompactSupport)
      ((lap χ).continuous.integrable_of_hasCompactSupport (lap χ).hasCompactSupport), h1,
      integral_lap]
    ring
  · refine cov_le _ (hadm _).1 (hadm _).2 δ hδ.le fun f => ?_
    have : ∫ z, f z * (φ0 - lap χ) z = L f - ip f χ := by
      have i2 : Integrable (fun z => f z * lap χ z) :=
        (f.continuous.mul (lap χ).continuous).integrable_of_hasCompactSupport
          f.hasCompactSupport.mul_right
      simp only [TestFunction.coe_sub, Pi.sub_apply, mul_sub, hL]
      rw [integral_sub (hint f) i2, integral_mul_lap]
    rw [this]
    exact hχ f

lemma exists_mass_one (hU : (U : Set ℂ).Nonempty) : ∃ φ : 𝓓(U, ℝ), ∫ z, φ z = 1 := by
  obtain ⟨z0, hz0⟩ := hU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp U.isOpen z0 hz0
  let b : ContDiffBump z0 := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsub : tsupport (b.normed volume) ⊆ (U : Set ℂ) := by
    rw [b.tsupport_normed_eq]
    exact (Metric.closedBall_subset_ball (by simp only [b]; linarith)).trans hball
  exact ⟨⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, hsub⟩,
    b.integral_normed (μ := volume)⟩

end Small

/-! ## The pinning statement -/

lemma regular_const (c : ℝ) (φ : 𝓓(U, ℝ)) : regular U (fun _ => c) φ = c * ∫ z, φ z := by
  have hex : ∃ k : Fld U, ∀ ψ : Test U, k ψ = ∫ z, (fun _ : ℂ => c) z * ψ z := by
    refine ⟨Distribution.ofFun U (fun _ : ℂ => c) volume ⊤, fun ψ => ?_⟩
    rw [Distribution.ofFun_apply (locallyIntegrableOn_const c)]
    simp only [smul_eq_mul, mul_comm]
  have := Classical.epsilon_spec hex φ
  rw [regular, this]
  exact integral_const_mul c _

lemma shift_zero (k : Fld U) : shift k 0 = k := by
  have : regular U (fun _ => (0 : ℝ)) = 0 := by
    ext φ
    rw [regular_const]
    simp
  rw [shift, this, add_zero]

theorem pinning {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (m : ℂ → ℝ)
    (hu : properMean U m) (h g : Ω → Fld U) (hh : GFF P h m) (hg : GFF P g m)
    (hc : ∀ᵐ x ∂P, ∃ c, h x = shift (g x) c) :
    h =ᵐ[P] g := by
  classical
  have := hh.1
  set Xh : 𝓓(U, ℝ) → Ω → ℝ := fun φ ω => h ω φ - ∫ z, m z * φ z with hXh
  set Xg : 𝓓(U, ℝ) → Ω → ℝ := fun φ ω => g ω φ - ∫ z, m z * φ z with hXg
  have ph : LQGMetric.IsZBGFFProcess U Xh P := hh.2.2
  have pg : LQGMetric.IsZBGFFProcess U Xg P := hg.2.2
  obtain ⟨φ0, hφ0⟩ := exists_mass_one (U := U) hu.1.1
  have hadm : ∀ φ : 𝓓(U, ℝ), Nd U (QuantumZipper.testMeasPos φ) ≠ ⊤ ∧
      Nd U (QuantumZipper.testMeasNeg φ) ≠ ⊤ := fun φ =>
    ⟨(hu.1.2 φ).1.2.2.ne, (hu.1.2 φ).2.2.2.ne⟩
  let C : Ω → ℝ := fun ω => if H : ∃ c, h ω = shift (g ω) c then H.choose else 0
  have hC : ∀ᵐ ω ∂P, h ω = shift (g ω) (C ω) := by
    filter_upwards [hc] with ω H
    simp only [C, dif_pos H]
    exact H.choose_spec
  have key : ∀ φ : 𝓓(U, ℝ), ∀ᵐ ω ∂P, Xh φ ω - Xg φ ω = C ω * ∫ z, φ z := by
    intro φ
    filter_upwards [hC] with ω H
    simp only [hXh, hXg]
    rw [H, shift]
    have : (g ω + regular U fun _ => C ω) φ = g ω φ + regular U (fun _ => C ω) φ := rfl
    rw [this, regular_const]
    ring
  have hL2h : ∀ φ, MemLp (Xh φ) 2 P := fun φ => (ph.gaussian.hasGaussianLaw_eval φ).memLp_two
  have hL2g : ∀ φ, MemLp (Xg φ) 2 P := fun φ => (pg.gaussian.hasGaussianLaw_eval φ).memLp_two
  have hvar : ∀ (X : 𝓓(U, ℝ) → Ω → ℝ), LQGMetric.IsZBGFFProcess U X P → ∀ φ,
      ∫ ω, X φ ω ^ 2 ∂P = QuantumZipper.zeroGFFTestCov (U : Set ℂ) φ φ := by
    intro X hX φ
    rw [← hX.covariance_eq φ φ, covariance_self (hX.measurable φ).aemeasurable,
      variance_of_integral_eq_zero (hX.measurable φ).aemeasurable (hX.centered φ)]
  set a := ∫ ω, (Xh φ0 ω - Xg φ0 ω) ^ 2 ∂P with ha
  have hbound : ∀ δ : ℝ, 0 < δ → a ≤ 4 * δ := by
    intro δ hδ
    obtain ⟨φ, hφ1, hφδ⟩ := exists_small hadm φ0 hφ0 δ hδ
    have heq : a = ∫ ω, (Xh φ ω - Xg φ ω) ^ 2 ∂P := by
      rw [ha]
      refine integral_congr_ae ?_
      filter_upwards [key φ0, key φ] with ω h1 h2
      rw [h1, h2, hφ0, hφ1]
    rw [heq]
    calc ∫ ω, (Xh φ ω - Xg φ ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * Xh φ ω ^ 2 + 2 * Xg φ ω ^ 2) ∂P := by
          refine integral_mono ((hL2h φ).sub (hL2g φ)).integrable_sq
            (((hL2h φ).integrable_sq.const_mul 2).add ((hL2g φ).integrable_sq.const_mul 2))
            fun ω => ?_
          nlinarith [sq_nonneg (Xh φ ω + Xg φ ω)]
      _ = 2 * ∫ ω, Xh φ ω ^ 2 ∂P + 2 * ∫ ω, Xg φ ω ^ 2 ∂P := by
          rw [integral_add ((hL2h φ).integrable_sq.const_mul 2)
            ((hL2g φ).integrable_sq.const_mul 2), integral_const_mul, integral_const_mul]
      _ ≤ 4 * δ := by
          rw [hvar Xh ph φ, hvar Xg pg φ]
          linarith
  have hint : Integrable (fun ω => (Xh φ0 ω - Xg φ0 ω) ^ 2) P :=
    ((hL2h φ0).sub (hL2g φ0)).integrable_sq
  have ha0 : a = 0 := by
    have hnn : 0 ≤ a := integral_nonneg fun ω => sq_nonneg _
    by_contra hne
    have hpos : 0 < a := lt_of_le_of_ne hnn (Ne.symm hne)
    have := hbound (a / 8) (by positivity)
    linarith
  have hY := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hint).mp ha0
  filter_upwards [hC, hY, key φ0] with ω h1 h2 h3
  have hC0 : C ω = 0 := by
    have : (Xh φ0 ω - Xg φ0 ω) ^ 2 = 0 := h2
    rw [h3, hφ0, mul_one] at this
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  rw [h1, hC0, shift_zero]

end IGBlueprint.Lib.N31_4
