import IGBlueprint.Lib.N2_2PTest2

/-!
# Node 2.2, item 7: the projection test from a Gaussian conditional law

Let `G` be a σ-algebra and suppose that, given `G`, the field `h` is Gaussian with mean `M` and covariance the Green
form of a random open `A ⊆ ℍ` on which `M` is harmonic; let `m` have a harmonic distribution on `ℍ`. Then
`ProjectionTest P G h m A` holds (`projectionTest_of`).

For tests `v₁, …, vₙ` orthonormal in the Dirichlet pairing and supported in `A`, the coefficients are
`Xᵢ = h(−Δvᵢ/2π)` and, at a test `φ`, `Σ uᵢXᵢ + R(φ) = h(Ψ_u φ)` with `R` the remainder and
`Ψ_u φ = Σ (uᵢ − ∫vᵢφ)(−Δvᵢ/2π) + φ` (`sum_add_remainder`). On `{supp vᵢ ⊆ A}` the conditional
characteristic function factorises: `E[e^{ih(Ψ_u φ)} | G] = e^{−|u|²/2} E[e^{ih(Ψ_0 φ)} | G]`
(`charGaussian_psi`, by `norm_sq_shift`). On the `G`-event where this holds at `±u` and every rational test,
the characteristic functions of `R` under `1_B e^{±iθ} dP` and `e^{−|u|²/2} 1_B dP` agree (`B ∈ G`), so
`∫_{B ∩ {R ∈ C}} e^{iθ} = e^{−|u|²/2} P(B ∩ {R ∈ C})` (`setIntegral_cis_eq`); a π-λ argument over
`G ⊔ σ(R)` gives the conditional expectation.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory Complex
open scoped ENNReal NNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint QuantumZipper InteractingSLE LQGMetric InteractingSLE.LocalSets QuantumZipper.K3

section Algebra

variable {n : ℕ} (v : Fin n → HTest) (m : ℂ → ℝ)

/-- The test `Σ (uᵢ − ∫vᵢφ)(−Δvᵢ/2π) + φ`. -/
def psiT (u : Fin n → ℝ) (φ : HTest) : HTest :=
  ∑ i, (u i - regular hWin (v i) φ) • dirTest (v i) + φ

theorem tsupport_test (φ : HTest) : tsupport (φ : ℂ → ℝ) ⊆ H := φ.tsupport_subset

theorem coefficients_eq (hmh : IsHarmonicDistOn (regular hWin m) H) (T : HField) (i : Fin n) :
    coefficients v m T i = T (dirTest (v i)) := by
  rw [coefficients, ContinuousLinearMap.sub_apply,
    dirTest_eq_zero_of_harmonic isOpen_H subset_rfl hmh (tsupport_test (v i)), sub_zero]

theorem sum_add_remainder (hmh : IsHarmonicDistOn (regular hWin m) H) (T : HField) (u : Fin n → ℝ)
    (φ : HTest) : ∑ i, u i * coefficients v m T i + remainder v m T φ = T (psiT v u φ) := by
  simp only [remainder, psiT, coefficients_eq v m hmh, map_add, map_sum, map_smul, smul_eq_mul,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm (T φ), ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem remainder_eq (hmh : IsHarmonicDistOn (regular hWin m) H) (T : HField) (φ : HTest) :
    remainder v m T φ = T (psiT v 0 φ) := by
  rw [← sum_add_remainder v m hmh T 0 φ]
  simp

/-- **The factorisation of the conditional characteristic function** on `{supp vᵢ ⊆ V}`. -/
theorem charGaussian_psi {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ H) {T : HField} (hT : IsHarmonicDistOn T V)
    (hv : OrthonormalTests v) (hsupp : ∀ i, tsupport (v i : ℂ → ℝ) ⊆ V) (u : Fin n → ℝ) (φ : HTest) :
    charGaussian (T (psiT v u φ)) (greenCov V (psiT v u φ) (psiT v u φ)) =
      (Real.exp (-(∑ i, u i ^ 2) / 2) : ℂ) *
        charGaussian (T (psiT v 0 φ)) (greenCov V (psiT v 0 φ) (psiT v 0 φ)) := by
  have hTa : ∀ i, T (dirTest (v i)) = 0 := fun i => dirTest_eq_zero_of_harmonic hV hVH hT (hsupp i)
  have hTpsi : ∀ u' : Fin n → ℝ, T (psiT v u' φ) = T φ := fun u' => by
    simp [psiT, map_add, map_sum, map_smul, hTa]
  set g : Fin n → GradSpace V := fun i => covL hV hVH (dirTest (v i)) with hg
  set y : GradSpace V := covL hV hVH φ with hy
  have hβ : ∀ i, regular hWin (v i) φ = ⟪g i, y⟫ := fun i => by
    show _ = ⟪covL hV hVH (dirTest (v i)), covL hV hVH φ⟫
    rw [covL_apply, covL_apply, inner_covVec_dirTest_left hV hVH (hsupp i), regular_test]
  have hgg : ∀ i j, ⟪g i, g j⟫ = if i = j then 1 else 0 := fun i j => by
    show ⟪covL hV hVH (dirTest (v i)), covL hV hVH (dirTest (v j))⟫ = _
    rw [covL_apply, covL_apply, inner_covVec_dirTest hV hVH (hsupp i) (hsupp j)]
    exact hv i j
  have hcov : ∀ u' : Fin n → ℝ,
      greenCov V (psiT v u' φ) (psiT v u' φ) = ‖∑ i, (u' i - ⟪g i, y⟫) • g i + y‖ ^ 2 := fun u' => by
    rw [greenCov_eq_inner hV hVH, real_inner_self_eq_norm_sq]
    simp only [psiT, hβ, map_add, map_sum, map_smul, hg, hy]
  rw [hTpsi, hTpsi, hcov u, hcov 0, norm_sq_shift hgg y u]
  simp only [charGaussian, Pi.zero_apply]
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end Algebra

/- `G` is declared before the ambient instance so that the ambient one is used by default. -/
variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]

theorem condExp_cexp_mul_indicator_eq {P : Measure Ω} [IsFiniteMeasure P]
    (hG : G ≤ mΩ) {f g : Ω → ℂ} (hf : Integrable f P) (hg : Integrable g P) {c : ℂ} {B : Set Ω}
    (hB : MeasurableSet[G] B) (hfg : ∀ ω ∈ B, P[f | G] ω = c * P[g | G] ω) :
    ∫ ω in B, f ω ∂P = c * ∫ ω in B, g ω ∂P := by
  rw [← setIntegral_condExp hG hf hB, ← setIntegral_condExp hG hg hB, ← integral_const_mul]
  exact setIntegral_congr_fun (hG _ hB) hfg

/-- **The projection test from a Gaussian conditional law.** -/
theorem projectionTest_of {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    {h : Ω → HField} (hh : Measurable h) {M : Ω → HField} {A : Ω → Set ℂ} {m : ℂ → ℝ}
    (hmh : IsHarmonicDistOn (regular hWin m) H)
    (hgood : ∀ᵐ ω ∂P, IsOpen (A ω) ∧ A ω ⊆ H ∧ IsHarmonicDistOn (M ω) (A ω))
    (hcf : ∀ φ : HTest, P[fun ω => cexp (I * (h ω φ : ℂ)) | G] =ᵐ[P]
      fun ω => charGaussian (M ω φ) (greenCov (A ω) φ φ)) :
    ProjectionTest P G h m A := by
  intro n v hv u
  dsimp only
  set R : Ω → HField := fun ω => remainder v m (h ω) with hRdef
  have hRo : remainder v m ∘ h = R := rfl
  rw [hRo]
  set θ : Ω → ℝ := fun ω => ∑ i, u i * coefficients v m (h ω) i with hθdef
  set c : ℝ := Real.exp (-(∑ i, u i ^ 2) / 2) with hcdef
  set Fu : (Fin n → ℝ) → HTest → Ω → ℂ := fun u' φ ω => cexp (I * (h ω (psiT v u' φ) : ℂ)) with hFu
  have hRφ : ∀ ω φ, R ω φ = h ω (psiT v 0 φ) := fun ω φ => remainder_eq v m hmh (h ω) φ
  have hRm : Measurable R := measurable_distOn_iff.2 fun φ => by
    simp_rw [hRφ]
    exact (measurable_distOn_apply _).comp hh
  have hcm : ∀ i, Measurable fun ω => coefficients v m (h ω) i := fun i => by
    simp_rw [coefficients_eq v m hmh]
    exact (measurable_distOn_apply _).comp hh
  have hθm : Measurable θ := Finset.measurable_sum _ fun i _ => (hcm i).const_mul _
  have hFm : ∀ u' φ, Measurable (Fu u' φ) := fun u' φ => measurable_cexpI hh _
  have hFi : ∀ u' φ, Integrable (Fu u' φ) P := fun u' φ => by
    refine (integrable_cexp_I (μ := P) ((measurable_distOn_apply (psiT v u' φ)).comp hh)).congr
      (Eventually.of_forall fun ω => ?_)
    simp only [Fu, Function.comp, mul_comm]
  -- the products
  have hprod : ∀ (u' : Fin n → ℝ) (φ : HTest) ω,
      cexp (((∑ i, u' i * coefficients v m (h ω) i : ℝ) : ℂ) * I) * cexp (I * (R ω φ : ℂ)) = Fu u' φ ω :=
    fun u' φ ω => by
      rw [← Complex.exp_add, hFu]
      simp only
      rw [← sum_add_remainder v m hmh (h ω) u' φ]
      congr 1
      push_cast
      ring
  have hE0 : ∀ φ ω, cexp (I * (R ω φ : ℂ)) = Fu 0 φ ω := fun φ ω => by
    simp only [Fu, hRφ]
  -- the good event
  set S : Set Ω := {ω | ∀ p : RatIdx, P[Fu u (ratTest p) | G] ω = c * P[Fu 0 (ratTest p) | G] ω ∧
    P[Fu (-u) (ratTest p) | G] ω = c * P[Fu 0 (ratTest p) | G] ω} with hSdef
  have hSm : MeasurableSet[G] S := by
    rw [hSdef, setOf_forall]
    refine MeasurableSet.iInter fun p => ?_
    refine (measurableSet_eq_fun stronglyMeasurable_condExp.measurable
      (stronglyMeasurable_condExp.measurable.const_mul _)).inter
      (measurableSet_eq_fun stronglyMeasurable_condExp.measurable
        (stronglyMeasurable_condExp.measurable.const_mul _))
  have hSae : ∀ᵐ ω ∂P, (∀ i, tsupport (v i : ℂ → ℝ) ⊆ A ω) → ω ∈ S := by
    have h1 := ae_all_iff.2 fun p : RatIdx => hcf (psiT v u (ratTest p))
    have h2 := ae_all_iff.2 fun p : RatIdx => hcf (psiT v (-u) (ratTest p))
    have h3 := ae_all_iff.2 fun p : RatIdx => hcf (psiT v 0 (ratTest p))
    filter_upwards [hgood, h1, h2, h3] with ω hg e1 e2 e3 hsupp p
    have k1 := charGaussian_psi v hg.1 hg.2.1 hg.2.2 hv hsupp u (ratTest p)
    have k2 := charGaussian_psi v hg.1 hg.2.1 hg.2.2 hv hsupp (-u) (ratTest p)
    simp only [Pi.neg_apply, neg_sq] at k2
    refine ⟨?_, ?_⟩
    · rw [e1 p, e3 p, k1]
    · rw [e2 p, e3 p, k2]
  -- the integrals over `G`-events inside `S`
  have hJ : G ⊔ MeasurableSpace.comap R inferInstance ≤ mΩ := sup_le hG hRm.comap_le
  have hbasic : ∀ B C, MeasurableSet[G] B → MeasurableSet C →
      ∫ ω in (B ∩ R ⁻¹' C) ∩ S, (cexp ((θ ω : ℂ) * I) - c) ∂P = 0 := by
    intro B C hB hC
    have hB' : MeasurableSet[G] (B ∩ S) := hB.inter hSm
    have hp : ∀ p : RatIdx, ∫ ω, cexp ((θ ω : ℂ) * I) * cexp (I * (R ω (ratTest p) : ℂ)) ∂P.restrict (B ∩ S) =
        c * ∫ ω, cexp (I * (R ω (ratTest p) : ℂ)) ∂P.restrict (B ∩ S) := fun p => by
      simp_rw [hθdef, hprod, hE0]
      exact condExp_cexp_mul_indicator_eq hG (hFi _ _) (hFi _ _) hB' fun ω hω => (hω.2 p).1
    have hm : ∀ p : RatIdx, ∫ ω, cexp ((-θ ω : ℝ) * I) * cexp (I * (R ω (ratTest p) : ℂ)) ∂P.restrict (B ∩ S) =
        c * ∫ ω, cexp (I * (R ω (ratTest p) : ℂ)) ∂P.restrict (B ∩ S) := fun p => by
      have e : ∀ ω, -θ ω = ∑ i, (-u) i * coefficients v m (h ω) i := fun ω => by
        simp only [hθdef, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      simp_rw [e, hprod, hE0]
      exact condExp_cexp_mul_indicator_eq hG (hFi _ _) (hFi _ _) hB' fun ω hω => (hω.2 p).2
    have key := setIntegral_cis_eq (μ := P.restrict (B ∩ S)) hRm hθm (Real.exp_nonneg _) hp hm hC
    have hset : (B ∩ R ⁻¹' C) ∩ S = R ⁻¹' C ∩ (B ∩ S) := by
      ext ω
      simp only [mem_inter_iff, mem_preimage]
      tauto
    rw [hset, ← Measure.restrict_restrict (hRm hC), integral_sub, key, setIntegral_const]
    · rw [Complex.real_smul]
      ring
    · exact (integrable_cexp_I hθm).restrict
    · exact integrable_const _
  have hclaim : ∀ E, MeasurableSet[G ⊔ MeasurableSpace.comap R inferInstance] E →
      ∫ ω in E ∩ S, (cexp ((θ ω : ℂ) * I) - c) ∂P = 0 := by
    have hint : Integrable (fun ω => cexp ((θ ω : ℂ) * I) - c) P :=
      (integrable_cexp_I hθm).sub (integrable_const _)
    have hgen : G ⊔ MeasurableSpace.comap R inferInstance = MeasurableSpace.generateFrom
        {E | ∃ B C, MeasurableSet[G] B ∧ MeasurableSet C ∧ E = B ∩ R ⁻¹' C} := by
      refine le_antisymm (sup_le (fun B hB => ?_) (fun E hE => ?_)) (MeasurableSpace.generateFrom_le ?_)
      · exact MeasurableSpace.measurableSet_generateFrom ⟨B, univ, hB, MeasurableSet.univ, by simp⟩
      · obtain ⟨C, hC, rfl⟩ := hE
        exact MeasurableSpace.measurableSet_generateFrom ⟨univ, C, MeasurableSet.univ, hC, by simp⟩
      · rintro _ ⟨B, C, hB, hC, rfl⟩
        exact (le_sup_left (a := G) _ hB).inter (le_sup_right (b := MeasurableSpace.comap R inferInstance) _
          ⟨C, hC, rfl⟩)
    have hpi : IsPiSystem {E | ∃ B C, MeasurableSet[G] B ∧ MeasurableSet C ∧ E = B ∩ R ⁻¹' C} := by
      rintro _ ⟨B₁, C₁, hB₁, hC₁, rfl⟩ _ ⟨B₂, C₂, hB₂, hC₂, rfl⟩ _
      refine ⟨B₁ ∩ B₂, C₁ ∩ C₂, hB₁.inter hB₂, hC₁.inter hC₂, ?_⟩
      ext ω
      simp only [mem_inter_iff, mem_preimage]
      tauto
    have hS0 : ∫ ω in S, (cexp ((θ ω : ℂ) * I) - c) ∂P = 0 := by
      have := hbasic univ univ MeasurableSet.univ MeasurableSet.univ
      simpa using this
    intro E hE
    refine MeasurableSpace.induction_on_inter (m := G ⊔ MeasurableSpace.comap R inferInstance)
      (C := fun E _ => ∫ ω in E ∩ S, (cexp ((θ ω : ℂ) * I) - c) ∂P = 0) hgen hpi ?_ ?_ ?_ ?_ E hE
    · simp
    · rintro _ ⟨B, C, hB, hC, rfl⟩
      exact hbasic B C hB hC
    · intro t ht h0
      have htm : MeasurableSet t := hJ _ ht
      have := integral_inter_add_sdiff (μ := P) (s := S) (f := fun ω => cexp ((θ ω : ℂ) * I) - c) htm
        hint.integrableOn
      rw [inter_comm S t, h0, zero_add, hS0] at this
      rw [show tᶜ ∩ S = S \ t by ext ω; simp [and_comm]]
      exact this
    · intro f hdisj hfm hf
      have hfm' : ∀ i, MeasurableSet (f i ∩ S) := fun i => (hJ _ (hfm i)).inter (hG _ hSm)
      rw [iUnion_inter, integral_iUnion hfm' (fun i j hij => (hdisj hij).mono inter_subset_left
        inter_subset_left) hint.integrableOn]
      simp [hf]
  -- the conditional expectation
  set g : Ω → ℂ := S.indicator fun ω => cexp ((θ ω : ℂ) * I) - c with hgdef
  have hSJ : MeasurableSet[G ⊔ MeasurableSpace.comap R inferInstance] S := le_sup_left (a := G) _ hSm
  have hint : Integrable (fun ω => cexp ((θ ω : ℂ) * I) - c) P :=
    (integrable_cexp_I hθm).sub (integrable_const _)
  have hg0 : (0 : Ω → ℂ) =ᵐ[P] P[g | G ⊔ MeasurableSpace.comap R inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hJ (hint.indicator (hG _ hSm))
      (fun _ _ _ => integrableOn_zero) (fun E hE _ => ?_) aestronglyMeasurable_zero
    rw [hgdef, setIntegral_indicator (hG _ hSm), hclaim E hE]
    simp
  have hind := condExp_indicator (m := G ⊔ MeasurableSpace.comap R inferInstance) hint hSJ
  have hsub := condExp_sub (m := G ⊔ MeasurableSpace.comap R inferInstance) (integrable_cexp_I (μ := P) hθm)
    (integrable_const (c : ℂ))
  rw [condExp_const hJ] at hsub
  filter_upwards [hSae, hg0, hind, hsub] with ω hS h0 hi hs hsupp
  have hω : ω ∈ S := hS hsupp
  rw [← hgdef] at hi
  rw [hi, indicator_of_mem hω, Pi.zero_apply] at h0
  have h0' : (0 : ℂ) = P[fun ω => cexp ((θ ω : ℂ) * I) | G ⊔ MeasurableSpace.comap R inferInstance] ω - c :=
    h0.trans hs
  have e : P[fun ω => cexp ((θ ω : ℂ) * I) | G ⊔ MeasurableSpace.comap R inferInstance] ω = c :=
    (sub_eq_zero.1 h0'.symm)
  refine e.trans ?_
  simp only [charGaussian, hcdef]
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

end IGBlueprint.Lib.N2_2Integrand
