import IGBlueprint.Lib.N42_1FinSplit

/-!
# Node 42.1: conditioning a field on a record read in one component

**`char_part`**: let `h` have Gaussian characters with the Green variance of `D ∪ U`, and let `r` be a
record of a field `Y` read from the tests in `U`. If given `r` every test in `U` has a Gaussian
character with the Green variance of an open `W ⊆ U` (random), then given `r` every test on the half
plane has a Gaussian character with the Green variance of `D ∪ W`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N4_5L IGBlueprint.Lib.N2_2Integrand

variable {Ω : Type} {𝓡 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ]
  {D U V : Set ℂ} {h Y : Ω → HField}

/-- The joint characters of the remainder and of a test in `U`. -/
theorem char_rem (hG : GaussOn κ (D ∪ U) h) (hh : Measurable h) (hD : IsOpen D) (hU : IsOpen U)
    (hd : Disjoint D U) (hH : D ∪ U ⊆ IGBlueprint.H) {φ : HTest} {ψ : ℕ → HTest}
    (hs : ∀ j, tsupport (ψ j : ℂ → ℝ) ⊆ U)
    (hl : Tendsto (fun j => gc U (φ - ψ j) (φ - ψ j)) atTop (𝓝 0)) {Ξ : Ω → ℝ} (hΞ : MemLp Ξ 2 κ)
    (hlim : Tendsto (fun j => eLpNorm (ctr κ h (ψ j) - Ξ) 2 κ) atTop (𝓝 0)) (s : ℝ) (χ : HTest)
    (hχ : tsupport (χ : ℂ → ℝ) ⊆ U) :
    ∫ ω, cis (s * (ctr κ h φ ω - Ξ ω) + h ω χ) ∂κ =
      charGaussian (∫ ω, h ω χ ∂κ) (s ^ 2 * gc D φ φ + gc (D ∪ U) χ χ) := by
  have hV := hD.union hU
  have hUH := subset_union_right.trans hH
  have hDH := subset_union_left.trans hH
  set G : ℕ → Ω → ℝ := fun j ω => s * (ctr κ h φ ω - ctr κ h (ψ j) ω) + h ω χ with hGdef
  have hGm : ∀ j, MemLp (G j) 2 κ := fun j =>
    (((ctr_memLp hG hh hV hH φ).sub (ctr_memLp hG hh hV hH (ψ j))).const_mul s).add
      (hG.memLp hh hV hH χ)
  have hGm' : MemLp (fun ω => s * (ctr κ h φ ω - Ξ ω) + h ω χ) 2 κ :=
    (((ctr_memLp hG hh hV hH φ).sub hΞ).const_mul s).add (hG.memLp hh hV hH χ)
  have hL : Tendsto (fun j => eLpNorm (G j - fun ω => s * (ctr κ h φ ω - Ξ ω) + h ω χ) 2 κ) atTop
      (𝓝 0) := by
    have e : ∀ j, (G j - fun ω => s * (ctr κ h φ ω - Ξ ω) + h ω χ) =
        (-s) • (ctr κ h (ψ j) - Ξ) := fun j => by
      funext ω
      simp only [hGdef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [e, eLpNorm_const_smul]
    simpa using ENNReal.Tendsto.const_mul hlim (Or.inr (by simp))
  refine tendsto_nhds_unique (tendsto_integral_cis hGm hGm' hL) ?_
  have hval : ∀ j, ∫ ω, cis (G j ω) ∂κ = charGaussian (∫ ω, h ω χ ∂κ)
      (s ^ 2 * (gc D φ φ + gc U (φ - ψ j) (φ - ψ j)) + 2 * s * gc U (φ - ψ j) χ +
        gc (D ∪ U) χ χ) := fun j => by
    have hint : ∀ a : HTest, Integrable (fun ω => h ω a) κ := fun a =>
      (hG.memLp hh hV hH a).integrable (by norm_num)
    have e1 : ∀ ω, cis (G j ω) = cis (h ω (s • (φ - ψ j) + χ)) *
        cis (-(s * ((∫ ω, h ω φ ∂κ) - ∫ ω, h ω (ψ j) ∂κ))) := fun ω => by
      rw [← cis_add]
      congr 1
      simp only [hGdef, ctr, map_add, map_smul, map_sub, smul_eq_mul]
      ring
    have e2 : ∫ ω, h ω (s • (φ - ψ j) + χ) ∂κ =
        s * ((∫ ω, h ω φ ∂κ) - ∫ ω, h ω (ψ j) ∂κ) + ∫ ω, h ω χ ∂κ := by
      simp_rw [map_add, map_smul, map_sub, smul_eq_mul]
      have i1 : Integrable (fun ω => h ω φ - h ω (ψ j)) κ := (hint φ).sub (hint (ψ j))
      rw [integral_add (i1.const_mul s) (hint χ), integral_const_mul,
        integral_sub (hint φ) (hint (ψ j))]
    have e3 : gc D (φ - ψ j) (φ - ψ j) = gc D φ φ := by
      have h2 : φ - ψ j = (1 : ℝ) • φ + (-ψ j) := by rw [one_smul, sub_eq_add_neg]
      have hs' : tsupport ((-ψ j : HTest) : ℂ → ℝ) ⊆ U := (tsupport_neg _).subset.trans (hs j)
      rw [h2, gc_expand hD hDH, cov_off hD hU hd hH _ _ hs', cov_off hD hU hd hH _ _ hs']
      ring
    simp_rw [e1]
    rw [integral_mul_const, hG, e2, gc_expand hV hH, cov_union hD hU hd hH (φ - ψ j) (φ - ψ j),
      cov_union hD hU hd hH (φ - ψ j) χ, cov_off hD hU hd hH _ _ hχ, zero_add, e3,
      charGaussian_eq, charGaussian_eq, mul_right_comm, ← cis_add]
    congr 2
    ring
  simp_rw [hval]
  have hc : Continuous fun v : ℝ => charGaussian (∫ ω, h ω χ ∂κ) v := by
    unfold charGaussian; fun_prop
  refine (hc.tendsto _).comp ?_
  have h2 := (cov_tendsto hU hUH hl χ).2
  have h3 : Tendsto (fun j => gc U (φ - ψ j) χ) atTop (𝓝 0) := by
    have h4 : ∀ j, gc U (φ - ψ j) χ = gc U φ χ - gc U (ψ j) χ := fun j => by
      rw [gc_inner hU hUH, gc_inner hU hUH, gc_inner hU hUH, map_sub, inner_sub_left]
    simp_rw [h4]
    simpa using (tendsto_const_nhds (x := gc U φ χ)).sub h2
  have h5 := (((tendsto_const_nhds (x := gc D φ φ)).add hl).const_mul (s ^ 2)).add
    (h3.const_mul (2 * s))
  simpa using h5.add_const (gc (D ∪ U) χ χ)

theorem charGaussian_add (m₁ v₁ m₂ v₂ : ℝ) :
    charGaussian m₁ v₁ * charGaussian m₂ v₂ = charGaussian (m₁ + m₂) (v₁ + v₂) := by
  unfold charGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Adding a constant to a Gaussian conditional character. -/
theorem char_add_const (h𝓡 : 𝓡 ≤ mΩ) {X v : Ω → ℝ} (hX : Integrable X κ) (c : ℝ)
    (h : κ[fun ω => cis (X ω) | 𝓡] =ᵐ[κ] fun ω => charGaussian (κ[X | 𝓡] ω) (v ω)) :
    κ[fun ω => cis (X ω + c) | 𝓡] =ᵐ[κ]
      fun ω => charGaussian (κ[fun ω => X ω + c | 𝓡] ω) (v ω) := by
  have e1 : (fun ω => cis (X ω + c)) = fun ω => cis c * cis (X ω) := funext fun ω => by
    rw [cis_add, mul_comm]
  have h1 : κ[fun ω => cis c * cis (X ω) | 𝓡] =ᵐ[κ] fun ω => cis c * κ[fun ω => cis (X ω) | 𝓡] ω :=
    condExp_smul (𝕜 := ℂ) (cis c) _ 𝓡
  have h2 : κ[fun ω => X ω + c | 𝓡] =ᵐ[κ] fun ω => κ[X | 𝓡] ω + c := by
    have h3 := condExp_add (m := 𝓡) hX (integrable_const (μ := κ) c)
    refine h3.trans (Eventually.of_forall fun ω => ?_)
    rw [Pi.add_apply, condExp_const h𝓡]
  rw [e1]
  filter_upwards [h1, h2, h] with ω a1 a2 a3
  rw [a1, a2, a3, show cis c = charGaussian c 0 by rw [charGaussian_eq]; simp, charGaussian_add]
  congr 1 <;> ring

/-- **Conditioning on a record read in one component.** -/
theorem char_part (hG : GaussOn κ (D ∪ U) h) (hh : Measurable h) (hY : Measurable Y)
    (hD : IsOpen D) (hU : IsOpen U) (hd : Disjoint D U) (hH : D ∪ U ⊆ IGBlueprint.H)
    (hR : Reads κ U h Y) (h𝓡 : 𝓡 ≤ MeasurableSpace.comap Y inferInstance)
    {W : Ω → Set ℂ} (hWo : ∀ᵐ ω ∂κ, IsOpen (W ω)) (hWU : ∀ᵐ ω ∂κ, W ω ⊆ U)
    (hW : ∀ ψ : HTest, tsupport (ψ : ℂ → ℝ) ⊆ U → κ[fun ω => cis (h ω ψ) | 𝓡] =ᵐ[κ]
      fun ω => charGaussian (κ[fun ω => h ω ψ | 𝓡] ω) (gc (W ω) ψ ψ)) (φ : HTest) :
    κ[fun ω => cis (h ω φ) | 𝓡] =ᵐ[κ]
      fun ω => charGaussian (κ[fun ω => h ω φ | 𝓡] ω) (gc (D ∪ W ω) φ φ) := by
  have hV := hD.union hU
  have hUH := subset_union_right.trans hH
  have hDH := subset_union_left.trans hH
  have h𝓡' : 𝓡 ≤ mΩ := h𝓡.trans hY.comap_le
  obtain ⟨ψ, hs, hl, -⟩ := exists_approx hU hUH φ
  obtain ⟨Ξ₀, hΞ₀, hlim₀⟩ := exists_limit hG hh hD hU hd hH hs hl
  have hk := limit_known hG hh hY hD hU hH hR hs hΞ₀ hlim₀
  set Ξ : Ω → ℝ := hk.mk Ξ₀ with hΞdef
  have hae : Ξ₀ =ᵐ[κ] Ξ := hk.ae_eq_mk
  have hΞs : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] Ξ := hk.stronglyMeasurable_mk
  have hΞ : MemLp Ξ 2 κ := (memLp_congr_ae hae).1 hΞ₀
  have hlim : Tendsto (fun j => eLpNorm (ctr κ h (ψ j) - Ξ) 2 κ) atTop (𝓝 0) := by
    refine hlim₀.congr fun j => eLpNorm_congr_ae ?_
    filter_upwards [hae] with ω h1
    simp only [Pi.sub_apply, h1]
  set N : Ω → ℝ := fun ω => ctr κ h φ ω - Ξ ω with hNdef
  have hNm : Measurable N := (((LQGMetric.measurable_distOn_apply φ).comp hh).sub_const _).sub
    (hΞs.mono hY.comap_le).measurable
  have hNL : MemLp N 2 κ := (ctr_memLp hG hh hV hH φ).sub hΞ
  have hrem := char_rem hG hh hD hU hd hH hs hl hΞ hlim
  -- the characters of the remainder
  have hN0 : ∀ s : ℝ, ∫ ω, cis (s * N ω) ∂κ = charGaussian (s * 0) (s ^ 2 * gc D φ φ) := fun s => by
    have h1 := hrem s 0 (by simp)
    have h2 : gc (D ∪ U) (0 : HTest) 0 = 0 := by rw [cov_sq hV hH, map_zero]; simp
    simp only [map_zero, add_zero, integral_zero, h2] at h1
    rw [mul_zero]
    exact h1
  have hNint : ∫ ω, N ω ∂κ = 0 := mean_of_char' hNm.aemeasurable (cov_nonneg hD hDH φ) hN0
  have hfac : ∀ (s : ℝ) (χ : HTest), ∫ ω, cis (s * N ω) * cis (Y ω χ) ∂κ =
      (∫ ω, cis (s * N ω) ∂κ) * ∫ ω, cis (Y ω χ) ∂κ := fun s χ => by
    obtain ⟨χ', c, hχ', hc⟩ := hR.back χ
    have e1 : ∫ ω, cis (s * N ω) * cis (Y ω χ) ∂κ = (∫ ω, cis (s * N ω + h ω χ') ∂κ) * cis c := by
      rw [← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [hc] with ω h1
      rw [h1, cis_add, cis_add, mul_assoc]
    have e2 : ∫ ω, cis (Y ω χ) ∂κ = (∫ ω, cis (h ω χ') ∂κ) * cis c := by
      rw [← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [hc] with ω h1
      rw [h1, cis_add]
    rw [e1, e2, hrem s χ' hχ', hG, hN0, ← mul_assoc, charGaussian_add, mul_zero, zero_add]
  obtain ⟨hc1, hc2⟩ := condExp_cis_const hNm hY hfac
  have hc2 := hc2 (hNL.integrable (by norm_num))
  -- the limit of the tests in `U`
  set m := ∫ ω, h ω φ ∂κ with hm
  have hX : ∀ j, MemLp (fun ω => ctr κ h (ψ j) ω + m) 2 κ := fun j =>
    (ctr_memLp hG hh hV hH (ψ j)).add (memLp_const _)
  have hX' : MemLp (fun ω => Ξ ω + m) 2 κ := hΞ.add (memLp_const _)
  have hlimit : κ[fun ω => cis (Ξ ω + m) | 𝓡] =ᵐ[κ]
      fun ω => charGaussian (κ[fun ω => Ξ ω + m | 𝓡] ω) (gc (W ω) φ φ) := by
    refine char_limit h𝓡' (X := fun j ω => ctr κ h (ψ j) ω + m)
      (v := fun j ω => gc (W ω) (ψ j) (ψ j)) hX hX' ?_ ?_ fun j => ?_
    · refine hlim.congr fun j => ?_
      congr 1
      funext ω
      simp only [Pi.sub_apply]
      ring
    · filter_upwards [hWo, hWU] with ω h1 h2
      exact (cov_tendsto h1 (h2.trans hUH) (cov_approx_sub hU h1 h2 hUH hl) φ).1
    · have h1 := char_add_const h𝓡' ((hG.memLp hh hV hH (ψ j)).integrable (by norm_num))
        (m - ∫ ω, h ω (ψ j) ∂κ) (hW (ψ j) (hs j))
      have e : (fun ω => h ω (ψ j) + (m - ∫ ω, h ω (ψ j) ∂κ)) =
          fun ω => ctr κ h (ψ j) ω + m := funext fun ω => by simp only [ctr]; ring
      have e' : (fun ω => cis (h ω (ψ j) + (m - ∫ ω, h ω (ψ j) ∂κ))) =
          fun ω => cis (ctr κ h (ψ j) ω + m) := funext fun ω => by rw [← congrFun e ω]
      rwa [e, e'] at h1
  -- the product
  have hsum : (fun ω => cis (h ω φ)) = fun ω => cis (Ξ ω + m) * cis (N ω) := funext fun ω => by
    rw [← cis_add]; congr 1; simp only [hNdef, ctr]; ring
  have hcm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] fun ω => cis (Ξ ω + m) :=
    continuous_cis.comp_stronglyMeasurable (hΞs.add_const m)
  have hiN := integrable_cis (P := κ) hNm.aestronglyMeasurable
  have hprod : κ[fun ω => cis (h ω φ) | MeasurableSpace.comap Y inferInstance] =ᵐ[κ]
      (∫ ω, cis (N ω) ∂κ) • fun ω => cis (Ξ ω + m) := by
    rw [hsum]
    have h1 := condExp_bilin_of_stronglyMeasurable_left (μ := κ) (ContinuousLinearMap.mul ℝ ℂ) hcm
      (g := fun ω => cis (N ω)) (by
        have := integrable_cis (P := κ) ((hG.memLp hh hV hH φ).aestronglyMeasurable)
        rw [hsum] at this
        exact this) hiN
    filter_upwards [h1, hc1] with ω a1 a2
    refine a1.trans ?_
    rw [a2, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hmean : κ[fun ω => h ω φ | 𝓡] =ᵐ[κ] κ[fun ω => Ξ ω + m | 𝓡] := by
    have e : (fun ω => h ω φ) = (fun ω => Ξ ω + m) + N := funext fun ω => by
      simp only [hNdef, ctr, Pi.add_apply]; ring
    rw [e]
    have h1 := condExp_add (m := 𝓡) (hX'.integrable (by norm_num)) (hNL.integrable (by norm_num))
    have h2 : κ[N | 𝓡] =ᵐ[κ] 0 := by
      refine (condExp_condExp_of_le h𝓡 hY.comap_le).symm.trans ?_
      refine (condExp_congr_ae hc2).trans ?_
      rw [hNint, condExp_const h𝓡']
      rfl
    filter_upwards [h1, h2] with ω a1 a2
    rw [a1, Pi.add_apply, a2, Pi.zero_apply, add_zero]
  have h1 := (condExp_condExp_of_le (f := fun ω => cis (h ω φ)) (μ := κ) h𝓡 hY.comap_le).symm.trans
    (condExp_congr_ae hprod)
  have h2 := condExp_smul (μ := κ) (∫ ω, cis (N ω) ∂κ) (fun ω => cis (Ξ ω + m)) 𝓡
  have h3 := hN0 1
  simp only [one_mul, one_pow, mul_zero] at h3
  filter_upwards [h1, h2, hlimit, hmean, hWo, hWU] with ω a1 a2 a3 a4 a5 a6
  rw [a1, a2, Pi.smul_apply, a3, a4, h3, smul_eq_mul, charGaussian_add, zero_add,
    cov_union hD a5 (hd.mono_right a6) ((union_subset_union_right D a6).trans hH)]

end IGBlueprint.Lib.N42_1Fin
