import IGBlueprint.Lib.N4_1ActualPairField

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex LQGMetric
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

theorem observation_profile_mean {U : Window} (M N : Fld U) (d : ℂ → ℝ)
    (hInt : ∀ j : CoordJ, Integrable (fun z => d z*comb U j z))
    (hmean : ∀ j : CoordJ, N (comb U j)-M (comb U j)=∫ z,d z*comb U j z)
    (J : Finset CoordJ) (u : CoordJ → ℝ) :
    Integrable (fun z => d z*observationTest U J u z) ∧
      N (observationTest U J u)-M (observationTest U J u)=∫ z,d z*observationTest U J u z := by
  have he (z : ℂ) : d z*observationTest U J u z=∑ j ∈ J,u j*(d z*comb U j z) := by
    unfold observationTest
    induction J using Finset.induction_on with
    | empty => simp
    | @insert j J hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj,TestFunction.coe_add,Pi.add_apply,
        TestFunction.coe_smul,Pi.smul_apply,smul_eq_mul,mul_add,ih]
      ring
  have he' : (fun z => d z*observationTest U J u z)=
      (fun z => ∑ j ∈ J, u j*(d z*comb U j z)) := funext he
  refine ⟨he'.symm ▸ integrable_finset_sum _ (fun j _ => (hInt j).const_mul _),?_⟩
  rw [he',integral_finset_sum _ (fun j _ => (hInt j).const_mul _)]
  simp_rw [integral_const_mul,←hmean]
  simp only [observationTest,map_sum,map_smul,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]

theorem ac_of_record_active_observations {U V : Window}
    {μ ν : Measure (Fld U)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α β : Measure (Fld V)} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hαβ : α ≪ β) (M N : Fld U) {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H)
    (ψ : CoordJ → HTest) (Cμ Cν Aμ Aν : CoordJ → CoordJ → ℝ)
    (hCμ : ∀ i j, Cμ i j = Aμ i j + greenCov D (ψ i) (ψ j))
    (hCν : ∀ i j, Cν i j = Aν i j + greenCov D (ψ i) (ψ j))
    (hμ : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb U j) : ℝ) : ℂ)) ∂μ) =
        charGaussian (∑ j : J, v j * N (comb U j)) (∑ i : J, ∑ j : J, v i * v j * Cμ i j))
    (hν : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb U j) : ℝ) : ℂ)) ∂ν) =
        charGaussian (∑ j : J, v j * M (comb U j)) (∑ i : J, ∑ j : J, v i * v j * Cν i j))
    (r : ℕ → Test U →ₗ[ℝ] Test V) (m vα vβ : Test V → ℝ)
    (hχA : ∀ φ, ∫ T, cis (T φ) ∂α = charGaussian (m φ) (vα φ))
    (hχB : ∀ φ, ∫ T, cis (T φ) ∂β = charGaussian 0 (vβ φ))
    (hMom : ∀ φ, MemLp (fun T => T φ) 2 β ∧ (∫ T, (T φ)^2 ∂β) = vβ φ)
    (hmean : ∀ (J : Finset CoordJ) (u : CoordJ → ℝ),
      Tendsto (fun n => m (r n (observationTest U J u))) atTop
        (𝓝 (N (observationTest U J u) - M (observationTest U J u))))
    (hvarA : ∀ (J : Finset CoordJ) (u : CoordJ → ℝ),
      Tendsto (fun n => vα (r n (observationTest U J u))) atTop
        (𝓝 (∑ i ∈ J, ∑ j ∈ J, u i * u j * Aμ i j)))
    (hvarB : ∀ (J : Finset CoordJ) (u : CoordJ → ℝ),
      Tendsto (fun n => vβ (r n (observationTest U J u))) atTop
        (𝓝 (∑ i ∈ J, ∑ j ∈ J, u i * u j * Aν i j)))
    (hCauchy : ∀ φ, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n ≥ K, ∀ k ≥ K, vβ (r n φ-r k φ) ≤ ε^2) :
    μ ≪ ν := by
  let f (n : ℕ) (T : Fld V) (j : CoordJ) := T (r n (comb U j))
  have hf (n : ℕ) : Measurable (f n) := measurable_pi_iff.2 fun j => measurable_distOn_apply _
  have hi (n : ℕ) (j : CoordJ) : Integrable (fun T => f n T j) β := (hMom _).1.integrable one_le_two
  have hc (j : CoordJ) (ε : ℝ) (hε : 0 < ε) : ∃ K : ℕ, ∀ n ≥ K, ∀ k ≥ K,
      (∫ T, ‖f n T j - f k T j‖ ∂β) ≤ ε := by
    obtain ⟨K,hK⟩ := hCauchy (comb U j) ε hε
    refine ⟨K,fun n hn k hk => ?_⟩
    let φ := r n (comb U j)-r k (comb U j)
    have he : (fun T : Fld V => ‖f n T j-f k T j‖) = fun T => |T φ| := by
      funext T
      simp [f,φ,map_sub,Real.norm_eq_abs]
    rw [he]
    exact (MathFin.integral_abs_le_sqrt_integral_sq (hMom φ).1).trans (by
      rw [(hMom φ).2]
      exact (Real.sqrt_le_sqrt (hK n hn k hk)).trans_eq (Real.sqrt_sq hε.le))
  have hread (n : ℕ) (J : Finset CoordJ) (u : CoordJ → ℝ) (T : Fld V) :
      cexp (I * ((∑ j ∈ J, u j * f n T j : ℝ) : ℂ)) = cis (T (r n (observationTest U J u))) := by
    unfold observationTest cis f
    simp only [map_sum,map_smul,smul_eq_mul]
    rw [mul_comm]
  have hG : Continuous (fun p : ℝ × ℝ => charGaussian p.1 p.2) := by unfold charGaussian; fun_prop
  refine ac_of_record_green_fields hαβ M N hD hDH ψ Cμ Cν Aμ Aν hCμ hCν hμ hν hf hi hc
    (fun J u => ?_) (fun J u => ?_)
  · simp_rw [hread,hχA]
    exact hG.continuousAt.tendsto.comp ((hmean J u).prodMk_nhds (hvarA J u))
  · simp_rw [hread,hχB]
    exact hG.continuousAt.tendsto.comp ((tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds (hvarB J u))

theorem ac_of_record_cut_observations {U D S Ob V₁ V₂ E₁ E₂ DA₁ DA₂ : Window}
    {f₁ f₂ g₁ g₂ g j₁ j₂ : ℂ → ℂ}
    (hf₁ : IsConformalBijection f₁ U V₁) (hf₂ : IsConformalBijection f₂ U V₂)
    (hfD₁ : IsConformalBijection f₁ D E₁) (hfD₂ : IsConformalBijection f₂ D E₂)
    (hE₁ : E₁ ≤ DA₁) (hE₂ : E₂ ≤ DA₂)
    (hDA₁ : points DA₁ ⊆ H) (hDA₂ : points DA₂ ⊆ H)
    (hg₁ : IsConformalBijection g₁ DA₁ hWin) (hg₂ : IsConformalBijection g₂ DA₂ hWin)
    (hg : IsConformalBijection g D S) (hS : S ≤ Ob)
    (p₁ p₂ : Test U →ₗ[ℝ] HTest)
    (hp₁ : ∀ u φ, against u (p₁ φ) = against (u ∘ f₁) φ)
    (hp₂ : ∀ u φ, against u (p₂ φ) = against (u ∘ f₂) φ)
    (q₁ q₂ : Test Ob → HTest)
    (hq₁ : ∀ u φ, against u (q₁ φ) = against (u ∘ j₁) φ)
    (hq₂ : ∀ u φ, against u (q₂ φ) = against (u ∘ j₂) φ)
    (hcomm₁ : ∀ z ∈ points D, g₁ (f₁ z) = j₁ (g z))
    (hcomm₂ : ∀ z ∈ points D, g₂ (f₂ z) = j₂ (g z))
    (hact₁ : ∀ z ∈ points U, f₁ z ∈ points DA₁ → z ∈ points D)
    (hact₂ : ∀ z ∈ points U, f₂ z ∈ points DA₂ → z ∈ points D)
    {μ ν : Measure (Fld U)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α β : Measure (Fld Ob)} [IsProbabilityMeasure α] [IsProbabilityMeasure β] (hab : α ≪ β)
    (M N : Fld U) (d : ℂ → ℝ)
    (hInt : ∀ j : CoordJ, Integrable (fun z => (points D).indicator (d ∘ g) z * comb U j z))
    (hmean : ∀ j : CoordJ, N (comb U j) - M (comb U j) = ∫ z, (points D).indicator (d ∘ g) z * comb U j z)
    (hχA : ∀ φ, ∫ T, cis (T φ) ∂α = charGaussian (against d φ) (greenCov H (q₁ φ) (q₁ φ)))
    (hχB : ∀ φ, ∫ T, cis (T φ) ∂β = charGaussian 0 (greenCov H (q₂ φ) (q₂ φ)))
    (hMom : ∀ φ, MemLp (fun T => T φ) 2 β ∧ (∫ T, (T φ)^2 ∂β) = greenCov H (q₂ φ) (q₂ φ))
    {K : Set ℂ} (hK : IsOpen K) (hKH : K ⊆ H) (ψ : CoordJ → HTest)
    (Cμ Cν : CoordJ → CoordJ → ℝ)
    (hCμ : ∀ i j, Cμ i j = greenCov (points DA₁) (p₁ (comb U i)) (p₁ (comb U j)) + greenCov K (ψ i) (ψ j))
    (hCν : ∀ i j, Cν i j = greenCov (points DA₂) (p₂ (comb U i)) (p₂ (comb U j)) + greenCov K (ψ i) (ψ j))
    (hμ : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb U j) : ℝ) : ℂ)) ∂μ) =
        charGaussian (∑ j : J, v j * N (comb U j)) (∑ i : J, ∑ j : J, v i * v j * Cμ i j))
    (hν : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb U j) : ℝ) : ℂ)) ∂ν) =
        charGaussian (∑ j : J, v j * M (comb U j)) (∑ i : J, ∑ j : J, v i * v j * Cν i j)) : μ ≪ ν := by
  obtain ⟨χ,h01,hlim⟩ := exists_active_cutoffs D
  let r := activeCutRead (U := U) hg hS ∘ χ
  let v₁ := fun φ : Test Ob => greenCov H (q₁ φ) (q₁ φ)
  let v₂ := fun φ : Test Ob => greenCov H (q₂ φ) (q₂ φ)
  let A₁ := fun i j => greenCov (points DA₁) (p₁ (comb U i)) (p₁ (comb U j))
  let A₂ := fun i j => greenCov (points DA₂) (p₂ (comb U i)) (p₂ (comb U j))
  have h₁ := active_cut_variance_limits hfD₁ hf₁ hE₁ hDA₁ hg₁ hg hS p₁ hp₁ q₁ hq₁ hcomm₁ χ h01
    (fun z hz ha => hlim z (hact₁ z hz ha))
  have h₂ := active_cut_variance_limits hfD₂ hf₂ hE₂ hDA₂ hg₂ hg hS p₂ hp₂ q₂ hq₂ hcomm₂ χ h01
    (fun z hz ha => hlim z (hact₂ z hz ha))
  refine ac_of_record_active_observations hab M N hK hKH ψ Cμ Cν A₁ A₂ hCμ hCν hμ hν
    r (fun φ => against d φ) v₁ v₂ hχA hχB hMom (fun J u => ?_) (fun J u => ?_) (fun J u => ?_) h₂.2
  · let φ := observationTest U J u
    obtain ⟨hφI,hφM⟩ := observation_profile_mean M N ((points D).indicator (d ∘ g)) hInt hmean J u
    have hm := active_mean_cut_limit hg hS M N d φ (fun n => activeCut_support (χ n) φ)
      (fun n => (χ n).continuous.measurable) h01 (fun _ _ => rfl) hlim hφI hφM
    refine hm.congr fun n => ?_
    change against d (common_active_test hg hS (activeCut (χ n) φ) (activeCut_support (χ n) φ)) =
      against d (activeCutRead hg hS (χ n) φ)
    rw [activeCutRead_eq]
  · have h := h₁.1 (observationTest U J u)
    change Tendsto (fun n => v₁ (r n (observationTest U J u))) atTop
      (𝓝 (greenCov (points DA₁) (p₁ (observationTest U J u)) (p₁ (observationTest U J u)))) at h
    unfold observationTest at h
    simp only [map_sum,map_smul] at h
    rw [greenCov_ambient_sum (D := points DA₁) DA₁.isOpen hDA₁] at h
    simpa only [observationTest,map_sum,map_smul,A₁] using h
  · have h := h₂.1 (observationTest U J u)
    change Tendsto (fun n => v₂ (r n (observationTest U J u))) atTop
      (𝓝 (greenCov (points DA₂) (p₂ (observationTest U J u)) (p₂ (observationTest U J u)))) at h
    unfold observationTest at h
    simp only [map_sum,map_smul] at h
    rw [greenCov_ambient_sum (D := points DA₂) DA₂.isOpen hDA₂] at h
    simpa only [observationTest,map_sum,map_smul,A₂] using h

theorem equivalent_of_record_cut_flat_observations {O U D S Ob V₁ V₂ E₁ E₂ DA₁ DA₂ : Window}
    {f₁ f₂ g₁ g₂ g j₁ j₂ : ℂ → ℂ}
    (hf₁ : IsConformalBijection f₁ U V₁) (hf₂ : IsConformalBijection f₂ U V₂)
    (hfD₁ : IsConformalBijection f₁ D E₁) (hfD₂ : IsConformalBijection f₂ D E₂)
    (hE₁ : E₁ ≤ DA₁) (hE₂ : E₂ ≤ DA₂)
    (hDA₁ : points DA₁ ⊆ H) (hDA₂ : points DA₂ ⊆ H)
    (hg₁ : IsConformalBijection g₁ DA₁ hWin) (hg₂ : IsConformalBijection g₂ DA₂ hWin)
    (hg : IsConformalBijection g D S) (hS : S ≤ Ob)
    (p₁ p₂ : Test U →ₗ[ℝ] HTest)
    (hp₁ : ∀ u φ, against u (p₁ φ) = against (u ∘ f₁) φ)
    (hp₂ : ∀ u φ, against u (p₂ φ) = against (u ∘ f₂) φ)
    (hOH : points O⊆H) (hObO : points Ob⊆points O)
    (hObc : IsCompact (closure (points Ob))) (hclO : closure (points Ob)∩H⊆points O)
    (hne : (points Ob).Nonempty)
    (hd₁ : DifferentiableOn ℂ j₁ (points O)) (hi₁ : InjOn j₁ (points O))
    (hm₁ : MapsTo j₁ (points O) H) (hfl₁ : FlatAt O Ob j₁)
    (hd₂ : DifferentiableOn ℂ j₂ (points O)) (hi₂ : InjOn j₂ (points O))
    (hm₂ : MapsTo j₂ (points O) H) (hfl₂ : FlatAt O Ob j₂)
    (hcomm₁ : ∀ z ∈ points D, g₁ (f₁ z) = j₁ (g z))
    (hcomm₂ : ∀ z ∈ points D, g₂ (f₂ z) = j₂ (g z))
    (hact₁ : ∀ z ∈ points U, f₁ z ∈ points DA₁ → z ∈ points D)
    (hact₂ : ∀ z ∈ points U, f₂ z ∈ points DA₂ → z ∈ points D)
    {μ ν : Measure (Fld U)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (M N : Fld U) (d : ℂ → ℝ)
    (hd : InnerProductSpace.HarmonicOnNhd d (points O))
    (hlim : ∀ x : ℝ, (x:ℂ)∈closure (points Ob) → ∃ r>0,
      ∀ t∈Ioo (x-r) (x+r), Tendsto d (𝓝[H] (t:ℂ)) (𝓝 0))
    (hInt : ∀ j : CoordJ, Integrable (fun z => (points D).indicator (d ∘ g) z * comb U j z))
    (hmean : ∀ j : CoordJ, N (comb U j) - M (comb U j) = ∫ z, (points D).indicator (d ∘ g) z * comb U j z)
    {K : Set ℂ} (hK : IsOpen K) (hKH : K ⊆ H) (ψ : CoordJ → HTest)
    (Cμ Cν : CoordJ → CoordJ → ℝ)
    (hCμ : ∀ i j, Cμ i j = greenCov (points DA₁) (p₁ (comb U i)) (p₁ (comb U j)) + greenCov K (ψ i) (ψ j))
    (hCν : ∀ i j, Cν i j = greenCov (points DA₂) (p₂ (comb U i)) (p₂ (comb U j)) + greenCov K (ψ i) (ψ j))
    (hμ : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb U j) : ℝ) : ℂ)) ∂μ) =
        charGaussian (∑ j : J, v j * N (comb U j)) (∑ i : J, ∑ j : J, v i * v j * Cμ i j))
    (hν : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb U j) : ℝ) : ℂ)) ∂ν) =
        charGaussian (∑ j : J, v j * M (comb U j)) (∑ i : J, ∑ j : J, v i * v j * Cν i j)) : Equivalent μ ν := by
  obtain ⟨q₁,q₂,hα,hβ,hab,hq₁,hq₂,hχA,hχB,hMom⟩ :=
    actual_active_read_pair_of_flat hOH hObO hObc hclO hne hd₁ hi₁ hm₁ hfl₁ hd₂ hi₂ hm₂ hfl₂ hd hlim
  letI := hα
  letI := hβ
  refine ⟨ac_of_record_cut_observations hf₁ hf₂ hfD₁ hfD₂ hE₁ hE₂ hDA₁ hDA₂ hg₁ hg₂ hg hS
    p₁ p₂ hp₁ hp₂ q₁ q₂ hq₁ hq₂ hcomm₁ hcomm₂ hact₁ hact₂ hab.1
    M N d hInt hmean hχA hχB hMom hK hKH ψ Cμ Cν hCμ hCν hμ hν,?_⟩
  let e := fun z => -d z
  have he : InnerProductSpace.HarmonicOnNhd e (points O) := by
    change InnerProductSpace.HarmonicOnNhd (-d) (points O)
    simpa only [neg_one_smul] using hd.const_smul (c := (-1:ℝ))
  have hlim' : ∀ x : ℝ, (x:ℂ)∈closure (points Ob) → ∃ r>0,
      ∀ t∈Ioo (x-r) (x+r), Tendsto e (𝓝[H] (t:ℂ)) (𝓝 0) := by
    intro x hx
    obtain ⟨r,hr,h⟩ := hlim x hx
    exact ⟨r,hr,fun t ht => by simpa only [e,neg_zero] using (h t ht).neg⟩
  have heI (φ : Test U) : (fun z => (points D).indicator (e ∘ g) z * φ z) =
      fun z => -((points D).indicator (d ∘ g) z * φ z) := by
    funext z
    by_cases hz : z∈points D <;> simp [e,hz,indicator_of_mem,indicator_of_notMem]
  have hInt' (j : CoordJ) : Integrable (fun z => (points D).indicator (e ∘ g) z * comb U j z) := by
    rw [heI]; exact (hInt j).neg
  have hmean' (j : CoordJ) : M (comb U j) - N (comb U j) = ∫ z, (points D).indicator (e ∘ g) z * comb U j z := by
    rw [heI,integral_neg,←hmean]; ring
  obtain ⟨q₂',q₁',hα',hβ',hab',hq₂',hq₁',hχB',hχA',hMom'⟩ :=
    actual_active_read_pair_of_flat hOH hObO hObc hclO hne hd₂ hi₂ hm₂ hfl₂ hd₁ hi₁ hm₁ hfl₁ he hlim'
  letI := hα'
  letI := hβ'
  exact ac_of_record_cut_observations hf₂ hf₁ hfD₂ hfD₁ hE₂ hE₁ hDA₂ hDA₁ hg₂ hg₁ hg hS
    p₂ p₁ hp₂ hp₁ q₂' q₁' hq₂' hq₁' hcomm₂ hcomm₁ hact₂ hact₁ hab'.1
    N M e hInt' hmean' hχB' hχA' hMom' hK hKH ψ Cν Cμ hCν hCμ hν hμ

set_option maxHeartbeats 1200000 in
theorem actual_pair_observation_field_equiv {N : Nest} {A B : Launch} (hn : N.valid)
    (ha : A.valid N) (hb : B.valid N) {q : ℝ} (hm : A.matchesOn N q B)
    {d : Curve} (hd : d.trace⊆closure (onSphere N.inner.inside))
    {a b : Stage} (hag : a.generated) (hbg : b.generated)
    (haw : Continuous a.W) (hbw : Continuous b.W)
    (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    {s t : ℝ≥0} (hs : 0<s) (ht : 0<t) (hal : a.life=s) (hbl : b.life=t)
    (hap : a.path=launchRecordMap N A d) (hbp : b.path=launchRecordMap N B d)
    (p₁ p₂ : Test N.middle.inside →ₗ[ℝ] HTest)
    (hp₁ : ∀ u φ, against u (p₁ φ)=against (u ∘ localCoord A.embed) φ)
    (hp₂ : ∀ u φ, against u (p₂ φ)=against (u ∘ localCoord B.embed) φ)
    {μ ν : Measure (Fld N.middle.inside)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (M₁ M₂ : Fld N.middle.inside) (δ : ℂ → ℝ)
    (C₁ C₂ : CoordJ → CoordJ → ℝ)
    (hC₁ : ∀ i j, C₁ i j=greenCov (H\(a.η '' Icc 0 s))
      (p₁ (comb N.middle.inside i)) (p₁ (comb N.middle.inside j)))
    (hC₂ : ∀ i j, C₂ i j=greenCov (H\(b.η '' Icc 0 t))
      (p₂ (comb N.middle.inside i)) (p₂ (comb N.middle.inside j)))
    (hμ : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb N.middle.inside j) : ℝ) : ℂ)) ∂μ) =
        charGaussian (∑ j : J, v j * M₁ (comb N.middle.inside j)) (∑ i : J, ∑ j : J, v i * v j * C₁ i j))
    (hν : ∀ (J : Finset CoordJ) (v : J → ℝ),
      (∫ T, cexp (I * ((∑ j : J, v j * T (comb N.middle.inside j) : ℝ) : ℂ)) ∂ν) =
        charGaussian (∑ j : J, v j * M₂ (comb N.middle.inside j)) (∑ i : J, ∑ j : J, v i * v j * C₂ i j))
    (hInt : ∀ j : CoordJ, Integrable (fun z => δ z*comb N.middle.inside j z))
    (hmean : ∀ j : CoordJ, M₁ (comb N.middle.inside j)-M₂ (comb N.middle.inside j)=∫ z, δ z*comb N.middle.inside j z) :
    let f := localCoord A.embed
    let W := fun r : ℝ => a.W r.toNNReal
    let K := fwdHull W s
    let F := fwdMapInv W s
    let i := Function.invFunOn f (closure (points N.outer.inside))
    let P := H∩F ⁻¹' (f '' points N.outer.inside)
    let S₀ := H∩F ⁻¹' (f '' points N.middle.inside)
    let m := δ ∘ i ∘ F
    (∀ z∈points N.middle.inside, f z∈K → δ z=0) →
    InnerProductSpace.HarmonicOnNhd m P →
    (∀ x : ℝ, (x:ℂ)∈closure S₀ → ∃ r>0, ∀ y∈Ioo (x-r) (x+r),
      Tendsto m (𝓝[H] (y:ℂ)) (𝓝 0)) →
    Equivalent μ ν := by
  intro f W K F i P S₀ m hzero hMh hMlim
  let g := localCoord B.embed
  let W₂ := fun r : ℝ => b.W r.toNNReal
  let K₂ := fwdHull W₂ t
  let G₁ := fwdMap W s
  let G₂ := fwdMap W₂ t
  have hW : Continuous W := haw.comp continuous_real_toNNReal
  have hW₂ : Continuous W₂ := hbw.comp continuous_real_toNNReal
  have hW0 : W 0=0 := by simpa [W] using ha0
  have hW₂0 : W₂ 0=0 := by simpa [W₂] using hb0
  let DA₁ : Window := ⟨H\K,(isHPHull_fwdHull hW s.coe_nonneg).isOpen⟩
  let DA₂ : Window := ⟨H\K₂,(isHPHull_fwdHull hW₂ t.coe_nonneg).isOpen⟩
  have hG₁ : IsConformalBijection G₁ (points DA₁) H := Aux10.isConformalBijection_fwdMap hW hW0 s.coe_nonneg
  have hG₂ : IsConformalBijection G₂ (points DA₂) H := Aux10.isConformalBijection_fwdMap hW₂ hW₂0 t.coe_nonneg
  obtain ⟨hΓc,hΓ,htraceA,htraceB,hKA,hKB,hK₁,hK₂,hfill⟩ :=
    paired_record_hulls hn ha hb hm hd hag hbg haw hbw ha0 hb0 hs ht hal hbl hap hbp
  obtain ⟨F',hF',hFG,O,S,hO,hS,hOH,hSO,hSc,hclSO,hne,hidflat,J,hJd,hJi,hJm,hJflat,hJ⟩ :=
    actual_pair_windows hn ha hb hag haw hbw ha0 hb0 hs hal hK₁ hfill
  have hFe : EqOn F' F H := by
    intro y hy
    have hFy : F y∈points DA₁ := RS.fwdMapInv_mem_compl_fwdHull hW hW0 s.coe_nonneg hy
    have he : G₁ (F y)=y := RS.fwdMap_fwdMapInv hW hW0 s.coe_nonneg hy
    exact (congrArg F' he.symm).trans (hFG _ hFy)
  have hO' : points O=P := by
    ext z
    rw [hO]
    refine ⟨fun hz => ⟨hz.1,?_⟩,fun hz => ⟨hz.1,?_⟩⟩
    · change F z∈f '' points N.outer.inside; rw [←hFe hz.1]; exact hz.2
    · change F' z∈f '' points N.outer.inside; rw [hFe hz.1]; exact hz.2
  have hS' : points S=S₀ := by
    ext z
    rw [hS]
    refine ⟨fun hz => ⟨hz.1,?_⟩,fun hz => ⟨hz.1,?_⟩⟩
    · change F z∈f '' points N.middle.inside; rw [←hFe hz.1]; exact hz.2
    · change F' z∈f '' points N.middle.inside; rw [hFe hz.1]; exact hz.2
  have hact : ∀ z∈points N.middle.inside, f z∈points DA₁ ↔ g z∈points DA₂ := by
    intro z hz
    have hzO := middle_subset_outer hn hz
    exact and_congr (iff_of_true (embed_pt ha hzO).2 (embed_pt hb hzO).2)
      (not_congr (hfill z (subset_closure hzO)))
  have hDA₁ : points DA₁⊆H := inter_subset_left
  have hDA₂ : points DA₂⊆H := inter_subset_left
  obtain ⟨D,V₁,V₂,E₁,E₂,hf₁,hf₂,hfD₁,hfD₂,hE₁,hE₂,hg,hD,hcomm₁,hcomm₂,hact₁,hact₂⟩ :=
    paired_active_cut (DA₁:=DA₁) (DA₂:=DA₂) (S:=S) (F:=F') (G₁:=G₁) (G₂:=G₂) (J:=J) hn ha hb hDA₁ hDA₂
      hG₁ hG₂ hF' hFG hS hact (fun z hz h => (hJ z (middle_subset_outer hn hz) h).2)
  have hfill' : ∀ z∈closure (points N.outer.inside), f z∈fillH (f '' (value '' d.trace)) ↔
      g z∈fillH (g '' (value '' d.trace)) := by
    intro z hz
    rw [←hKA,←hKB]
    exact hfill z hz
  obtain ⟨hKo,hKH,hKM,hEA,hEB,hKimg₁,hKimg₂,hSplit₁,hSplit₂,hdis₁,hdis₂⟩ :=
    paired_sealed_geometry hn ha hb hΓc hΓ hfill'
  let L := points N.middle.inside∩f ⁻¹' (fillH (f '' (value '' d.trace))\(f '' (value '' d.trace)))
  let ψ := fun j => N2_3R.incl N.middle.inside hWin (comb N.middle.inside j)
  have hUH : N.middle.inside≤hWin := inside_le_hWin hn.2.1
  let L₁ := fillH (f '' (value '' d.trace))\(f '' (value '' d.trace))
  let L₂ := fillH (g '' (value '' d.trace))\(g '' (value '' d.trace))
  have hDAeq₁ : points DA₁=H\fillH (f '' (value '' d.trace)) := congrArg (fun k => H\k) hKA
  have hDAeq₂ : points DA₂=H\fillH (g '' (value '' d.trace)) := congrArg (fun k => H\k) hKB
  have hdisA : Disjoint (points DA₁) L₁ := by rw [hDAeq₁]; exact hdis₁
  have hdisB : Disjoint (points DA₂) L₂ := by rw [hDAeq₂]; exact hdis₂
  have hCμ (j k : CoordJ) : C₁ j k=greenCov (points DA₁) (p₁ (comb N.middle.inside j))
        (p₁ (comb N.middle.inside k))+greenCov L (ψ j) (ψ k) := by
    calc
      C₁ j k = greenCov (points DA₁∪L₁) (p₁ (comb N.middle.inside j)) (p₁ (comb N.middle.inside k)) := by
        rw [hC₁,htraceA,hDAeq₁]
        exact congrArg (fun U => greenCov U (p₁ (comb N.middle.inside j)) (p₁ (comb N.middle.inside k))) hSplit₁
      _ = _ := common_record_covariance (U:=N.middle.inside) (V:=V₁) (f:=f)
        (DA:=DA₁) (D:=L) (E:=L₁) hf₁ hUH hDA₁ hKo hEA hKM
        (fun z hz => hz.1.1) hKimg₁ hdisA p₁ hp₁ (comb N.middle.inside j) (comb N.middle.inside k)
  have hCν (j k : CoordJ) : C₂ j k=greenCov (points DA₂) (p₂ (comb N.middle.inside j))
        (p₂ (comb N.middle.inside k))+greenCov L (ψ j) (ψ k) := by
    calc
      C₂ j k = greenCov (points DA₂∪L₂) (p₂ (comb N.middle.inside j)) (p₂ (comb N.middle.inside k)) := by
        rw [hC₂,htraceB,hDAeq₂]
        exact congrArg (fun U => greenCov U (p₂ (comb N.middle.inside j)) (p₂ (comb N.middle.inside k))) hSplit₂
      _ = _ := common_record_covariance (U:=N.middle.inside) (V:=V₂) (f:=g)
        (DA:=DA₂) (D:=L) (E:=L₂) hf₂ hUH hDA₂ hKo hEB hKM
        (fun z hz => hz.1.1) hKimg₂ hdisB p₂ hp₂ (comb N.middle.inside j) (comb N.middle.inside k)
  have hread (φ : Test N.middle.inside) :
      (fun z => (points D).indicator (m ∘ (G₁ ∘ f)) z * φ z)=fun z => δ z*φ z := by
    funext z
    by_cases hz : z∈points N.middle.inside
    · by_cases hzD : z∈points D
      · have hza : f z∈points DA₁ := by
          have h := hE₁ (hfD₁.2.mapsTo hzD)
          exact h
        have hFg : F (G₁ (f z))=f z := RS.fwdMapInv_fwdMap hW hW0 s.coe_nonneg hza
        have hi : i (f z)=z := (launch_closed_outer_coordinate ha).2.leftInvOn_invFunOn
          (subset_closure (middle_subset_outer hn hz))
        rw [indicator_of_mem hzD]
        change δ (i (F (G₁ (f z))))*φ z=δ z*φ z
        rw [hFg,hi]
      · have hzK : f z∈K := by
          by_contra he
          exact hzD (hact₁ z hz ⟨(embed_pt ha (middle_subset_outer hn hz)).2,he⟩)
        simp [indicator_of_notMem hzD,hzero z hz hzK]
    · have hφ : φ z=0 := image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
      simp [hφ]
  refine equivalent_of_record_cut_flat_observations (O:=O) (Ob:=S) (S:=S) (DA₁:=DA₁) (DA₂:=DA₂) (D:=D) (g:=G₁ ∘ f) (j₁:=id) (j₂:=J) hf₁ hf₂ hfD₁ hfD₂ hE₁ hE₂ hDA₁ hDA₂
    hG₁ hG₂ hg le_rfl p₁ p₂ hp₁ hp₂ hOH hSO hSc hclSO hne
    differentiable_id.differentiableOn (injOn_id _) (fun z hz => hOH hz) hidflat
    hJd hJi hJm hJflat hcomm₁ hcomm₂ hact₁ hact₂ M₂ M₁ m
    (hO'.symm ▸ hMh) (fun x hx => hMlim x (hS' ▸ hx))
    (fun j => by rw [hread]; exact hInt j) (fun j => by rw [hread]; exact hmean j)
    hKo hKH ψ C₁ C₂ hCμ hCν hμ hν

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.actual_pair_observation_field_equiv
