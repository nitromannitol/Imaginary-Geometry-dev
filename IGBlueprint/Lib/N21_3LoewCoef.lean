import IGBlueprint.Lib.N21_3Coef2
import IGBlueprint.Lib.RadGen

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function MeasureTheory Complex
open scoped NNReal Real

/-! # Node 21.3: the second coefficient of the radial map (IG.tex (first))

For a driver `W` continuous on `[0, T]` whose radial maps `R_u` are holomorphic on their domains,
`e^{−t} coef2 R_t = ∫₀ᵗ 2 eᵘ cis(−W_u) du` (`coef2_radialMap`), the radial form of
`k̇_t = 2 eᵗ W_t`.

On a small circle `|z| = δ` inside the domain at time `T`, `2πi coef2 R_t = ∮ R_t(z)/z³`
(`coef2_eq_circleIntegral`). The Loewner equation integrated in time and Fubini give
`coef2 R_t = ∫₀ᵗ coef2 (R_u · Q(R_u c̄_u)) du = ∫₀ᵗ (coef2 R_u + 2 e^{2u} c̄_u) du`
(`coef2_radField`); the linear equation is then solved (`solve_linear`). The solutions are
Lipschitz in the initial point and in time, uniformly on the closed disc, since their moduli
increase and stay below the maximum modulus of `R_T` there (`exists_radial_bound`). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint IGBlueprint.Lib

section General

theorem continuous_cis_loew : Continuous cis :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

theorem norm_radField_le {ζ c : ℂ} (hc : ‖c‖ = 1) {ρ : ℝ} (hρ : ρ < 1) (hζ : ‖ζ‖ ≤ ρ) :
    ‖ζ * radQ (ζ * c)‖ ≤ 2 / (1 - ρ) := by
  have hξ : ‖ζ * c‖ ≤ ρ := by rw [norm_mul, hc, mul_one]; exact hζ
  have h1 : 1 - ρ ≤ ‖1 - ζ * c‖ := by
    have := norm_sub_norm_le (1 : ℂ) (ζ * c); rw [norm_one] at this; linarith
  have hpos : 0 < 1 - ρ := by linarith
  have h2 : ‖1 + ζ * c‖ ≤ 2 := by
    calc ‖1 + ζ * c‖ ≤ ‖(1 : ℂ)‖ + ‖ζ * c‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have hζ1 : ‖ζ‖ ≤ 1 := by linarith
  unfold radQ
  rw [norm_mul, norm_div]
  calc ‖ζ‖ * (‖1 + ζ * c‖ / ‖1 - ζ * c‖) ≤ 1 * (2 / (1 - ρ)) := by
        apply mul_le_mul hζ1 _ (by positivity) zero_le_one
        gcongr
    _ = 2 / (1 - ρ) := one_mul _

/-- **Cauchy's formula for the second coefficient.** -/
theorem coef2_eq_circleIntegral {h : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ) (h0 : h 0 = 0)
    (hd : DifferentiableOn ℂ h (closedBall 0 δ)) :
    (∮ z in C(0, δ), h z / z ^ 3) = (2 * π * I) * coef2 h := by
  have hdd : DifferentiableOn ℂ (dslope h 0) (closedBall 0 δ) :=
    (Complex.differentiableOn_dslope (closedBall_mem_nhds 0 hδ)).2 hd
  have := hdd.deriv_eq_smul_circleIntegral hδ
  rw [smul_eq_mul] at this
  rw [coef2, ← this]
  refine circleIntegral.integral_congr hδ.le fun z hz => ?_
  have hz0 : z ≠ 0 := by
    rintro rfl; rw [mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
  simp only [smul_eq_mul, sub_zero]
  rw [dslope_of_ne _ hz0, slope_def_field, h0, sub_zero, sub_zero]
  field_simp

/-- The second coefficient of `R · Q(R c)`. -/
theorem coef2_radField {R : ℂ → ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ))
    (hR : DifferentiableOn ℂ R U) (hR0 : R 0 = 0) (c : ℂ) :
    coef2 (fun z => R z * radQ (R z * c)) = coef2 R + 2 * deriv R 0 ^ 2 * c := by
  have hd := differentiableAt_dslope hU hR
  set d := dslope R 0 with hddef
  have hin : HasDerivAt (fun z => z * d z * c) ((1 * d 0 + id 0 * deriv d 0) * c) 0 :=
    ((hasDerivAt_id 0).mul hd.hasDerivAt).mul_const c
  have hq : HasDerivAt radQ 2 ((fun z => z * d z * c) 0) := by
    simp only [zero_mul]; exact hasDerivAt_radQ_zero
  have hm := hd.hasDerivAt.mul (hq.comp 0 hin)
  rw [coef2_of_eventuallyEq hm.differentiableAt (Eventually.of_forall fun z => ?_), hm.deriv]
  · have hq0 : radQ (0 * d 0 * c) = 1 := by simp [radQ]
    have hd0 : d 0 = deriv R 0 := dslope_same _ _
    have hq0' : radQ 0 = 1 := by simp [radQ]
    simp only [Function.comp_apply, hq0, hq0', hd0, id]
    unfold coef2; rw [← hddef]; ring_nf; simp only [hq0', mul_one]
  · show R z * radQ (R z * c) = z * (d z * (radQ ∘ fun z => z * d z * c) z)
    rw [eq_mul_dslope_zero hR0 z]
    simp only [Function.comp_apply]; ring

theorem intervalIntegral_swap {f : ℝ → ℝ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn (uncurry f) (Icc a b ×ˢ Icc c d)) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hi : Integrable (uncurry f)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hf.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hi

theorem continuousOn_intervalIntegral_param {g : ℝ → ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) (c d : ℝ)
    (hg : ContinuousOn (uncurry g) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (fun u => ∫ θ in c..d, g u θ) (Icc 0 T) := by
  have hp : Continuous fun p : ℝ × ℝ => ((projIcc 0 T hT p.1 : ℝ), p.2) :=
    ((continuous_subtype_val.comp (continuous_projIcc (h := hT))).comp continuous_fst).prodMk
      continuous_snd
  have hc : Continuous (uncurry fun u θ => g (projIcc 0 T hT u) θ) :=
    hg.comp_continuous hp fun p => ⟨Subtype.mem _, mem_univ _⟩
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hc
    c d).continuousOn.congr fun u hu => ?_
  simp only [projIcc_of_mem hT hu]

/-- **Solution of the linear integral equation** `a = ∫ (a + f)`. -/
theorem solve_linear {a f : ℝ → ℂ} {T : ℝ} (ha : ContinuousOn a (Icc 0 T))
    (hf : ContinuousOn f (Icc 0 T)) (heq : ∀ t ∈ Icc 0 T, a t = ∫ u in (0 : ℝ)..t, (a u + f u))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (Real.exp (-t) : ℂ) * a t = ∫ u in (0 : ℝ)..t, (Real.exp (-u) : ℂ) * f u := by
  have hexp : Continuous fun u : ℝ => (Real.exp (-u) : ℂ) := by fun_prop
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have haf := ha.add hf
  have hderiv : ∀ x ∈ Ioo 0 t, HasDerivAt (fun u => (Real.exp (-u) : ℂ) * a u)
      ((Real.exp (-x) : ℂ) * f x) x := by
    intro x hx
    have hxT : x ∈ Ioo 0 T := ⟨hx.1, hx.2.trans_le ht.2⟩
    have hnhds : Icc 0 T ∈ 𝓝 x := Icc_mem_nhds hxT.1 hxT.2
    have ha' : HasDerivAt a (a x + f x) x := by
      have h := intervalIntegral.integral_hasDerivAt_right
        ((haf.mono (Icc_subset_Icc_right hxT.2.le)).intervalIntegrable_of_Icc hx.1.le)
        (haf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x |>.filter_mono
          (by rw [nhdsWithin_eq_nhds.2 hnhds]))
        (haf.continuousAt hnhds)
      exact h.congr_of_eventuallyEq (eventually_of_mem hnhds fun u hu => heq u hu)
    have he : HasDerivAt (fun u : ℝ => (Real.exp (-u) : ℂ)) ((Real.exp (-x) * -1 : ℝ) : ℂ) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).ofReal_comp
    have h2 := he.mul ha'
    have e : ((Real.exp (-x) * -1 : ℝ) : ℂ) * a x + (Real.exp (-x) : ℂ) * (a x + f x) =
        (Real.exp (-x) : ℂ) * f x := by
      push_cast; ring
    rw [e] at h2; exact h2
  have hbc : ContinuousOn (fun u => (Real.exp (-u) : ℂ) * a u) (Icc 0 t) :=
    hexp.continuousOn.mul (ha.mono hsub)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hbc hderiv
    ((hexp.continuousOn.mul (hf.mono hsub)).intervalIntegrable_of_Icc ht.1)
  have ha0 : a 0 = 0 := by rw [heq 0 ⟨le_rfl, ht.1.trans ht.2⟩, intervalIntegral.integral_same]
  rw [h, ha0, mul_zero, sub_zero]

end General

section Radial

variable {W : Angle} {T : ℝ≥0}

theorem diskSol_solOn {z : ℂ} {y : ℝ → ℂ} (h : DiskSol W T z y) : SolOn W 0 T y :=
  fun r hr => ⟨h.2.1 hr, h.2.2 r hr⟩

theorem radialMap_toNNReal_eq {z : ℂ} {y : ℝ → ℂ} (h : DiskSol W T z y) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) T) : radialMap W u.toNNReal z = y u := by
  rw [radialMap_eq_of_le h (by rw [Real.toNNReal_le_iff_le_coe]; exact hu.2),
    Real.coe_toNNReal _ hu.1]

variable (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
include hW

theorem exists_radial_bound {δ : ℝ} (hδ : closedBall (0 : ℂ) δ ⊆ radialDomain W T) :
    ∃ ρ < 1, ∀ z ∈ closedBall (0 : ℂ) δ, ∀ u ∈ Icc (0 : ℝ) T,
      ‖radialMap W u.toNNReal z‖ ≤ ρ := by
  rcases (closedBall (0 : ℂ) δ).eq_empty_or_nonempty with he | hne
  · exact ⟨0, zero_lt_one, fun z hz => by simp [he] at hz⟩
  obtain ⟨z₁, hz₁, hmax⟩ := (isCompact_closedBall (0 : ℂ) δ).exists_isMaxOn hne
    ((RadGen.continuousOn_radialMap hW).mono hδ).norm
  have hD : radialMap W T z₁ ∈ ball (0 : ℂ) 1 := radialMap_mem (hδ hz₁)
  refine ⟨‖radialMap W T z₁‖, mem_ball_zero_iff.1 hD, fun z hz u hu => ?_⟩
  obtain ⟨y, hy⟩ := hδ hz
  rw [radialMap_toNNReal_eq hy hu]
  calc ‖y u‖ ≤ ‖y T‖ := (diskSol_solOn hy).norm_mono hu ⟨T.coe_nonneg, le_rfl⟩ hu.2
    _ = ‖radialMap W T z‖ := by rw [radialMap_eq hy]
    _ ≤ _ := hmax hz

/-- **Joint continuity of the radial maps** on `[0, T] × closedBall 0 δ`. -/
theorem continuousOn_radialMap_prod {δ : ℝ} (hδ : closedBall (0 : ℂ) δ ⊆ radialDomain W T) :
    ContinuousOn (fun p : ℝ × ℂ => radialMap W p.1.toNNReal p.2)
      (Icc 0 (T : ℝ) ×ˢ closedBall 0 δ) := by
  obtain ⟨ρ, hρ, hb⟩ := exists_radial_bound hW hδ
  set K : ℝ := Real.exp ((Real.toNNReal (1 + 2 / ((1 - ρ) * (1 - ρ))) : ℝ) * T) with hK
  set M : ℝ := 2 / (1 - ρ) with hM
  have hK0 : 0 ≤ K := (Real.exp_pos _).le
  have hM0 : 0 ≤ M := div_nonneg zero_le_two (by linarith)
  rw [Metric.continuousOn_iff]
  rintro ⟨u₀, z₀⟩ ⟨hu₀, hz₀⟩ ε hε
  have hpos : 0 < 2 * (K + M + 1) := by positivity
  refine ⟨ε / (2 * (K + M + 1)), div_pos hε hpos, ?_⟩
  rintro ⟨u, z⟩ ⟨hu, hz⟩ hd
  obtain ⟨hdu, hdz⟩ := max_lt_iff.1 (by rwa [Prod.dist_eq] at hd)
  obtain ⟨y, hy⟩ := hδ hz
  obtain ⟨y₀, hy₀⟩ := hδ hz₀
  have hby : ∀ v ∈ Icc (0 : ℝ) T, ‖y v‖ ≤ ρ := fun v hv => by
    rw [← radialMap_toNNReal_eq hy hv]; exact hb z hz v hv
  have hby₀ : ∀ v ∈ Icc (0 : ℝ) T, ‖y₀ v‖ ≤ ρ := fun v hv => by
    rw [← radialMap_toNNReal_eq hy₀ hv]; exact hb z₀ hz₀ v hv
  show dist (radialMap W u.toNNReal z) (radialMap W u₀.toNNReal z₀) < ε
  rw [radialMap_toNNReal_eq hy hu, radialMap_toNNReal_eq hy₀ hu₀]
  have h1 : dist (y u) (y₀ u) ≤ dist z z₀ * K := by
    have := dist_le_of_trajectories_ODE_of_mem (v := radField W)
      (s := fun _ => closedBall (0 : ℂ) ρ)
      (fun r _ => radQ_field_lipschitz (cis (-W r.toNNReal)) (norm_cis _) hρ)
      (diskSol_continuousOn hy) (diskSol_hasDerivWithinAt_Ici hy)
      (fun r hr => mem_closedBall_zero_iff.2 (hby r (Ico_subset_Icc_self hr)))
      (diskSol_continuousOn hy₀) (diskSol_hasDerivWithinAt_Ici hy₀)
      (fun r hr => mem_closedBall_zero_iff.2 (hby₀ r (Ico_subset_Icc_self hr)))
      (δ := dist z z₀) (by rw [hy.1, hy₀.1]) u hu
    refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) dist_nonneg)
    rw [sub_zero]; exact mul_le_mul_of_nonneg_left hu.2 (NNReal.coe_nonneg _)
  have h2 : dist (y₀ u) (y₀ u₀) ≤ M * dist u u₀ := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => hy₀.2.2 x hx) (fun x hx => norm_radField_le (norm_cis _) hρ (hby₀ x hx)) hu₀ hu
  have h3 : ε / (2 * (K + M + 1)) * (K + M) < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]; nlinarith
  calc dist (y u) (y₀ u₀) ≤ dist (y u) (y₀ u) + dist (y₀ u) (y₀ u₀) := dist_triangle _ _ _
    _ ≤ dist z z₀ * K + M * dist u u₀ := add_le_add h1 h2
    _ ≤ ε / (2 * (K + M + 1)) * K + M * (ε / (2 * (K + M + 1))) :=
        add_le_add (mul_le_mul_of_nonneg_right hdz.le hK0) (mul_le_mul_of_nonneg_left hdu.le hM0)
    _ = ε / (2 * (K + M + 1)) * (K + M) := by ring
    _ < ε := h3

theorem continuousOn_radField {α : Type*} [TopologicalSpace α] {S : Set α} {pr : α → ℝ}
    (hpr : ContinuousOn pr S) (hprS : MapsTo pr S (Icc 0 (T : ℝ))) {f : α → ℂ}
    (hf : ContinuousOn f S) (hfD : ∀ p ∈ S, ‖f p‖ < 1) :
    ContinuousOn (fun p => radField W (pr p) (f p)) S := by
  have hc : ContinuousOn (fun p => cis (-W (pr p).toNNReal)) S :=
    continuous_cis_loew.comp_continuousOn (hW.comp hpr hprS).neg
  have hξ : ContinuousOn (fun p => f p * cis (-W (pr p).toNNReal)) S := hf.mul hc
  have hne : ∀ p ∈ S, 1 - f p * cis (-W (pr p).toNNReal) ≠ 0 := by
    intro p hp h
    have := congrArg norm (sub_eq_zero.1 h).symm
    rw [norm_mul, norm_cis, mul_one, norm_one] at this
    linarith [hfD p hp]
  exact hf.mul ((continuousOn_const.add hξ).div (continuousOn_const.sub hξ) hne)

/-- **The Loewner equation integrated in time.** -/
theorem radialMap_sub_eq_integral {z : ℂ} {y : ℝ → ℂ} (hy : DiskSol W T z y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    radialMap W t.toNNReal z - z = ∫ u in (0 : ℝ)..t, radField W u (radialMap W u.toNNReal z) := by
  have hsub : Icc 0 t ⊆ Icc 0 (T : ℝ) := Icc_subset_Icc_right ht.2
  have hderiv : ∀ x ∈ Ioo 0 t, HasDerivAt y (radField W x (y x)) x := fun x hx =>
    (hy.2.2 x ⟨hx.1.le, hx.2.le.trans ht.2⟩).hasDerivAt (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2))
  have hcont : ContinuousOn (fun u => radField W u (y u)) (Icc 0 t) :=
    continuousOn_radField hW continuousOn_id (fun u hu => hsub hu)
      ((diskSol_continuousOn hy).mono hsub)
      fun u hu => mem_ball_zero_iff.1 (show y u ∈ ball (0 : ℂ) 1 from hy.2.1 (hsub hu))
  have hcongr : EqOn (fun u => radField W u (radialMap W u.toNNReal z))
      (fun u => radField W u (y u)) (uIcc 0 t) := by
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    simp only [radialMap_toNNReal_eq hy (hsub hu)]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    ht.1 ((diskSol_continuousOn hy).mono hsub) hderiv (hcont.intervalIntegrable_of_Icc ht.1),
    radialMap_toNNReal_eq hy ht, hy.1]

/-- **The second coefficient of the radial map** (IG.tex `k̇_t = 2 eᵗ W_t`, radial form). -/
theorem coef2_radialMap
    (hg : ∀ u : ℝ≥0, u ≤ T → DifferentiableOn ℂ (radialMap W u) (radialDomain W u))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (Real.exp (-t) : ℂ) * coef2 (radialMap W t.toNNReal) =
      ∫ u in (0 : ℝ)..t, 2 * (Real.exp u : ℂ) * cis (-W u.toNNReal) := by
  obtain ⟨ε, hε, hεb⟩ := Metric.isOpen_iff.1 (RadGen.isOpen_radialDomain hW) 0
    (RadGen.zero_mem_radialDomain hW)
  have hδ0 : 0 < ε / 2 := half_pos hε
  have hδ : closedBall (0 : ℂ) (ε / 2) ⊆ radialDomain W T :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεb
  set δ := ε / 2 with hδdef
  have hle : ∀ u ∈ Icc (0 : ℝ) T, u.toNNReal ≤ T := fun u hu => by
    rw [Real.toNNReal_le_iff_le_coe]; exact hu.2
  have hdom : ∀ u ∈ Icc (0 : ℝ) T, closedBall (0 : ℂ) δ ⊆ radialDomain W u.toNNReal :=
    fun u hu => hδ.trans (radialDomain_anti (hle u hu))
  have hdiff : ∀ u ∈ Icc (0 : ℝ) T,
      DifferentiableOn ℂ (radialMap W u.toNNReal) (closedBall 0 δ) :=
    fun u hu => (hg _ (hle u hu)).mono (hdom u hu)
  have hYD : ∀ u ∈ Icc (0 : ℝ) T, ∀ z ∈ closedBall (0 : ℂ) δ, ‖radialMap W u.toNNReal z‖ < 1 :=
    fun u hu z hz => mem_ball_zero_iff.1
      (show radialMap W u.toNNReal z ∈ ball (0 : ℂ) 1 from radialMap_mem (hdom u hu hz))
  have hY := continuousOn_radialMap_prod hW hδ
  have hcm : ∀ θ, circleMap 0 δ θ ∈ closedBall (0 : ℂ) δ := fun θ =>
    sphere_subset_closedBall (circleMap_mem_sphere 0 hδ0.le θ)
  have hcm0 : ∀ θ, circleMap 0 δ θ ≠ 0 := fun θ => circleMap_ne_center hδ0.ne'
  have hsph0 : ∀ z ∈ sphere (0 : ℂ) δ, z ^ 3 ≠ 0 := fun z hz => pow_ne_zero 3 (by
    rintro rfl; rw [mem_sphere_zero_iff_norm, norm_zero] at hz; linarith)
  have hdc : (fun p : ℝ × ℝ => deriv (circleMap 0 δ) p.1) = fun p => circleMap 0 δ p.1 * I :=
    funext fun p => deriv_circleMap 0 δ p.1
  have hdcc : Continuous fun p : ℝ × ℝ => deriv (circleMap 0 δ) p.1 := by
    rw [hdc]; exact ((continuous_circleMap 0 δ).comp continuous_fst).mul continuous_const
  have hcmc : Continuous fun p : ℝ × ℝ => circleMap 0 δ p.1 ^ 3 :=
    ((continuous_circleMap 0 δ).comp continuous_fst).pow 3
  set a : ℝ → ℂ := fun u => coef2 (radialMap W u.toNNReal) with ha
  set f : ℝ → ℂ := fun u => 2 * (Real.exp u : ℂ) ^ 2 * cis (-W u.toNNReal) with hf
  have ha_eq : ∀ u ∈ Icc (0 : ℝ) T,
      (∮ z in C(0, δ), radialMap W u.toNNReal z / z ^ 3) = (2 * π * I) * a u :=
    fun u hu => coef2_eq_circleIntegral hδ0 (radialMap_zero W _) (hdiff u hu)
  -- the coefficient of the field
  have hcoefu : ∀ u ∈ Icc (0 : ℝ) T,
      (∮ z in C(0, δ), radField W u (radialMap W u.toNNReal z) / z ^ 3) =
        (2 * π * I) * (a u + f u) := by
    intro u hu
    have hR0 : radialMap W u.toNNReal 0 = 0 := radialMap_zero W _
    have hRc := (hdiff u hu).mul_const (cis (-W u.toNNReal))
    have hGd : DifferentiableOn ℂ (fun z => radialMap W u.toNNReal z *
        radQ (radialMap W u.toNNReal z * cis (-W u.toNNReal))) (closedBall 0 δ) := by
      refine (hdiff u hu).mul (((differentiableOn_const 1).add hRc).div
        ((differentiableOn_const 1).sub hRc) fun z hz h => ?_)
      have := congrArg norm (sub_eq_zero.1 h).symm
      rw [norm_mul, norm_cis, mul_one, norm_one] at this
      linarith [hYD u hu z hz]
    have h := coef2_eq_circleIntegral hδ0 (by simp [hR0]) hGd
    rw [coef2_radField (closedBall_mem_nhds 0 hδ0) (hdiff u hu) hR0,
      RadGen.deriv_radialMap_zero (T := u.toNNReal) (hW.mono (Icc_subset_Icc_right (by
        rw [Real.coe_toNNReal _ hu.1]; exact hu.2))), Real.coe_toNNReal _ hu.1] at h
    exact h
  -- the integral equation
  have hint : ∀ t ∈ Icc (0 : ℝ) T, a t = ∫ u in (0 : ℝ)..t, (a u + f u) := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 (T : ℝ) := Icc_subset_Icc_right ht.2
    have h2 := coef2_eq_circleIntegral hδ0 (h := id) rfl differentiableOn_id
    rw [coef2_id, mul_zero] at h2
    have hci1 : CircleIntegrable (fun z => radialMap W t.toNNReal z / z ^ 3) 0 δ :=
      ContinuousOn.circleIntegrable hδ0.le (((hdiff t ht).continuousOn.mono
        sphere_subset_closedBall).div (continuousOn_id.pow 3) hsph0)
    have hci2 : CircleIntegrable (fun z => id z / z ^ 3) 0 δ :=
      ContinuousOn.circleIntegrable hδ0.le (continuousOn_id.div (continuousOn_id.pow 3) hsph0)
    have h3 : (∮ z in C(0, δ), radialMap W t.toNNReal z / z ^ 3) =
        ∮ z in C(0, δ), (∫ u in (0 : ℝ)..t, radField W u (radialMap W u.toNNReal z)) / z ^ 3 := by
      have h3' : (∮ z in C(0, δ), radialMap W t.toNNReal z / z ^ 3) =
          (∮ z in C(0, δ), radialMap W t.toNNReal z / z ^ 3) - ∮ z in C(0, δ), id z / z ^ 3 := by
        rw [h2, sub_zero]
      rw [h3', ← circleIntegral.integral_sub hci1 hci2]
      refine circleIntegral.integral_congr hδ0.le fun z hz => ?_
      obtain ⟨y, hy⟩ := hδ (sphere_subset_closedBall hz)
      simp only [id]
      rw [← sub_div, radialMap_sub_eq_integral hW hy ht]
    let Hf : ℝ → ℝ → ℂ := fun θ u => deriv (circleMap 0 δ) θ •
      (radField W u (radialMap W u.toNNReal (circleMap 0 δ θ)) / circleMap 0 δ θ ^ 3)
    have hfS : ContinuousOn (fun p : ℝ × ℝ => radialMap W p.2.toNNReal (circleMap 0 δ p.1))
        (Icc 0 (2 * π) ×ˢ Icc 0 t) :=
      hY.comp (continuous_snd.prodMk ((continuous_circleMap 0 δ).comp continuous_fst)).continuousOn
        fun p hp => ⟨hsub hp.2, hcm _⟩
    have hR := continuousOn_radField hW continuous_snd.continuousOn (fun p hp => hsub hp.2) hfS
      fun p hp => hYD p.2 (hsub hp.2) _ (hcm _)
    have hH : ContinuousOn (uncurry Hf) (Icc 0 (2 * π) ×ˢ Icc 0 t) :=
      hdcc.continuousOn.smul (hR.div hcmc.continuousOn fun p _ => pow_ne_zero 3 (hcm0 _))
    have h4 : (∮ z in C(0, δ), (∫ u in (0 : ℝ)..t, radField W u (radialMap W u.toNNReal z)) /
        z ^ 3) = ∫ u in (0 : ℝ)..t, ∮ z in C(0, δ), radField W u (radialMap W u.toNNReal z) /
          z ^ 3 := by
      have e1 : (∮ z in C(0, δ), (∫ u in (0 : ℝ)..t, radField W u (radialMap W u.toNNReal z)) /
          z ^ 3) = ∫ θ in (0 : ℝ)..2 * π, ∫ u in (0 : ℝ)..t, Hf θ u := by
        unfold circleIntegral
        refine intervalIntegral.integral_congr fun θ _ => ?_
        simp only [Hf, smul_eq_mul]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
      rw [e1, intervalIntegral_swap Real.two_pi_pos.le ht.1 hH]
      rfl
    have h5 : (∫ u in (0 : ℝ)..t, ∮ z in C(0, δ), radField W u (radialMap W u.toNNReal z) /
        z ^ 3) = (2 * π * I) * ∫ u in (0 : ℝ)..t, (a u + f u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le ht.1] at hu
      exact hcoefu u (hsub hu)
    have := (ha_eq t ht).symm.trans (h3.trans (h4.trans h5))
    exact mul_left_cancel₀ Complex.two_pi_I_ne_zero this
  -- continuity of the coefficient and of the forcing
  have hac : ContinuousOn a (Icc 0 (T : ℝ)) := by
    let g : ℝ → ℝ → ℂ := fun u θ => deriv (circleMap 0 δ) θ •
      (radialMap W u.toNNReal (circleMap 0 δ θ) / circleMap 0 δ θ ^ 3)
    have hgS : ContinuousOn (uncurry g) (Icc 0 (T : ℝ) ×ˢ univ) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => radialMap W p.1.toNNReal (circleMap 0 δ p.2))
          (Icc 0 (T : ℝ) ×ˢ univ) :=
        hY.comp (continuous_fst.prodMk
          ((continuous_circleMap 0 δ).comp continuous_snd)).continuousOn
          fun p hp => ⟨hp.1, hcm _⟩
      have hd2 : Continuous fun p : ℝ × ℝ => deriv (circleMap 0 δ) p.2 := by
        rw [show (fun p : ℝ × ℝ => deriv (circleMap 0 δ) p.2) = fun p => circleMap 0 δ p.2 * I
          from funext fun p => deriv_circleMap 0 δ p.2]
        exact ((continuous_circleMap 0 δ).comp continuous_snd).mul continuous_const
      have hc2 : Continuous fun p : ℝ × ℝ => circleMap 0 δ p.2 ^ 3 :=
        ((continuous_circleMap 0 δ).comp continuous_snd).pow 3
      exact hd2.continuousOn.smul (h1.div hc2.continuousOn fun p _ => pow_ne_zero 3 (hcm0 _))
    refine ((continuousOn_intervalIntegral_param T.coe_nonneg 0 (2 * π) hgS).const_smul
      (2 * π * I)⁻¹).congr fun u hu => ?_
    have := ha_eq u hu
    show a u = (2 * π * I)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, g u θ
    rw [show (∫ θ in (0 : ℝ)..2 * π, g u θ) = ∮ z in C(0, δ), radialMap W u.toNNReal z / z ^ 3
      from rfl, this, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]
  have hfc : ContinuousOn f (Icc 0 (T : ℝ)) :=
    ((continuous_const.mul
      ((Complex.continuous_ofReal.comp Real.continuous_exp).pow 2)).continuousOn).mul
      (continuous_cis_loew.comp_continuousOn hW.neg)
  rw [show coef2 (radialMap W t.toNNReal) = a t from rfl, solve_linear hac hfc hint ht]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have e := exp_mul_exp_neg u
  simp only [hf]
  linear_combination (2 * (Real.exp u : ℂ) * cis (-W u.toNNReal)) * e

end Radial

/-- The radial maps of the inward driver are holomorphic on their domains. -/
theorem differentiableOn_radialMap_ray {a : PlaneRay} {s : ℝ} {t : ℝ≥0} (hs : a.atTip s)
    (ht : a.atTip (s + t)) (hstep : a.step s t) :
    DifferentiableOn ℂ (radialMap (a.inward s).W t) (radialDomain (a.inward s).W t) := by
  have h0 := zero_mem_trace a s
  have hK : a.trace s ⊆ a.trace (s + t) := trace_mono a (by linarith [t.coe_nonneg])
  have hdom := cmpDom_eq_radialDomain hs hstep
  have h1 := (isConformalBijection_cmpMap hs.1 ht.1 hK h0).1
  rw [hdom] at h1
  exact h1.congr fun w hw => (cmpMap_eq_radialMap ht hstep hw).symm

/-- **The Loewner equation of the coefficient along a generated ray** (IG.tex (first),
`k̇ = 2 eᵗ W`): `k_{s+t} = k_s + eˢ ∫₀ᵗ 2 eᵘ cis(−W_u) du` for the inward driver `W`. -/
theorem kCoef_add_integral {a : PlaneRay} {s : ℝ} {T : ℝ≥0} (hs : a.atTip s)
    (hgen : ∀ u : ℝ≥0, u ≤ T → a.atTip (s + u) ∧ a.step s u)
    (hW : ContinuousOn (fun r : ℝ => (a.inward s).W r.toNNReal) (Icc 0 (T : ℝ)))
    {t : ℝ≥0} (ht : t ≤ T) :
    kCoef a (s + t) = kCoef a s +
      (Real.exp s : ℂ) *
        ∫ u in (0 : ℝ)..t, 2 * (Real.exp u : ℂ) * cis (-(a.inward s).W u.toNNReal) := by
  obtain ⟨hst, hstep⟩ := hgen t ht
  have h := coef2_radialMap hW (fun u hu => differentiableOn_radialMap_ray hs (hgen u hu).1
    (hgen u hu).2) (t := t) ⟨t.coe_nonneg, by exact_mod_cast ht⟩
  rw [Real.toNNReal_coe] at h
  rw [kCoef_add hs hst hstep, ← h]
  have e1 : ((Real.exp (s - t) : ℝ) : ℂ) = (Real.exp s : ℂ) * (Real.exp (-(t : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
  rw [e1]; ring

end IGBlueprint.Lib.N21_3
