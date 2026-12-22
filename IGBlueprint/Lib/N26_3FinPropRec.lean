import IGBlueprint.Lib.N26_3FinProper
import IGBlueprint.Lib.N26_3FinApprox
import IGBlueprint.Lib.N25_2GffLaw

/-!
# Node 26.3: recovery of the absolute field in a proper background

* `translated`: translates of a profile as tests of a window.
* `gff_small`: second moments of uniformly small tests in a compact set.
* `recovers_proper`: with divergent capacities the geometric traces determine the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N26_3Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin LQGMetric

/-- a translate of a profile, when it fits into the window -/
theorem translated (U : Window) (p : TestC) {r : ℝ} (hp : ∀ w, p w ≠ 0 → ‖w‖ ≤ r) (a : ℂ)
    (h : closedBall a r ⊆ points U) : ∃ φ : Test U, ∀ w, φ w = p (w - a) := by
  have hsub : tsupport (fun w => p (w - a)) ⊆ closedBall a r := by
    refine closure_minimal (fun w hw => ?_) isClosed_closedBall
    rw [mem_closedBall, dist_eq_norm]
    exact hp _ hw
  exact ⟨⟨fun w => p (w - a), p.contDiff.comp (contDiff_id.sub contDiff_const),
    p.hasCompactSupport.comp_homeomorph (Homeomorph.subRight a), hsub.trans h⟩, fun _ => rfl⟩

theorem second_moment (μ : ℝ) (v : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂gaussianReal μ v = ENNReal.ofReal (μ ^ 2 + v) := by
  have h1 : MemLp (fun x : ℝ => x) 2 (gaussianReal μ v) := memLp_id_gaussianReal 2
  have h2 := variance_eq_sub h1
  have h3 : Var[fun x : ℝ => x; gaussianReal μ v] = v := variance_id_gaussianReal
  have h4 : ∫ x, x ∂gaussianReal μ v = μ := integral_id_gaussianReal
  rw [← ofReal_integral_eq_lintegral_ofReal h1.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  congr 1
  rw [h3, h4] at h2
  have h5 : (∫ x, ((fun x : ℝ => x) ^ 2) x ∂gaussianReal μ v) = ∫ x, x ^ 2 ∂gaussianReal μ v := rfl
  rw [h5] at h2
  linarith

/-- **Small tests have small pairings.** -/
theorem gff_small {U : Window} {m : ℂ → ℝ} (hG : Greenian U) (hm : Harmonic (points U) m)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U}
    (hh : HasLawOn P h (gffLaw U m)) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Test U, tsupport (g : ℂ → ℝ) ⊆ K → ∀ s : ℝ, 0 ≤ s →
      (∀ w, |g w| ≤ s) → ∫⁻ ω, ENNReal.ofReal (h ω g ^ 2) ∂P ≤ ENNReal.ofReal (C * s ^ 2) := by
  have hmc : ContinuousOn m (points U) := fun w hw => (hm w hw).1.continuousAt.continuousWithinAt
  have hgff := N25_2.gff_gffLaw hG.2 (hmc.locallyIntegrableOn U.isOpen.measurableSet)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨C, hC, hb⟩ := green_small (A := U) (anch_of_adm hG.2 hG.1) hG.1 R
  have hmi : IntegrableOn (fun w => |m w|) K := (hmc.mono hKU).abs.integrableOn_compact hK
  set I := ∫ w in K, |m w| with hI
  refine ⟨I ^ 2 + C, by positivity, fun g hg s hs hgs => ?_⟩
  have h1 : ∫⁻ ω, ENNReal.ofReal (h ω g ^ 2) ∂P =
      ∫⁻ T, ENNReal.ofReal ((T : Fld U) g ^ 2) ∂gffLaw U m :=
    lintegral_law (f := fun T : Fld U => ENNReal.ofReal (T g ^ 2)) hh
      ((measurable_distOn_apply g).pow_const 2).ennreal_ofReal.aemeasurable
  have h2 := gff_law hgff g
  have h3 : ∫⁻ T, ENNReal.ofReal ((T : Fld U) g ^ 2) ∂gffLaw U m =
      ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(gffLaw U m).map (fun T : Fld U => T g) :=
    (lintegral_map (f := fun x : ℝ => ENNReal.ofReal (x ^ 2))
      (measurable_id.pow_const 2).ennreal_ofReal (measurable_distOn_apply g)).symm
  rw [h1, h3, show (fun T : Fld U => T g) = fun T : Fld U => (id T) g from rfl, h2, second_moment]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : greenCov (points U) g g ≤ C * s ^ 2 :=
    hb ⟨g, g.contDiff, g.hasCompactSupport, subset_univ _⟩ (hg.trans hR) s hs hgs
  have h5 : |∫ w, m w * g w| ≤ s * I := by
    have e : ∫ w, m w * g w = ∫ w in K, m w * g w :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
        rw [show g w = 0 from image_eq_zero_of_notMem_tsupport fun h => hw (hg h), mul_zero]).symm
    rw [e]
    have h8 := norm_integral_le_of_norm_le (f := fun w => m w * g w) (hmi.const_mul s)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hgs w) (abs_nonneg _))
    rwa [Real.norm_eq_abs, integral_const_mul] at h8
  have h6 : (∫ w, m w * g w) ^ 2 ≤ (s * I) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h5 2
  have h7 : ((greenCov (points U) g g).toNNReal : ℝ) ≤ C * s ^ 2 := by
    rw [Real.coe_toNNReal']; exact max_le h4 (by positivity)
  nlinarith

theorem comb_apply {U : Window} (f : Test U) (J : Finset ℕ) (c : ℕ → ℝ) (φ : ℕ → Test U) (w : ℂ) :
    (f - ∑ j ∈ J, c j • φ j) w = f w - ∑ j ∈ J, c j * φ j w := by
  have h : (∑ j ∈ J, c j • φ j : Test U) w = ∑ j ∈ J, c j * φ j w := by
    classical
    induction J using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl
  rw [← h]; rfl

/-- **Combinations of translates of one profile in a window.** -/
theorem exists_net {U : Window} {z : ℕ → ℂ} (hz : points U ⊆ closure (range z)) (f : Test U) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ points U ∧ ∀ s : ℝ, 0 < s → ∃ r : ℝ, 0 < r ∧
      ∀ p : TestC, (∀ w, 0 ≤ p w) → ∫ w, p w = 1 → (∀ w, p w ≠ 0 → ‖w‖ ≤ r) →
        ∃ (J : Finset ℕ) (c : ℕ → ℝ) (φ : ℕ → Test U), ∑ j ∈ J, |c j| ≤ ∫ w, |f w| ∧
          ∑ j ∈ J, c j = ∫ w, f w ∧
          (∀ j ∈ J, closedBall (z j) r ⊆ K ∧ ∀ w, φ j w = p (w - z j)) ∧
          tsupport ⇑(f - ∑ j ∈ J, c j • φ j) ⊆ K ∧ ∀ w, |(f - ∑ j ∈ J, c j • φ j) w| ≤ s := by
  classical
  set K₀ := tsupport (f : ℂ → ℝ) with hK₀
  have hK₀c : IsCompact K₀ := f.hasCompactSupport
  obtain ⟨δ, hδ, hδU⟩ := hK₀c.exists_cthickening_subset_open U.isOpen f.tsupport_subset
  refine ⟨cthickening δ K₀, hK₀c.cthickening, hδU, fun s hs => ?_⟩
  obtain ⟨ρ, hρ, hosc⟩ := Metric.uniformContinuous_iff.1
    (f.hasCompactSupport.uniformContinuous_of_continuous f.continuous) (s / 2) (half_pos hs)
  set r := min (ρ / 2) (δ / 2) with hr
  have hr0 : 0 < r := lt_min (half_pos hρ) (half_pos hδ)
  have hrρ : r < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hrδ : 2 * r ≤ δ := by linarith [min_le_right (ρ / 2) (δ / 2)]
  refine ⟨r, hr0, fun p hp0 hp1 hps => ?_⟩
  obtain ⟨J, c, h1, h2, h3, h4⟩ := exists_combination f.continuous f.hasCompactSupport p.continuous
    p.hasCompactSupport hp0 hp1 hr0 (half_pos hs) hps (fun x y hxy => by
      have := (hosc (hxy.trans_lt hrρ)).le
      rwa [Real.dist_eq] at this) (f.tsupport_subset.trans hz)
  have hball : ∀ j ∈ J, closedBall (z j) r ⊆ cthickening δ K₀ := fun j hj w hw => by
    obtain ⟨x, hx, hxz⟩ := h3 j hj
    refine mem_cthickening_of_dist_le w x δ K₀ hx ?_
    have := dist_triangle w (z j) x
    rw [mem_closedBall] at hw
    rw [dist_comm] at hxz
    linarith
  have hφ : ∀ j, ∃ φ : Test U, j ∈ J → ∀ w, φ w = p (w - z j) := fun j => by
    by_cases hj : j ∈ J
    · obtain ⟨φ, hφ⟩ := translated U p hps (z j) ((hball j hj).trans hδU)
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose φ hφ using hφ
  have hval : ∀ w, (f - ∑ j ∈ J, c j • φ j) w = f w - ∑ j ∈ J, c j * p (w - z j) := fun w => by
    rw [comb_apply]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [hφ j hj]
  refine ⟨J, c, φ, h1, h2, fun j hj => ⟨hball j hj, hφ j hj⟩, ?_, fun w => ?_⟩
  · refine closure_minimal (fun w hw => ?_) isClosed_cthickening
    by_contra hwK
    refine hw ?_
    rw [hval, image_eq_zero_of_notMem_tsupport fun h => hwK (self_subset_cthickening _ h),
      Finset.sum_eq_zero, sub_zero]
    intro j hj
    have : p (w - z j) = 0 := by
      by_contra h0
      exact hwK (hball j hj (by rw [mem_closedBall, dist_eq_norm]; exact hps _ h0))
    rw [this, mul_zero]
  · rw [hval]
    exact (h4 w).trans_eq (by ring)

/-- the choice of a mesh for a bounded quadratic form -/
theorem mesh {C ε : ℝ} (hC : 0 ≤ C) : C * (ε / (C + 1)) ^ 2 ≤ ε ^ 2 := by
  rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ε, mul_nonneg hC (sq_nonneg ε), mul_nonneg (mul_nonneg hC hC) (sq_nonneg ε)]

/-- **Proper backgrounds with divergent capacities.** -/
theorem recovers_proper (h22 : H22) (h26 : H26) {Ω : Type} [MeasurableSpace Ω] {b : Background}
    {k : ℝ} {P : Measure Ω} {z : ℕ → ℂ} {θ : ℕ → ℝ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hd : denseList b.U z) (hs : SameField b k P z θ h γ) (hU : b.U ≠ ⊤)
    (hdiv : ∀ᵐ x ∂P, ∀ i, divergent b.U (geometries b.U z (γ x) i)) :
    Recovers P (fun x => geometries b.U z (γ x)) h := by
  obtain ⟨hk, ⟨hval, -, -⟩, hP, hlaw, -⟩ := id hs
  obtain ⟨hG, -, hm, -⟩ : Greenian b.U ∧ b.U ≠ ⊤ ∧ Harmonic (points b.U) b.m ∧ _ :=
    hval.resolve_right fun h => hU h.1
  rw [Background.law, ite_eq_right hU] at hlaw
  have hray := fun i => exists_properRay h22 hs hU i
  have hZ : AEMeasurable (fun x => geometries b.U z (γ x)) P := aemeasurable_pi_iff.2 fun i => by
    obtain ⟨c, W, V, m, J, H⟩ := hray i
    exact H.aem_geometry
  refine ⟨hZ, Rd.field fun f => ?_⟩
  obtain ⟨K, hK, hKU, hnet⟩ := exists_net hd.2 f
  obtain ⟨C, hC, hsmall⟩ := gff_small hG hm hlaw hK hKU
  refine rd_of_combination hZ hlaw.1 (A := ∫ w, |f w|) fun ε hε => ?_
  have hs0 : 0 < ε / (C + 1) := by positivity
  obtain ⟨r, hr, hcomb⟩ := hnet _ hs0
  have hη : 0 < ε ^ 2 / (2 * π) ^ 3 := by positivity
  obtain ⟨a, ha, har, p, hp1, hp2, hp3, hp4⟩ := exists_profile hη hr
  have hp4' : (2 * π) ^ 3 * wsq p 0 ≤ ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hp4; linarith
  obtain ⟨J, c, φ, h1, -, h3, h4, h5⟩ := hcomb p hp2 hp3 fun w hw =>
    (show ‖w‖ ∈ Ioo a r from hp1 (subset_tsupport _ hw)).2.le
  have hY : ∀ j, ∃ Y : Ω → ℝ, j ∈ J → Rd P (fun x => geometries b.U z (γ x)) Y ∧
      eLpNorm (fun x => h x (φ j) - Y x) 2 P ≤ ENNReal.ofReal ε := fun j => by
    by_cases hj : j ∈ J
    · obtain ⟨c', W, V, m, J', H⟩ := hray j
      obtain ⟨Y, hY1, hY2⟩ := H.near h26 hk (hdiv.mono fun x hx => hx j) p ha hp1
        ((h3 j hj).1.trans hKU) (φ j) fun w => by rw [(h3 j hj).2, add_sub_cancel_right]
      exact ⟨Y, fun _ => ⟨Rd.of_read (measurable_pi_apply j) (ae_of_all _ fun _ => rfl) hY1,
        eLp_le_of_sq hε.le hp4' hY2⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose Y hY using hY
  exact ⟨J, c, φ, Y, hY, h1, eLp_le_of_sq hε.le (mesh hC) (hsmall _ h4 _ hs0.le h5)⟩

/-- **Divergence at a thick boundary for all rays.** -/
theorem large_proper (h22 : H22) {Ω : Type} [MeasurableSpace Ω] {b : Background}
    {k : ℝ} {P : Measure Ω} {z : ℕ → ℂ} {θ : ℕ → ℝ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hs : SameField b k P z θ h γ) (hU : b.U ≠ ⊤) (ht : thickBoundary b.U) :
    ∀ᵐ x ∂P, ∀ i, divergent b.U (geometries b.U z (γ x) i) := by
  refine ae_all_iff.2 fun i => ?_
  obtain ⟨c, W, V, m, J, H⟩ := exists_properRay h22 hs hU i
  exact H.divergent (hs.2.2.2.2 i).1 ht

end IGBlueprint.Lib.N26_3Fin
