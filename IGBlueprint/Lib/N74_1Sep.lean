import IGBlueprint.Lib.N74_1Acc

/-!
# Node 74.1: uniform separation of the accesses (`ChartSep`)

(IG.tex, proof of Lemma "Comparing the four accesses with the seed derivative": "In the outer
rescaling `p_t` and `b` have moduli `1/8` and `8`, so both access pairs in `h` stay separated and
away from the seed".)

* `sarg_invert`, `sarg_translate_le`, `sdist_toPole_le`, `sdist_toPole_symm_le`: the Möbius map
  `x ↦ 1/(x - y)` and its inverse are Lipschitz for the spherical distance, with constant
  `π (1 + ‖y‖²)`;
* `chord_crosscut_s`: the short crosscut of `N74_1Gap.chord_crosscut` for an exterior map of any
  capacity;
* `extended_comp`, `exists_rec`: a chart of the complement of the trace centred at `y₀`, followed by
  `x ↦ 1/(x - y₀)` and a rotation, is an exterior map of the recentred trace `Kr A y₀`;
* `ubc_chart`: uniform boundary continuity of the charts with a far centre, from
  `N74_1Ubc.cap_small`, `chord_crosscut_s` and the arc modulus of the family;
* `arc_const`, `acc_sep`: an arc of the circle between two accesses of an interior point on which
  the chart misses both ends is mapped to that point (non-interlacing), so near accesses would
  make the chart constant on an arc;
* `chartSep`: `N74_1Acc.ChartSep B d` for every `d`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal Real

namespace IGBlueprint.Lib.N74_1Sep

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N74_1Jordan
open IGBlueprint.Lib.SphereTopology

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "D" => ball (0 : ℂ) 1

/-! ### The Möbius recentring is Lipschitz -/

theorem g_pos (z : ℂ) : 0 < Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_pos.2 (by positivity)

theorem sarg_pole_pt (w : ℂ) : sarg pole (pt w) = 1 / Real.sqrt (1 + ‖w‖ ^ 2) := rfl

theorem sarg_pt_pole (w : ℂ) : sarg (pt w) pole = 1 / Real.sqrt (1 + ‖w‖ ^ 2) := rfl

theorem sarg_comm (x y : Sph) : sarg x y = sarg y x := by
  induction x using OnePoint.rec with
  | infty => induction y using OnePoint.rec <;> rfl
  | coe z =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      change sarg (pt z) (pt w) = sarg (pt w) (pt z)
      rw [N74_1Prefix.sarg_pt, N74_1Prefix.sarg_pt, norm_sub_rev, mul_comm]

theorem sarg_pt_zero_pt (w : ℂ) (hw : w ≠ 0) :
    sarg (pt 0) (pt w⁻¹) = 1 / Real.sqrt (1 + ‖w‖ ^ 2) := by
  rw [N74_1Prefix.sarg_pt, zero_sub, norm_neg, norm_zero]
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [norm_inv, show 1 + ‖w‖⁻¹ ^ 2 = (1 + ‖w‖ ^ 2) / ‖w‖ ^ 2 by field_simp; ring,
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hn.le]
  have := g_pos w
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one,
    one_mul]
  field_simp

theorem sarg_pole_inv (w : ℂ) (hw : w ≠ 0) : sarg pole (pt w⁻¹) = sarg (pt 0) (pt w) := by
  have := sarg_pt_zero_pt w⁻¹ (inv_ne_zero hw)
  rw [inv_inv] at this
  rw [this, sarg_pole_pt]

/-- **Inversion is an isometry** of the chordal distance. -/
theorem sarg_invert (x y : Sph) : sarg (invert x) (invert y) = sarg x y := by
  have key : ∀ w : ℂ, sarg (invert pole) (invert (pt w)) = sarg pole (pt w) := by
    intro w
    rw [invert_pole]
    by_cases hw : w = 0
    · subst hw; rw [invert_pt_zero, sarg_pt_pole, sarg_pole_pt]
    · rw [invert_pt_of_ne hw, sarg_pt_zero_pt w hw, sarg_pole_pt]
  have key0 : ∀ w : ℂ, sarg (invert (pt 0)) (invert (pt w)) = sarg (pt 0) (pt w) := by
    intro w
    rw [invert_pt_zero]
    by_cases hw : w = 0
    · subst hw; rw [invert_pt_zero, sarg_self, sarg_self]
    · rw [invert_pt_of_ne hw, sarg_pole_inv w hw]
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rw [sarg_self, sarg_self]
    | coe w => exact key w
  | coe z =>
    induction y using OnePoint.rec with
    | infty =>
      change sarg (invert (pt z)) (invert pole) = sarg (pt z) pole
      rw [sarg_comm, key z, sarg_comm]
    | coe w =>
      change sarg (invert (pt z)) (invert (pt w)) = sarg (pt z) (pt w)
      by_cases hz : z = 0
      · subst hz; exact key0 w
      · by_cases hw : w = 0
        · subst hw
          rw [sarg_comm, key0 z, sarg_comm]
        · rw [invert_pt_of_ne hz, invert_pt_of_ne hw, N74_1Gap.sarg_inv hz hw]

theorem sq_le_trans (a c : ℂ) : 1 + ‖a‖ ^ 2 ≤ 2 * (1 + ‖c‖ ^ 2) * (1 + ‖a + c‖ ^ 2) := by
  have h : ‖a‖ ≤ ‖a + c‖ + ‖c‖ := by
    calc ‖a‖ = ‖(a + c) - c‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  have h2 : ‖a‖ ^ 2 ≤ (‖a + c‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a + c‖ - ‖c‖), sq_nonneg (‖a + c‖ * ‖c‖), norm_nonneg (a + c),
    norm_nonneg c]

theorem g_le (a c : ℂ) :
    Real.sqrt (1 + ‖a‖ ^ 2) ≤ Real.sqrt (2 * (1 + ‖c‖ ^ 2)) * Real.sqrt (1 + ‖a + c‖ ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (sq_le_trans a c)

theorem sqrt_le_self' {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

/-- **Translation is Lipschitz** for the chordal distance, with constant `2 (1 + ‖c‖²)`. -/
theorem sarg_translate_le (c : ℂ) (x y : Sph) :
    sarg (translate c x) (translate c y) ≤ 2 * (1 + ‖c‖ ^ 2) * sarg x y := by
  set L := 2 * (1 + ‖c‖ ^ 2) with hL
  have hL1 : 1 ≤ L := by rw [hL]; nlinarith [sq_nonneg ‖c‖]
  have hsq : Real.sqrt L ≤ L := sqrt_le_self' hL1
  have hpt : ∀ z : ℂ, translate c (pt z) = pt (z + c) := fun z => rfl
  have hpole : translate c pole = pole := rfl
  have hone : ∀ w : ℂ, sarg pole (pt (w + c)) ≤ L * sarg pole (pt w) := by
    intro w
    rw [sarg_pole_pt, sarg_pole_pt]
    have h1 := g_le w c
    have h2 := g_pos w
    have h3 := g_pos (w + c)
    rw [div_le_iff₀ h3, mul_comm, ← mul_assoc, mul_one_div, le_div_iff₀ h2]
    nlinarith [Real.sqrt_nonneg L]
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty =>
      change sarg (translate c pole) (translate c pole) ≤ L * sarg pole pole
      rw [hpole, sarg_self, mul_zero]
    | coe w =>
      change sarg (translate c pole) (translate c (pt w)) ≤ L * sarg pole (pt w)
      rw [hpole]; exact hone w
  | coe z =>
    induction y using OnePoint.rec with
    | infty =>
      change sarg (translate c (pt z)) (translate c pole) ≤ L * sarg (pt z) pole
      rw [hpole, sarg_comm, sarg_comm (pt z)]
      exact hone z
    | coe w =>
      change sarg (translate c (pt z)) (translate c (pt w)) ≤ L * sarg (pt z) (pt w)
      rw [hpt, hpt, N74_1Prefix.sarg_pt, N74_1Prefix.sarg_pt,
        show z + c - (w + c) = z - w by ring]
      have h1 := g_le z c
      have h2 := g_le w c
      have hz := g_pos z
      have hw := g_pos w
      have hz' := g_pos (z + c)
      have hw' := g_pos (w + c)
      rw [div_le_iff₀ (mul_pos hz' hw'), mul_comm L, mul_assoc, div_mul_eq_mul_div,
        le_div_iff₀ (mul_pos hz hw)]
      have hn := norm_nonneg (z - w)
      have hp : Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2) ≤
          L * (Real.sqrt (1 + ‖z + c‖ ^ 2) * Real.sqrt (1 + ‖w + c‖ ^ 2)) := by
        calc _ ≤ (Real.sqrt L * Real.sqrt (1 + ‖z + c‖ ^ 2)) *
              (Real.sqrt L * Real.sqrt (1 + ‖w + c‖ ^ 2)) :=
              mul_le_mul h1 h2 hw.le (by positivity)
          _ = (Real.sqrt L) ^ 2 * (Real.sqrt (1 + ‖z + c‖ ^ 2) * Real.sqrt (1 + ‖w + c‖ ^ 2)) := by
              ring
          _ = _ := by rw [Real.sq_sqrt (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hp hn]

theorem toPole_eq (y : ℂ) (x : Sph) : toPole y x = invert (translate (-y) x) := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change toPole y (pt z) = invert (translate (-y) (pt z))
    rw [toPole_apply_pt]
    rfl

theorem toPole_symm_eq (y : ℂ) (x : Sph) : (toPole y).symm x = translate y (invert x) := by
  rw [Homeomorph.symm_apply_eq, toPole_eq]
  have : translate (-y) (translate y (invert x)) = invert x := by
    induction (invert x) using OnePoint.rec with
    | infty => rfl
    | coe z => change pt (z + y + -y) = pt z; rw [add_neg_cancel_right]
  rw [this, invert_invert]

theorem sdist_le_pi_sarg (x y : Sph) : sdist x y ≤ π * sarg x y := sdist_le_pi_mul x y

/-- **The recentring is Lipschitz** for the spherical distance. -/
theorem sdist_toPole_le (y : ℂ) (x x' : Sph) :
    sdist (toPole y x) (toPole y x') ≤ π * (1 + ‖y‖ ^ 2) * sdist x x' := by
  rw [toPole_eq, toPole_eq]
  have h1 := sdist_le_pi_sarg (invert (translate (-y) x)) (invert (translate (-y) x'))
  rw [sarg_invert] at h1
  have h2 := sarg_translate_le (-y) x x'
  rw [norm_neg] at h2
  have h3 := two_sarg_le_sdist x x'
  calc _ ≤ π * sarg (translate (-y) x) (translate (-y) x') := h1
    _ ≤ π * (2 * (1 + ‖y‖ ^ 2) * sarg x x') := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
    _ = π * (1 + ‖y‖ ^ 2) * (2 * sarg x x') := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

theorem sdist_toPole_symm_le (y : ℂ) (x x' : Sph) :
    sdist ((toPole y).symm x) ((toPole y).symm x') ≤ π * (1 + ‖y‖ ^ 2) * sdist x x' := by
  rw [toPole_symm_eq, toPole_symm_eq]
  have h1 := sdist_le_pi_sarg (translate y (invert x)) (translate y (invert x'))
  have h2 := sarg_translate_le y (invert x) (invert x')
  rw [sarg_invert] at h2
  have h3 := two_sarg_le_sdist x x'
  calc _ ≤ π * sarg (translate y (invert x)) (translate y (invert x')) := h1
    _ ≤ π * (2 * (1 + ‖y‖ ^ 2) * sarg x x') := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
    _ = π * (1 + ‖y‖ ^ 2) * (2 * sarg x x') := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

theorem sdist_pt_le (z w : ℂ) : sdist (pt z) (pt w) ≤ π * ‖z - w‖ := by
  refine (sdist_le_pi_sarg _ _).trans (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
  rw [N74_1Prefix.sarg_pt]
  have hz := g_pos z
  have hw := g_pos w
  have h1 : 1 ≤ Real.sqrt (1 + ‖z‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [norm_nonneg z])
  have h2 : 1 ≤ Real.sqrt (1 + ‖w‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [norm_nonneg w])
  rw [div_le_iff₀ (mul_pos hz hw)]
  nlinarith [norm_nonneg (z - w), mul_le_mul h1 h2 zero_le_one hz.le]

/-! ### A short crosscut for any capacity -/

section ChordS

variable {K : Set ℂ} {F : SphereMap} {s : ℝ} (hF : reciprocalDisk K s F) (h0 : (0 : ℂ) ∈ K)
  {o : ℂ} (ho : ‖o‖ = 1)
include hF h0 ho

theorem differentiableOn_Hs : DifferentiableOn ℂ (N74_1Gap.H F o) D :=
  (N74_1Ray.differentiableOn_recip hF h0).comp (by fun_prop : Differentiable ℂ fun z : ℂ => -o * z).differentiableOn
    (N74_1Gap.mapsTo_rot ho)

theorem injOn_Hs : InjOn (N74_1Gap.H F o) D := by
  intro z hz w hw h
  have ho0 : -o ≠ 0 := neg_ne_zero.2 fun h => by rw [h, norm_zero] at ho; exact zero_ne_one ho
  exact mul_left_cancel₀ ho0 (N74_1Ray.injOn_recip hF h0 (N74_1Gap.mapsTo_rot ho hz)
    (N74_1Gap.mapsTo_rot ho hw) h)

/-- **A crosscut of good radius is short.** -/
theorem chord_crosscut_s {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hell : N74_1Area.ell (N74_1Sph.wt (N74_1Gap.H F o) D) (-1) r ≤ ENNReal.ofReal ε) :
    ∀ θ ∈ Icc (-gam r) (gam r), ∀ θ' ∈ Icc (-gam r) (gam r),
      sdist (F (pt (cc o r θ))) (F (pt (cc o r θ'))) ≤ 4 * π * ε := by
  have hD : ∀ {w : ℂ}, w ∈ D ↔ ‖w‖ < 1 := fun {w} => mem_ball_zero_iff
  have hbij := hF.1.1.2.2.1
  have hpole : F (pt 0) = pole := hF.2.1
  have hptinj : Function.Injective pt := OnePoint.coe_injective
  have hpt : Continuous pt := OnePoint.continuous_coe
  -- interior values
  have hfacts : ∀ {w : ℂ}, w ∈ D → w ≠ 0 →
      value (F (pt w)) ≠ 0 ∧ pt (value (F (pt w))) = F (pt w) := by
    intro w hw hw0
    have hin : F (pt w) ∈ unboundedComp K := hbij.mapsTo (mem_image_of_mem pt hw)
    have hnp : F (pt w) ≠ pole := fun h => by
      have := hbij.injOn (mem_image_of_mem pt hw)
        (mem_image_of_mem pt (hD.2 (by rw [norm_zero]; exact one_pos))) (h.trans hpole.symm)
      exact hw0 (hptinj this)
    have hv := N17_2Chart.pt_value hnp
    refine ⟨fun h => ?_, hv⟩
    rw [← hv, h] at hin
    exact N74_1Ray.pt_zero_notMem_unboundedComp h0 hin
  have hγ0 := gam_pos hr0 hr1
  have hγπ := gam_lt (r := r) hr0
  set G : ℝ → WithLp 2 (ℂ × ℝ) := fun θ => vec (F (pt (cc o r θ))) with hG
  -- the bound on the open crosscut
  have hopen : ∀ θ ∈ Ioo (-gam r) (gam r), ∀ θ' ∈ Ioo (-gam r) (gam r),
      ‖G θ - G θ'‖ ≤ 8 * ε := by
    have hmono : ∀ θ₁ ∈ Ioo (-gam r) (gam r), ∀ θ₂ ∈ Ioo (-gam r) (gam r), θ₁ ≤ θ₂ →
        ‖G θ₂ - G θ₁‖ ≤ 8 * ε := by
      intro θ₁ h₁ θ₂ h₂ h12
      have hsub : Icc θ₁ θ₂ ⊆ Ioo (-gam r) (gam r) := fun t ht =>
        ⟨lt_of_lt_of_le h₁.1 ht.1, lt_of_le_of_lt ht.2 h₂.2⟩
      have hin : ∀ t ∈ Icc θ₁ θ₂, N74_1Area.pz (-1) r t ∈ D := fun t ht => by
        rw [hD]
        have := hD.1 (cc_mem_D hr0 hr1 ho (hsub ht))
        rwa [← N74_1Gap.rot_pz, norm_mul, norm_neg, ho, one_mul] at this
      have h := N74_1Sph.chord_le_ell isOpen_ball (differentiableOn_Hs hF h0 ho) (-1) hr0.le h12
        (fun t ht => ⟨by linarith [(hsub ht).1, Real.pi_pos], by linarith [(hsub ht).2, Real.pi_pos]⟩)
        hin
      have h' : ENNReal.ofReal (2 * sarg (pt (N74_1Gap.H F o (N74_1Area.pz (-1) r θ₂)))
          (pt (N74_1Gap.H F o (N74_1Area.pz (-1) r θ₁)))) ≤ ENNReal.ofReal (8 * ε) := by
        refine h.trans ?_
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        exact mul_le_mul_right hell 8
      rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
      have hH : ∀ t ∈ Ioo (-gam r) (gam r),
          N74_1Gap.H F o (N74_1Area.pz (-1) r t) = (value (F (pt (cc o r t))))⁻¹ := fun t _ => by
        rw [N74_1Gap.H, N74_1Gap.rot_pz, N74_1Ray.recip_apply]
      have hc0 := cc_ne_zero ho hr0.le hr1
      have hcD := fun t (ht : t ∈ Ioo (-gam r) (gam r)) => cc_mem_D hr0 hr1 ho ht
      rw [hH θ₂ h₂, hH θ₁ h₁, N74_1Gap.sarg_inv (hfacts (hcD θ₂ h₂) (hc0 θ₂)).1
        (hfacts (hcD θ₁ h₁) (hc0 θ₁)).1, (hfacts (hcD θ₂ h₂) (hc0 θ₂)).2,
        (hfacts (hcD θ₁ h₁) (hc0 θ₁)).2, ← norm_vec_sub] at h'
      exact h'
    intro θ hθ θ' hθ'
    rcases le_total θ θ' with h | h
    · rw [norm_sub_rev]; exact hmono θ hθ θ' hθ' h
    · exact hmono θ' hθ' θ hθ h
  -- continuity on the closed crosscut
  have hGc : ContinuousOn G (Icc (-gam r) (gam r)) := by
    have hcl : ∀ θ ∈ Icc (-gam r) (gam r), pt (cc o r θ) ∈ closure disc := fun θ hθ =>
      image_closure_subset_closure_image hpt ⟨cc o r θ, by
        show _ ∈ closure (ball (0 : ℂ) 1)
        rw [closure_ball _ one_ne_zero]
        exact mem_closedBall_zero_iff.2 (norm_cc_le hr0 hr1 ho hθ), rfl⟩
    exact vec_continuous.comp_continuousOn
      (hF.1.2.comp (hpt.comp (continuous_cc o r)).continuousOn hcl)
  have happrox : ∀ θ ∈ Icc (-gam r) (gam r), ∃ u : ℕ → ℝ, (∀ n, u n ∈ Ioo (-gam r) (gam r)) ∧
      Tendsto u atTop (𝓝 θ) := by
    intro θ hθ
    refine ⟨fun n => θ * (1 - 1 / ((n : ℝ) + 1)), fun n => ?_, ?_⟩
    · have hn : 0 ≤ 1 - 1 / ((n : ℝ) + 1) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hn1 : 1 - 1 / ((n : ℝ) + 1) < 1 := by
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      have habs : |θ * (1 - 1 / ((n : ℝ) + 1))| < gam r := by
        rw [abs_mul, abs_of_nonneg hn]
        have hθa : |θ| ≤ gam r := abs_le.2 ⟨by linarith [hθ.1], hθ.2⟩
        calc |θ| * (1 - 1 / ((n : ℝ) + 1)) ≤ gam r * (1 - 1 / ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right hθa hn
          _ < gam r * 1 := mul_lt_mul_of_pos_left hn1 hγ0
          _ = gam r := mul_one _
      exact ⟨by linarith [neg_abs_le (θ * (1 - 1 / ((n : ℝ) + 1)))],
        lt_of_le_of_lt (le_abs_self _) habs⟩
    · have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ => θ * (1 - 1 / ((n : ℝ) + 1))) atTop (𝓝 (θ * (1 - 0))) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul θ
      rwa [sub_zero, mul_one] at h2
  have hclosed : ∀ θ ∈ Icc (-gam r) (gam r), ∀ θ' ∈ Icc (-gam r) (gam r),
      ‖G θ - G θ'‖ ≤ 8 * ε := by
    intro θ hθ θ' hθ'
    obtain ⟨u, hu, hut⟩ := happrox θ hθ
    obtain ⟨u', hu', hut'⟩ := happrox θ' hθ'
    have hT : ∀ {θ₀ : ℝ} {u₀ : ℕ → ℝ}, θ₀ ∈ Icc (-gam r) (gam r) →
        (∀ n, u₀ n ∈ Ioo (-gam r) (gam r)) → Tendsto u₀ atTop (𝓝 θ₀) →
        Tendsto (fun n => G (u₀ n)) atTop (𝓝 (G θ₀)) := fun hθ₀ hu₀ hut₀ =>
      (hGc _ hθ₀).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hut₀, Eventually.of_forall fun n => Ioo_subset_Icc_self (hu₀ n)⟩)
    have hlim := ((hT hθ hu hut).sub (hT hθ' hu' hut')).norm
    exact le_of_tendsto' hlim fun n => hopen _ (hu n) _ (hu' n)
  intro θ hθ θ' hθ'
  calc sdist (F (pt (cc o r θ))) (F (pt (cc o r θ'))) ≤ π * sarg (F (pt (cc o r θ)))
        (F (pt (cc o r θ'))) := sdist_le_pi_mul _ _
    _ = π / 2 * ‖G θ - G θ'‖ := by rw [hG, norm_vec_sub]; ring
    _ ≤ π / 2 * (8 * ε) := mul_le_mul_of_nonneg_left (hclosed θ hθ θ' hθ') (by positivity)
    _ = 4 * π * ε := by ring

end ChordS

/-! ### Charts composed with holomorphic homeomorphisms of the sphere -/

/-- A chart composed with a homeomorphism of the sphere that is holomorphic at finite values. -/
theorem extended_comp {G : SphereMap} {U : Region} (hG : Extended G disc U)
    (hGp : ∀ z ∈ D, G (pt z) ≠ pole) (Φ : Sph ≃ₜ Sph)
    (hΦ : ∀ w : ℂ, Φ (pt w) ≠ pole → DifferentiableAt ℂ (localCoord Φ) w) :
    Extended (Φ ∘ G) disc (Φ '' U) := by
  obtain ⟨⟨hD, hU, hbij, hcont, hhol⟩, hcl⟩ := hG
  refine ⟨⟨hD, ⟨Φ.isOpenMap _ hU.1, hU.2.image _ Φ.continuous.continuousOn⟩,
    (Φ.injective.injOn.bijOn_image).comp hbij, Φ.continuous.comp_continuousOn hcont,
    fun z hz hp => ?_⟩, Φ.continuous.comp_continuousOn hcl⟩
  have hzD : z ∈ D := by
    obtain ⟨z', hz', he⟩ := hz
    rwa [← OnePoint.coe_injective he]
  have hGz := hGp z hzD
  have heq : localCoord (Φ ∘ G) =ᶠ[𝓝 z] localCoord Φ ∘ localCoord G := by
    filter_upwards [isOpen_ball.mem_nhds hzD] with w hw
    show value (Φ (G (pt w))) = value (Φ (pt (value (G (pt w)))))
    rw [N74_1Full.pt_value (hGp w hw)]
  have h1 := hhol z hz hGz
  have h2 : DifferentiableAt ℂ (localCoord Φ) (localCoord G z) := by
    refine hΦ _ ?_
    show Φ (pt (value (G (pt z)))) ≠ pole
    rw [N74_1Full.pt_value hGz]
    exact hp
  exact (h2.comp z h1).congr_of_eventuallyEq heq

theorem toPole_holo (y : ℂ) (w : ℂ) (hw : toPole y (pt w) ≠ pole) :
    DifferentiableAt ℂ (localCoord (toPole y)) w := by
  have hwy : w - y ≠ 0 := fun h => hw (by rw [toPole_apply_pt, h, invert_pt_zero])
  have heq : localCoord (toPole y) =ᶠ[𝓝 w] fun v => (v - y)⁻¹ := by
    filter_upwards [(isOpen_ne_fun continuous_id continuous_const).mem_nhds
      (show w ≠ y from sub_ne_zero.1 hwy)] with v hv
    show value (toPole y (pt v)) = _
    rw [toPole_apply_pt, invert_pt_of_ne (sub_ne_zero.2 (show v ≠ y from hv))]
    rfl
  exact ((differentiableAt_id.sub_const y).inv hwy).congr_of_eventuallyEq heq

theorem dil_holo (t₀ : ℝ) (w : ℂ) (_hw : N74_1Scale.dilHomeo t₀ (pt w) ≠ pole) :
    DifferentiableAt ℂ (localCoord (N74_1Scale.dilHomeo t₀)) w := by
  have heq : localCoord (N74_1Scale.dilHomeo t₀) = fun v => (Real.exp (-t₀) : ℂ) * v := by
    funext v
    show value (N74_1Scale.dilHomeo t₀ (pt v)) = _
    rw [N74_1Scale.coe_dilHomeo, N74_1Scale.dilation_pt]
    rfl
  rw [heq]
  exact (differentiableAt_id.const_mul _)

/-! ### The recentred exterior map -/

section Recentre

variable {A : Curve} (hs : A.Simple) (hpole : pole ∈ A.trace) {y₀ : ℂ} (hy : pt y₀ ∉ A.trace)
  {G : SphereMap} (hG : Extended G disc A.traceᶜ) (hG0 : G (pt 0) = pt y₀)

/-- The recentred trace: the planar part of the image of the trace under `x ↦ 1/(x - y₀)`. -/
def Kr (A : Curve) (y₀ : ℂ) : Set ℂ := pt ⁻¹' (toPole y₀ '' A.trace)

include hy in
theorem image_Kr : pt '' Kr A y₀ = toPole y₀ '' A.trace := by
  refine image_preimage_eq_of_subset fun x hx => ?_
  induction x using OnePoint.rec with
  | infty =>
    exfalso
    obtain ⟨a, ha, he⟩ := hx
    have : a = (toPole y₀).symm pole := ((toPole y₀).symm_apply_eq.2 he.symm).symm
    rw [show (toPole y₀).symm pole = pt y₀ by
      rw [Homeomorph.symm_apply_eq, toPole_self]] at this
    exact hy (this ▸ ha)
  | coe z => exact ⟨z, rfl⟩

include hpole in
theorem zero_mem_Kr : (0 : ℂ) ∈ Kr A y₀ := ⟨pole, hpole, by rw [toPole_eq]; rfl⟩

include hs hy in
theorem unboundedComp_Kr : unboundedComp (Kr A y₀) = toPole y₀ '' A.traceᶜ := by
  have e : (pt '' Kr A y₀)ᶜ = toPole y₀ '' A.traceᶜ := by
    rw [image_Kr hy, (toPole y₀).image_compl]
  rw [unboundedComp, e]
  refine (((N74_1Full.isConnected_compl_trace hs).image _
    (toPole y₀).continuous.continuousOn).isPreconnected).connectedComponentIn ?_
  exact ⟨pt y₀, hy, toPole_self y₀⟩

include hs hy in
theorem interior_Kr : interior (Kr A y₀) = ∅ := by
  have h1 : pt '' interior (Kr A y₀) ⊆ interior (toPole y₀ '' A.trace) := by
    refine interior_maximal ?_ (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior)
    rw [← image_Kr hy]
    exact image_mono interior_subset
  rw [← (toPole y₀).image_interior, N74_1Full.interior_trace hs, image_empty] at h1
  exact eq_empty_of_forall_notMem fun z hz => h1 (mem_image_of_mem pt hz)

theorem norm_le_of_sarg {a y : ℂ} : sarg (pt a) (pt y) ≤ ‖a - y‖ := by
  rw [N74_1Prefix.sarg_pt]
  have hz := g_pos a
  have hw := g_pos y
  have h1 : 1 ≤ Real.sqrt (1 + ‖a‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [norm_nonneg a])
  have h2 : 1 ≤ Real.sqrt (1 + ‖y‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [norm_nonneg y])
  rw [div_le_iff₀ (mul_pos hz hw)]
  nlinarith [norm_nonneg (a - y), mul_le_mul h1 h2 zero_le_one hz.le]

include hy in
theorem Kr_subset {r : ℝ} (hr : 0 < r) (hd : ∀ x ∈ A.trace, r ≤ dist x (pt y₀)) :
    Kr A y₀ ⊆ closedBall 0 (2 / r) := by
  rintro z ⟨x, hx, he⟩
  rw [mem_closedBall_zero_iff]
  induction x using OnePoint.rec with
  | infty =>
    have : toPole y₀ pole = pt 0 := by rw [toPole_eq]; rfl
    change toPole y₀ pole = pt z at he
    rw [this] at he
    rw [← OnePoint.coe_injective he, norm_zero]
    positivity
  | coe a =>
    have hay : a - y₀ ≠ 0 := fun h => hy (by rw [← sub_eq_zero.1 h]; exact hx)
    change toPole y₀ (pt a) = pt z at he
    rw [toPole_apply_pt, invert_pt_of_ne hay] at he
    rw [← OnePoint.coe_injective he, norm_inv]
    have h1 := hd (pt a) hx
    rw [sph_dist] at h1
    have h2 := norm_le_of_sarg (a := a) (y := y₀)
    have hpos : 0 < ‖a - y₀‖ := norm_pos_iff.2 hay
    rw [inv_le_comm₀ hpos (by positivity)]
    rw [div_eq_mul_inv, mul_inv, inv_inv]
    linarith

include hpole hy hG in
theorem G_ne_pole : ∀ z ∈ D, G (pt z) ≠ pole := fun z hz h => by
  have := hG.1.2.2.1.mapsTo (N74_1Full.mem_disc hz)
  rw [h] at this
  exact this hpole

include hs hpole hy hG in
theorem extended_rec : Extended (toPole y₀ ∘ G) disc (unboundedComp (Kr A y₀)) := by
  rw [unboundedComp_Kr hs hy]
  exact extended_comp hG (G_ne_pole hpole hy hG) _ (toPole_holo y₀)

include hpole hy hG hG0 in
/-- Off the centre, the recentred chart is finite on the closed disc. -/
theorem rec_ne_pole {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (hζ0 : ζ ≠ 0) : toPole y₀ (G (pt ζ)) ≠ pole := by
  intro h
  have hG' : G (pt ζ) = pt y₀ := by
    rw [← (toPole y₀).symm_apply_apply (G (pt ζ)), h, Homeomorph.symm_apply_eq, toPole_self]
  rcases hζ.lt_or_eq with h1 | h1
  · have := hG.1.2.2.1.injOn (N74_1Full.mem_disc (mem_ball_zero_iff.2 h1))
      (N74_1Full.mem_disc (mem_ball_self one_pos)) (hG'.trans hG0.symm)
    exact hζ0 (OnePoint.coe_injective this)
  · have := N74_1Full.mem_trace_of_norm_eq_one hG hpole h1
    rw [hG'] at this
    exact hy this

include hs hpole hy hG hG0 in
/-- **The normalized recentred exterior map**: a rotation of `toPole y₀ ∘ G` is an exterior map of
the recentred trace, of some capacity. -/
theorem exists_rec : ∃ s : ℝ, ∃ F : SphereMap, ∃ l : ℂ, ‖l‖ = 1 ∧ reciprocalDisk (Kr A y₀) s F ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 → F (pt z) = toPole y₀ (G (pt (l * z))) := by
  set f := toPole y₀ ∘ G with hfdef
  have hf := extended_rec hs hpole hy hG
  have hK := zero_mem_Kr hpole (y₀ := y₀)
  have hp₀ : f (pt 0) = pole := by
    show toPole y₀ (G (pt 0)) = pole
    rw [hG0, toPole_self]
  have hz₀ : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hgd := N74_1Norm.differentiableOn_recip' hf hK
  have hgi := N74_1Norm.injOn_recip' hf hK
  set c := deriv (N74_1Ray.recip f) 0 with hcdef
  have hc : c ≠ 0 := QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball hgd hgi hz₀
  set l : ℂ := (‖c‖ : ℂ) / c with hldef
  have hl : ‖l‖ = 1 := by
    rw [hldef, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hc)]
  classical
  set M : ℂ → ℂ := fun z => l * z with hM
  have hMn : ∀ z, ‖M z‖ = ‖z‖ := fun z => by simp [hM, norm_mul, hl]
  let F : SphereMap := fun x => if x ∈ closure disc then f (pt (M (value x))) else pole
  have hFpt : ∀ z : ℂ, ‖z‖ ≤ 1 → F (pt z) = f (pt (M z)) := fun z hz => by
    have : pt z ∈ closure disc := by
      rw [IGBlueprint.Lib.N76.closure_disc]
      exact ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
    simp only [F, this, ↓reduceIte]
    rfl
  have hDle : ∀ {z : ℂ}, z ∈ D → ‖z‖ ≤ 1 := fun hz => (mem_ball_zero_iff.1 hz).le
  have hMD : ∀ {z : ℂ}, z ∈ D → M z ∈ D := fun hz => by
    rw [mem_ball_zero_iff, hMn]; exact mem_ball_zero_iff.1 hz
  have hMc : Continuous M := continuous_const.mul continuous_id
  set s := -Real.log ‖c‖ with hs
  have hexp : Real.exp (-s) = ‖c‖ := by rw [hs, neg_neg, Real.exp_log (norm_pos_iff.2 hc)]
  have hcl : ContinuousOn F (closure disc) := by
    rw [IGBlueprint.Lib.N76.closure_disc]
    have hv : ContinuousOn value (pt '' closedBall (0 : ℂ) 1) := by
      rintro _ ⟨z, -, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      show ContinuousAt value ((z : OnePoint ℂ))
      rw [OnePoint.continuousAt_coe]
      exact continuousAt_id
    have hvm : MapsTo value (pt '' closedBall (0 : ℂ) 1) (closedBall 0 1) := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    have h1 : ContinuousOn (fun x => pt (M (value x))) (pt '' closedBall (0 : ℂ) 1) :=
      OnePoint.continuous_coe.comp_continuousOn (hMc.comp_continuousOn hv)
    have h1m : MapsTo (fun x => pt (M (value x))) (pt '' closedBall (0 : ℂ) 1) (closure disc) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [IGBlueprint.Lib.N76.closure_disc]
      refine ⟨M z, mem_closedBall_zero_iff.2 ?_, rfl⟩
      rw [hMn]; exact mem_closedBall_zero_iff.1 hz
    refine (hf.2.comp h1 h1m).congr ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hFpt z (mem_closedBall_zero_iff.1 hz)
  have hptD : ∀ {z : ℂ}, pt z ∈ disc → z ∈ D := fun h => by
    obtain ⟨z', hz', he⟩ := h
    rwa [← OnePoint.coe_injective he]
  refine ⟨s, F, l, hl, ⟨⟨⟨hf.1.1, hf.1.2.1, ⟨?_, ?_, ?_⟩, hcl.mono subset_closure, ?_⟩, hcl⟩, ?_,
    ?_⟩, fun z hz => hFpt z hz⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hFpt z (hDle hz)]
    exact N74_1Norm.mem_V hf (hMD hz)
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hFpt z (hDle hz), hFpt w (hDle hw)] at h
    have := OnePoint.coe_injective (hf.1.2.2.1.injOn (mem_image_of_mem pt (hMD hz))
      (mem_image_of_mem pt (hMD hw)) h)
    have hl0 : l ≠ 0 := fun h0 => by rw [h0, norm_zero] at hl; exact zero_ne_one hl
    rw [mul_left_cancel₀ hl0 this]
  · intro y hy'
    obtain ⟨_, ⟨u, hu, rfl⟩, hyu⟩ := hf.1.2.2.1.surjOn hy'
    have hl0 : l ≠ 0 := fun h0 => by rw [h0, norm_zero] at hl; exact zero_ne_one hl
    refine ⟨pt (l⁻¹ * u), mem_image_of_mem pt ?_, ?_⟩
    · show l⁻¹ * u ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, norm_mul, norm_inv, hl, inv_one, one_mul]
      exact mem_ball_zero_iff.1 hu
    · rw [hFpt _ (by rw [norm_mul, norm_inv, hl, inv_one, one_mul]; exact hDle hu)]
      show f (pt (l * (l⁻¹ * u))) = y
      rw [← mul_assoc, mul_inv_cancel₀ hl0, one_mul]
      exact hyu
  · intro z hz hp
    have hzD := hptD hz
    have heq : localCoord F =ᶠ[𝓝 z] localCoord f ∘ M := by
      filter_upwards [isOpen_ball.mem_nhds hzD] with w hw
      show value (F (pt w)) = value (f (pt (M w)))
      rw [hFpt w (hDle hw)]
    have hd : DifferentiableAt ℂ (localCoord f) (M z) :=
      hf.1.2.2.2.2 (M z) (mem_image_of_mem pt (hMD hzD)) (by
        have := hFpt z (hDle hzD)
        rw [this] at hp
        exact hp)
    exact (hd.comp z (differentiableAt_id.const_mul l)).congr_of_eventuallyEq heq
  · rw [hFpt 0 (by simp)]
    show f (pt (l * 0)) = pole
    rw [mul_zero, hp₀]
  · show deriv (N74_1Ray.recip F) 0 = _
    have heq : N74_1Ray.recip F =ᶠ[𝓝 0] N74_1Ray.recip f ∘ M := by
      filter_upwards [isOpen_ball.mem_nhds hz₀] with w hw
      rw [Function.comp_apply, N74_1Ray.recip_apply, N74_1Ray.recip_apply, hFpt w (hDle hw)]
    have hg0 : DifferentiableAt ℂ (N74_1Ray.recip f) (M 0) := by
      rw [show M 0 = 0 by simp [hM]]
      exact hgd.differentiableAt (isOpen_ball.mem_nhds hz₀)
    rw [heq.deriv_eq, deriv_comp 0 hg0 (differentiableAt_id.const_mul l),
      show M 0 = 0 by simp [hM], ← hcdef, hexp]
    have : deriv M 0 = l := by
      rw [hM]; simp
    rw [this, hldef]
    field_simp

end Recentre

/-! ### Uniform boundary continuity of the recentred charts -/

/-- **Uniform boundary continuity of charts with a far centre.** Over a compact family of proper
simple curves, for centres `y₀` with `‖y₀‖ ≤ R` at chordal distance at least `r` from the trace,
every chart of the complement of the trace centred at `y₀` maps the part of the closed disc near
any circle point into a set of spherical diameter at most `ε`, uniformly. -/
theorem ubc_chart (B : Set Curve) (hB : @IsCompact Curve IGBlueprint.curveTopology B)
    (hsB : B ⊆ properCurves ∩ {c | c.Simple}) {R r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > (0 : ℝ), ∀ A ∈ B, ∀ y₀ : ℂ, ‖y₀‖ ≤ R → (∀ x ∈ A.trace, r ≤ dist x (pt y₀)) →
      ∀ G : SphereMap, Extended G disc A.traceᶜ → G (pt 0) = pt y₀ → ∀ o : ℂ, ‖o‖ = 1 →
      ∀ ζ ζ' : ℂ, ‖ζ‖ ≤ 1 → ‖ζ'‖ ≤ 1 → ‖ζ - o‖ < ρ → ‖ζ' - o‖ < ρ →
        sdist (G (pt ζ)) (G (pt ζ')) ≤ ε := by
  set L := π * (1 + R ^ 2) with hL
  have hL0 : 0 < L := by positivity
  set R₀ := 2 / r with hR₀def
  have hR₀ : 0 ≤ R₀ := by positivity
  set δ := min (1 / (2 * (1 + R₀))) (ε / (4 * π * L * (1 + R₀) ^ 2)) with hδdef
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ : (1 + R₀) * δ ≤ 1 / 2 := by
    have := min_le_left (1 / (2 * (1 + R₀))) (ε / (4 * π * L * (1 + R₀) ^ 2))
    rw [← hδdef] at this
    calc (1 + R₀) * δ ≤ (1 + R₀) * (1 / (2 * (1 + R₀))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 / 2 := by field_simp
  have hδ' : 4 * π * L * (1 + R₀) ^ 2 * δ ≤ ε := by
    have := min_le_right (1 / (2 * (1 + R₀))) (ε / (4 * π * L * (1 + R₀) ^ 2))
    rw [← hδdef] at this
    calc 4 * π * L * (1 + R₀) ^ 2 * δ ≤ 4 * π * L * (1 + R₀) ^ 2 *
          (ε / (4 * π * L * (1 + R₀) ^ 2)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = ε := by field_simp
  obtain ⟨δa, hδa, hmod⟩ := N74_1Mod.arc_modulus' hB (fun A hA => (hsB hA).2)
    (ε := δ / (2 * L)) (by positivity)
  set δc := min δ (δa / (2 * L)) with hδcdef
  have hδc0 : 0 < δc := lt_min hδ0 (by positivity)
  have hδcδ : δc ≤ δ := min_le_left _ _
  have hδca : L * δc < δa := by
    have := min_le_right δ (δa / (2 * L))
    rw [← hδcdef] at this
    calc L * δc ≤ L * (δa / (2 * L)) := mul_le_mul_of_nonneg_left this hL0.le
      _ = δa / 2 := by field_simp
      _ < δa := half_lt_self hδa
  set ε₂ := δc / (4 * π) with hε₂
  have hε₂0 : 0 < ε₂ := div_pos hδc0 (by positivity)
  have h4π : 4 * π * ε₂ = δc := by rw [hε₂]; field_simp
  obtain ⟨ρ₀, hρ₀, hρ₀1, hgood⟩ := N74_1Sph.exists_good_radius' hε₂0
  set ρ := min (ρ₀ / 2) (1 / 4) with hρdef
  have hρ0 : 0 < ρ := lt_min (half_pos hρ₀) (by norm_num)
  have hρρ₀ : ρ < ρ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ₀)
  have hρ4 : ρ ≤ 1 / 4 := min_le_right _ _
  refine ⟨ρ ^ 2, by positivity, fun A hA y₀ hyR hd G hG hG0 o ho => ?_⟩
  have hs : A.Simple := (hsB hA).2
  have hpole := N74_1Access.pole_mem_trace (hsB hA).1
  have hy : pt y₀ ∉ A.trace := fun h => by
    have := hd _ h
    rw [dist_self] at this
    linarith
  obtain ⟨s, F, l, hl, hF, hFG⟩ := exists_rec hs hpole hy hG hG0
  have hl0 : l ≠ 0 := fun h0 => by rw [h0, norm_zero] at hl; exact zero_ne_one hl
  set o' := l⁻¹ * o with ho'def
  have ho' : ‖o'‖ = 1 := by rw [ho'def, norm_mul, norm_inv, hl, ho, inv_one, one_mul]
  set K := Kr A y₀ with hKdef
  have h0 : (0 : ℂ) ∈ K := zero_mem_Kr hpole
  have hU : unboundedComp K = (pt '' K)ᶜ := by
    rw [unboundedComp_Kr hs hy, image_Kr hy, (toPole y₀).image_compl]
  have hint := interior_Kr hs hy
  have hKR : K ⊆ closedBall 0 R₀ := Kr_subset hy hr hd
  -- a good radius
  obtain ⟨rg, hrg, hell⟩ := hgood ρ hρ0 hρρ₀ (N74_1Sph.wt (N74_1Gap.H F o') D)
    (N74_1Sph.measurable_wt isOpen_ball (differentiableOn_Hs hF h0 ho'))
    (N74_1Sph.lintegral_sq_le isOpen_ball (differentiableOn_Hs hF h0 ho') (injOn_Hs hF h0 ho'))
    (-1)
  have hr0 : 0 < rg := lt_trans (by positivity) hrg.1
  have hr2 : rg < 1 / 2 := by linarith [hrg.2]
  have hr1 : rg < 1 := by linarith
  have hC := chord_crosscut_s hF h0 ho' hr0 hr1 hε₂0.le hell
  rw [h4π] at hC
  have hyL : π * (1 + ‖y₀‖ ^ 2) ≤ L := by
    rw [hL]
    have : ‖y₀‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyR 2
    nlinarith [Real.pi_pos]
  have hLip : ∀ x x' : Sph, sdist (toPole y₀ x) (toPole y₀ x') ≤ L * sdist x x' := fun x x' =>
    (sdist_toPole_le y₀ x x').trans (mul_le_mul_of_nonneg_right hyL (sdist_nonneg _ _))
  have hLip' : ∀ x x' : Sph, sdist ((toPole y₀).symm x) ((toPole y₀).symm x') ≤
      L * sdist x x' := fun x x' =>
    (sdist_toPole_symm_le y₀ x x').trans (mul_le_mul_of_nonneg_right hyL (sdist_nonneg _ _))
  -- short subarcs of the recentred trace
  have hArc : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → sdist (pt x) (pt y) ≤ δc → ∃ v : ℝ → ℂ,
      ContinuousOn v (Icc 0 1) ∧ InjOn v (Icc 0 1) ∧ v 0 = x ∧ v 1 = y ∧ v '' Icc 0 1 ⊆ K ∧
      ∀ t ∈ Icc (0 : ℝ) 1, sdist (pt (v t)) (pt x) ≤ δ := by
    intro x hx y hy' hxy hdxy
    obtain ⟨X, ⟨σ, hσ, rfl⟩, hX⟩ := hx
    obtain ⟨Y, ⟨σ', hσ', rfl⟩, hY⟩ := hy'
    have hXY : sdist (A.run σ) (A.run σ') < δa := by
      have e1 : A.run σ = (toPole y₀).symm (pt x) := by rw [← hX]; simp
      have e2 : A.run σ' = (toPole y₀).symm (pt y) := by rw [← hY]; simp
      rw [e1, e2]
      calc _ ≤ L * sdist (pt x) (pt y) := hLip' _ _
        _ ≤ L * δc := mul_le_mul_of_nonneg_left hdxy hL0.le
        _ < δa := hδca
    have hne : σ ≠ σ' := fun h => hxy (OnePoint.coe_injective (by
      show pt x = pt y
      rw [← hX, ← hY, h]))
    obtain ⟨lo, hlo⟩ : ∃ lo : unitInterval, (lo : ℝ) = min σ σ' :=
      ⟨⟨min σ σ', le_min hσ.1 hσ'.1, (min_le_left _ _).trans hσ.2⟩, rfl⟩
    obtain ⟨hi, hhi⟩ : ∃ hi : unitInterval, (hi : ℝ) = max σ σ' :=
      ⟨⟨max σ σ', le_max_of_le_left hσ.1, max_le hσ.2 hσ'.2⟩, rfl⟩
    have hlohi : lo ≤ hi := show (lo : ℝ) ≤ hi by rw [hlo, hhi]; exact min_le_max
    have hrep : ∀ u : unitInterval, A.rep u = A.run u := fun u => (N17_2Chart.run_coe A u).symm
    have hdlh : sdist (A.rep lo) (A.rep hi) < δa := by
      rw [hrep, hrep, hlo, hhi]
      rcases le_total σ σ' with h | h
      · rw [min_eq_left h, max_eq_right h]; exact hXY
      · rw [min_eq_right h, max_eq_left h, sdist_comm]; exact hXY
    have hm := hmod A hA lo hi hlohi hdlh
    set τf : ℝ → ℝ := fun t => σ + t * (σ' - σ) with hτf
    have hτm : ∀ t ∈ Icc (0 : ℝ) 1, τf t ∈ Icc (min σ σ') (max σ σ') := by
      intro t ht
      simp only [hτf]
      rcases le_total σ σ' with h | h
      · rw [min_eq_left h, max_eq_right h]
        have h1 := mul_nonneg ht.1 (sub_nonneg.2 h)
        have h2 := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.2 h)
        constructor <;> linarith
      · rw [min_eq_right h, max_eq_left h]
        have h1 := mul_nonneg ht.1 (sub_nonneg.2 h)
        have h2 := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.2 h)
        have e : t * (σ' - σ) = -(t * (σ - σ')) := by ring
        constructor <;> linarith
    have hτI : ∀ t ∈ Icc (0 : ℝ) 1, τf t ∈ unitInterval := fun t ht =>
      ⟨le_trans (le_min hσ.1 hσ'.1) (hτm t ht).1, le_trans (hτm t ht).2 (max_le hσ.2 hσ'.2)⟩
    have hPne : ∀ t ∈ Icc (0 : ℝ) 1, toPole y₀ (A.run (τf t)) ≠ pole := fun t ht h => by
      have : A.run (τf t) = pt y₀ := by
        rw [← (toPole y₀).symm_apply_apply (A.run (τf t)), h, Homeomorph.symm_apply_eq,
          toPole_self]
      exact hy (this ▸ N74_1Full.run_mem_trace (hτI t ht))
    set v : ℝ → ℂ := fun t => value (toPole y₀ (A.run (τf t))) with hvdef
    have hpv : ∀ t ∈ Icc (0 : ℝ) 1, pt (v t) = toPole y₀ (A.run (τf t)) := fun t ht =>
      N74_1Full.pt_value (hPne t ht)
    have hτc : Continuous τf := continuous_const.add (continuous_id.mul continuous_const)
    refine ⟨v, fun t ht => ?_, fun t ht t' ht' h => ?_, ?_, ?_, ?_, fun t ht => ?_⟩
    · have hc : ContinuousAt (fun t => toPole y₀ (A.run (τf t))) t :=
        ((toPole y₀).continuous.comp (N74_1Full.continuous_run.comp hτc)).continuousAt
      have hv : ContinuousAt value (toPole y₀ (A.run (τf t))) := by
        rw [← hpv t ht]; exact N74_1Full.continuousAt_value' _
      exact (ContinuousAt.comp (g := value) (f := fun t => toPole y₀ (A.run (τf t))) hv hc).continuousWithinAt
    · have h1 : toPole y₀ (A.run (τf t)) = toPole y₀ (A.run (τf t')) := by
        rw [← hpv t ht, ← hpv t' ht', show v t = v t' from h]
      have h2 := hs (hτI t ht) (hτI t' ht') ((toPole y₀).injective h1)
      simp only [hτf] at h2
      have : (t - t') * (σ' - σ) = 0 := by linarith
      rcases mul_eq_zero.1 this with h3 | h3
      · linarith
      · exact absurd (by linarith : σ = σ') hne
    · show value (toPole y₀ (A.run (σ + 0 * (σ' - σ)))) = x
      rw [zero_mul, add_zero, hX]; rfl
    · show value (toPole y₀ (A.run (σ + 1 * (σ' - σ)))) = y
      rw [one_mul, add_sub_cancel, hY]; rfl
    · rintro _ ⟨t, ht, rfl⟩
      show pt (v t) ∈ toPole y₀ '' A.trace
      rw [hpv t ht]
      exact mem_image_of_mem _ (N74_1Full.run_mem_trace (hτI t ht))
    · rw [hpv t ht, ← hX]
      have hτ' : (⟨τf t, hτI t ht⟩ : unitInterval) ∈ Icc lo hi :=
        ⟨show (lo : ℝ) ≤ τf t by rw [hlo]; exact (hτm t ht).1,
          show τf t ≤ (hi : ℝ) by rw [hhi]; exact (hτm t ht).2⟩
      have hσm : (⟨σ, hσ⟩ : unitInterval) ∈ Icc lo hi :=
        ⟨show (lo : ℝ) ≤ σ by rw [hlo]; exact min_le_left _ _,
          show σ ≤ (hi : ℝ) by rw [hhi]; exact le_max_left _ _⟩
      have h1 := hm _ _ hτ' hσm
      rw [hrep, hrep] at h1
      calc _ ≤ L * sdist (A.run (τf t)) (A.run σ) := hLip _ _
        _ ≤ L * (2 * (δ / (2 * L))) := mul_le_mul_of_nonneg_left h1.le hL0.le
        _ = δ := by field_simp
  obtain ⟨x', hx'⟩ := N74_1Ubc.cap_small hF h0 hU hint hR₀ hKR ho' hr0 hr2 hδcδ (le_refl δ) hδ hC hArc
  -- back to the chart
  have hbound : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖ζ - o‖ < ρ ^ 2 → ∃ z : ℂ,
      toPole y₀ (G (pt ζ)) = pt z ∧ ‖z - x'‖ ≤ 2 * (1 + R₀) ^ 2 * δ := by
    intro ζ hζ1 hζo
    have hρ2 : ρ ^ 2 < 1 := by nlinarith
    have hζ0 : ζ ≠ 0 := by
      rintro rfl
      rw [zero_sub, norm_neg, ho] at hζo
      linarith
    have hne := rec_ne_pole hpole hy hG hG0 hζ1 hζ0
    refine ⟨value (toPole y₀ (G (pt ζ))), (N74_1Full.pt_value hne).symm, hx' (l⁻¹ * ζ) _ ?_ ?_ ?_⟩
    · rw [norm_mul, norm_inv, hl, inv_one, one_mul]; exact hζ1
    · rw [ho'def, ← mul_sub, norm_mul, norm_inv, hl, inv_one, one_mul]
      exact hζo.trans hrg.1
    · rw [hFG _ (by rw [norm_mul, norm_inv, hl, inv_one, one_mul]; exact hζ1), ← mul_assoc,
        mul_inv_cancel₀ hl0, one_mul]
      exact (N74_1Full.pt_value hne).symm
  intro ζ ζ' hζ1 hζ'1 hζo hζ'o
  obtain ⟨z, hz, hzx⟩ := hbound ζ hζ1 hζo
  obtain ⟨z', hz', hzx'⟩ := hbound ζ' hζ'1 hζ'o
  have e1 : G (pt ζ) = (toPole y₀).symm (pt z) := by rw [← hz]; simp
  have e2 : G (pt ζ') = (toPole y₀).symm (pt z') := by rw [← hz']; simp
  rw [e1, e2]
  have hzz : ‖z - z'‖ ≤ 2 * (2 * (1 + R₀) ^ 2 * δ) := by
    calc ‖z - z'‖ = ‖(z - x') - (z' - x')‖ := by ring_nf
      _ ≤ ‖z - x'‖ + ‖z' - x'‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  calc _ ≤ L * sdist (pt z) (pt z') := hLip' _ _
    _ ≤ L * (π * ‖z - z'‖) := mul_le_mul_of_nonneg_left (sdist_pt_le z z') hL0.le
    _ ≤ L * (π * (2 * (2 * (1 + R₀) ^ 2 * δ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzz Real.pi_pos.le) hL0.le
    _ = 4 * π * L * (1 + R₀) ^ 2 * δ := by ring
    _ ≤ ε := hδ'

/-! ### An arc between two accesses that misses the ends -/

section Arc

variable {A : Curve} {f : SphereMap}

/-- A connected part of the trace through both ends is the whole trace. -/
theorem trace_subset_of (hs : A.Simple) {S : Set Sph} (hS : IsPreconnected S) (hST : S ⊆ A.trace)
    (h0 : A.run 0 ∈ S) (h1 : A.run 1 ∈ S) : A.trace ⊆ S := by
  set T := N74_1Full.emb A ⁻¹' S with hT
  have hTS : N74_1Full.emb A '' T = S := by
    refine image_preimage_eq_of_subset ?_
    rw [← N74_1Full.trace_eq_range]
    exact hST
  have hTc : IsPreconnected T := by
    rw [← (N74_1Full.isInducing_emb hs).isPreconnected_image, hTS]
    exact hS
  have h0T : (0 : unitInterval) ∈ T := h0
  have h1T : (1 : unitInterval) ∈ T := h1
  rintro _ ⟨t, ht, rfl⟩
  have := hTc.Icc_subset h0T h1T (show (⟨t, ht⟩ : unitInterval) ∈ Icc 0 1 from ⟨ht.1, ht.2⟩)
  exact this

/-- **An arc between two accesses of an interior point** on which the chart misses both ends is
mapped to that point. -/
theorem arc_const (hs : A.Simple) (hA : A ∈ properCurves) (hf : Extended f disc A.traceᶜ)
    {b : Sph} (hbT : b ∈ A.trace) (hb0 : b ≠ pole) {a a' : ℝ} (haa : a < a')
    (ha2 : a' < a + 2 * π) (hfa : f (pt (cis a)) = b) (hfa' : f (pt (cis a')) = b)
    (hends : ∀ θ ∈ Icc a a', f (pt (cis θ)) ≠ A.run 0 ∧ f (pt (cis θ)) ≠ pole) :
    ∀ θ ∈ Icc a a', f (pt (cis θ)) = b := by
  have hpole := N74_1Access.pole_mem_trace hA
  have hfin : A.run 1 = pole := hA.2.1
  have hc := N74_1Full.continuous_cis_chart hf
  by_contra hno
  push Not at hno
  obtain ⟨θ₀, hθ₀, hq⟩ := hno
  set q := f (pt (cis θ₀)) with hqdef
  have hθ₀' : θ₀ ∈ Ioo a a' := ⟨lt_of_le_of_ne hθ₀.1 fun h => hq (show f (pt (cis θ₀)) = b by
      rw [← h, hfa]), lt_of_le_of_ne hθ₀.2 fun h => hq (show f (pt (cis θ₀)) = b by rw [h, hfa'])⟩
  have hqT : q ∈ A.trace := N74_1Full.mem_trace_of_norm_eq_one hf hpole (N74_1Full.norm_cis' _)
  set S := (fun s : ℝ => f (pt (cis s))) '' Icc a' (a + 2 * π) with hSdef
  have hSc : IsPreconnected S := isPreconnected_Icc.image _ hc.continuousOn
  have hST : S ⊆ A.trace := by
    rintro _ ⟨s, -, rfl⟩
    exact N74_1Full.mem_trace_of_norm_eq_one hf hpole (N74_1Full.norm_cis' _)
  have hmem : ∀ y ∈ A.trace, y ≠ b → (∀ θ ∈ Icc a a', f (pt (cis θ)) ≠ y) → y ∈ S := by
    intro y hy hyb hya
    obtain ⟨ζ, hζ, hfζ⟩ := N74_1Full.exists_access hs hf hy
    have hne : ζ ≠ cis a := fun h => hyb (by rw [← hfζ, h, hfa])
    obtain ⟨s₀, hs₀, hcs⟩ := N74_1Access.exists_cis_Ioo' a hζ hne
    have hs₀' : a' < s₀ := by
      by_contra h
      push Not at h
      exact hya s₀ ⟨hs₀.1.le, h⟩ (by rw [hcs, hfζ])
    exact ⟨s₀, ⟨hs₀'.le, hs₀.2.le⟩, by simp only; rw [hcs, hfζ]⟩
  have h0S : A.run 0 ∈ S := hmem _ (N74_1Full.run_mem_trace ⟨le_rfl, zero_le_one⟩)
    (fun h => (hends a ⟨le_rfl, haa.le⟩).1 (by rw [hfa, h])) fun θ hθ => (hends θ hθ).1
  have h1S : A.run 1 ∈ S := by
    rw [hfin]
    exact hmem _ hpole (fun h => hb0 h.symm) fun θ hθ => (hends θ hθ).2
  obtain ⟨θ₁, hθ₁, hθ₁q⟩ := trace_subset_of hs hSc hST h0S h1S hqT
  simp only at hθ₁q
  have hθ₁' : θ₁ ∈ Ioo a' (a + 2 * π) := ⟨lt_of_le_of_ne hθ₁.1 fun h => hq
      (hθ₁q.symm.trans (by rw [← h, hfa'])), lt_of_le_of_ne hθ₁.2 fun h => hq
      (hθ₁q.symm.trans (by rw [h, N74_1Full.cis_add_two_pi, hfa]))⟩
  have hq0 : q ≠ pole := (hends θ₀ hθ₀).2
  exact N74_1Access.not_interlaced hs hpole hf (Ne.symm hq) hbT hqT hb0 hq0 haa ha2 hfa hfa'
    rfl hθ₁q ⟨hθ₀', hθ₁'⟩

/-- **Separated accesses.** Two distinct accesses of an interior point are at distance at least
`2ρ/π` if near the first the chart misses both ends and the chart is not constant on any arc. -/
theorem acc_sep (hs : A.Simple) (hA : A ∈ properCurves) (hf : Extended f disc A.traceᶜ)
    {b : Sph} (hbT : b ∈ A.trace) (hb0 : b ≠ pole) {ζ₁ ζ₂ : ℂ} (hζ₁ : ‖ζ₁‖ = 1) (hζ₂ : ‖ζ₂‖ = 1)
    (hne : ζ₁ ≠ ζ₂) (hf₁ : f (pt ζ₁) = b) (hf₂ : f (pt ζ₂) = b) {ρ : ℝ}
    (hsmall : ∀ θ : ℝ, ‖cis θ - ζ₁‖ < ρ → f (pt (cis θ)) ≠ A.run 0 ∧ f (pt (cis θ)) ≠ pole)
    (hnc : ∀ a a' : ℝ, a < a' → ∃ β ∈ Ioo a a', f (pt (cis β)) ≠ b) :
    2 / π * ρ ≤ ‖ζ₁ - ζ₂‖ := by
  by_contra hlt
  push Not at hlt
  set a := Complex.arg ζ₁
  have hca : cis a = ζ₁ := N74_1Full.cis_arg hζ₁
  obtain ⟨a'', ha'', hca''⟩ := N74_1Access.exists_cis_Ioo' a hζ₂ (by rw [hca]; exact hne.symm)
  have hch := N74_1Ubc.chord_ge ha''.1.le (by linarith [ha''.2])
  rw [hca, hca'', norm_sub_rev] at hch
  have hpi := Real.pi_pos
  have hmin : min (a'' - a) (2 * π - (a'' - a)) < ρ := by
    have : 2 / π * min (a'' - a) (2 * π - (a'' - a)) < 2 / π * ρ := lt_of_le_of_lt hch hlt
    exact lt_of_mul_lt_mul_left this (by positivity)
  rcases le_total (a'' - a) (2 * π - (a'' - a)) with h | h
  · rw [min_eq_left h] at hmin
    have hconst := arc_const hs hA hf hbT hb0 ha''.1 (by linarith [ha''.2]) (by rw [hca]; exact hf₁)
      (by rw [hca'']; exact hf₂) fun θ hθ => hsmall θ (by
        rw [← hca]
        exact lt_of_le_of_lt (N74_1Chart.norm_cis_sub_le θ a) (by
          rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.2]))
    obtain ⟨β, hβ, hβb⟩ := hnc a a'' ha''.1
    exact hβb (hconst β (Ioo_subset_Icc_self hβ))
  · rw [min_eq_right h] at hmin
    have hca2 : cis (a + 2 * π) = ζ₁ := by rw [N74_1Full.cis_add_two_pi, hca]
    have hconst := arc_const hs hA hf hbT hb0 ha''.2 (by linarith [ha''.1])
      (by rw [hca'']; exact hf₂) (by rw [hca2]; exact hf₁) fun θ hθ => hsmall θ (by
        rw [← hca2]
        exact lt_of_le_of_lt (N74_1Chart.norm_cis_sub_le θ (a + 2 * π)) (by
          rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.1]))
    obtain ⟨β, hβ, hβb⟩ := hnc a'' (a + 2 * π) ha''.2
    exact hβb (hconst β (Ioo_subset_Icc_self hβ))

end Arc

/-! ### `ChartSep` -/

theorem trace_map_dil (c : Curve) {k : ℝ} (hk : k ≠ 0) :
    (c.map (dilation k)).trace = dilation k '' c.trace := by
  unfold Curve.map
  rw [N5_2.trace_ofFun ((N1_1.continuous_dilation' hk).comp_continuousOn
    (N1_2.continuousOn_run c)), image_comp]
  rfl

theorem g_le_one_add (u : ℂ) : Real.sqrt (1 + ‖u‖ ^ 2) ≤ 1 + ‖u‖ := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [norm_nonneg u]

theorem sarg_lb (u v : ℂ) : ‖u - v‖ / ((1 + ‖u‖) * (1 + ‖v‖)) ≤ sarg (pt u) (pt v) := by
  rw [N74_1Prefix.sarg_pt]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos (g_pos u) (g_pos v))
    (mul_le_mul (g_le_one_add u) (g_le_one_add v) (g_pos v).le (by positivity))

theorem far_sep {v : ℂ} (hv1 : 1 / 8 ≤ ‖v‖) (hv2 : ‖v‖ ≤ 8) :
    1 / 16 < sdist (pt 0) (pt v) ∧ 1 / 16 < sdist pole (pt v) := by
  constructor
  · have h1 := sarg_lb 0 v
    rw [zero_sub, norm_neg, norm_zero, add_zero, one_mul] at h1
    have h2 := two_sarg_le_sdist (pt 0) (pt v)
    have h3 : 1 / 9 ≤ ‖v‖ / (1 + ‖v‖) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  · have h1 : 1 / (1 + ‖v‖) ≤ sarg pole (pt v) := by
      rw [sarg_pole_pt]
      exact one_div_le_one_div_of_le (g_pos v) (g_le_one_add v)
    have h2 := two_sarg_le_sdist pole (pt v)
    have h3 : 1 / 9 ≤ 1 / (1 + ‖v‖) := one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith

theorem pb_sep {u v : ℂ} (hu : ‖u‖ ≤ 1 / 8) (hv : ‖v‖ = 8) : 1 / 16 < sdist (pt u) (pt v) := by
  have h1 := sarg_lb u v
  have h2 := two_sarg_le_sdist (pt u) (pt v)
  have h4 : 8 - 1 / 8 ≤ ‖u - v‖ := by
    have := norm_sub_norm_le v u
    rw [norm_sub_rev] at this
    linarith
  have h5 : (1 + ‖u‖) * (1 + ‖v‖) ≤ 9 / 8 * 9 := by
    rw [hv]; nlinarith [norm_nonneg u]
  have h3 : 1 / 2 ≤ ‖u - v‖ / ((1 + ‖u‖) * (1 + ‖v‖)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith

/-- **`ChartSep` holds** for a compact family of proper simple curves and every `d`. -/
theorem chartSep (B : Set Curve) (hB : @IsCompact Curve IGBlueprint.curveTopology B)
    (hsB : B ⊆ properCurves ∩ {c | c.Simple}) (d : ℝ) : N74_1Acc.ChartSep B d := by
  obtain ⟨R, r, hr, hcen⟩ := N74_1Cut.exists_centre B hB (fun A hA => (hsB hA).2) (1 / 8 + d)
  obtain ⟨ρ, hρ, hubc⟩ := ubc_chart B hB hsB (R := R) hr (ε := 1 / 16) (by norm_num)
  have hpi := Real.pi_pos
  have hpi2 : 2 / π ≤ 1 := by rw [div_le_one hpi]; linarith [Real.pi_gt_three]
  refine ⟨2 / π * ρ, by positivity, 0, fun n _ e hg ht hs h1 h2 => ?_⟩
  set A := e.path.map (dilation (Real.exp (-(n : ℝ)))) with hAdef
  have hk : Real.exp (-(n : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
  have hAe : e.path ∈ properCurves := N74_1Prop.mem_properCurves_of_map hs hk (hsB h2).1
  have hpole := N74_1Access.pole_mem_trace hAe
  have hstart : e.path.run 0 = pt 0 := hAe.1
  obtain ⟨y₀, hy₀1, hy₀R, hd⟩ := hcen A h2
  set y : ℂ := (Real.exp n : ℂ) * y₀ with hydef
  have hdil : ∀ z : ℂ, dilation (Real.exp (-(n : ℝ))) (pt z) = pt ((Real.exp (-(n : ℝ)) : ℂ) * z) :=
    fun z => rfl
  have hyy : (Real.exp (-(n : ℝ)) : ℂ) * y = y₀ := by
    rw [hydef, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  have hAtr : A.trace = dilation (Real.exp (-(n : ℝ))) '' e.path.trace := trace_map_dil _ hk
  have hy : pt y ∉ e.path.trace := fun h => by
    have : pt y₀ ∈ A.trace := by rw [hAtr, ← hyy, ← hdil]; exact mem_image_of_mem _ h
    have := hd _ this
    rw [dist_self] at this
    linarith
  have hen := Real.exp_pos (n : ℝ)
  refine ⟨y, hy, ?_, fun G hG hG0 => ?_⟩
  · rw [hydef, norm_mul, Complex.norm_real, Real.norm_of_nonneg hen.le]
    nlinarith
  -- the chart at the outer scale
  set Φ := N74_1Scale.dilHomeo (n : ℝ) with hΦ
  have hΦe : ∀ x, Φ x = dilation (Real.exp (-(n : ℝ))) x := fun x => by
    rw [hΦ, N74_1Scale.coe_dilHomeo]
  have hGp := G_ne_pole hpole hy hG
  have hG₀ : Extended (Φ ∘ G) disc A.traceᶜ := by
    have := extended_comp hG hGp Φ (dil_holo (n : ℝ))
    rwa [Φ.image_compl, show Φ '' e.path.trace = A.trace by
      rw [hAtr]; exact image_congr fun x _ => hΦe x] at this
  have hG₀0 : (Φ ∘ G) (pt 0) = pt y₀ := by
    rw [Function.comp_apply, hG0, hΦe, hdil, hyy]
  have hub := hubc A h2 y₀ hy₀R hd (Φ ∘ G) hG₀ hG₀0
  have hval : ∀ {x z : ℂ}, G (pt x) = pt z →
      (Φ ∘ G) (pt x) = pt ((Real.exp (-(n : ℝ)) : ℂ) * z) := fun h => by
    rw [Function.comp_apply, h, hΦe, hdil]
  have hnorm : ∀ z : ℂ, ‖(Real.exp (-(n : ℝ)) : ℂ) * z‖ = Real.exp (-(n : ℝ)) * ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp : Real.exp (-(n : ℝ)) * Real.exp n = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp1 : Real.exp (-(n : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
  -- the three points
  have hr1 : 0 < Real.exp (-(n : ℝ)) / 8 := by positivity
  have hr2 : 0 < 8 * Real.exp n := by positivity
  have hr3 : 0 < Real.exp n / 8 := by positivity
  obtain ⟨hτ, zp, hzp, hpz⟩ := N74_1Access.firstRadius_mem hAe hr1
  obtain ⟨hσ, zb, hzb, hbz⟩ := N74_1Access.lastRadius_mem hAe hr2
  obtain ⟨hτ', zq, hzq, hqz⟩ := N74_1Access.firstRadius_mem hAe hr3
  have hzp' : ‖(Real.exp (-(n : ℝ)) : ℂ) * zp‖ ≤ 1 / 8 := by
    rw [hnorm, show ‖zp‖ = Real.exp (-(n : ℝ)) / 8 from hzp]
    have := mul_le_mul hexp1 hexp1 (Real.exp_pos _).le zero_le_one
    nlinarith [Real.exp_pos (-(n : ℝ))]
  have hzb' : ‖(Real.exp (-(n : ℝ)) : ℂ) * zb‖ = 8 := by
    rw [hnorm, show ‖zb‖ = 8 * Real.exp n from hzb]
    nlinarith
  have hzq' : ‖(Real.exp (-(n : ℝ)) : ℂ) * zq‖ = 1 / 8 := by
    rw [hnorm, show ‖zq‖ = Real.exp n / 8 from hzq]
    field_simp
    linarith
  -- separation of the accesses of an interior point far from both ends
  have hnc : ∀ (z : ℂ) (a a' : ℝ), a < a' → ∃ β ∈ Ioo a a', G (pt (cis β)) ≠ pt z :=
    fun z a a' haa => N74_1Chart.not_const_chart hAe hG z haa
  have hsep : ∀ (z : ℂ) (x₁ x₂ : ℂ), 1 / 8 ≤ ‖(Real.exp (-(n : ℝ)) : ℂ) * z‖ →
      ‖(Real.exp (-(n : ℝ)) : ℂ) * z‖ ≤ 8 → pt z ∈ e.path.trace → ‖x₁‖ = 1 → ‖x₂‖ = 1 →
      G (pt x₁) = pt z → G (pt x₂) = pt z → x₁ ≠ x₂ → 2 / π * ρ ≤ ‖x₁ - x₂‖ := by
    intro z x₁ x₂ hz1 hz2 hzT hx₁ hx₂ hG₁ hG₂ hne
    obtain ⟨f0, fp⟩ := far_sep hz1 hz2
    refine acc_sep hs hAe hG hzT (OnePoint.coe_ne_infty z) hx₁ hx₂ hne hG₁ hG₂ (fun θ hθ => ?_)
      (hnc z)
    have hθ1 : ‖cis θ‖ = 1 := N74_1Full.norm_cis' θ
    have hb := hub x₁ hx₁ (cis θ) x₁ hθ1.le hx₁.le hθ (by rw [sub_self, norm_zero]; exact hρ)
    rw [hval hG₁] at hb
    constructor
    · intro h
      rw [Function.comp_apply, h, hstart, hΦe, hdil, mul_zero] at hb
      linarith
    · intro h
      rw [Function.comp_apply, h, hΦe] at hb
      have : dilation (Real.exp (-(n : ℝ))) pole = pole := rfl
      rw [this] at hb
      linarith
  have hpT : e.path.run (e.path.firstRadius (Real.exp (-(n : ℝ)) / 8)) ∈ e.path.trace :=
    N74_1Full.run_mem_trace (Ioo_subset_Icc_self hτ)
  have hbT : e.path.run (e.path.lastRadius (8 * Real.exp n)) ∈ e.path.trace :=
    N74_1Full.run_mem_trace (Ioo_subset_Icc_self hσ)
  have hqT : e.path.run (e.path.firstRadius (Real.exp n / 8)) ∈ e.path.trace :=
    N74_1Full.run_mem_trace (Ioo_subset_Icc_self hτ')
  have hcρ : 2 / π * ρ ≤ ρ := by nlinarith
  have hpb : ∀ x₁ x₃ : ℂ, ‖x₁‖ = 1 → ‖x₃‖ = 1 →
      G (pt x₁) = e.path.run (e.path.firstRadius (Real.exp (-(n : ℝ)) / 8)) →
      G (pt x₃) = e.path.run (e.path.lastRadius (8 * Real.exp n)) → 2 / π * ρ ≤ ‖x₁ - x₃‖ := by
    intro x₁ x₃ hx₁ hx₃ hG₁ hG₃
    by_contra hlt
    push Not at hlt
    have hb := hub x₃ hx₃ x₁ x₃ hx₁.le hx₃.le (hlt.trans_le hcρ)
      (by rw [sub_self, norm_zero]; exact hρ)
    rw [hval (hG₁.trans hpz.symm), hval (hG₃.trans hbz.symm)] at hb
    have := pb_sep hzp' hzb'
    linarith
  refine ⟨fun x₁ x₂ x₃ x₄ hx₁ hx₂ hx₃ hx₄ hG₁ hG₂ _ hG₃ hG₄ h34 => ⟨?_, ?_, ?_, ?_, ?_⟩,
    fun x₁ x₂ hx₁ hx₂ hG₁ hG₂ h12 => ?_⟩
  · rw [← hbz] at hG₃ hG₄ hbT
    exact hsep zb x₃ x₄ (by rw [hzb']; norm_num) hzb'.le hbT hx₃ hx₄ hG₃ hG₄ h34
  · exact hpb x₁ x₃ hx₁ hx₃ hG₁ hG₃
  · exact hpb x₁ x₄ hx₁ hx₄ hG₁ hG₄
  · exact hpb x₂ x₃ hx₂ hx₃ hG₂ hG₃
  · exact hpb x₂ x₄ hx₂ hx₄ hG₂ hG₄
  · rw [← hqz] at hG₁ hG₂ hqT
    exact hsep zq x₁ x₂ hzq'.ge (by rw [hzq']; norm_num) hqT hx₁ hx₂ hG₁ hG₂ h12

end IGBlueprint.Lib.N74_1Sep
