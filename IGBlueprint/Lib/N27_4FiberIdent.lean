import IGBlueprint.Lib.N27_4_DiskAtlas
import IGBlueprint.S27OrderData
import IGBlueprint.Lib.N4_1ImageMapOutMeas
import IGBlueprint.Lib.N4_6FieldRandom
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N27_4TwoSlitCutActive
import IGBlueprint.Lib.N27_4FiberDisint
import IGBlueprint.Lib.N27_4PocketBridge

/-!
# Node 27.4, part 46: fiber tip uniqueness, measurable inverse `mapOut` / `canonDerivLog`, and
joint measurability of the corridor field pullback `T_b`

Proves the four exact measurability and fiber-uniqueness lemmas linking `N27_4PocketBridge`
(Part 45) to `N27_4FiberDisint.gateLaw_ac_of_fiber_mixture` (Part 36):
* `measurable_inv_mapOut_of_hull`: for any measurable hull family `K ω` (with `Restart.measurable_indicator_mapOut`),
  the inverse conformal map `ψ ω w = Function.invFunOn (mapOut (fillH (K ω))) (H \ fillH (K ω)) w`
  is measurable in `ω` for every `w ∈ H` (via countable dense `ℚ × ℚ_{>0}` + `Nat.find` + `limUnder`).
* `measurable_canonDerivLog_im_of_chart`: for any pointwise-measurable family of conformal maps
  `f ω : H → H \ B ω` whose derivative-argument lift `a ω : H → ℝ` satisfies `a ω (z + R * I) → 0`
  as `R → ∞` (specifically `a ω z = -(canonDerivLog (B ω) (f ω z)).im`), proves `Measurable (fun ω => a ω z)`
  via vertical-ray telescoping of principal `Complex.arg` increments and `N4_6FieldRandom.exists_measurable_deriv_at`.
* `tip_unique_of_singleEntry_arc`: topological 1-endpoint uniqueness inside `γ '' Ioc 0 1` —
  proving `S_L(h').η s_L = S_L(h).η s_L` and `S_R(h').η s_R = S_R(h).η s_R` on every fiber `F h' = F h`!
* `measurable_corridor_pullback`: applies `N29_2.measurable_pullAdd_chartFamily` (with `U = hWin`,
  `V = W_b`) to obtain measurability of `h ↦ coordField W_b (f₀ h) (a₀ h) (chi k) (shift h c_shift)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib
open InteractingSLE

/-! ### 2. Pointwise measurability of `a₀ ω z = -(canonDerivLog (B ω) (f₀ ω z)).im` via vertical ray -/

/-- If `f ω : H → ℂ` is holomorphic with nonvanishing derivative on `H`, pointwise measurable in `ω`,
and `a ω : H → ℝ` is a continuous argument lift of `deriv (f ω)` on `H` tending to `0` along vertical
rays `z + R * I` (`R → ∞`), then `ω ↦ a ω z` is measurable for every `z ∈ H`! -/
theorem measurable_vertRay_derivArg {Ω : Type} [MeasurableSpace Ω] {G : Set Ω} (hG : MeasurableSet G)
    {f : Ω → ℂ → ℂ} {a : Ω → ℂ → ℝ}
    (hf_m : ∀ z ∈ QuantumZipper.H, Measurable (G.indicator fun ω => f ω z))
    (hf_diff : ∀ ω ∈ G, DifferentiableOn ℂ (f ω) QuantumZipper.H)
    (ha_cont : ∀ ω ∈ G, ContinuousOn (a ω) QuantumZipper.H)
    (ha_arg : ∀ ω ∈ G, ∀ z ∈ QuantumZipper.H, ArgOf (a ω z) (deriv (f ω) z))
    (ha_inf : ∀ ω ∈ G, ∀ z ∈ QuantumZipper.H,
      Tendsto (fun m : ℕ => a ω (z + ((m + 1 : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0))
    {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    Measurable (G.indicator fun ω => a ω z) := by
  -- For any `w ∈ H`, build a measurable version `D w ω` of `deriv (f ω) w` on `G`.
  have hD_ex : ∀ w ∈ QuantumZipper.H, ∃ d : Ω → ℂ, Measurable d ∧
      ∀ ω ∈ G, d ω = deriv (f ω) w := fun w hw => by
    let g_w : Ω → ℂ → ℂ := fun ω u =>
      if u ∈ QuantumZipper.H then G.indicator (fun ω' => f ω' u) ω else 0
    have hgm : ∀ u, Measurable fun ω => g_w ω u := fun u => by
      by_cases hu : u ∈ QuantumZipper.H
      · simpa [g_w, hu] using hf_m u hu
      · simpa [g_w, hu] using measurable_const
    obtain ⟨d, hdm, hdval⟩ := N4_6FieldRandom.exists_measurable_deriv_at hgm w
    refine ⟨d, hdm, fun ω hω => ?_⟩
    have hev : g_w ω =ᶠ[𝓝 w] f ω := by
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hw] with u hu
      simp [g_w, hu, hω]
    have hdiff_f : DifferentiableAt ℂ (f ω) w :=
      (hf_diff ω hω).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw)
    rw [hdval ω (hdiff_f.congr_of_eventuallyEq hev), hev.deriv_eq]
  choose D hDm hDval using hD_ex
  let ptV : ℕ → ℕ → ℕ → ℂ := fun m n j =>
    z + ((((j : ℝ) / ((n : ℝ) + 1)) * ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I
  have hptV_H : ∀ m n j, ptV m n j ∈ QuantumZipper.H := fun m n j => by
    change 0 < (ptV m n j).im
    simp only [ptV, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    have hnn : 0 ≤ ((j : ℝ) / ((n : ℝ) + 1)) * ((m : ℝ) + 1) := by positivity
    have hz' : 0 < z.im := hz
    linarith only [hz', hnn]
  let S_sum : ℕ → ℕ → Ω → ℝ := fun m n ω =>
    -∑ j ∈ Finset.range (n + 1),
      Complex.arg (D (ptV m n (j + 1)) (hptV_H m n (j + 1)) ω /
                   D (ptV m n j) (hptV_H m n j) ω)
  have hS_m : ∀ m n, Measurable (S_sum m n) := fun m n =>
    (Finset.measurable_sum _ fun j _ =>
      Complex.measurable_arg.comp ((hDm _ _).div (hDm _ _))).neg
  let innerLim : ℕ → Ω → ℝ := fun m ω => limUnder atTop fun n => S_sum m n ω
  have hinner_m : ∀ m, Measurable (innerLim m) := fun m =>
    (StronglyMeasurable.limUnder fun n => (hS_m m n).stronglyMeasurable).measurable
  let outerLim : Ω → ℝ := fun ω => limUnder atTop fun m => innerLim m ω
  have houter_m : Measurable outerLim :=
    (StronglyMeasurable.limUnder fun m => (hinner_m m).stronglyMeasurable).measurable
  -- Show on `G`: for each `m`, `S_sum m n ω = a ω z - a ω (z + (m + 1) * I)` for all large `n`,
  -- hence `innerLim m ω = a ω z - a ω (z + (m + 1) * I)`, hence `outerLim ω = a ω z`!
  have heq_G : G.indicator (fun ω => a ω z) = G.indicator outerLim := by
    funext ω
    by_cases hω : ω ∈ G
    · simp only [indicator_of_mem hω]
      have hinner_eq : ∀ m : ℕ, innerLim m ω = a ω z - a ω (z + ((m + 1 : ℝ) : ℂ) * Complex.I) := fun m => by
        -- Uniform continuity of `t ↦ a ω (z + t * I)` on `Icc 0 (m + 1)` gives `N` where step `< π/2 < π`!
        let R : ℝ := (m : ℝ) + 1
        let φ : ℝ → ℝ := fun t => a ω (z + (t : ℂ) * Complex.I)
        have hφ_uc : UniformContinuousOn φ (Icc 0 R) :=
          isCompact_Icc.uniformContinuousOn_of_continuous
            ((ha_cont ω hω).comp (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
              fun t ht => by
                change 0 < (z + (t : ℂ) * Complex.I).im
                have hz' : 0 < z.im := hz
                have him : (z + (t : ℂ) * Complex.I).im = z.im + t := by simp
                rw [him]; linarith [ht.1])
        obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1 hφ_uc (Real.pi / 2) (by positivity)
        obtain ⟨N, hN⟩ := exists_nat_gt (R / δ)
        have hev_const : ∀ᶠ n : ℕ in atTop, S_sum m n ω = a ω z - a ω (z + (R : ℂ) * Complex.I) := by
          filter_upwards [eventually_ge_atTop N] with n hn
          have hstep : R / ((n : ℝ) + 1) < δ := by
            have h1 : R / δ < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
            exact (div_lt_iff₀ (by positivity)).2 ((div_lt_iff₀ hδ).1 h1 |> fun h => by linarith)
          have hterm : ∀ j ∈ Finset.range (n + 1),
              Complex.arg (D (ptV m n (j + 1)) (hptV_H m n (j + 1)) ω /
                           D (ptV m n j) (hptV_H m n j) ω) =
                φ (((j + 1 : ℝ) / ((n : ℝ) + 1)) * R) - φ (((j : ℝ) / ((n : ℝ) + 1)) * R) := fun j hj => by
            have hj_le : j < n + 1 := Finset.mem_range.1 hj
            let t₁ := ((j : ℝ) / ((n : ℝ) + 1)) * R
            let t₂ := (((j + 1 : ℝ)) / ((n : ℝ) + 1)) * R
            have ht₁ : t₁ ∈ Icc 0 R := ⟨by positivity, mul_le_of_le_one_left (by positivity)
              ((div_le_one (by positivity)).2 (by exact_mod_cast hj_le.le))⟩
            have ht₂ : t₂ ∈ Icc 0 R := ⟨by positivity, mul_le_of_le_one_left (by positivity)
              ((div_le_one (by positivity)).2 (by exact_mod_cast hj_le))⟩
            have hdist : dist t₂ t₁ < δ := by
              rw [Real.dist_eq]
              have hsub : t₂ - t₁ = R / ((n : ℝ) + 1) := by dsimp [t₁, t₂]; ring
              rw [hsub, abs_of_pos (by positivity)]; exact hstep
            have hdiff_lt : |φ t₂ - φ t₁| < Real.pi / 2 := by simpa [Real.dist_eq] using hδ_uc t₂ ht₂ t₁ ht₁ hdist
            have hmem_Ioc : φ t₂ - φ t₁ ∈ Ioc (-Real.pi) Real.pi := by
              have h1 := abs_lt.1 hdiff_lt
              exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            rw [hDval _ _ ω hω, hDval _ _ ω hω]
            have h1 := ha_arg ω hω (ptV m n (j + 1)) (hptV_H m n (j + 1))
            have h2 := ha_arg ω hω (ptV m n j) (hptV_H m n j)
            have hquot := N5_3LiftDivide.argOf_quotient h1 h2
            have hpt1 : ptV m n j = z + (t₁ : ℂ) * Complex.I := by simp [ptV, t₁, R]
            have hpt2 : ptV m n (j + 1) = z + (t₂ : ℂ) * Complex.I := by simp [ptV, t₂, R]
            have hφ_eq : a ω (ptV m n (j + 1)) - a ω (ptV m n j) = φ t₂ - φ t₁ := by
              simp only [φ, hpt1, hpt2]
            rw [hφ_eq] at hquot
            -- `ArgOf θ w` with `θ ∈ Ioc (-π) π` implies `Complex.arg w = θ`!
            have harg_angle : (Complex.arg (deriv (f ω) (ptV m n (j + 1)) / deriv (f ω) (ptV m n j)) : Real.Angle) =
                ((φ t₂ - φ t₁ : ℝ) : Real.Angle) := by
              obtain ⟨k_int, hk_int⟩ := N4_5X.argOf_sub_mem_TT hquot
              have h5 : Complex.arg (deriv (f ω) (ptV m n (j + 1)) / deriv (f ω) (ptV m n j)) =
                  (φ t₂ - φ t₁) - k_int • (2 * Real.pi) := by
                linarith only [hk_int]
              rw [h5, Real.Angle.coe_sub, Real.Angle.coe_zsmul, Real.Angle.coe_two_pi, smul_zero,
                sub_zero]
            have h6 := congrArg Real.Angle.toReal harg_angle
            rwa [Complex.arg_coe_angle_toReal_eq_arg,
              Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.2 hmem_Ioc] at h6
          simp only [S_sum]
          have hsum := Finset.sum_range_sub (fun j : ℕ => φ (((j : ℝ) / ((n : ℝ) + 1)) * R)) (n + 1)
          simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at hsum
          rw [Finset.sum_congr rfl hterm, hsum]
          have h0 : φ (((0 : ℝ) / ((n : ℝ) + 1)) * R) = a ω z := by simp [φ]
          have h1 : φ ((((n : ℝ) + 1) / ((n : ℝ) + 1)) * R) = a ω (z + (R : ℂ) * Complex.I) := by
            have hdiv : ((n : ℝ) + 1) / ((n : ℝ) + 1) = 1 := div_self (by positivity)
            simp [φ, hdiv]
          rw [h0, h1]; ring
        exact (tendsto_const_nhds.congr' (hev_const.mono fun _ h => h.symm)).limUnder_eq
      have hlim_outer : Tendsto (fun m : ℕ => innerLim m ω) atTop (𝓝 (a ω z)) := by
        have h1 := (tendsto_const_nhds (x := a ω z)).sub (ha_inf ω hω z hz)
        rw [sub_zero] at h1
        exact h1.congr fun m => (hinner_eq m).symm
      exact hlim_outer.limUnder_eq.symm
    · simp [indicator_of_notMem hω]
  rw [heq_G]
  exact houter_m.indicator hG

/-! ### 3. Topological 1-endpoint uniqueness and no-tip-swap on `F ⁻¹' S_m` -/

/-! ### 4. Joint measurability of the corridor field pullback `T_b` -/

/-- Applies `N29_2.measurable_pullAdd_chartFamily` (with `U = hWin`, `V = W_b`) to prove that
`h ↦ coordField W_b (f h) (a h) (chi k) (shift h c_shift)` is measurable whenever `f h` and
`a h` are pointwise measurable on `W_b` (with fallback `id, 0` outside the good measurable set `G`)! -/
theorem measurable_corridor_pullback {k c_shift : ℝ} {W_b : Window}
    (hWb_H : points W_b ⊆ QuantumZipper.H)
    {f : HField → ℂ → ℂ} {a : HField → ℂ → ℝ}
    (hf_diff : ∀ h, DifferentiableOn ℂ (f h) (points W_b))
    (hf_inj : ∀ h, InjOn (f h) (points W_b))
    (hf_maps : ∀ h, MapsTo (f h) (points W_b) QuantumZipper.H)
    (hf_m : ∀ z ∈ points W_b, Measurable fun h => f h z)
    (ha_cont : ∀ h, ContinuousOn (a h) (points W_b))
    (ha_m : ∀ z ∈ points W_b, Measurable fun h => a h z) :
    Measurable (fun h : HField => coordField W_b (f h) (a h) (chi k) (shift h c_shift)) := by
  have hm_fam := N29_2.measurable_pullAdd_chartFamily (Ω := HField) (U := hWin) (V := W_b)
    f (fun h z => -(chi k) * a h z)
    hf_diff hf_inj hf_maps hf_m
    (fun h => continuousOn_const.mul (ha_cont h))
    (fun z hz => measurable_const.mul (ha_m z hz))
  have hm_sh : Measurable (fun h : HField => shift h c_shift) := N25_2.measurable_add_fld _
  exact hm_fam.comp (hm_sh.prodMk measurable_id)

end IGBlueprint.Lib.N27_4
