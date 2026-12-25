import MoT.S04L3A
import MoT.S04L1H

/-!
# L3, part B: the law of `√v B + d t`

Almost every path goes from zero to infinity; the stopped path and the later increments are independent at a fixed time; at a fixed time the
stopped path is a Brownian bridge plus a linear path with an independent end; the maximum over a bounded time has a finite mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open QuantumZipper.Williams (occVar)

namespace MoT.S04L3

open MoT.Lev MoT.S04L1

instance (v d b : ℝ) : IsProbabilityMeasure (driftLaw v d b) := by
  have := measurable_lin_right v d b
  rw [driftLaw_eq]; infer_instance

theorem lintegral_driftLaw (v d : ℝ) {G : HalfPath → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x ∂driftLaw v d 0 = ∫⁻ w, G (lin v d 0 w) ∂Lev.wiener := by
  rw [driftLaw_eq, lintegral_map hG (measurable_lin_right v d 0)]

theorem ae_good (v : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᵐ w ∂Lev.wiener, Good (lin v d 0 w) := by
  filter_upwards [ae_wiener_zero, ae_all_iff.2 fun n : ℕ =>
    QuantumZipper.Williams.ae_eventually_gt goodBM (σ := √v) hd n] with w h0 h1
  refine ⟨by simp [lin, h0], tendsto_atTop.2 fun c => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge c
  obtain ⟨T, hT⟩ := h1 n
  filter_upwards [eventually_ge_atTop T] with t ht
  have := hT t ht
  simp only [QuantumZipper.Williams.dpath, h0, sub_zero] at this
  simp only [lin, ContinuousMap.coe_mk]
  linarith

/-- The stopped path and the later increments, at a fixed time. -/
theorem lintegral_stop_incr' (v d : ℝ) (t : ℝ≥0) {A H : HalfPath → ℝ≥0∞} (hA : Measurable A) (hH : Measurable H) :
    ∫⁻ x, A (stopPath t x) * H (incr t x) ∂driftLaw v d 0 =
      (∫⁻ x, A (stopPath t x) ∂driftLaw v d 0) * ∫⁻ x, H x ∂driftLaw v d 0 := by
  have h1 : ∀ w, stopPath t (lin v d 0 w) = stopPath t (lin v d 0 (stopPath t w)) := fun w => by
    ext u; simp [stopPath, lin]
  have h2 : ∀ w, incr t (lin v d 0 w) = lin v d 0 (incr t w) := fun w => by
    ext u; simp only [incr, lin, ContinuousMap.coe_mk, NNReal.coe_add]; ring
  have hl := measurable_lin_right v d 0
  have hA' : Measurable fun x => A (stopPath t x) := hA.comp (measurable_stopPath t)
  have hG : Measurable fun p : HalfPath × HalfPath => A (stopPath t (lin v d 0 p.1)) * H (lin v d 0 p.2) :=
    ((hA'.comp hl).comp measurable_fst).mul ((hH.comp hl).comp measurable_snd)
  have h := lintegral_stop_incr t hG
  have hAH : Measurable fun x => A (stopPath t x) * H (incr t x) := hA'.mul (hH.comp (measurable_incr t))
  rw [lintegral_driftLaw v d hAH, lintegral_driftLaw v d hA', lintegral_driftLaw v d hH]
  simp only [← h1, ← h2] at h
  rw [h]
  have hAl : Measurable fun w => A (stopPath t (lin v d 0 w)) := hA'.comp hl
  have hHl : Measurable fun w => H (lin v d 0 w) := hH.comp hl
  rw [← lintegral_mul_const _ hAl]
  refine lintegral_congr fun w => ?_
  rw [lintegral_const_mul _ hHl]

/-! ## The bridge -/

/-- The bridge of length `t` and variance rate `v` made from `w`, plus the linear path with the value `y` at the time `t`. -/
def brr (v : ℝ) (t : ℝ≥0) (y : ℝ) (w : HalfPath) : HalfPath :=
  ⟨fun u => √v * (w (min u t) - (min u t : ℝ≥0) / t * w t) + (min u t : ℝ≥0) / t * y, by fun_prop⟩

theorem measurable_brr (v : ℝ) : Measurable fun p : ℝ≥0 × ℝ × HalfPath => brr v p.1 p.2.1 p.2.2 := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  have h1 : Measurable fun p : ℝ≥0 × ℝ × HalfPath => p.2.2 (min u p.1) :=
    (show Continuous fun p : ℝ≥0 × ℝ × HalfPath => p.2.2 (min u p.1) by fun_prop).measurable
  have h2 : Measurable fun p : ℝ≥0 × ℝ × HalfPath => p.2.2 p.1 :=
    (show Continuous fun p : ℝ≥0 × ℝ × HalfPath => p.2.2 p.1 by fun_prop).measurable
  simp only [brr, ContinuousMap.coe_mk]
  fun_prop

theorem continuous_brr (v : ℝ) (t : ℝ≥0) (w : HalfPath) : Continuous fun y => brr v t y w := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  show Continuous fun p : ℝ × ℝ≥0 => √v * (w (min p.2 t) - (min p.2 t : ℝ≥0) / t * w t) + (min p.2 t : ℝ≥0) / t * p.1
  fun_prop

theorem stop_lin (v d : ℝ) {t : ℝ≥0} (ht : 0 < t) (w : HalfPath) :
    stopPath t (lin v d 0 w) = brr v t (lin v d 0 w t) w := by
  ext u
  have : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [stopPath, lin, brr, ContinuousMap.coe_mk]
  field_simp
  ring

theorem indep_bridge (v : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    IndepFun (fun w : HalfPath => w t) (fun w => brr v t 0 w) Lev.wiener := by
  have hB := isPreBrownianReal_wiener
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hm2 : ∀ s : ℝ≥0, MemLp (fun w : HalfPath => w s) 2 Lev.wiener := fun s =>
    (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have h : IndepFun (fun (w : HalfPath) (_ : Unit) => w t)
      (fun (w : HalfPath) (u : ℝ≥0) => w (min u t) - ((min u t : ℝ≥0) / t : ℝ) * w t) Lev.wiener := by
    apply IsGaussianProcess.indepFun_of_covariance_eq_zero
    · apply hB.isGaussianProcess.of_isGaussianProcess
      rintro (_ | u)
      · exact ⟨{t}, { toFun x := x ⟨t, by simp⟩, map_add' x y := by simp, map_smul' c x := by simp }, by simp⟩
      · exact ⟨{t, min u t},
          { toFun x := x ⟨min u t, by simp⟩ - ((min u t : ℝ≥0) / t : ℝ) * x ⟨t, by simp⟩
            map_add' x y := by simp; ring
            map_smul' c x := by simp; ring }, by simp⟩
    · exact fun _ => (measurable_eval t).aemeasurable
    · exact fun u => ((measurable_eval _).sub ((measurable_eval t).const_mul _)).aemeasurable
    · intro _ u
      rw [covariance_fun_sub_right (hm2 _) (hm2 _) ((hm2 _).const_mul _), covariance_const_mul_right,
        hB.covariance_eval, hB.covariance_eval, min_self, min_eq_right (min_le_right u t)]
      field_simp
      ring
  have h' := h.comp (φ := fun f : Unit → ℝ => f ()) (ψ := fun f : ℝ≥0 → ℝ => fun u => √v * f u)
    (measurable_pi_apply (X := fun _ : Unit => ℝ) ()) (measurable_pi_iff.2 fun u =>
      (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) u).const_mul _)
  rw [IndepFun_iff_Indep] at h' ⊢
  refine indep_of_indep_of_le_right h' ?_
  refine Measurable.comap_le (@ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _ (_) _ |>.2 fun u => ?_)
  have e : (fun w : HalfPath => brr v t 0 w u) = (fun f : ℝ≥0 → ℝ => f u) ∘
      ((fun f : ℝ≥0 → ℝ => fun u => √v * f u) ∘ fun (w : HalfPath) (u : ℝ≥0) => w (min u t) - ((min u t : ℝ≥0) / t : ℝ) * w t) := by
    funext w; simp [brr]
  rw [e]
  exact (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) u).comp (comap_measurable _)

theorem map_lin_eval (v d : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    Lev.wiener.map (fun w => lin v d 0 w t) = gaussianReal (d * t) (occVar (√v) t) := by
  have h := QuantumZipper.Williams.hasLaw_dpath goodBM (√v) d (m := t) (by exact_mod_cast ht)
  rw [← h.map_eq]
  refine Measure.map_congr ?_
  filter_upwards [ae_wiener_zero] with w hw
  simp [lin, QuantumZipper.Williams.dpath, hw]

/-- The law of the path stopped at the fixed time `t`. -/
theorem lintegral_stop {v : ℝ} (hv : 0 < v) (d : ℝ) {t : ℝ≥0} (ht : 0 < t) {Ψ : HalfPath → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ x, Ψ (stopPath t x) ∂driftLaw v d 0 =
      ∫⁻ y, ENNReal.ofReal (gaussianPDFReal (d * t) (occVar (√v) t) y) * ∫⁻ w, Ψ (brr v t y w) ∂Lev.wiener := by
  let J : ℝ × HalfPath → HalfPath := fun p => ⟨fun u => p.2 u + (min u t : ℝ≥0) / t * p.1, by fun_prop⟩
  have hJ : Measurable J := ContinuousMap.measurable_iff_eval.2 fun u =>
    ((measurable_eval u).comp measurable_snd).add (measurable_fst.const_mul _)
  have hJb : ∀ y w, J (y, brr v t 0 w) = brr v t y w := fun y w => by ext u; simp [J, brr]
  have hb0 : Measurable fun w => brr v t 0 w := (measurable_brr v).comp (measurable_prodMk_left.comp measurable_prodMk_left)
  have hl : Measurable fun w : HalfPath => lin v d 0 w t := (measurable_eval t).comp (measurable_lin_right v d 0)
  have hind : IndepFun (fun w => lin v d 0 w t) (fun w => brr v t 0 w) Lev.wiener :=
    (indep_bridge v ht).comp (φ := fun r : ℝ => 0 + √v * r + d * t) (ψ := id) (by fun_prop) measurable_id
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hl.aemeasurable hb0.aemeasurable).1 hind
  have hvar : occVar (√v) t ≠ 0 :=
    QuantumZipper.Williams.occVar_ne_zero (by exact_mod_cast ht) (Real.sqrt_pos.2 hv).ne'
  have hΨJ : Measurable fun p => Ψ (J p) := hΨ.comp hJ
  have hΨs : Measurable fun x => Ψ (stopPath t x) := hΨ.comp (measurable_stopPath t)
  rw [lintegral_driftLaw v d hΨs]
  calc ∫⁻ w, Ψ (stopPath t (lin v d 0 w)) ∂Lev.wiener
      = ∫⁻ w, Ψ (J (lin v d 0 w t, brr v t 0 w)) ∂Lev.wiener := by simp only [stop_lin v d ht, hJb]
    _ = ∫⁻ p, Ψ (J p) ∂(Lev.wiener.map fun w => (lin v d 0 w t, brr v t 0 w)) :=
        (lintegral_map hΨJ (hl.prodMk hb0)).symm
    _ = ∫⁻ y, ∫⁻ q, Ψ (J (y, q)) ∂(Lev.wiener.map fun w => brr v t 0 w) ∂gaussianReal (d * t) (occVar (√v) t) := by
        rw [hmap, map_lin_eval v d ht, lintegral_prod _ hΨJ.aemeasurable]
    _ = _ := by
        rw [gaussianReal_of_var_ne_zero _ hvar, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
          hΨJ.lintegral_prod_right']
        refine lintegral_congr fun y => ?_
        have hy : Measurable fun q => Ψ (J (y, q)) := hΨJ.comp measurable_prodMk_left
        rw [Pi.mul_apply, lintegral_map hy hb0]
        simp only [hJb]
        rfl

/-! ## The maximum over a bounded time -/

/-- The supremum of `|x|` over `[0,T]`. -/
def supAbs (T : ℝ≥0) (x : HalfPath) : ℝ≥0∞ := ⨆ s : ℝ≥0, ‖x (min s T)‖ₑ

theorem le_supAbs {T s : ℝ≥0} (hs : s ≤ T) (x : HalfPath) : ‖x s‖ₑ ≤ supAbs T x := by
  have := le_iSup (fun s : ℝ≥0 => ‖x (min s T)‖ₑ) s
  rwa [min_eq_left hs] at this

theorem measurable_supAbs (T : ℝ≥0) : Measurable (supAbs T) :=
  (lowerSemicontinuous_iSup fun s => (show Continuous fun x : HalfPath => ‖x (min s T)‖ₑ by fun_prop).lowerSemicontinuous).measurable

theorem lintegral_supAbs_lt_top (v d : ℝ) (T : ℝ≥0) : ∫⁻ x, supAbs T x ∂driftLaw v d 0 < ∞ := by
  set D : Set ℝ≥0 := range fun n => min (TopologicalSpace.denseSeq ℝ≥0 n) T
  have hD : D.Countable := countable_range _
  have hDT : ∀ t ∈ D, t ≤ T := by rintro _ ⟨n, rfl⟩; exact min_le_right _ _
  let S : ℝ → HalfPath → ℝ≥0∞ := fun γ w => ⨆ t ∈ D, ENNReal.ofReal (rexp (γ * w t - γ ^ 2 / 2 * t))
  have hS : ∀ γ, ∫⁻ w, S γ w ∂Lev.wiener < ∞ := fun γ =>
    (QuantumZipper.E6.lintegral_iSup_expMart_le isPreBrownianReal_wiener γ T hD hDT).trans_lt (by finiteness)
  have hSm : ∀ γ, Measurable (S γ) := fun γ => Measurable.biSup D hD fun t _ => by
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (((measurable_eval t).const_mul γ).sub_const _))
  set c : ℝ≥0∞ := ENNReal.ofReal (rexp (T / 2))
  have key : ∀ w s, ‖lin v d 0 w (min s T)‖ₑ ≤ ENNReal.ofReal √v * (c * (S 1 w + S (-1) w)) + ENNReal.ofReal (|d| * T) := by
    intro w
    have hcl : IsClosed {s : ℝ≥0 | ‖lin v d 0 w (min s T)‖ₑ ≤
        ENNReal.ofReal √v * (c * (S 1 w + S (-1) w)) + ENNReal.ofReal (|d| * T)} :=
      isClosed_le (by fun_prop) continuous_const
    refine fun s => hcl.closure_subset_iff.2 ?_ ((TopologicalSpace.denseRange_denseSeq ℝ≥0) s)
    rintro _ ⟨n, rfl⟩
    set t := min (TopologicalSpace.denseSeq ℝ≥0 n) T with ht
    have htD : t ∈ D := ⟨n, rfl⟩
    have htT : (t : ℝ) ≤ T := by exact_mod_cast hDT t htD
    have h1 : ∀ γ : ℝ, γ ^ 2 = 1 → ENNReal.ofReal (rexp (γ * w t)) ≤ c * S γ w := by
      intro γ hγ
      calc ENNReal.ofReal (rexp (γ * w t)) ≤ c * ENNReal.ofReal (rexp (γ * w t - γ ^ 2 / 2 * t)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
            rw [hγ]; linarith
        _ ≤ c * S γ w := by gcongr; exact le_iSup₂ (f := fun t (_ : t ∈ D) => ENNReal.ofReal (rexp (γ * w t - γ ^ 2 / 2 * t))) t htD
    have h2 : |w t| ≤ rexp (1 * w t) + rexp (-1 * w t) := by
      have := Real.add_one_le_exp (1 * w t)
      have := Real.add_one_le_exp (-1 * w t)
      have := Real.exp_pos (1 * w t)
      have := Real.exp_pos (-1 * w t)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h3 : |lin v d 0 w t| ≤ √v * |w t| + |d| * T := by
      simp only [lin, ContinuousMap.coe_mk, zero_add]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v), abs_of_nonneg (NNReal.coe_nonneg t)]
      gcongr
    show ‖lin v d 0 w t‖ₑ ≤ _
    rw [Real.enorm_eq_ofReal_abs]
    calc ENNReal.ofReal |lin v d 0 w t| ≤ ENNReal.ofReal (√v * (rexp (1 * w t) + rexp (-1 * w t)) + |d| * T) := by
          gcongr; exact h3.trans (by gcongr)
      _ = ENNReal.ofReal √v * (ENNReal.ofReal (rexp (1 * w t)) + ENNReal.ofReal (rexp (-1 * w t))) + ENNReal.ofReal (|d| * T) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
          rw [mul_add c]
          gcongr
          · exact h1 1 (by norm_num)
          · exact h1 (-1) (by norm_num)
  rw [lintegral_driftLaw v d (measurable_supAbs T)]
  refine (lintegral_mono fun w => iSup_le (key w)).trans_lt ?_
  have hs : Measurable fun w => S 1 w + S (-1) w := (hSm 1).add (hSm (-1))
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (hs.const_mul c), lintegral_const_mul _ hs,
    lintegral_add_left (hSm 1)]
  have h1 := (hS 1).ne
  have h2 := (hS (-1)).ne
  simp only [lintegral_const, measure_univ, mul_one]
  finiteness

end MoT.S04L3
