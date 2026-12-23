import IGBlueprint.Lib.N79_1RulGroWgt

/-!
# Node 79.1, `GrowStep`: the weight on dyadic scales

See `N79_1RulGroWgt`. `Qs R n`: the points of the unit disc at distance at least `2 · 2⁻ⁿ` from the complement of `R`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1Rul.Gro

open IGBlueprint IGBlueprint.Lib.N26_2
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos coe_bumpTest)
open QuantumZipper (zeroGFFTestCov)

def dy (n : ℕ) : ℝ := 1 * (1 / 2) ^ n

theorem dy_pos (n : ℕ) : 0 < dy n := by unfold dy; positivity

theorem dy_le (n : ℕ) : dy n ≤ 1 := by
  unfold dy; rw [one_mul]; exact pow_le_one₀ (by norm_num) (by norm_num)

def Qs (R : Window) (n : ℕ) : Set ℂ := closedBall 0 1 \ thickening (2 * dy n) (points R)ᶜ

theorem Qs_cpt (R : Window) (n : ℕ) : IsCompact (Qs R n) := (isCompact_closedBall _ _).diff isOpen_thickening

theorem Qs_sub (R : Window) (n : ℕ) : cthickening (dy n) (Qs R n) ⊆ points R := cthickening_diff_thickening _ _ (dy_pos n)

/-- The variance of a normalized bump, uniformly up to the boundary. -/
theorem var_unit {R : Window} (hR : Greenian R) (hb : points R ⊆ closedBall 0 1) {n : ℕ} {y : ℂ} (hyR : y ∈ points R)
    (hB : closedBall y (dy n) ⊆ points R) :
    zeroGFFTestCov R (bumpTest y (dy_pos n) hB) (bumpTest y (dy_pos n) hB) / (dy n ^ 2 * bumpMass) ^ 2 ≤
      8 * Real.pi * expNegInvGlue 1 * 8 / bumpMass + 8 * Real.pi * expNegInvGlue 1 * Real.log 2 / bumpMass * n := by
  have hn : ∀ w ∈ points R, ‖w‖ ≤ 1 := fun w hw => mem_closedBall_zero_iff.1 (hb hw)
  have hv : ‖((4 : ℝ) : ℂ)‖ ≤ 4 * 1 := by rw [Complex.norm_real]; norm_num
  have hout : ∀ w ∈ closedBall (y + ((4 : ℝ) : ℂ)) 1, w ∉ points R := fun w hw hwR => by
    have h1 := hn w hwR
    have h2 := hn y hyR
    rw [mem_closedBall, dist_eq_norm] at hw
    have e : ((4 : ℝ) : ℂ) = w - y - (w - (y + ((4 : ℝ) : ℂ))) := by ring
    have h3 : ‖((4 : ℝ) : ℂ)‖ ≤ ‖w‖ + ‖y‖ + ‖w - (y + ((4 : ℝ) : ℂ))‖ := by
      conv_lhs => rw [e]
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)] at h3
    linarith
  have h := var_far R hR (dy_pos n) (dy_le n) hB hv hout
  have hq : (1 : ℝ) / dy n = 2 ^ n := by unfold dy; rw [one_mul, one_div, one_div, inv_pow, inv_inv]
  rw [hq, Real.log_pow] at h
  refine h.trans_eq ?_
  ring

/-- The bump of a field in the window, and in a smaller window. -/
theorem bump_restrict {V R : Window} (hVR : V ≤ R) {y : ℂ} {δ : ℝ} (hδ : 0 < δ) (hB : closedBall y δ ⊆ points V) (T : Fld R) :
    restrictField V T (bumpTest y hδ hB) = T (bumpTest y hδ (hB.trans hVR)) := by
  rw [N2_3R.restrictField_apply hVR]
  congr 1
  refine DFunLike.ext _ _ fun z => ?_
  rw [N2_3R.asTest_eq hVR]
  simp only [N2_3R.incl, TestFunction.monoCLM_apply, hVR]
  rfl

/-- **One weight controls every mean.** -/
theorem exists_weight {R : Window} (hR : Greenian R) (hb : points R ⊆ closedBall 0 1) :
    ∃ G : Fld R → ℝ≥0∞, Measurable G ∧ ∫⁻ T, G T ∂gffLaw R (fun _ => 0) < ⊤ ∧
      ∀ κ : Measure (Fld R), IsProbabilityMeasure κ → ∫⁻ T, G T ∂κ < ⊤ → ∀ (V : Window) (m : ℂ → ℝ), V ≤ R → LQGMetric.ZBAdmissible V →
        Harmonic (points V) m → κ.map (restrictField V) = gffLaw V m → logBound m (points V) (points V)ᶜ := by
  obtain ⟨V₀, hV₀⟩ : ∃ x : ℝ, x = 8 * Real.pi * expNegInvGlue 1 * 8 / bumpMass := ⟨_, rfl⟩
  obtain ⟨V₁, hV₁⟩ : ∃ x : ℝ, x = 8 * Real.pi * expNegInvGlue 1 * Real.log 2 / bumpMass := ⟨_, rfl⟩
  set c := V₁ / 2 with hc
  set b := Real.log 2 + V₀ / 2 with hbd
  set f : ℕ → Fld R → ℂ → ℝ≥0∞ := fun n T y => ENNReal.ofReal (Real.exp |bumpField (Qs R n) (dy_pos n) (Qs_sub R n) T y|) with hf
  have hfm : ∀ n, Measurable fun p : Fld R × ℂ => f n p.1 p.2 := fun n =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_bumpField (Qs_cpt R n) (dy_pos n) (Qs_sub R n) measurable_id).abs)
  have hfin : ∀ n, IsFiniteMeasure (volume.restrict (Qs R n)) := fun n => ⟨by
    rw [Measure.restrict_apply_univ]; exact (Qs_cpt R n).measure_lt_top⟩
  set J : ℕ → Fld R → ℝ≥0∞ := fun n T => ∫⁻ y in Qs R n, f n T y with hJ
  have hIm : ∀ n, Measurable (J n) := fun n => (hfm n).lintegral_prod_right'
  have hsw : ∀ (n : ℕ) (κ : Measure (Fld R)), IsProbabilityMeasure κ → ∫⁻ T, J n T ∂κ = ∫⁻ y in Qs R n, (∫⁻ T, f n T y ∂κ) := fun n κ _ =>
    lintegral_lintegral_swap (hfm n).aemeasurable
  have hball : ∀ n, ∀ y ∈ Qs R n, closedBall y (dy n) ⊆ points R := fun n y hy => (closedBall_subset_cthickening hy _).trans (Qs_sub R n)
  have hfe : ∀ n, ∀ y (hy : y ∈ Qs R n), ∀ T, f n T y =
      ENNReal.ofReal (Real.exp |T (bumpTest y (dy_pos n) (hball n y hy)) / (dy n ^ 2 * bumpMass)|) := fun n y hy T => by
    simp only [hf, bumpField, dite_eq_left hy]
  have h0 : Harmonic (points R) fun _ => 0 := fun z _ => InnerProductSpace.harmonicOnNhd_const (0 : ℝ) z (mem_univ z)
  have hPp := (N25_2.gff_gffLaw hR.2 (harm_loc h0)).1
  have hmom : ∀ n, ∀ y ∈ Qs R n, ∫⁻ T, f n T y ∂gffLaw R (fun _ => 0) ≤ ENNReal.ofReal (Real.exp (c * n + b)) := fun n y hy => by
    have h1 := bump_up hR.2 h0 (dy_pos n) (hball n y hy)
    simp only [hfe n y hy]
    refine h1.trans ?_
    have h2 := var_unit hR hb (hball n y hy (mem_closedBall_self (dy_pos n).le)) (hball n y hy)
    rw [← hV₀, ← hV₁] at h2
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : Real.exp (c * n + b) = 2 * Real.exp ((V₀ + V₁ * n) / 2) := by
      rw [show c * n + b = Real.log 2 + (V₀ + V₁ * n) / 2 by rw [hc, hbd]; ring, Real.exp_add (Real.log 2), Real.exp_log (by norm_num)]
    rw [e1, abs_zero, zero_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
  refine ⟨fun T => ∑' n : ℕ, ENNReal.ofReal (Real.exp (-((c + 1) * n + b))) * J n T,
    Measurable.tsum fun n => (hIm n).const_mul _, ?_, fun κ hκ hG V m hVR hV hm hlaw => ?_⟩
  · rw [lintegral_tsum fun n => ((hIm n).const_mul _).aemeasurable]
    have h1 : ∀ n : ℕ, ∫⁻ T, ENNReal.ofReal (Real.exp (-((c + 1) * n + b))) * J n T ∂gffLaw R (fun _ => 0) ≤
        volume (closedBall (0 : ℂ) 1) * ENNReal.ofReal (Real.exp (-1)) ^ n := fun n => by
      rw [lintegral_const_mul _ (hIm n), hsw n _ hPp]
      have h2 : ∫⁻ y in Qs R n, (∫⁻ T, f n T y ∂gffLaw R (fun _ => 0)) ≤
          ENNReal.ofReal (Real.exp (c * n + b)) * volume (closedBall (0 : ℂ) 1) := by
        refine (setLIntegral_mono measurable_const fun y hy => hmom n y hy).trans ?_
        rw [setLIntegral_const]
        exact mul_le_mul_right (measure_mono sdiff_subset) _
      refine (mul_le_mul_right h2 _).trans (le_of_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_comm, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
        ← Real.exp_nat_mul]
      congr 3; ring
    refine (ENNReal.tsum_le_tsum h1).trans_lt ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_lt_top measure_closedBall_lt_top (ENNReal.inv_lt_top.2 (tsub_pos_iff_lt.2 (ENNReal.ofReal_lt_one.2 ?_)))
    simp
  · set C := ∫⁻ T, ∑' n : ℕ, ENNReal.ofReal (Real.exp (-((c + 1) * n + b))) * J n T ∂κ with hC
    have hCt : C < ⊤ := hG
    set M := max C.toReal 1 with hM
    have hM1 : 0 < M := lt_max_of_lt_right one_pos
    have hCM : C ≤ ENNReal.ofReal M := (ENNReal.ofReal_toReal hCt.ne).symm.le.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have hrm : Measurable (restrictField V : Fld R → Fld V) := N2_3R.measurable_restrictField hVR
    have h1 : ∀ n : ℕ, ∫⁻ y in Qs R n, (∫⁻ T, f n T y ∂κ) ≤ ENNReal.ofReal (Real.exp ((c + 1) * n + b + Real.log M)) := fun n => by
      have h2 : ENNReal.ofReal (Real.exp (-((c + 1) * n + b))) * ∫⁻ T, J n T ∂κ ≤ C := by
        rw [← lintegral_const_mul _ (hIm n)]
        exact lintegral_mono fun T => ENNReal.le_tsum (f := fun n : ℕ => ENNReal.ofReal (Real.exp (-((c + 1) * n + b))) * J n T) n
      have h3 := mul_le_mul_right (h2.trans hCM) (ENNReal.ofReal (Real.exp ((c + 1) * n + b)))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, hsw n κ hκ] at h3
      rwa [Real.exp_add _ (Real.log M), Real.exp_log hM1]
    refine logBound_of_scale V.isOpen.isClosed_compl (δ₀ := 3 / 2) (α := b + Real.log M + Real.log (expNegInvGlue 1) - Real.log bumpMass)
      (β := c + 1 - 2 * Real.log (1 / 2)) (N := 0) (by norm_num) fun n _ z hz hcl => ?_
    have hcl' : ∀ w ∉ points V, 3 * dy n < dist z w := fun w hw => by
      have h2 := hcl w hw
      have e : 2 * (3 / 2 * (1 / 2 : ℝ) ^ n) = 3 * dy n := by unfold dy; ring
      rwa [e] at h2
    have hd := dy_pos n
    have hV2 : ∀ y ∈ closedBall z (dy n), closedBall y (dy n) ⊆ points V := fun y hy w hw => by
      by_contra h
      have h2 := hcl' w h
      rw [mem_closedBall] at hy hw
      linarith [dist_triangle z y w, dist_comm z y, dist_comm y w]
    have hQ : closedBall z (dy n) ⊆ Qs R n := fun y hy => by
      have h2 : y ∈ points R := hVR (hV2 y hy (mem_closedBall_self hd.le))
      refine ⟨hb h2, fun ht => ?_⟩
      obtain ⟨w, hw, hyw⟩ := mem_thickening_iff.1 ht
      have h3 := hcl' w fun h => hw (hVR h)
      rw [mem_closedBall] at hy
      linarith [dist_triangle z y w, dist_comm z y]
    have h4 : ∫⁻ y in closedBall z (dy n), ENNReal.ofReal (Real.exp |m y|) ≤ ENNReal.ofReal (Real.exp ((c + 1) * n + b + Real.log M)) := by
      refine le_trans ?_ ((lintegral_mono_set hQ).trans (h1 n))
      refine setLIntegral_mono' measurableSet_closedBall fun y hy => ?_
      have h5 := bump_low hV hm hd (hV2 y hy)
      have hgm : Measurable fun T : Fld V => ENNReal.ofReal (Real.exp |T (bumpTest y hd (hV2 y hy)) / (dy n ^ 2 * bumpMass)|) :=
        ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((LQGMetric.measurable_distOn_apply _).div_const _).abs)
      rw [← hlaw] at h5
      refine (h5.trans_eq (lintegral_map hgm hrm)).trans (le_of_eq (lintegral_congr fun T => ?_))
      rw [hfe n y (hQ hy), bump_restrict hVR]
    have h5 := abs_le_of_lintegral V.isOpen hm hd (fun y hy => hV2 y hy (mem_closedBall_self hd.le)) subset_rfl (F := m) (fun _ _ => rfl) h4
    have hlog : Real.log (dy n ^ 2 * bumpMass) = 2 * n * Real.log (1 / 2) + Real.log bumpMass := by
      rw [Real.log_mul (by positivity) bumpMass_pos.ne', Real.log_pow]
      unfold dy
      rw [one_mul, Real.log_pow]
      push_cast; ring
    rw [hlog] at h5
    linarith

end IGBlueprint.Lib.N79_1Rul.Gro
