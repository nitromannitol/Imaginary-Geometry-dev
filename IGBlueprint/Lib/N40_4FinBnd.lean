import IGBlueprint.Lib.N40_4FinOfr
import IGBlueprint.Lib.N37_2FinHar

/-!
# Node 40.4: the difference of the two residuals in the disk, and the charts of the circle

`disk_diff`: the residual of the disk field given the state, less the residual of the plane field given the walls and the
run, is an explicit harmonic function. `arc_chart`: the charts of the punctured disk at its circle.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N29_1 (cutExteriorField)

variable {p : Seed} {K θ : ℝ}

theorem shift_ap {U : Window} (g : Fld U) (c : ℝ) (φ : Test U) : shift g c φ = g φ + c * ∫ z, φ z := by
  rw [N25_2Pin.shift_apply]; rfl

/-- The points of the punctured disk whose image lies in `O`. -/
def pre (e : PlaneRay) (q : ℝ) (O : Set ℂ) : Set ℂ := points punctured ∩ localCoord (e.inv q) ⁻¹' O

theorem isOpen_pre {e : PlaneRay} (hg : e.generated) (q : ℝ) {O : Set ℂ} (hO : IsOpen O) : IsOpen (pre e q O) :=
  (N21_2Fin.chart_conf hg q).1.continuousOn.isOpen_inter_preimage punctured.isOpen hO

/-- **The difference of the residuals.** -/
theorem disk_diff {e : PlaneRay} (hg : e.generated) {q : ℝ} {H₀ D₀ : PlaneField} {O : Set ℂ} (hO : IsOpen O) {M : ℂ → ℝ}
    (hM : Harmonic O M) (hR : Represents (H₀ - D₀) O M) {x : St × DiskField} {h₁ : ℂ → ℝ} {a c : ℝ}
    (hb : restrictField punctured x.2 = shift (cutExteriorField p e q (shift H₀ c)) a)
    (hh : ∀ z, x.1.2.2.2.2.harmonic p.q p.C z = h₁ z + a) :
    Harmonic (pre e q O) (fun z => M (localCoord (e.inv q) z) + c - e.chartTerm p q (localCoord (e.inv q) z) - h₁ z) ∧
      Represents (rsd p x - pullAdd punctured (localCoord (e.inv q)) (fun _ => 0) D₀) (pre e q O)
        fun z => M (localCoord (e.inv q) z) + c - e.chartTerm p q (localCoord (e.inv q) z) - h₁ z := by
  obtain ⟨hd, hi, hm⟩ := N21_2Fin.chart_conf hg q
  set f := localCoord (e.inv q) with hf
  have hpo := isOpen_pre hg q hO
  have hpD : points punctured ⊆ D := by rw [N21_2Fin.points_punctured]; exact sdiff_subset
  have k1 : Harmonic (pre e q O) (M ∘ f) := fun z hz =>
    N4_1.harmonicAt_comp (hM _ hz.2) (hd.analyticAt (punctured.isOpen.mem_nhds hz.1))
  have k2 : Harmonic (pre e q O) (e.chartTerm p q ∘ f) := fun z hz =>
    N4_1.harmonicAt_comp (N37_2Fin.term_harmonic (hg q) p _ (hm hz.1)) (hd.analyticAt (punctured.isOpen.mem_nhds hz.1))
  have e1 : h₁ = fun z => x.1.2.2.2.2.harmonic p.q p.C z - a := funext fun z => by rw [hh]; ring
  have k3 : Harmonic (pre e q O) h₁ := fun z hz => by
    rw [e1]
    exact (N24_2Fin.harmonic_word _ p.q p.C z (hpD hz.1)).sub (InnerProductSpace.harmonicAt_const a)
  refine ⟨fun z hz => (((k1 z hz).add (InnerProductSpace.harmonicAt_const c)).sub (k2 z hz)).sub (k3 z hz), fun φ hφ => ?_⟩
  obtain ⟨ψ, p1, p2⟩ := N21_2Fin.exists_push (U := (⊤ : Window)) (V := punctured) hd hi (fun _ _ => mem_univ _) φ
  have key : ∀ v : ℂ → ℝ, Harmonic (pre e q O) v → Integrable fun w => v w * φ w := fun v hv => by
    refine Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport fun x hx => ?_) φ.hasCompactSupport.mul_left
    exact (hv _ (hφ (tsupport_mul_subset_right hx))).1.continuousAt.mul φ.continuous.continuousAt
  have i0 : Integrable fun w => φ w := N21_2Fin.integrable_test φ
  -- the field in the disk
  have a1 : restrictField punctured x.2 φ = H₀ ψ + c * (∫ z, φ z) - (∫ z, e.chartTerm p q (f z) * φ z) + a * ∫ z, φ z := by
    rw [hb, shift_ap]
    show pullAdd punctured f _ _ φ + _ = _
    rw [p1.apply hd hi (fun _ _ => mem_univ _) (N21_2Fin.contOn_chart_back hg p q), shift_ap]
    have : ∫ z, ψ z = ∫ z, φ z := by
      have := p1.integral hd hi (fun _ _ => mem_univ _) (fun _ => 1)
      simpa using this
    rw [this, show (∫ z, -e.chartTerm p q (localCoord (e.inv q) z) * φ z) = -∫ z, e.chartTerm p q (f z) * φ z by
      rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun z => by ring)]
    ring
  have a2 : rsd p x φ = restrictField punctured x.2 φ - ∫ z, x.1.2.2.2.2.harmonic p.q p.C z * φ z := by
    unfold rsd
    rw [N4_7.restrictField_apply punctured_le, N4_7.restrictField_apply punctured_le]
    show x.2 _ - regular dWin _ _ = _
    rw [N25_2.regular_apply ((contOn_harmonic _ p.q p.C).locallyIntegrableOn dWin.isOpen.measurableSet)]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun z => by
      show _ * (asTest dWin φ) z = _
      rw [N4_7.asTest_apply punctured_le])
  have a3 : ∫ z, x.1.2.2.2.2.harmonic p.q p.C z * φ z = (∫ z, h₁ z * φ z) + a * ∫ z, φ z := by
    rw [← integral_const_mul, ← integral_add (key _ k3) (i0.const_mul a)]
    exact integral_congr_ae (ae_of_all _ fun z => by
      show x.1.2.2.2.2.harmonic p.q p.C z * φ z = h₁ z * φ z + a * φ z
      rw [hh]; ring)
  have a4 : pullAdd punctured f (fun _ => 0) D₀ φ = D₀ ψ := by
    rw [p1.apply hd hi (fun _ _ => mem_univ _) continuousOn_const]; simp
  have a5 : H₀ ψ - D₀ ψ = ∫ z, M (f z) * φ z := by
    have h1 := hR ψ (p2.trans (by rintro _ ⟨z, hz, rfl⟩; exact (hφ hz).2))
    rw [p1.integral hd hi (fun _ _ => mem_univ _)] at h1
    exact h1
  show rsd p x φ - pullAdd punctured f (fun _ => 0) D₀ φ = _
  have i1 : Integrable fun w => M (f w) * φ w := key _ k1
  have i2 : Integrable fun w => e.chartTerm p q (f w) * φ w := key _ k2
  have e2 : ∫ z, (M (f z) + c - e.chartTerm p q (f z) - h₁ z) * φ z =
      (∫ z, M (f z) * φ z) + c * (∫ z, φ z) - (∫ z, e.chartTerm p q (f z) * φ z) - ∫ z, h₁ z * φ z := by
    have b1 : (fun z => (M (f z) + c - e.chartTerm p q (f z) - h₁ z) * φ z) =
        fun z => (M (f z) * φ z + c * φ z - e.chartTerm p q (f z) * φ z) - h₁ z * φ z := by funext z; ring
    have i4 : Integrable fun z => M (f z) * φ z + c * φ z := i1.add (i0.const_mul c)
    have i5 : Integrable fun z => M (f z) * φ z + c * φ z - e.chartTerm p q (f z) * φ z := i4.sub i2
    rw [b1, integral_sub i5 (key _ k3), integral_sub i4 i2, integral_add i1 (i0.const_mul c), integral_const_mul]
  rw [e2, a2, a1, a3, a4, ← a5]; ring

/-- The chart of the circle at the angle `a`. -/
def arc (a : ℝ) (w : ℂ) : ℂ := Complex.exp (Complex.I * (a + w))

theorem arc_mem (a : ℝ) {w : ℂ} (hw : w ∈ H) : arc a w ∈ points punctured := by
  rw [N21_2Fin.points_punctured]
  exact ⟨exp_mem_D (y := (a : ℂ) + w) (add_mem_H hw), Complex.exp_ne_zero _⟩

theorem norm_arc (a : ℝ) (w : ℂ) : ‖arc a w‖ = Real.exp (-w.im) := by
  unfold arc; rw [Complex.norm_exp]; simp

/-- **The charts at the circle.** -/
theorem arc_chart (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) : bankChart (points punctured) ρ (arc a) := by
  have hsub : halfDisk ρ ⊆ H := inter_subset_left
  refine ⟨hρ, ?_, fun u hu v hv huv => ?_, fun w hw => arc_mem a (hsub hw), fun x hx L hL hLc => ?_⟩
  · unfold arc; fun_prop
  · obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (show Complex.exp _ = Complex.exp _ from huv)
    have h1 : u - v = 2 * π * n := by
      have h2 : Complex.I * (u - v - 2 * π * n) = 0 := by linear_combination hn
      have h3 := (mul_eq_zero.1 h2).resolve_left Complex.I_ne_zero
      linear_combination h3
    have h2 : ‖u - v‖ < 2 := by
      have := norm_sub_le u v
      have h3 := mem_ball_zero_iff.1 hu.2
      have h4 := mem_ball_zero_iff.1 hv.2
      linarith
    have h3 : n = 0 := by
      by_contra hn0
      have h4 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have h5 : ‖u - v‖ = 2 * π * |(n : ℝ)| := by
        rw [h1]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_two, Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_gt_three]
    rw [h3] at h1
    simpa [sub_eq_zero] using h1
  · have hLD : L ⊆ D := hL.trans (by rw [N21_2Fin.points_punctured]; exact sdiff_subset)
    rcases L.eq_empty_or_nonempty with rfl | hne
    · exact Eventually.of_forall fun w h => h
    obtain ⟨z, hz, hmax⟩ := hLc.exists_isMaxOn hne continuous_norm.continuousOn
    have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (hLD hz)
    have h2 : Tendsto (fun w : ℂ => ‖arc a w‖) (𝓝[halfDisk ρ] (x : ℂ)) (𝓝 1) := by
      have h3 : Continuous fun w : ℂ => ‖arc a w‖ := by
        have : (fun w : ℂ => ‖arc a w‖) = fun w => Real.exp (-w.im) := funext fun w => norm_arc a w
        rw [this]; fun_prop
      have h4 := h3.tendsto (x : ℂ)
      rw [norm_arc] at h4
      simp only [Complex.ofReal_im, neg_zero, Real.exp_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    filter_upwards [h2.eventually (lt_mem_nhds h1)] with w hw hwL
    exact absurd (hmax hwL) (not_le.2 hw)

end IGBlueprint.Lib.N40_4Fin
