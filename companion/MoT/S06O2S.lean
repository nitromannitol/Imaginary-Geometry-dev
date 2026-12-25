import MoT.S06O2R
import MoT.S03F1
import MoT.S06O2Q

/-!
# O2, part S: the transfer to the strip; the deterministic terms; the theorem for fixed `(F, p, c)`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem fld_ext {U : Window} {h k : Fld U} (e : ∀ φ : Test U, h φ = k φ) : h = k := DFunLike.ext _ _ e

/-- The rule for the tests under a conformal map. -/
theorem push_rule {U V : Window} {F : ℂ → ℂ} (hF : Conf F V U) : ∃ T : Test V → Test U,
    (∀ (b : ℂ → ℝ), ContinuousOn b (points V) → ∀ (h : Fld U) (φ : Test V), pullAdd V F b h φ = h (T φ) + ∫ z, b z * φ z) ∧
    ∀ (a : ℂ → ℝ) (φ : Test V), ∫ y, a y * T φ y = ∫ z, a (F z) * φ z := by
  obtain ⟨T, h1, -, h3, h4⟩ := Lib.N4_6FieldCompose.pullAdd_rule (b := fun _ => 0) hF.diff hF.inj hF.maps continuousOn_const
  refine ⟨T, fun b hb h φ => ?_, h3⟩
  obtain ⟨T', h1', h2', h3', h4'⟩ := Lib.N4_6FieldCompose.pullAdd_rule hF.diff hF.inj hF.maps hb
  rw [h2']
  congr 2
  refine test_ext fun u => ?_
  by_cases hu : u ∈ F '' points V
  · obtain ⟨z, hz, rfl⟩ := hu
    have hne : ‖deriv F z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hF.deriv_ne hz))
    exact mul_right_cancel₀ hne ((h4' φ z hz).trans (h4 φ z hz).symm)
  · rw [image_eq_zero_of_notMem_tsupport fun h => hu (h1' φ h), image_eq_zero_of_notMem_tsupport fun h => hu (h1 φ h)]

theorem isGauss_comp {U : Window} {K K' : ℂ → ℂ → ℝ} {F : ℂ → ℂ} (hF : Conf F quantumStrip U) {H : Ω → Fld U}
    (hH : S03F1.IsGauss U K P H)
    (e : ∀ z ∈ points quantumStrip, ∀ w ∈ points quantumStrip, K' z w = K (F z) (F w)) :
    S03F1.IsGauss quantumStrip K' P fun ω => S03F1.comp quantumStrip F (H ω) := by
  obtain ⟨T, h1, h2⟩ := push_rule hF
  refine ⟨hH.prob, ?_, fun φ => ?_⟩
  · exact (Lib.N25_6.measurable_pullAdd_window hF.diff hF.inj hF.maps continuousOn_const).comp_aemeasurable hH.meas
  · have e1 : ∀ ω, S03F1.comp quantumStrip F (H ω) φ = H ω (T φ) := fun ω => by
      unfold S03F1.comp
      rw [h1 (fun _ => 0) continuousOn_const]; simp
    simp only [e1]
    rw [hH.char (T φ)]
    congr 1
    unfold S03F1.pair
    have e2 : ∀ u, ∫ w, K u w * T φ u * T φ w = (∫ w, K u (F w) * φ w) * T φ u := fun u => by
      rw [← h2 (K u) φ, ← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun w => by show K u w * T φ u * T φ w = K u w * T φ w * T φ u; ring)
    simp_rw [e2]
    rw [h2 (fun u => ∫ w, K u (F w) * φ w) φ]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show (∫ w, K (F z) (F w) * φ w) * φ z = ∫ w, K' z w * φ z * φ w
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    show K (F z) (F w) * φ w * φ z = K' z w * φ z * φ w
    by_cases hz : z ∈ points quantumStrip
    · by_cases hw : w ∈ points quantumStrip
      · rw [e z hz w hw]; ring
      · rw [S03F1.test_off φ hw]; ring
    · rw [S03F1.test_off φ hz]; ring

/-- A product test of mass one. -/
theorem exists_unit : ∃ f q : ℝ → ℝ, Hor f ∧ Ver q ∧ (∃ M, ∀ y, |q y| ≤ M) ∧ ∫ z, prodTest f q z = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let c : ContDiffBump (π / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hf : Hor (b.normed volume) := ⟨b.contDiff_normed, b.hasCompactSupport_normed⟩
  have hq : Ver (c.normed volume) := by
    refine ⟨c.contDiff_normed, 1 / 2, by norm_num, fun y hy => ?_⟩
    by_contra h
    have h1 : y ∈ Function.support (c.normed volume) := h
    rw [c.support_normed_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h1
    have h2 : c.rOut = 1 / 2 := rfl
    rw [h2] at h1
    rcases hy with hy | hy <;> linarith [h1.1, h1.2, Real.pi_gt_three]
  obtain ⟨M, hM⟩ := c.continuous_normed.bounded_above_of_compact_support (c.hasCompactSupport_normed (μ := volume))
  refine ⟨_, _, hf, hq, ⟨M, hM⟩, ?_⟩
  simp only [prodTest_apply hf hq]
  rw [integral_complex (fun z => b.normed volume z.re * c.normed volume z.im)]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
  refine (integral_prod_mul (b.normed volume) (c.normed volume)).trans ?_
  rw [b.integral_normed, c.integral_normed, one_mul]

theorem shift_eq {U : Window} (g : Fld U) (c : ℝ) (φ : Test U) : shift g c φ = g φ + c * ∫ z, φ z := S03F1.shift_eval g c φ

/-- **A free field in the strip chart**, after a random shift, is Gaussian with a rough kernel. -/
theorem free_pull {U : Window} {K : ℂ → ℂ → ℝ} (hM : S03F1.Model U K) {G : Ω → Fld U} (hG : S03F1.IsFree U K P G)
    {F : ℂ → ℂ} (hF : Conf F quantumStrip U) (hC : F '' stripArea ≠ univ) :
    ∃ X : Ω → ℝ, ∀ᵐ ω ∂P, ModeGood (S03F1.comp quantumStrip F (shift (G ω) (X ω))) := by
  obtain ⟨T, h1, h2⟩ := push_rule hF
  obtain ⟨f, q, hf, hq, ⟨M, hM'⟩, hu⟩ := exists_unit
  obtain ⟨C, θ, hr⟩ := rough_pk hM hF hC
  set ρ : Test U := T (prodTest f q)
  have hρ : ∫ z, ρ z = 1 := by
    have := h2 (fun _ => 1) (prodTest f q)
    simpa only [one_mul, hu] using this
  have hH := S03F1.free_pin_smooth hM ρ hρ hG
  refine ⟨fun ω => -(G ω ρ), ?_⟩
  obtain ⟨A, hA, hb⟩ := hr.pot hf hq hM'
  have ham : Measurable (S03F1.potT (pk F K) (prodTest f q)) := by
    have hm : Measurable fun p : ℂ × ℂ => pk F K p.1 p.2 * prodTest f q p.2 :=
      hr.meas.mul ((prodTest f q).continuous.measurable.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hr' := hr.pin ham hA hb (S03F1.pair K ρ ρ)
  refine ae_modeGood_gauss hr' (isGauss_comp hF hH fun z hz w hw => ?_)
  have key : ∀ z ∈ points quantumStrip, S03F1.potT (pk F K) (prodTest f q) z = S03F1.potT K ρ (F z) := fun z hz => by
    unfold S03F1.potT
    rw [h2 (K (F z)) (prodTest f q)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    show pk F K z w * prodTest f q w = K (F z) (F w) * prodTest f q w
    by_cases hw : w ∈ points quantumStrip
    · rw [pk_eq (points_strip ▸ hz) (points_strip ▸ hw)]
    · rw [S03F1.test_off _ hw, mul_zero, mul_zero]
  rw [key z hz, key w hw, pk_eq (points_strip ▸ hz) (points_strip ▸ hw)]
  rfl

/-! ## Deterministic terms -/

/-- Continuous on the strip, with logarithmic growth at the edges and linear growth in `x`. -/
def LogB (m : ℂ → ℝ) : Prop := ContinuousOn m (points quantumStrip) ∧
  ∃ c : ℝ, 0 ≤ c ∧ ∀ t, ∀ y ∈ Ioo 0 π, |m (pt2 t y)| ≤ c * (1 + |t| + |Real.log (dep y)|)

theorem LogB.add {m m' : ℂ → ℝ} (h : LogB m) (h' : LogB m') : LogB fun z => m z + m' z := by
  obtain ⟨h1, c, hc, h2⟩ := h
  obtain ⟨h1', c', hc', h2'⟩ := h'
  exact ⟨h1.add h1', c + c', by positivity, fun t y hy =>
    (abs_add_le _ _).trans ((add_le_add (h2 t y hy) (h2' t y hy)).trans (by rw [add_mul]))⟩

theorem LogB.mul {m : ℂ → ℝ} (h : LogB m) (a : ℝ) : LogB fun z => a * m z := by
  obtain ⟨h1, c, hc, h2⟩ := h
  exact ⟨continuousOn_const.mul h1, |a| * c, by positivity, fun t y hy => by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h2 t y hy) (abs_nonneg _)⟩

theorem logB_const (a : ℝ) : LogB fun _ => a :=
  ⟨continuousOn_const, |a|, abs_nonneg _, fun t y _ => le_mul_of_one_le_right (abs_nonneg _) (by
    linarith [abs_nonneg t, abs_nonneg (Real.log (dep y))])⟩

theorem logB_sum {f : ℕ → ℂ → ℝ} (m : ℕ) (h : ∀ j < m, LogB (f j)) : LogB fun z => ∑ j ∈ Finset.range m, f j z := by
  induction m with
  | zero => simpa using logB_const 0
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun j hj => h j (by omega)).add (h m (by omega))

theorem LogB.meanOK {m : ℂ → ℝ} (h : LogB m) : ∃ C, MeanOK m C := by
  obtain ⟨h1, c, hc, h2⟩ := h
  refine ⟨4 * c, h1, by positivity, fun t y hy => (h2 t y hy).trans ?_⟩
  have hd := dep_pos hy
  rw [abs_of_nonpos (Real.log_nonpos hd.le (dep_le_one y)), Real.rpow_def_of_pos hd]
  set L := -Real.log (dep y)
  have hL : 0 ≤ L := neg_nonneg.2 (Real.log_nonpos hd.le (dep_le_one y))
  have e : Real.log (dep y) * -(1 / 4) = L / 4 := by simp only [L]; ring
  rw [e]
  have h3 := Real.add_one_le_exp (L / 4)
  have h4 : 1 + |t| ≤ (1 + |t|) ^ 3 := le_self_pow₀ (by linarith [abs_nonneg t]) (by norm_num)
  calc c * (1 + |t| + L) ≤ c * ((1 + |t|) * (1 + L)) := by gcongr; nlinarith [abs_nonneg t]
    _ ≤ c * ((1 + |t|) ^ 3 * (4 * Real.exp (L / 4))) := by gcongr; linarith
    _ = _ := by ring

theorem LogB.modeGood {m : ℂ → ℝ} (h : LogB m) : ModeGood (regular quantumStrip m) := by
  obtain ⟨C, hC⟩ := h.meanOK
  exact hC.modeGood

theorem regular_eval {m : ℂ → ℝ} (hm : ContinuousOn m (points quantumStrip)) (φ : Test quantumStrip) :
    regular quantumStrip m φ = ∫ z, m z * φ z :=
  Lib.N25_2.regular_apply (hm.locallyIntegrableOn quantumStrip.isOpen.measurableSet) φ

theorem int_cont_mul {m : ℂ → ℝ} (hm : ContinuousOn m (points quantumStrip)) (φ : Test quantumStrip) :
    Integrable fun z => m z * φ z := by
  have hc : ContinuousOn (fun z => m z * φ z) (tsupport (φ : ℂ → ℝ)) :=
    (hm.mono φ.tsupport_subset).mul φ.continuous.continuousOn
  refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1
    (hc.integrableOn_compact φ.hasCompactSupport.isCompact)
  exact subset_tsupport _ (right_ne_zero_of_mul hz)

section
variable {F : ℂ → ℂ} {U : Window}

theorem logB_corr (hF : Conf F quantumStrip U) (hC : F '' stripArea ≠ univ) (γ : ℝ) : LogB (corr γ F) := by
  have hd : DifferentiableOn ℂ F stripArea := by have := hF.diff; rwa [points_strip] at this
  have hi : InjOn F stripArea := by have := hF.inj; rwa [points_strip] at this
  obtain ⟨k, hD⟩ := S06O1.distortion_strip hd hi hC
  refine ⟨hF.corr_cont γ, |Q γ| * k, mul_nonneg (abs_nonneg _) (by linarith [hD.one_le]), fun t y hy => ?_⟩
  unfold corr
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hD.log_deriv _ (pt2_strip hy)) (abs_nonneg _)

theorem logB_log (hF : Conf F quantumStrip U) (hC : F '' stripArea ≠ univ) {p : ℂ} (hp : p ∉ F '' stripArea) :
    LogB fun z => Real.log ‖F z - p‖ := by
  have hd : DifferentiableOn ℂ F stripArea := by have := hF.diff; rwa [points_strip] at this
  have hi : InjOn F stripArea := by have := hF.inj; rwa [points_strip] at this
  obtain ⟨k, hD⟩ := S06O1.distortion_strip hd hi hC
  have hk := hD.one_le
  have hp0 := Real.posLog_nonneg (x := ‖p‖)
  refine ⟨ContinuousOn.log (hF.diff.continuousOn.sub continuousOn_const).norm fun z hz => ?_,
    k + Real.posLog ‖p‖ + 1, by positivity, fun t y hy => ?_⟩
  · refine norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => hp ⟨z, points_strip ▸ hz, h⟩)
  · have hs := pt2_strip (t := t) hy
    have hd0 : S06O1.depth (pt2 t y) = dep y := rfl
    have hs0 : S06O1.size (pt2 t y) = 1 + |t| := rfl
    have h1 := hD.sep_out _ hs p hp
    have h2 := hD.log_norm _ hs
    rw [hd0, hs0] at h1 h2
    have hL : |Real.log (dep y)| = -Real.log (dep y) := abs_of_nonpos (Real.log_nonpos (dep_pos hy).le (dep_le_one y))
    have hdp : 0 < dep y ^ k := Real.rpow_pos_of_pos (dep_pos hy) _
    have hlow : 0 < Real.exp (-(k * (1 + |t|))) * dep y ^ k := by positivity
    have h3 := Real.log_le_log hlow h1
    rw [Real.log_mul (Real.exp_pos _).ne' hdp.ne', Real.log_exp, Real.log_rpow (dep_pos hy)] at h3
    have h4 : Real.log ‖F (pt2 t y) - p‖ ≤ Real.log 2 + Real.posLog ‖F (pt2 t y)‖ + Real.posLog ‖p‖ := by
      refine (Real.log_le_log (hlow.trans_le h1) (norm_sub_le _ _)).trans ?_
      exact (le_max_right _ _).trans Real.posLog_add
    have ht := abs_nonneg t
    have hL0 := abs_nonneg (Real.log (dep y))
    have h5 := Real.log_two_lt_d9
    set S := 1 + |t| + |Real.log (dep y)|
    have hS : 1 ≤ S := by simp only [S]; linarith
    have h6 : Real.posLog ‖p‖ ≤ Real.posLog ‖p‖ * S := le_mul_of_one_le_right hp0 hS
    have h7 : k * S = k * (1 + |t|) + k * |Real.log (dep y)| := by simp only [S]; ring
    show |Real.log ‖F (pt2 t y) - p‖| ≤ (k + Real.posLog ‖p‖ + 1) * S
    have h8 : (k + Real.posLog ‖p‖ + 1) * S = k * S + Real.posLog ‖p‖ * S + S := by ring
    rw [h8, abs_le]
    rw [hL] at h7
    constructor
    · nlinarith
    · linarith

/-- The decomposition of the component field. -/
theorem compFld_eq (hF : Conf F quantumStrip U) (hC : F '' stripArea ≠ univ) (γ : ℝ) (m : ℕ) (p : ℕ → ℂ) (c : ℕ → ℝ) (A X : ℝ)
    (G : Fld U) : compFld γ F m p c A G = S03F1.comp quantumStrip F (shift G X) +
      (regular quantumStrip (fun z => corr γ F z + -X) +
        regular quantumStrip fun z => (∑ j ∈ Finset.range m, c j * Real.log ‖F z - p j‖) + A) := by
  rw [← add_assoc]
  unfold compFld
  congr 1
  obtain ⟨T, h1, h2⟩ := push_rule hF
  refine fld_ext fun φ => ?_
  have hc := (logB_corr hF hC γ).1
  show pullAdd quantumStrip F (corr γ F) G φ = pullAdd quantumStrip F (fun _ => 0) (shift G X) φ +
    regular quantumStrip (fun z => corr γ F z + -X) φ
  rw [h1 _ hc, h1 _ continuousOn_const, regular_eval (m := fun z => corr γ F z + -X) (hc.add continuousOn_const), shift_eq]
  have h3 := h2 (fun _ => 1) φ
  simp only [one_mul] at h3
  have h4 : ∫ z, (corr γ F z + -X) * φ z = (∫ z, corr γ F z * φ z) + -X * ∫ z, φ z := by
    simp_rw [add_mul]
    rw [integral_add (int_cont_mul hc φ) ((S03F1.integrable_test φ).const_mul _), integral_const_mul]
  rw [h4, h3]
  simp only [zero_mul, integral_zero]
  ring

theorem ae_modeGood' {K : ℂ → ℂ → ℝ} (hM : S03F1.Model U K) {G : Ω → Fld U}
    (hG : S03F1.IsFree U K P G) (γ : ℝ) (hF : Conf F quantumStrip U)
    (hC : F '' stripArea ≠ univ) (m : ℕ) (p : ℕ → ℂ) (hp : ∀ j < m, p j ∉ F '' stripArea) (c : ℕ → ℝ) :
    ∀ᵐ ω ∂P, ∀ A : ℝ, ModeGood (compFld γ F m p c A (G ω)) := by
  obtain ⟨X, hX⟩ := free_pull hM hG hF hC
  filter_upwards [hX] with ω hω A
  rw [compFld_eq hF hC γ m p c A (X ω)]
  exact hω.add (((logB_corr hF hC γ).add (logB_const _)).modeGood.add
    (((logB_sum m fun j hj => (logB_log hF hC (hp j hj)).mul (c j)).add (logB_const A)).modeGood))

end

end MoT.S06O2
