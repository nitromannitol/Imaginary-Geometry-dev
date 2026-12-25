import MoT.S03A1BY
import MoT.S03A1BZE

/-!
# A1b, part ZF: an additive constant

`shift_area`, `shift_edge`: adding a constant `c` to the field multiplies the area by `e^{γc}` and the length by `e^{γc/2}`, also in
the approximations. So the statements hold for free fields with any constant, also random.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

open MoT.Anc MoT.S03F1

theorem mass_atScale {φ : ℂ → ℝ} (h : ∫ z, φ z = 1) (x : ℂ) (s : ℝ) : ∫ w, atScale φ x s w = 1 := by
  have := integral_atScale φ x s fun _ => 1
  simpa only [one_mul, mul_one, h] using this

theorem withDensity_scale {X : Type} [MeasurableSpace X] (ν : Measure X) {k : ℝ} (hk : 0 ≤ k) (F : X → ℝ) :
    ν.withDensity (fun x => ENNReal.ofReal (k * F x)) = ENNReal.ofReal k • ν.withDensity fun x => ENNReal.ofReal (F x) := by
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1; funext x
  rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hk]

/-- A vague limit multiplied by a constant. -/
theorem vague_smul {X : Type} [TopologicalSpace X] [MeasurableSpace X] {O : Set X} {μs μs' : ℕ → Measure X} {μ : Measure X} {k : ℝ}
    (e : ∀ j, μs' j = ENNReal.ofReal k • μs j) (h1 : μ Oᶜ = 0) (h2 : ∀ K, IsCompact K → K ⊆ O → μ K < ⊤)
    (h3 : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ O → Tendsto (fun j => ∫ z, f z ∂μs j) atTop (𝓝 (∫ z, f z ∂μ))) :
    (ENNReal.ofReal k • μ) Oᶜ = 0 ∧ (∀ K, IsCompact K → K ⊆ O → (ENNReal.ofReal k • μ) K < ⊤) ∧
      ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ O →
        Tendsto (fun j => ∫ z, f z ∂μs' j) atTop (𝓝 (∫ z, f z ∂(ENNReal.ofReal k • μ))) := by
  refine ⟨by simp [h1], fun K hK hKO => ?_, fun f hf hfc hfO => ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h2 K hK hKO)
  · simp only [e, integral_smul_measure]
    exact (h3 f hf hfc hfO).const_smul _

theorem bands_smul {X : Type} [MeasurableSpace X] {ν : Measure X} {K : Set X} {d d' : ℝ → X → ℝ} {k M : ℝ} (hk : 0 ≤ k) (e : ∀ s x, d' s x = k * d s x)
    (h : Tendsto (fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends M (2 ^ j), ∫⁻ z in K, ENNReal.ofReal (d s z) ∂ν) atTop (𝓝 0)) :
    Tendsto (fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in ends M (2 ^ j), ∫⁻ z in K, ENNReal.ofReal (d' s z) ∂ν) atTop (𝓝 0) := by
  have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal k) h (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h1
  refine h1.congr fun j => ?_
  simp only [e, ENNReal.ofReal_mul hk]
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ring

variable {U : Window} {h : Fld U} {c γ : ℝ}

theorem areaDens_shift (s : ℝ) (z : ℂ) : areaDens γ (shift h c) s z = Real.exp (γ * c) * areaDens γ h s z := by
  by_cases hz : Metric.closedBall z (Real.exp (-s)) ⊆ points U
  · have b := S03A1A.isMoll_bulkBump
    obtain ⟨h1, h2, h3⟩ := atScale_facts b.smooth (fun z hz => moll_ne b hz) z s
    have e1 : areaDens γ (shift h c) s z = _ := ite_eq_left hz
    have e2 : areaDens γ h s z = _ := ite_eq_left hz
    rw [e1, e2, shift_eval, asTest_co h1 h2 (h3.trans hz), mass_atScale b.mass, mul_one, mul_add γ, Real.exp_add (γ * _)]; ring
  · have e1 : areaDens γ (shift h c) s z = _ := ite_eq_right hz
    have e2 : areaDens γ h s z = _ := ite_eq_right hz
    rw [e1, e2, mul_zero]

theorem edgeDens_shift (s x : ℝ) : edgeDens γ (shift h c) s x = Real.exp (γ / 2 * c) * edgeDens γ h s x := by
  by_cases hz : Metric.closedBall ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I) (Real.exp (-s) / 3) ⊆ points U
  · have he := Real.exp_pos (-s)
    obtain ⟨h1, h2, -⟩ := atScale_facts S10.edgeBump_smooth (fun z hz => (edgeBump_ne hz).2.le) x s
    have h3 : tsupport (atScale edgeBump x s) ⊆ Metric.closedBall ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I) (Real.exp (-s) / 3) := fun w hw => by
      have q : tsupport edgeBump ⊆ Metric.closedBall (Complex.I / 2) (1 / 4) := closure_minimal (fun z hz => by
        rw [mem_closedBall_iff_norm]
        exact (not_le.1 fun q => hz (S10.edgeBump_zero q)).le) Metric.isClosed_closedBall
      have h4 := q (tsupport_atScale edgeBump x s hw)
      rw [mem_closedBall_iff_norm] at h4 ⊢
      have h5 : w - ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I) = Real.exp (-s) • (Real.exp s • (w - x) - Complex.I / 2) := by
        rw [smul_sub, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, Complex.real_smul]; push_cast; ring
      rw [h5, norm_smul, Real.norm_of_nonneg he.le]
      nlinarith
    have e1 : edgeDens γ (shift h c) s x = _ := ite_eq_left hz
    have e2 : edgeDens γ h s x = _ := ite_eq_left hz
    rw [e1, e2, shift_eval, asTest_co h1 h2 (h3.trans hz), mass_atScale isEdgeMoll_edgeBump.mass, mul_one, mul_add (γ / 2), Real.exp_add (γ / 2 * _)]; ring
  · have e1 : edgeDens γ (shift h c) s x = _ := ite_eq_right hz
    have e2 : edgeDens γ h s x = _ := ite_eq_right hz
    rw [e1, e2, mul_zero]

theorem areaSeq_shift (j : ℕ) : areaSeq γ (shift h c) j = ENNReal.ofReal (Real.exp (γ * c)) • areaSeq γ h j := by
  unfold areaSeq areaApp
  rw [← withDensity_scale _ (Real.exp_pos _).le]
  congr 1; funext z
  simp only [areaDens_shift, intervalIntegral.integral_const_mul]
  congr 1; ring

theorem edgeSeq_shift (j : ℕ) : edgeSeq γ (shift h c) j = ENNReal.ofReal (Real.exp (γ / 2 * c)) • edgeSeq γ h j := by
  unfold edgeSeq edgeApp
  rw [← withDensity_scale _ (Real.exp_pos _).le]
  congr 1; funext z
  simp only [edgeDens_shift, intervalIntegral.integral_const_mul]
  congr 1; ring

theorem circle_shift {z : ℂ} {r v : ℝ} (hr : 0 < r) (hz : Metric.closedBall z r ⊆ points U)
    (H : Tendsto (fun n => h (circleTest (U := U) z r n)) atTop (𝓝 v)) :
    Tendsto (fun n => shift h c (circleTest (U := U) z r n)) atTop (𝓝 (v + c)) := by
  refine (H.add_const c).congr' ?_
  filter_upwards [Lib.N76_1Fin.eventually_ball hr hz] with n hn
  have ht : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have e : ∫ w, circleTest (U := U) z r n w = 1 := by
    simp only [Lib.N76_1Fin.circleTest_apply hr hn]
    exact Lib.N76_1Fin.integral_circleKernel ht z r
  rw [shift_eval, e, mul_one]

/-- **The area event with another constant.** -/
theorem shift_area (H : AreaEvent γ h) (c : ℝ) : AreaEvent γ (shift h c) := by
  have hk : (0 : ℝ) ≤ Real.exp (γ * c) := (Real.exp_pos _).le
  have key : QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ (shift h c)) (ENNReal.ofReal (Real.exp (γ * c)) • qArea γ h) :=
    vague_smul areaSeq_shift H.lim.1 H.lim.2.1 H.lim.2.2
  have h1 := qArea_eq key
  have hq : qArea γ (shift h c) = ENNReal.ofReal (Real.exp (γ * c)) • qArea γ h := by
    refine Lib.N76_1.vague_unique (isOpen_points U) (m := fun _ => ENNReal.ofReal (Real.exp (γ * c)) • qArea γ h) ?_ ?_
    · refine ⟨h1.1, fun K hK hKc => h1.2.1 K hKc hK, fun f hf hfc hfO => ?_⟩
      rw [tendsto_nhds_unique (h1.2.2 f hf hfc hfO) (key.2.2 f hf hfc hfO)]; exact tendsto_const_nhds
    · exact ⟨key.1, fun K hK hKc => key.2.1 K hKc hK, fun f _ _ _ => tendsto_const_nhds⟩
  have hc : ∀ k : ℕ, ∀ᵐ z : ℂ, Metric.closedBall z ((2 : ℝ) ^ k)⁻¹ ⊆ points U →
      Tendsto (fun n => shift h c (circleTest (U := U) z ((2 : ℝ) ^ k)⁻¹ n)) atTop (𝓝 (quantumCircle h z ((2 : ℝ) ^ k)⁻¹ + c)) := fun k => by
    filter_upwards [H.circle k] with z hz hzU using circle_shift (by positivity) hzU (hz hzU)
  have hqc : ∀ k : ℕ, ∀ᵐ z : ℂ, Metric.closedBall z ((2 : ℝ) ^ k)⁻¹ ⊆ points U →
      quantumCircle (shift h c) z ((2 : ℝ) ^ k)⁻¹ = quantumCircle h z ((2 : ℝ) ^ k)⁻¹ + c := fun k => by
    filter_upwards [hc k] with z hz hzU using quantum_eq (by positivity) hzU (hz hzU)
  refine ⟨h1, fun M K hK hKU => bands_smul hk areaDens_shift (H.bands M K hK hKU), fun k => ?_, ?_⟩
  · filter_upwards [hc k, hqc k] with z h2 h3 hzU
    rw [h3 hzU]; exact h2 hzU
  · have e : ∀ k : ℕ, localArea γ (shift h c) ((2 : ℝ) ^ k)⁻¹ = ENNReal.ofReal (Real.exp (γ * c)) • localArea γ h ((2 : ℝ) ^ k)⁻¹ := fun k => by
      unfold localArea weight
      rw [← withDensity_scale _ hk]
      have hm : MeasurableSet {z : ℂ | Metric.closedBall z ((2 : ℝ) ^ k)⁻¹ ⊆ points U} :=
        (measurable_id.prodMk measurable_const) (Lib.N76_1ReadBasics.measurableSet_ball_inside U.isOpen)
      refine withDensity_congr_ae ((ae_restrict_iff' hm).2 ?_)
      filter_upwards [hqc k] with z hz hzU
      rw [hz hzU, mul_add γ, Real.exp_add]; congr 1; ring
    obtain ⟨a1, a2, a3, a4⟩ := H.dyadic
    obtain ⟨b1, b2, b3⟩ := vague_smul e a1 (fun K hK hKO => a2 K hKO hK) a4
    rw [hq]
    refine ⟨b1, fun K hK hKO => b2 K hKO hK, fun K hK hKO => ?_, b3⟩
    filter_upwards [a3 K hK hKO] with k h4
    rw [e k, Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h4

/-- **The length event with another constant.** -/
theorem shift_edge {J : Set ℝ} (H : EdgeEvent γ J h) (c : ℝ) : EdgeEvent γ J (shift h c) :=
  ⟨edgeLen_eq (ν := ENNReal.ofReal (Real.exp (γ / 2 * c)) • edgeLen γ J h) (vague_smul edgeSeq_shift H.lim.1 H.lim.2.1 H.lim.2.2),
    fun M K hK hKJ => bands_smul (Real.exp_pos _).le edgeDens_shift (H.bands M K hK hKJ)⟩

end MoT.S03A1B
