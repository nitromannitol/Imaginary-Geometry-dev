import IGBlueprint.Lib.RadTransfer
import IGBlueprint.Lib.LbFin
import IGBlueprint.Lib.BesselDom
import IGBlueprint.Lib.N20_1G
import IGBlueprint.Lib.N20_0Kernel
import IGBlueprint.Lib.N20_0UnboundedStop
import IGBlueprint.Lib.N23_1CutGeometry
import IGBlueprint.Lib.N23_1DyadicFrontier
import IGBlueprint.Lib.N28_1TipCode
import IGBlueprint.Lib.N28_1_BankMirror

/-! Node 28.2, access: the probabilistic half. A radial ray started with its
force at the tip hits the circle at arbitrarily small times when the weight
is below the avoidance value, and hence so does the inward ray at a record
stop at which the force sits at the tip. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric InteractingSLE
  InteractingSLE.Bessel
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.LbHit IGBlueprint.Lib.LbFin
  IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw

theorem isFilteredBrownianReal_negate {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (h : IsFilteredBrownianReal 𝓕 B P) :
    IsFilteredBrownianReal 𝓕 (-B) P := by
  refine ⟨h.1.neg, fun t => (h.2.1 t).neg, fun s t hst => ?_⟩
  refine indep_of_indep_of_le_left (h.2.2 s t hst) ?_
  have : (fun ω => (-B) t ω - (-B) s ω) = (fun x : ℝ => -x) ∘ fun ω => B t ω - B s ω := by
    funext ω; simp only [Pi.neg_apply, Function.comp_apply]; ring
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_neg.comap_le

theorem cot_half_le {y : ℝ} (hy : 0 < y) (hy2 : y ≤ 2 * π) : Real.cot (y / 2) ≤ 2 / y := by
  have hu : 0 < y / 2 := by linarith
  have h2 : 2 / y = 1 / (y / 2) := by field_simp
  rw [h2, Real.cot_eq_cos_div_sin]
  rcases lt_or_ge (y / 2) (π / 2) with h | h
  · have ht := Real.le_tan hu.le h
    have hc : 0 < Real.cos (y / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩
    have hs : 0 < Real.sin (y / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hu (by linarith [Real.pi_pos])
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
    rw [div_le_div_iff₀ hs hu]
    linarith
  · have hc : Real.cos (y / 2) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [Real.pi_pos])
    have hs : 0 ≤ Real.sin (y / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hu.le (by linarith)
    exact (div_nonpos_of_nonpos_of_nonneg hc hs).trans (by positivity)

/-- The radial gap started at the tip returns to it at arbitrarily small
positive times. -/
theorem ae_early_gap {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hav : ρ < avoid q)
    (hx : x = 0 ∨ x = 2 * π) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, ∀ δ : ℝ, 0 < δ →
      ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ) < δ ∧ r.oneGap t = x := by
  have hx' : x ∈ Icc 0 (2 * π) := by
    rcases hx with h | h <;> rw [h] <;> constructor <;> linarith [Real.pi_pos]
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  haveI := hP
  unfold OneRadial
  refine RadTransfer.ae_radial_of_ae hq hρ hx' hB hP0 ?_
  have H := lbHyp (q := q) (μ := μ) hB RadTransfer.measurable_canonBM0
    RadTransfer.continuous_canonBM0 RadTransfer.canonBM0_zero hρ hx'
  obtain ⟨σ, hσx⟩ : ∃ σ : ℝ, (σ = 1 ∧ x = 0) ∨ (σ = -1 ∧ x = 2 * π) := by
    rcases hx with h | h
    exacts [⟨1, Or.inl ⟨rfl, h⟩⟩, ⟨-1, Or.inr ⟨rfl, h⟩⟩]
  obtain ⟨W, hW, hWc, hWm, hWσ⟩ : ∃ W : ℝ≥0 → QuantumZipper.RS.CPath → ℝ,
      IsFilteredBrownianReal
        (usualAugmentation (Bessel.natFilt RadTransfer.measurable_canonBM0) P) W P ∧
      (∀ f, Continuous (W · f)) ∧ (∀ t, Measurable (W t)) ∧
      ∀ t f, W t f = σ * RadTransfer.canonBM0 t f := by
    rcases hσx with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨_, H.hB, H.hBc, RadTransfer.measurable_canonBM0, fun t f => by rw [h, one_mul]⟩
    · refine ⟨-RadTransfer.canonBM0, isFilteredBrownianReal_negate H.hB,
        fun f => (H.hBc f).neg, fun t => (RadTransfer.measurable_canonBM0 t).neg,
        fun t f => by rw [h]; simp⟩
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hss : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq.le
  set c : ℝ := (ρ + 2) / q with hcdef
  have hc : 0 < c := div_pos (by linarith) hq
  have hc2 : c < 1 / 2 := by
    rw [hcdef, div_lt_iff₀ hq]
    unfold avoid at hav
    linarith
  set a : ℝ := 2 * (Real.sqrt q * |μ|) with hadef
  have ha : 0 ≤ a := by positivity
  have hzero := BesselDom.ae_zero_early_girsanov hW hWc hWm a hc hc2
  have hae : ∀ᵐ f ∂P, f ∈ Gd q ρ μ x RadTransfer.canonBM0 P := by
    rw [ae_iff]
    exact measure_compl_Gd (q := q) (μ := μ) hB RadTransfer.measurable_canonBM0
      RadTransfer.continuous_canonBM0 hρ hx'
  filter_upwards [hae, hzero] with f hf hz
  intro δ hδ
  have hgap : (radProc q ρ μ w x RadTransfer.canonBM0 f).oneGap =
      fun t => Xg q ρ μ x RadTransfer.canonBM0 P t f := by
    funext t
    rw [radProc_of_mem hf, oneGap_build, Xg_of_mem hf]
  obtain ⟨hpath, hearly⟩ := hz
  obtain ⟨t, ht0, htδ, hXt⟩ := hearly (min δ (1 / 2)) (lt_min hδ (by norm_num))
  refine ⟨t, ht0, htδ.trans_le (min_le_left _ _), ?_⟩
  rw [hgap]
  set X : ℝ≥0 → ℝ := fun t => Xg q ρ μ x RadTransfer.canonBM0 P t f with hXdef
  set G : ℝ≥0 → ℝ := fun t => σ * (X t - x) / Real.sqrt q with hGdef
  set F : ℝ → ℝ := fun u =>
    σ * ((ρ + 2) / 2 * Real.cot (X u.toNNReal / 2) - q * μ) / Real.sqrt q
      + BesselDom.prof a u.toNNReal with hFdef
  have hXc : Continuous X := H.hXc f
  have hGc : Continuous G := by
    rw [hGdef]
    exact (continuous_const.mul (hXc.sub continuous_const)).div_const _
  have hprof : Continuous fun u : ℝ => BesselDom.prof a u.toNNReal :=
    (BesselDom.continuous_prof a).comp continuous_real_toNNReal
  have hcot : ∀ T : ℝ, 0 ≤ T →
      IntervalIntegrable (fun u => Real.cot (X u.toNNReal / 2)) volume 0 T :=
    fun T hT => H.intervalIntegrable_cot hf T hT
  have hdr : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable
      (fun u => σ * ((ρ + 2) / 2 * Real.cot (X u.toNNReal / 2) - q * μ) / Real.sqrt q)
      volume 0 T := fun T hT =>
    ((((hcot T hT).const_mul _).sub intervalIntegrable_const).const_mul σ).div_const _
  have hFi : IntervalIntegrable F volume 0 (t : ℝ) :=
    (hdr t t.2).add (hprof.intervalIntegrable _ _)
  have hXI : ∀ s, X s ∈ Icc 0 (2 * π) := fun s => H.hXI f s
  have hG0 : ∀ s, 0 ≤ G s := by
    intro s
    apply div_nonneg _ hs.le
    rcases hσx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; linarith [(hXI s).1]
    · rw [h1, h2]; linarith [(hXI s).2]
  have hcX : ∀ s, 0 < G s → σ * ((ρ + 2) / 2 * Real.cot (X s / 2)) / Real.sqrt q ≤ c / G s := by
    intro s hGs
    set y : ℝ := σ * (X s - x) with hy
    have hy0 : 0 < y := by
      have := mul_pos hGs hs
      simpa only [hGdef, div_mul_cancel₀ _ hs.ne'] using this
    have hy2 : y ≤ 2 * π := by
      rcases hσx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hy, h1, h2]; linarith [(hXI s).2]
      · rw [hy, h1, h2]; linarith [(hXI s).1]
    have hcoty : σ * Real.cot (X s / 2) = Real.cot (y / 2) := by
      rcases hσx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hy, h1, h2]; simp
      · have : y / 2 = π - X s / 2 := by rw [hy, h1, h2]; ring
        rw [this, h1, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub,
          Real.sin_pi_sub]
        ring
    have h := mul_le_mul_of_nonneg_left (cot_half_le hy0 hy2)
      (show 0 ≤ (ρ + 2) / 2 / Real.sqrt q by
        exact div_nonneg (by linarith) hs.le)
    have e1 : σ * ((ρ + 2) / 2 * Real.cot (X s / 2)) / Real.sqrt q
        = (ρ + 2) / 2 / Real.sqrt q * Real.cot (y / 2) := by
      rw [← hcoty]; ring
    have e2 : c / G s = (ρ + 2) / 2 / Real.sqrt q * (2 / y) := by
      have hGs' : G s = y / Real.sqrt q := rfl
      have hcs : c = (ρ + 2) / (Real.sqrt q * Real.sqrt q) := by rw [hss]
      rw [hGs', hcs]
      have hy0' : y ≠ 0 := hy0.ne'
      have hs' : Real.sqrt q ≠ 0 := hs.ne'
      field_simp
    rw [e1, e2]
    exact h
  have heq : ∀ s : ℝ≥0, s ≤ t → G s =
      0 + (-InteractingSLE.Girsanov.girsanovProcess W (BesselDom.theta a) s f) + ∫ u in (0 : ℝ)..s, F u := by
    intro s _
    have h := H.heq f hf s
    have hI : ∫ u in (0 : ℝ)..s, F u
        = (∫ u in (0 : ℝ)..s,
              σ * ((ρ + 2) / 2 * Real.cot (X u.toNNReal / 2) - q * μ) / Real.sqrt q)
          + ∫ u in (0 : ℝ)..s, BesselDom.prof a u.toNNReal :=
      intervalIntegral.integral_add (hdr s s.2) (hprof.intervalIntegrable _ _)
    have hD : ∫ u in (0 : ℝ)..s,
          σ * ((ρ + 2) / 2 * Real.cot (X u.toNNReal / 2) - q * μ) / Real.sqrt q
        = σ * (∫ u in (0 : ℝ)..s, ((ρ + 2) / 2 * Real.cot (X u.toNNReal / 2) - q * μ))
          / Real.sqrt q := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
    have hXs : X s - x = -Real.sqrt q * RadTransfer.canonBM0 s f
        + ∫ u in (0 : ℝ)..s, ((ρ + 2) / 2 * Real.cot (X u.toNNReal / 2) - q * μ) := by
      change X s = _ at h
      rw [h]; ring
    rw [BesselDom.girsanovProcess_theta, hI, hD, hWσ]
    simp only [hGdef]
    rw [hXs]
    field_simp
    ring
  have ht12 : (t : ℝ) ≤ 1 / 2 := htδ.le.trans (min_le_right _ _)
  have hGt : G t = 0 := by
    refine BesselDom.eq_zero_of_local hc.le hpath (hGc.comp continuous_real_toNNReal).continuousOn hFi ?_ heq
      (fun s _ => hG0 s) le_rfl hXt
    exact Eventually.of_forall fun s hsI hGs => by
      have hsNN : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hsI.1
      have hθ : BesselDom.prof a s.toNNReal ≤ -(a / 2) :=
        BesselDom.prof_le_half ha (by rw [hsNN]; exact hsI.2.trans ht12)
      have hμ : -(σ * (q * μ)) / Real.sqrt q ≤ a / 2 := by
        rw [div_le_iff₀ hs, hadef]
        have h1 : -(σ * μ) ≤ |μ| := by
          rcases hσx with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1, one_mul]; exact neg_le_abs μ
          · rw [h1]; simpa using le_abs_self μ
        have h2 := mul_le_mul_of_nonneg_left h1 hq.le
        nlinarith [hss]
      have h := hcX s.toNNReal hGs
      have e : F s = σ * ((ρ + 2) / 2 * Real.cot (X s.toNNReal / 2)) / Real.sqrt q
          + -(σ * (q * μ)) / Real.sqrt q + BesselDom.prof a s.toNNReal := by
        simp only [hFdef]; ring
      rw [e]
      linarith
  have : σ * (X t - x) = 0 := by
    have h := congrArg (· * Real.sqrt q) hGt
    simpa only [hGdef, div_mul_cancel₀ _ hs.ne', zero_mul] using h
  have hσ0 : σ ≠ 0 := by
    rcases hσx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> norm_num
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hσ0)

end IGBlueprint.Lib.N28_2
