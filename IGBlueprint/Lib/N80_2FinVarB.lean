import IGBlueprint.Lib.N80_2FinVarA

/-!
# Node 80.2: `pieceVar`, part 2: the profile near the circle, the correcting vector

The proofs are those of the other group (`80.2/P26_pieceVar.lean`), with their names; what the four files repeat stands once, in `N80_2FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root802

open QuantumZipper LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
  IGBlueprint.Lib.N76_1CircleRead IGBlueprint.Lib.N76_1CircleIndex IGBlueprint.Lib.N76_1ZeroWidth
  IGBlueprint.Lib.N76_1CoupledProbe IGBlueprint.Lib.N76_1CirclePatch IGBlueprint.Lib.N76_1PushedTest
  IGBlueprint.Lib.N76_1TargetSmooth IGBlueprint.Lib.N76_1SourceMixture IGBlueprint.Lib.N76_1TargetDensity
  IGBlueprint.Lib.N76_1BumpScale IGBlueprint.Lib.N76_1Fin

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology

/-- A smooth function that vanishes below `1` and is the identity above `2`. -/
def pvChi (t : ℝ) : ℝ := t * Real.smoothTransition (t - 1)

theorem pvChi_low {t : ℝ} (h : t ≤ 1) : pvChi t = 0 := by
  rw [pvChi, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem pvChi_high {t : ℝ} (h : 2 ≤ t) : pvChi t = t := by
  rw [pvChi, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem pvChi_smooth {n : ℕ∞} : ContDiff ℝ n pvChi := by
  unfold pvChi
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

/-- The derivative of the cutoff is bounded. -/
theorem pvChi_deriv_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ t, |deriv pvChi t| ≤ C := by
  have hc : Continuous (deriv pvChi) := (pvChi_smooth (n := 1)).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0:ℝ)) (b := 3)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1, le_max_right _ _, fun t => ?_⟩
  rcases lt_or_ge t 0 with h0 | h0
  · have hloc : pvChi =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds (show t < 1 by linarith)] with x hx
      exact pvChi_low hx.le
    rw [hloc.deriv_eq, deriv_const, abs_zero]
    exact zero_le_one.trans (le_max_right _ _)
  rcases le_or_gt t 3 with h3 | h3
  · have := hC t ⟨h0, h3⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have hloc : pvChi =ᶠ[𝓝 t] fun x => x := by
      filter_upwards [lt_mem_nhds (show (2:ℝ) < t by linarith)] with x hx
      exact pvChi_high hx.le
    rw [hloc.deriv_eq, deriv_id'', abs_one]
    exact le_max_right _ _

/-- The cutoff at scale `ε`. -/
def pvChiE (ε t : ℝ) : ℝ := ε * pvChi (t / ε)

theorem pvChiE_low {ε t : ℝ} (hε : 0 < ε) (h : t ≤ ε) : pvChiE ε t = 0 := by
  rw [pvChiE, pvChi_low ((div_le_one hε).2 h), mul_zero]

theorem pvChiE_high {ε t : ℝ} (hε : 0 < ε) (h : 2 * ε ≤ t) : pvChiE ε t = t := by
  rw [pvChiE, pvChi_high ((le_div_iff₀ hε).2 h), mul_comm, div_mul_cancel₀ _ hε.ne']

theorem pvChiE_smooth {n : ℕ∞} (ε : ℝ) : ContDiff ℝ n (pvChiE ε) := by
  unfold pvChiE
  exact contDiff_const.mul (pvChi_smooth.comp (contDiff_id.div_const ε))

theorem pvChiE_hasDeriv {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (pvChiE ε) (deriv pvChi (t / ε)) t := by
  have hd : HasDerivAt pvChi (deriv pvChi (t / ε)) (t / ε) :=
    ((pvChi_smooth (n := 1)).differentiable (by simp) _).hasDerivAt
  have h := (hd.comp t ((hasDerivAt_id t).div_const ε)).const_mul ε
  have hε' := hε.ne'
  have e : ε * (deriv pvChi (t / ε) * (1 / ε)) = deriv pvChi (t / ε) := by field_simp
  rw [e] at h
  exact h

/-- A smooth cutoff of the unit interval: `0` near `0`, `1` near `1`, the identity in between. -/
def pvPsi (ε t : ℝ) : ℝ := 1 - pvChiE ε (1 - pvChiE ε t)

theorem pvPsi_low {ε t : ℝ} (hε : 0 < ε) (h4 : 4 * ε ≤ 1) (h : t ≤ ε) : pvPsi ε t = 0 := by
  rw [pvPsi, pvChiE_low hε h, sub_zero, pvChiE_high hε (by linarith), sub_self]

theorem pvPsi_high {ε t : ℝ} (hε : 0 < ε) (h4 : 4 * ε ≤ 1) (h : 1 - ε ≤ t) : pvPsi ε t = 1 := by
  rw [pvPsi, pvChiE_high (t := t) hε (by linarith), pvChiE_low (t := 1 - t) hε (by linarith),
    sub_zero]

theorem pvPsi_mid {ε t : ℝ} (hε : 0 < ε) (h1 : 2 * ε ≤ t) (h2 : t ≤ 1 - 2 * ε) : pvPsi ε t = t := by
  rw [pvPsi, pvChiE_high hε h1, pvChiE_high hε (by linarith)]; ring

theorem pvPsi_smooth {n : ℕ∞} (ε : ℝ) : ContDiff ℝ n (pvPsi ε) := by
  unfold pvPsi
  exact contDiff_const.sub ((pvChiE_smooth ε).comp (contDiff_const.sub (pvChiE_smooth ε)))

theorem pvPsi_hasDeriv {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (pvPsi ε) (deriv pvChi ((1 - pvChiE ε t) / ε) * deriv pvChi (t / ε)) t := by
  have h1 := pvChiE_hasDeriv hε t
  have h2 := pvChiE_hasDeriv hε (1 - pvChiE ε t)
  have h := (h2.comp t (h1.const_sub 1)).const_sub 1
  rw [show deriv pvChi ((1 - pvChiE ε t) / ε) * deriv pvChi (t / ε) =
    -(deriv pvChi ((1 - pvChiE ε t) / ε) * -deriv pvChi (t / ε)) by ring]
  exact h

theorem pvPsi_deriv_bound {ε C : ℝ} (hε : 0 < ε) (hC : ∀ t, |deriv pvChi t| ≤ C) (t : ℝ) :
    |deriv (pvPsi ε) t| ≤ C * C := by
  rw [(pvPsi_hasDeriv hε t).deriv, abs_mul]
  exact mul_le_mul (hC _) (hC _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0))

theorem pvPsi_deriv_one {ε t : ℝ} (hε : 0 < ε) (h1 : 2 * ε < t) (h2 : t < 1 - 2 * ε) :
    deriv (pvPsi ε) t = 1 := by
  have hloc : pvPsi ε =ᶠ[𝓝 t] fun x => x := by
    filter_upwards [lt_mem_nhds h1, gt_mem_nhds h2] with x hx1 hx2
    exact pvPsi_mid hε hx1.le hx2.le
  rw [hloc.deriv_eq, deriv_id'']

/-- The scales of the cutoffs. -/
def pvEps (n : ℕ) : ℝ := ((n:ℝ) + 4)⁻¹

theorem pvEps_pos (n : ℕ) : 0 < pvEps n := by unfold pvEps; positivity

theorem pvEps_four (n : ℕ) : 4 * pvEps n ≤ 1 := by
  unfold pvEps
  have h : (4:ℝ) ≤ (n:ℝ) + 4 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  exact h

theorem pvEps_tendsto : Tendsto pvEps atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

theorem pvPsi_deriv_ev {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ n in atTop, deriv (pvPsi (pvEps n)) t = 1 := by
  have hm : 0 < min t (1 - t) / 3 := by
    have := ht.1; have := ht.2
    exact div_pos (lt_min ht.1 (by linarith)) (by norm_num)
  filter_upwards [pvEps_tendsto.eventually (gt_mem_nhds hm)] with n hn
  have h1 := min_le_left t (1 - t)
  have h2 := min_le_right t (1 - t)
  have hp := pvEps_pos n
  exact pvPsi_deriv_one hp (by linarith) (by linarith)

/-- The truncated logarithm normalized to equal `1` inside the circle of radius `a`. -/
def pvP (a : ℝ) (z : ℂ) : ℝ := (Real.log a)⁻¹ * QuantumZipper.K3.truncLog 0 a z

theorem pvP_cont {a : ℝ} (ha : 0 < a) : Continuous (pvP a) := by
  unfold pvP QuantumZipper.K3.truncLog
  refine continuous_const.mul (Continuous.log (continuous_const.max (by fun_prop)) fun z => ?_)
  exact (ha.trans_le (le_max_left _ _)).ne'

theorem pvP_in {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ a) : pvP a z = 1 := by
  have hl : Real.log a ≠ 0 := (Real.log_neg ha.1 ha.2).ne
  rw [pvP, QuantumZipper.K3.truncLog, sub_zero, max_eq_left hz, inv_mul_cancel₀ hl]

theorem pvP_out {a : ℝ} {z : ℂ} (hz : a ≤ ‖z‖) : pvP a z = (Real.log a)⁻¹ * Real.log ‖z‖ := by
  rw [pvP, QuantumZipper.K3.truncLog, sub_zero, max_eq_right hz]

theorem pvP_one {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) {z : ℂ} (hz : ‖z‖ = 1) : pvP a z = 0 := by
  rw [pvP_out (by rw [hz]; exact ha.2.le), hz, Real.log_one, mul_zero]

theorem pvP_mem {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) {z : ℂ} (h1 : a < ‖z‖) (h2 : ‖z‖ < 1) :
    pvP a z ∈ Ioo (0:ℝ) 1 := by
  have hla : Real.log a < 0 := Real.log_neg ha.1 ha.2
  have hz0 : 0 < ‖z‖ := ha.1.trans h1
  have hl1 : Real.log a < Real.log ‖z‖ := Real.log_lt_log ha.1 h1
  have hl2 : Real.log ‖z‖ < 0 := Real.log_neg hz0 h2
  rw [pvP_out h1.le, inv_mul_eq_div]
  exact ⟨div_pos_of_neg_of_neg hl2 hla, (div_lt_one_of_neg hla).2 hl1⟩

/-- The cutoff of the normalized logarithm is smooth on the whole plane. -/
theorem pvP_smooth {a ε : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hε : 0 < ε) (h4 : 4 * ε ≤ 1) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => pvPsi ε (pvP a z)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 1 - ε < pvP a x
  · have hev : (fun z => pvPsi ε (pvP a z)) =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
      filter_upwards [((pvP_cont ha.1).tendsto x).eventually (lt_mem_nhds hx)] with z hz
      exact pvPsi_high hε h4 hz.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hxa : a < ‖x‖ := by
      by_contra h
      rw [pvP_in ha (not_lt.1 h)] at hx
      linarith
    have hx0 : x ≠ 0 := by
      intro e
      rw [e, norm_zero] at hxa
      linarith [ha.1]
    have hev : pvP a =ᶠ[𝓝 x] fun z => (Real.log a)⁻¹ * Real.log ‖z‖ := by
      filter_upwards [(continuous_norm.tendsto x).eventually (lt_mem_nhds hxa)] with z hz
      exact pvP_out hz.le
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℂ => Real.log ‖z‖) x :=
      (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hx0)).comp x (contDiffAt_norm ℝ hx0)
    have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pvP a) x :=
      (contDiffAt_const.mul h1).congr_of_eventuallyEq hev
    exact (pvPsi_smooth (n := ⊤) ε).contDiffAt.comp x h2

/-- The cutoff difference between the normalized logarithm and `ω`, extended by zero. -/
def pvF (U : Set ℂ) (a L ε : ℝ) (ω : ℂ → ℝ) (z : ℂ) : ℝ :=
  if z ∈ U then L * (pvPsi ε (pvP a z) - pvPsi ε (ω z)) else 0

/-- The cutoff differences are test functions. -/
theorem pvF_mem {U : Set ℂ} (hUo : IsOpen U) (hUD : ∀ z ∈ U, ‖z‖ < 1) {a : ℝ}
    (ha : a ∈ Ioo (0:ℝ) 1) (hA : ∀ z : ℂ, ‖z‖ < 1 → z ∉ U → ‖z‖ < a) {ω : ℂ → ℝ}
    (hωs : ∀ z ∈ U, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω z)
    (hout : ∀ x : ℂ, ‖x‖ = 1 → ∀ δ > 0, ∀ᶠ z in 𝓝 x, z ∈ U → ω z < δ)
    (hin : ∀ x : ℂ, ‖x‖ < 1 → x ∉ U → ∀ δ > 0, ∀ᶠ z in 𝓝 x, z ∈ U → 1 - δ < ω z)
    (L : ℝ) {ε : ℝ} (hε : 0 < ε) (h4 : 4 * ε ≤ 1) :
    pvF U a L ε ω ∈ QuantumZipper.zeroSpace U := by
  have hvan : ∀ x, x ∉ U → pvF U a L ε ω =ᶠ[𝓝 x] 0 := by
    intro x hx
    have key : ∀ᶠ z in 𝓝 x, z ∈ U → pvPsi ε (pvP a z) = pvPsi ε (ω z) := by
      rcases lt_trichotomy ‖x‖ 1 with h | h | h
      · have hxa := hA x h hx
        filter_upwards [(continuous_norm.tendsto x).eventually (gt_mem_nhds hxa),
          hin x h hx ε hε] with z hz hzω hzU
        rw [pvPsi_high hε h4 (by rw [pvP_in ha hz.le]; linarith), pvPsi_high hε h4 (hzω hzU).le]
      · have hp0 : pvP a x < ε := by rw [pvP_one ha h]; exact hε
        filter_upwards [((pvP_cont ha.1).tendsto x).eventually (gt_mem_nhds hp0),
          hout x h ε hε] with z hz hzω hzU
        rw [pvPsi_low hε h4 hz.le, pvPsi_low hε h4 (hzω hzU).le]
      · filter_upwards [(continuous_norm.tendsto x).eventually (lt_mem_nhds h)] with z hz hzU
        exact absurd (hUD z hzU) (not_lt.2 hz.le)
    filter_upwards [key] with z hz
    show pvF U a L ε ω z = 0
    unfold pvF
    split_ifs with hzU
    · rw [hz hzU, sub_self, mul_zero]
    · rfl
  have hts : tsupport (pvF U a L ε ω) ⊆ U := by
    intro x hx
    by_contra hxU
    exact (notMem_tsupport_iff_eventuallyEq.2 (hvan x hxU)) hx
  refine ⟨?_, ?_, hts⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · have hev : pvF U a L ε ω =ᶠ[𝓝 x] fun z => L * (pvPsi ε (pvP a z) - pvPsi ε (ω z)) := by
        filter_upwards [hUo.mem_nhds hx] with z hz
        simp only [pvF, if_pos hz]
      have h1 := (pvP_smooth ha hε h4).contDiffAt (x := x)
      have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => pvPsi ε (ω z)) x :=
        (pvPsi_smooth (n := ⊤) ε).contDiffAt.comp x (hωs x hx)
      exact (contDiffAt_const.mul (h1.sub h2)).congr_of_eventuallyEq hev
    · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (hvan x hx)
  · exact IsCompact.of_isClosed_subset (isCompact_closedBall (0:ℂ) 1) (isClosed_tsupport _)
      (fun z hz => mem_closedBall_zero_iff.2 (hUD z (hts hz)).le)

/-- The derivative of a cutoff difference inside `U` and off the circle of radius `a`. -/
theorem pvF_hasFDeriv {U : Set ℂ} (hUo : IsOpen U) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) {ω : ℂ → ℝ}
    (L : ℝ) {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ U) (hza : ‖z‖ ≠ a)
    (hω : DifferentiableAt ℝ ω z) :
    HasFDerivAt (pvF U a L ε ω)
      (L • (deriv (pvPsi ε) (pvP a z) •
          ((Real.log a)⁻¹ • fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z) -
        deriv (pvPsi ε) (ω z) • fderiv ℝ ω z)) z := by
  have hψ : ∀ t, HasDerivAt (pvPsi ε) (deriv (pvPsi ε) t) t := fun t =>
    (pvPsi_hasDeriv hε t).differentiableAt.hasDerivAt
  have hT := (pv_trunc_diff (a := a) ha.1 (c := 0) (z := z) (by rwa [sub_zero])).hasFDerivAt
  have hp : HasFDerivAt (pvP a)
      ((Real.log a)⁻¹ • fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z) z :=
    hT.const_mul _
  have h1 := (hψ (pvP a z)).comp_hasFDerivAt z hp
  have h2 := (hψ (ω z)).comp_hasFDerivAt z hω.hasFDerivAt
  have hev : pvF U a L ε ω =ᶠ[𝓝 z] fun y => L * ((pvPsi ε ∘ pvP a) y - (pvPsi ε ∘ ω) y) := by
    filter_upwards [hUo.mem_nhds hz] with y hy
    simp only [pvF, if_pos hy, Function.comp_apply]
  exact ((h1.sub h2).const_mul L).congr_of_eventuallyEq hev

/-- The truncated logarithm minus a harmonic measure of the hole lies in the closure of the features. -/
theorem pv_close {U : Set ℂ} (hUo : IsOpen U) (hUD : ∀ z ∈ U, ‖z‖ < 1) {a : ℝ}
    (ha : a ∈ Ioo (0:ℝ) 1) (hA : ∀ z : ℂ, ‖z‖ < 1 → z ∉ U → ‖z‖ < a) {ω : ℂ → ℝ}
    (hωs : ∀ z ∈ U, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω z)
    (hω01 : ∀ z ∈ U, ω z ∈ Ioo (0:ℝ) 1)
    (hωE : IntegrableOn (fun z => ‖fderiv ℝ ω z‖ ^ 2) U)
    (hout : ∀ x : ℂ, ‖x‖ = 1 → ∀ δ > 0, ∀ᶠ z in 𝓝 x, z ∈ U → ω z < δ)
    (hin : ∀ x : ℂ, ‖x‖ < 1 → x ∉ U → ∀ δ > 0, ∀ᶠ z in 𝓝 x, z ∈ U → 1 - δ < ω z) :
    -QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog 0 a) -
        Real.log a⁻¹ • QuantumZipper.K3.gradFeat U ω ∈
      QuantumZipper.K3.gradClosure U (QuantumZipper.zeroSpace U) := by
  set L := Real.log a⁻¹ with hLdef
  have hla : Real.log a < 0 := Real.log_neg ha.1 ha.2
  have hL : 0 < L := by rw [hLdef, Real.log_inv]; linarith
  have hLc : L * (Real.log a)⁻¹ = -1 := by
    rw [hLdef, Real.log_inv, neg_mul, mul_inv_cancel₀ hla.ne]
  have hUm : MeasurableSet U := hUo.measurableSet
  have hUb : Bornology.IsBounded U :=
    Metric.isBounded_ball.subset fun z hz => mem_ball_zero_iff.2 (hUD z hz)
  have hTL : LipschitzWith (Real.toNNReal a⁻¹) (QuantumZipper.K3.truncLog 0 a) :=
    QuantumZipper.K3.lipschitzWith_truncLog 0 ha.1
  have hTm := pv_memLp_lip (U := U) hUb hTL
  have hωm := pv_memLp_of hωE
  have hTE : IntegrableOn (fun z => ‖fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z‖ ^ 2) U := by
    have : IsFiniteMeasure (volume.restrict U) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
    refine Integrable.of_bound
      ((measurable_fderiv ℝ (QuantumZipper.K3.truncLog 0 a)).norm.pow_const 2).aestronglyMeasurable
      (((Real.toNNReal a⁻¹ : ℝ≥0) : ℝ) ^ 2) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hTL) 2
  have hωd : ∀ z ∈ U, DifferentiableAt ℝ ω z := fun z hz =>
    (hωs z hz).differentiableAt (by simp)
  have hkd : ∀ z ∈ U, ‖z‖ ≠ a →
      HasFDerivAt (fun y => (-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)
        ((-1 : ℝ) • fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z + (-L) • fderiv ℝ ω z) z :=
    fun z hz hza =>
      ((pv_trunc_diff (a := a) ha.1 (c := 0) (z := z) (by rwa [sub_zero])).hasFDerivAt.const_mul
        (-1)).add ((hωd z hz).hasFDerivAt.const_mul (-L))
  obtain ⟨hkm, hFk⟩ := pv_feat_lin (U := U)
    (k := fun y => (-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y) (-1) (-L) hTm hωm
    (pv_ae_off hUm fun z hz hza => (hkd z hz hza).fderiv)
  have hdd : ∀ n : ℕ, ∀ z ∈ U, ‖z‖ ≠ a →
      fderiv ℝ (fun y => pvF U a L (pvEps n) ω y -
          ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) z =
        (1 - deriv (pvPsi (pvEps n)) (pvP a z)) • fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z +
          (L * (1 - deriv (pvPsi (pvEps n)) (ω z))) • fderiv ℝ ω z := by
    intro n z hz hza
    have hD : HasFDerivAt (fun y => pvF U a L (pvEps n) ω y -
        ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) _ z :=
      (pvF_hasFDeriv hUo ha L (pvEps_pos n) hz hza (hωd z hz)).sub (hkd z hz hza)
    rw [hD.fderiv]
    ext v
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    linear_combination
      (deriv (pvPsi (pvEps n)) (pvP a z) * fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z v) * hLc
  obtain ⟨C, hC1, hC⟩ := pvChi_deriv_bound
  have hK0 : 0 ≤ C * C + 1 := by positivity
  have hψb : ∀ (n : ℕ) (t : ℝ), |1 - deriv (pvPsi (pvEps n)) t| ≤ C * C + 1 := by
    intro n t
    have h := abs_le.1 (pvPsi_deriv_bound (pvEps_pos n) hC t)
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have hB : IntegrableOn (fun z =>
      2 * (C * C + 1) ^ 2 * ‖fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z‖ ^ 2 +
        2 * (L * (C * C + 1)) ^ 2 * ‖fderiv ℝ ω z‖ ^ 2) U :=
    (hTE.const_mul _).add (hωE.const_mul _)
  have hb : ∀ n : ℕ, ∀ᵐ z ∂volume.restrict U,
      ‖fderiv ℝ (fun y => pvF U a L (pvEps n) ω y -
          ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) z‖ ^ 2 ≤
        2 * (C * C + 1) ^ 2 * ‖fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z‖ ^ 2 +
          2 * (L * (C * C + 1)) ^ 2 * ‖fderiv ℝ ω z‖ ^ 2 := by
    intro n
    refine pv_ae_off (a := a) hUm fun z hz (hza : ‖z‖ ≠ a) => ?_
    rw [hdd n z hz hza]
    have h1 := hψb n (pvP a z)
    have h2 := hψb n (ω z)
    have hn : ‖(1 - deriv (pvPsi (pvEps n)) (pvP a z)) •
          fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z +
        (L * (1 - deriv (pvPsi (pvEps n)) (ω z))) • fderiv ℝ ω z‖ ≤
        (C * C + 1) * ‖fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z‖ +
          L * ((C * C + 1) * ‖fderiv ℝ ω z‖) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hL, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) hL.le
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg ((C * C + 1) * ‖fderiv ℝ (QuantumZipper.K3.truncLog 0 a) z‖ -
      L * ((C * C + 1) * ‖fderiv ℝ ω z‖))]
  have hlim : ∀ᵐ z ∂volume.restrict U, Tendsto (fun n : ℕ =>
      fderiv ℝ (fun y => pvF U a L (pvEps n) ω y -
        ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) z) atTop (𝓝 0) := by
    refine pv_ae_off (a := a) hUm fun z hz (hza : ‖z‖ ≠ a) => ?_
    have hω1 := hω01 z hz
    have hev : ∀ᶠ n : ℕ in atTop, fderiv ℝ (fun y => pvF U a L (pvEps n) ω y -
        ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) z = 0 := by
      rcases lt_or_gt_of_ne hza with hlt | hgt
      · filter_upwards [pvPsi_deriv_ev hω1] with n hn
        rw [hdd n z hz hza, hn, pv_trunc_fd0 (a := a) (c := 0) (z := z) (by rwa [sub_zero]),
          sub_self, mul_zero, zero_smul, smul_zero, add_zero]
      · filter_upwards [pvPsi_deriv_ev hω1, pvPsi_deriv_ev (pvP_mem ha hgt (hUD z hz))]
          with n hn hn'
        rw [hdd n z hz hza, hn, hn', sub_self, mul_zero, zero_smul, zero_smul, add_zero]
    exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
  have hdt := pv_feat_tendsto (d := fun n y => pvF U a L (pvEps n) ω y -
    ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) hB hb hlim
  have hfe : ∀ n : ℕ, QuantumZipper.K3.gradFeat U (pvF U a L (pvEps n) ω) =
      QuantumZipper.K3.gradFeat U (fun y => pvF U a L (pvEps n) ω y -
        ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) +
      QuantumZipper.K3.gradFeat U
        (fun y => (-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y) := by
    intro n
    have hdm : MemLp (QuantumZipper.K3.gradVal (fun y => pvF U a L (pvEps n) ω y -
        ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y))) 2
        (QuantumZipper.K3.gradMeasure U) := by
      refine pv_memLp_of (Integrable.mono' hB
        ((measurable_fderiv ℝ _).norm.pow_const 2).aestronglyMeasurable ?_)
      filter_upwards [hb n] with z hz
      rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hae : ∀ᵐ z ∂volume.restrict U, fderiv ℝ (pvF U a L (pvEps n) ω) z =
        (1 : ℝ) • fderiv ℝ (fun y => pvF U a L (pvEps n) ω y -
          ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) z +
        (1 : ℝ) • fderiv ℝ (fun y => (-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y) z :=
      pv_ae_off (a := a) hUm fun z hz (hza : ‖z‖ ≠ a) => by
        have hF := pvF_hasFDeriv hUo ha L (pvEps_pos n) hz hza (hωd z hz)
        have hK := hkd z hz hza
        have hD : HasFDerivAt (fun y => pvF U a L (pvEps n) ω y -
            ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) _ z := hF.sub hK
        rw [hF.fderiv, hD.fderiv, hK.fderiv, one_smul, one_smul, sub_add_cancel]
    have h := (pv_feat_lin (k := pvF U a L (pvEps n) ω) 1 1 hdm hkm hae).2
    rw [h, one_smul, one_smul]
  have hlim2 : Tendsto (fun n : ℕ => QuantumZipper.K3.gradFeat U (pvF U a L (pvEps n) ω)) atTop
      (𝓝 (QuantumZipper.K3.gradFeat U
        (fun y => (-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y))) := by
    have h : Tendsto (fun n : ℕ => QuantumZipper.K3.gradFeat U (fun y => pvF U a L (pvEps n) ω y -
          ((-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) +
        QuantumZipper.K3.gradFeat U
          (fun y => (-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y)) atTop
        (𝓝 (0 + QuantumZipper.K3.gradFeat U
          (fun y => (-1) * QuantumZipper.K3.truncLog 0 a y + (-L) * ω y))) :=
      hdt.add tendsto_const_nhds
    rw [zero_add] at h
    exact h.congr fun n => (hfe n).symm
  have hcl : IsClosed ((QuantumZipper.K3.gradClosure U (QuantumZipper.zeroSpace U) :
      Submodule ℝ (QuantumZipper.K3.GradSpace U)) : Set (QuantumZipper.K3.GradSpace U)) :=
    Submodule.isClosed_topologicalClosure _
  have hmem := hcl.mem_of_tendsto hlim2 (Eventually.of_forall fun n =>
    QuantumZipper.K3.gradFeat_mem_gradClosure
      (pvF_mem hUo hUD ha hA hωs hout hin L (pvEps_pos n) (pvEps_four n)))
  rw [hFk] at hmem
  have e : -QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog 0 a) -
      L • QuantumZipper.K3.gradFeat U ω =
      (-1 : ℝ) • QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog 0 a) +
        (-L) • QuantumZipper.K3.gradFeat U ω := by
    rw [neg_one_smul, neg_smul, sub_eq_add_neg]
  rw [e]
  exact hmem

/-- A conformal map onto a round annulus gives the correcting vector. -/
theorem pv_Qgen {U : Set ℂ} (hUo : IsOpen U) (hUD : ∀ z ∈ U, ‖z‖ < 1) {a : ℝ}
    (ha : a ∈ Ioo (0:ℝ) 1) (hA : ∀ z : ℂ, ‖z‖ < 1 → z ∉ U → ‖z‖ < a) {s : ℝ} (hs : 0 < s)
    {Φ : ℂ → ℂ} (hΦ : QuantumZipper.K3.IsConformalOnto Φ U (AnnularCut.ring s))
    (hin : ∀ x : ℂ, ‖x‖ < 1 → x ∉ U → ∀ r > Real.exp (-s), ∀ᶠ z in 𝓝 x, z ∈ U → ‖Φ z‖ < r)
    (hout : ∀ x : ℂ, ‖x‖ = 1 → ∀ r < 1, ∀ᶠ z in 𝓝 x, z ∈ U → r < ‖Φ z‖) :
    ∃ Q : QuantumZipper.K3.GradSpace U, ‖Q‖ ^ 2 = 1 / s ∧
      (∀ g ∈ QuantumZipper.zeroSpace U, inner ℝ (QuantumZipper.K3.gradFeat U g) Q = 0) ∧
      -QuantumZipper.K3.gradFeat U (QuantumZipper.K3.truncLog 0 a) - Real.log a⁻¹ • Q ∈
        QuantumZipper.K3.gradClosure U (QuantumZipper.zeroSpace U) := by
  have hb0 : 0 < Real.exp (-s) := Real.exp_pos _
  have hb1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hRo : IsOpen (AnnularCut.ring s) := hΦ.isOpen_target
  have hRm : MeasurableSet (AnnularCut.ring s) := hRo.measurableSet
  have hRb : Bornology.IsBounded (AnnularCut.ring s) :=
    (Metric.isBounded_ball (x := (0:ℂ)) (r := 1)).subset fun w hw => mem_ball_zero_iff.2 hw.2
  obtain ⟨G, hG, hΦG, -⟩ : ∃ G : ℂ → ℂ, QuantumZipper.K3.IsConformalOnto G (AnnularCut.ring s) U ∧
      (∀ w ∈ AnnularCut.ring s, Φ (G w) = w) ∧ (∀ z ∈ U, G (Φ z) = z) :=
    ⟨_, QuantumZipper.K3.isConformalOnto_symm hΦ,
      fun w hw => QuantumZipper.CA.univalentOPH_apply_symm_apply hΦ.isOpen hΦ.diffOn hΦ.injOn
        (by rw [hΦ.image_eq]; exact hw),
      fun z hz => QuantumZipper.CA.univalentOPH_symm_apply_apply hΦ.isOpen hΦ.diffOn hΦ.injOn hz⟩
  have hΦR : ∀ z ∈ U, Φ z ∈ AnnularCut.ring s := fun z hz => by
    rw [← hΦ.image_eq]; exact mem_image_of_mem Φ hz
  have hΦne : ∀ z ∈ U, Φ z ≠ 0 := fun z hz h => by
    have h1 : Real.exp (-s) < ‖Φ z‖ := (hΦR z hz).1
    rw [h, norm_zero] at h1
    linarith
  set ω : ℂ → ℝ := fun z => (-s⁻¹) * Real.log ‖Φ z‖ with hωdef
  have hωs : ∀ z ∈ U, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω z := by
    intro z hz
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ z :=
      hΦ.contDiffOn.contDiffAt (hUo.mem_nhds hz)
    have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ‖Φ x‖) z :=
      h1.norm ℝ (hΦne z hz)
    have h4 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => Real.log ‖Φ x‖) z :=
      h2.log (norm_ne_zero_iff.2 (hΦne z hz))
    show ContDiffAt ℝ _ (fun x => (-s⁻¹) * Real.log ‖Φ x‖) z
    exact contDiffAt_const.mul h4
  have hωd : ∀ z ∈ U, DifferentiableAt ℝ ω z := fun z hz => (hωs z hz).differentiableAt (by simp)
  have hωv : ∀ z ∈ U, ω z = -Real.log ‖Φ z‖ / s := fun z _ => by
    show (-s⁻¹) * Real.log ‖Φ z‖ = _
    ring
  have hlog : ∀ z ∈ U, -s < Real.log ‖Φ z‖ ∧ Real.log ‖Φ z‖ < 0 := by
    intro z hz
    have h := hΦR z hz
    refine ⟨?_, Real.log_neg (hb0.trans h.1) h.2⟩
    have h1 := Real.log_lt_log hb0 h.1
    rwa [Real.log_exp] at h1
  have hω01 : ∀ z ∈ U, ω z ∈ Ioo (0:ℝ) 1 := by
    intro z hz
    obtain ⟨h1, h2⟩ := hlog z hz
    rw [hωv z hz]
    exact ⟨div_pos (by linarith) hs, (div_lt_one hs).2 (by linarith)⟩
  have hout' : ∀ x : ℂ, ‖x‖ = 1 → ∀ δ > 0, ∀ᶠ z in 𝓝 x, z ∈ U → ω z < δ := by
    intro x hx δ hδ
    have hsδ := mul_pos hs hδ
    filter_upwards [hout x hx (Real.exp (-(s * δ))) (Real.exp_lt_one_iff.2 (by linarith))]
      with z hz hzU
    have h := Real.log_lt_log (Real.exp_pos _) (hz hzU)
    rw [Real.log_exp] at h
    have e : δ * s = s * δ := mul_comm _ _
    rw [hωv z hzU, div_lt_iff₀ hs]
    linarith
  have hin' : ∀ x : ℂ, ‖x‖ < 1 → x ∉ U → ∀ δ > 0, ∀ᶠ z in 𝓝 x, z ∈ U → 1 - δ < ω z := by
    intro x hx hxU δ hδ
    have hsδ := mul_pos hs hδ
    have e1 : s * (1 - δ) = s - s * δ := by ring
    have hr : Real.exp (-s) < Real.exp (-(s * (1 - δ))) := Real.exp_lt_exp.2 (by linarith)
    filter_upwards [hin x hx hxU _ hr] with z hz hzU
    have h := Real.log_lt_log (norm_pos_iff.2 (hΦne z hzU)) (hz hzU)
    rw [Real.log_exp] at h
    have e2 : (1 - δ) * s = s * (1 - δ) := mul_comm _ _
    rw [hωv z hzU, lt_div_iff₀ hs]
    linarith
  have hTd : ∀ w ∈ AnnularCut.ring s,
      DifferentiableAt ℝ (QuantumZipper.K3.truncLog 0 (Real.exp (-s))) w :=
    fun w hw => pv_trunc_diff hb0 (by rw [sub_zero]; exact hw.1.ne')
  have hfdω : ∀ w ∈ AnnularCut.ring s, fderiv ℝ (ω ∘ G) w =
      (-s⁻¹) • fderiv ℝ (QuantumZipper.K3.truncLog 0 (Real.exp (-s))) w := by
    intro w hw
    have hev : (ω ∘ G) =ᶠ[𝓝 w]
        fun v => (-s⁻¹) * QuantumZipper.K3.truncLog 0 (Real.exp (-s)) v := by
      filter_upwards [hRo.mem_nhds hw] with v hv
      show (-s⁻¹) * Real.log ‖Φ (G v)‖ = (-s⁻¹) * Real.log (max (Real.exp (-s)) ‖v - 0‖)
      rw [hΦG v hv, sub_zero, max_eq_right hv.1.le]
    rw [hev.fderiv_eq, fderiv_const_mul (hTd w hw)]
  have hgiω : ∀ w ∈ AnnularCut.ring s, QuantumZipper.K3.gradInner (ω ∘ G) (ω ∘ G) w =
      s⁻¹ ^ 2 * QuantumZipper.K3.gradInner (QuantumZipper.K3.truncLog 0 (Real.exp (-s)))
        (QuantumZipper.K3.truncLog 0 (Real.exp (-s))) w := by
    intro w hw
    simp only [QuantumZipper.K3.gradInner, hfdω w hw, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hTint : IntegrableOn (QuantumZipper.K3.gradInner
      (QuantumZipper.K3.truncLog 0 (Real.exp (-s))) (QuantumZipper.K3.truncLog 0 (Real.exp (-s))))
      (AnnularCut.ring s) := by
    have : IsFiniteMeasure (volume.restrict (AnnularCut.ring s)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hRb.measure_lt_top⟩
    exact Integrable.of_bound (pv_meas_gradInner _ _).aestronglyMeasurable _
      (ae_of_all _ fun w => pv_gradInner_bound (QuantumZipper.K3.lipschitzWith_truncLog 0 hb0)
        (QuantumZipper.K3.lipschitzWith_truncLog 0 hb0) w)
  obtain ⟨hTω1, hTω2⟩ := pv_transport hG hωd hωd
  have hωint : IntegrableOn (QuantumZipper.K3.gradInner ω ω) U :=
    hTω1.2 (IntegrableOn.congr_fun (hTint.const_mul (s⁻¹ ^ 2)) (fun w hw => (hgiω w hw).symm) hRm)
  have hωE : IntegrableOn (fun z => ‖fderiv ℝ ω z‖ ^ 2) U := by
    simp only [QuantumZipper.K3.norm_fderiv_sq_eq_gradInner]
    exact hωint
  have hQm := pv_memLp_of hωE
  have hring : ∫ w in AnnularCut.ring s, QuantumZipper.K3.gradInner
      (QuantumZipper.K3.truncLog 0 (Real.exp (-s))) (QuantumZipper.K3.truncLog 0 (Real.exp (-s))) w =
        2 * Real.pi * s := by
    rw [← integral_indicator hRm]
    have he : (AnnularCut.ring s).indicator (QuantumZipper.K3.gradInner
        (QuantumZipper.K3.truncLog 0 (Real.exp (-s))) (QuantumZipper.K3.truncLog 0 (Real.exp (-s)))) =
        fun w => (Ioo (Real.exp (-s)) 1).indicator (fun t : ℝ => (t ^ 2)⁻¹) ‖w‖ := by
      funext w
      by_cases hw : w ∈ AnnularCut.ring s
      · rw [indicator_of_mem hw, indicator_of_mem (show ‖w‖ ∈ Ioo (Real.exp (-s)) 1 from hw),
          pv_trunc_sq hb0 (by rw [sub_zero]; exact hw.1)]
      · rw [indicator_of_notMem hw,
          indicator_of_notMem (show ‖w‖ ∉ Ioo (Real.exp (-s)) 1 from hw)]
    rw [he, pv_ring_int ⟨hb0, hb1⟩, Real.exp_neg, inv_inv, Real.log_exp]
  have hQn : ‖QuantumZipper.K3.gradFeat U ω‖ ^ 2 = 1 / s := by
    rw [← real_inner_self_eq_norm_sq, pv_inner_feat hQm hQm, hTω2,
      setIntegral_congr_fun hRm hgiω, integral_const_mul, hring,
      show (2 * Real.pi)⁻¹ * (s⁻¹ ^ 2 * (2 * Real.pi * s)) =
        ((2 * Real.pi)⁻¹ * (2 * Real.pi)) * (s⁻¹ * s) * s⁻¹ by ring,
      inv_mul_cancel₀ (by positivity), inv_mul_cancel₀ hs.ne', one_mul, one_mul, one_div]
  have horth : ∀ g ∈ QuantumZipper.zeroSpace U,
      inner ℝ (QuantumZipper.K3.gradFeat U g) (QuantumZipper.K3.gradFeat U ω) = 0 := by
    intro g hg
    have hVU := QuantumZipper.K3.isDNSpace_zeroSpace U
    have hg1 : ContDiff ℝ 1 g := hVU.smooth g hg
    have hgd : ∀ z ∈ U, DifferentiableAt ℝ g z := fun z _ => hg1.differentiable one_ne_zero z
    set h : ℂ → ℝ := fun w => if w ∈ AnnularCut.ring s then g (G w) else 0 with hhdef
    have hh : h ∈ QuantumZipper.zeroSpace (AnnularCut.ring s) :=
      QuantumZipper.K3.extByZero_mem_zeroSpace hΦ hG hΦG hg
    have hVR := QuantumZipper.K3.isDNSpace_zeroSpace (AnnularCut.ring s)
    have hh1 : ContDiff ℝ 1 h := hVR.smooth h hh
    have hfdg : ∀ w ∈ AnnularCut.ring s, fderiv ℝ (g ∘ G) w = fderiv ℝ h w := by
      intro w hw
      have hev : (g ∘ G) =ᶠ[𝓝 w] h := by
        filter_upwards [hRo.mem_nhds hw] with v hv
        show g (G v) = if v ∈ AnnularCut.ring s then g (G v) else 0
        rw [if_pos hv]
      exact hev.fderiv_eq
    have hgi : ∀ w ∈ AnnularCut.ring s, QuantumZipper.K3.gradInner (g ∘ G) (ω ∘ G) w =
        (-s⁻¹) * QuantumZipper.K3.gradInner h (QuantumZipper.K3.truncLog 0 (Real.exp (-s))) w := by
      intro w hw
      simp only [QuantumZipper.K3.gradInner, hfdg w hw, hfdω w hw, ContinuousLinearMap.smul_apply,
        smul_eq_mul]
      ring
    have hcirc : ∫ w, h w ∂QuantumZipper.circleUnif 0 (Real.exp (-s)) = 0 := by
      rw [QuantumZipper.circleUnif, integral_smul_measure,
        integral_map (continuous_circleMap 0 _).aemeasurable hh1.continuous.aestronglyMeasurable]
      have h0 : ∀ θ : ℝ, h (circleMap 0 (Real.exp (-s)) θ) = 0 := by
        intro θ
        have hn : ‖circleMap 0 (Real.exp (-s)) θ‖ = Real.exp (-s) := by
          rw [norm_circleMap_zero, abs_of_pos hb0]
        have hnot : circleMap 0 (Real.exp (-s)) θ ∉ AnnularCut.ring s := fun hm => by
          have h1 : Real.exp (-s) < ‖circleMap 0 (Real.exp (-s)) θ‖ := hm.1
          rw [hn] at h1
          exact lt_irrefl _ h1
        show (if circleMap 0 (Real.exp (-s)) θ ∈ AnnularCut.ring s then
          g (G (circleMap 0 (Real.exp (-s)) θ)) else 0) = 0
        rw [if_neg hnot]
      simp only [h0, integral_zero, smul_zero]
    have hpair := pv_trunc_pair hRb hb0 (c := 0) hh
    rw [pv_inner_feat (QuantumZipper.K3.memLp_gradVal hh1 (hVR.energy h hh))
      (pv_memLp_lip hRb (QuantumZipper.K3.lipschitzWith_truncLog 0 hb0)), hcirc, neg_zero] at hpair
    have h2 : ∫ w in AnnularCut.ring s, QuantumZipper.K3.gradInner h
        (QuantumZipper.K3.truncLog 0 (Real.exp (-s))) w = 0 := by
      have hπ : (2 * Real.pi)⁻¹ ≠ 0 := by positivity
      exact (mul_eq_zero.1 hpair).resolve_left hπ
    rw [pv_inner_feat (QuantumZipper.K3.memLp_gradVal hg1 (hVU.energy g hg)) hQm,
      (pv_transport hG hgd hωd).2, setIntegral_congr_fun hRm hgi, integral_const_mul, h2,
      mul_zero, mul_zero]
  exact ⟨QuantumZipper.K3.gradFeat U ω, hQn, horth,
    pv_close hUo hUD ha hA hωs hω01 hωE hout' hin'⟩

end IGBlueprint.Root802
