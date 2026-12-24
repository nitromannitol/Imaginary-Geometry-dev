import IGBlueprint.Lib.N79_1FedTafEvt
import IGBlueprint.Lib.N79_1FedTafHit
import IGBlueprint.Lib.N79_1FedNbr
import IGBlueprint.Lib.N28_1FinRadGood

/-!
# `follows_edge` of node 79.1: from the cap to the event

`capOk_ae`: almost surely the path of a cap has the contacts of `Hitg` for all rational half discs. `zset_of`: then the pair is in the event `Zset`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed.Taf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed.Cha
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {q ρ st C w v κ κ₀ x₁ : ℝ} {o : Opening} {d : ℚ≥0} {x : DiskPair} {r : Radial}

/-- A half disc of the cover with constant data, and a chart of the cap over it. -/
structure Spot (q ρ : ℝ) (o : Opening) (i : Fin 4) (c ε : ℝ) (Υ : ℂ → ℂ) (x₀ δ : ℝ) : Prop where
  chart : CapCh o Υ x₀ δ
  pos : 0 < ε
  cov : ∀ ζ : ℂ, ‖ζ + c‖ < 2 * ε → ζ ∈ Υ '' ball (x₀ : ℂ) δ
  data : ∀ x : ℝ, |x - x₀| < δ → x ≠ 0 ∧ x ∉ o.word.marks ∧ o.word.heights q x = vals q ρ i

/-- What is used of the path and the field of a cap. -/
structure CapOk (q ρ st : ℝ) (o : Opening) (m : ℝ) (x : DiskPair) : Prop where
  reg : N24_1Fin.Reg o x.1
  spot : ∀ (i : Fin 4) (c ε : ℚ), (∃ Υ x₀ δ, Spot q ρ o i c ε Υ x₀ δ) → ∃ Υ x₀ δ, Spot q ρ o i c ε Υ x₀ δ ∧
    logRead q st c ε x.2 ∈ fineSet q (vals q ρ i) c ε ∧
      Hitg q (vals q ρ i) Υ x₀ δ c ε (fun y => rdF q (vals q ρ i) c ε y (logRead q st c ε x.2)) (o.cut x.1)
  miss : m ≠ 0 → pt (m : ℂ) ∉ (o.cut x.1).trace

theorem capOk_ae (hq : flowing q) {L : CircleWord → Measure DiskPair} (hL : DiskKernels q 0 C L) (hv : o.valid) (hs : o.a.strength q = st)
    (hcal : o.calibration q 0 C = 0) (m : ℝ) : ∀ᵐ x ∂L o.a, CapOk q ρ st o m x := by
  have hg := N24_1.diskGraph_of_diskSurvival hq.1 hv (N24_1.diskSurvival_of_diskKernels hq.1 hL hv.1)
  have hm := read_meas hq.1 hL hv
  have h1 : ∀ᵐ x ∂L o.a, ∀ (i : Fin 4) (c ε : ℚ), (∃ Υ x₀ δ, Spot q ρ o i c ε Υ x₀ δ) → ∃ Υ x₀ δ, Spot q ρ o i c ε Υ x₀ δ ∧
      logRead q st c ε x.2 ∈ fineSet q (vals q ρ i) c ε ∧
      Hitg q (vals q ρ i) Υ x₀ δ c ε (fun y => rdF q (vals q ρ i) c ε y (logRead q st c ε x.2)) (o.cut x.1) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun c => ae_all_iff.2 fun ε => ?_
    by_cases h : ∃ Υ x₀ δ, Spot q ρ o i c ε Υ x₀ δ
    · obtain ⟨Υ, x₀, δ, h⟩ := h
      filter_upwards [spot_ae hq hv hg hm hs hcal h.chart h.pos h.cov h.data] with x hx _ using ⟨Υ, x₀, δ, h, hx⟩
    · exact .of_forall fun x h' => absurd h' h
  have h2 : ∀ᵐ x ∂L o.a, m ≠ 0 → pt (m : ℂ) ∉ (o.cut x.1).trace := by
    by_cases h : m = 0
    · exact .of_forall fun x h' => absurd h h'
    · exact (cut_avoid hq hv hg hm h).mono fun x hx _ => hx
  filter_upwards [h1, h2, reg_ae hq.1 hL hv] with x a b c using ⟨c, a, b⟩

/-- Near a real point of the cap which is not a mark the data are one of the four constants. -/
theorem arc_data (ha : o.a = CircleWord.reciprocal w v ρ) (hv : o.valid) (hg : v + 2 * π - w ∈ Icc 0 (2 * π)) (hx : |x₁| < o.R) (h0 : x₁ ≠ 0)
    (h1 : (o.lift x₁).im ≠ v) (h2 : (o.lift x₁).im ≠ v + 2 * π) :
    ∃ i : Fin 4, ∀ᶠ x : ℝ in 𝓝 x₁, x ≠ 0 ∧ x ∉ o.word.marks ∧ o.word.heights q x = vals q ρ i := by
  have hR := hv.2.1
  have hxR : ∀ᶠ x : ℝ in 𝓝 x₁, |x| < 3 * o.R := (continuous_abs.continuousAt).eventually_lt_const (by linarith)
  have hβ : ContinuousAt (fun x : ℝ => (o.lift x).im) x₁ := by
    have h1 := (N24_1.opening_log_specs o hR hv.2.2.1).1.1.continuousOn
    have h2 : ContinuousAt o.lift (x₁ : ℂ) := h1.continuousAt (isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith))
    exact Complex.continuous_im.continuousAt.comp (h2.comp Complex.continuous_ofReal.continuousAt)
  have e1 : ∀ᶠ x : ℝ in 𝓝 x₁, x ≠ 0 := isOpen_ne.mem_nhds h0
  have e2 : ∀ᶠ x : ℝ in 𝓝 x₁, (o.lift x).im ≠ v := hβ.eventually_ne h1
  have e3 : ∀ᶠ x : ℝ in 𝓝 x₁, (o.lift x).im ≠ v + 2 * π := hβ.eventually_ne h2
  have base : ∀ᶠ x : ℝ in 𝓝 x₁, x ≠ 0 ∧ x ∉ o.word.marks ∧ o.word.heights q x = if x < 0 then (if v < (o.lift x).im then -lam q else -(lam q * (1 + ρ)))
      else if (o.lift x).im < v + 2 * π then lam q else lam q * (1 + ρ) := by
    filter_upwards [hxR, e1, e2, e3] with x a1 a2 a3 a4 using ⟨a2, cap_heights ha hv hg a2 a1 a3 a4⟩
  rcases lt_or_gt_of_ne h0 with hn | hp
  · have e4 : ∀ᶠ x : ℝ in 𝓝 x₁, x < 0 := isOpen_Iio.mem_nhds hn
    rcases lt_or_gt_of_ne h1 with h3 | h3
    · refine ⟨1, ?_⟩
      filter_upwards [base, e4, hβ.eventually_lt_const h3] with x a1 a2 a3
      refine ⟨a1.1, a1.2.1, ?_⟩
      rw [a1.2.2, ite_eq_left a2, ite_eq_right (not_lt.2 a3.le)]; simp [vals]
    · refine ⟨0, ?_⟩
      filter_upwards [base, e4, hβ.eventually_const_lt h3] with x a1 a2 a3
      refine ⟨a1.1, a1.2.1, ?_⟩
      rw [a1.2.2, ite_eq_left a2, ite_eq_left a3]; simp [vals]
  · have e4 : ∀ᶠ x : ℝ in 𝓝 x₁, 0 < x := isOpen_Ioi.mem_nhds hp
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · refine ⟨2, ?_⟩
      filter_upwards [base, e4, hβ.eventually_lt_const h3] with x a1 a2 a3
      refine ⟨a1.1, a1.2.1, ?_⟩
      rw [a1.2.2, ite_eq_right (not_lt.2 a2.le), ite_eq_left a3]; simp [vals]
    · refine ⟨3, ?_⟩
      filter_upwards [base, e4, hβ.eventually_const_lt h3] with x a1 a2 a3
      refine ⟨a1.1, a1.2.1, ?_⟩
      rw [a1.2.2, ite_eq_right (not_lt.2 a2.le), ite_eq_right (not_lt.2 a3.le)]; simp [vals]

/-- For a short time the path of the cap is read by the tips on the cover. -/
theorem near0 (hn : CapNear κ) (ho : Opn o) (h : N24_1Fin.Reg o r) (hκ : 0 < κ₀) (h80 : κ₀ ≤ 1/80) (h61 : 61 * κ₀ < κ) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ κ₀^2) (hosc : ∀ u ≤ t, |r.W u - r.W 0| ≤ κ₀) :
    ‖o.inv (r.tip t)‖ < o.R ∧ 0 ≤ (o.inv (r.tip t)).im ∧ ((radialCoverTip r.W t).im = 0 → (o.inv (r.tip t)).im = 0) ∧
      capT o (o.inv (r.tip t)) = radialCoverTip r.W t := by
  have h1 := N23_1.radialCoverTip_small h.cont (h.gen t) hκ h80 ht hosc
  have h2 : 0 ≤ (radialCoverTip r.W t).im := N23_1.radialCoverTip_im_nonneg h.cont (h.gen t)
  have h3 := hn o ho _ h2 (by rw [← h.zero]; exact h1.trans_lt h61)
  rw [N23_1.radialCoverTip_exp h.cont (h.gen t)] at h3
  exact ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.2⟩

/-- The logarithmic coordinate is one to one on the real points of the cap. -/
theorem capT_inj_real (hv : o.valid) {a b : ℝ} (ha : |a| < o.R) (hb : |b| < o.R) (e : capT o a = capT o b) : a = b := by
  have hR := hv.2.1
  obtain ⟨h1, -, -⟩ := N24_1.opening_real_gap o hR hv.2.2.1
  rw [capT_real hv (by linarith), capT_real hv (by linarith)] at e
  refine h1.injOn (abs_lt.1 (by linarith)) (abs_lt.1 (by linarith)) ?_
  show (o.lift a).im - o.a.w = (o.lift b).im - o.a.w
  rw [Complex.ofReal_injective e]

/-- The chart of a spot reads the contact. -/
theorem Spot.reads {i : Fin 4} {c ε x₀ δ : ℝ} {Υ : ℂ → ℂ} (S : Spot q ρ o i c ε Υ x₀ δ) (hv : o.valid) (hx : |x₁| < o.R) {ξ : ℝ} (hξ : capT o x₁ = ξ)
    (h : |ξ + c| < ε) : |x₁ - x₀| < δ ∧ Υ x₁ = ξ := by
  have hG := S.chart.good
  obtain ⟨z, hz, e⟩ := S.cov ξ (by rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]; linarith [S.pos])
  have h0 : z.im = 0 := by
    rcases lt_trichotomy z.im 0 with h1 | h1 | h1
    · have := N79_1FedCon.low hG.cht hz h1; rw [e] at this; simp at this
    · exact h1
    · have := hG.cht.up z hz h1; rw [e] at this; simp at this
  have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h0])
  have h2 := S.chart.eq z hz h0.ge
  have h3 := S.chart.sub z hz
  rw [hzr] at h2 h3 hz e
  rw [Complex.norm_real, Real.norm_eq_abs] at h3
  have h4 : x₁ = z.re := capT_inj_real hv hx h3 (by rw [hξ, ← h2, e])
  rw [h4]
  exact ⟨real_mem.1 hz, e⟩

end IGBlueprint.Lib.N79_1Fed.Taf
