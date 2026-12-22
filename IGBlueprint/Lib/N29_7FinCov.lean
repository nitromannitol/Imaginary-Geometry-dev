import IGBlueprint.Lib.N29_6FinBank
import IGBlueprint.Lib.N29_1V

/-! The exterior of the trace at a fixed time, in the logarithmic cover. The map `Psi e s` sends
the upper half plane into the log plane, reads the tip at `-U s`, and changes in time through the
lifted inverse transitions. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_1Fin
  IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_6Fin

variable {e : PlaneRay}

/-- The cover map. -/
def Psi (e : PlaneRay) (s : ℝ) (y : ℂ) : ℂ := (s : ℂ) + bdLog s (e.inv s) (cexp (I * y)) - I * y

/-- A point of the closed half plane which is not sent to the source. -/
def Vis (e : PlaneRay) (s : ℝ) (y : ℂ) : Prop := 0 ≤ y.im ∧ e.inv s (pt (cexp (I * y))) ≠ pt 0

theorem exp_mem_D {y : ℂ} (hy : 0 < y.im) : cexp (I * y) ∈ D := exp_mem_D_iff.2 hy

theorem exp_mem_cl {y : ℂ} (hy : 0 ≤ y.im) : cexp (I * y) ∈ closure D := by
  rw [closure_D_eq, mem_closedBall_zero_iff, Complex.norm_exp]
  simpa using hy

theorem gen_disk (hg : e.generated) (s : ℝ) : reciprocalDisk (e.trace s) s (e.inv s) :=
  (N24_5Ray.atTip_of_generated hg s).1

theorem zero_mem_trace (e : PlaneRay) (s : ℝ) : (0 : ℂ) ∈ e.trace s := mem_insert _ _

theorem inv_pt_ne (hg : e.generated) (s : ℝ) {q : ℂ} (hq : q ∈ D) : e.inv s (pt q) ≠ pt 0 := by
  intro h
  have h1 := (gen_disk hg s).1.1.2.2.1.mapsTo (mem_image_of_mem pt hq)
  rw [h] at h1
  exact connectedComponentIn_subset _ _ h1 (mem_image_of_mem pt (zero_mem_trace e s))

theorem vis_of_pos (hg : e.generated) (s : ℝ) {y : ℂ} (hy : 0 < y.im) : Vis e s y :=
  ⟨hy.le, inv_pt_ne hg s (exp_mem_D hy)⟩

theorem inv_ne_pole (hg : e.generated) (s : ℝ) {q : ℂ} (hq : q ∈ closure D) (h0 : q ≠ 0) :
    ∃ w : ℂ, e.inv s (pt q) = pt w := by
  by_cases hD : q ∈ D
  · have hf := gen_disk hg s
    have hinj := hf.1.1.2.2.1.injOn
    cases hv : e.inv s (pt q) with
    | none =>
      exfalso
      have h1 : e.inv s (pt q) = e.inv s (pt 0) := by rw [hf.2.1, hv]; rfl
      exact h0 (OnePoint.coe_injective (hinj (mem_image_of_mem pt hD)
        (mem_image_of_mem pt (show (0 : ℂ) ∈ D by simp [D])) h1))
    | some w => exact ⟨w, rfl⟩
  · have hn : ‖q‖ = 1 := by
      rw [closure_D_eq, mem_closedBall_zero_iff] at hq
      have h2 : ¬ ‖q‖ < 1 := fun h => hD (by simpa [D] using h)
      linarith [not_lt.1 h2]
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, cis θ = q := ⟨q.arg, by
      unfold cis; conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I q, hn]
      simp⟩
    obtain ⟨z, -, hz⟩ := inv_mem_trace hg s θ
    exact ⟨z, by rw [← hθ]; exact hz⟩

theorem vis_val (hg : e.generated) {s : ℝ} {y : ℂ} (hy : Vis e s y) :
    ∃ w : ℂ, w ≠ 0 ∧ e.inv s (pt (cexp (I * y))) = pt w := by
  obtain ⟨w, hw⟩ := inv_ne_pole hg s (exp_mem_cl hy.1) (Complex.exp_ne_zero _)
  exact ⟨w, fun h => hy.2 (by rw [hw, h]), hw⟩

theorem exp_Psi (hg : e.generated) {s : ℝ} {y w : ℂ} (hy : Vis e s y)
    (hw : e.inv s (pt (cexp (I * y))) = pt w) : cexp (Psi e s y) = w := by
  have h0 : w ≠ 0 := fun h => hy.2 (by rw [hw, h])
  obtain ⟨-, h1, -⟩ := bdLog_props (gen_disk hg s) (zero_mem_trace e s) (exp_mem_cl hy.1) h0 hw
  unfold Psi
  rw [Complex.exp_sub, Complex.exp_add, h1, extB, hw]
  change cexp s * (((Real.exp (-s) : ℝ) : ℂ) * cexp (I * y) * w) / cexp (I * y) = w
  rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.exp_neg]
  have := Complex.exp_ne_zero (I * y)
  have := Complex.exp_ne_zero (s : ℂ)
  field_simp

theorem inv_exp (hg : e.generated) {s : ℝ} {y : ℂ} (hy : Vis e s y) :
    e.inv s (pt (cexp (I * y))) = pt (cexp (Psi e s y)) := by
  obtain ⟨w, -, hw⟩ := vis_val hg hy
  rw [exp_Psi hg hy hw, hw]

theorem tendsto_cexp {y : ℂ} : Tendsto (fun y : ℂ => cexp (I * y)) (𝓝[{z | 0 ≤ z.im}] y)
    (𝓝[closure D] cexp (I * y)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun y : ℂ => cexp (I * y)).tendsto y).mono_left
    nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz using exp_mem_cl hz

theorem Psi_cont (hg : e.generated) {s : ℝ} {y : ℂ} (hy : Vis e s y) :
    ContinuousWithinAt (Psi e s) {z | 0 ≤ z.im} y := by
  obtain ⟨w, h0, hw⟩ := vis_val hg hy
  have h1 := (bdLog_props (gen_disk hg s) (zero_mem_trace e s) (exp_mem_cl hy.1) h0 hw).1
  have h2 : ContinuousWithinAt (fun y : ℂ => bdLog s (e.inv s) (cexp (I * y))) {z | 0 ≤ z.im} y :=
    h1.tendsto.comp tendsto_cexp
  exact (continuousWithinAt_const.add h2).sub (by fun_prop)

theorem bdLog_eq (hg : e.generated) (s : ℝ) {q : ℂ} (hq : q ∈ D) (h0 : q ≠ 0) :
    bdLog s (e.inv s) q = logAt D (diskB s (e.inv s)) 0 0 q := by
  obtain ⟨w, hw⟩ := inv_ne_pole hg s (subset_closure hq) h0
  have hw0 : w ≠ 0 := fun h => inv_pt_ne hg s hq (by rw [hw, h])
  have h1 := (bdLog_props (gen_disk hg s) (zero_mem_trace e s) (subset_closure hq) hw0 hw).2.2
  have h2 := (logAt_diskB (gen_disk hg s) (zero_mem_trace e s)).1.continuousOn q hq
  have : (𝓝[D] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hq)
  exact tendsto_nhds_unique h1 h2.tendsto

/-- The interior formula. -/
theorem Psi_eq (hg : e.generated) (s : ℝ) {y : ℂ} (hy : 0 < y.im) :
    Psi e s y = (s : ℂ) + logAt D (diskB s (e.inv s)) 0 0 (cexp (I * y)) - I * y := by
  unfold Psi
  rw [bdLog_eq hg s (exp_mem_D hy) (Complex.exp_ne_zero _)]

theorem Psi_diff (hg : e.generated) (s : ℝ) : DifferentiableOn ℂ (Psi e s) H := by
  have h1 := (logAt_diskB (gen_disk hg s) (zero_mem_trace e s)).1
  have h2 : DifferentiableOn ℂ
      (fun y => (s : ℂ) + logAt D (diskB s (e.inv s)) 0 0 (cexp (I * y)) - I * y) H := by
    refine ((differentiableOn_const _).add (h1.comp (by fun_prop) fun y hy => exp_mem_D hy)).sub (by fun_prop)
  exact h2.congr fun y hy => Psi_eq hg s hy

theorem exp_period (y : ℂ) (k : ℤ) : cexp (I * (y + 2 * π * k)) = cexp (I * y) := by
  rw [show I * (y + 2 * π * k) = I * y + k * (2 * π * I) by ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem Psi_period (e : PlaneRay) (s : ℝ) (y : ℂ) (k : ℤ) :
    Psi e s (y + 2 * π * k) = Psi e s y - 2 * π * k * I := by
  unfold Psi
  rw [exp_period]
  ring

theorem vis_period {s : ℝ} {y : ℂ} (hy : Vis e s y) (k : ℤ) : Vis e s (y + 2 * π * k) := by
  refine ⟨?_, ?_⟩
  · have h : (y + 2 * π * k).im = y.im := by simp
    rw [h]; exact hy.1
  · rw [exp_period]; exact hy.2

/-- Equal exponentials in the disk give equal points modulo the period. -/
theorem exp_eq_period {y z : ℂ} (h : cexp (I * y) = cexp (I * z)) : ∃ k : ℤ, y = z + 2 * π * k :=
  deck_eq_of_cover_exp_eq h

theorem Psi_inj (hg : e.generated) (s : ℝ) : InjOn (Psi e s) H := by
  intro y hy z hz h
  have hv := vis_of_pos hg s hy
  have hv' := vis_of_pos hg s hz
  have h1 : e.inv s (pt (cexp (I * y))) = e.inv s (pt (cexp (I * z))) := by
    rw [inv_exp hg hv, inv_exp hg hv', h]
  have h2 := OnePoint.coe_injective ((gen_disk hg s).1.1.2.2.1.injOn
    (mem_image_of_mem pt (exp_mem_D hy)) (mem_image_of_mem pt (exp_mem_D hz)) h1)
  obtain ⟨k, hk⟩ := exp_eq_period h2
  rw [hk, Psi_period] at h
  have h3 : (2 * π * k * I : ℂ) = 0 := by linear_combination -h
  have h4 : (k : ℂ) = 0 := by
    simpa [Real.pi_ne_zero, Complex.I_ne_zero] using h3
  rw [hk, h4]; ring

theorem exp_neg_U (e : PlaneRay) (s : ℝ) : cexp (I * ((-e.U s : ℝ) : ℂ)) = cis (-e.U s) := by
  unfold cis; rw [mul_comm]

theorem Psi_tip (e : PlaneRay) (s : ℝ) : Psi e s ((-e.U s : ℝ) : ℂ) = e.tipLog s := by
  unfold Psi
  rw [exp_neg_U, tipLog_eq_drvLog, drvLog]
  push_cast
  ring

theorem inv_tip (hg : e.generated) (s : ℝ) : e.inv s (pt (cis (-e.U s))) = pt (e.η s) := by
  rw [← (N24_5Ray.atTip_of_generated hg s).2]
  unfold cpt; rw [cis_w]

theorem vis_tip (hg : e.generated) (hne : ∀ t, e.η t ≠ 0) (s : ℝ) : Vis e s ((-e.U s : ℝ) : ℂ) := by
  refine ⟨by simp, ?_⟩
  rw [exp_neg_U, inv_tip hg]
  exact fun h => hne s (OnePoint.coe_injective h)

/-- Far up the cover is a translate of a rotation. -/
theorem Psi_infty (hg : e.generated) (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ y : ℂ, R ≤ y.im → ‖Psi e s y - (s - I * y)‖ ≤ ε := by
  obtain ⟨hd, h0, -⟩ := logAt_diskB (gen_disk hg s) (zero_mem_trace e s)
  have hD : (0 : ℂ) ∈ D := by simp [D]
  have hc : ContinuousAt (logAt D (diskB s (e.inv s)) 0 0) 0 :=
    (hd.differentiableAt (isOpen_ball.mem_nhds hD)).continuousAt
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hc⟩ := hc ε hε
  refine ⟨max 1 (1 - Real.log δ), by positivity, fun y hy => ?_⟩
  have hy0 : 0 < y.im := by linarith [le_max_left (1 : ℝ) (1 - Real.log δ)]
  have hn : ‖cexp (I * y)‖ < δ := by
    rw [Complex.norm_exp]
    have h1 : (I * y).re = -y.im := by simp
    rw [h1, ← Real.exp_log hδ]
    exact Real.exp_lt_exp.2 (by linarith [le_max_right (1 : ℝ) (1 - Real.log δ)])
  have h2 := hc (by rwa [dist_zero_right])
  rw [h0, dist_zero_right] at h2
  rw [Psi_eq hg s hy0]
  have h3 : (s : ℂ) + logAt D (diskB s (e.inv s)) 0 0 (cexp (I * y)) - I * y - (s - I * y) =
    logAt D (diskB s (e.inv s)) 0 0 (cexp (I * y)) := by ring
  rw [h3]; exact h2.le

end IGBlueprint.Lib.N29_7Fin
