import IGBlueprint.Lib.N34_5FinChDefs
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Node 34.5, `AngleStep`: the boundary flow near an interior point

`flow_near`: near a point strictly between two copies of the driver the lines of the boundary flow exist on both sides in time, for a
uniform time, and have almost the slope of the field at the point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N34_5Fin

/-- The boundary field as a function of the angle to the driver. -/
def bf (y : ℝ) : ℝ := -Real.cot (y / 2)

theorem bf_contDiffAt {y : ℝ} (h : y ∈ Ioo 0 (2 * π)) : ContDiffAt ℝ 1 bf y := by
  have h1 : Real.sin (y / 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])).ne'
  have h2 : bf = fun y => -(Real.cos (y / 2) / Real.sin (y / 2)) := by
    funext y; unfold bf; rw [Real.cot_eq_cos_div_sin]
  rw [h2]
  exact ((Real.contDiff_cos.contDiffAt.comp y (contDiffAt_id.div_const 2)).div
    (Real.contDiff_sin.contDiffAt.comp y (contDiffAt_id.div_const 2)) h1).neg

/-- The cut-off of an angle to the interval of radius `η` about `y₀`. -/
def cut (y₀ η y : ℝ) : ℝ := max (y₀ - η) (min (y₀ + η) y)

theorem cut_mem {y₀ η : ℝ} (h : 0 ≤ η) (y : ℝ) : cut y₀ η y ∈ Icc (y₀ - η) (y₀ + η) :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem cut_eq {y₀ η y : ℝ} (h : |y - y₀| ≤ η) : cut y₀ η y = y := by
  have := abs_le.1 h
  unfold cut
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

theorem cut_lip (y₀ η : ℝ) : LipschitzWith 1 (cut y₀ η) := (LipschitzWith.id.const_min _).const_max _

theorem flow_near {w : ℝ → ℝ} (hw : Continuous w) {t₀ x₀ : ℝ} (h₀ : x₀ ∈ Ioo (w t₀ - 2 * π) (w t₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ r r' x, |r - t₀| ≤ c → |r' - t₀| ≤ c → r ≤ r' → |x - x₀| ≤ c →
      ∃ θ, Flow w r r' θ ∧ θ r' = x ∧ |θ r' - θ r - bf (w t₀ - x₀) * (r' - r)| ≤ ε * (r' - r) := by
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = w t₀ - x₀ := ⟨_, rfl⟩
  have hy : y₀ ∈ Ioo 0 (2 * π) := ⟨by linarith [h₀.2], by linarith [h₀.1]⟩
  rw [← hy₀]
  have hcd := bf_contDiffAt hy
  obtain ⟨K, S, hS, hK⟩ := hcd.exists_lipschitzOnWith
  obtain ⟨η₀, hη₀, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hS (Ioo_mem_nhds hy.1 hy.2))
    (hcd.continuousAt.preimage_mem_nhds (closedBall_mem_nhds (bf y₀) hε)))
  obtain ⟨η, hη, hηe⟩ : ∃ η, 0 < η ∧ η < η₀ := ⟨η₀ / 2, by linarith, by linarith⟩
  have hin : ∀ y, |y - y₀| ≤ η → y ∈ S ∧ y ∈ Ioo 0 (2 * π) ∧ |bf y - bf y₀| ≤ ε := fun y h => by
    have := hb (mem_ball.2 (by rw [Real.dist_eq]; linarith) : y ∈ ball y₀ η₀)
    exact ⟨this.1.1, this.1.2, by simpa [Real.dist_eq] using this.2⟩
  have hcut : ∀ y, |cut y₀ η y - y₀| ≤ η := fun y => by
    have := cut_mem hη.le (y₀ := y₀) y
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, (M : ℝ) = |bf y₀| + ε := ⟨⟨|bf y₀| + ε, by positivity⟩, rfl⟩
  have hbd : ∀ y, |bf (cut y₀ η y)| ≤ M := fun y => by
    have h1 := (hin _ (hcut y)).2.2
    have h2 := abs_sub_abs_le_abs_sub (bf (cut y₀ η y)) (bf y₀)
    rw [hM]; linarith
  have hL : LipschitzWith K (fun y => bf (cut y₀ η y)) := by
    have h1 : LipschitzOnWith K bf (range (cut y₀ η)) := hK.mono (by rintro _ ⟨y, rfl⟩; exact (hin _ (hcut y)).1)
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    refine (h1.dist_le_mul _ (mem_range_self a) _ (mem_range_self b)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ K.2
    simpa using (cut_lip y₀ η).dist_le_mul a b
  obtain ⟨c₁, hc₁, hc₁'⟩ := Metric.continuousAt_iff.1 (hw.continuousAt (x := t₀)) (η / 4) (by linarith)
  have hM0 : 0 < (M : ℝ) := by rw [hM]; positivity
  obtain ⟨c, hc, h1, h2, h3⟩ : ∃ c > 0, c < c₁ ∧ c ≤ η / 4 ∧ M * (2 * c) ≤ η / 4 := by
    refine ⟨min (c₁ / 2) (min (η / 4) (η / 4 / (2 * M))), by positivity, ?_, ?_, ?_⟩
    · linarith [min_le_left (c₁ / 2) (min (η / 4) (η / 4 / (2 * M)))]
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · have : min (c₁ / 2) (min (η / 4) (η / 4 / (2 * M))) ≤ η / 4 / (2 * M) := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      linarith
  refine ⟨c, hc, fun r r' x hr hr' hrr hx => ?_⟩
  have hP : IsPicardLindelof (fun t x => bf (cut y₀ η (w t - x))) (⟨r', hrr, le_rfl⟩ : Icc r r') x
      (M * ⟨r' - r, sub_nonneg.2 hrr⟩) 0 M K := by
    refine ⟨fun t _ => ?_, fun x _ => ?_, fun t _ x _ => hbd _, ?_⟩
    · refine LipschitzWith.lipschitzOnWith ?_
      refine LipschitzWith.of_dist_le_mul fun a b => (hL.dist_le_mul _ _).trans (le_of_eq ?_)
      rw [dist_sub_left]
    · exact (hL.continuous.comp (hw.sub continuous_const)).continuousOn
    · simp only [sub_self, NNReal.coe_zero, sub_zero, max_eq_right (sub_nonneg.2 hrr)]
      exact le_rfl
  obtain ⟨θ, hθ, hd⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hθ' : θ r' = x := hθ
  have hcont : ContinuousOn θ (Icc r r') := fun t ht => (hd t ht).continuousWithinAt
  have hr'm : r' ∈ Icc r r' := ⟨hrr, le_rfl⟩
  have hrm : r ∈ Icc r r' := ⟨le_rfl, hrr⟩
  have hlen : r' - r ≤ 2 * c := by linarith [(abs_le.1 hr).1, (abs_le.1 hr').2]
  have hnear : ∀ q ∈ Icc r r', |w q - θ q - y₀| ≤ η := fun q hq => by
    have h4 := (convex_Icc r r').norm_image_sub_le_of_norm_hasDerivWithin_le hd (fun t _ => hbd _) hr'm hq
    rw [hθ', Real.norm_eq_abs, Real.norm_eq_abs] at h4
    have h5 : |q - r'| ≤ 2 * c := by rw [abs_le]; constructor <;> linarith [hq.1, hq.2]
    have h6 : |θ q - x| ≤ η / 4 := h4.trans ((mul_le_mul_of_nonneg_left h5 M.2).trans h3)
    have h7 : |w q - w t₀| < η / 4 := by
      refine hc₁' ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hq.1, hq.2, (abs_le.1 hr).1, (abs_le.1 hr').2]
    have h8 := abs_le.1 h6
    have h9 := abs_lt.1 h7
    have h10 := abs_le.1 hx
    rw [hy₀, abs_le]
    constructor <;> linarith
  have hd' : ∀ q ∈ Icc r r', HasDerivWithinAt θ (bf (w q - θ q)) (Icc r r') q := fun q hq => by
    have := hd q hq
    simp only [cut_eq (hnear q hq)] at this
    exact this
  refine ⟨θ, ⟨hcont, fun q hq => ?_, hd'⟩, hθ', ?_⟩
  · have := (hin _ (hnear q hq)).2.1
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · have h4 : ∀ q ∈ Icc r r', HasDerivWithinAt (fun q => θ q - bf y₀ * q) (bf (w q - θ q) - bf y₀) (Icc r r') q := fun q hq => by
      have := (hd' q hq).sub ((hasDerivWithinAt_id q _).const_mul (bf y₀))
      rwa [mul_one] at this
    have h5 := (convex_Icc r r').norm_image_sub_le_of_norm_hasDerivWithin_le h4 (fun q hq => (hin _ (hnear q hq)).2.2) hrm hr'm
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hrr)] at h5
    refine le_trans (le_of_eq ?_) h5
    congr 1
    ring

end IGBlueprint.Lib.N34_5Fin
