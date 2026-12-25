import MoTWeld.QuadrantSupport
import MoTWeld.StableSmooth

/-!
# The density of a planar stable subordinator is positive in the open quadrant

A family of densities is fixed only up to its negative part. For every such family `q` one has `q T ≤ 0` off the open quadrant and `q T > 0` in it, so
`max q 0` is a family of densities which vanishes off the open quadrant and is positive there (`stableDensity`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.Quadrant

variable {α : ℝ} {Λ : Measure (ℝ × ℝ)} {q : ℝ → ℝ × ℝ → ℝ}

theorem cont_slice (hq : Densities Λ q) {T : ℝ} (hT : 0 < T) : Continuous (q T) :=
  hq.1.comp_continuous (f := fun z : ℝ × ℝ => (T, z)) (by fun_prop) fun _ => ⟨hT, mem_univ _⟩

theorem weight_apply (g : ℝ × ℝ → ℝ) (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
    weight volume g A = ∫⁻ z in A, ENNReal.ofReal (g z) := withDensity_apply _ hA

theorem nonpos_of_null {g : ℝ × ℝ → ℝ} (hg : Continuous g) {O : Set (ℝ × ℝ)} (hO : IsOpen O) (h0 : weight volume g O = 0)
    {p : ℝ × ℝ} (hp : p ∈ O) : g p ≤ 0 := by
  by_contra! hc
  have h1 := (withDensity_apply_eq_zero (μ := volume) (f := fun z => ENNReal.ofReal (g z)) (s := O) (by fun_prop)).1 h0
  have h2 : IsOpen ({z | 0 < g z} ∩ O) := (isOpen_lt continuous_const hg).inter hO
  have h3 : {z | 0 < g z} ∩ O ⊆ {z | ENNReal.ofReal (g z) ≠ 0} ∩ O := fun z hz => ⟨(ENNReal.ofReal_pos.2 hz.1).ne', hz.2⟩
  exact (h2.measure_pos volume ⟨p, hc, hp⟩).ne' (measure_mono_null h3 h1)

theorem nonpos_off (h : Jumps α Λ) (hq : Densities Λ q) {T u v : ℝ} (hT : 0 < T) (huv : u ≤ 0 ∨ v ≤ 0) : q T (u, v) ≤ 0 := by
  have hc := cont_slice hq hT
  obtain ⟨-, -, h3⟩ := exists_stable h hq hT
  have hO : IsOpen {z : ℝ × ℝ | z.1 < 0 ∨ z.2 < 0} :=
    (isOpen_lt continuous_fst continuous_const).union (isOpen_lt continuous_snd continuous_const)
  have h0 : weight volume (q T) {z : ℝ × ℝ | z.1 < 0 ∨ z.2 < 0} = 0 := by
    refine measure_mono_null (fun z hz => ?_) (ae_iff.1 h3)
    rintro ⟨a, b⟩
    rcases hz with hz | hz <;> linarith
  have hl : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hlim : Tendsto (fun n : ℕ => q T (u - 1 / ((n : ℝ) + 1), v - 1 / ((n : ℝ) + 1))) atTop (𝓝 (q T (u, v))) := by
    refine (hc.tendsto (u, v)).comp ?_
    have := (tendsto_const_nhds (x := u)).sub hl |>.prodMk_nhds ((tendsto_const_nhds (x := v)).sub hl)
    simpa using this
  refine le_of_tendsto hlim (.of_forall fun n => nonpos_of_null hc hO h0 ?_)
  rcases huv with h | h
  · left; simp only; linarith [hpos n]
  · right; simp only; linarith [hpos n]

theorem pos_near (h : Jumps α Λ) (hq : Densities Λ q) {T x y ε : ℝ} (hT : 0 < T) (hx : 0 < x) (hy : 0 < y) (hε : 0 < ε) :
    ∃ w ∈ Icc x (x + ε) ×ˢ Icc y (y + ε), 0 < q T w := by
  by_contra! hc
  refine (box_weight h hq hT hx hy hε).ne' ?_
  have hB : MeasurableSet (Icc x (x + ε) ×ˢ Icc y (y + ε)) := measurableSet_Icc.prod measurableSet_Icc
  rw [weight_apply _ _ hB]
  refine (setLIntegral_congr_fun hB fun z hz => ENNReal.ofReal_eq_zero.2 (hc z hz)).trans ?_
  simp

/-- The law at time `T` is the sum of two independent copies at time `T / 2`. -/
theorem half (h : Jumps α Λ) (hq : Densities Λ q) {T : ℝ} (hT : 0 < T) :
    weight volume (q T) = ((weight volume (q (T / 2))).prod (weight volume (q (T / 2)))).map fun p => p.1 + p.2 := by
  obtain ⟨h1, h2, h3⟩ := exists_stable h hq (half_pos hT)
  obtain ⟨c1, c2, c3⟩ := conv_spec h2 h2 h3 h3
  refine (hq.2 T _ hT c1 (fun ξ => ?_) c3).symm
  rw [c2]
  congr 1
  push_cast
  ring

theorem lower {g : ℝ × ℝ → ℝ} {c : ℝ} {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (h : ∀ z ∈ A, c ≤ g z) :
    ENNReal.ofReal c * volume A ≤ weight volume g A := by
  rw [weight_apply _ _ hA, ← setLIntegral_const]
  exact setLIntegral_mono' hA fun z hz => ENNReal.ofReal_le_ofReal (h z hz)

theorem pos_in (h : Jumps α Λ) (hq : Densities Λ q) {T u v : ℝ} (hT : 0 < T) (hu : 0 < u) (hv : 0 < v) : 0 < q T (u, v) := by
  have hT2 := half_pos hT
  have hc := cont_slice hq hT
  have hc2 := cont_slice hq hT2
  obtain ⟨-, -, -⟩ := exists_stable h hq hT2
  have hprob := (exists_stable h hq hT2).1
  -- two points where the half-time density is positive, with sum `(u, v)`
  obtain ⟨w, w', hw, hw', hs⟩ : ∃ w w', 0 < q (T / 2) w ∧ 0 < q (T / 2) w' ∧ w + w' = (u, v) := by
    obtain ⟨w0, ⟨⟨a1, a2⟩, a3, a4⟩, a5⟩ := pos_near h hq hT2 (x := u / 4) (y := v / 4) (ε := min (u / 4) (v / 4)) (by positivity)
      (by positivity) (by positivity)
    have b1 := min_le_left (u / 4) (v / 4)
    have b2 := min_le_right (u / 4) (v / 4)
    obtain ⟨r, hr, hr2⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hc2) w0 a5
    obtain ⟨w1, ⟨⟨d1, d2⟩, d3, d4⟩, d5⟩ := pos_near h hq hT2 (x := u - w0.1) (y := v - w0.2) (ε := r / 2) (by linarith)
      (by linarith) (by positivity)
    refine ⟨(u, v) - w1, w1, hr2 ?_, d5, sub_add_cancel _ _⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    simp only [Prod.fst_sub, Prod.snd_sub]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  obtain ⟨c, hc0, hcw, hcw'⟩ : ∃ c, 0 < c ∧ c < q (T / 2) w ∧ c < q (T / 2) w' :=
    ⟨min (q (T / 2) w) (q (T / 2) w') / 2, by positivity, by linarith [min_le_left (q (T / 2) w) (q (T / 2) w'), lt_min hw hw'],
      by linarith [min_le_right (q (T / 2) w) (q (T / 2) w'), lt_min hw hw']⟩
  obtain ⟨r1, hr1, e1⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hc2) w hcw
  obtain ⟨r2, hr2, e2⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hc2) w' hcw'
  set r := min r1 r2 / 2 with hr
  have hr0 : 0 < r := by positivity
  have r1' : r ≤ r1 := by linarith [min_le_left r1 r2, lt_min hr1 hr2]
  have r2' : r + r ≤ r2 := by linarith [min_le_right r1 r2]
  set V := Metric.ball w r with hV
  have hVm : MeasurableSet V := Metric.isOpen_ball.measurableSet
  have hV0 : 0 < volume V := Metric.measure_ball_pos _ _ hr0
  have hV1 : volume V ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hvr : 0 < (volume V).toReal := ENNReal.toReal_pos hV0.ne' hV1
  set κ : ℝ := c * (c * (volume V).toReal) / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  by_contra! hneg
  obtain ⟨r3, hr3, e3⟩ := Metric.isOpen_iff.1 (isOpen_lt hc continuous_const) (u, v) (lt_of_le_of_lt hneg hκ0)
  set D := Metric.ball (u, v) (min r r3) with hD
  have hDm : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have hD0 : 0 < volume D := Metric.measure_ball_pos _ _ (lt_min hr0 hr3)
  have hD1 : volume D ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have up : weight volume (q T) D ≤ ENNReal.ofReal κ * volume D := by
    rw [weight_apply _ _ hDm, ← setLIntegral_const]
    exact setLIntegral_mono' hDm fun z hz =>
      ENNReal.ofReal_le_ofReal (le_of_lt (e3 (Metric.ball_subset_ball (min_le_right _ _) hz)))
  have low : ENNReal.ofReal c * volume D * (ENNReal.ofReal c * volume V) ≤ weight volume (q T) D := by
    have ha : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1 + p.2 := by fun_prop
    rw [half h hq hT, Measure.map_apply ha hDm, Measure.prod_apply (ha hDm)]
    refine le_trans ?_ (setLIntegral_le_lintegral V _)
    refine (mul_le_mul_right (lower (g := q (T / 2)) hVm fun z hz => le_of_lt (e1 (Metric.ball_subset_ball r1' hz))) _).trans ?_
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hVm fun x hx => ?_
    have e4 : Prod.mk x ⁻¹' ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1 + p.2) ⁻¹' D) = (fun y => x + y) ⁻¹' D := rfl
    rw [e4, ← measure_preimage_add volume x D]
    refine lower (hDm.preimage (by fun_prop)) fun z hz => le_of_lt (e2 (Metric.ball_subset_ball r2' ?_))
    have h1 : dist (x + z) (u, v) < r := lt_of_lt_of_le hz (min_le_left _ _)
    have h2 : dist x w < r := hx
    rw [Metric.mem_ball]
    have h3 : dist z w' = dist (x + z) (x + w') := (dist_add_left x z w').symm
    rw [h3]
    calc dist (x + z) (x + w') ≤ dist (x + z) (u, v) + dist (u, v) (x + w') := dist_triangle _ _ _
      _ = dist (x + z) (u, v) + dist w x := by rw [← hs, dist_add_right]
      _ < r + r := by rw [dist_comm w x]; linarith
  have key := low.trans up
  have e5 : ENNReal.ofReal c * volume D * (ENNReal.ofReal c * volume V) = ENNReal.ofReal (2 * κ) * volume D := by
    have : 2 * κ = c * (c * (volume V).toReal) := by rw [hκ]; ring
    rw [this, ENNReal.ofReal_mul hc0.le, ENNReal.ofReal_mul hc0.le, ENNReal.ofReal_toReal hV1]
    ring
  rw [e5] at key
  have := (ENNReal.mul_le_mul_iff_left hD0.ne' hD1).1 key
  rw [ENNReal.ofReal_le_ofReal_iff hκ0.le] at this
  linarith

/-- The non-negative part of a family of densities. -/
def cut (q : ℝ → ℝ × ℝ → ℝ) : ℝ → ℝ × ℝ → ℝ := fun T z => max (q T z) 0

theorem weight_cut (g : ℝ × ℝ → ℝ) : weight volume (fun z => max (g z) 0) = weight volume g := by
  unfold weight
  congr 1
  funext z
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]
  exact max_eq_left zero_le

/-- **Positivity**: the non-negative part of a family of densities is a family of densities, zero off the open quadrant and positive in it. -/
theorem cut_positive :
    ∀ α ∈ Ioo (0 : ℝ) 1, ∀ Λ : Measure (ℝ × ℝ), Jumps α Λ → ∀ q, Densities Λ q → Densities Λ (cut q) ∧
    (∀ T u v, 0 < T → (u ≤ 0 ∨ v ≤ 0) → cut q T (u, v) = 0) ∧ ∀ T u v, 0 < T → 0 < u → 0 < v → 0 < cut q T (u, v) := by
  intro α _ Λ h q hq
  refine ⟨⟨hq.1.sup continuousOn_const, fun T μ hT h1 h2 h3 => ?_⟩, fun T u v hT huv => max_eq_right (nonpos_off h hq hT huv),
    fun T u v hT hu hv => lt_max_of_lt_left (pos_in h hq hT hu hv)⟩
  exact (hq.2 T μ hT h1 h2 h3).trans (weight_cut (q T)).symm

/-- **A planar strictly stable subordinator with full support of directions has good densities**: jointly continuous, zero off the open
quadrant and positive in it. -/
theorem stableDensity :
    ∀ α ∈ Ioo (0 : ℝ) 1, ∀ Λ : Measure (ℝ × ℝ), Jumps α Λ →
    ∃ q : ℝ → ℝ × ℝ → ℝ, ContinuousOn (fun x : ℝ × (ℝ × ℝ) => q x.1 x.2) (Ioi 0 ×ˢ univ) ∧
      (∀ (T : ℝ) (μ : Measure (ℝ × ℝ)), 0 < T → IsProbabilityMeasure μ →
        (∀ ξ, ∫ z, cis (dot ξ z) ∂μ = Complex.exp (-(T * ∫ z, (1 - cis (dot ξ z)) ∂Λ))) → (∀ᵐ z ∂μ, 0 ≤ z.1 ∧ 0 ≤ z.2) →
          μ = weight volume (q T)) ∧
      (∀ T u v, 0 < T → (u ≤ 0 ∨ v ≤ 0) → q T (u, v) = 0) ∧ ∀ T u v, 0 < T → 0 < u → 0 < v → 0 < q T (u, v) := fun α hα Λ h =>
  let ⟨q, hq⟩ := StableDensity.stableSmooth α hα Λ h
  let ⟨h1, h2⟩ := cut_positive α hα Λ h q hq
  ⟨cut q, h1.1, h1.2, h2⟩

end MoT.Weld.Quadrant
