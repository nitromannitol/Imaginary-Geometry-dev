import IGBlueprint.Lib.N20_0CausalGap
import IGBlueprint.Lib.RMkStop

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_0

variable {Ω : Type} [MeasurableSpace Ω]

/-- The increment history at an earlier real cut is a measurable function of
the increment history at a later cut, recentered at the earlier cut. -/
theorem entrancePastSpace_mono_cut (B : ℝ → Ω → ℝ) : Monotone (entrancePastSpace B) := by
  intro s t hst
  refine iSup_le fun n => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (-s)
  let m := max n N
  have hm₀ : -(m : ℝ) ≤ s := by linarith [show (N : ℝ) ≤ m from Nat.cast_le.2 (le_max_right n N)]
  have hm₁ : -(m : ℝ) ≤ -(n : ℝ) := neg_le_neg (Nat.cast_le.2 (le_max_left n N))
  have hm₂ : -(m : ℝ) ≤ min s (-(n : ℝ)) := le_min hm₀ hm₁
  let p (r : ℝ) := max (min s (-(n : ℝ))) (min s r)
  have hp (r : ℝ) : p r ≤ t := (max_le (min_le_left _ _) (min_le_left _ _)).trans hst
  have hp₀ (r : ℝ) : -(m : ℝ) ≤ p r := hm₂.trans (le_max_left _ _)
  have hread (r : ℝ) : (fun ω => entrancePast B s n ω r) =
      fun ω => entrancePast B t m ω (p r) - entrancePast B t m ω s := by
    funext ω
    simp only [entrancePast, min_eq_right (hm₀.trans hst), min_eq_right (hp r),
      max_eq_right (hp₀ r), min_eq_right hst, max_eq_right hm₀, p]
    ring
  have hm : Measurable[observed (entrancePast B t m)] (entrancePast B s n) := by
    letI : MeasurableSpace Ω := observed (entrancePast B t m)
    have ho : Measurable (entrancePast B t m) := Measurable.of_comap_le le_rfl
    apply Measurable.of_eval
    intro r
    rw [hread]
    exact ((measurable_pi_apply (p r)).comp ho).sub ((measurable_pi_apply s).comp ho)
  exact hm.comap_le.trans (le_iSup (fun k => observed (entrancePast B t k)) m)

/-- An observed past contains all increments between pairs of times preceding
its endpoint, including the increment from the original fixed cut. -/
theorem measurable_entrancePast_increment (B : ℝ → Ω → ℝ) {s r t : ℝ}
    (hs : s ≤ t) (hr : r ≤ t) :
    Measurable[entrancePastSpace B t] (fun ω => B r ω - B s ω) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max (-r) (-s))
  have hn₁ : -(n : ℝ) ≤ r := by linarith [(le_max_left (-r) (-s)).trans hn]
  have hn₂ : -(n : ℝ) ≤ s := by linarith [(le_max_right (-r) (-s)).trans hn]
  have he : (fun ω => B r ω - B s ω) = fun ω => entrancePast B t n ω r - entrancePast B t n ω s := by
    funext ω
    simp only [entrancePast, min_eq_right (hn₁.trans hr), min_eq_right hr, max_eq_right hn₁,
      min_eq_right hs, max_eq_right hn₂]
    ring
  letI : MeasurableSpace Ω := entrancePastSpace B t
  have hm : Measurable (entrancePast B t n) := Measurable.of_comap_le (le_iSup (fun k => observed (entrancePast B t k)) n)
  rw [he]
  exact ((measurable_pi_apply r).comp hm).sub ((measurable_pi_apply s).comp hm)

/-- The filtration of the full increment history, on the half-line after a
fixed real cut. The time-zero sigma field already includes the infinite past. -/
def entranceFiltration {B : ℝ → Ω → ℝ} (hBm : ∀ t, Measurable (B t)) (s : ℝ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) where
  seq u := entrancePastSpace B (s + u)
  mono' _ _ huv := entrancePastSpace_mono_cut B (add_le_add_right (NNReal.coe_le_coe.2 huv) s)
  le' _ := entrancePastSpace_le hBm _

theorem isFilteredBrownianReal_entranceFuture {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P) (s : ℝ) :
    IsFilteredBrownianReal (entranceFiltration hBm s) (entranceFuture B s) P := by
  refine ⟨isBrownianReal_entranceFuture hB s, fun u => ?_, fun u v huv => ?_⟩
  · exact measurable_entrancePast_increment B (le_add_of_nonneg_right u.2) le_rfl
  · have h := indep_entranceFuture_past hBm hB (s + u)
    have he : (fun ω => entranceFuture B s v ω - entranceFuture B s u ω) =
        fun ω => entranceFuture B (s + u) (v - u) ω := by
      funext ω
      simp only [entranceFuture, NNReal.coe_sub huv]
      rw [show s + (u : ℝ) + ((v : ℝ) - u) = s + v by ring]
      ring
    rw [he]
    have hm : Measurable[observed (fun ω t => entranceFuture B (s + u) t ω)]
        (fun ω => entranceFuture B (s + u) (v - u) ω) := by
      letI : MeasurableSpace Ω := observed (fun ω t => entranceFuture B (s + u) t ω)
      have hobs : Measurable (fun (ω : Ω) (t : ℝ≥0) => entranceFuture B (s + u) t ω) := Measurable.of_comap_le le_rfl
      exact (measurable_pi_apply (v - u)).comp hobs
    exact indep_of_indep_of_le_left h.symm hm.comap_le

/-- The actual measurable gap is adapted after completing the past sigma
field, because at each cut it agrees with the causal finite-window readout. -/
theorem measurable_entranceGap_hull {P : Measure Ω} [IsProbabilityMeasure P]
    {q ρ μ : ℝ} (hρ : -2 < ρ) {B : ℝ → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (fun t => B t ω)) (hB : ∀ n, IsBrownianReal (entranceIncrement B n) P)
    (s : ℝ) (t : ℝ≥0) :
    Measurable[RMk.hullFilt (entranceFiltration hBm s) P t] (fun ω => entranceGap q ρ μ B ω (s + t)) := by
  have hm : Measurable (fun ω => entranceGap q ρ μ B ω (s + t)) :=
    (measurable_pi_apply _).comp (measurable_entranceGap hρ hBm hBc)
  have hp := measurable_pastGapRead (q := q) (μ := μ) hρ hBc (s + t)
  have he := ae_pastGapRead_eq (q := q) (μ := μ) hρ hBm hBc hB (s + t)
  intro S hS
  refine MeasurableSpace.measurableSet_inf.2 ⟨hm hS, ?_⟩
  refine ⟨pastGapRead q ρ μ B (s + t) ⁻¹' S, hp hS, ?_⟩
  filter_upwards [he] with ω hω
  simp only [mem_preimage, hω]

end IGBlueprint.Lib.N20_0
