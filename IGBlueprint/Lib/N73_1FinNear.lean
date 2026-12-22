import IGBlueprint.Lib.N73_1FinDom
import IGBlueprint.Lib.N73_1FinPath

/-! Asymptotic domination for the curves of the two-switch rays, in general form:
random rays near uniformly dominated rays. Tail events of dominated rays. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N73_1Fin

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N20_0 RadSew

attribute [-instance] curveTopology

theorem Good.viewedAt {b : Prop} {r : PlaneRay} (h : Good b r) (s : ℝ) : Good b (r.viewedAt s) := by
  have hexp : (Real.exp (-s) : ℂ) ≠ 0 := by exact_mod_cast Real.exp_ne_zero (-s)
  refine ⟨generated_viewedAt h.gen s, N24_5Scale.transient_viewedAt h.trans s, fun t => ?_, fun hb t t' heq => ?_⟩
  · exact mul_ne_zero hexp (h.ne _)
  · have := h.inj hb (mul_left_cancel₀ hexp heq)
    linarith

variable {Ω : Type} [MeasurableSpace Ω] {T : ℕ → Measure Ω}

/-- Decreasing events with null intersection are uniformly small under domination. -/
theorem UDom.small {Y : Type} [MeasurableSpace Y] {Z : ℕ → Ω → Y} {Γ : Measure Y} [IsFiniteMeasure Γ]
    (h : UDom T Z Γ) (hZ : ∀ n, AEMeasurable (Z n) (T n)) {S : ℕ → Set Y} (hS : ∀ k, MeasurableSet (S k))
    (hanti : Antitone S) (hnull : ∀ᵐ y ∂Γ, ∃ k, y ∉ S k) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ k₀, ∀ k ≥ k₀, ∀ n, T n {ω | Z n ω ∈ S k} ≤ ε := by
  obtain ⟨c, hc, hd⟩ := h.set hZ (ENNReal.half_pos hε.ne')
  have hlim : Tendsto (fun k => Γ (S k)) atTop (𝓝 0) := by
    have h0 : Γ (⋂ k, S k) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 (hnull.mono fun y hy hmem => ?_)
      obtain ⟨k, hk⟩ := hy
      exact hk (mem_iInter.1 hmem k)
    rw [← h0]
    exact tendsto_measure_iInter_atTop (fun k => (hS k).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hc' : 0 < ε / 2 / (c + 1) :=
    ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' (ENNReal.add_ne_top.2 ⟨hc, ENNReal.one_ne_top⟩)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hlim.eventually (Iic_mem_nhds hc'))
  refine ⟨k₀, fun k hk n => (hd n _ (hS k)).trans ?_⟩
  calc _ ≤ ε / 2 + ε / 2 := by gcongr; exact mul_small (hk₀ k hk)
    _ = ε := ENNReal.add_halves ε

/-- Rays with a point of size below `m` at a rational time after `N`. -/
def lowAfter (N : ℕ) (m : ℝ) : Set PlaneRay := {r | ∃ q : ℚ, (N : ℝ) ≤ q ∧ ‖r.η q‖ < m}

theorem measurableSet_lowAfter (N : ℕ) (m : ℝ) : MeasurableSet (lowAfter N m) := by
  have e : lowAfter N m = ⋃ q : ℚ, ⋃ (_ : (N : ℝ) ≤ q), {r : PlaneRay | ‖r.η q‖ < m} := by
    ext r; simp [lowAfter]
  rw [e]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    measurableSet_lt (N24_5.measurable_rayη _).norm measurable_const

theorem le_of_notMem_lowAfter {r : PlaneRay} (hr : r.generated) {N : ℕ} {m : ℝ} (h : r ∉ lowAfter N m)
    {t : ℝ} (ht : (N : ℝ) ≤ t) : m ≤ ‖r.η t‖ := by
  have hc : Continuous fun s => ‖r.η s‖ := (N24_5.continuous_η_of_generated hr).norm
  have hq : ∀ q : ℚ, (N : ℝ) ≤ q → m ≤ ‖r.η q‖ := fun q hq => not_lt.1 fun hh => h ⟨q, hq, hh⟩
  rcases ht.eq_or_lt with rfl | ht
  · exact_mod_cast hq N (by simp)
  · exact N24_5.closed_of_rat hc isOpen_Ioi isClosed_Ici (I := Ioi (N : ℝ)) (K := Ici m)
      (fun q hq' => hq q (le_of_lt hq')) t ht

section Tails

variable {Z : ℕ → Ω → PlaneRay} {Λ : Measure PlaneRay} [IsFiniteMeasure Λ] {b : Prop}

/-- Dominated rays are uniformly away from the origin after time zero. -/
theorem tail_pos (h : UDom T Z Λ) (hZ : ∀ n, AEMeasurable (Z n) (T n)) (hg : ∀ᵐ r ∂Λ, Good b r)
    (hgZ : ∀ n, ∀ᵐ ω ∂T n, (Z n ω).generated) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ m : ℝ, 0 < m ∧ ∀ n, T n {ω | ¬ ∀ t, 0 ≤ t → m ≤ ‖(Z n ω).η t‖} ≤ ε := by
  suffices hS : Antitone (fun k : ℕ => lowAfter 0 (1 / ((k : ℝ) + 1))) ∧
      ∀ᵐ y ∂Λ, ∃ k : ℕ, y ∉ lowAfter 0 (1 / ((k : ℝ) + 1)) by
    obtain ⟨k, hk⟩ := h.small hZ (S := fun k => lowAfter 0 (1 / ((k : ℝ) + 1)))
      (fun k => measurableSet_lowAfter _ _) hS.1 hS.2 hε
    refine ⟨1 / ((k : ℝ) + 1), by positivity, fun n => (measure_mono_ae ?_).trans (hk k le_rfl n)⟩
    filter_upwards [hgZ n] with ω hω hn
    by_contra hh
    exact hn fun t ht => le_of_notMem_lowAfter hω hh (by simpa using ht)
  constructor
  · rintro k k' hkk r ⟨q, hq, hr⟩
    refine ⟨q, hq, hr.trans_le (one_div_le_one_div_of_le (by positivity) ?_)⟩
    have : (k : ℝ) ≤ k' := by exact_mod_cast hkk
    linarith
  · filter_upwards [hg] with r hr
    have hc : Continuous fun s => ‖r.η s‖ := (N24_5.continuous_η_of_generated hr.gen).norm
    have ht := tendsto_norm_atTop_iff_cobounded.2 hr.trans
    obtain ⟨S, hS⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop (1 : ℝ)))
    obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max 0 S)).exists_isMinOn
      (nonempty_Icc.2 (le_max_left _ _)) hc.continuousOn
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.2 (hr.ne t₀))
    refine ⟨k, ?_⟩
    rintro ⟨q, hq, hlt⟩
    rw [Nat.cast_zero] at hq
    rcases le_or_gt (q : ℝ) (max 0 S) with hqS | hqS
    · exact absurd (isMinOn_iff.1 hmin q ⟨hq, hqS⟩) (not_le.2 (hlt.trans hk))
    · have h1 := hS q ((le_max_right _ _).trans hqS.le)
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
      linarith

/-- Dominated rays are uniformly large late. -/
theorem tail_far (h : UDom T Z Λ) (hZ : ∀ n, AEMeasurable (Z n) (T n)) (hg : ∀ᵐ r ∂Λ, Good b r)
    (hgZ : ∀ n, ∀ᵐ ω ∂T n, (Z n ω).generated) (M : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, T n {ω | ¬ ∀ t, (n : ℝ) ≤ t → M ≤ ‖(Z n ω).η t‖} ≤ ε := by
  suffices hS : Antitone (fun N : ℕ => lowAfter N M) ∧ ∀ᵐ y ∂Λ, ∃ k : ℕ, y ∉ lowAfter k M by
    obtain ⟨k₀, hk⟩ := h.small hZ (S := fun N => lowAfter N M) (fun k => measurableSet_lowAfter _ _) hS.1 hS.2 hε
    filter_upwards [eventually_ge_atTop k₀] with n hn
    refine (measure_mono_ae ?_).trans (hk n hn n)
    filter_upwards [hgZ n] with ω hω hnn
    by_contra hh
    exact hnn fun t ht => le_of_notMem_lowAfter hω hh ht
  constructor
  · rintro k k' hkk r ⟨q, hq, hr⟩
    exact ⟨q, (Nat.cast_le.2 hkk).trans hq, hr⟩
  · filter_upwards [hg] with r hr
    have ht := tendsto_norm_atTop_iff_cobounded.2 hr.trans
    obtain ⟨S, hS⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop M))
    obtain ⟨N, hN⟩ := exists_nat_ge S
    refine ⟨N, ?_⟩
    rintro ⟨q, hq, hlt⟩
    exact absurd (hS q (hN.trans hq)) (not_le.2 hlt)

end Tails

theorem sdist_pt_pole_le {z : ℂ} (hz : z ≠ 0) : sdist (pt z) pole ≤ π / ‖z‖ := by
  refine (sdist_le_pi_mul _ _).trans ?_
  change π * (1 / Real.sqrt (1 + ‖z‖ ^ 2)) ≤ _
  rw [mul_one_div]
  have hz' := norm_pos_iff.2 hz
  refine div_le_div_of_nonneg_left Real.pi_pos.le hz' ?_
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem sdist_far {z w : ℂ} {M : ℝ} (hM : 0 < M) (hz : M ≤ ‖z‖) (hw : M ≤ ‖w‖) :
    sdist (pt z) (pt w) ≤ 2 * π / M := by
  have h1 := sdist_pt_pole_le (norm_pos_iff.1 (hM.trans_le hz))
  have h2 := sdist_pt_pole_le (norm_pos_iff.1 (hM.trans_le hw))
  have h3 := sdist_triangle (pt z) pole (pt w)
  rw [sdist_comm pole] at h3
  have h4 : π / ‖z‖ ≤ π / M := div_le_div_of_nonneg_left Real.pi_pos.le hM hz
  have h5 : π / ‖w‖ ≤ π / M := div_le_div_of_nonneg_left Real.pi_pos.le hM hw
  have h6 : 2 * π / M = π / M + π / M := by ring
  linarith

/-- Rays near uniformly dominated rays have asymptotically dominated curves. -/
theorem asDom_rays [∀ n, IsProbabilityMeasure (T n)] {b b' : Prop} {Y Z : ℕ → Ω → PlaneRay}
    {Λ : Measure PlaneRay} [IsProbabilityMeasure Λ] (hY : ∀ n, AEMeasurable (Y n) (T n))
    (gY : ∀ n, ∀ᵐ ω ∂T n, Good b (Y n ω)) (gZ : ∀ n, ∀ᵐ ω ∂T n, Good b' (Z n ω)) (gΛ : ∀ᵐ r ∂Λ, Good b' r)
    (hU : UDom T Z Λ) (hnear : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop,
      T n {ω | ¬ ∀ t, sdist (pt ((Z n ω).η t)) (pt ((Y n ω).η t)) ≤ δ} ≤ ε) :
    AsDom (fun n => (T n).map fun ω => (Y n ω).path) (Λ.map PlaneRay.path) := by
  refine asDom_of_near (Z := fun n ω => (Z n ω).path) (fun n => ?_) ?_ ?_ ?_
  · exact (N24_5.measurable_pathM.comp_aemeasurable (hY n)).congr ((gY n).mono fun ω h => (path_eq_M h).symm)
  · intro ε hε
    obtain ⟨L, -, hL, h⟩ := tight_path gΛ ε hε
    exact ⟨L, subset_univ _, hL, h⟩
  · intro ε hε
    obtain ⟨c, hc, h⟩ := hU ε hε
    refine ⟨c, hc, fun n g hg hg1 => ?_⟩
    have h1 := h n (g ∘ N24_5.pathM) (hg.comp N24_5.measurable_pathM) fun _ => hg1 _
    rw [map_path gΛ, lintegral_map hg N24_5.measurable_pathM]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h1
    filter_upwards [gZ n] with ω hω
    simp only [Function.comp_apply, path_eq_M hω]
  · intro δ hδ ε hε
    obtain ⟨δ', hδ', hlt⟩ : ∃ δ' : ℝ, 0 < δ' ∧ ENNReal.ofReal δ' < δ := by
      obtain ⟨x, hx0, hxδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
      exact ⟨x, by exact_mod_cast hx0, by simpa using hxδ⟩
    filter_upwards [hnear δ' hδ' ε hε] with n hn
    refine (measure_mono_ae ?_).trans hn
    filter_upwards [gY n, gZ n] with ω h1 h2 h3 h4
    have h5 := path_dist h2 h1 hδ'.le h4
    have h6 : δ ≤ edist (Z n ω).path (Y n ω).path := h3
    rw [edist_dist] at h6
    exact absurd (h6.trans (ENNReal.ofReal_le_ofReal h5)) (not_le.2 hlt)

end IGBlueprint.Lib.N73_1Fin
