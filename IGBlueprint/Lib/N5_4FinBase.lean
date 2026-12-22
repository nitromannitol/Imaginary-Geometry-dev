import IGBlueprint.Lib.N5_4FinSample
import IGBlueprint.S02Path
import IGBlueprint.Lib.N4_6Ident
import IGBlueprint.Lib.N9_2Flow

/-!
# Node 5.4: the landing for one mark

`base_land`: for the chordal law of one mark of weight `r ∈ (crit k, avoid k)` at `1` there are
`ε, R` such that with positive probability the curve lands in `[1 + 8 ε, R]`, with its part up to
the landing in the half-disk of radius `R` and off the disk of radius `8 ε` about the mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_4Fin

open IGBlueprint

/-- The closed half-disk of radius `R` without the disk of radius `8 ε` about `1`. -/
def ann (ε R : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ‖z‖ ≤ R ∧ 8 * ε ≤ ‖z - 1‖}

theorem isCompact_ann (ε R : ℝ) : IsCompact (ann ε R) := by
  refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset ?_ fun z hz => by
    simpa using hz.2.1
  exact (isClosed_le continuous_const Complex.continuous_im).inter
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))

/-- **The chordal law of a landing, on a run.** -/
theorem chordal_land_runs {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready) {e : Experiment}
    {X : e.space → Stage} (hR : Runs k w e.law X) {J : Set ℝ}
    {F : Set ℂ} (hJ : IsCompact J) (hJne : J.Nonempty) (hJ0 : (0 : ℝ) ∉ J) (hF : IsCompact F) :
    chordal k w (Land J F) = e.law {ω | SLand J F (X ω)} := by
  have h0 : ∀ᵐ c ∂chordal k w, c.run 0 = pt 0 :=
    (N4_5ZY.ae_rooted_noPole hk hw).mono fun c hc => hc.1
  have hnull := nullMeasurableSet_land hJ hJne hJ0 hF h0
  have hp : Measurable fun ω => Curve.ofRaw (PathMeasurable.raw (X ω)) :=
    PathMeasurable.measurable_path'.comp hR.1
  rw [N6_3.chordal_eq_raw hk.1 hw.1 hR] at hnull ⊢
  rw [Measure.map_apply₀ hp.aemeasurable hnull]
  refine measure_congr ?_
  filter_upwards [N9_2Flow.ae_driver hR] with ω hω
  refine propext ?_
  show Curve.ofRaw (PathMeasurable.raw (X ω)) ∈ Land J F ↔ SLand J F (X ω)
  rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hω.1)]
  exact path_mem_land hω.1

/-- A trace that lands beyond `1` before which `1` is exposed lands in one of the annuli. -/
theorem exists_sland {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) (hex : ∀ v < t, a.toDrive.exposed 1 v)
    (him : (a.η t).im = 0) (hre : 1 < (a.η t).re) :
    ∃ n : ℕ, SLand (Icc (1 + 8 * (1 / ((n : ℝ) + 9))) ((n : ℝ) + 2))
      (ann (1 / ((n : ℝ) + 9)) ((n : ℝ) + 2)) a := by
  have hηt : a.η t = (((a.η t).re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using him)
  have hc : Continuous a.η := (PathMeasurable.good_of_generated hg).1
  have hne : ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < ‖a.η s - 1‖ := by
    intro s hs
    rw [norm_pos_iff, sub_ne_zero]
    rcases hs.2.lt_or_eq with h | h
    · have := eta_ne_of_alive (z := ((1 : ℝ) : ℂ)) hg hW hW0
        (lt_of_lt_of_le (by exact_mod_cast h) ht) (hex s h)
      simpa using this
    · subst h
      intro h1
      rw [h1] at hre
      simp at hre
  have hne0 : (Icc (0 : ℝ≥0) t).Nonempty := ⟨t, right_mem_Icc.2 (by simp)⟩
  have hc1 : ContinuousOn (fun s => ‖a.η s - 1‖) (Icc (0 : ℝ≥0) t) :=
    ((hc.sub continuous_const).norm).continuousOn
  obtain ⟨s₁, h₁, hs₁⟩ := isCompact_Icc.exists_isMinOn hne0 hc1
  obtain ⟨s₂, h₂, hs₂⟩ := isCompact_Icc.exists_isMaxOn hne0 (hc.norm.continuousOn)
  have hm := hne s₁ h₁
  obtain ⟨n, hn⟩ := exists_nat_ge (max (8 / ‖a.η s₁ - 1‖) ‖a.η s₂‖)
  have hn1 := (div_le_iff₀ hm).1 ((le_max_left _ _).trans hn)
  have hn2 := (le_max_right _ _).trans hn
  have hn9 : (0 : ℝ) < (n : ℝ) + 9 := by positivity
  have hbd : ∀ s ≤ t, 8 * (1 / ((n : ℝ) + 9)) ≤ ‖a.η s - 1‖ ∧ ‖a.η s‖ ≤ (n : ℝ) + 2 := by
    intro s hs
    have h1 : ‖a.η s₁ - 1‖ ≤ ‖a.η s - 1‖ := hs₁ (⟨by simp, hs⟩ : s ∈ Icc (0 : ℝ≥0) t)
    have h2 : ‖a.η s‖ ≤ ‖a.η s₂‖ := hs₂ (⟨by simp, hs⟩ : s ∈ Icc (0 : ℝ≥0) t)
    refine ⟨le_trans ?_ h1, by linarith⟩
    rw [mul_one_div, div_le_iff₀ hn9]
    nlinarith
  have hre' : ‖a.η t - 1‖ = (a.η t).re - 1 := by
    rw [hηt, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      Complex.ofReal_re, abs_of_pos (by linarith)]
  have hre2 : ‖a.η t‖ = (a.η t).re := by
    rw [hηt, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, abs_of_pos (by linarith)]
  refine ⟨n, t, ht, ⟨(a.η t).re, ⟨?_, ?_⟩, hηt⟩, fun s hs => ⟨?_, (hbd s hs).2, (hbd s hs).1⟩⟩
  · linarith [(hbd t le_rfl).1]
  · linarith [(hbd t le_rfl).2]
  · exact hg.2.1 s ((by exact_mod_cast hs : (s : ℝ≥0∞) ≤ t).trans ht)

/-- **The landing for one mark.** -/
theorem base_land {k r : ℝ} (hk : flowing k) (hr : r ∈ Ioo (crit k) (avoid k)) :
    ∃ ε R : ℝ, 0 < ε ∧ 8 * ε < 1 ∧ 2 ≤ R ∧
      0 < chordal k (Word.one .right 1 r) (Land (Icc (1 + 8 * ε) R) (ann ε R)) := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hw : (Word.one .right 1 r).ready := by
    refine (N4_6.ready_of_away (N2_4.ordered_one zero_le_one) fun s p hp => ?_).1
    cases s
    · simp [N2_4.w1, Word.atSide, Side.select] at hp
    · have : p = (1, r) := by simpa [N2_4.w1, Word.atSide, Word.one, Side.select] using hp
      rw [this]; exact one_ne_zero
  obtain ⟨e, X, hR, hXa, hlaw₀⟩ : IsStageLaw k (Word.one .right 1 r) (stageLaw k (Word.one .right 1 r)) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
  have hlaw : e.law.map X = stageLaw k (Word.one .right 1 r) := hlaw₀
  have hprob : IsProbabilityMeasure e.law := hR.2.1.choose_spec.choose_spec.1
  have h2 := Lib.N2_4Swallow.conj2 k r 1 hk.1 one_pos hr.2
  obtain ⟨h4p, f, -, -, h4⟩ :=
    Lib.N2_4Law.conj4_of_cdf hk.1 one_pos hr.1 hr.2 (Lib.N2_4.exposure_cdf hk.1 one_pos hr.1 hr.2)
  set ν := stageLaw k (Word.one .right 1 r) with hν
  set l : Stage → ℝ := fun a => (a.η (sInf {t | a.toDrive.contact .right 0 t})).re with hl
  have hlm : AEMeasurable l ν := by
    by_contra hcon
    have hν0 : ν ≠ 0 := by
      intro h0
      rw [h0, Measure.map_zero] at h4p
      exact h4p.ne_zero _ rfl
    obtain ⟨y, hy⟩ : ∃ y : ℝ, ν.map l = Measure.dirac y := by
      simp only [Measure.map_of_not_aemeasurable_of_ne_zero hcon hν0]
      exact ⟨_, rfl⟩
    have h1 : (ν.map l) {y} = 1 := by rw [hy]; simp
    rw [h4] at h1
    have h3 : (volume.restrict (Ioi (1 : ℝ))) {y} = 0 := by simp
    have h6 : weight (volume.restrict (Ioi (1 : ℝ))) f {y} = 0 :=
      withDensity_absolutelyContinuous _ _ h3
    rw [h6] at h1
    exact zero_ne_one h1
  have h5 : ∀ᵐ a ∂ν, 1 < l a := by
    refine ae_of_ae_map hlm (p := fun x => (1 : ℝ) < x) ?_
    rw [h4]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  rw [← hlaw] at h2 h5
  have h6 : ∀ᵐ ω ∂e.law, ∃ n : ℕ, SLand (Icc (1 + 8 * (1 / ((n : ℝ) + 9))) ((n : ℝ) + 2))
      (ann (1 / ((n : ℝ) + 9)) ((n : ℝ) + 2)) (X ω) := by
    filter_upwards [ae_of_ae_map hXa h2, ae_of_ae_map hXa h5, N9_2Flow.ae_driver hR]
      with ω ⟨t, hc, hsw, him⟩ hre hg
    have hre' : 1 < ((X ω).η t).re := by
      rw [← N2_4Swallow.landing_eq hc]; exact hre
    exact exists_sland hg.1 hg.2.1 hg.2.2 hc.1 hsw.2.2.2 him hre'
  by_contra hcon
  push Not at hcon
  have h7 : ∀ n : ℕ, e.law {ω | SLand (Icc (1 + 8 * (1 / ((n : ℝ) + 9))) ((n : ℝ) + 2))
      (ann (1 / ((n : ℝ) + 9)) ((n : ℝ) + 2)) (X ω)} = 0 := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 9 := by positivity
    have h8 : 8 * (1 / ((n : ℝ) + 9)) < 1 := by
      rw [mul_one_div, div_lt_one hn]; linarith [n.cast_nonneg (α := ℝ)]
    rw [← chordal_land_runs hk' hw hR isCompact_Icc
      (nonempty_Icc.2 (by linarith [n.cast_nonneg (α := ℝ)]))
      (fun h => by have := h.1; have : 0 < 8 * (1 / ((n : ℝ) + 9)) := by positivity
                   linarith) (isCompact_ann _ _)]
    exact le_antisymm (hcon _ _ (by positivity) h8 (by linarith [n.cast_nonneg (α := ℝ)]))
      (by simp)
  have h9 : ∀ᵐ ω ∂e.law, False := by
    filter_upwards [h6, ae_all_iff.2 fun n => (measure_eq_zero_iff_ae_notMem.1 (h7 n))] with ω h h'
    obtain ⟨n, hn⟩ := h
    exact h' n hn
  rw [ae_iff] at h9
  simp at h9

end IGBlueprint.Lib.N5_4Fin
