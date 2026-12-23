import IGBlueprint.Lib.N40_1FinMean
import IGBlueprint.Lib.N40_1FinOne
import IGBlueprint.Lib.N4_1AdaptTime

/-!
# Node 40.1: the tested laws of two near words

`lam_sub_le`: if the history event `E` keeps the trace off the boxes of a comparison `(L, w, v, δ)`,
the tested laws `Lam` of `w` and `v` on `E` differ by at most
`√(exp e - 1) + |m_w(φ) - m_v(φ)| + √(G(φ,φ)) √e` with `e = eng q w v δ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N6_1
open IGBlueprint.Lib.N2_2Integrand (goodSet filt meanD)
open InteractingSLE.Girsanov (girsanovProcess drift quadInt)

theorem charGaussian_sub_le {m m' v : ℝ} (hv : 0 ≤ v) :
    ‖charGaussian m v - charGaussian m' v‖ ≤ |m - m'| := by
  have e : ∀ x : ℝ, charGaussian x v = cexp (((x : ℝ) : ℂ) * I) * cexp (-((v / 2 : ℝ) : ℂ)) :=
    fun x => by
      rw [charGaussian, ← Complex.exp_add]
      congr 1
      push_cast
      ring
  rw [e, e, ← sub_mul, norm_mul]
  have h1 : ‖cexp (-((v / 2 : ℝ) : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simp only [neg_re, ofReal_re]
    linarith
  have h2 : ‖cexp (((m : ℝ) : ℂ) * I) - cexp (((m' : ℝ) : ℂ) * I)‖ ≤ |m - m'| := by
    have e2 : cexp (((m : ℝ) : ℂ) * I) - cexp (((m' : ℝ) : ℂ) * I) =
        cexp (((m' : ℝ) : ℂ) * I) * (cexp (I * (((m - m' : ℝ)) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      congr 2
      push_cast
      ring
    rw [e2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  calc _ ≤ |m - m'| * 1 := mul_le_mul h2 h1 (norm_nonneg _) (abs_nonneg _)
    _ = _ := mul_one _

theorem integrand_eq {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Stage} {ω : Ω}
    (hω : ω ∈ goodSet P X) (φ : HTest) {u : ℝ} (hu : 0 ≤ u) :
    against (chordPoisson (X ω).toDrive u.toNNReal) φ = N2_2Integrand.integrand P X φ ω u :=
  N2_2Integrand.against_chordPoisson_eq X (goodSet P X) hω hu φ

theorem chordPoisson_congr {a a' : Drive} (ha : Continuous a.W) (ha' : Continuous a'.W) {s : ℝ≥0}
    (hW : ∀ r ≤ s, a'.W r = a.W r) (h : (s : ℝ≥0∞) < a.life) (h' : (s : ℝ≥0∞) < a'.life) :
    chordPoisson a' s = chordPoisson a s := by
  funext z
  unfold chordPoisson
  rw [N4_1Adapt.hull_congr ha' ha hW, N4_1Adapt.centered_congr hW]
  have h2 : ((s : ℝ≥0∞) < a'.life ∧ z ∈ IGBlueprint.H \ a.hull s) ↔
      ((s : ℝ≥0∞) < a.life ∧ z ∈ IGBlueprint.H \ a.hull s) :=
    and_congr_left' (iff_of_true h' h)
  by_cases h3 : (s : ℝ≥0∞) < a.life ∧ z ∈ IGBlueprint.H \ a.hull s
  · rw [ite_eq_left h3, ite_eq_left (h2.2 h3)]
  · rw [ite_eq_right h3, ite_eq_right fun h4 => h3 (h2.1 h4)]

theorem setIntegral_weight_sub_le {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : Ω → ℝ} (hDm : Measurable D) (hD0 : ∀ ω, 0 ≤ D ω)
    (hDi : Integrable D P) (hD1 : ∫ ω, D ω ∂P = 1) (hD2 : Integrable (fun ω => D ω ^ 2) P) {g : Ω → ℂ}
    (hg : Measurable g) (hgb : ∀ ω, ‖g ω‖ ≤ 1) {A : Set Ω} (hA : MeasurableSet A) :
    ‖∫ ω in A, g ω ∂P - ∫ ω in A, g ω ∂(weight P D)‖ ≤ √(∫ ω, D ω ^ 2 ∂P - 1) := by
  have hf : Integrable (fun x => 1 - D x) P := (integrable_const 1).sub hDi
  have hf2 : Integrable (fun x => (1 - D x) ^ 2) P := by
    have h := ((integrable_const (1 : ℝ)).sub (hDi.const_mul 2)).add hD2
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hsq : ∫ x, (1 - D x) ^ 2 ∂P = ∫ x, D x ^ 2 ∂P - 1 := by
    have e : (fun x => (1 - D x) ^ 2) = fun x => (1 - 2 * D x) + D x ^ 2 := by
      funext x; ring
    rw [e, integral_add (f := fun x => 1 - 2 * D x) ((integrable_const 1).sub (hDi.const_mul 2))
      hD2, integral_sub (f := fun _ => (1 : ℝ)) (g := fun x => 2 * D x) (integrable_const 1)
      (hDi.const_mul 2), integral_const_mul, hD1]
    simp
    ring
  have hL1 : ∫ x, |1 - D x| ∂P ≤ √(∫ x, D x ^ 2 ∂P - 1) := by
    rw [← hsq]
    have h := Real.abs_le_sqrt (sq_integral_abs_le P hf.aestronglyMeasurable hf2)
    rwa [abs_of_nonneg (integral_nonneg fun x => abs_nonneg _)] at h
  have hgi : Integrable g P := (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable
    (ae_of_all _ hgb)
  have hDg : Integrable (fun x => (D x : ℂ) * g x) P := by
    refine hDi.mono' ((measurable_ofReal.comp hDm).mul hg).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (hD0 x)]
    exact mul_le_of_le_one_right (hD0 x) (hgb x)
  have e1 : ∫ ω in A, g ω ∂(weight P D) = ∫ ω in A, (D ω : ℂ) * g ω ∂P := by
    rw [weight, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      hDm.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hA]
    refine setIntegral_congr_fun hA fun x _ => ?_
    simp only [ENNReal.toReal_ofReal (hD0 x), real_smul]
  rw [e1, ← integral_sub hgi.integrableOn hDg.integrableOn]
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ hL1)
  refine (setIntegral_mono_on (hgi.sub hDg).norm.integrableOn hf.abs.integrableOn hA
    fun x _ => ?_).trans (setIntegral_le_integral hf.abs (ae_of_all _ fun x => abs_nonneg _))
  have e2 : g x - (D x : ℂ) * g x = ((1 - D x : ℝ) : ℂ) * g x := by push_cast; ring
  show ‖g x - (D x : ℂ) * g x‖ ≤ _
  rw [e2, norm_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hgb x)

theorem interval_of_sq {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {θ : ℝ≥0 → Ω → ℝ} (hp : IsStronglyProgressive F θ) {ω : Ω}
    (h : ∀ t : ℝ, IntervalIntegrable (fun u : ℝ => θ u.toNNReal ω ^ 2) volume 0 t) (t : ℝ) :
    IntervalIntegrable (fun u : ℝ => θ u.toNNReal ω) volume 0 t := by
  have hm := InteractingSLE.Girsanov.measurable_time_of_progressive hp ω
  refine ((h t).add (intervalIntegrable_const (c := (1 : ℝ)))).mono_fun
    hm.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  refine le_trans (?_ : _ ≤ θ u.toNNReal ω ^ 2 + 1) (le_abs_self _)
  show |θ u.toNNReal ω| ≤ θ u.toNNReal ω ^ 2 + 1
  nlinarith [sq_abs (θ u.toNNReal ω), sq_nonneg (|θ u.toNNReal ω| - 1), abs_nonneg (θ u.toNNReal ω)]

variable {q : ℝ} {L : Boxes} {w v : Word} {δ : ℝ}

/-- Histories in `E` keep the trace off the boxes `L` up to `t`. -/
def KeepsOff (L : Boxes) (t : ℝ≥0) (E : Set Hst) : Prop :=
  ∀ c : Stage, Continuous c.η → c.generated → hist t c ∈ E → ∀ s ≤ t, pt (c.η s) ∉ L.union

/-- **The tested laws of two near words.** -/
theorem lam_sub_le (hq : 0 < q) (h : L.comparison w v δ) {t : ℝ≥0} {E : Set Hst}
    (hEm : MeasurableSet E) (hE : KeepsOff L t E) (φ : HTest) :
    ‖Lam q w t E φ - Lam q v t E φ‖ ≤ √(Real.exp (eng q w v δ) - 1) +
      (|meanD w q φ - meanD v q φ| +
        √(greenCov (points hWin) φ φ) * √(eng q w v δ)) := by
  have hwo : w.ordered := h.2.2.2.1.1
  have hvo : v.ordered := h.2.2.2.2.1.1
  obtain ⟨Ω, mΩ, P, D, F, F', X, Y, B, θ, T⟩ := exists_twin hq h
  have hP := T.prob
  have hQ : IsProbabilityMeasure (weight P D) := T.gY.evol.1
  have hQP : weight P D ≪ P := withDensity_absolutelyContinuous _ _
  obtain ⟨J, V, hJm, hVm, hV0, hV, hJt, hJ⟩ := lam_eq hq hwo T.gX t hEm φ
  obtain ⟨J', V', hJm', hVm', hV0', hV', hJt', hJ'⟩ := lam_eq hq hvo T.gY t hEm φ
  set c := √(greenCov (points hWin) φ φ) * √(eng q w v δ) with hc
  -- the limits differ by at most `c` on the event
  obtain ⟨u, hu, hua⟩ := hJt.exists_seq_tendsto_ae
  have hJt2 : TendstoInMeasure (weight P D)
      (fun n => predictableSum (fun ω t => against (chordPoisson (Y ω).toDrive t) φ)
        (girsanovProcess B θ) (fun ω => ((stopL t Y ω : ℝ≥0) : ℝ≥0∞)) (u n)) atTop J' :=
    fun ε hε => (hJt' ε hε).comp hu.tendsto_atTop
  obtain ⟨u', hu', hua'⟩ := hJt2.exists_seq_tendsto_ae
  have hEv := N4_1Kernel.ev_of_good T.gX
  have hgood : ∀ᵐ ω ∂P, ω ∈ goodSet P X :=
    measure_eq_zero_iff_ae_notMem.1 (N4_1Diff.goodSet_spec hEv).2.1 |>.mono fun ω hω => by
      simpa using hω
  have hsame : ∀ᵐ ω ∂(weight P D), (Y ω ∈ Alv t E ↔ X ω ∈ Alv t E) ∧ (X ω ∈ Alv t E →
      (X ω).track t = (Y ω).track t ∧ |J' ω - J ω| ≤ c) := by
    filter_upwards [T.pair, hQP.ae_le hgood, hQP.ae_le hua, hua'] with ω ⟨T₀, hp⟩ hg h1 h2
    have hiff := hist_iff hq h hp hE
    refine ⟨hiff, fun hX => ?_⟩
    have hU := hE (X ω) hp.hη hp.hg hX.2
    have hh := hist_right hq h hp hX.1 hU
    have hY := hiff.2 hX
    refine ⟨?_, ?_⟩
    · ext z
      simp only [Stage.track]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s, hs, (hh s hs.2).2⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s, hs, (hh s hs.2).2.symm⟩
    · have key : ∀ n, |predictableSum (fun ω t => against (chordPoisson (Y ω).toDrive t) φ)
          (girsanovProcess B θ) (fun ω => ((stopL t Y ω : ℝ≥0) : ℝ≥0∞)) n ω -
          predictableSum (fun ω t => against (chordPoisson (X ω).toDrive t) φ) B
            (fun ω => ((stopL t X ω : ℝ≥0) : ℝ≥0∞)) n ω| ≤ c := fun n =>
        sums_sub_le (p := fun ω t => against (chordPoisson (X ω).toDrive t) φ)
          (p' := fun ω t => against (chordPoisson (Y ω).toDrive t) φ) (B := B) (θ := θ)
          (τ := fun ω => ((stopL t X ω : ℝ≥0) : ℝ≥0∞))
          (τ' := fun ω => ((stopL t Y ω : ℝ≥0) : ℝ≥0∞)) (ω := ω) (t := t)
          (g := N2_2Integrand.integrand P X φ ω)
          (congrArg _ (stopL_of_lt hX.1)) (congrArg _ (stopL_of_lt hY.1))
          (fun s hs => congrArg (fun f => against f φ) (chordPoisson_congr (T.cX ω).1 (T.cY ω).1
            (fun r hr => (hh r (hr.trans hs)).1)
            (lt_of_le_of_lt (by exact_mod_cast hs) hX.1)
            (lt_of_le_of_lt (by exact_mod_cast hs) hY.1)))
          (fun r hr => integrand_eq hg φ hr) ((N4_1Diff.isIntegrand_coupling hEv φ).memLp ω)
          ((N4_1Diff.isIntegrand_coupling hEv φ).bound ω) (interval_of_sq T.θp (T.θi ω)) (T.θi ω)
          (T.θe ω) n
      exact le_of_tendsto ((h2.sub (h1.comp hu'.tendsto_atTop)).abs) (Eventually.of_forall
        fun n => key (u (u' n)))
  have hEX := T.gX.meas (measurableSet_Alv t hEm)
  have hEY := T.gY.meas (measurableSet_Alv t hEm)
  set g : Ω → ℂ := fun ω => charGaussian (meanD w q φ - J ω) (V ω) with hg
  set g' : Ω → ℂ := fun ω => charGaussian (meanD v q φ - J' ω) (V' ω) with hg'
  have hgm : Measurable g := N4_1Kernel.continuous_charGaussian.measurable.comp
    ((hJm.const_sub _).prodMk hVm)
  have hgm' : Measurable g' := N4_1Kernel.continuous_charGaussian.measurable.comp
    ((hJm'.const_sub _).prodMk hVm')
  have hgb : ∀ ω, ‖g ω‖ ≤ 1 := fun ω => N4_1Kernel.norm_charGaussian_le (hV0 ω)
  have hgb' : ∀ ω, ‖g' ω‖ ≤ 1 := fun ω => N4_1Kernel.norm_charGaussian_le (hV0' ω)
  have hc0 : 0 ≤ |meanD w q φ - meanD v q φ| + c := by positivity
  have h1 := setIntegral_weight_sub_le T.Dm T.D0 T.Di T.D1 T.D2i hgm hgb hEX
  have h2 : ‖∫ ω in {ω | X ω ∈ Alv t E}, g ω ∂(weight P D) -
      ∫ ω in {ω | Y ω ∈ Alv t E}, g' ω ∂(weight P D)‖ ≤ |meanD w q φ - meanD v q φ| + c := by
    have e : ∫ ω in {ω | Y ω ∈ Alv t E}, g' ω ∂(weight P D) =
        ∫ ω in {ω | X ω ∈ Alv t E}, g' ω ∂(weight P D) := by
      refine setIntegral_congr_set ?_
      filter_upwards [hsame] with ω hω using propext hω.1
    have hi : ∀ {f : Ω → ℂ}, Measurable f → (∀ ω, ‖f ω‖ ≤ 1) → Integrable f (weight P D) :=
      fun hf hb => (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ hb)
    rw [e, ← integral_sub (hi hgm hgb).integrableOn (hi hgm' hgb').integrableOn]
    have h3 := norm_setIntegral_le_of_norm_le_const_ae' (μ := weight P D)
      (s := {ω | X ω ∈ Alv t E}) (f := fun ω => g ω - g' ω)
      (C := |meanD w q φ - meanD v q φ| + c) (measure_lt_top _ _) ?_
    · refine h3.trans (mul_le_of_le_one_right hc0 measureReal_le_one)
    · filter_upwards [hsame, hQP.ae_le hV, hV'] with ω h4 h5 h6 hX
      obtain ⟨h7, h8⟩ := h4.2 hX
      have hVV : V' ω = V ω := by rw [h5 hX, h6 (h4.1.2 hX), h7]
      show ‖charGaussian _ _ - charGaussian _ _‖ ≤ _
      rw [hVV]
      refine (charGaussian_sub_le (hV0 ω)).trans ?_
      have e3 : meanD w q φ - J ω - (meanD v q φ - J' ω) =
          (meanD w q φ - meanD v q φ) + (J' ω - J ω) := by ring
      rw [e3]
      exact (abs_add_le _ _).trans (add_le_add_right h8 _)
  rw [hJ, hJ']
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∫ ω in {ω | X ω ∈ Alv t E}, g ω ∂(weight P D)) _).trans (add_le_add (h1.trans ?_) h2)
  exact Real.sqrt_le_sqrt (sub_le_sub_right T.D2 1)

end IGBlueprint.Lib.N40_1Fin
