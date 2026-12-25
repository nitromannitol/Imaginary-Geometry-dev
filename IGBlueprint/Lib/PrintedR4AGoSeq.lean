import Mathlib

/-!
# Conditional expectations under converging densities
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.R4A

variable {Ω : Type*} {G m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- Nonnegative functions converging almost everywhere with converging integrals converge in
mean. -/
theorem tendsto_integral_abs_sub_of_nonneg {D : ℕ → Ω → ℝ} {E : Ω → ℝ}
    (hD : ∀ n, Integrable (D n) P) (hE : Integrable E P) (hD0 : ∀ n o, 0 ≤ D n o)
    (hE0 : ∀ o, 0 ≤ E o) (hae : ∀ᵐ o ∂P, Tendsto (fun n => D n o) atTop (𝓝 (E o)))
    (hint : Tendsto (fun n => ∫ o, D n o ∂P) atTop (𝓝 (∫ o, E o ∂P))) :
    Tendsto (fun n => ∫ o, |D n o - E o| ∂P) atTop (𝓝 0) := by
  have hm : ∀ n, Integrable (fun o => max (E o - D n o) 0) P := fun n => (hE.sub (hD n)).pos_part
  have h1 : Tendsto (fun n => ∫ o, max (E o - D n o) 0 ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun n o => max (E o - D n o) 0) (f := fun _ => (0 : ℝ)) E
      (fun n => (hm n).aestronglyMeasurable) hE (fun n => Eventually.of_forall fun o => ?_) ?_
    · simpa using this
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [hD0 n o]) (hE0 o)
    · filter_upwards [hae] with o ho
      have := ((tendsto_const_nhds (x := E o)).sub ho).max (tendsto_const_nhds (x := (0 : ℝ)))
      simpa using this
  have e : ∀ n, ∫ o, |D n o - E o| ∂P
      = (∫ o, D n o ∂P - ∫ o, E o ∂P) + 2 * ∫ o, max (E o - D n o) 0 ∂P := fun n => by
    rw [← integral_sub (hD n) hE, ← integral_const_mul,
      ← integral_add (f := fun o => D n o - E o) ((hD n).sub hE) ((hm n).const_mul 2)]
    refine integral_congr_ae (Eventually.of_forall fun o => ?_)
    show |D n o - E o| = (D n o - E o) + 2 * max (E o - D n o) 0
    rcases le_total (E o) (D n o) with h | h
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
  simp_rw [e]
  simpa using (hint.sub_const (∫ o, E o ∂P)).add (h1.const_mul 2)

/-- Conditional expectations of a bounded function under densities converging in mean. -/
theorem condExp_withDensity_of_tendsto [IsFiniteMeasure P] (hG : G ≤ m0)
    {D : ℕ → Ω → ℝ} {E : Ω → ℝ} (hDm : ∀ n, Measurable (D n)) (hEm : Measurable E)
    (hD : ∀ n, Integrable (D n) P) (hE : Integrable E P) (hD0 : ∀ n o, 0 < D n o)
    (hE0 : ∀ o, 0 ≤ E o) (hL : Tendsto (fun n => ∫ o, |D n o - E o| ∂P) atTop (𝓝 0))
    {f : Ω → ℂ} (hf : Measurable f) (hfb : ∀ o, ‖f o‖ ≤ 1)
    {K : ℕ → Ω → ℂ} {H : Ω → ℂ} (hKb : ∀ n, ∀ᵐ o ∂P, ‖K n o‖ ≤ 1)
    (hce : ∀ n, (P.withDensity fun o => ENNReal.ofReal (D n o))[f | G]
      =ᵐ[P.withDensity fun o => ENNReal.ofReal (D n o)] K n)
    (hK : ∀ᵐ o ∂P, Tendsto (fun n => K n o) atTop (𝓝 (H o))) :
    (P.withDensity fun o => ENNReal.ofReal (E o))[f | G]
      =ᵐ[P.withDensity fun o => ENNReal.ofReal (E o)] H := by
  set Q : Measure Ω := P.withDensity fun o => ENNReal.ofReal (E o) with hQ
  set Qn : ℕ → Measure Ω := fun n => P.withDensity fun o => ENNReal.ofReal (D n o) with hQn
  have hfin : ∀ {F : Ω → ℝ}, Integrable F P →
      IsFiniteMeasure (P.withDensity fun o => ENNReal.ofReal (F o)) := fun hF =>
    isFiniteMeasure_withDensity_ofReal hF.hasFiniteIntegral
  have : IsFiniteMeasure Q := hfin hE
  have : ∀ n, IsFiniteMeasure (Qn n) := fun n => hfin (hD n)
  have hPQ : ∀ n, P ≪ Qn n := fun n =>
    withDensity_absolutelyContinuous' (hDm n).ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun o => (ENNReal.ofReal_pos.2 (hD0 n o)).ne')
  set g : ℕ → Ω → ℂ := fun n => (Qn n)[f | G] with hg
  have hgm : ∀ n, Measurable[G] (g n) := fun n => stronglyMeasurable_condExp.measurable
  have hgK : ∀ᵐ o ∂P, ∀ n, g n o = K n o :=
    ae_all_iff.2 fun n => (hPQ n).ae_le (hce n)
  -- a version of the limit measurable for the conditioning σ-algebra
  set H' : Ω → ℂ := fun o =>
    ((limsup (fun n => (g n o).re) atTop : ℝ) : ℂ)
      + (limsup (fun n => (g n o).im) atTop : ℝ) * I with hH'
  have hH'm : Measurable[G] H' := by
    have h1 : Measurable[G] fun o => limsup (fun n => (g n o).re) atTop :=
      Measurable.limsup fun n => Complex.measurable_re.comp (hgm n)
    have h2 : Measurable[G] fun o => limsup (fun n => (g n o).im) atTop :=
      Measurable.limsup fun n => Complex.measurable_im.comp (hgm n)
    exact (Complex.measurable_ofReal.comp h1).add
      ((Complex.measurable_ofReal.comp h2).mul_const _)
  have hgH : ∀ᵐ o ∂P, Tendsto (fun n => g n o) atTop (𝓝 (H o)) ∧ H' o = H o ∧ ‖H o‖ ≤ 1 := by
    filter_upwards [hgK, hK, ae_all_iff.2 hKb] with o h1 h2 h3
    have h4 : Tendsto (fun n => g n o) atTop (𝓝 (H o)) := h2.congr fun n => (h1 n).symm
    refine ⟨h4, ?_, le_of_tendsto' h2.norm h3⟩
    have hre := ((Complex.continuous_re.tendsto _).comp h4).limsup_eq
    have him := ((Complex.continuous_im.tendsto _).comp h4).limsup_eq
    simp only [Function.comp_def] at hre him
    simp only [hH', hre, him, Complex.re_add_im]
  have hH'b : ∀ᵐ o ∂P, ‖H' o‖ ≤ 1 := hgH.mono fun o h => h.2.1 ▸ h.2.2
  have hH'm0 : Measurable H' := hH'm.mono hG le_rfl
  -- the integrals against the densities
  have hset : ∀ (F : Ω → ℝ), Measurable F → (∀ o, 0 ≤ F o) → ∀ (u : Ω → ℂ) (s : Set Ω),
      MeasurableSet s → ∫ o in s, u o ∂(P.withDensity fun o => ENNReal.ofReal (F o))
        = ∫ o in s, F o • u o ∂P := fun F hF hF0 u s hs => by
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hF.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) u hs]
    simp only [ENNReal.toReal_ofReal (hF0 _)]
  have hbi : ∀ {F : Ω → ℝ}, Integrable F P → ∀ {u : Ω → ℂ}, AEStronglyMeasurable u P →
      (∀ᵐ o ∂P, ‖u o‖ ≤ 1) → Integrable (fun o => F o • u o) P := fun {F} hF {u} hu hb => by
    refine hF.norm.mono' (hF.aestronglyMeasurable.smul hu) (hb.mono fun o ho => ?_)
    show ‖F o • u o‖ ≤ ‖F o‖
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) ho
  have hdiff : ∀ (u : ℕ → Ω → ℂ) (s : Set Ω), (∀ n, AEStronglyMeasurable (u n) P) →
      (∀ n, ∀ᵐ o ∂P, ‖u n o‖ ≤ 1) →
      Tendsto (fun n => ∫ o in s, (D n o - E o) • u n o ∂P) atTop (𝓝 0) := by
    intro u s hu hb
    refine squeeze_zero_norm (fun n => ?_) hL
    have hi : Integrable (fun o => |D n o - E o|) P := ((hD n).sub hE).abs
    refine (norm_integral_le_of_norm_le hi.restrict (ae_restrict_of_ae ?_)).trans
      (setIntegral_le_integral hi (Eventually.of_forall fun o => abs_nonneg _))
    filter_upwards [hb n] with o ho
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ho
  refine (ae_eq_condExp_of_forall_setIntegral_eq (μ := Q) hG (g := H') ?_ (fun s _ _ => ?_)
    (fun s hs _ => ?_) hH'm.stronglyMeasurable.aestronglyMeasurable).symm.trans
    ((withDensity_absolutelyContinuous P _).ae_le (hgH.mono fun o h => h.2.1))
  · exact Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hfb)
  · refine (Integrable.of_bound hH'm0.aestronglyMeasurable 1 ?_).integrableOn
    exact (withDensity_absolutelyContinuous P _).ae_le hH'b
  have hs0 : MeasurableSet s := hG s hs
  have hgb : ∀ n, ∀ᵐ o ∂P, ‖g n o‖ ≤ 1 := fun n => by
    filter_upwards [hgK, hKb n] with o h1 h2 using h1 n ▸ h2
  have hgae : ∀ n, AEStronglyMeasurable (g n) P := fun n =>
    ((hgm n).mono hG le_rfl).aestronglyMeasurable
  have hfae : AEStronglyMeasurable f P := hf.aestronglyMeasurable
  have hfb' : ∀ᵐ o ∂P, ‖f o‖ ≤ 1 := Eventually.of_forall hfb
  have hn : ∀ n, ∫ o in s, D n o • g n o ∂P = ∫ o in s, D n o • f o ∂P := fun n => by
    rw [← hset (D n) (hDm n) (fun o => (hD0 n o).le) (g n) s hs0,
      ← hset (D n) (hDm n) (fun o => (hD0 n o).le) f s hs0]
    exact setIntegral_condExp hG
      (Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hfb)) hs
  have hA : Tendsto (fun n => ∫ o in s, D n o • f o ∂P) atTop (𝓝 (∫ o in s, E o • f o ∂P)) := by
    have h := (hdiff (fun _ => f) s (fun _ => hfae) (fun _ => hfb')).add_const
      (∫ o in s, E o • f o ∂P)
    rw [zero_add] at h
    refine h.congr fun n => ?_
    rw [← integral_add (f := fun o => (D n o - E o) • f o)
      (hbi ((hD n).sub hE) hfae hfb').restrict (hbi hE hfae hfb').restrict]
    refine integral_congr_ae (Eventually.of_forall fun o => ?_)
    show (D n o - E o) • f o + E o • f o = D n o • f o
    rw [← add_smul, sub_add_cancel]
  have hB : Tendsto (fun n => ∫ o in s, D n o • g n o ∂P) atTop (𝓝 (∫ o in s, E o • H' o ∂P)) := by
    have h1 : Tendsto (fun n => ∫ o in s, E o • g n o ∂P) atTop (𝓝 (∫ o in s, E o • H' o ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun o => |E o|)
        (fun n => (hbi hE (hgae n) (hgb n)).aestronglyMeasurable.restrict) hE.abs.restrict
        (fun n => ae_restrict_of_ae ?_) (ae_restrict_of_ae ?_)
      · filter_upwards [hgb n] with o ho
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) ho
      · filter_upwards [hgH] with o ho
        rw [ho.2.1]
        exact ho.1.const_smul _
    have h := (hdiff g s hgae hgb).add h1
    rw [zero_add] at h
    refine h.congr fun n => ?_
    rw [← integral_add (f := fun o => (D n o - E o) • g n o)
      (hbi ((hD n).sub hE) (hgae n) (hgb n)).restrict (hbi hE (hgae n) (hgb n)).restrict]
    refine integral_congr_ae (Eventually.of_forall fun o => ?_)
    show (D n o - E o) • g n o + E o • g n o = D n o • g n o
    rw [← add_smul, sub_add_cancel]
  rw [hset E hEm hE0 H' s hs0, hset E hEm hE0 f s hs0]
  exact tendsto_nhds_unique (hB.congr hn) hA

end IGBlueprint.PrintedIV.R4A
