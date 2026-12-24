import IGBlueprint.Lib.N44_2FinLev
import IGBlueprint.Lib.N21_3MomJ

/-!
# Node 44.2, step `EdgeStep`: conditional Gaussian laws

`Kn 𝓜 E f m v`: on `E` the conditional law of `f` given `𝓜` is Gaussian with mean `m` and variance `v`.
`Kn.mean`: the first two conditional moments. `Kn.lim`: the law passes from the observed times to every time `S`.
`Kn.fourth`: the fourth moment of the difference of two conditional means, when the second one knows more.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib

variable {Ω : Type} {𝓜 𝓜' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- On `E` the conditional law of `f` given `𝓜` is Gaussian with mean `m` and variance `v`. -/
def Kn (P : Measure Ω) (𝓜 : MeasurableSpace Ω) (E : Set Ω) (f m v : Ω → ℝ) : Prop :=
  ∀ l : ℝ, ∀ᵐ ω ∂P, ω ∈ E → condExp 𝓜 P (fun ω => cis (l * f ω)) ω = charGaussian (l * m ω) (l ^ 2 * v ω)

theorem cis_meas {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) (l : ℝ) : AEStronglyMeasurable (fun ω => cis (l * f ω)) P := by
  have : Continuous fun x : ℝ => cis (l * x) := by unfold cis; fun_prop
  exact this.comp_aestronglyMeasurable hf

theorem cis_int [IsFiniteMeasure P] {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) (l : ℝ) : Integrable (fun ω => cis (l * f ω)) P :=
  Integrable.of_bound (cis_meas hf l) 1 (ae_of_all _ fun _ => (N29_8Fin.norm_cis _).le)

section
variable {E : Set Ω} {f m v m' v' : Ω → ℝ}

theorem Kn.meas (h : Kn P 𝓜 E f m v) (hE : MeasurableSet[𝓜] E) :
    AEStronglyMeasurable[𝓜] (E.indicator m) P ∧ AEStronglyMeasurable[𝓜] (E.indicator v) P := by
  classical
  refine N21_3.aestronglyMeasurable_sub_of_charGaussian (m := 𝓜) fun l => ?_
  have h2 : StronglyMeasurable[𝓜] (condExp 𝓜 P fun ω => cis (l * f ω)) := stronglyMeasurable_condExp
  have h3 : StronglyMeasurable[𝓜] (E.piecewise (condExp 𝓜 P fun ω => cis (l * f ω)) fun _ => 1) :=
    StronglyMeasurable.piecewise hE h2 stronglyMeasurable_const
  refine ⟨_, h3, ?_⟩
  filter_upwards [h l] with ω h1
  by_cases hω : ω ∈ E
  · rw [indicator_of_mem hω, indicator_of_mem hω, piecewise_eq_of_mem _ _ _ hω, h1 hω]
  · rw [indicator_of_notMem hω, indicator_of_notMem hω, piecewise_eq_of_notMem _ _ _ hω]
    simp [charGaussian]

/-- **The first two conditional moments.** -/
theorem Kn.mean [IsProbabilityMeasure P] (h : Kn P 𝓜 E f m v) (hle : 𝓜 ≤ mΩ) (hE : MeasurableSet[𝓜] E) (hf : MemLp f 2 P)
    (h0 : ∀ ω ∈ E, 0 ≤ v ω) : (∀ᵐ ω ∂P, ω ∈ E → condExp 𝓜 P f ω = m ω) ∧
      ∀ᵐ ω ∂P, ω ∈ E → condExp 𝓜 P (fun ω => f ω ^ 2) ω = m ω ^ 2 + v ω := by
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := h.meas hE
  have hEm := hle _ hE
  have key : ∀ D, MeasurableSet[𝓜] D → D ⊆ E → IntegrableOn m D P ∧ IntegrableOn (fun x => m x ^ 2 + v x) D P ∧
      ∫ x in D, m x ∂P = ∫ x in D, f x ∂P ∧ ∫ x in D, (m x ^ 2 + v x) ∂P = ∫ x in D, f x ^ 2 ∂P := fun D hD hDE => by
    have hDm := hle _ hD
    refine N29_8Fin.mix_moments (hf.restrict D) ⟨a, ha.measurable.mono hle le_rfl, ?_⟩ ⟨b, hb.measurable.mono hle le_rfl, ?_⟩ ?_ fun l => ?_
    · exact (ae_restrict_iff' hDm).2 (ha'.mono fun ω h1 h2 => by rw [← h1, indicator_of_mem (hDE h2)])
    · exact (ae_restrict_iff' hDm).2 (hb'.mono fun ω h1 h2 => by rw [← h1, indicator_of_mem (hDE h2)])
    · exact (ae_restrict_iff' hDm).2 (ae_of_all _ fun ω h1 => h0 ω (hDE h1))
    · rw [← setIntegral_condExp hle (cis_int hf.1 l) hD]
      exact setIntegral_congr_ae hDm ((h l).mono fun ω h1 h2 => h1 (hDE h2))
  constructor
  · exact N29_8Fin.cond_on hle hE (hf.integrable one_le_two) ha.measurable
      (ha'.mono fun ω h1 h2 => by rw [← h1, indicator_of_mem h2]) (key E hE subset_rfl).1 fun D hD hDE => (key D hD hDE).2.2.1
  · exact N29_8Fin.cond_on hle hE hf.integrable_sq ((ha.measurable.pow_const 2).add hb.measurable) (g := fun ω => m ω ^ 2 + v ω)
      (ha'.mp (hb'.mono fun ω h1 h2 h3 => by
        show a ω ^ 2 + b ω = _
        rw [← h1, ← h2, indicator_of_mem h3, indicator_of_mem h3]))
      (key E hE subset_rfl).2.1 fun D hD hDE => (key D hD hDE).2.2.2

/-- A function which vanishes off `E` and is known to `𝓜` is known to `𝓜'`, when `𝓜'` knows more on `E`. -/
theorem known_on (hE : MeasurableSet[𝓜] E) (hsub : ∀ D, MeasurableSet[𝓜] D → D ⊆ E → MeasurableSet[𝓜'] D) {g : Ω → ℂ}
    (hg : AEStronglyMeasurable[𝓜] (E.indicator g) P) : AEStronglyMeasurable[𝓜'] (E.indicator g) P := by
  classical
  obtain ⟨a, ha, ha'⟩ := hg
  have h1 : Measurable[𝓜'] (E.indicator a) := by
    intro C hC
    have h2 : MeasurableSet[𝓜'] (a ⁻¹' C ∩ E) := hsub _ (@MeasurableSet.inter _ 𝓜 _ _ (ha.measurable hC) hE) inter_subset_right
    have hE' : MeasurableSet[𝓜'] E := hsub _ hE subset_rfl
    by_cases h0 : (0 : ℂ) ∈ C
    · have e : E.indicator a ⁻¹' C = a ⁻¹' C ∩ E ∪ Eᶜ := by
        ext ω
        by_cases hω : ω ∈ E
        · simp [hω]
        · simp [hω, h0]
      rw [e]; exact @MeasurableSet.union _ 𝓜' _ _ h2 (@MeasurableSet.compl _ _ 𝓜' hE')
    · have e : E.indicator a ⁻¹' C = a ⁻¹' C ∩ E := by
        ext ω
        by_cases hω : ω ∈ E
        · simp [hω]
        · simp [hω, h0]
      rw [e]; exact h2
  refine ⟨E.indicator a, h1.stronglyMeasurable, ha'.mono fun ω h2 => ?_⟩
  by_cases hω : ω ∈ E
  · rw [indicator_of_mem hω (f := a), ← h2]
  · rw [indicator_of_notMem hω, indicator_of_notMem hω]

/-- **The fourth moment of the difference of two conditional means.** -/
theorem Kn.fourth [IsProbabilityMeasure P] (hf : AEStronglyMeasurable f P) (h : Kn P 𝓜 E f m v) (h' : Kn P 𝓜' E f m' v') (hle : 𝓜 ≤ mΩ)
    (hle' : 𝓜' ≤ mΩ) (hE : MeasurableSet[𝓜] E) (hsub : ∀ D, MeasurableSet[𝓜] D → D ⊆ E → MeasurableSet[𝓜'] D) {K c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ ω ∈ E, |m' ω - m ω| ≤ K ∧ |v ω| ≤ K) (hv : ∀ ω ∈ E, 0 ≤ v ω - v' ω ∧ v ω - v' ω ≤ c) :
    ∫ ω in E, (m' ω - m ω) ^ 4 ∂P ≤ 6 * c ^ 2 * P.real E := by
  classical
  have hEm := hle _ hE
  obtain ⟨m1, v1⟩ := h.meas hE
  obtain ⟨m2, v2⟩ := h'.meas (hsub _ hE subset_rfl)
  set D : Ω → ℝ := fun ω => E.indicator m' ω - E.indicator m ω with hD
  set Q : Ω → ℝ := fun ω => E.indicator v ω - E.indicator v' ω with hQ
  have hDE : ∀ ω ∈ E, D ω = m' ω - m ω := fun ω hω => by simp only [hD, indicator_of_mem hω]
  have hQE : ∀ ω ∈ E, Q ω = v ω - v' ω := fun ω hω => by simp only [hQ, indicator_of_mem hω]
  have key := N21_3.setIntegral_fourth_le (μ := P) hEm (D := D) (Q := Q) ((m2.mono hle').sub (m1.mono hle))
    ((v1.mono hle).sub (v2.mono hle')) (K := max 1 (max K c)) (c := c) (le_max_left _ _) (fun ω hω => ?_) hc
    (fun ω hω => by rw [hQE ω hω]; exact hv ω hω) (fun l => ?_)
  · rw [← setIntegral_congr_fun hEm (fun ω hω => by show D ω ^ 4 = _; rw [hDE ω hω])]
    exact key
  · rw [hDE ω hω, hQE ω hω]
    refine ⟨(hb ω hω).1.trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
    rw [abs_of_nonneg (hv ω hω).1]
    exact (hv ω hω).2.trans ((le_max_right _ _).trans (le_max_right _ _))
  · -- both sides are `∫_E g cis(l f)`
    set F : ℝ × ℝ → ℂ := fun q => Complex.exp (-(Complex.I * (q.1 : ℂ) * l) + ((q.2 / 2 : ℝ) : ℂ) * l ^ 2) with hF
    have hFc : Continuous F := by fun_prop
    set g : Ω → ℂ := E.indicator fun ω => F (E.indicator m ω, E.indicator v ω) with hg
    have hg1 : AEStronglyMeasurable[𝓜] g P :=
      N21_3.aestronglyMeasurable_indicator_sub (N21_3.aestronglyMeasurable_comp_pair m1 v1 hFc) hE
    have hg2 : AEStronglyMeasurable[𝓜'] g P := known_on hE hsub hg1
    have hgb : ∀ ω, ‖g ω‖ ≤ Real.exp (K * l ^ 2 / 2) := fun ω => by
      by_cases hω : ω ∈ E
      · simp only [hg, indicator_of_mem hω, hF, Complex.norm_exp]
        refine Real.exp_le_exp.2 ?_
        simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, one_mul, sub_zero, mul_zero, neg_zero, zero_add, Complex.mul_im]
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
        have h1 := (abs_le.1 (hb ω hω).2).2
        nlinarith [sq_nonneg l, mul_le_mul_of_nonneg_right h1 (sq_nonneg l)]
      · simp only [hg, indicator_of_notMem hω, norm_zero]; exact (Real.exp_pos _).le
    have hY := cis_int hf l
    have hpull : ∀ {𝓡 : MeasurableSpace Ω} (_ : 𝓡 ≤ mΩ), AEStronglyMeasurable[𝓡] g P →
        ∫ ω, g ω * cis (l * f ω) ∂P = ∫ ω, g ω * condExp 𝓡 P (fun ω => cis (l * f ω)) ω ∂P := fun {𝓡} hN hgN => by
      have h1 : Integrable (fun ω => g ω * cis (l * f ω)) P := hY.bdd_mul (hgN.mono hN) (Eventually.of_forall hgb)
      have h2 := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hgN h1 hY
      rw [← integral_condExp hN (f := fun ω => g ω * cis (l * f ω))]
      exact integral_congr_ae h2
    have hon : ∀ {G : Ω → ℂ}, ∫ ω, g ω * G ω ∂P = ∫ ω in E, F (m ω, v ω) * G ω ∂P := fun {G} => by
      rw [← integral_indicator hEm]
      congr 1; funext ω
      by_cases hω : ω ∈ E
      · simp only [hg, indicator_of_mem hω]
      · simp only [hg, indicator_of_notMem hω, zero_mul]
    have e1 := (hpull hle hg1).symm.trans (hpull hle' hg2)
    have e2 : ∫ ω in E, F (m ω, v ω) * condExp 𝓜 P (fun ω => cis (l * f ω)) ω ∂P =
        ∫ ω in E, F (m ω, v ω) * charGaussian (l * m ω) (l ^ 2 * v ω) ∂P :=
      setIntegral_congr_ae hEm ((h l).mono fun ω h1 h2 => by rw [h1 h2])
    have e3 : ∫ ω in E, F (m ω, v ω) * condExp 𝓜' P (fun ω => cis (l * f ω)) ω ∂P =
        ∫ ω in E, F (m ω, v ω) * charGaussian (l * m' ω) (l ^ 2 * v' ω) ∂P :=
      setIntegral_congr_ae hEm ((h' l).mono fun ω h1 h2 => by rw [h1 h2])
    rw [hon, hon, e2, e3] at e1
    rw [setIntegral_congr_fun hEm (g := fun ω => F (m ω, v ω) * charGaussian (l * m' ω) (l ^ 2 * v' ω)) fun ω hω => ?_, ← e1]
    · refine setIntegral_congr_fun hEm fun ω _ => ?_
      simp only [hF, charGaussian]
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1; push_cast; ring
    · simp only [hF, charGaussian]
      rw [hDE ω hω, hQE ω hω, ← Complex.exp_add]
      congr 1; push_cast; ring

end

section
variable {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω} {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath} {S : Ω → ℝ≥0}

/-- **The conditional law passes to every time `S`.** -/
theorem Kn.lim [IsProbabilityMeasure P] (h : Lab P 𝒢 B τ X) (hS : Stp 𝒢 B τ S) {A : Ω → ℝ≥0 → Prop} (hA : Live 𝒢 B τ A) {f : Ω → ℝ}
    (hf : MemLp f 2 P) {M : ℕ → Ω → ℝ} {V : Ω → ℝ≥0 → ℝ} (h0 : ∀ ω t, A ω t → 0 ≤ V ω t)
    (hV : ∀ ω t, A ω t → Tendsto (V ω) (𝓝[>] t) (𝓝 (V ω t)))
    (hK : ∀ i, Kn P (𝒢 i) (B i ∩ {ω | A ω (τ i ω)}) f (M i) fun ω => V ω (τ i ω)) :
    Kn P (gs hS) {ω | A ω (S ω)} f (condExp (gs hS) P f) (fun ω => V ω (S ω)) ∧
      ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, A ω (S ω) →
        Tendsto (fun k => M (fst B τ S (ns k) ω) ω) atTop (𝓝 (condExp (gs hS) P f ω)) := by
  have hm : ∀ i, ∀ᵐ ω ∂P, ω ∈ B i → A ω (τ i ω) → condExp (𝒢 i) P f ω = M i ω := fun i =>
    ((hK i).mean (h.le i) (hA.lab i) hf fun ω hω => h0 _ _ hω.2).1.mono fun ω h1 h2 h3 => h1 ⟨h2, h3⟩
  obtain ⟨n1, hn1, H1⟩ := h.levy hS hA hf hm strictMono_id
  refine ⟨fun l => ?_, n1, hn1, H1⟩
  have hY := cis_int hf.1 (P := P) l
  -- the two parts of the character
  have part : ∀ T : ℂ →L[ℝ] ℝ, ∀ᵐ ω ∂P, A ω (S ω) → T (condExp (gs hS) P (fun ω => cis (l * f ω)) ω) =
      T (charGaussian (l * condExp (gs hS) P f ω) (l ^ 2 * V ω (S ω))) := fun T => by
    have hT : MemLp (fun ω => T (cis (l * f ω))) 2 P := by
      refine MemLp.of_bound (T.continuous.comp_aestronglyMeasurable hY.1) (‖T‖ * 1) (ae_of_all _ fun ω => ?_)
      exact (T.le_opNorm _).trans (by rw [N29_8Fin.norm_cis])
    have hR : ∀ i, ∀ᵐ ω ∂P, ω ∈ B i → A ω (τ i ω) → condExp (𝒢 i) P (fun ω => T (cis (l * f ω))) ω =
        T (charGaussian (l * M i ω) (l ^ 2 * V ω (τ i ω))) := fun i => by
      filter_upwards [T.comp_condExp_comm (m := 𝒢 i) hY, hK i l] with ω h1 h2 h3 h4
      rw [← h2 ⟨h3, h4⟩]; exact h1.symm
    obtain ⟨n2, hn2, H2⟩ := h.levy hS hA hT hR hn1
    filter_upwards [H1, H2, T.comp_condExp_comm (m := gs hS) hY] with ω h1 h2 h3 h4
    have h5 : T (condExp (gs hS) P (fun ω => cis (l * f ω)) ω) = condExp (gs hS) P (fun ω => T (cis (l * f ω))) ω := h3
    rw [h5]
    refine tendsto_nhds_unique (h2 h4) ?_
    have h6 := (h1 h4).comp hn2.tendsto_atTop
    have h7 : Tendsto (fun k => V ω (τ (fst B τ S (n1 (n2 k)) ω) ω)) atTop (𝓝 (V ω (S ω))) := by
      have h8 := tendsto_comap_iff.1 ((fst_tendsto h (S := S) ω).mono_right inf_le_left)
      exact (hV ω _ h4).comp (h8.comp (hn1.tendsto_atTop.comp hn2.tendsto_atTop))
    have h9 := (N29_8Fin.cg_cont.tendsto (l * condExp (gs hS) P f ω, l ^ 2 * V ω (S ω))).comp
      ((h6.const_mul l).prodMk_nhds (h7.const_mul (l ^ 2)))
    exact (T.continuous.tendsto _).comp h9
  filter_upwards [part Complex.reCLM, part Complex.imCLM] with ω h1 h2 h3
  exact Complex.ext (h1 h3) (h2 h3)

end

end IGBlueprint.Lib.N44_2Fin
