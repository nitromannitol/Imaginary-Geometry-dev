import MoT.S15A51F

/-!
# Piece 15.A51: the product model (`21-thin` 66-108)

The field is `G` (no insertion), the arm is an independent `SLE_k(w-2; k-w)`.
Files: A (the left sector and dilations), B (the length of dilated fields), C (the mean over the arm), D and E (probes near the root), G (the
banks of a dilated wedge can be read), F (the limit for a fixed height). Here: the average over the heights, and the second clause.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A51

variable {γ w C : ℝ} {f : Chain (Bead γ) → ℝ}

/-- **The heights are integrated last.** -/
theorem height_last (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) (lam : Measure ℝ)
    [IsProbabilityMeasure lam] :
    Integrable (fun b => ∫ h, mean γ w f (shift h b) ∂modelH 0) lam ∧
    ∫ q, f (sector γ 0 (one (shift q.1.1 q.2) q.1.2)) ∂((modelH 0).prod (arm γ w)).prod lam =
      ∫ b, ∫ h, mean γ w f (shift h b) ∂modelH 0 ∂lam := by
  have := prob_arm hγ w
  obtain ⟨T, hT, hTe⟩ := exists_borel (w := w) hγ hw hw'
  have hm : Measurable fun q : (HField × Curve) × ℝ => f (T (shift q.1.1 q.2, q.1.2)) :=
    hf.comp (hT.comp ((Lib.N25_2.measurable_shiftMap.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)))
  have hi : Integrable (fun q : (HField × Curve) × ℝ => f (T (shift q.1.1 q.2, q.1.2))) (((modelH 0).prod (arm γ w)).prod lam) :=
    Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun q => hC _)
  have e : ∀ b, ∫ p, f (T (shift p.1 b, p.2)) ∂(modelH 0).prod (arm γ w) = ∫ h, mean γ w f (shift h b) ∂modelH 0 := fun b => by
    have hb : Integrable (fun p : HField × Curve => f (T (shift p.1 b, p.2))) ((modelH 0).prod (arm γ w)) :=
      Integrable.of_bound (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable C (ae_of_all _ fun q => hC _)
    rw [integral_prod _ hb]
    exact integral_congr_ae (ae_of_all _ fun h => (mean_eq hTe (shift h b)).symm)
  have h1 := hi.integral_prod_right
  simp only [e] at h1
  refine ⟨h1, ?_⟩
  have h2 : ∀ᵐ q ∂((modelH 0).prod (arm γ w)).prod lam, ∀ h, T (h, q.1.2) = sector γ 0 (one h q.1.2) :=
    (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst).ae hTe
  have h3 : ∫ q, f (sector γ 0 (one (shift q.1.1 q.2) q.1.2)) ∂((modelH 0).prod (arm γ w)).prod lam =
      ∫ q, f (T (shift q.1.1 q.2, q.1.2)) ∂((modelH 0).prod (arm γ w)).prod lam := by
    refine integral_congr_ae (h2.mono fun q hq => ?_)
    show f _ = f _
    rw [hq]
  rw [h3, integral_prod_symm _ hi]
  exact integral_congr_ae (ae_of_all _ e)

/-- **Averages over the heights** in `[N, 2N]` have the limit of the function. -/
theorem tendsto_avg {J : ℝ → ℝ} {l : ℝ} (hJ : ∀ N : ℝ, 0 < N → Integrable J (heightLaw N)) (h : Tendsto J atTop (𝓝 l)) :
    Tendsto (fun N : ℝ => ∫ b, J b ∂heightLaw N) atTop (𝓝 l) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N0, h0⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h (ε / 2) (by positivity))
  filter_upwards [eventually_ge_atTop N0, eventually_gt_atTop 0] with N hN hN'
  have := Sk11.heightLaw_prob hN'
  have e : ∫ b, J b ∂heightLaw N - l = ∫ b, (J b - l) ∂heightLaw N := by
    rw [integral_sub (hJ N hN') (integrable_const _), integral_const]; simp
  rw [Real.dist_eq, e]
  have h1 := norm_integral_le_of_norm_le_const (μ := heightLaw N) (f := fun b => J b - l) (C := ε / 2)
    ((Sk11.heightLaw_ge N).mono fun b hb => (h0 b (hN.trans hb)).le)
  rw [probReal_univ, mul_one] at h1
  exact h1.trans_lt (by linarith)

/-- **15.A51, the product model** (first half of the proof of Lemma `l:armzoom`): the records of the left sector with the field `G + b_N` tend to those
of `P_w`; the field and the arm are good, with contacts of positive distance in length in every ball. -/
theorem product_model : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2),
    (∀ L : ℝ, 0 < L → ∀ f : Chain (Bead γ) → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      Tendsto (fun N : ℝ => ∫ q, f (MoT.Sk15.record γ L (sector γ 0 (RawChain.single (shift q.1.1 q.2, fun _ : Fin 1 => q.1.2))))
          ∂((modelH 0).prod (adjLaw (γ ^ 2) (w - 2) (γ ^ 2 - w))).prod (heightLaw N)) atTop
        (𝓝 (∫ C, f (MoT.Sk15.record γ L C) ∂auxLaw γ w))) ∧
    ∀ᵐ q ∂(modelH 0).prod (adjLaw (γ ^ 2) (w - 2) (γ ^ 2 - w)),
      MoT.Sk15.ArmGood q.2 ∧ LengthReadings γ q.1 ∧ qLen γ q.1 q.2.realTrace = 0 ∧
        ∀ r : ℝ, 0 < r → ∃ y : ℝ, 0 < y ∧ realPt (-y) ∈ (q.2.stub r).trace ∧ 0 < qLen γ q.1 (Ioo (-y) 0) := by
  intro γ w hγ hw hw'
  have := prob_arm hγ w
  refine ⟨fun L hL f hf ⟨C, hC⟩ => ?_, ?_⟩
  · have hC1 : ∀ x, |f x| ≤ |C| + 1 := fun x => (hC x).trans ((le_abs_self C).trans (by linarith))
    have hrec : Measurable fun x : Chain (Bead γ) => f (Sk15.record γ L x) := hf.comp ((S15A4.records hγ).1 L)
    have h1 := mean_shift hγ hw hw' hL hf (by positivity) hC1
    have h2 := tendsto_avg (fun N hN => by
      have := Sk11.heightLaw_prob hN
      exact (height_last hγ hw hw' hrec (fun x => hC1 _) (heightLaw N)).1) h1
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have := Sk11.heightLaw_prob hN
    exact (height_last hγ hw hw' hrec (fun x => hC1 _) (heightLaw N)).2.symm
  · have h1 : ∀ᵐ q ∂(modelH 0).prod (arm γ w), EdgeRule γ hWin {0}ᶜ q.1 := Measure.quasiMeasurePreserving_fst.ae (rule_model hγ)
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := modelH 0) (ν := arm γ w)).ae (ae_arm hγ hw hw')
    filter_upwards [h1, h2, ae_null hγ hw hw' (modelH 0)] with q H hc hn
    have hl : LengthReadings γ q.1 := readings (H := H)
    refine ⟨hc.1, hl, hn, fun r hr => ?_⟩
    obtain ⟨y, hy, hy'⟩ := hc.2 r hr
    exact ⟨y, hy, hy', hl.diffuse.2 (Ioo (-y) 0) (fun x hx => hx.2.ne) isOpen_Ioo ⟨-y / 2, by constructor <;> linarith⟩⟩

end MoT.S15A51
