import IGBlueprint.Lib.N78_MzpFib

/-!
# Node 78.1, `cx_cond`: the law of the experiment with the record, the other inequality

`rect_meanL`, **`law_oneL`**: the lemmas of `N78_MziLaw` with "≥", from `mean_geL`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N78_Mzp
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mlp (twoLaw pair_law)
open IGBlueprint.Lib.N78_Mof hiding Gd ae_gd
open IGBlueprint.Lib.N78_Mxv hiding trav_dom
open IGBlueprint.Lib.N78_Myv (out_obs indep_read)
open IGBlueprint.Lib.N78_Mzi (FCond FSet)

attribute [-instance] IGBlueprint.curveTopology

/-- **The experiment and its mean agree on the events of the held path and the record.** -/
theorem rect_meanL {F : FCond} {L₁ L₂ : Bool → Set (ℂ × Ray)} (hF : Back F L₁ L₂) {p : PairParameters} (hp : p.good) {P : Measure DirectedPair} (hP : OrderedResampling p P) (j n : Bool) (hQ₁ : MeasurableSet (L₁ n)) (hQ₂ : MeasurableSet (L₂ n)) (sm sh : ℂ)
    {Λ : Kernel DirectedPair Four} [IsFiniteKernel Λ]
    (hΛ : ∀ᵐ x ∂P.restrict {x | Same (pr x j) sm sh}, ∀ B, MeasurableSet B → expL p j n sm sh (L₁ n) (L₂ n) B x = Λ x B) :
    ∃ Θ : Kernel DirectedPair Four, IsFiniteKernel Θ ∧
      (∀ᵐ x ∂P.restrict {x | Same (pr x j) sm sh}, (((movingWord p j).field p.q).restrict (FSet F p j n sm sh (pr x j))).map (two p j n sm sh (pr x j)) ≤ Θ x) ∧
      ∀ W B, MeasurableSet W → MeasurableSet B → ∫⁻ x in rec j sm ⁻¹' W, Λ x B ∂P.restrict {x | Same (pr x j) sm sh} =
        ∫⁻ x in rec j sm ⁻¹' W, Θ x B ∂P.restrict {x | Same (pr x j) sm sh} := by
  have := hP.1
  have := N56_3Fin.borel_curve
  have : Nonempty Curve := ⟨Curve.const pole⟩
  set S : Set DirectedPair := {x | Same (pr x j) sm sh} with hSd
  have hN : NullMeasurableSet S P := null_same hP j sm sh
  have hR := rec_aem hP j sm
  obtain ⟨κ, hκ, h1, h2, h3⟩ := moving_kernel hP j
  have hr : ∀ᵐ x ∂P, (x ∈ S → ∀ B, MeasurableSet B → expL p j n sm sh (L₁ n) (L₂ n) B x = Λ x B) ∧ ∀ B, MeasurableSet B → expL p j n sm sh (L₁ n) (L₂ n) B x ≤ 1 := by
    filter_upwards [(ae_restrict_iff'₀ hN).1 hΛ, expL_measure hp hP j n sm sh hQ₁ hQ₂] with x a1 a2
    obtain ⟨L, b1, b2⟩ := a2
    exact ⟨a1, fun B hB => (b2 B hB).trans_le ((measure_mono (subset_univ _)).trans b1)⟩
  have h4 := h3 _ hr
  let K : Kernel Curve DirectedPair := (Kernel.id ×ₖ κ).map (mk j)
  have hK : ∀ (q : Curve) (f : DirectedPair → ℝ≥0∞), Measurable f → ∫⁻ x, f x ∂K q = ∫⁻ Y, f (mk j (q, Y)) ∂κ q := fun q f hf => by
    show ∫⁻ x, f x ∂((Kernel.id ×ₖ κ).map (mk j)) q = _
    rw [Kernel.map_apply _ (measurable_mk j), lintegral_map hf (measurable_mk j), Kernel.prod_apply, Kernel.id_apply,
      Measure.dirac_prod, lintegral_map (f := fun z => f (mk j z)) (hf.comp (measurable_mk j)) measurable_prodMk_left]
  let Θ : Kernel DirectedPair Four := (Λ ∘ₖ K).comap (fun x => pr x j) (N78_Mof.measurable_pr j)
  have hΘ : ∀ (x : DirectedPair) (B : Set Four), MeasurableSet B → Θ x B = ∫⁻ Y, Λ (mk j (pr x j, Y)) B ∂κ (pr x j) := fun x B hB => by
    show (Λ ∘ₖ K) (pr x j) B = _
    rw [Kernel.comp_apply' _ _ _ hB, hK _ _ (Λ.measurable_coe hB)]
  have hkm : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ (measurable_mk j)
  refine ⟨Θ, inferInstance, ?_, fun W B hW hB => ?_⟩
  · filter_upwards [ae_restrict_mem₀ hN, ae_restrict_of_ae (ae_of_ae_map (N78_Mof.measurable_pr j).aemeasurable (h1.and h4))] with x hx ⟨a1, a2⟩
    refine Measure.le_iff.2 fun B hB => ?_
    rw [hΘ x B hB]
    refine le_trans (mean_geL hF hp j n hQ₁ hQ₂ (show Same (pr x j) sm sh from hx) a1 hB) (le_of_eq (lintegral_congr_ae ?_))
    filter_upwards [a2] with Y b1
    refine b1.1 ?_ B hB
    show Same (pr (mk j (pr x j, Y)) j) sm sh
    rw [(pr_mk j (pr x j, Y)).1]; exact hx
  · have hWn : NullMeasurableSet (rec j sm ⁻¹' W) P := hR.nullMeasurableSet_preimage hW
    have key : ∀ f : DirectedPair → ℝ≥0∞, Measurable f → ∫⁻ x in rec j sm ⁻¹' W, f x ∂P.restrict S =
        ∫⁻ q, ∫⁻ Y, S.indicator (fun x => W.indicator 1 (rec j sm x) * f x) (mk j (q, Y)) ∂κ q ∂P.map fun x => pr x j := fun f hf => by
      have m1 : AEMeasurable (fun x => W.indicator (1 : Curve × (ℕ → Curve) → ℝ≥0∞) (rec j sm x) * f x) (P.restrict S) :=
        ((measurable_one.indicator hW).comp_aemeasurable (hR.mono_measure Measure.restrict_le_self)).mul hf.aemeasurable
      rw [← (h2 _ ((aemeasurable_indicator_iff₀ hN).2 m1)).2, lintegral_indicator₀ hN,
        ← lintegral_indicator₀ (hWn.mono_ac Measure.restrict_le_self.absolutelyContinuous)]
      refine lintegral_congr fun x => ?_
      by_cases hx : rec j sm x ∈ W
      · rw [indicator_of_mem (show x ∈ rec j sm ⁻¹' W from hx), indicator_of_mem hx, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem (show x ∉ rec j sm ⁻¹' W from hx), indicator_of_notMem hx, zero_mul]
    rw [key _ (Λ.measurable_coe hB), key _ (Θ.measurable_coe hB)]
    refine lintegral_congr_ae ?_
    filter_upwards [h1, h4] with q hq hq4
    by_cases hs : Same q sm sh
    · have hin : ∀ Y, mk j (q, Y) ∈ S := fun Y => by show Same (pr (mk j (q, Y)) j) sm sh; rw [(pr_mk j (q, Y)).1]; exact hs
      have e1 : ∀ (f : DirectedPair → ℝ≥0∞) (Y : Curve), S.indicator (fun x => W.indicator 1 (rec j sm x) * f x) (mk j (q, Y)) =
          (Prod.mk q ⁻¹' W).indicator 1 (out sm (q, Y)) * f (mk j (q, Y)) := fun f Y => by
        rw [indicator_of_mem (hin Y)]
        have e2 : rec j sm (mk j (q, Y)) = (q, out sm (q, Y)) := by
          unfold N78_Mxv.rec; rw [(pr_mk j (q, Y)).1, sj_mk]
        rw [e2]; rfl
      simp only [e1]
      obtain ⟨mO, mT, hi⟩ := out_obs hs hq
      obtain ⟨Y₀, hY₀, -⟩ := hq.2.2.2.exists
      obtain ⟨g₁, g₂, -⟩ := (same_iff hY₀).1 hs
      have hf : Measurable fun Y => Λ (mk j (q, Y)) B := (Λ.measurable_coe hB).comp ((measurable_mk j).comp measurable_prodMk_left)
      rw [indep_read mO mT hi hf.aemeasurable (hq4.mono fun Y hY => by rw [← hY.1 (hin Y) B hB]; exact hY.2 B hB)
        (Ψ := PsiL p j n sm sh (L₁ n) (L₂ n) B q) ?_ (measurable_prodMk_left hW)]
      · refine lintegral_congr fun Y => ?_
        rw [hΘ _ B hB, (pr_mk j (q, Y)).1]
      · filter_upwards [hq4, fibre_L (Q₁ := L₁ n) (Q₂ := L₂ n) hp j n g₁ g₂ hq] with Y hY hY'
        rw [← hY.1 (hin Y) B hB, hY' B]
    · have e1 : ∀ (f : DirectedPair → ℝ≥0∞) (Y : Curve), S.indicator f (mk j (q, Y)) = 0 := fun f Y => by
        have hn : mk j (q, Y) ∉ S := fun h => by
          have h : Same (pr (mk j (q, Y)) j) sm sh := h
          rw [(pr_mk j (q, Y)).1] at h; exact hs h
        exact indicator_of_notMem hn _
      simp only [e1]

/-- **The law of the experiment with the record.** -/
theorem law_oneL {F₀ : FCond} {L₁ L₂ : Bool → Set (ℂ × Ray)} (hF₀ : Back F₀ L₁ L₂) {p : PairParameters} (hp : p.good) {P : Measure DirectedPair} (hP : OrderedResampling p P) (j n : Bool) (hQ₁ : MeasurableSet (L₁ n)) (hQ₂ : MeasurableSet (L₂ n)) (sm sh : ℂ) :
    ∃ Λ : Kernel DirectedPair Four, IsFiniteKernel Λ ∧
      (∀ᵐ x ∂P.restrict {x | Same (pr x j) sm sh}, ∀ B, MeasurableSet B → expL p j n sm sh (L₁ n) (L₂ n) B x = Λ x B) ∧
      ∀ F : (Curve × (ℕ → Curve)) × Four → ℝ≥0∞, Measurable F →
        ∫⁻ x in {x | Same (pr x j) sm sh}, ∫⁻ h in FSet F₀ p j n sm sh (pr x j), F (rec j sm x, two p j n sm sh (pr x j) h) ∂(movingWord p j).field p.q ∂P ≤
          ∫⁻ x in {x | Same (pr x j) sm sh}, ∫⁻ t, F (rec j sm x, t) ∂Λ x ∂P := by
  have := hP.1
  have hN : NullMeasurableSet {x : DirectedPair | Same (pr x j) sm sh} P := null_same hP j sm sh
  obtain ⟨Λ, i1, h1⟩ := expL_kernel hp hP j n sm sh hQ₁ hQ₂
  obtain ⟨Θ, i2, h2, h3⟩ := rect_meanL hF₀ hp hP j n hQ₁ hQ₂ sm sh h1
  refine ⟨Λ, i1, h1, fun F hF => ?_⟩
  rw [rect_lintegral (κ := Λ) (η := Θ) ((rec_aem hP j sm).mono_measure Measure.restrict_le_self) h3 hF]
  refine lintegral_mono_ae ?_
  filter_upwards [h2, ae_restrict_mem₀ hN, ae_restrict_of_ae (ae_of_ae_map (measurable_sj j).aemeasurable (good_sj hP j))] with x a1 hx hG
  obtain ⟨b1, b2, b3⟩ := (same_iff (show orderedLifts (heldLift (pr x j)) _ _ from hG)).1 hx
  have hT := (field_law hp j n b1 b2 b3).1
  refine le_trans (le_of_eq ?_) (lintegral_mono' a1 le_rfl)
  exact Eq.symm <| lintegral_map' (f := fun t => F (rec j sm x, t)) (hF.comp measurable_prodMk_left).aemeasurable (hT.mono_measure Measure.restrict_le_self)

end IGBlueprint.Lib.N78_Mzp
