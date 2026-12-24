import DL78.CxWords
import IGBlueprint.Lib.N78_MvtTxt
import DL78.CxBefore

/-! Piece 5 of `cross_exists`, the same path step (w1): given the data, the held crossing and the prefix, the rest of the
moving crossing is the flow line of the terminal word conditioned to end on the receiver; and the weights `1 / mass`
are integrable (they give back the law before the tests). Proved from `cx_before`
(CxBefore.lean) by measure theory. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (P : Measure DirectedPair)

theorem cx_rest (L : LinesValuedOnce) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (hc : TargetChange) (hH : CxHeldOK p j (onSuccess (S.R δ u D))) (hT : CxTermOK p j (onSuccess (S.R δ u D))) (hS : CxSplitOK p j (onSuccess (S.R δ u D))) :
    let σ := onSuccess (S.R δ u D)
    let ρs := σ.map (cxW j)
    let F := fun w => (cxTerm p j w).2
    ∫⁻ w, (F w (cxLands j w))⁻¹ ∂ρs ≠ ⊤ ∧
    ∀ (A : Set (AnnularCut × Curve)) (B1 B2 : Set Curve), MeasurableSet A → MeasurableSet B1 → MeasurableSet B2 →
      σ {x | cxW j x ∈ A ∧ cxPref p j x ∈ B1 ∧ cxRest p j x ∈ B2} =
        ∫⁻ w in A, cxPre p j σ w B1 * (F w (B2 ∩ cxLands j w) / F w (cxLands j w)) ∂ρs := by
  have h := cx_before p P L hp hP u hu δ hm hf ht J hJ e S D htr j hc hH hT hS
  dsimp only at h ⊢
  obtain ⟨μ0, κp, hμ0, hκ1, hgm, hid⟩ := h
  set σ := onSuccess (S.R δ u D) with hσ
  set ρs := σ.map (cxW j) with hρs
  set g : AnnularCut × Curve → ℝ≥0∞ := fun w => (cxTerm p j w).2 (cxLands j w) with hg
  have obsT : Measurable fun x : OuterTrial =>
      (x.observation, x.data, x.auxiliary, x.crossing, x.full, x.field, x.test) := comap_measurable _
  have mcr : Measurable fun x : OuterTrial => x.crossing := obsT.snd.snd.snd.fst
  have mW : Measurable (cxW j) := by
    refine obsT.snd.fst.prodMk ?_
    cases j
    · exact mcr.fst
    · exact mcr.snd
  -- the law of (data, held) on success is `μ0` weighted by the landing mass
  have hρ : ρs = μ0.withDensity g := by
    refine Measure.ext fun A hA => ?_
    have h1 := hid A univ univ hA MeasurableSet.univ MeasurableSet.univ
    simp only [mem_univ, and_true, measure_univ, one_mul, univ_inter] at h1
    rw [hρs, Measure.map_apply mW hA, withDensity_apply _ hA]
    exact h1
  have hgt : ∀ᵐ w ∂μ0, g w < ⊤ := by
    refine ae_lt_top' hgm ?_
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hρ]
    exact measure_ne_top _ _
  have hchange : ∀ (A : Set (AnnularCut × Curve)), MeasurableSet A → ∀ φ : AnnularCut × Curve → ℝ≥0∞,
      ∫⁻ w in A, φ w ∂ρs = ∫⁻ w in A, g w * φ w ∂μ0 := by
    intro A hA φ
    rw [hρ, restrict_withDensity hA,
      lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hgm.restrict (ae_restrict_of_ae hgt)]
    rfl
  -- `κp` is the conditional law of the prefix
  have hPm : AEMeasurable (cxPref p j) σ := hS.1
  have hpre : ∀ᵐ w ∂ρs, cxPre p j σ w = κp w := by
    refine condDistrib_ae_eq_of_measure_eq_compProd mW.aemeasurable hPm ?_
    symm
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.compProd_apply_prod hA hB, Measure.map_apply_of_aemeasurable
      (mW.aemeasurable.prodMk hPm) (hA.prod hB), hchange A hA]
    have h1 := hid A B univ hA hB MeasurableSet.univ
    simp only [mem_univ, and_true, univ_inter] at h1
    refine (lintegral_congr fun w => ?_).trans h1.symm
    exact mul_comm _ _
  constructor
  · have h1 := hchange univ MeasurableSet.univ (fun w => (g w)⁻¹)
    simp only [setLIntegral_univ] at h1
    change ∫⁻ w, (g w)⁻¹ ∂ρs ≠ ⊤
    rw [h1]
    refine ne_top_of_le_ne_top (measure_ne_top μ0 univ) ?_
    rw [← lintegral_one]
    exact lintegral_mono fun w => ENNReal.mul_inv_le_one _
  · intro A B1 B2 hA h1 h2
    rw [hid A B1 B2 hA h1 h2]
    have e1 : ∫⁻ w in A, cxPre p j σ w B1 * ((cxTerm p j w).2 (B2 ∩ cxLands j w) / g w) ∂ρs =
        ∫⁻ w in A, κp w B1 * ((cxTerm p j w).2 (B2 ∩ cxLands j w) / g w) ∂ρs :=
      lintegral_congr_ae (ae_restrict_of_ae (hpre.mono fun w hw => by simp only [hw]))
    refine Eq.trans ?_ e1.symm
    rw [hchange A hA]
    refine lintegral_congr_ae (ae_restrict_of_ae (hgt.mono fun w hw => ?_))
    have hle : (cxTerm p j w).2 (B2 ∩ cxLands j w) ≤ g w := measure_mono inter_subset_right
    rcases eq_or_ne (g w) 0 with h0 | h0
    · have h00 : (cxTerm p j w).2 (B2 ∩ cxLands j w) = 0 := le_antisymm (hle.trans h0.le) bot_le
      simp only [h00, h0, mul_zero, zero_mul]
    · show κp w B1 * (cxTerm p j w).2 (B2 ∩ cxLands j w) =
        g w * (κp w B1 * ((cxTerm p j w).2 (B2 ∩ cxLands j w) / g w))
      rw [mul_left_comm, ENNReal.mul_div_cancel h0 hw.ne]

end IGBlueprint.E3
