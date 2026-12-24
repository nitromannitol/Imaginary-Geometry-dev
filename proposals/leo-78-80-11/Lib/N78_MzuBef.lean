import IGBlueprint.Lib.N78_MzfTxt
import IGBlueprint.Lib.N78_MokLnd

/-!
# Node 78.1: `cx_before` and `cx_rest` from the text of `cx_cond`

Twins of `cx_before`, `cx_rest` (`N78_MylBef`; proofs of the other group, commit 949428d3c760): the hypothesis `hcond : N78_Mzf.CxCond` stands in place of `hsame : CxSame`. Nothing else is changed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ProbabilityTheory

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The rest of the moving crossing before the landing test: the terminal law restricted to the landing, not normalised. -/
theorem cx_beforeC (hcond : N78_Mzf.CxCond) (hmass : CxMass) (L : LinesValuedOnce) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ)
    (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (hc : TargetChange) (hH : CxHeldOK p j (onSuccess (S.R δ u D))) (hT : CxTermOK p j (onSuccess (S.R δ u D))) (hS : CxSplitOK p j (onSuccess (S.R δ u D))) :
    let σ := onSuccess (S.R δ u D)
    let F := fun w => (cxTerm p j w).2
    ∃ (μ0 : Measure (AnnularCut × Curve)) (κp : Kernel (AnnularCut × Curve) Curve), IsFiniteMeasure μ0 ∧
      IsMarkovKernel κp ∧ AEMeasurable (fun w => F w (cxLands j w)) μ0 ∧
      ∀ (A : Set (AnnularCut × Curve)) (B1 B2 : Set Curve), MeasurableSet A → MeasurableSet B1 → MeasurableSet B2 →
        σ {x | cxW j x ∈ A ∧ cxPref p j x ∈ B1 ∧ cxRest p j x ∈ B2} = ∫⁻ w in A, κp w B1 * F w (B2 ∩ cxLands j w) ∂μ0 := by
  have h1 := hcond L p P hp hP u hu δ hm hf ht J hJ e S D htr j hc hH hT hS
  have h2 := hmass L p P hp hP u hu δ hm hf ht J hJ e S D htr j hc hH hT hS
  dsimp only at h1 h2 ⊢
  set σ := onSuccess (S.R δ u D) with hσ
  set ρs := σ.map (cxW j) with hρs
  set F : AnnularCut × Curve → Measure Curve := fun w => (cxTerm p j w).2 with hFdef
  set g : AnnularCut × Curve → ℝ≥0∞ := fun w => F w (cxLands j w) with hgdef
  obtain ⟨-, -, -, -, hid⟩ := h1
  have obsT : Measurable fun x : OuterTrial =>
      (x.observation, x.data, x.auxiliary, x.crossing, x.full, x.field, x.test) := comap_measurable _
  have mcr : Measurable fun x : OuterTrial => x.crossing := obsT.snd.snd.snd.fst
  have mW : Measurable (cxW j) := by
    refine obsT.snd.fst.prodMk ?_
    cases j
    · exact mcr.fst
    · exact mcr.snd
  have hPm : AEMeasurable (cxPref p j) σ := hS.1
  -- the restriction of the terminal law to the landing event, measurable in the data
  obtain ⟨-, hFm, hTa⟩ := hT
  set F' : AnnularCut × Curve → Measure Curve := fun w =>
    if IsProbabilityMeasure (F w) then F w else Measure.dirac default with hF'def
  have hF'p : ∀ w, IsProbabilityMeasure (F' w) := by
    intro w
    simp only [hF'def]
    split_ifs with h
    · exact h
    · infer_instance
  have hF'eq : F' =ᵐ[ρs] F := by
    filter_upwards [hTa] with w hw
    exact if_pos hw.2.1
  have hF'm : AEMeasurable F' ρs := hFm.congr hF'eq.symm
  have hr := IGBlueprint.E3.lands_measurable j F' hF'p ρs hF'm (hH.mono fun w h => h.1.1)
  set r := hr.mk _ with hrdef
  have hrm : Measurable r := hr.measurable_mk
  have hre : ∀ᵐ w ∂ρs, r w = (F w).restrict (cxLands j w) := by
    filter_upwards [hr.ae_eq_mk, hF'eq] with w a b
    rw [← b]
    exact a.symm
  have hgm : AEMeasurable g ρs := by
    refine ((Measure.measurable_coe MeasurableSet.univ).comp hrm).aemeasurable.congr (hre.mono fun w hw => ?_)
    show r w univ = g w
    rw [hw, Measure.restrict_apply_univ]
  have hlt : ∀ᵐ w ∂ρs, (g w)⁻¹ < ⊤ := ae_lt_top' hgm.inv h2
  set μ0 := ρs.withDensity (fun w => (g w)⁻¹) with hμ0
  refine ⟨μ0, cxPre p j σ, isFiniteMeasure_withDensity h2, ?_, hgm.mono_ac (withDensity_absolutelyContinuous _ _), ?_⟩
  · unfold cxPre; infer_instance
  intro A B1 B2 hA hB1 hB2
  set k : AnnularCut × Curve → ℝ≥0∞ := fun w => (r w univ)⁻¹ * r w B2 with hk
  have hkm : Measurable k :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hrm).inv.mul ((Measure.measurable_coe hB2).comp hrm)
  haveI : IsMarkovKernel (cxPre p j σ) := by unfold cxPre; infer_instance
  have hlaw : σ.map (fun x => (cxW j x, cxPref p j x)) = ρs ⊗ₘ cxPre p j σ :=
    (compProd_map_condDistrib mW.aemeasurable hPm).symm
  have hL : σ {x | cxW j x ∈ A ∧ cxPref p j x ∈ B1 ∧ cxRest p j x ∈ B2} =
      ∫⁻ w in A, k w * cxPre p j σ w B1 ∂ρs := by
    have e0 : {x | cxW j x ∈ A ∧ cxPref p j x ∈ B1 ∧ cxRest p j x ∈ B2} =
        {x | (cxW j x, cxPref p j x) ∈ A ×ˢ B1 ∧ cxRest p j x ∈ B2} := by
      ext x; simp [and_assoc]
    rw [e0, hid (A ×ˢ B1) B2 (hA.prod hB1) hB2]
    have e1 : ∫⁻ x in (fun x => (cxW j x, cxPref p j x)) ⁻¹' (A ×ˢ B1),
          ((F (cxW j x) (cxLands j (cxW j x)))⁻¹ • (F (cxW j x)).restrict (cxLands j (cxW j x))) B2 ∂σ =
        ∫⁻ x in (fun x => (cxW j x, cxPref p j x)) ⁻¹' (A ×ˢ B1), k (cxW j x) ∂σ := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [ae_of_ae_map mW.aemeasurable hre] with x hx
      simp only [hk, hx, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    have hpair : AEMeasurable (fun x => (cxW j x, cxPref p j x)) σ := mW.aemeasurable.prodMk hPm
    have e2 : ∫⁻ x in (fun x => (cxW j x, cxPref p j x)) ⁻¹' (A ×ˢ B1), k (cxW j x) ∂σ =
        ∫⁻ z in A ×ˢ B1, k z.1 ∂(σ.map (fun x => (cxW j x, cxPref p j x))) := by
      rw [Measure.restrict_map_of_aemeasurable hpair (hA.prod hB1)]
      exact (lintegral_map' (f := fun z : (AnnularCut × Curve) × Curve => k z.1) (hkm.comp measurable_fst).aemeasurable
        hpair.restrict).symm
    refine e1.trans (e2.trans ?_)
    rw [hlaw]
    refine (Measure.setLIntegral_compProd (f := fun z : (AnnularCut × Curve) × Curve => k z.1)
      (hkm.comp measurable_fst) hA hB1).trans ?_
    simp only [setLIntegral_const]
  rw [hL, hμ0, restrict_withDensity hA,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ (ρs.restrict A) (f := fun w => (g w)⁻¹) hgm.inv.restrict
      (ae_restrict_of_ae hlt)]
  refine lintegral_congr_ae (ae_restrict_of_ae (hre.mono fun w hw => ?_))
  show k w * cxPre p j σ w B1 = (g w)⁻¹ * (cxPre p j σ w B1 * F w (B2 ∩ cxLands j w))
  have a1 : r w univ = g w := by rw [hw, Measure.restrict_apply_univ]
  have a2 : r w B2 = F w (B2 ∩ cxLands j w) := by rw [hw, Measure.restrict_apply hB2]
  simp only [hk, a1, a2]
  ring

/-- The rest of the moving crossing on success, and the weights are integrable. -/
theorem cx_restC (hcond : N78_Mzf.CxCond) (hmass : CxMass) (L : LinesValuedOnce) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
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
  have h := cx_beforeC p P hcond hmass L hp hP u hu δ hm hf ht J hJ e S D htr j hc hH hT hS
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
