import DL78.CxWords
import IGBlueprint.Lib.N78_MvtTxt
import DL78.CxCond
import DL78.CxMass

/-! The same path step, before the landing test (w1): there is a finite measure `μ0` on (data, held) and a law `κp` of
the prefix such that on success the rest of the moving crossing has the terminal law `F`, restricted to the curves which
end on the receiver, and nothing is normalised. `cx_rest` follows from this by measure theory alone (CxRest.lean). Proved here from `cx_cond` (CxCond.lean, local) and
`cx_mass` (CxMass.lean, the weights). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters) (P : Measure DirectedPair)

theorem cx_before (L : LinesValuedOnce) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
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
  have h1 := cx_cond p P L hp hP u hu δ hm hf ht J hJ e S D htr j hc hH hT hS
  have h2 := cx_mass p P L hp hP u hu δ hm hf ht J hJ e S D htr j hc hH hT hS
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

end IGBlueprint.E3
