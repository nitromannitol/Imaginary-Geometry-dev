import IGBlueprint.Lib.N78_MufAsm
import IGBlueprint.Lib.N78_MokLnd
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N72_3FinKnd

/-!
# Node 78.1: the corrected `cx_flow`, and the assembly of `cross_exists` above it

`CxFlow` is the text of the other group (commit 2ba2c0b715ef, `CxFlow.lean`) with ONE more hypothesis `hU`, used for `j = true` only: the region of the
observation lies in the unit disk. Without it the text is false for `j = true`.

* `cxFlow_of_steps`: the corrected `cx_flow` from the open steps `GlueStep`, `ChordStep` (`N78_MokGlu`) and `CoverStep`, `TwinStep`, `LawStep`,
  `KeptMeas`, `HitMeas` (`N78_MufTxt`).
* `cross_of_flow`: the proof of `cross_exists_of_parts` (`CxRoot.lean` of the same commit, by w1, unchanged from the line `unfold CxHeldOK` on), for one
  source and one `j`, from the conclusions of `cx_held`, `cx_term`, `cx_split`, `cx_rest` and the corrected `cx_flow`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ProbabilityTheory

namespace IGBlueprint.Lib.N78_Muf
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3

attribute [-instance] IGBlueprint.curveTopology

/-- **The corrected text of `cx_flow`.** -/
def CxFlow : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u → ∀ δ : Decor,
  (∀ e, Measurable (δ e)) → Measurable δ.field → TrueData p P δ → ∀ J : Measure DirectedPair, J = P → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
    AEMeasurable (S.trial δ u D) S.μ → ∀ j : Bool,
      (j = true → ∀ᵐ x ∂onSuccess (S.R δ u D), x.data.outer.region ⊆ pt '' Metric.ball 0 1) →
      CxHeldOK p j (onSuccess (S.R δ u D)) → CxTermOK p j (onSuccess (S.R δ u D)) → CxSplitOK p j (onSuccess (S.R δ u D)) →
    let σ := onSuccess (S.R δ u D)
    let ρs := σ.map (cxW j)
    AEMeasurable (cxDraw p j σ) ρs ∧ ∀ᵐ w ∂ρs, (∀ᵐ b ∂cxPre p j σ w, b.finish = (cxTerm p j w).1) ∧
      IsProbabilityMeasure (cxDraw p j σ w) ∧ FlowPart w.1 p w.2 (!j) (cxDraw p j σ w)

theorem cxFlow_of_free (hJ : N78_Mok.JoinStep) (hF : FreePieces) : CxFlow := by
  intro p P hp hP u hu δ hm hf ht J hJP e S D htr j hU hH hT hS
  obtain ⟨K, hK, hL⟩ := hF p P hp hP u hu δ hm hf ht J hJP e S D htr j hU hH
  exact draw_of_pieces hp hJ hH hT hS hK hL

/-- **The corrected `cx_flow` from the open steps.** -/
theorem cxFlow_of_steps (hG : N78_Mok.GlueStep) (hC : N78_Mok.ChordStep) (hcov : CoverStep) (htw : TwinStep) (hlaw : LawStep) (hkm : KeptMeas)
    (hhm : HitMeas) : CxFlow := cxFlow_of_free (N78_Mok.joinStep_of hG hC) (steps_free hcov htw hlaw hkm hhm)

end IGBlueprint.Lib.N78_Muf

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece
attribute [-instance] IGBlueprint.curveTopology

/-- **The assembly of `cross_exists` with the corrected `cx_flow`**, for one source and one `j`. -/
theorem cross_of_flow (hflow : N78_Muf.CxFlow) (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (u : ℝ)
    (hu : SingleTips P u) (δ : Decor) (hm : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (ht : TrueData p P δ)
    (J : Measure DirectedPair) (hJ : J = P) (e : Exp) (S : Source p J e) (D : ℝ) (htr : AEMeasurable (S.trial δ u D) S.μ) (j : Bool)
    (hU : j = true → ∀ᵐ x ∂onSuccess (S.R δ u D), x.data.outer.region ⊆ pt '' Metric.ball 0 1)
    (h3 : CxHeldOK p j (onSuccess (S.R δ u D))) (h1 : CxTermOK p j (onSuccess (S.R δ u D))) (h2 : CxSplitOK p j (onSuccess (S.R δ u D)))
    (h5 : ∫⁻ w, ((cxTerm p j w).2 (cxLands j w))⁻¹ ∂(onSuccess (S.R δ u D)).map (cxW j) ≠ ⊤ ∧
      ∀ (A : Set (AnnularCut × Curve)) (B1 B2 : Set Curve), MeasurableSet A → MeasurableSet B1 → MeasurableSet B2 →
        (onSuccess (S.R δ u D)) {x | cxW j x ∈ A ∧ cxPref p j x ∈ B1 ∧ cxRest p j x ∈ B2} =
          ∫⁻ w in A, cxPre p j (onSuccess (S.R δ u D)) w B1 * ((cxTerm p j w).2 (B2 ∩ cxLands j w) / (cxTerm p j w).2 (cxLands j w))
            ∂(onSuccess (S.R δ u D)).map (cxW j)) :
    ∃ (ρ0 : Measure (AnnularCut × Curve)) (κ : AnnularCut × Curve → Measure Curve),
      IsFiniteMeasure ρ0 ∧ (∀ w, IsProbabilityMeasure (κ w)) ∧ AEMeasurable κ ρ0 ∧
      (∀ (A : Set (AnnularCut × Curve)) (B : Set Curve), MeasurableSet A → MeasurableSet B →
        (S.R δ u D) {x | ((x.data, pr x.crossing j) ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} =
          ∫⁻ w in A, κ w (B ∩ {B : Curve | B.finish ∈ w.1.receive (!j)}) ∂ρ0) ∧
      ∀ᵐ w ∂ρ0, CutHeld p j w ∧ FlowPart w.1 p w.2 (!j) (κ w) := by
  have h4 := hflow p P hp hP u hu δ hm hf ht J hJ e S D htr j hU h3 h1 h2
  dsimp only at h4
  unfold CxHeldOK at h3
  unfold CxTermOK at h1
  unfold CxSplitOK at h2
  set σ := onSuccess (S.R δ u D) with hσ
  set ρs := σ.map (cxW j) with hρs
  obtain ⟨-, hFm, hT⟩ := h1
  obtain ⟨hPm, hRm, hS⟩ := h2
  obtain ⟨hκm, hF⟩ := h4
  obtain ⟨hfin, hid⟩ := h5
  -- measurability of the fields of a trial
  have obsT : Measurable fun x : OuterTrial =>
      (x.observation, x.data, x.auxiliary, x.crossing, x.full, x.field, x.test) := comap_measurable _
  have mdata : Measurable fun x : OuterTrial => x.data := obsT.snd.fst
  have mcr : Measurable fun x : OuterTrial => x.crossing := obsT.snd.snd.snd.fst
  have mtest : Measurable fun x : OuterTrial => x.test := obsT.snd.snd.snd.snd.snd.snd
  have mpr : ∀ i : Bool, Measurable fun x : OuterTrial => pr x.crossing i := by
    intro i
    cases i
    · exact mcr.fst
    · exact mcr.snd
  have mW : Measurable (cxW j) := mdata.prodMk (mpr j)
  have mC : Measurable (cxC j) := mpr (!j)
  -- the terminal law, made a probability everywhere
  set F : AnnularCut × Curve → Measure Curve := fun w => (cxTerm p j w).2 with hFdef
  set F' : AnnularCut × Curve → Measure Curve := fun w =>
    if IsProbabilityMeasure (F w) then F w else Measure.dirac default with hF'def
  have hF'p : ∀ w, IsProbabilityMeasure (F' w) := by
    intro w
    simp only [hF'def]
    split_ifs with h
    · exact h
    · infer_instance
  have hF'eq : F' =ᵐ[ρs] F := by
    filter_upwards [hT] with w hw
    exact if_pos hw.2.1
  have hF'm : AEMeasurable F' ρs := hFm.congr hF'eq.symm
  have hr := IGBlueprint.E3.lands_measurable j F' hF'p ρs hF'm (h3.mono fun w h => h.1.1)
  set g : AnnularCut × Curve → ℝ≥0∞ := fun w => F w (cxLands j w) with hgdef
  set r := hr.mk _ with hrdef
  have hrm : Measurable r := hr.measurable_mk
  have hre : ∀ᵐ w ∂ρs, r w = (F w).restrict (cxLands j w) := by
    filter_upwards [hr.ae_eq_mk, hF'eq] with w a b
    rw [← b]
    exact a.symm
  have hrg : ∀ᵐ w ∂ρs, r w univ = g w := by
    filter_upwards [hre] with w hw
    rw [hw, Measure.restrict_apply_univ]
  have hgm : AEMeasurable g ρs :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hrm).aemeasurable.congr hrg
  have hg0 : ∀ᵐ w ∂ρs, g w ≠ 0 := by
    filter_upwards [ae_lt_top' hgm.inv hfin] with w hw h0
    rw [Pi.inv_apply, h0, ENNReal.inv_zero] at hw
    exact lt_irrefl _ hw
  have hg1 : ∀ᵐ w ∂ρs, g w ≠ ⊤ := by
    filter_upwards [hT] with w hw
    haveI : IsProbabilityMeasure (F w) := hw.2.1
    exact measure_ne_top _ _
  -- the terminal law conditioned on landing, as a kernel
  set η1 : AnnularCut × Curve → Measure Curve := fun w =>
    if r w univ = 0 ∨ r w univ = ⊤ then Measure.dirac default else (r w univ)⁻¹ • r w with hη1def
  have hu1 : Measurable fun w => r w univ := (Measure.measurable_coe MeasurableSet.univ).comp hrm
  have hη1m : Measurable η1 := by
    refine Measurable.ite ((hu1 (measurableSet_singleton 0)).union (hu1 (measurableSet_singleton ⊤)))
      measurable_const (Measure.measurable_of_measurable_coe _ fun s hs => ?_)
    simp only [Measure.smul_apply, smul_eq_mul]
    exact hu1.inv.mul ((Measure.measurable_coe hs).comp hrm)
  let η : Kernel (AnnularCut × Curve) Curve := ⟨η1, hη1m⟩
  haveI : IsMarkovKernel η := by
    refine ⟨fun w => ?_⟩
    show IsProbabilityMeasure (η1 w)
    simp only [hη1def]
    split_ifs with h
    · infer_instance
    · push Not at h
      refine ⟨?_⟩
      rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h.1 h.2]
  have hη : ∀ᵐ w ∂ρs, η w = (g w)⁻¹ • (F w).restrict (cxLands j w) := by
    filter_upwards [hre, hrg, hg0, hg1] with w a b c d
    show η1 w = _
    simp only [hη1def]
    rw [if_neg (by rw [b]; exact not_or.2 ⟨c, d⟩), b, a]
  set pre := cxPre p j σ with hpre
  haveI : IsMarkovKernel pre := by
    rw [hpre]
    unfold cxPre
    infer_instance
  -- the law of (data and held, prefix, rest)
  set T : OuterTrial → (AnnularCut × Curve) × (Curve × Curve) := fun x => (cxW j x, (cxPref p j x, cxRest p j x))
    with hTdef
  have hTm : AEMeasurable T σ := mW.aemeasurable.prodMk (hPm.prodMk hRm)
  have hlaw : σ.map T = ρs ⊗ₘ (pre ×ₖ η) := by
    refine Measure.ext_prod₃_iff.2 fun {A B1 B2} hA hB1 hB2 => ?_
    rw [Measure.map_apply_of_aemeasurable hTm (hA.prod (hB1.prod hB2)), Measure.compProd_apply_prod hA (hB1.prod hB2)]
    have hset : T ⁻¹' (A ×ˢ B1 ×ˢ B2) = {x | cxW j x ∈ A ∧ cxPref p j x ∈ B1 ∧ cxRest p j x ∈ B2} := rfl
    rw [hset, hid A B1 B2 hA hB1 hB2]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hη] with w hw
    rw [Kernel.prod_apply, Measure.prod_prod, hw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB2,
      ENNReal.div_eq_inv_mul]
  -- the measure and the kernel of the statement
  set κ : AnnularCut × Curve → Measure Curve := fun w =>
    if IsProbabilityMeasure (cxDraw p j σ w) then cxDraw p j σ w else Measure.dirac default with hκdef
  have hκp : ∀ w, IsProbabilityMeasure (κ w) := by
    intro w
    simp only [hκdef]
    split_ifs with h
    · exact h
    · infer_instance
  have hκeq : ∀ᵐ w ∂ρs, κ w = cxDraw p j σ w := by
    filter_upwards [hF] with w hw
    exact if_pos hw.2.1
  set ρ0 := ρs.withDensity (fun w => (g w)⁻¹) with hρ0
  have hac : ρ0 ≪ ρs := withDensity_absolutelyContinuous _ _
  refine ⟨ρ0, κ, isFiniteMeasure_withDensity hfin, hκp, (hκm.congr (hκeq.mono fun _ h => h.symm)).mono_ac hac, ?_, ?_⟩
  swap
  · refine hac.ae_le ?_
    filter_upwards [h3, hF, hκeq] with w a b c
    exact ⟨a.1, c ▸ b.2.2⟩
  intro A B hA hB
  have mj : Measurable fun z : Curve × Curve => z.1.join z.2 := IGBlueprint.Lib.CurveMeas.measurable_join
  set E : Set ((AnnularCut × Curve) × (Curve × Curve)) := {z | z.1 ∈ A ∧ z.2.1.join z.2.2 ∈ B} with hE
  have hEm : MeasurableSet E := (measurable_fst hA).inter (mj.comp measurable_snd hB)
  have hL : (S.R δ u D) {x | ((x.data, pr x.crossing j) ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} =
      σ (T ⁻¹' E) := by
    have hQ : MeasurableSet {x : OuterTrial | cxW j x ∈ A ∧ cxC j x ∈ B} := (mW hA).inter (mC hB)
    have e1 : σ (T ⁻¹' E) = σ {x | cxW j x ∈ A ∧ cxC j x ∈ B} := by
      refine measure_congr (Filter.eventuallyEq_set.2 ?_)
      filter_upwards [hS] with x hx
      show cxW j x ∈ A ∧ (cxPref p j x).join (cxRest p j x) ∈ B ↔ cxW j x ∈ A ∧ cxC j x ∈ B
      rw [← hx.1]
    rw [e1, hσ]
    unfold onSuccess
    rw [Measure.restrict_apply hQ]
    rfl
  rw [hL, ← Measure.map_apply_of_aemeasurable hTm hEm, hlaw, Measure.compProd_apply hEm]
  change _ = ∫⁻ w in A, κ w (B ∩ cxLands j w) ∂ρs.withDensity g⁻¹
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ _ hgm.inv.restrict _ hA
      (ae_restrict_of_ae (hg0.mono fun w h => ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 h))),
    ← lintegral_indicator hA]
  refine lintegral_congr_ae ?_
  filter_upwards [hη, hF, hT, hκeq, h3] with w a b c d f
  by_cases hw : w ∈ A
  swap
  · have : Prod.mk w ⁻¹' E = ∅ := by
      ext z
      simp [hE, hw]
    rw [this, measure_empty, indicator_of_notMem hw]
  have hsec : Prod.mk w ⁻¹' E = (fun z : Curve × Curve => z.1.join z.2) ⁻¹' B := by
    ext z
    simp [hE, hw]
  haveI : IsProbabilityMeasure (F w) := c.2.1
  rw [indicator_of_mem hw, hsec, Kernel.prod_apply, a, Pi.mul_apply, d]
  show ((pre w).prod ((g w)⁻¹ • (F w).restrict (cxLands j w))) _ = (g w)⁻¹ * cxDraw p j σ w (B ∩ cxLands j w)
  unfold cxDraw
  rw [Measure.prod_smul_right, Measure.smul_apply, smul_eq_mul, Measure.map_apply mj (hB.inter f.2), ← hpre]
  show _ = _ * ((pre w).prod (F w)) _
  congr 1
  have hrs : (pre w).prod ((F w).restrict (cxLands j w)) =
      ((pre w).prod (F w)).restrict (univ ×ˢ cxLands j w) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hrs, Measure.restrict_apply (mj hB)]
  refine measure_congr (Filter.eventuallyEq_set.2 ?_)
  have h1' : ∀ᵐ z ∂(pre w).prod (F w), z.1.finish = (cxTerm p j w).1 :=
    Measure.quasiMeasurePreserving_fst.ae b.1
  have h2' : ∀ᵐ z ∂(pre w).prod (F w), z.2.start = (cxTerm p j w).1 :=
    Measure.quasiMeasurePreserving_snd.ae c.2.2
  filter_upwards [h1', h2'] with z x y
  have hfin' : (z.1.join z.2).finish = z.2.finish :=
    IGBlueprint.Lib.N72_3Fin.finish_join (x.trans y.symm)
  have key : z.1.join z.2 ∈ cxLands j w ↔ z.2 ∈ cxLands j w := by
    show (z.1.join z.2).finish ∈ w.1.receive (!j) ↔ z.2.finish ∈ w.1.receive (!j)
    rw [hfin']
  simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and]
  exact and_congr_right fun _ => key.symm

end IGBlueprint.E3
