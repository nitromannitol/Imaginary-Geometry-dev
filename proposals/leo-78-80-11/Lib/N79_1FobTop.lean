import IGBlueprint.Lib.N79_1FobMen
import IGBlueprint.Lib.N79_1FobTwr

/-!
# Node 79.1, second line: `ForeFieldStep` from its parts

`foreFieldStep_of`: the mean of the survey is the survivor mean (`mean_eq`), which is a function of the gap and of the past of the path; `tower_push` drops the rest of the record of
the stub.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fob

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N24_2Fin
open IGBlueprint.Lib.N29_1 (ExteriorRecord)
open IGBlueprint.Lib.N21_1Pair (RadialCode)

variable {p : PairParameters}

/-- The sample space is standard up to its representatives. -/
theorem std_wp (hp : p.good) : N22_1Fin.StdAe (wpField (ps p).r) := by
  have hr := N21_2.seed_r_pos (ps_good hp)
  exact ⟨PlaneField, inferInstance, LQGMetric.standardBorelSpace_distOn (⊤ : Window), fun k => k.rep, reduceField (ps p).r,
    N21_2.measurable_rep hr, N21_2.measurable_reduce _, ae_of_all _ fun k => N21_2.reduce_rep hr k⟩

/-- The survivor mean is read from the code of the past. -/
theorem surv_code {r r' : Radial} (h : r ∈ N21_3.Cset) (hl : r.life = ⊤) (h' : r' ∈ N21_3.Cset) (hl' : r'.life = ⊤) {t : ℝ≥0} (he : cod t r = cod t r')
    (a : CircleWord) (q C : ℝ) : r.survivorMean a q 0 C t = r'.survivorMean a q 0 C t ∧ r.dom t = r'.dom t := by
  have h1 : stp t r = stp t r' := by rw [← decode_cod h hl, he, decode_cod h' hl']
  have h2 : ∀ s : Radial, (stp t s).survivorMean a q 0 C t = s.survivorMean a q 0 C t := fun s => by
    unfold Radial.survivorMean
    rw [dom_stp le_rfl, g_stp le_rfl, atCut_stp le_rfl]
  exact ⟨by rw [← h2 r, h1, h2 r'], by rw [← dom_stp le_rfl r, h1, dom_stp le_rfl r']⟩

/-- What is asked of the triple is read from what is seen. -/
theorem seen_read : ∃ g : ExteriorRecord × RadialCode → ℝ × RadialCode, Measurable g ∧ ∀ (Y : Smp p → Radial) (φ : Smp p → DiskField) (t : ℝ≥0) (k : Smp p),
    seen t (trip p Y φ k) = g (obs p Y t k) := by
  refine ⟨fun y => (y.1.2.2.w - RMk.headV y.1.2.2, y.2), ?_, fun Y φ t k => Prod.ext ?_ rfl⟩
  · exact ((RMk.measurable_cw.comp measurable_fst.snd.snd).sub (RMk.measurable_headV.comp measurable_fst.snd.snd)).prodMk measurable_snd
  · show (one p k).X 1 = (one p k).w 1 - ((one p k).w 1 - (one p k).X 1)
    rw [sub_sub_cancel]

/-- **`ForeFieldStep` from its parts.** -/
theorem foreFieldStep_of (h1 : StartStep) (h2 : SurveyStep) (h3 : HeightStep) (h4 : ArcStep) (h5 : GrowStep) (h6 : BirthStep) : ForeFieldStep := by
  intro p hp v Y hYm hY
  obtain ⟨φ, hφ⟩ := h1 p hp v
  refine ⟨φ, hφ.meas, hφ.matches', fun t => ?_⟩
  obtain ⟨M, hM, hB⟩ := h2 p hp v Y φ hYm hY hφ t
  have hme := mean_eq hp h3 h4 h5 h6 hYm hY hφ hM hB
  have i0 : IsProbabilityMeasure (wpField (ps p).r) := (Classical.epsilon_spec
    (N21_2.existsUnique_isWPField_seed (ps_good hp)).exists : IsWPField (wpField (ps p).r)).1
  have hT : Measurable (trip p Y φ) := (measurable_gap hp).prodMk (hYm.prodMk hφ.meas)
  have hC : ∀ᵐ k ∂wpField (ps p).r, (trip p Y φ k).2.1 ∈ N21_3.Cset := hY.mono fun k hk => ⟨hk.marked.1.1, hk.marked.1.2.1⟩
  have iμ : IsProbabilityMeasure ((wpField (ps p).r).map (trip p Y φ)) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 i0
  obtain ⟨g, hg, hgs⟩ := seen_read (p := p)
  have hSm : Measurable (seen t ∘ trip p Y φ) := (measurable_seen t).comp hT
  have hle : Gt p Y t ≤ (inferInstance : MeasurableSpace (Smp p)) := N21_3.readSigma_le _ _
  have hread : ∀ A : Set (ℝ × RadialCode), MeasurableSet A → ∀ E : Set (Smp p), MeasurableSet E →
      (∀ᵐ k ∂wpField (ps p).r, k ∈ E ↔ seen t (trip p Y φ k) ∈ A) → MeasurableSet[Gt p Y t] E := fun A hA E hE h =>
    N22_1Fin.mem_readSigma.2 ⟨hE, g ⁻¹' A, hg hA, h.mono fun k hk => by rw [hk, hgs]; rfl⟩
  have hSG : MeasurableSpace.comap (seen t ∘ trip p Y φ) inferInstance ≤ Gt p Y t := by
    rintro _ ⟨A, hA, rfl⟩
    exact hread A hA _ (hSm hA) (ae_of_all _ fun _ => Iff.rfl)
  refine ⟨fun ψ => ?_, fun ψ χ E hE hEA => ?_, ?_⟩
  · -- the characters
    let R : ℝ × DiskPair → ℂ := fun z =>
      charGaussian (against (z.2.1.survivorMean (fore p v z.1) p.q 0 (cst p) t) ψ) (greenCov (z.2.1.dom t) ψ ψ)
    have hf : Integrable (fun z : ℝ × DiskPair => cis (z.2.2 ψ)) ((wpField (ps p).r).map (trip p Y φ)) :=
      N22_1Fin.integrable_test (measurable_snd.comp measurable_snd) ψ
    have hEm : MeasurableSet {c : ℝ × RadialCode | tsupport ψ ⊆ dm t c.2} := (measurableSet_dm t ψ.hasCompactSupport).preimage measurable_snd
    have hO : ∀ᵐ k ∂wpField (ps p).r, k ∈ {k | Y k ∈ N21_3.Cset ∧ (Y k).life = ⊤} := hY.mono fun k hk => ⟨⟨hk.marked.1.1, hk.marked.1.2.1⟩, hk.marked.2.1⟩
    have key := tower_push (std_wp hp) hT (measurable_seen t) hle hSG hf hEm (R := R) hO (fun x hx y hy hxy => by
        have e1 : gap p x = gap p y := congrArg Prod.fst hxy
        have e2 : cod t (Y x) = cod t (Y y) := congrArg Prod.snd hxy
        obtain ⟨a1, a2⟩ := surv_code hx.1 hx.2 hy.1 hy.2 e2 (fore p v (gap p y)) p.q (cst p)
        show charGaussian (against ((Y x).survivorMean (fore p v (gap p x)) p.q 0 (cst p) t) ψ) (greenCov ((Y x).dom t) ψ ψ) =
          charGaussian (against ((Y y).survivorMean (fore p v (gap p y)) p.q 0 (cst p) t) ψ) (greenCov ((Y y).dom t) ψ ψ)
        rw [e1, a1, a2]) (by
      filter_upwards [hM.char ψ, hme, hO] with k a1 a2 a3 a4
      have a5 : tsupport ψ ⊆ (Y k).dom t := by rw [← dm_cod a3.1 a3.2 t]; exact a4
      refine (a1 a5).trans ?_
      show _ = charGaussian (against ((Y k).survivorMean (fore p v (gap p k)) p.q 0 (cst p) t) ψ) _
      have a6 : against (M k) ψ = against ((Y k).survivorMean (fore p v (gap p k)) p.q 0 (cst p) t) ψ := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        by_cases hz : z ∈ tsupport ψ
        · simp only [a2 z (a5 hz)]
        · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
      rw [a6]; rfl)
    refine ae_push hp hT hC (q := fun z => tsupport ψ ⊆ z.2.1.dom t →
      condExp (readSigma ((wpField (ps p).r).map (trip p Y φ)) (seen t)) ((wpField (ps p).r).map (trip p Y φ)) (fun y => cis (y.2.2 ψ)) z = R z) ?_
    filter_upwards [key, hO] with k b1 b2 b3
    refine b1 ?_
    show tsupport ψ ⊆ dm t (cod t (Y k))
    rw [dm_cod b2.1 b2.2 t]; exact b3
  · -- the shifts
    have hEm : MeasurableSet E := N21_3.readSigma_le _ _ _ hE
    obtain ⟨-, A, hA, hEA'⟩ := N22_1Fin.mem_readSigma.1 hE
    have hE' : MeasurableSet[Gt p Y t] (trip p Y φ ⁻¹' E) := hread A hA _ (hT hEm) (ae_of_ae_map hT.aemeasurable hEA')
    have h := hM.shift ψ χ _ hE' (ae_of_ae_map hT.aemeasurable hEA)
    have hs : ∀ ξ : DiskTest, ∫ y in E, cis (y.2.2 ξ) ∂(wpField (ps p).r).map (trip p Y φ) = ∫ k in trip p Y φ ⁻¹' E, cis (φ k ξ) ∂wpField (ps p).r := fun ξ =>
      setIntegral_map (f := fun y : ℝ × DiskPair => cis (y.2.2 ξ)) hEm
        (N22_1Fin.integrable_test (h := fun y : ℝ × DiskPair => y.2.2) (measurable_snd.comp measurable_snd) ξ).aestronglyMeasurable hT.aemeasurable
    show ∫ y in E, cis (y.2.2 (ψ + dirTest χ)) ∂_ = _ * ∫ y in E, cis (y.2.2 ψ) ∂_
    rw [hs, hs]
    exact h
  · -- the mean is a distribution
    refine ae_push hp hT hC (q := fun z => ∃ N : DiskField, Represents N (z.2.1.dom t) (z.2.1.survivorMean (fore p v z.1) p.q 0 (cst p) t)) ?_
    filter_upwards [hM.rep, hme] with k ⟨N, hN⟩ h
    refine ⟨N, fun ψ hψ => (hN ψ hψ).trans (integral_congr_ae (ae_of_all _ fun z => ?_))⟩
    by_cases hz : z ∈ tsupport ψ
    · simp only [h z (hψ hz)]; rfl
    · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]

end IGBlueprint.Lib.N79_1Fob
