import IGBlueprint.Lib.N79_1FopSeg
import IGBlueprint.Lib.N24_2FinPath

/-!
# Node 79.1: `PathMoveStep`

`pathMoveStep_of : LayerStep → KernelStep → FlowStep → PathMoveStep`: the coupling of the path for the mark `w` with a path whose law is absolutely continuous for the
mark `w'`, with the same driver up to `T` if the tip stays off the closed disc about `cis w`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fop

open IGBlueprint IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N79_1Fom IGBlueprint.Lib.N21_1Pair
open InteractingSLE

variable {q α β w w' v ε : ℝ} {T : ℝ≥0}

theorem ae_start (hq : flowing q) (hα : -2 < α) (hβ : -2 < β) (hw : w - v ∈ Ioo 0 (2 * π)) :
    ∀ᵐ r ∂radial q 0 (forceWord w v α β), r.W 0 = v ∧ radialTip r.W 0 = cis v := by
  filter_upwards [ae_forceWord hq hα hβ ⟨hw.1.le, hw.2.le⟩] with r h
  have e0 : RadSew.shiftW r.W 0 = r.W := funext fun u => by simp [RadSew.shiftW]
  have hg : diskGenerated r.W 0 := e0 ▸ h.1.gen 0 0
  exact ⟨h.2.2.2.2.2, by rw [N20_2.radialTip_time_zero hg, h.2.2.2.2.2]⟩

/-- In the degenerate cases the paths are independent. -/
theorem moved_prod (hq : flowing q) (hα : -2 < α) (hβ : -2 < β) (hw : w - v ∈ Ioo 0 (2 * π)) (hw' : w' - v ∈ Ioo 0 (2 * π))
    (h : T = 0 ∨ cis v ∈ closedBall (cis w) ε) :
    Moved q α β w w' v ε T ((radial q 0 (forceWord w v α β)).prod (radial q 0 (forceWord w' v α β))) := by
  have p1 : IsProbabilityMeasure (radial q 0 (forceWord w v α β)) := N21_1Parts.isProbabilityMeasure_radial hq.1 (forceWord_ordered ⟨hw.1.le, hw.2.le⟩)
  have p2 : IsProbabilityMeasure (radial q 0 (forceWord w' v α β)) := N21_1Parts.isProbabilityMeasure_radial hq.1 (forceWord_ordered ⟨hw'.1.le, hw'.2.le⟩)
  refine ⟨inferInstance, Measure.fst_prod, Measure.snd_prod.absolutelyContinuous, ?_⟩
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := radial q 0 (forceWord w v α β)) (ν := radial q 0 (forceWord w' v α β))).ae (ae_start hq hα hβ hw)
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := radial q 0 (forceWord w v α β)) (ν := radial q 0 (forceWord w' v α β))).ae (ae_start hq hα hβ hw')
  filter_upwards [h1, h2] with z hz1 hz2 hoff t ht
  rcases h with h | h
  · rw [h, le_zero_iff] at ht
    rw [ht, hz1.1, hz2.1]
  · exact absurd (hz1.2 ▸ h) (hoff 0 zero_le)

/-- A property of the path for almost every sample point. -/
theorem ae_good (hq : flowing q) (hα : -2 < α) (hβ : -2 < β) (hw : w - v ∈ Ioo 0 (2 * π)) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial} {B : ℝ≥0 → Ω → ℝ} (hX : RadialSDE q 0 (forceWord w v α β) P F X B)
    (hXf : ∀ ω, (X ω).frozen (forceWord w v α β)) (hm : P.map X = radial q 0 (forceWord w v α β)) :
    ∀ᵐ ω ∂P, Good q α β w v (X ω) (B · ω) := by
  have hx : w - v ∈ Icc 0 (2 * π) := ⟨hw.1.le, hw.2.le⟩
  have h1 := ae_of_ae_map hX.2.1.aemeasurable (hm.symm ▸ ae_forceWord hq hα hβ hx)
  have h2 := ae_of_ae_map hX.2.1.aemeasurable (hm.symm ▸ ae_force hq hα hβ hw)
  have h3 := ae_of_ae_map hX.2.1.aemeasurable (hm.symm ▸ ae_radialValidityEvent (μ := 0) hq.1 (forceWord_ordered (α := α) (β := β) hx))
  filter_upwards [h1, h2, h3, hX.2.2.2.2] with ω g1 g2 g3 g4
  refine ⟨g4, g2.1, g1.2.2.2.2.2, fun t => g2.2.2 t (by rw [g2.1]; exact ENNReal.coe_lt_top), ?_,
    energy_of_event ⟨(hXf ω).1, (hXf ω).2.1⟩ g3 g2.1⟩
  have h4 : radialTip (X ω).W = fun t => Complex.exp (Complex.I * N23_1.radialCoverTip (X ω).W t) := funext fun t => (g1.2.2.2.1 t).symm
  rw [h4]
  exact Complex.continuous_exp.comp (continuous_const.mul g1.2.1)

/-- Two continuous paths, off a null set: a retract of a standard Borel space. -/
theorem stdAe_two {J : Measure (Radial × Radial)} (h : ∀ᵐ z ∂J, z.1 ∈ N21_3.Cset ∧ z.2 ∈ N21_3.Cset) : N22_1Fin.StdAe J :=
  ⟨RadialCode × RadialCode, inferInstance, inferInstance, Prod.map encodeRadial encodeRadial, Prod.map decodeRadial decodeRadial,
    measurable_encodeRadial.prodMap measurable_encodeRadial, measurable_decodeRadial.prodMap measurable_decodeRadial,
    h.mono fun _ hz => Prod.ext (decodeRadial_encode hz.1) (decodeRadial_encode hz.2)⟩

theorem ae_cset (hq : 0 < q) {a : CircleWord} (ha : a.ordered) : ∀ᵐ r ∂radial q 0 a, r ∈ N21_3.Cset := RepDisk.ae_cont hq ha

/-- **The coupling of the two paths.** -/
theorem pathMoveStep_of (h1 : LayerStep) (h2 : KernelStep) (h3 : FlowStep) : PathMoveStep := by
  intro q α β hq hα hβ w w' v ε T hw hw' hd
  by_cases hdeg : T = 0 ∨ cis v ∈ closedBall (cis w) ε
  · exact ⟨_, moved_prod hq hα hβ hw hw' hdeg⟩
  obtain ⟨hT, h0⟩ := not_or.1 hdeg
  have ho : (forceWord w v α β).ordered := forceWord_ordered ⟨hw.1.le, hw.2.le⟩
  have ho' : (forceWord w' v α β).ordered := forceWord_ordered ⟨hw'.1.le, hw'.2.le⟩
  -- the space of codes with its Brownian motion
  obtain ⟨Ω, mΩ, P₀, hP₀, B, hB, hBm, hBc, hB0⟩ := OneUnique.exists_goodBM
  have hf : IsFilteredBrownianReal (Bessel.natFilt hBm) B P₀ := OneForce.isFilteredBrownianReal_natFilt hB hBm
  obtain ⟨P, hP⟩ : ∃ P, P = P₀.map fun ω => InteractingSLE.Sec2.Assembly.enc (B · ω) := ⟨_, rfl⟩
  have hQ : IsFilteredBrownianReal codeFiltration codeNoise P := hP ▸ codeNoise_isFilteredBrownian hf hBc hB0
  have : IsProbabilityMeasure P := hQ.isProbabilityMeasure'
  have hrc : (usualAugmentation codeFiltration P).IsRightContinuous := Ito.isRightContinuous_usualAugmentation _ _
  have hG : IsFilteredBrownianReal (usualAugmentation codeFiltration P) codeNoise P := Ito.isFilteredBrownianReal_usualAugmentation hQ
  have hnull : ∀ S, MeasurableSet S → P S = 0 → MeasurableSet[usualAugmentation codeFiltration P 0] S :=
    fun S hm h0 => Ito.measurableSet_usualAugmentation_of_null hm h0 0
  obtain ⟨X, hX, hXf⟩ := exists_radialSDE_frozen (μ := 0) hq.1 ho (forceWord_live hα hβ) hG continuous_codeNoise codeNoise_zero hnull
  have hm : P.map X = radial q 0 (forceWord w v α β) :=
    radialLaw_unique hq.1 ⟨⟨_, inferInstance, P⟩, _, X, codeNoise, hX, hX.2.1.aemeasurable, rfl⟩
      (Classical.epsilon_spec (existsUnique_radialLaw_all hq.1 ho).exists)
  obtain ⟨N, hNm, hN0, hN⟩ := exists_null_exception (ae_good hq hα hβ hw hX hXf hm)
  obtain ⟨φ, hφ⟩ := h1 q w w' ε hq.1 hd
  obtain ⟨X', hX'm, hX'f, hac, hsame⟩ := exists_moved hq.1 hα hβ hG continuous_codeNoise codeNoise_zero hnull hX.2.2.2.1 hXf hNm hN0 hN h2 h3 hw hw' hd hφ
    (pos_iff_ne_zero.2 hT) h0
  have hJ : Measurable fun ω => (X ω, X' ω) := hX.2.1.prodMk hX'm
  have e1 : (P.map fun ω => (X ω, X' ω)).map Prod.fst = radial q 0 (forceWord w v α β) := by
    rw [Measure.map_map measurable_fst hJ]; exact hm
  have e2 : (P.map fun ω => (X ω, X' ω)).map Prod.snd = P.map X' := Measure.map_map measurable_snd hJ
  refine ⟨P.map fun ω => (X ω, X' ω), ⟨by rw [Measure.map_apply hJ MeasurableSet.univ, preimage_univ, measure_univ]⟩, e1, e2 ▸ hac, ?_⟩
  refine N22_1Fin.ae_map_of_ae' hJ (N24_2Fin.stdAe_std P) (stdAe_two ?_) hsame
  have c1 := ae_of_ae_map measurable_fst.aemeasurable (e1.symm ▸ ae_cset hq.1 ho)
  have c2 := ae_of_ae_map measurable_snd.aemeasurable (e2.symm ▸ hac.ae_le (ae_cset hq.1 ho'))
  filter_upwards [c1, c2] with z z1 z2
  exact ⟨z1, z2⟩

#print axioms pathMoveStep_of

end IGBlueprint.Lib.N79_1Fop
