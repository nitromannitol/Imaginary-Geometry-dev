import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N30_2KnownMean
import IGBlueprint.Lib.N22_1Clip
import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N22_1CutContinuity
import IGBlueprint.Lib.N25_1Replay

/-! Node 27.1, item 8: facts about the completed observation at a stopped cut. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open N22_1 InteractingSLE.GFF
open N25_2

namespace Items

theorem cutG_le {U : Window} (J : Measure (ExitPair U)) (τ : PlaneRay → ℝ) :
    cutG J τ ≤ (inferInstance : MeasurableSpace (ExitPair U)) :=
  MeasurableSpace.generateFrom_le fun _ hA => hA.1

/-- An observation that is almost surely a measurable function of another one generates a smaller
completed field. -/
theorem readSigma_mono_of_ae_comp {Ω H H' : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace H'] {P : Measure Ω} {F : Ω → H} {G : Ω → H'} {Φ : H' → H}
    (hΦ : Measurable Φ) (h : ∀ᵐ x ∂P, F x = Φ (G x)) : readSigma P F ≤ readSigma P G := by
  refine MeasurableSpace.generateFrom_le fun A hA => ?_
  obtain ⟨hAm, B, ⟨S, hS, rfl⟩, hAB⟩ := hA
  refine MeasurableSpace.measurableSet_generateFrom
    ⟨hAm, G ⁻¹' (Φ ⁻¹' S), ⟨Φ ⁻¹' S, hΦ hS, rfl⟩, ?_⟩
  filter_upwards [hAB, h] with x hx he
  rw [hx]
  simp only [mem_preimage, he]

/-- A measurable function of the old observation is recorded at the cut. -/
theorem recorded_of_oldObs {U : Window} {J : Measure (ExitPair U)} {τ : PlaneRay → ℝ}
    {Z : Type} [MeasurableSpace Z] (ho : AEMeasurable (oldObs τ) J)
    {F : ℝ × PlaneRay → Z} (hF : Measurable F) {X : ExitPair U → Z}
    (h : ∀ᵐ x ∂J, X x = F (oldObs τ x)) : Recorded J (cutG J τ) X := by
  have hX : AEMeasurable X J :=
    (hF.comp_aemeasurable ho).congr (h.mono fun _ hx => hx.symm)
  refine ⟨hX, fun B hB => ?_⟩
  set A : Set (ExitPair U) := ho.mk (oldObs τ) ⁻¹' (F ⁻¹' B) with hA
  have hAm : MeasurableSet A := ho.measurable_mk (hF hB)
  have hXA : ∀ᵐ x ∂J, x ∈ X ⁻¹' B ↔ x ∈ A := by
    filter_upwards [h, ho.ae_eq_mk] with x hx he
    simp only [hA, mem_preimage, ← he, hx]
  refine ⟨A, MeasurableSpace.measurableSet_generateFrom
    ⟨hAm, oldObs τ ⁻¹' (F ⁻¹' B), ⟨F ⁻¹' B, hF hB, rfl⟩, ?_⟩, hXA⟩
  filter_upwards [ho.ae_eq_mk] with x he
  simp only [hA, mem_preimage, ← he]

theorem recorded_ac {Ω Z : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Z] {P Q : Measure Ω} {X : Ω → Z} (h : Recorded P G X) (hac : Q ≪ P) :
    Recorded Q G X := by
  refine ⟨h.1.mono_ac hac, fun B hB => ?_⟩
  obtain ⟨C, hC, hEq⟩ := h.2 B hB
  exact ⟨C, hC, hac.ae_le hEq⟩

theorem onPatch_ac {U : Window} (J : Measure (ExitPair U)) (E : Set (ExitPair U)) :
    onPatch J E ≪ J :=
  (Measure.restrict_le_self.absolutelyContinuous).smul_left _

/-- Subtracting the recorded mean from the field leaves a centred conditional Gaussian field. -/
theorem greenGiven_residual {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {U : Window} (hG : G ≤ mΩ)
    {h M : Ω → Fld U} (hh : AEMeasurable h P) {O : Ω → Set ℂ}
    (hGG : GreenGiven P G h M O) :
    GreenGiven P G (fun ω => h ω - M ω) (fun _ => 0) O := by
  refine ⟨aemeasurable_const, fun B _ => ?_, fun φ => ?_⟩
  · by_cases h0 : (0 : Fld U) ∈ B
    · exact ⟨univ, @MeasurableSet.univ Ω G, ae_of_all _ fun _ => by simp [h0]⟩
    · exact ⟨∅, @MeasurableSet.empty Ω G, ae_of_all _ fun _ => by simp [h0]⟩
  · obtain ⟨g, hg, hgM⟩ := N30_2KnownMean.exists_measurable_of_known_cuts
      (P := P) (G := G) (M := fun ω => M ω φ) (fun q =>
        hGG.2.1 {a : Fld U | a φ < (q : ℝ)}
          (measurableSet_lt (LQGMetric.measurable_distOn_apply φ) measurable_const))
    have hcis : Continuous cis := by unfold cis; fun_prop
    have hrot : Measurable[G] (fun ω => cis (-(g ω))) := hcis.measurable.comp hg.neg
    have hint : Integrable (fun ω => cis (h ω φ)) P :=
      (integrable_const (1 : ℝ)).mono'
        (hcis.measurable.comp_aemeasurable
          ((LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hh)).aestronglyMeasurable
        (ae_of_all _ fun _ => (norm_cis _).le)
    have heq : (fun ω => cis ((h ω - M ω) φ)) =ᵐ[P]
        fun ω => cis (-(g ω)) * cis (h ω φ) := by
      filter_upwards [hgM] with ω hω
      change cis (h ω φ - M ω φ) = cis (-(g ω)) * cis (h ω φ)
      rw [hω]
      unfold cis
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hprod : Integrable (fun ω => cis (-(g ω)) * cis (h ω φ)) P :=
      (integrable_const (1 : ℝ)).mono'
        ((hrot.mono hG le_rfl).aestronglyMeasurable.mul hint.aestronglyMeasurable)
        (ae_of_all _ fun ω => by rw [norm_mul, norm_cis, norm_cis, one_mul])
    have hpull : condExp G P (fun ω => cis (-(g ω)) * cis (h ω φ)) =ᵐ[P]
        fun ω => cis (-(g ω)) * condExp G P (fun ω => cis (h ω φ)) ω :=
      condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) (m := G) (μ := P)
        hrot.stronglyMeasurable.aestronglyMeasurable hprod hint
    filter_upwards [condExp_congr_ae (m := G) heq, hpull, hGG.2.2 φ, hgM] with ω h0 h1 h2 h3
    rw [h0, h1, h2, h3]
    change cis (-(g ω)) * charGaussian (g ω) (greenCov (O ω) φ φ) =
      charGaussian 0 (greenCov (O ω) φ φ)
    unfold cis charGaussian
    rw [← Complex.exp_add]
    congr 1; push_cast; ring

/-- A conditional Green identity survives restriction to a finite patch of the conditioning field
and normalization. -/
theorem greenGiven_patch {U V : Window} {J : Measure (ExitPair U)} [IsFiniteMeasure J]
    {h M : ExitPair U → Fld V} (hh : ∀ φ : Test V, AEMeasurable (fun ω => h ω φ) J)
    {G : MeasurableSpace (ExitPair U)} (hG : G ≤ (Prod.instMeasurableSpace :
      MeasurableSpace (ExitPair U)))
    {E : Set (ExitPair U)} (hE : MeasurableSet[G] E) (h0 : 0 < J E)
    {O : ExitPair U → Set ℂ} (hGG : GreenGiven (mΩ := Prod.instMeasurableSpace) J G h M O) :
    GreenGiven (mΩ := Prod.instMeasurableSpace) (onPatch J E) G h M O := by
  letI : MeasurableSpace (ExitPair U) := Prod.instMeasurableSpace
  have hac := onPatch_ac J E
  haveI : IsFiniteMeasure (onPatch J E) := by
    refine ⟨?_⟩
    unfold onPatch
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 h0) (measure_lt_top J E)
  refine ⟨hGG.1.mono_ac hac, fun B hB => ?_, fun φ => ?_⟩
  · obtain ⟨C, hC, hEq⟩ := hGG.2.1 B hB
    exact ⟨C, hC, hac.ae_le hEq⟩
  · have hcis : Continuous cis := by unfold cis; fun_prop
    have hmeas : AEStronglyMeasurable (fun ω => cis (h ω φ)) J :=
      (hcis.measurable.comp_aemeasurable (hh φ)).aestronglyMeasurable
    have hint : Integrable (fun ω => cis (h ω φ)) J :=
      (integrable_const (1 : ℝ)).mono' hmeas (ae_of_all _ fun _ => (norm_cis _).le)
    have hint' : Integrable (fun ω => cis (h ω φ)) (onPatch J E) :=
      (integrable_const (1 : ℝ)).mono' (hmeas.mono_ac hac) (ae_of_all _ fun _ => (norm_cis _).le)
    set g : ExitPair U → ℂ := fun ω => charGaussian (M ω φ) (greenCov (O ω) φ φ) with hg
    have hce : J[fun ω => cis (h ω φ) | G] =ᵐ[J] g := hGG.2.2 φ
    have hgi : Integrable g J := integrable_condExp.congr hce
    have hgi' : Integrable g (onPatch J E) := by
      unfold onPatch
      exact (hgi.restrict).smul_measure (ENNReal.inv_ne_top.2 h0.ne')
    have hgm : AEStronglyMeasurable[G] g (onPatch J E) :=
      ⟨J[fun ω => cis (h ω φ) | G], stronglyMeasurable_condExp, hac.ae_le hce.symm⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq hG hint'
      (fun s _ _ => hgi'.integrableOn) (fun s hs _ => ?_) hgm).symm
    have hsE : MeasurableSet[G] (s ∩ E) := hs.inter hE
    have key : ∫ ω in s ∩ E, g ω ∂J = ∫ ω in s ∩ E, cis (h ω φ) ∂J := by
      rw [← setIntegral_condExp hG hint hsE]
      exact setIntegral_congr_ae (hG _ hsE) (hce.mono fun _ hx _ => hx.symm)
    unfold onPatch
    rw [Measure.restrict_smul, integral_smul_measure, integral_smul_measure,
      Measure.restrict_restrict (hG _ hs), key]

/-- The stopped absolute record of an admissible ray is continuous on the whole line. -/
theorem absolute_cont_of_admissible {e : PlaneRay} {T : ℝ} (ha : e.admissibleTo T) :
    e.absolute T ∈ N20_0.planeCont := by
  have ha' := N22_1.admissibleTo_absolute ha le_rfl
  have hcl : Continuous (fun s : ℝ => min T s) := continuous_const.min continuous_id
  have hmaps : ∀ s : ℝ, min T s ∈ Iic T := fun s => mem_Iic.2 (min_le_left _ _)
  have hU : Continuous (e.absolute T).U := ha.1.2.1.comp_continuous hcl hmaps
  have hη : Continuous (e.absolute T).η := ha.1.2.2.1.comp_continuous hcl hmaps
  have hXI : ∀ t ≤ T, (e.absolute T).X t ∈ Icc 0 fullTurn := by
    intro t _
    exact (ha.1.2.2.2 (min T t) (min_le_left _ _)).1
  have hCut := N22_1.continuousOn_cut_of_coherent hU hXI ha'.2
  have hX : ContinuousOn (e.absolute T).X (Iic T) := by
    have h : (e.absolute T).X = fun u => fullTurn - (e.absolute T).cut u := by
      funext u; unfold PlaneRay.cut; ring
    rw [h]
    exact continuousOn_const.sub hCut
  have hXc : Continuous (e.absolute T).X := by
    have h : (e.absolute T).X = (e.absolute T).X ∘ fun s => min T s := by
      funext s
      change e.X (min T s) = e.X (min T (min T s))
      rw [← min_assoc, min_self]
    rw [h]
    exact hX.comp_continuous hcl hmaps
  exact ⟨⟨hU, hη⟩, hXc⟩

end Items
end IGBlueprint.Lib.N27_1.Q025
