import IGBlueprint.Lib.N24_3RayCodeDescend
import IGBlueprint.Lib.N24_3AnchoredLater
import IGBlueprint.Lib.N21_2Inward
import IGBlueprint.Lib.N21_3Third

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_1Pair N21_3

/-- The quotient prefix's continuous code contains the entire restart
record and its reciprocal force word, including the driver offset. -/
def restartRecordDecode (p : Seed) (s : ℝ) (c : PlanePastCode) : CutRec :=
  let w := -((decodePlanePast c s).1.arg)
  (s,decodePlanePast c,CircleWord.reciprocal w (w-(decodePlanePast c s).2.1) p.ρ)

theorem measurable_restartRecordDecode (p : Seed) (s : ℝ) : Measurable (restartRecordDecode p s) := by
  let w := fun c : PlanePastCode=> -((decodePlanePast c s).1.arg)
  have hw : Measurable w := (Complex.measurable_arg.comp ((measurable_pi_apply s).comp measurable_decodePlanePast).fst).neg
  have hx := ((measurable_pi_apply s).comp measurable_decodePlanePast).snd.fst
  exact measurable_const.prodMk (measurable_decodePlanePast.prodMk
    ((measurable_reciprocal p.ρ).comp (hw.prodMk (hw.sub hx))))

theorem restartRecordDecode_eq (p : Seed) (s : ℝ) {e : PlaneRay} (he : e∈planeCont) :
    restartRecordDecode p s (encodePlanePast (e.past s))=e.record p.ρ s := by
  unfold restartRecordDecode
  rw [decodePlanePast_encode (continuous_planePast he s)]
  simp [PlaneRay.record,PlaneRay.initial,PlaneRay.past,PlaneRay.w,PlaneRay.v,fracTurn]

/-- The actual deterministic plane restart disintegrates over the
countably coded quotient prefix into the prescribed radial law.
The kernel is total and Borel, with its almost-sure fibers
identified by 21.1 and the original PlaneLaw. -/
theorem exists_coded_restart_kernel (p : Seed) (hp : p.good) (s : ℝ) :
    ∃ K : Kernel PlanePastCode Radial,∃ _ : IsMarkovKernel K,
      let H := fun e=>encodePlanePast (e.past s)
      let μ := p.rayLaw.map H
      (p.rayLaw.map (fun e=>(H e,e.inward s))=μ⊗ₘK) ∧
      (∀ᵐ c∂μ,RadialLaw p.q (-p.μ) (restartRecordDecode p s c).2.2 (K c)) ∧
      (∀ᵐ c∂μ,RadialStrong p.q (-p.μ) (restartRecordDecode p s c).2.2) := by
  letI : MeasurableEq PlanePastCode := inferInstance
  let H := fun e : PlaneRay=>encodePlanePast (e.past s)
  let R := fun e : PlaneRay=>e.record p.ρ s
  let I := fun e : PlaneRay=>e.inward s
  let μ := p.rayLaw.map H
  have hPL := rayLaw_planeLaw p hp
  letI := hPL.1
  have hc : ∀ᵐ e∂p.rayLaw,e∈planeCont := hPL.2.1.mono fun e h=>⟨continuous_of_generated h.1,h.2.1⟩
  have hG := (hPL.2.2 s).2.2
  obtain ⟨L,hL,hLe,hLaw⟩ := N1_1.map_pair_eq_compProd hG
  letI := hL
  let D := restartRecordDecode p s
  have hDm := measurable_restartRecordDecode p s
  let K := L.comap D hDm
  have hH : AEMeasurable H p.rayLaw :=
    measurable_encodePlanePast.comp_aemeasurable hG.1.snd.fst
  have hEq : ∀ᵐ e∂p.rayLaw,D (H e)=R e :=
    hc.mono fun e he=>restartRecordDecode_eq p s he
  have hKe : ∀ᵐ e∂p.rayLaw,K (H e)=radial p.q (-p.μ) (D (H e)).2.2 := by
    filter_upwards [hEq,ae_of_ae_map hG.1 hLe] with e he hl
    change L (D (H e))=_
    rwa [he]
  have hGiven : Given p.rayLaw H I K := by
    refine ⟨hH,hG.2.1,K.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
    intro A B hA hB
    let C : Set CutRec := (fun z=>encodePlanePast z.2.1)⁻¹' A
    have hC : MeasurableSet C := (measurable_encodePlanePast.comp measurable_snd.fst) hA
    have h := hG.2.2.2.2 C B hC hB
    change p.rayLaw {e|H e∈A∧I e∈B}=∫⁻ e in H⁻¹' A,
      radial p.q (-p.μ) (R e).2.2 B ∂p.rayLaw at h
    rw [h]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hKe,ae_restrict_of_ae hEq] with e hk he
    rw [hk,he]
  obtain ⟨K',hK',hK'e,hPair⟩ := N1_1.map_pair_eq_compProd hGiven
  letI := hK'
  have hOrd : ∀ᵐ e∂p.rayLaw,(D (H e)).2.2.ordered := by
    filter_upwards [hEq,hPL.2.1] with e he hg
    rw [he]
    exact initial_ordered ((hg.1 s).2.2.2 s le_rfl).1 p.ρ
  have hLawP : ∀ᵐ e∂p.rayLaw,RadialLaw p.q (-p.μ) (D (H e)).2.2 (K' (H e)) := by
    filter_upwards [hOrd,hKe,ae_of_ae_map hH hK'e] with e ho hk he
    rw [he,hk]
    exact Classical.epsilon_spec (N21_1Pair.exists_radialLaw_all hp.1 ho)
  refine ⟨K',hK',hPair,?_ ,?_⟩
  · exact ae_map_continuous_plane_record hc hH hLawP
  · exact ae_of_all _ fun c=>N21_1Pair.radialStrong_all hp.1 _

end IGBlueprint.Lib.N24_3
