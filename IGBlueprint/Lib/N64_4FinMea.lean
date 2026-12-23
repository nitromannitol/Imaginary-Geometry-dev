import IGBlueprint.Lib.N64_4FinSpt
import IGBlueprint.Lib.N64_3FinMea

/-!
# Node 64.4: the image of the foot is measurable (`measStep`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_4Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {K : ℝ} {w : Word} {u : ℂ}

theorem orient_right (s : Side) : orient s .right = s := (orient_eq s .right).1.2 rfl

/-- The foot of the matching bank of the fusion. -/
theorem foot_read (d : Fusion) : intrinsicMap d (foot d) =
    Fusion.chart d (coverOut Complex.I (footOf (Fusion.side d) (rootBanks d.K (Fusion.side d) Complex.I (Fusion.unsigned d) (Fusion.side d)))) := by
  show Fusion.chart d (coverOut Complex.I ((Fusion.side d).toRight (foot d))) = _
  unfold foot matchTime rootedArm
  rw [orient_right]; rfl

/-- The image of the foot in the half-plane of the root is measurable, for the root fields. -/
theorem base_meas (h57 : RootLift) (hK : narrow K) (s : Side) :
    AEMeasurable (fun h => coverOut Complex.I (footOf s (rootBanks K s Complex.I h s))) (s.rootLaw K) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hB : AEMeasurable (geometricBanks K (s.rootWord K) (-Complex.I⁻¹)) (JR K s) := by
    rw [seedI]; exact (h57 K s hK).1
  have hL : HasLawOn (s.rootLaw K) (rootSigned K 0) ((s.rootWord K).field K) := N49_2Fin.law_root hK0 0
  unfold JR at hB
  rw [← hL.2] at hB
  exact (meas_cover I_mem).comp_aemeasurable ((meas_foot s).comp_aemeasurable ((measurable_pi_apply s).comp_aemeasurable (hB.comp_aemeasurable hL.1)))

/-- The image of the foot in the half-plane of the root is measurable, for the fusion. -/
theorem image_meas (h35 : Open35_3) (h57 : RootLift) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    AEMeasurable (fun g => coverOut Complex.I (footOf (Fusion.side (fusedAt K w g u)) (rootBanks K (Fusion.side (fusedAt K w g u)) Complex.I
      (Fusion.unsigned (fusedAt K w g u)) (Fusion.side (fusedAt K w g u))))) (w.field K) := by
  have h1 := base_meas h57 hK
  have hU : AEMeasurable (fun g => Fusion.unsigned (fusedAt K w g u)) (w.field K) := by
    obtain ⟨Z, _, _, ζ, σ, D, -, hG, -⟩ := N51_1Fin.lawStep h35 K w hK hw u hu
    exact hG.2.1
  have hS := N51_1Fin.side_meas h35 N51_1Fin.codeStep hK hw hu
  let M : Side × HField → Sph := fun p => (h1 p.1).mk _ p.2
  have hM : Measurable M := measurable_from_prod_countable_right fun s => (h1 s).measurable_mk
  have h3 := N57_2Fin.avg_ae h35 hK hw hu (R := fun s h => coverOut Complex.I (footOf s (rootBanks K s Complex.I h s)) = (h1 s).mk _ h) fun s => (h1 s).ae_eq_mk
  exact (hM.comp_aemeasurable (hS.prodMk hU)).congr (h3.mono fun g hg => hg.symm)

theorem measStep (h35 : Open35_3) (h57 : RootLift) (h63 : N63_7Fin.Goal) : ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
    NullMeasurableSet {g | intrinsicMap (fusedAt K w g u) (foot (fusedAt K w g u)) ∈ half} (w.field K) := by
  intro K w u hK hw hu
  have hcode := N51_1Fin.code_meas h35 N51_1Fin.codeStep hK hw hu
  have hch : ∀ p ∈ closure half, AEMeasurable (fun g => Fusion.chart (fusedAt K w g u) p) (w.field K) := fun p hp => by
    have h1 : AEMeasurable (fun g => (Fusion.code (fusedAt K w g u)).2.2.2.2 p) (w.field K) :=
      (measurable_pi_apply p).comp_aemeasurable (measurable_snd.snd.snd.snd.comp_aemeasurable hcode)
    refine h1.congr (Eventually.of_forall fun g => ?_)
    exact ite_eq_left hp
  have hck : ∀ᵐ g ∂w.field K, N51_1Fin.Tre.Ck u (Fusion.r (fusedAt K w g u)).W (Fusion.time (fusedAt K w g u)) :=
    (N51_1Fin.Krn.tgt_ae h35 hK hw hu).mono fun g hg => hg.ck
  have hi := image_meas h35 h57 hK hw hu
  -- the point is real
  have hre : ∀ᵐ g ∂w.field K, coverOut Complex.I (footOf (Fusion.side (fusedAt K w g u)) (rootBanks K (Fusion.side (fusedAt K w g u)) Complex.I
      (Fusion.unsigned (fusedAt K w g u)) (Fusion.side (fusedAt K w g u)))) ∈ closure half :=
    N57_2Fin.avg_ae h35 hK hw hu (R := fun s h => coverOut Complex.I (footOf s (rootBanks K s Complex.I h s)) ∈ closure half) fun s =>
      (nullStep h35 h57 h63 K s hK ∅ (by simp)).mono fun h ⟨x, _, hx⟩ => by rw [hx]; exact N9_8.realPt_mem_closure_half x
  have hq := N42_1Fin.aemeasurable_mapCurve (hck.mono fun g hg => hg.K_cont) hch (CurveMeas.measurable_const_curve.comp_aemeasurable hi)
    (hre.mono fun g hg => by
      show (Curve.const _).trace ⊆ _
      rw [DefectA06.trace_const]; exact singleton_subset_iff.2 hg)
  refine ((N43_3Fin.measurable_finish.comp_aemeasurable hq).nullMeasurableSet_preimage N64_3Fin.half_meas).congr ?_
  filter_upwards [hre, hck] with g h1 h2
  refine propext ?_
  show Curve.finish _ ∈ half ↔ intrinsicMap (fusedAt K w g u) (foot (fusedAt K w g u)) ∈ half
  rw [foot_read]
  have h3 := (N59_2Fin.map_facts' (c := Curve.const (coverOut Complex.I (footOf (Fusion.side (fusedAt K w g u)) (rootBanks K (Fusion.side (fusedAt K w g u)) Complex.I
      (Fusion.unsigned (fusedAt K w g u)) (Fusion.side (fusedAt K w g u)))))) (f := Fusion.chart (fusedAt K w g u)) (isClosed_closure (s := half)).isCompact
      (by rw [DefectA06.trace_const]; exact singleton_subset_iff.2 h1) h2.K_cont).2.1
  have h4 : ∀ q : Sph, (Curve.const q).finish = q := fun q => by
    have : (Curve.const q).finish ∈ (Curve.const q).trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rwa [DefectA06.trace_const] at this
  rw [h4] at h3
  exact iff_of_eq (congrArg (· ∈ half) h3)

end IGBlueprint.Lib.N64_4Fin
