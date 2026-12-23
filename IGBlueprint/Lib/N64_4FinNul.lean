import IGBlueprint.Lib.N64_4FinCnd
import IGBlueprint.Lib.N60_1FinNst
import IGBlueprint.Lib.N64_3FinLcs
import IGBlueprint.Lib.N43_2FinTal
import IGBlueprint.Lib.N43_2FinCls
import IGBlueprint.Lib.N31_2Fin

/-!
# Node 64.4: null sets at the landing (`tip_ae`) and in the chart of the slit (`place_null`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {K : ℝ} {s e : Side}

theorem realPt_cont : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal

/-- **A chart of the half-plane onto a part of it pulls a null set of the line back to a null set.** -/
theorem chart_null {F : SphereMap} {U : Region} (hF : Extended F half U) (hU : U ⊆ half) {N : Set ℝ} (hN : volume N = 0) :
    volume {v : ℝ | ∃ x ∈ N, F (realPt v) = realPt x} = 0 := by
  set N' := toMeasurable volume N
  have h1 : MeasurableSet N' := measurableSet_toMeasurable _ _
  have h2 : volume N' = 0 := by rw [measure_toMeasurable]; exact hN
  have hc : Continuous fun v : ℝ => F (realPt v) := by
    exact continuousOn_univ.1 (hF.2.comp realPt_cont.continuousOn fun v _ => N9_8.realPt_mem_closure_half v)
  have hE : MeasurableSet (realPt '' N') := (realPt_cont.measurableEmbedding N43_3Fin.realPt_injective).measurableSet_image.2 h1
  have hT : MeasurableSet ((fun v : ℝ => F (realPt v)) ⁻¹' (realPt '' N')) := hc.measurable hE
  refine measure_mono_null (t := (fun v : ℝ => F (realPt v)) ⁻¹' (realPt '' N')) ?_ ?_
  · rintro v ⟨x, hx, h⟩
    exact ⟨x, subset_toMeasurable _ _ hx, h.symm⟩
  · by_contra h0
    obtain ⟨C, hC1, hC2, hC3⟩ := hT.exists_lt_isCompact (pos_iff_ne_zero.2 h0)
    have h3 := N60_1Fin.nestStep F U ((fun v : ℝ => F (realPt v)) '' C) hF hU (hC2.image hc) (by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨x, -, hx⟩ := hC1 hv
      have hx : realPt x = F (realPt v) := hx
      show F (realPt v) ∈ _
      rw [← hx]; exact N17_2Far.pt_real_mem x) (by
      refine measure_mono_null (t := N') ?_ h2
      rintro x ⟨v, hv, hx⟩
      obtain ⟨x', hx', hx''⟩ := hC1 hv
      exact N43_3Fin.realPt_injective (hx''.trans hx) ▸ hx')
    exact hC3.ne' (measure_mono_null (t := {v : ℝ | F (realPt v) ∈ (fun v : ℝ => F (realPt v)) '' C}) (fun v hv => ⟨v, hv, rfl⟩) h3)

/-- **The places of the far ray in a null set are null.** -/
theorem place_null {a : Arrival} (S : Slit a.stem a.z a.x a.port a.seam) (s : Side) {N : Set ℝ} (hN : volume N = 0) :
    volume {y : ℝ | ∃ x ∈ N, a.place s (realPt y) = realPt x} = 0 := by
  have h1 := chart_null S.hydro.1 (by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hw.1, rfl⟩) hN
  have e1 : {y : ℝ | ∃ x ∈ N, a.place s (realPt y) = realPt x} =
      (fun y : ℝ => a.port s + s.sign*y) ⁻¹' {v : ℝ | ∃ x ∈ N, a.stem.hydroChart (realPt v) = realPt x} := by
    ext y
    show (∃ x ∈ N, a.stem.hydroChart (a.entry s (realPt y)) = realPt x) ↔ _
    rw [N62_7Fin.entry_real]; rfl
  rw [e1]
  have hs : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
  have h2 : Measure.QuasiMeasurePreserving (fun y : ℝ => a.port s + s.sign*y) volume volume := by
    have h3 : Measure.QuasiMeasurePreserving (fun y : ℝ => s.sign*y) volume volume := by
      refine ⟨measurable_const_mul _, ?_⟩
      rw [Real.map_volume_mul_left hs]
      exact Measure.smul_absolutelyContinuous
    exact (measurePreserving_add_left volume (a.port s)).quasiMeasurePreserving.comp h3
  exact h2.preimage_null h1

/-- **The landing point avoids a null set.** -/
theorem tip_ae (h63 : N63_7Fin.Goal) (hK : narrow K) (s e : Side) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ g ∂JR K s, (arr K s e g).x ∉ N := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hb : ((s.rootWord K).outerSteps K).valid := N47_2Fin.outerSteps_valid K _
  have hz := N62_7Fin.seed_mem I_mem
  have hc := N63_7Fin.outer_changes s K
  have h1 := N64_3Fin.ae_good (θ := e.θ+π-π) hk hb hz
  have h2 := N43_2Fin.nullStep N31_2Fin.n31_2 (dual K) (e.θ+π-π) _ _ hk hb hz (N \ {0}) (by rw [hc]; simp)
    (measure_mono_null sdiff_subset hN)
  rw [← N56_9Fin.out_law K (s.rootWord K)] at h1 h2
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out _).aemeasurable h1, ae_of_ae_map (N56_9Fin.meas_out _).aemeasurable h2, reg_ae h63 hK s e] with g a1 a2 a3 hx
  obtain ⟨hP, q, hq, hl⟩ := a1
  obtain ⟨-, c2, -⟩ := N43_2Fin.closeStep _ _ q hz hP.1 hq hl
  have hx0 : (arr K s e g).x ≠ 0 := fun h => a3.hit.2 (by show _ ∈ ((s.rootWord K).outerSteps K).changes; rw [hc, h]; simp)
  have e1 : realPt (arr K s e g).x = q := a3.hit.1.2.2.symm.trans c2
  exact a2 _ ⟨hx, hx0⟩ (e1 ▸ hl)

end IGBlueprint.Lib.N64_4Fin
