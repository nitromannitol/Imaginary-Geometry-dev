import IGBlueprint.Lib.N79_1RulCht
import IGBlueprint.Lib.N11_3FinStpB
import IGBlueprint.Lib.N35_4FinCho
import IGBlueprint.Lib.N4_6PrefixGeom
import IGBlueprint.Lib.N4_6LiftDense
import IGBlueprint.Lib.N5_4MappedPrefix
import IGBlueprint.Lib.N62_7FinCrv

/-!
# Node 79.1, step 1b: `AtomStep`

`early_inside`: a chord visits the open half-plane before it leaves a given neighbourhood of 0. Hence the chord stopped at `E` contains a
point of the open half-plane; if it were equal to a fixed curve, then the chord would visit a fixed point of the open half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul

open IGBlueprint

theorem early_inside {w : Word} {a : Stage} (h : N11_1FinDefs.Fine w a) {V : Set Sph} (hV : IsOpen V) (h0 : pt 0 ∈ V) :
    ∃ z ∈ H, ∃ θ ∈ unitInterval, a.path.run θ = pt z ∧ (a.path.part 0 θ).trace ⊆ V := by
  have hη : Continuous a.η := N2_5.continuous_eta_of_generated h.traced.generated
  have hc : Continuous fun t : ℝ≥0 => pt (a.η t) := OnePoint.continuous_coe.comp hη
  have h1 : (fun t : ℝ≥0 => pt (a.η t)) ⁻¹' V ∈ 𝓝 (0 : ℝ≥0) := by
    refine (hV.preimage hc).mem_nhds ?_
    show pt (a.η 0) ∈ V
    rw [N4_1.eta_zero h.traced.generated]
    exact h0
  obtain ⟨t₀, ht₀, h2⟩ := exists_Ico_subset_of_mem_nhds h1 ⟨1, zero_lt_one⟩
  have h3 := N4_6LiftDense.mem_closure_interior_times h.traced.generated h.traced.frozen.1 h.traced.zero (s := 0)
    (by simpa using h.reg.pos)
  obtain ⟨t, h4, h5, h6⟩ := mem_closure_iff_nhds.1 h3 (Iio t₀) (Iio_mem_nhds ht₀)
  have hseg := N4_6PrefixGeom.segment_eq_part_alive h.traced.generated h.reg.clock t
  set θ := StrongMarkov.cl a t
  have hθ : θ ∈ unitInterval := StrongMarkov.cl_mem a t
  have hsc : ContinuousOn (fun u : ℝ => pt (a.η ((t : ℝ) * u).toNNReal)) (Icc 0 1) :=
    (hc.comp (continuous_real_toNNReal.comp (by fun_prop))).continuousOn
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hsc
  refine ⟨a.η t, h5, θ, hθ, ?_, ?_⟩
  · rw [← N1_1J.part_finish a.path 0 θ, ← hseg]
    refine (hφ.finish : (a.segment t).finish = _).trans ?_
    show pt (a.η ((t : ℝ) * 1).toNNReal) = _
    rw [mul_one, Real.toNNReal_coe]
  · rw [← hseg, show (a.segment t).trace = _ from hφ.trace]
    rintro _ ⟨u, hu, rfl⟩
    refine h2 ⟨bot_le, ?_⟩
    refine lt_of_le_of_lt ?_ (show t < t₀ from h4)
    rw [Real.toNNReal_le_iff_le_coe]
    exact mul_le_of_le_one_right t.2 hu.2

theorem atomStep : AtomStep := by
  intro q w f U E x y hq hw hf hE hx c
  have hK := isCompact_half
  have hfc : ContinuousOn f (closure half) := hf.1.1.2
  have hfi : InjOn f (closure half) := hf.2
  have h0 : f (pt 0) ∉ E := by rw [hf.1.2.1]; exact hx
  have h00 : pt 0 ∈ closure half := (congrArg pt Complex.ofReal_zero : realPt 0 = pt 0) ▸ N9_8.realPt_mem_closure_half 0
  -- a neighbourhood of 0 which is not sent to `E`
  obtain ⟨F, hF, hF'⟩ := continuousOn_iff_isClosed.1 hfc E hE
  have h0F : pt 0 ∈ Fᶜ := fun h => h0 (show pt 0 ∈ f ⁻¹' E from (hF'.symm ▸ (⟨h, h00⟩ : pt 0 ∈ F ∩ closure half) : pt 0 ∈ f ⁻¹' E ∩ closure half).1)
  -- a fixed point of the open half-plane whose image is on `c`
  by_cases hz : ∃ z ∈ H, f (pt z) ∈ c.trace
  · obtain ⟨z, hz, hzc⟩ := hz
    have hzh : pt z ∈ closure half := subset_closure ⟨z, hz, rfl⟩
    filter_upwards [N35_4FinCho.ae_notMem_chordal hq.1 (by linarith [hq.2]) hw.1 (ne_of_gt (show 0 < z.im from hz)),
      N3_2.ae_trace hq.1 hw.1] with A h1 h2 h3
    refine h1 ?_
    have h4 : f (pt z) ∈ (A.map f).trace := by
      rw [← h3, N15_3Acc.trace_through_eq] at hzc
      exact image_mono (Icc_subset_Icc_right (N15_3G1Cut.firstTime_mem _ _).2) hzc
    rw [N61_3Fin.map_trace (hfc.mono h2)] at h4
    obtain ⟨p, hp, hpz⟩ := h4
    rwa [← hfi (h2 hp) hzh hpz]
  · filter_upwards [N11_3Fin.ae_fine_path ⟨hq.1, hq.2.le⟩ hw, N3_2.ae_trace hq.1 hw.1,
      N4_3Start.ae_start hq.1 hw.1 (PathMeasurable.aemeasurable_path hq.1 hw.1)] with A ⟨a, ha, haA, _⟩ h2 hs0 h3
    obtain ⟨z, h4, θ, hθ, h5, h6⟩ := early_inside ha hF.isOpen_compl h0F
    rw [haA] at h5 h6
    refine hz ⟨z, h4, ?_⟩
    have hθA : A.run θ ∈ A.trace := ⟨θ, hθ, rfl⟩
    have hst : A.run 0 = pt 0 := hs0
    have hne : ¬ A.trace.Subsingleton := fun hs => by
      have h7 := hs ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ hθA
      rw [hst, h5] at h7
      have h8 : (0:ℂ) = z := OnePoint.coe_injective h7
      rw [← h8] at h4
      exact lt_irrefl (0:ℝ) (show 0 < (0:ℂ).im from h4)
    obtain ⟨-, -, -, -, -, h7, h8⟩ := N5_4.mapped_prefix_clock hK h2 hfc hfi hne
    set τ := N4_3Rep.Phi (N17_2Chart.comp f A.rep hfc fun u => h2 (N17_2Chart.rep_mem_trace A u)) ⟨θ, hθ⟩
    have h9 : (A.part 0 θ).map f = (A.map f).part 0 τ := h8 ⟨θ, hθ⟩
    have h10 : (A.map f).run τ = f (A.run θ) := h7 ⟨θ, hθ⟩
    have hsub : (A.part 0 θ).trace ⊆ closure half := by
      rw [N15_1.trace_part A le_rfl hθ.1 hθ.2]
      exact (image_mono (Icc_subset_Icc_right hθ.2)).trans h2
    have h11 : ∀ t ∈ Icc (0:ℝ) τ, (A.map f).run t ∉ E := fun t ht hE' => by
      have h12 : (A.map f).run t ∈ ((A.map f).part 0 τ).trace := by
        rw [N15_1.trace_part _ le_rfl τ.2.1 τ.2.2]; exact ⟨t, ht, rfl⟩
      rw [← h9, N61_3Fin.map_trace (hfc.mono hsub)] at h12
      obtain ⟨v, hv, hv'⟩ := h12
      have h13 : v ∈ f ⁻¹' E ∩ closure half := ⟨by show f v ∈ E; rw [hv']; exact hE', hsub hv⟩
      rw [hF'] at h13
      exact h6 hv h13.1
    have h14 : (τ : ℝ) ≤ (A.map f).firstTime E := by
      refine le_csInf ⟨1, mem_insert _ _⟩ ?_
      rintro t (rfl | ⟨ht, he⟩)
      · exact τ.2.2
      · exact (not_le.1 fun hle => h11 t ⟨ht.1, hle⟩ he).le
    rw [← h3, N15_3Acc.trace_through_eq]
    exact ⟨τ, ⟨τ.2.1, h14⟩, by rw [h10, h5]⟩

end IGBlueprint.Lib.N79_1Rul
