import IGBlueprint.Lib.N26_3_RingTest
import IGBlueprint.Lib.N26_3_MoveTrace
import IGBlueprint.Lib.N22_1CapacityUpper
import IGBlueprint.Lib.N21_2PlaneCovVec
import IGBlueprint.Lib.N30_2AnnulusPairing

/-! 26.3: the exterior covariance of a ring test is small once the trace crosses the ring. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 QuantumZipper.Thm11Asm LQGMetric

theorem plane_ring {e : PlaneRay} (he : e.generated) (t : ℝ)
    {φ : PlaneTest} {z : ℂ} {a b d : ℝ} (hd : 0 ≤ d)
    (hφ : RingTest φ z a b d) (hz : ‖z‖ ≤ a)
    (ht : Real.log (b + ‖z‖) < t) :
    ‖QuantumZipper.Thm11Asm.covVec (e.outside t) φ‖ ≤ d := by
  obtain ⟨ha, hab, hs, hi⟩ := hφ
  have hmt := move_trace (he t) 0
  have hK : IsCompact (e.trace t) := hmt.2.1
  have hKc : IsPreconnected (e.trace t) := hmt.2.2
  have h0K : (0 : ℂ) ∈ e.trace t := mem_insert _ _
  have hb : 0 < b := ha.trans hab
  have hfar : ∃ w ∈ e.trace t, b ≤ dist w z := by
    by_contra h
    push Not at h
    have hsub : e.trace t ⊆ Metric.closedBall (0 : ℂ) (b + ‖z‖) := by
      intro w hw
      have h1 := h w hw
      rw [dist_eq_norm] at h1
      rw [mem_closedBall_zero_iff]
      have h2 := norm_le_norm_add_norm_sub' w z
      linarith
    have := N22_1.capacity_le_log_radius (by positivity) hsub (((he t).2.2.2 t le_rfl).2.1.1)
    linarith
  have hcross : ∀ r ∈ Ioo a b, ∃ w ∈ Metric.sphere z r, w ∈ e.trace t := by
    intro r hr
    obtain ⟨w, hw, hwb⟩ := hfar
    have hpre : IsPreconnected ((fun w => dist w z) '' e.trace t) :=
      hKc.image _ (by fun_prop : Continuous fun w : ℂ => dist w z).continuousOn
    have h1 : r ∈ (fun w => dist w z) '' e.trace t := by
      refine hpre.ordConnected.out (mem_image_of_mem _ h0K) (mem_image_of_mem _ hw) ⟨?_, ?_⟩
      · show dist (0 : ℂ) z ≤ r
        rw [dist_zero_left]
        exact hz.trans hr.1.le
      · exact hr.2.le.trans hwb
    obtain ⟨y, hy, hyr⟩ := h1
    exact ⟨y, hyr, hy⟩
  have hU : IsOpen (e.outside t) := hK.isClosed.isOpen_compl
  set U : TopologicalSpace.Opens ℂ := ⟨e.outside t, hU⟩ with hUdef
  show ‖covVec (e.outside t) φ‖ ≤ d
  set v := covVec (e.outside t) φ with hv
  have hmem : v ∈ gradClosure (e.outside t) (zeroSpace (e.outside t)) := covVec_mem _ _
  by_cases hpos : ∃ g ∈ zeroSpace (e.outside t), 0 < dirichletEnergyOn (e.outside t) g
  swap
  · rw [eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace _) hpos hmem, norm_zero]
    exact hd
  have hbound : ∀ f ∈ zeroSpace (e.outside t),
      ⟪v, gradFeat (e.outside t) f⟫ ≤ d * ‖gradFeat (e.outside t) f‖ := by
    intro f hf
    have hpair : ⟪v, gradFeat (e.outside t) f⟫ = ∫ z in e.outside t, φ z * f z := by
      rw [hv, covVec, inner_sub_left,
        pair_rieszVec (isDNSpace_zeroSpace _) (N21_2.plane_positive_admissible he t φ) hpos f hf,
        pair_rieszVec (isDNSpace_zeroSpace _) (N21_2.plane_negative_admissible he t φ) hpos f hf]
      exact integral_testMeas_restrict φ.continuous hf.1.continuous hf.2.1 hU.measurableSet
    have hfull : (∫ z in e.outside t, φ z * f z) = ∫ w, f w * φ w := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact integral_congr_ae (ae_of_all _ fun w => mul_comm _ _)
      · intro w hw
        rw [image_eq_zero_of_notMem_tsupport (f := f) (fun h => hw (hf.2.2 h)), mul_zero]
    have hzero : ∀ r ∈ Ioo a b, ∃ w ∈ Metric.sphere z r, f w = 0 := by
      intro r hr
      obtain ⟨w, hw, hwK⟩ := hcross r hr
      exact ⟨w, hw, image_eq_zero_of_notMem_tsupport fun h => (hf.2.2 h) hwK⟩
    have hsq := N30_2AnnulusPairing.annulus_pairing_sq φ φ.continuous φ.hasCompactSupport
      (hf.1.of_le (by simp)) hf.2.1 ha hs hzero
    have hnorm : ‖gradFeat (e.outside t) f‖ ^ 2 = dirichletEnergyOn (e.outside t) f :=
      norm_gradFeat_sq ((isDNSpace_zeroSpace (e.outside t)).smooth f hf)
        ((isDNSpace_zeroSpace (e.outside t)).energy f hf)
    have hen : (∫ w, ‖fderiv ℝ f w‖ ^ 2) = 2 * Real.pi * dirichletEnergyOn (e.outside t) f := by
      rw [show dirichletEnergyOn (e.outside t) f = (2 * Real.pi)⁻¹ * ∫ w, ‖fderiv ℝ f w‖ ^ 2
        from N26_1.energy_eq_of_tsupport_subset hf.2.2, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]
    rw [hen, ← hnorm] at hsq
    have hsq' : (∫ w, f w * φ w) ^ 2 ≤ (d * ‖gradFeat (e.outside t) f‖) ^ 2 := by
      refine hsq.trans ?_
      have h1 := mul_le_mul_of_nonneg_right hi (sq_nonneg ‖gradFeat (e.outside t) f‖)
      rw [mul_pow d]
      refine le_trans (le_of_eq ?_) h1
      ring
    rw [hpair, hfull]
    exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).1 (by rwa [sq_abs]))
  have hself : ⟪v, v⟫ ≤ d * ‖v‖ := by
    have hcl : v ∈ closure (Submodule.span ℝ (gradFeat (e.outside t) '' zeroSpace (e.outside t))
        : Set (GradSpace (e.outside t))) := by
      rw [← Submodule.topologicalClosure_coe]
      exact hmem
    refine closure_minimal ?_ (isClosed_le (continuous_const.inner continuous_id)
      (continuous_const.mul continuous_norm)) hcl
    intro w hw
    obtain ⟨f, hf, rfl⟩ := mem_image_of_mem_span (isDNSpace_zeroSpace _) hw
    exact hbound f hf
  rw [real_inner_self_eq_norm_sq] at hself
  by_contra h
  have hp : 0 < ‖v‖ := hd.trans_lt (lt_of_not_ge h)
  nlinarith [mul_pos (sub_pos.2 (lt_of_not_ge h)) hp]

end IGBlueprint.Lib.N26_3
