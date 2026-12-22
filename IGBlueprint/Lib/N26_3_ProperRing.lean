import IGBlueprint.Lib.N26_3_ExitLevel
import IGBlueprint.Lib.N26_3_ProperCost
import IGBlueprint.Lib.N26_3_RingTest
import IGBlueprint.Lib.N26_3_MoveTrace
import IGBlueprint.Lib.N30_2AnnulusPairing

/-! 26.3: on a proper domain a ring test gives a phase which is nearly a reading of the geometry. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib
open QuantumZipper LQGMetric

theorem proper_ring {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Background} {k θ : ℝ} {z : ℂ} {h : Ω → Fld b.U} {γ : Ω → Ray}
    (hk : flowing k) (hf : b.fits (.flow k 0 0)) (hu : b.U ≠ ⊤)
    (hs : RaySample b (.flow k 0 0) P z θ h γ)
    (hdiv : ∀ᵐ x ∂P, divergent b.U (Ray.geometry b.U z (γ x)))
    (φ : Test b.U) {a r d : ℝ} (hd : 0 ≤ d) (hfφ : RingTest φ z a r d)
    (hball : Metric.closedBall z r ⊆ points b.U) :
    Cost P (fun x => Ray.geometry b.U z (γ x)) (fun x => cis (h x φ)) d := by
  obtain ⟨hV, hE, -, -⟩ := proper_sample hk hf hu hs
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ points (around b.U z) := by
    rw [N30_2Around.points_around hu z]
    intro w hw
    apply hball
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [mem_closedBall_zero_iff] at hw
    simpa only [add_sub_cancel_right] using hw
  obtain ⟨n, hn⟩ := exit_level hE (isCompact_closedBall (0 : ℂ) r) hsub
  refine proper_cost hk hf hu hs hdiv φ n hd (fun ψ hψ e hst hgeo => ?_)
  have hR := ring_shift hfφ z 1
  have hfun : (fun w => (1 : ℝ) * φ (w + z)) = fun w => ψ w := by
    funext w
    rw [one_mul, hψ]
  rw [hfun, sub_self, abs_one, one_mul] at hR
  obtain ⟨ha, har, hsR, hiR⟩ := hR
  set T := e.exitTime (exhauster (around b.U z) n) with hT
  have hmt := move_trace hgeo 0
  have hK : IsCompact (e.trace T) := hmt.2.1
  have hKc : IsPreconnected (e.trace T) := hmt.2.2
  have hout : e.η T ∉ points (exhauster (around b.U z) n) := hst.1
  have hfar : r < ‖e.η T‖ := by
    by_contra h
    exact hout (hn (mem_closedBall_zero_iff.2 (not_lt.1 h)))
  have hmemT : e.η T ∈ e.trace T := mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 le_rfl))
  let A : TopologicalSpace.Opens ℂ := ⟨points (around b.U z) \ e.trace T,
    (around b.U z).isOpen.sdiff hK.isClosed⟩
  have hcross : ∀ s ∈ Ioo a r, ∃ w ∈ Metric.sphere (0 : ℂ) s, w ∉ (A : Set ℂ) := by
    intro s hs'
    obtain ⟨w, hw, hwK⟩ := N30_2AnnulusSequence.exists_sphere_mem_of_connected hKc
      (mem_insert (0 : ℂ) _) (R := r) ⟨e.η T, hmemT, by rw [dist_zero_right]; exact hfar.le⟩
      (ha.le.trans hs'.1.le) hs'.2.le
    exact ⟨w, hw, fun h => h.2 hwK⟩
  have h := N30_2AnnulusPairing.ambient_cov_le_annulus (U := around b.U z) (A := A) hV.1.2
    sdiff_subset ψ ha hsR hcross
  exact h.trans hiR

end IGBlueprint.Lib.N26_3
