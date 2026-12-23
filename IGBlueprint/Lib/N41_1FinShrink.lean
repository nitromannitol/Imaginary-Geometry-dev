import IGBlueprint.Lib.N41_1FinDefs
import IGBlueprint.Lib.N28_1FinClose
import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N20_1RadialConvergence

/-!
# Node 41.1: the closed target domains shrink to zero (`ShrinkStep`)

After a large integer `s` the trace stays outside a large disk (node 20.1). Below the collision threshold the closure of some later
exterior domain lies in the exterior domain at `s`, by the restart at `s` and the compact containment in node 20.1. The boundary of
the later domain then lies on the new part of the trace, so the domain misses the large disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N41_1Fin
open IGBlueprint IGBlueprint.Lib

theorem domain_anti (e : PlaneRay) {u t : ℝ} (h : u ≤ t) : e.domain t ⊆ e.domain u :=
  connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono (insert_subset_insert (image_mono (Iic_subset_Iic.2 h)))))

/-- Compact containment in the reciprocal chart is compact containment of the exterior domains. -/
theorem closure_domain_subset {e : PlaneRay} (hg : e.generated) {s : ℝ} {t : ℝ≥0}
    (h : closure (radialDomain (e.inward s).W t) ⊆ D) : closure (e.domain (s + t)) ⊆ e.domain s := by
  have hf := (N24_5Ray.atTip_of_generated hg s).1.1
  have hf' := (N24_5Ray.atTip_of_generated hg (s + t)).1.1
  obtain ⟨hgen, -, hstep⟩ := N28_1Fin.step_at hg s t
  have hK : IsCompact (closure (radialDomain (e.inward s).W t)) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure (h.trans ball_subset_closedBall)
  have hc : IsCompact (e.inv s '' (pt '' closure (radialDomain (e.inward s).W t))) :=
    (hK.image OnePoint.continuous_coe).image_of_continuousOn (hf.2.mono ((image_mono h).trans subset_closure))
  have h1 : e.domain (s + t) ⊆ e.inv s '' (pt '' closure (radialDomain (e.inward s).W t)) := by
    intro y hy
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hf'.1.2.2.1.surjOn hy
    rw [hstep z (subset_closure hz)]
    exact mem_image_of_mem _ (mem_image_of_mem pt (subset_closure (hgen.2.2.1.mapsTo hz)))
  refine (closure_minimal h1 hc.isClosed).trans ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact hf.1.2.2.1.mapsTo (mem_image_of_mem pt (h hz))

/-- A domain whose closure lies in an earlier domain misses each disk which the trace has left by the earlier time. -/
theorem disjoint_disk {e : PlaneRay} (hg : e.generated) {s T M : ℝ} (hM : 0 ≤ M)
    (hη : ∀ t ≥ s, M < ‖e.η t‖) (hcl : closure (e.domain T) ⊆ e.domain s) {z : ℂ} (hz : ‖z‖ ≤ M) :
    pt z ∉ closure (e.domain T) := by
  have hfr : ∀ y ∈ frontier (e.domain T), ∃ t > s, y = pt (e.η t) := by
    intro y hy
    have h1 := N23_1Fin.frontier_component_subset (N28_1Fin.isClosed_pt_trace hg T).isOpen_compl pole hy
    obtain ⟨w, hw, rfl⟩ := not_not.1 h1
    have h2 : pt w ∉ pt '' e.trace s := connectedComponentIn_subset _ _ (hcl (frontier_subset_closure hy))
    rcases hw with rfl | ⟨t, -, rfl⟩
    · exact absurd (mem_image_of_mem pt (mem_insert 0 _)) h2
    · refine ⟨t, ?_, rfl⟩
      by_contra! hle
      exact h2 (mem_image_of_mem pt (mem_insert_of_mem _ ⟨t, hle, rfl⟩))
  have hoff : ∀ w : ℂ, ‖w‖ ≤ M → pt w ∉ frontier (e.domain T) := by
    intro w hw h
    obtain ⟨t, ht, he⟩ := hfr _ h
    have := hη t ht.le
    rw [← OnePoint.coe_injective he] at this
    exact absurd hw (not_le.2 this)
  intro h
  have hin : pt z ∈ e.domain T := by
    by_contra hn
    exact hoff z hz ⟨h, fun h' => hn (interior_subset h')⟩
  have h0 : pt 0 ∉ e.domain T := fun h' =>
    connectedComponentIn_subset _ _ h' (mem_image_of_mem pt (mem_insert 0 _))
  have hpre : IsPreconnected (pt '' closedBall (0 : ℂ) M) :=
    (convex_closedBall (0 : ℂ) M).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  obtain ⟨_, ⟨w, hw, rfl⟩, h3⟩ := N21_3.inter_frontier_nonempty_of_isPreconnected hpre
    (mem_image_of_mem pt (mem_closedBall_zero_iff.2 hz)) hin (mem_image_of_mem pt (mem_closedBall_self hM)) h0
  exact hoff w (mem_closedBall_zero_iff.1 hw) h3

theorem closure_target {e : PlaneRay} (hg : e.generated) (t : ℝ) :
    closure (e.targetDomain t) = invert '' closure (e.domain t) := by
  have hf := (N24_5Ray.atTip_of_generated hg t).1.1
  have hdom : e.targetDomain t = SphereTopology.invertHomeo '' (e.domain t) := by
    unfold PlaneRay.targetDomain PlaneRay.intoTarget
    rw [image_comp, hf.1.2.2.1.image_eq]; rfl
  rw [hdom, ← Homeomorph.image_closure]; rfl

theorem shrinkStep : ShrinkStep := by
  intro p hp hr
  have hP := N24_5.planeLaw_rayLaw hp
  have h1 : ∀ᵐ e ∂p.rayLaw, ∀ c : ℚ, N28_1Fin.inn e (c : ℝ) ∈ N20_1Z.Cc :=
    N28_1Fin.ae_inn_mem hp.2 hP N20_1.measurableSet_Cc_full fun w x hx => by
      filter_upwards [N20_1.n20_1_radial p.q p.ρ (-p.μ) hp.1 hp.2 w x hx,
        N20_1G.good hp.1 hp.2 hx] with r h2 h3
      obtain ⟨t, -, ht⟩ := h2.2 hr
      exact N20_1.mem_Cc_of_compact_at_real h3.2.2.1 ⟨t, ht⟩
  have h2 : ∀ᵐ e ∂p.rayLaw, Tendsto (pt ∘ e.η) atTop (𝓝 pole) :=
    (N20_1.n20_1_from_planeLaw p.q p.ρ p.μ hp.1 hp.2 ⟨_, hP⟩).2
  filter_upwards [h1, h2, hP.2.1] with e h1 h2 h3 ε hε
  have hg := h3.1
  have hfar := tendsto_norm_atTop_iff_cobounded.2 (N24_5.tendsto_cobounded_of_pt h2)
  obtain ⟨S, hS⟩ := eventually_atTop.1 (hfar.eventually_gt_atTop ε⁻¹)
  obtain ⟨n, hn⟩ := exists_nat_ge S
  have hW : Continuous (N28_1Fin.inn e ((n : ℚ) : ℝ)).W := (N29_1.inward_good_at hg _).1
  obtain ⟨t, ht⟩ := N20_1Z.closure_dom_of_Cc hW (h1 n)
  have hsub := closure_domain_subset hg (s := ((n : ℚ) : ℝ)) (t := (t : ℝ≥0)) ht
  refine ⟨((n : ℚ) : ℝ) + ((t : ℝ≥0) : ℝ), fun T hT => ?_⟩
  have hcl : closure (e.domain T) ⊆ e.domain ((n : ℚ) : ℝ) := (closure_mono (domain_anti e hT)).trans hsub
  rw [closure_target hg]
  rintro _ ⟨y, hy, rfl⟩
  induction y using OnePoint.rec with
  | infty => exact ⟨0, mem_ball_self hε, rfl⟩
  | coe z =>
    have hz : ε⁻¹ < ‖z‖ := by
      by_contra! hle
      exact disjoint_disk hg (inv_nonneg.2 hε.le) (fun t ht => hS t (hn.trans (by simpa using ht))) hcl hle hy
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hε).trans hz)
    refine ⟨z⁻¹, ?_, (SphereTopology.invert_pt_of_ne hz0).symm⟩
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_of_inv_lt₀ hε hz

end IGBlueprint.Lib.N41_1Fin
