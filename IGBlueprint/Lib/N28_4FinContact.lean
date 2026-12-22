import IGBlueprint.Lib.N28_4FinTwin
import IGBlueprint.Lib.N23_1SimpleLift

/-!
# Node 28.4: the contact rule at all contacts of two plane rays of one field

`ae_contact`: for two seeds, almost surely at all common points. `ae_match`: a common outgoing arc
continues for ever. For `κ ≤ 8/3` the rays are simple and every common point is a merger.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

theorem fr_of_ridge {x : ℝ → ℂ} {z : ℂ} (hx : Ridge x z) {s : ℝ} (hz : x s ≠ z)
    (h : ∀ r < s, x r ≠ x s) : Fr x s := by
  intro N hN hcl
  obtain ⟨M, hMN, hMo, hsM⟩ := mem_nhds_iff.1 hN
  -- far in the past the path is near its seed
  obtain ⟨A, hA⟩ := eventually_atBot.1 (hx.bot.eventually
    (Metric.closedBall_mem_nhds z (show 0 < dist (x s) z / 2 by
      have := dist_pos.2 hz; positivity)))
  have hsub : x '' (Iic s \ N) ⊆ Metric.closedBall z (dist (x s) z / 2) ∪ x '' (Icc A s \ M) := by
    rintro _ ⟨r, ⟨hr1, hr2⟩, rfl⟩
    rcases le_total r A with h1 | h1
    · exact Or.inl (hA r h1)
    · exact Or.inr ⟨r, ⟨⟨h1, hr1⟩, fun h2 => hr2 (hMN h2)⟩, rfl⟩
  have hc : IsClosed (Metric.closedBall z (dist (x s) z / 2) ∪ x '' (Icc A s \ M)) :=
    Metric.isClosed_closedBall.union ((isCompact_Icc.diff hMo).image hx.cont).isClosed
  rcases closure_minimal hsub hc hcl with h1 | ⟨r, ⟨hr1, hr2⟩, hr3⟩
  · have := dist_pos.2 hz
    rw [Metric.mem_closedBall] at h1; linarith
  · rcases hr1.2.lt_or_eq with h2 | rfl
    · exact h r h2 hr3
    · exact hr2 hsM

theorem rho_flow (k : ℝ) : (sd k).ρ = 2 - k := by
  show 2 - k + fullTurn * 0 / lam k = 2 - k
  rw [mul_zero, zero_div, add_zero]

theorem ae_injective (hk : flowing k) (hk' : k ≤ 8/3) (hF : PlaneVersion (sd k) F) (θ : ℝ) (z : ℂ) :
    ∀ᵐ h ∂plaw (sd k), Function.Injective (ln F θ z h) := by
  have hav : avoid (sd k).q ≤ (sd k).ρ := by
    rw [rho_flow]
    show k / 2 - 2 ≤ 2 - k
    linarith
  have h1 := N23_1.ae_simple_lift_of_avoid (good hk) hk.2 hav
  rw [← N24_5.Closed.map_fst_entrance (good hk)] at h1
  have h2 := ae_read (good hk) hF z (θ * (sd k).σ) (Q := fun y => Function.Injective y.1.η)
    ((ae_of_ae_map measurable_fst.aemeasurable h1).mono fun y hy => hy.2.1)
  exact h2.mono fun h hh a b hab => hh (add_right_cancel (show _ + z = _ + z from hab))

/-- **The contact rule at all common points.** -/
theorem ae_contact (h27 : Frozen27_5) (h28 : Frozen28_2) (hk : flowing k)
    (hG : PlaneGraph (sd k)) (hF : PlaneVersion (sd k) F) (θ : ℝ) (z w : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ s t, ln F θ z h s = ln F θ w h t →
      CR (ln F θ z h) (ln F θ w h) s t ∧ (k ≤ 8/3 → Co (ln F θ z h) (ln F θ w h) s t) := by
  rcases le_or_gt k (8/3) with hk' | hk'
  · filter_upwards [ae_fresh_rule h27 hk hF θ z w, ae_injective hk hk' hF θ z,
      ae_injective hk hk' hF θ w, ae_ray hk hF θ z, ae_ray hk hF θ w] with h h1 h2 h3 h4 h5 s t hst
    exact h1 s t (fr_of_ridge (h4.ridge z) (h4.ne_seed s) fun r hr => fun he => hr.ne (h2 he))
      (fr_of_ridge (h5.ridge w) (h5.ne_seed t) fun r hr => fun he => hr.ne (h3 he)) hst
  · have hc : (sd k).ρ < avoid (sd k).q := by
      rw [rho_flow]
      show 2 - k < k / 2 - 2
      linarith
    have hrep := (h28 (sd k) (good hk) hk.2 hc).1
    have hd := TopologicalSpace.denseRange_denseSeq ℂ
    have h1 : ∀ᵐ h ∂plaw (sd k), ∀ i j s t,
        Fr (ln F θ (TopologicalSpace.denseSeq ℂ i + z) h) s →
        Fr (ln F θ (TopologicalSpace.denseSeq ℂ j + w) h) t →
        ln F θ (TopologicalSpace.denseSeq ℂ i + z) h s =
          ln F θ (TopologicalSpace.denseSeq ℂ j + w) h t →
        CR (ln F θ (TopologicalSpace.denseSeq ℂ i + z) h)
          (ln F θ (TopologicalSpace.denseSeq ℂ j + w) h) s t := by
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro j
      exact (ae_fresh_rule h27 hk hF θ _ _).mono fun h h1 s t a b c => (h1 s t a b c).1
    filter_upwards [h1, ae_twin hk hG hF hrep θ hd z, ae_twin hk hG hF hrep θ hd w]
      with h h1 h2 h3 s t hst
    obtain ⟨i, u, hu, gu⟩ := h2 s
    obtain ⟨j, v, hv, gv⟩ := h3 t
    exact ⟨CR.germ gu gv (h1 i j u v hu hv (by rw [gu.pos, gv.pos, hst])),
      fun h => absurd h (not_le.2 hk')⟩

/-- A common outgoing arc of two rays continues for ever. -/
theorem mat_of_rule {x y : ℝ → ℂ} {z w : ℂ} (hx : Ridge x z) (hy : Ridge y w)
    (h : ∀ s t, x s = y t → CR x y s t) {s t : ℝ} (hst : Co x y s t) : Mat x y s t :=
  mat_of_co hx hy (fun a b hab => (h a b hab).keep) hst

end IGBlueprint.Lib.N28_4Fin
