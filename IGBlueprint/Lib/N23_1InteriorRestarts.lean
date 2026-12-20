import IGBlueprint.Lib.N24_5Ray

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- Interior radial continuations from all rational cuts force the projected whole-plane
trace to be injective: a later return would lie in the past hull of an intermediate cut. -/
theorem injective_tip_of_interior_restarts {e : PlaneRay} (he : e.generated)
    (hinterior : ∀ q : ℚ, ∀ t : ℝ≥0, 0 < t → (e.inward (q : ℝ)).tip t ∈ D) : Function.Injective e.η := by
  have hsep : ∀ {s t : ℝ}, s < t → e.η s ≠ e.η t := by
    intro s t hst heq
    obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn hst
    let τ : ℝ≥0 := ⟨t-q, sub_nonneg.2 hqt.le⟩
    have hτ : 0 < τ := sub_pos.2 hqt
    have ht : (q : ℝ) + (τ : ℝ) = t := by
      change (q : ℝ) + (t - (q : ℝ)) = t
      ring
    have hstep := ((he t).2.2.2 (q : ℝ) hqt.le).2.2.2 τ ht.le
    have hmem := N24_5Ray.mem_of_mem_D (N24_5Ray.atTip_of_generated he (q : ℝ)).1 (hinterior q τ hτ)
    have htip : e.inv (q : ℝ) (pt ((e.inward (q : ℝ)).tip τ)) = pt (e.η t) := by
      have h := hstep.2.1
      rwa [ht] at h
    rw [htip, ← heq] at hmem
    have htrace : e.η s ∈ e.trace (q : ℝ) := mem_insert_of_mem _ ⟨s, hsq.le, rfl⟩
    exact (connectedComponentIn_subset _ _ hmem) ⟨e.η s, htrace, rfl⟩
  intro s t heq
  rcases lt_trichotomy s t with h | h | h
  · exact (hsep h heq).elim
  · exact h
  · exact (hsep h heq.symm).elim

/-- Every physical tip reached from an earlier rational cut inside the
reciprocal disk is nonzero, because the origin belongs to every past trace. -/
theorem nonzero_tip_of_interior_restarts {e : PlaneRay} (he : e.generated)
    (hinterior : ∀ q : ℚ, ∀ t : ℝ≥0, 0 < t → (e.inward (q : ℝ)).tip t ∈ D) :
    ∀ t, e.η t ≠ 0 := by
  intro t hzero
  obtain ⟨q,hqlo,hqhi⟩ := exists_rat_btwn (show t-1 < t by linarith)
  let τ : ℝ≥0 := ⟨t-q,sub_nonneg.2 hqhi.le⟩
  have hτ : 0 < τ := sub_pos.2 hqhi
  have ht : (q : ℝ)+(τ : ℝ) = t := by change (q : ℝ)+(t-q) = t; ring
  have hstep := ((he t).2.2.2 (q : ℝ) hqhi.le).2.2.2 τ ht.le
  have hm := N24_5Ray.mem_of_mem_D (N24_5Ray.atTip_of_generated he (q : ℝ)).1 (hinterior q τ hτ)
  have htip : e.inv (q : ℝ) (pt ((e.inward (q : ℝ)).tip τ)) = pt (e.η t) := by
    have h := hstep.2.1
    rwa [ht] at h
  rw [htip,hzero] at hm
  exact (connectedComponentIn_subset _ _ hm) ⟨0,N24_5Ray.zero_mem_trace e _,rfl⟩

end IGBlueprint.Lib.N29_1
