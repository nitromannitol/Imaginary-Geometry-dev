import IGBlueprint.Lib.N59_2FinStem

/-!
# Node 59.2: a tail to infinity runs in the closure of the exterior

`free_of_curve`: a simple curve in the closed half-plane that ends at infinity and leaves a compact
set `S` after its start runs at points near which the half-plane is in the unbounded face of `S`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N59_2Fin

open InteractingSLE InteractingSLE.HalfPlaneSep

variable {S : Set ℂ} {Y : Curve}

theorem run_ne_finish (hs : Y.Simple) (hf : Y.finish = pole) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    Y.run t ≠ pole := fun h =>
  ht.2.ne (hs ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans hf.symm))

theorem free_of_curve (hS : IsCompact S) (hs : Y.Simple) (hf : Y.finish = pole)
    (hY : Y.trace ⊆ closure half) (hd : ∀ z ∈ S, pt z ∈ Y.trace → pt z = Y.start) :
    ∀ t ∈ Ioo (0:ℝ) 1, IsFreeAt S (value (Y.run t)) := by
  have hne : ∀ t ∈ Ioo (0:ℝ) 1, Y.run t ≠ pole := fun t ht => run_ne_finish hs hf ⟨ht.1.le, ht.2⟩
  set X := (fun t => value (Y.run t)) '' Ioo 0 1 with hX
  have hXc : IsPreconnected X := isPreconnected_Ioo.image _ fun t ht =>
    ((continuousAt_value' (hne t ht)).comp (continuous_run Y).continuousAt).continuousWithinAt
  have hXu : ¬ Bornology.IsBounded X := by
    intro hb
    have hK : IsCompact (pt '' closure X) :=
      (isCompact_of_isClosed_isBounded isClosed_closure hb.closure).image OnePoint.continuous_coe
    have h1 : Y.run 1 ∈ closure (Y.run '' Ioo 0 1) := by
      refine image_closure_subset_closure_image (continuous_run Y) ⟨1, ?_, rfl⟩
      rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
    have h2 : Y.run '' Ioo 0 1 ⊆ pt '' closure X := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨value (Y.run t), subset_closure ⟨t, ht, rfl⟩, pt_value (hne t ht)⟩
    obtain ⟨w, -, hw⟩ := closure_minimal h2 hK.isClosed h1
    exact OnePoint.coe_ne_infty _ (hw.trans hf)
  have hXs : X ⊆ {w | 0 ≤ w.im} \ S := by
    rintro _ ⟨t, ht, rfl⟩
    have hm : Y.run t ∈ Y.trace := ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
    refine ⟨closure_half_im ?_, fun h => ?_⟩
    · rw [pt_value (hne t ht)]; exact hY hm
    · have h1 := hd _ h (by rw [pt_value (hne t ht)]; exact hm)
      rw [pt_value (hne t ht)] at h1
      exact ht.1.ne' (hs ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩ h1)
  exact fun t ht => isFreeAt_of_not_isBounded hS.isClosed hS.isBounded hXc hXu hXs _ ⟨t, ht, rfl⟩

theorem IsFreeAt.mem_closure {z : ℂ} (h : IsFreeAt S z) (hz : 0 ≤ z.im) :
    z ∈ closure (H \ fillH S) := by
  obtain ⟨ε, hε, h1⟩ := h
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨w, hw, hw'⟩ := Metric.mem_closure_iff.1 (mem_closure_uh hz) (min δ ε) (lt_min hδ hε)
  exact ⟨w, h1 ⟨by rw [mem_ball']; exact hw'.trans_le (min_le_right _ _), hw⟩,
    hw'.trans_le (min_le_left _ _)⟩

end IGBlueprint.Lib.N59_2Fin
