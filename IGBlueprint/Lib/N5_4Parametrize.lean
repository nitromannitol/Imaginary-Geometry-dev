import IGBlueprint.Lib.N30_1Arc

/-! A prescribed parameter on each of two Jordan boundary arcs is retained
by straightening the model half-disk. This permits the two opposite
faces of a crosscut to be glued along the same parameter. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N5_4

open N30_1Arc
open IGBlueprint

/-- Straightening a Jordan face with both boundary arc parametrizations. -/
theorem exists_param_straighten {u v : ℝ → ℂ} {a b : ℂ}
    (hu : IsArcFrom u a b) (hv : IsArcFrom v a b)
    (huv : arc u ∩ arc v ⊆ {a,b}) :
    ∃ F : ℂ ≃ₜ ℂ, (∀ t ∈ Icc 0 1, F (u₀ t) = u t) ∧
      (∀ t ∈ Icc 0 1, F (v₀ t) = v t) ∧
      F '' (H ∩ D) = jordanIn (arc u ∪ arc v) := by
  obtain ⟨G₀,hG₀,hG₀b⟩ := exists_homeo_param (continuousOn_loop isArc_u₀ isArc_v₀)
    (injOn_loop isArc_u₀ isArc_v₀ disjoint_u₀_v₀)
  obtain ⟨G₁,hG₁,hG₁b⟩ := exists_homeo_param (continuousOn_loop hu hv) (injOn_loop hu hv huv)
  rw [Γ₀_eq,jordanIn_model] at hG₀b
  rw [image_loop hu hv] at hG₁b
  let F := G₀.symm.trans G₁
  have hx (t : ℝ) (ht : t ∈ Icc 0 1) : |2*t-1| ≤ 1 := abs_le.2 ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hup (t : ℝ) (ht : t ∈ Icc 0 1) : G₀ (up (2*t-1)) = v₀ t ∧ G₁ (up (2*t-1)) = v t := by
    have hm := up_mem (hx t ht)
    constructor
    · rw [hG₀ _ hm,loop_up]
      congr 1
      ring
    · rw [hG₁ _ hm,loop_up]
      congr 1
      ring
  have hlo (t : ℝ) (ht : t ∈ Ioo 0 1) : G₀ (lo (2*t-1)) = u₀ t ∧ G₁ (lo (2*t-1)) = u t := by
    have hm := lo_mem (hx t (Ioo_subset_Icc_self ht))
    have hs : 2*t-1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    constructor
    · rw [hG₀ _ hm,loop_lo hs]
      congr 1
      ring
    · rw [hG₁ _ hm,loop_lo hs]
      congr 1
      ring
  have hFv (t : ℝ) (ht : t ∈ Icc 0 1) : F (v₀ t) = v t := by
    obtain ⟨h0,h1⟩ := hup t ht
    rw [← h0]
    simpa [F] using h1
  refine ⟨F,?_,hFv,?_⟩
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst t
      rw [isArc_u₀.2.2.1,← isArc_v₀.2.2.1,hFv _ ht,hv.2.2.1,hu.2.2.1]
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · subst t
      rw [isArc_u₀.2.2.2,← isArc_v₀.2.2.2,hFv _ ht,hv.2.2.2,hu.2.2.2]
    obtain ⟨he0,he1⟩ := hlo t ⟨h0,h1⟩
    rw [← he0]
    simpa [F] using he1
  · have hsi : ∀ S, G₀.symm '' (G₀ '' S) = S := fun S => G₀.toEquiv.symm_image_image S
    rw [← hG₀b,show ⇑F = G₁ ∘ G₀.symm from rfl,image_comp,hsi,hG₁b]

end IGBlueprint.Lib.N5_4
