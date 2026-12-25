import IGBlueprint.Lib.N29_8Lens
import MoT.Anc5Def

/-!
# 5.M3, part C, tool 2: the Riemann map of a Jordan domain

`jordan_inside`: a Jordan domain is the inside of its curve. `riemann`: Carathéodory's theorem for `IsJordan`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint Metric

namespace MoT.S05M3

open Anc

open InteractingSLE.WangWu LQGMetric.JordanMap in
/-- A Jordan domain is the inside of its curve. -/
theorem jordan_inside {Ω : Window} {c : Circle → ℂ} (hc : IsJordan Ω c) :
    IsJordanCurve (range c) ∧ points Ω = jordanIn (range c) := by
  have hJ : IsJordanCurve (range c) := by
    have he : ∀ z : Circle, Function.extend ((↑) : Circle → ℂ) c 0 z = c z := fun z => Subtype.val_injective.extend_apply _ _ _
    have hs : ∀ w ∈ sphere (0 : ℂ) 1, ∃ z : Circle, (z : ℂ) = w := fun w hw => ⟨⟨w, hw⟩, rfl⟩
    refine ⟨Function.extend ((↑) : Circle → ℂ) c 0, ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact hc.cont.congr fun z => (he z).symm
    · intro w hw w' hw' h
      obtain ⟨z, rfl⟩ := hs w hw
      obtain ⟨z', rfl⟩ := hs w' hw'
      rw [he, he] at h
      rw [hc.inj h]
    · ext y; constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨z, rfl⟩ := hs w hw
        exact ⟨z, (he z).symm⟩
      · rintro ⟨z, rfl⟩
        exact ⟨z, z.2, he z⟩
  refine ⟨hJ, ?_⟩
  set J := range c
  have hfr : frontier (points Ω) = J := hc.front
  have hdis : Disjoint (points Ω) J := by
    rw [← hfr]; exact (disjoint_iff_inter_eq_empty.2 Ω.isOpen.inter_frontier_eq)
  have key : ∀ {A : Set ℂ}, IsPreconnected A → Disjoint A J → (A ∩ points Ω).Nonempty → A ⊆ points Ω := fun hA hd hn =>
    Lib.N29_8Lens.sub_of_frontier hA hn (hfr ▸ hd)
  have hin : points Ω ⊆ jordanIn J := by
    rcases IsPreconnected.subset_jordanIn_or_subset_jordanOut hJ hc.conn.isPreconnected
      hdis with h | h
    · exact h
    · obtain ⟨w, hw⟩ := hc.conn.nonempty
      exact absurd (hc.bdd.subset (key (isPreconnected_jordanOut hJ) (disjoint_left.2 fun z hz => hz.1) ⟨w, h hw, hw⟩))
        (JordanSides hJ).2.2.2.2.2.2.1
  obtain ⟨w, hw⟩ := hc.conn.nonempty
  exact Subset.antisymm hin (key (isPreconnected_jordanIn hJ) (disjoint_left.2 fun z hz => hz.1) ⟨w, hin hw, hw⟩)

open InteractingSLE.WangWu LQGMetric.JordanMap in
/-- The components of the complement of a Jordan domain are not bounded. -/
theorem jordan_unbounded {Ω : Window} {c : Circle → ℂ} (hc : IsJordan Ω c) :
    ∀ a ∉ points Ω, ¬ Bornology.IsBounded (connectedComponentIn (points Ω)ᶜ a) := by
  obtain ⟨hJ, he⟩ := jordan_inside hc
  obtain ⟨h, -, hb⟩ := exists_homeomorph_jordanIn hJ
  rw [← he] at hb
  intro a ha hbd
  obtain ⟨p, rfl⟩ := h.surjective a
  have hp : 1 ≤ ‖p‖ := by
    by_contra hlt
    exact ha (hb ▸ mem_image_of_mem h (mem_ball_zero_iff.2 (not_le.1 hlt)))
  set R : Set ℂ := (fun r : ℝ => (r : ℂ) * p) '' Ici 1
  have hR : h '' R ⊆ connectedComponentIn (points Ω)ᶜ (h p) := by
    refine IsPreconnected.subset_connectedComponentIn ?_ ⟨p, ⟨1, mem_Ici.2 le_rfl, by simp⟩, rfl⟩ ?_
    · exact (isPreconnected_Ici.image _ (by fun_prop)).image _ h.continuous.continuousOn
    · rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩ hm
      rw [← hb] at hm
      obtain ⟨q, hq, hq'⟩ := hm
      rw [h.injective hq', mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hr)] at hq
      nlinarith [show (1 : ℝ) ≤ r from hr]
  have h1 : IsCompact (h.symm '' closure (h '' R)) := (hbd.subset hR).isCompact_closure.image h.symm.continuous
  have h2 : Bornology.IsBounded R := h1.isBounded.subset fun z hz => ⟨h z, subset_closure (mem_image_of_mem h hz), h.symm_apply_apply z⟩
  obtain ⟨C, hC⟩ := h2.exists_norm_le
  have h3 := hC _ ⟨max 1 (C + 1), mem_Ici.2 (le_max_left _ _), rfl⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))] at h3
  nlinarith [le_max_left 1 (C + 1), le_max_right 1 (C + 1)]

/-- **Carathéodory's theorem** for `IsJordan`. -/
theorem riemann {Ω : Window} {c : Circle → ℂ} (hc : IsJordan Ω c) :
    ∃ φ : ℂ → ℂ, ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (closedBall 0 1) ∧ DifferentiableOn ℂ φ (ball 0 1) ∧
      φ '' ball 0 1 = points Ω ∧ φ '' sphere 0 1 = range c := by
  obtain ⟨z₀, hz₀⟩ := hc.conn.nonempty
  let τ : ℂ ≃ₜ ℂ := Homeomorph.addRight (-z₀)
  let Ω' : Window := ⟨τ '' points Ω, τ.isOpenMap _ Ω.isOpen⟩
  have hc' : IsJordan Ω' (τ ∘ c) :=
    ⟨τ.continuous.comp hc.cont, τ.injective.comp hc.inj, hc.conn.image _ τ.continuous.continuousOn,
      (hc.bdd.isCompact_closure.image τ.continuous).isBounded.subset (image_mono subset_closure), by
        show frontier (τ '' points Ω) = _
        rw [← τ.image_frontier, hc.front, range_comp]⟩
  have h0 : (0 : ℂ) ∈ points Ω' := ⟨z₀, hz₀, add_neg_cancel z₀⟩
  obtain ⟨φ, h1, h2, h3, -, h4, h5⟩ := LQGMetric.JordanMap.jm_jordan_closedDisc_extension' Ω'.isOpen hc'.conn.isPreconnected h0 hc'.bdd
    (jordan_unbounded hc') (by
      show LQGMetric.JordanMap.IsJordanCurve (frontier (points Ω'))
      rw [hc'.front]; exact (jordan_inside hc').1)
  have hτ : ∀ w, τ.symm w = w + z₀ := fun w => τ.symm_apply_eq.2 (by show w = w + z₀ + -z₀; ring)
  have hi : ∀ A : Set ℂ, (fun w => φ w + z₀) '' A = τ.symm '' (φ '' A) := fun A => by
    rw [image_image]; simp only [hτ]
  refine ⟨fun w => φ w + z₀, h1.add continuousOn_const, fun z hz w hw h => h2 hz hw (add_right_cancel h), h3.add_const _, ?_, ?_⟩
  · rw [hi, h4]; exact (image_image _ _ _).trans (by simp)
  · rw [hi, h5]
    show τ.symm '' frontier (points Ω') = _
    rw [hc'.front, range_comp, image_image]; simp

end MoT.S05M3
