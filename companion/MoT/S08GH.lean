import MoT.S08GG

/-!
# Piece 8g, part H: every chart, walls, boundedness, the larger coordinate
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Real NNReal

namespace MoT.S08G
open Anc7 Anc8

theorem Descends.max {x y : ℝ → ℝ} (hx : Descends x) (hy : Descends y) : Descends fun s => max (x s) (y s) := by
  refine ⟨fun s t hst => max_lt_max (hx.anti hst) (hy.anti hst), hx.cont.max hy.cont, fun r => ?_⟩
  obtain ⟨s, hs⟩ := hx.onto r
  obtain ⟨t, ht⟩ := hy.onto r
  rcases le_total s t with h | h
  · exact ⟨t, by show Max.max (x t) (y t) = r; rw [ht, max_eq_right (hs ▸ hx.anti.antitone h)]⟩
  · exact ⟨s, by show Max.max (x s) (y s) = r; rw [hs, max_eq_left (ht ▸ hy.anti.antitone h)]⟩

theorem Descends.shift {x : ℝ → ℝ} (hx : Descends x) (c : ℝ) : Descends fun s => x s - c :=
  ⟨fun _ _ hst => sub_lt_sub_right (hx.anti hst) c, hx.cont.sub continuous_const, fun r => by
    obtain ⟨s, hs⟩ := hx.onto (r + c); exact ⟨s, by simp [hs]⟩⟩

section
variable {e : PlaneRay} (h : Free e)
include h

theorem exists_chart : ∃ ψ, SlitChart e ψ := by
  obtain ⟨ψ, g, x₁, x₂, b⟩ := h.exists_base
  exact ⟨ψ, ⟨b.diff, b.bij, b.neg, b.pos⟩⟩

theorem exists_walls {ψ : ℂ → ℂ} (c : SlitChart e ψ) : ∃ x₁ x₂, Walls e ψ x₁ x₂ := by
  obtain ⟨ψ₀, g, x₁, x₂, b⟩ := h.exists_base
  obtain ⟨d, hd⟩ := translate_of_charts b.diff b.bij c.diff c.bij b.inv b.gneg b.gpos c.neg c.pos
  have key : ∀ {x : ℝ → ℝ} {y : ℝ}, (∀ s, Tendsto ψ₀ (edge (x s) y) (𝓝 (e.η s)⁻¹)) → ∀ s,
      Tendsto ψ (edge (x s - d) y) (𝓝 (e.η s)⁻¹) := fun {x y} hx s => by
    have h1 := edge_shift d (x s - d) y
    rw [sub_add_cancel] at h1
    refine ((hx s).comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (hd z hz).symm
  exact ⟨_, _, b.run₁.shift d, b.run₂.shift d, by simpa using key b.low, key b.up⟩

end

theorem chart_bounded {e : PlaneRay} {ψ : ℂ → ℂ} (c : SlitChart e ψ) {x₁ x₂ : ℝ → ℝ} (w : Walls e ψ x₁ x₂) (r : ℝ) :
    Bornology.IsBounded (ψ '' {z ∈ S | z.re ≤ r}) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z ∈ S, z.re ≤ R → ‖ψ z‖ ≤ 1 := by
    have h1 := c.neg (closedBall_mem_nhds 0 one_pos)
    rw [endNeg, mem_map, mem_inf_principal, mem_comap] at h1
    obtain ⟨t, ht, h2⟩ := h1
    obtain ⟨R, hR⟩ := mem_atBot_sets.1 ht
    exact ⟨R, fun z hz hr => mem_closedBall_zero_iff.1 (h2 (hR _ hr) hz)⟩
  have hK : IsCompact (Icc R r ×ℂ Icc 0 π) := isCompact_Icc.reProdIm isCompact_Icc
  have hloc : ∀ p ∈ Icc R r ×ℂ Icc 0 π, ∃ y, Tendsto ψ (𝓝[S] p) (𝓝 y) := by
    intro p hp
    have hp2 : p ∈ Sb := hp.2
    by_cases hS : p ∈ S
    · exact ⟨_, c.diff.continuousOn p hS⟩
    have h1 : p = (p.re : ℂ) + p.im * Complex.I := (Complex.re_add_im p).symm
    rcases edge_cases hp2 hS with h2 | h2
    · obtain ⟨s, hs⟩ := w.run₁.onto p.re
      have h3 := w.low s
      rw [edge, hs] at h3
      exact ⟨_, by rw [h1, h2]; simpa using h3⟩
    · obtain ⟨s, hs⟩ := w.run₂.onto p.re
      have h3 := w.up s
      rw [edge, hs] at h3
      exact ⟨_, by rw [h1, h2]; exact h3⟩
  have hb : Bornology.IsBounded (ψ '' ((Icc R r ×ℂ Icc 0 π) ∩ S)) := by
    refine hK.induction_on (p := fun s => Bornology.IsBounded (ψ '' (s ∩ S))) (by simp)
      (fun s t hst ht => ht.subset (image_mono (inter_subset_inter_left _ hst)))
      (fun s t hs ht => by rw [union_inter_distrib_right, image_union]; exact hs.union ht) fun p hp => ?_
    obtain ⟨y, hy⟩ := hloc p hp
    obtain ⟨t, ht, h2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hy (ball_mem_nhds y one_pos))
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, isBounded_ball.subset (image_subset_iff.2 h2)⟩
  refine (hb.union (isBounded_closedBall (x := (0 : ℂ)) (r := 1))).subset ?_
  rintro _ ⟨z, ⟨hz, hr⟩, rfl⟩
  rcases le_total z.re R with h1 | h1
  · exact Or.inr (mem_closedBall_zero_iff.2 (hR z hz h1))
  · exact Or.inl ⟨z, ⟨⟨⟨h1, hr⟩, S_sub hz⟩, hz⟩, rfl⟩

/-- **The first half of 8g**, for one ray without repeats. -/
theorem half_one {e : PlaneRay} (h : Free e) : (∃ ψ, SlitChart e ψ) ∧ ∀ ψ, SlitChart e ψ →
    (∀ c : ℝ, Bornology.IsBounded (ψ '' {z ∈ S | z.re ≤ c})) ∧ (∃ x₁ x₂, Walls e ψ x₁ x₂) ∧
    ∀ x₁ x₂, Walls e ψ x₁ x₂ → Descends (fun s => max (x₁ s) (x₂ s)) ∧ ∀ v, ∃ F, CutChart e ψ x₁ x₂ v F := by
  refine ⟨exists_chart h, fun ψ c => ?_⟩
  obtain ⟨x₁, x₂, w⟩ := exists_walls h c
  exact ⟨chart_bounded c w, ⟨x₁, x₂, w⟩, fun y₁ y₂ w' => ⟨w'.run₁.max w'.run₂, fun v => exists_cut h v c w'⟩⟩

end MoT.S08G
