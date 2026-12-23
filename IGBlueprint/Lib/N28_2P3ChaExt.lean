import IGBlueprint.Lib.N28_2P3Goal
import IGBlueprint.Lib.N28_2P2bInlay
import IGBlueprint.Lib.N30_2FinReflect

/-!
# Node 28.2, piece P3a: the exterior coordinate of a cell at the wall

`K` is a hull and `χ` a conformal map of the half-plane into the exterior of `K` which extends to a closed cap with its
base on `K`. `exists_edge`: the exterior coordinate `J K ∘ χ` extends continuously to the open base, with values on the
unit circle, and the exterior chart `F K` takes the extension back to `χ`. `cell_ext`: a component of `D \ K` with one point in
the exterior lies in the exterior.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open IGBlueprint IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2b
open IGBlueprint.Lib.N24_3Fin (F J ext Hull)

namespace IGBlueprint.Lib.N28_2P3

/-- A cell with one point in the exterior lies in the exterior. -/
theorem cell_ext {D K : Set ℂ} {u p : ℂ} (hp : p ∈ cellOf D K u) (he : p ∈ ext K) : cellOf D K u ⊆ ext K := by
  have hc : IsPreconnected (pt '' cellOf D K u) :=
    isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn
  have hs : pt '' cellOf D K u ⊆ (pt '' K)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    exact (connectedComponentIn_subset _ _ hz).2 (OnePoint.coe_injective h ▸ hw)
  have h1 := hc.subset_connectedComponentIn (mem_image_of_mem pt hp) hs
  have h2 : connectedComponentIn (pt '' K)ᶜ pole = connectedComponentIn (pt '' K)ᶜ (pt p) := connectedComponentIn_eq he
  intro z hz
  show pt z ∈ connectedComponentIn (pt '' K)ᶜ pole
  rw [h2]; exact h1 (mem_image_of_mem _ hz)

theorem shift_tendsto (a y : ℝ) : Tendsto (fun z : ℂ => z + a) (𝓝[H] (y : ℂ)) (𝓝[H] ((y + a : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => ?_⟩
  · rw [Complex.ofReal_add]
    exact ((continuous_id.add continuous_const).tendsto (y : ℂ)).mono_left nhdsWithin_le_nhds
  · have h : 0 < z.im := hz
    show 0 < (z + a).im
    simpa using h

section

variable {K : Set ℂ} {A : Cap} {χ : ℂ → ℂ} (hK : Hull K) (hA : A.valid) (hd : DifferentiableOn ℂ χ H)
  (hm : MapsTo χ H (ext K)) (hc : ContinuousOn χ (closure (points A.inside))) (hw : ∀ x ∈ A.flat, χ x ∈ K)

include hA hc in
theorem edge_cont {x : ℝ} (hx : x ∈ Ioo A.l A.r) : Tendsto χ (𝓝[H] (x : ℂ)) (𝓝 (χ x)) := by
  obtain ⟨ε, hε, h1, -⟩ := base_ball hA hx
  refine (hc x (N37_3.mem_closure_points hA (Ioo_subset_Icc_self hx))).tendsto.mono_left (nhdsWithin_le_iff.2 ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε)] with z hz hz1
  exact subset_closure (h1 z hz1 hz)

include hK hA hm hc hw in
/-- The exterior coordinate tends to the circle at the base. -/
theorem edge_norm {x : ℝ} (hx : x ∈ Ioo A.l A.r) : Tendsto (fun z => ‖J K (χ z)‖) (𝓝[H] (x : ℂ)) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := hK.J_near (show 1 - ε < 1 by linarith)
  filter_upwards [Metric.tendsto_nhds.1 (edge_cont hA hc hx) δ hδ, self_mem_nhdsWithin] with z hz hzH
  have h2 := h1 _ (hm hzH) ⟨_, hw x (Ioo_subset_Icc_self hx), hz⟩
  have h3 := (N24_3Fin.mem_punc.1 (hK.J_mem (hm hzH))).1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

include hK hA hd hm hc hw in
/-- The boundary value at a point of the base. -/
theorem edge_value {x : ℝ} (hx : x ∈ Ioo A.l A.r) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ Tendsto (J K ∘ χ) (𝓝[H] (x : ℂ)) (𝓝 ω) ∧ F K ω = χ x := by
  set r := min (x - A.l) (A.r - x) with hr
  have hr0 : 0 < r := lt_min (by linarith [hx.1]) (by linarith [hx.2])
  have hr1 : r ≤ x - A.l := min_le_left _ _
  have hr2 : r ≤ A.r - x := min_le_right _ _
  have hH : ∀ z ∈ halfDisk r, z + x ∈ H := fun z hz => by
    have h : 0 < z.im := hz.1
    show 0 < (z + x).im
    simpa using h
  obtain ⟨ω, h1, h2, -⟩ := N30_2Fin.boundary_value (Θ := fun z => J K (χ (z + x))) hr0
    ((hK.J_diff.comp hd hm).comp (differentiableOn_id.add_const _) hH)
    (fun z hz => by simpa using (N24_3Fin.mem_punc.1 (hK.J_mem (hm (hH z hz)))).1)
    (fun y hy => (edge_norm hK hA hm hc hw (x := y + x) ⟨by linarith [hy.1], by linarith [hy.2]⟩).comp (shift_tendsto x y))
  have h3 : Tendsto (J K ∘ χ) (𝓝[H] (x : ℂ)) (𝓝 ω) := by
    have h4 := shift_tendsto (-x) x
    rw [add_neg_cancel, Complex.ofReal_zero] at h4
    refine (h2.comp h4).congr fun z => ?_
    simp
  refine ⟨ω, h1, h3, ?_⟩
  have := neBot_real x
  have h5 : Tendsto (fun z => F K (J K (χ z))) (𝓝[H] (x : ℂ)) (𝓝 (F K ω)) := by
    have h0 : ω ≠ 0 := fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1
    refine (hK.F_cont ω ⟨mem_closedBall_zero_iff.2 h1.le, h0⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h3, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h6 := N24_3Fin.mem_punc.1 (hK.J_mem (hm hz))
    exact ⟨mem_closedBall_zero_iff.2 h6.1.le, h6.2⟩
  refine tendsto_nhds_unique h5 ((edge_cont hA hc hx).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz using (hK.F_J (hm hz)).symm

theorem Hb_sub (A : Cap) : Hb A ⊆ closure H := by
  rintro z (hz | ⟨x, -, rfl⟩)
  · exact subset_closure hz
  · rw [clH]; simp

include hK hA hd hm hc hw in
/-- **The exterior coordinate up to the open base.** -/
theorem exists_edge : ∃ j : ℂ → ℂ, ContinuousOn j (Hb A) ∧ EqOn j (J K ∘ χ) H ∧ (∀ x ∈ Ioo A.l A.r, ‖j x‖ = 1) ∧
    ∀ z ∈ Hb A, F K (j z) = χ z := by
  have hcH : ContinuousOn (J K ∘ χ) H := (hK.J_diff.comp hd hm).continuousOn
  have h1 : EqOn (extendFrom H (J K ∘ χ)) (J K ∘ χ) H := fun z hz => extendFrom_eq (subset_closure hz) (hcH z hz)
  have h2 : ∀ x ∈ Ioo A.l A.r, ‖extendFrom H (J K ∘ χ) (x : ℂ)‖ = 1 ∧ F K (extendFrom H (J K ∘ χ) (x : ℂ)) = χ x := by
    intro x hx
    obtain ⟨ω, a1, a2, a3⟩ := edge_value hK hA hd hm hc hw hx
    rw [extendFrom_eq (Hb_sub A (Or.inr ⟨x, hx, rfl⟩)) a2]
    exact ⟨a1, a3⟩
  refine ⟨_, continuousOn_extendFrom (Hb_sub A) ?_, h1, fun x hx => (h2 x hx).1, ?_⟩
  · rintro z (hz | ⟨x, hx, rfl⟩)
    · exact ⟨_, hcH z hz⟩
    · obtain ⟨ω, -, a2, -⟩ := edge_value hK hA hd hm hc hw hx
      exact ⟨ω, a2⟩
  · rintro z (hz | ⟨x, hx, rfl⟩)
    · rw [h1 hz]; exact hK.F_J (hm hz)
    · exact (h2 x hx).2

include hA hm hw in
/-- The chart is injective on the half-plane with the open base. -/
theorem Hb_inj (hi : InjOn χ H) (hci : InjOn χ (closure (points A.inside))) : InjOn χ (Hb A) := by
  rintro z (hz | ⟨x, hx, rfl⟩) w (hz' | ⟨y, hy, rfl⟩) h
  · exact hi hz hz' h
  · exact absurd (h ▸ hw y (Ioo_subset_Icc_self hy)) (Hull.ext_disjoint (hm hz))
  · exact absurd (h ▸ hw x (Ioo_subset_Icc_self hx)) (Hull.ext_disjoint (hm hz'))
  · exact hci (N37_3.mem_closure_points hA (Ioo_subset_Icc_self hx))
      (N37_3.mem_closure_points hA (Ioo_subset_Icc_self hy)) h

end

end IGBlueprint.Lib.N28_2P3
