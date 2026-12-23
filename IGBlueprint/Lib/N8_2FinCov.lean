import IGBlueprint.Lib.N8_2FinGeo
import IGBlueprint.Lib.N8_1FinTurn

/-!
# Node 8.2: the chart beyond a last piece from a remote mark

`covers_one`: if the last piece, read from a remote left root `Y`, avoids the ball of radius `R` about the
origin, the chart beyond it covers the part of radius `R`. `line_one`: this chart on the real line, and
the homeomorphism `T` that compares it with an affine chart. `flip_one`: the flipped remaining walls.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N17_2Chart (aff)

theorem covers_one {c : Curve} {r : Pocket} (h : Side1 .left c r) {a b Y R : ℝ} (ha : 0 < a) (hY : Y < 0) (hR0 : 0 < R)
    (hR : ∀ z ∈ c.finiteTrace, R ≤ ‖z + (Y : ℂ)‖) :
    Covers (translate (Y : ℂ) ∘ r.chart ∘ aff a b) R := by
  obtain ⟨Θ, h0, hΘ⟩ := exists_theta h
  have hΘ' : ∀ y, 0 ≤ y → r.chart (realPt y) = realPt (Θ y) := fun y hy =>
    hΘ y (by show 0 ≤ Side.right.sign * y; simpa [Side.sign] using hy)
  have ha' : 0 < a⁻¹ := inv_pos.2 ha
  have hback : ∀ q ∈ half, ∃ p ∈ half, aff a b p = q := fun q hq =>
    ⟨_, (Emb.aff ha' (-(a⁻¹ * b))).up hq, aff_comp ha q⟩
  have hRY : R ≤ |Y| := by
    have h1 : (0 : ℂ) ∈ c.finiteTrace := by
      show pt 0 ∈ c.trace
      rw [← h.walk.start]
      exact start_mem c
    have := hR _ h1
    rwa [zero_add, Complex.norm_real] at this
  rw [abs_of_neg hY] at hRY
  -- the real points beyond the root are covered
  have hreal : ∀ y, 0 < y → ∃ t, 0 < t ∧ r.chart (realPt t) = realPt y := fun y hy => by
    have h1 : 0 < Θ.symm y := by rw [Θ.lt_symm_apply, h0]; exact hy
    exact ⟨_, h1, by rw [hΘ' _ h1.le, Θ.apply_symm_apply]⟩
  refine ⟨fun z hz hzR => ?_, fun x hx => ?_⟩
  · set V : Set ℂ := Metric.ball ((-Y : ℝ) : ℂ) R ∩ H with hV
    have hYpos : ∀ z ∈ V, z ∈ H \ c.finiteTrace := fun z hz => ⟨hz.2, fun hm => by
      have h1 := hR z hm
      have h2 := hz.1
      rw [Metric.mem_ball, dist_eq_norm] at h2
      push_cast at h2
      rw [sub_neg_eq_add] at h2
      linarith⟩
    -- a point of the domain in the disk
    obtain ⟨z₁, h1, h2⟩ : ∃ z₁ ∈ V, z₁ ∈ points r.dom := by
      obtain ⟨t, -, ht⟩ := hreal (-Y) (by linarith)
      have h3 : Tendsto r.chart (𝓝[half] (realPt t)) (𝓝 (realPt (-Y))) := by
        rw [← ht]
        exact (h.emb.cont _ (realPt_mem t)).mono_left (nhdsWithin_mono _ subset_closure)
      have h4 : pt '' Metric.ball ((-Y : ℝ) : ℂ) R ∈ 𝓝 (realPt (-Y)) :=
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds
          ⟨_, Metric.mem_ball_self hR0, rfl⟩
      have : (𝓝[half] (realPt t)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (realPt_mem t)
      obtain ⟨q, hq1, hq2⟩ := ((h3.eventually h4).and self_mem_nhdsWithin).exists
      obtain ⟨z₁, h5, h6⟩ := hq1
      have h7 : r.chart q ∈ onSphere r.dom := by rw [← h.image]; exact ⟨q, hq2, rfl⟩
      obtain ⟨z₂, h8, h9⟩ := h7
      have h10 : z₂ = z₁ := OnePoint.coe_injective (h9.trans h6.symm)
      subst h10
      exact ⟨z₂, ⟨h5, (h.dom_sub h8).1⟩, h8⟩
    have hcon : IsPreconnected V := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hsub : V ⊆ points r.dom := by
      obtain ⟨z₂, h3, h4⟩ := h.chord.2.2.2.1
      rw [h4] at h2 ⊢
      rw [connectedComponentIn_eq h2]
      exact hcon.subset_connectedComponentIn h1 hYpos
    have h5 : z - (Y : ℂ) ∈ V := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        push_cast
        rw [sub_neg_eq_add, sub_add_cancel]
        exact hzR
      · show 0 < (z - (Y : ℂ)).im
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
        exact hz
    have h6 : pt (z - (Y : ℂ)) ∈ r.chart '' half := by
      rw [h.image]
      exact ⟨_, hsub h5, rfl⟩
    obtain ⟨q, hq, e⟩ := h6
    obtain ⟨p, hp, rfl⟩ := hback q hq
    refine ⟨p, hp, ?_⟩
    show translate (Y : ℂ) (r.chart (aff a b p)) = pt z
    rw [e]
    show pt (z - (Y : ℂ) + Y) = pt z
    rw [sub_add_cancel]
  · obtain ⟨t, -, ht⟩ := hreal (x - Y) (by linarith [neg_abs_le x])
    refine ⟨a⁻¹ * t + -(a⁻¹ * b), ?_⟩
    show translate (Y : ℂ) (r.chart (aff a b (realPt _))) = realPt x
    rw [aff_realPt, show a * (a⁻¹ * t + -(a⁻¹ * b)) + b = t by field_simp; ring, ht,
      N7_3Fin.translate_realPt, sub_add_cancel]

end IGBlueprint.Lib.N8_2Fin
