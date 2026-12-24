import IGBlueprint.Lib.N79_1FotCmp
import IGBlueprint.Lib.N79_1FotTxt
import IGBlueprint.Lib.N23_1SphericalFiber

/-!
# Node 79.1, second line: the contacts are null, deterministic part

`thin_of_fit`: let the contacts of the two lines be unseen (52.1) and let the own contacts of each line be null (23.1). Then after each time `s` the driver of the second line
comes back to a null set of the circle. A point to which it comes back is on the stub, or it is the tip at the time `s`, or it is an own contact of the second line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fot

open IGBlueprint IGBlueprint.Lib

variable {e₁ e₂ : PlaneRay} {a : ℝ} {W : Angle} {R : ℝ≥0 → ℝ}

/-- The contacts with the stub. -/
theorem stub_part (F : Fit e₁ e₂ a W R) (n1 : N28_4Fin.Nice e₁) (n2 : N28_4Fin.Nice e₂) (hU : Unseen e₁ e₂) (o1 : Own e₁ 1) (s : ℝ≥0) :
    volume {θ : ℝ | cmp e₁ a W s (cpt θ) ∈ pt '' e₁.trace 1 ∩ pt '' range e₂.η} = 0 := by
  have hC := (N23_1.prefix_continuum F.g1 1 (F.ne1 1)).1
  have h1 : ∀ n : ℕ, volume {θ : ℝ | cmp e₁ a W s (cpt θ) ∈ pt '' e₁.trace 1 ∩ pt '' (e₂.η '' Icc (-(n : ℝ)) n)} = 0 := fun n => by
    refine N31_1Fin.null_periodic (P := fun x => cmp e₁ a W s x ∈ pt '' e₁.trace 1 ∩ pt '' (e₂.η '' Icc (-(n : ℝ)) n))
      (N23_1.volume_null_nested F.ext1 (F.ext_s s) (F.sub1 s)
        (hC.inter_right ((isCompact_Icc.image (N24_5.continuous_η_of_generated F.g2)).image OnePoint.continuous_coe).isClosed)
        (fun x hx h => connectedComponentIn_subset _ _ h hx.1) (q := pt 0)
        (fun h => connectedComponentIn_subset _ _ h (mem_image_of_mem pt (mem_insert _ _)))
        (measure_mono_null (fun θ hθ => ?_) (measure_union_null (stub_null n1 n2 F.g1 hU 1) (o1 _ _ F.ext1 subset_rfl))))
    obtain ⟨-, h3, h4⟩ := hθ
    by_cases h5 : e₁.inv 1 (cpt θ) ∈ pt '' (e₁.η '' Ici 1)
    · obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := h5
      exact .inr ⟨h3, u, hu, he.symm⟩
    · exact .inl ⟨image_mono (image_subset_range _ _) h4, h5⟩
  refine measure_mono_null (fun θ hθ => ?_) (measure_iUnion_null h1)
  obtain ⟨h3, _, ⟨u, rfl⟩, he⟩ := hθ
  obtain ⟨n, hn⟩ := exists_nat_ge |u|
  exact mem_iUnion.2 ⟨n, h3, _, ⟨u, abs_le.1 hn, rfl⟩, he⟩

/-- **The contacts are null.** -/
theorem thin_of_fit (F : Fit e₁ e₂ a W R) (n1 : N28_4Fin.Nice e₁) (n2 : N28_4Fin.Nice e₂) (hU : Unseen e₁ e₂) (o1 : Own e₁ 1) (o2 : ∀ q : ℚ, Own e₂ q) (s : ℝ≥0) :
    N79_1Foa.Thin W s := by
  have h2 : ∀ q : ℚ, volume {θ : ℝ | (0 < s ∧ (q : ℝ) ≤ R s) ∧ cmp e₁ a W s (cpt θ) ∈ pt '' e₂.trace q ∧ ∃ u, (q : ℝ) ≤ u ∧ cmp e₁ a W s (cpt θ) = pt (e₂.η u)} = 0 := fun q => by
    by_cases hq : 0 < s ∧ (q : ℝ) ≤ R s
    · exact measure_mono_null (fun θ hθ => hθ.2) (o2 q _ _ (F.ext_s s) (F.sub2 hq.1 hq.2))
    · exact measure_mono_null (fun θ hθ => (hq hθ.1).elim) measure_empty
  have h3 : volume {θ : ℝ | 0 < s ∧ cmp e₁ a W s (cpt θ) = pt (e₂.η (R s))} = 0 := by
    by_cases hs : 0 < s
    · refine measure_mono_null (fun θ hθ => hθ.2) (N31_1Fin.null_periodic (P := fun x => cmp e₁ a W s x = pt (e₂.η (R s)))
        (N23_1.volume_spherical_boundary_fiber (F.ext_s s) ?_ (F.zero_not s) fun h => F.ne2 _ (OnePoint.coe_injective h)))
      rintro ⟨_, ⟨z, hz, rfl⟩, he⟩
      exact F.before hs le_rfl hz he
    · exact measure_mono_null (fun θ hθ => (hs hθ.1).elim) measure_empty
  refine measure_mono_null (fun θ hθ => ?_) (measure_union_null (measure_union_null (stub_part F n1 n2 hU o1 s) (measure_iUnion_null h2)) h3)
  obtain ⟨-, r, hr, he⟩ := hθ
  -- the point is the tip at the time `s + r`
  have h4 : radialTip W (s + r) = radialInv W s (cis θ) := by
    rw [RadSew.radialTip_add F.cont (F.gen s).1 (N79_1Foe2.shift_cont F.cont (fun t => (F.gen t).1) s r)]
    exact congrArg _ he
  have hsr : s < s + r := lt_add_of_pos_right s hr
  have h0 : 0 < s + r := zero_le.trans_lt hsr
  have h5 : cmp e₁ a W s (cpt θ) = pt (e₂.η (R (s + r))) := by
    show e₁.inv 1 (pt (cis a * radialInv W s (cis θ))) = _
    rw [← h4]; exact F.read h0
  have h6 := F.tip_mem (s + r)
  rw [N79_1Foe2.clD, mem_closedBall_zero_iff] at h6
  rcases h6.lt_or_eq with h7 | h7
  · -- an own contact
    have h8 : cis θ ∉ D := fun h => by have := mem_ball_zero_iff.1 h; rw [ncis] at this; exact lt_irrefl _ this
    rcases N20_0.radialInv_boundary_mem_trace_or_circle F.cont (F.gen s) (RadSew.mem_closure_D_cis θ) h8 with h | ⟨u, hu, h⟩
    · exact (h (h4 ▸ mem_ball_zero_iff.2 h7)).elim
    · rw [← h4] at h
      have hu0 : 0 < u := pos_iff_ne_zero.2 fun h9 => by rw [h, h9, F.zero] at h7; exact lt_irrefl _ h7
      have hs : 0 < s := hu0.trans_le hu.2
      have h9 : pt (e₂.η (R (s + r))) = pt (e₂.η (R u)) := by rw [← F.read h0, ← F.read hu0, h]
      rcases hu.2.eq_or_lt with h10 | h10
      · subst h10; exact .inr ⟨hs, h5.trans h9⟩
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (F.Rm hu0 hs h10)
        refine .inl (.inr (mem_iUnion.2 ⟨q, ⟨hs, hq2.le⟩, ?_, _, hq2.le.trans (F.Rm hs h0 hsr).le, h5⟩))
        rw [h5, h9]; exact mem_image_of_mem pt (mem_insert_of_mem _ ⟨_, hq1.le, rfl⟩)
  · refine .inl (.inl ⟨?_, h5 ▸ mem_image_of_mem pt (mem_range_self _)⟩)
    rw [h5, ← F.read h0]; exact F.circle h7

end IGBlueprint.Lib.N79_1Fot
