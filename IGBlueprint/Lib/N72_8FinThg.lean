import IGBlueprint.Lib.N72_8FinThgRd
import IGBlueprint.Lib.N72_8FinTsrDefs
import IGBlueprint.Lib.N72_8FinTtlSam

/-!
# Node 72.8, `HgtStep`: the height at a real landing

**`hgtStep`**: the field of the sample has the height of its word at the landing (`Reads`), and in the chart of the ride it has the height of the cover (`Thg.land_read`), moved by the
angle of the side. A field has one height at a point, so the two are equal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Tsn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_3Fin.Rd (HB hb HB_pts)

/-- **Part 1 of `SeenReal`: the height at the landing.** -/
theorem hgtStep : HgtStep := by
  intro p hp s
  have hK := N72_6Fin.Gen.K_pos hp.1
  obtain ⟨E, hE, hN⟩ := Ttl.exists_nice (N72_4Fin.flow hp)
  refine ⟨E, hE, ?_⟩
  filter_upwards [N72_4Fin.zero_ae ((N35_2Fin.diskK_spec p.K (-p.b) p.C hK).2 _ (N72_2Fin.marked_ordered hp.1)).1.2] with x hx W hW hWi w Y h hw A t Φ a a₀ x₀ ρ ε κ Q hmk
  have nc := hN w Y h hw
  have hx₀ : x₀ ∈ Ioo (x₀ - ρ) (x₀ + ρ) := ⟨by linarith [Q.rad], by linarith [Q.rad]⟩
  obtain ⟨r0, r1, r2⟩ := Q.real x₀ hx₀
  have hΦ : Φ x₀ = ((Φ x₀).re : ℂ) := Complex.ext (by simp) (by simp [r0])
  have hx0 : x₀ ≠ 0 := fun e => by have := Q.root; have := Q.rad; rw [e, abs_zero] at *; linarith
  -- a smaller half disc without the point `0`
  have hin : (x₀ : ℂ) ∈ {z : ℂ | 0 ≤ z.im} ∩ ball (x₀ : ℂ) ρ := ⟨by simp, mem_ball_self Q.rad⟩
  have hne : Φ x₀ ≠ 0 := fun e => hmk (Or.inl (by rw [e]; rfl))
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ball (x₀ : ℂ) δ ∩ ({z : ℂ | 0 ≤ z.im} ∩ ball (x₀ : ℂ) ρ) ⊆ {z | Φ z ≠ 0} :=
    Metric.mem_nhdsWithin_iff.1 ((Q.cont _ hin).eventually_ne hne)
  set ρ' := min δ ρ with hρ'
  have l1 : ρ' ≤ ρ := min_le_right _ _
  have hb' : ball (x₀ : ℂ) ρ' ⊆ ball (x₀ : ℂ) ρ := ball_subset_ball l1
  have hs1 := inter_subset_inter_right {z : ℂ | 0 ≤ z.im} hb'
  have hs2 := inter_subset_inter_right H hb'
  have Qi : InjOn Φ (H ∩ ball (x₀ : ℂ) ρ) := Q.inj.mono
    (show H ∩ ball (x₀ : ℂ) ρ ⊆ {z : ℂ | 0 ≤ z.im} ∩ ball (x₀ : ℂ) ρ from fun z hz => ⟨le_of_lt (show 0 < z.im from hz.1), hz.2⟩)
  have C : Thg.Chart Φ a x₀ ρ' := ⟨lt_min hδ Q.rad, Q.cont.mono hs1, fun z hz => hδ' ⟨ball_subset_ball (min_le_left _ _) hz.2, hs1 hz⟩, Q.diff.mono hs2,
    Qi.mono hs2, fun z hz => hW (Q.maps (hs2 hz)), fun r hr => (Q.real r (by
      have h1 := abs_lt.1 (N59_2Fin.ofReal_mem_ball.1 (hb' hr))
      constructor <;> linarith [h1.1, h1.2])).1,
    ⟨Q.lift.1.mono hs2, fun z hz => Q.lift.2 z (hs2 hz)⟩⟩
  obtain ⟨g1, e, he, heρ, g2⟩ := Thg.land_read hp.1 hx hW hWi C (Q.maps.mono_left hs2) hΦ hmk r1
  refine ⟨g1, ?_⟩
  -- the field of the sample on this half disc
  obtain ⟨i, hi⟩ : ∃ i : Side, x₀ ∈ i.ray := by
    rcases lt_or_gt_of_ne hx0 with h0 | h0
    · exact ⟨.left, show 0 < Side.left.sign * x₀ by simp only [Side.sign]; linarith⟩
    · exact ⟨.right, show 0 < Side.right.sign * x₀ by simp only [Side.sign]; linarith⟩
  obtain ⟨c, hc, hO⟩ := Ttl.open_reading nc.ready.1 hi r2
  have q1 := nc.reads _ _ _ hO
  rw [← N62_8Fin.height_at nc.ready.1 _ hi r2] at q1
  have hs3 : hb x₀ e ⊆ H ∩ ball (x₀ : ℂ) ρ := fun z hz => ⟨hz.2, ball_subset_ball (heρ.trans l1) hz.1⟩
  have pp : points (win (H ∩ ball (x₀ : ℂ) ρ)) = H ∩ ball (x₀ : ℂ) ρ := (N59_2Fin.isOpen_uh.inter isOpen_ball).interior_eq
  have w1 : HB x₀ e ≤ win (H ∩ ball (x₀ : ℂ) ρ) := by show points _ ⊆ points _; rw [HB_pts, pp]; exact hs3
  have w2 : win (H ∩ ball (x₀ : ℂ) ρ) ≤ hWin := by show points _ ⊆ H; rw [pp]; exact inter_subset_left
  have ac : ContinuousOn (fun z => -chi (dual p.K) * a z) (H ∩ ball (x₀ : ℂ) ρ) := continuousOn_const.mul Q.lift.1
  have f1 : restrictField (HB x₀ e) h = shift (pullAdd (HB x₀ e) Φ (fun z => -chi (dual p.K) * a z) (Goi.plane p x W)) (s.θ * chi (dual p.K)) := by
    have h2 := congrArg (restrictField (HB x₀ e)) Q.fld
    rw [N21_2.restrictField_trans w1 w2] at h2
    rw [h2, ← N21_2.pullAdd_shift_window (by rw [HB_pts]; exact Q.diff.mono hs3) (by rw [HB_pts]; exact Qi.mono hs3) (by rw [HB_pts]; exact Q.maps.mono_left hs3) (by rw [HB_pts]; exact ac.mono hs3)]
    exact N21_2.restrictField_pullAdd w1 (by rw [pp]; exact Q.diff) (by rw [pp]; exact Qi) (by rw [pp]; exact Q.maps) (by rw [pp]; exact ac) _
  have q2 := N62_8Fin.bv_shift (c := s.θ * chi (dual p.K)) g2
  rw [← f1] at q2
  set I : Set ℝ := Ioo (x₀ - min c e) (x₀ + min c e) with hI
  have m1 := min_le_left c e
  have m2 := min_le_right c e
  have m3 : 0 < min c e := lt_min hc he
  have q3 := N62_8Fin.bv_restrict (w1.trans w2) (HB_pts x₀ e) q1 (I := I) (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have q4 : boundaryValue (restrictField (HB x₀ e) h) I _ := fun K hK hKH hKI => q2 K hK hKH (hKI.trans fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have := N59_2Fin.boundaryValue_unique isOpen_Ioo ⟨x₀, by constructor <;> linarith⟩ q3 q4
  rw [this]; ring

end IGBlueprint.Lib.N72_8Fin.Tsn
