import IGBlueprint.Lib.N59_1FinTst
import IGBlueprint.Lib.N59_1FinFlw

/-!
# Node 59.1: the step for two sides

`turnStep`: Step 3.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N59_1Fin

/-- **Step 3.** -/
theorem turnStep {k : ℝ} (hk : flowing k) : TurnStep k := by
  rintro C θ bd g r r' S S' A B hA hB t ht v hv a ha b hb h hop y hy ⟨h1, h2⟩
  have hy' : B.run v = realPt y := (arc_run h).2 ▸ hy
  have hopA : ∀ s ∈ Ioo a t, A.run s ∈ half := fun s hs => hop (by
    rw [arc_open hA.simple ha.1 ha.2 ht.2.le]; exact mem_image_of_mem _ hs)
  have hopB : (B.part b v).openTrace ⊆ half := h ▸ hop
  obtain ⟨fA, θA, tA, cA⟩ := hA.land t ht y hy .right (by show (0 : ℝ) < 1 * (y - r); linarith) a ha hop
  obtain ⟨fB, θB, tB, cB⟩ := hB.land v hv y hy' .left (by show (0 : ℝ) < -1 * (y - r'); linarith) b hb hopB
  have hcl : ∀ (X : Curve) (w : ℝ), IsClosed (X.run '' Icc 0 w) := fun X w =>
    (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
  have n1 : realPt y ∉ A.run '' Icc 0 a := by
    rintro ⟨s, hs, h1⟩
    have := hA.simple ⟨hs.1, hs.2.trans (ha.2.le.trans ht.2.le)⟩ ⟨ht.1.le, ht.2.le⟩ (h1.trans hy.symm)
    linarith [hs.2, ha.2]
  have n2 : realPt y ∉ B.run '' Icc 0 b := by
    rintro ⟨s, hs, h1⟩
    have := hB.simple ⟨hs.1, hs.2.trans (hb.2.le.trans hv.2.le)⟩ ⟨hv.1.le, hv.2.le⟩ (h1.trans hy'.symm)
    linarith [hs.2, hb.2]
  have e1 := far_of (N4_1.isCompact_trace S).isClosed (hy ▸ hA.off t ht)
  have e2 := far_of (N4_1.isCompact_trace S').isClosed (hy' ▸ hB.off v hv)
  have e3 := far_of (hcl A a) n1
  have e4 := far_of (hcl B b) n2
  have e5 : ∀ᶠ z : ℂ in 𝓝 (y : ℂ), r < z.re ∧ z.re < r' :=
    ((Complex.continuous_re.tendsto (y : ℂ)).eventually (lt_mem_nhds h1)).and
      ((Complex.continuous_re.tendsto (y : ℂ)).eventually (gt_mem_nhds h2))
  obtain ⟨ρ, hρ, hb'⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and (e3.and (e4.and e5))))
  refine no_common hk hA.simple hB.simple ht hv ha hb h hopA hy hρ (fun z hz => ?_) (fun w hw => ?_) tA cA tB cB
  · obtain ⟨h1, h2, h3, h4, -⟩ := hb' z hz
    exact ⟨⟨h1, h3⟩, h2, h4⟩
  · obtain ⟨-, -, -, -, h5⟩ := hb' w hw
    exact h5

end IGBlueprint.Lib.N59_1Fin
