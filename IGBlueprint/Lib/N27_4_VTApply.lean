import IGBlueprint.Lib.N27_4_AngleClause
import IGBlueprint.Lib.N27_4_ClearValid
import IGBlueprint.Lib.N27_4_VTEncode
import IGBlueprint.Lib.N27_4_VTRealize

/-! The caps are valid almost surely on the clear events (Node 27.4, card 142). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- The visible curves of a reference sample are finite before their ends. -/
theorem run_ne_pole_of_start {c : Curve} {x : ℝ} (h1 : c.start = realPt x)
    (h2 : MapsTo c.run (Ioc 0 1) half) : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole := by
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · have h3 : c.run 0 = realPt x := h1
    rw [← h, h3]
    exact OnePoint.coe_ne_infty _
  · obtain ⟨z, -, hz⟩ := h2 ⟨h, ht.2.le⟩
    rw [← hz]
    exact OnePoint.coe_ne_infty _

theorem clearValid_of_angles {k δ_col : ℝ} {e : Side} {g : GatePair} (hk : flowing k)
    (hg : g.ordered k e) {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve}
    {t_L t_R : ℚ} {E : Set HField} {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ}
    {uL_of uR_of : HField → ℝ} (hc : ClearInputs k e g p Ψ t_L t_R E f₀ a₀ uL_of uR_of)
    (hang : ∀ᵐ h ∂refLaw k e g E, CutAngles k e g (f₀ h) (a₀ h)
      (refReceiver k e g h) (refIncoming k e g h) (Ψ (refVisible k e g p f₀ a₀ h))) :
    ClearValid k e g p Ψ E f₀ a₀ := by
  obtain ⟨hsx, hsy⟩ := refTimes_pos hc
  haveI : Nonempty ↥(halfDisk 3) := ⟨⟨I, by
    refine ⟨?_, ?_⟩
    · change 0 < (I : ℂ).im
      simp
    · rw [mem_ball_zero_iff, Complex.norm_I]
      norm_num⟩⟩
  haveI : Nonempty VTTime := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  let q : ℕ → ↥(halfDisk 3) := TopologicalSpace.denseSeq ↥(halfDisk 3)
  let r : ℕ → VTTime := TopologicalSpace.denseSeq VTTime
  have hq : DenseRange q := TopologicalSpace.denseRange_denseSeq _
  have hr : DenseRange r := TopologicalSpace.denseRange_denseSeq _
  refine clearValid_of_tests hk hg hc hang (VT := vtEvent q r e Ψ)
    (fun j => measurableSet_vtEvent q r hq hr e hc.hΨ j) ?_ ?_
  · intro j h hE hG hcl hreads
    obtain ⟨-, -, -, τx, hvx⟩ := (hG.sample hE).read_x hsx
    obtain ⟨-, -, -, τy, hvy⟩ := (hG.sample hE).read_y hsy
    exact vt_encode hcl.1 hvx.cont hvy.cont hreads q r
  · intro j
    filter_upwards [ae_refSample hg hc.geom hc.graph] with h hs hcl hVT
    obtain ⟨hx1, hx2, hx3, τx, hvx⟩ := hs.read_x hsx
    obtain ⟨hy1, hy2, hy3, τy, hvy⟩ := hs.read_y hsy
    obtain ⟨d, hd, hag⟩ := vt_decode q r hq hr hcl.1 hvx.cont hvy.cont hVT
    exact vt_realize hcl.1 hvx.cont hvy.cont hx1 hy1 (run_ne_pole_of_start hx2 hx3)
      (run_ne_pole_of_start hy2 hy3) (im_run_zero_of_start hy2) hvx.mem hvy.mem hd hag

/-- **H5.** The caps are valid almost surely on the clear events. -/
theorem clearValid_of_inputs {k δ_col : ℝ} {e : Side} {g : GatePair} (hk : flowing k)
    (hg : g.ordered k e) {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve}
    {t_L t_R : ℚ} {E : Set HField} {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ}
    {uL_of uR_of : HField → ℝ} (hc : ClearInputs k e g p Ψ t_L t_R E f₀ a₀ uL_of uR_of) :
    ClearValid k e g p Ψ E f₀ a₀ :=
  clearValid_of_angles hk hg hc (ae_cutAngles hg hc)

end IGBlueprint.Lib.N27_4
