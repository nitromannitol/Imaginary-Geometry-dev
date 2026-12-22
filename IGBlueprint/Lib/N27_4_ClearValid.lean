import IGBlueprint.Lib.N27_4_ClearNull

/-! Validity of the caps on the clear events, from measurable tests of the visible field
(Node 27.4). Validity itself is not known to be measurable, so only the tests go through the fibers. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- The tests `VT` are necessary on a good clear sample with the properties `CapReads`, and almost surely sufficient
on the clear event. Then the caps are valid on the clear events. -/
theorem clearValid_of_tests {k δ_col : ℝ} {e : Side} {g : GatePair} (hk : flowing k)
    (hg : g.ordered k e) {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve}
    {t_L t_R : ℚ} {E : Set HField} {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ}
    {uL_of uR_of : HField → ℝ} (hc : ClearInputs k e g p Ψ t_L t_R E f₀ a₀ uL_of uR_of)
    (hang : ∀ᵐ h ∂refLaw k e g E, CutAngles k e g (f₀ h) (a₀ h)
      (refReceiver k e g h) (refIncoming k e g h) (Ψ (refVisible k e g p f₀ a₀ h)))
    {VT : LocalRecSpec p → Set (Fld p.obsWin)} (hVT : ∀ j, MeasurableSet (VT j))
    (hnec : ∀ j, ∀ h ∈ E, FiberGood k e g p Ψ (refTimeX e t_L t_R) (refTimeY e t_L t_R) E f₀ a₀ h →
      h ∈ clearEvent k e g p Ψ f₀ a₀ j →
      CapReads k e Ψ j (refVisible k e g p f₀ a₀ h) →
      refVisible k e g p f₀ a₀ h ∈ VT j)
    (hsuf : ∀ j, ∀ᵐ h ∂refLaw k e g E, h ∈ clearEvent k e g p Ψ f₀ a₀ j →
      refVisible k e g p f₀ a₀ h ∈ VT j →
      (localRec_Robs Ψ j (refVisible k e g p f₀ a₀ h)).valid e
        (boundaryPassage k g.α (Ψ (refVisible k e g p f₀ a₀ h)).1)
        (boundaryPassage k g.β (Ψ (refVisible k e g p f₀ a₀ h)).2)) :
    ClearValid k e g p Ψ E f₀ a₀ := by
  intro j
  obtain ⟨hsx, hsy⟩ := refTimes_pos hc
  have hN := nullMeasurableSet_clear_inter hg hc j (hVT j).compl
  have hmain := ae_notMem_of_cuts hk hg.2.2 e hN (ae_fiberGood hk hg hc hang)
    (ok := CutOk k e g j (refTimeY e t_L t_R) f₀)
    (fun c pk hsp h hh hG hheld => exists_cutOk hsy hsp hh.1 hG hh.2.1.2.2 hheld)
    (fun c pk hsp r hr h₀ hh₀ hG₀ hheld₀ hok => by
      obtain ⟨Bad, h1, h2⟩ := fiber_bad (S := ∅) hk hg hsx hsy MeasurableSet.empty measure_empty hsp
        hr hh₀.1 hG₀ hheld₀ hok
      exact ⟨Bad, h1, fun h hh hG hheld hpast =>
        (h2 h hh.1 hh.2.1 hG hheld hpast).resolve_right fun hx =>
          hh.2.2 (hnec j h hh.1 hG hh.2.1 hx.2)⟩)
  have hmain' : ∀ᵐ h ∂refLaw k e g E, h ∉ {h | h ∈ E ∧ h ∈ clearEvent k e g p Ψ f₀ a₀ j ∧
      refVisible k e g p f₀ a₀ h ∈ (VT j)ᶜ} := ae_restrict_of_ae hmain
  filter_upwards [hmain', ae_restrict_mem hc.hE, hsuf j] with h h1 hE h2 hcl
  exact h2 hcl (by_contra fun h3 => h1 ⟨hE, hcl, h3⟩)

end IGBlueprint.Lib.N27_4
