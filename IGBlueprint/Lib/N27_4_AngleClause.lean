import IGBlueprint.Lib.N27_4_ClearNull

/-! The angle clause of the cuts holds almost surely on the reference law (Node 27.4, H3d), and with
it the null sets of the local reference are avoided on the clear events (H4). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem ae_cutAngles {k δ_col : ℝ} {e : Side} {g : GatePair} (hg : g.ordered k e)
    {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve} {t_L t_R : ℚ}
    {E : Set HField} {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ} {uL_of uR_of : HField → ℝ}
    (hc : ClearInputs k e g p Ψ t_L t_R E f₀ a₀ uL_of uR_of) :
    ∀ᵐ h ∂refLaw k e g E, CutAngles k e g (f₀ h) (a₀ h) (refReceiver k e g h)
      (refIncoming k e g h) (Ψ (refVisible k e g p f₀ a₀ h)) :=
  (ae_refSample hg hc.geom hc.graph).mono fun _ hs => cutAngles_of_refSample hs (refTimes_pos hc).2

/-- **H4.** On every clear event the observed segment and field avoid the null sets of the local
reference. -/
theorem clearNull_of_inputs {k δ_col : ℝ} {e : Side} {g : GatePair} (hk : flowing k)
    (hg : g.ordered k e) {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve}
    {t_L t_R : ℚ} {E : Set HField} {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ}
    {uL_of uR_of : HField → ℝ} (hc : ClearInputs k e g p Ψ t_L t_R E f₀ a₀ uL_of uR_of) :
    ClearNull k e g p Ψ E f₀ a₀ :=
  clearNull_of_angles hk hg hc (ae_cutAngles hg hc)

end IGBlueprint.Lib.N27_4
