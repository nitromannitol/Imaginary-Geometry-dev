import IGBlueprint.Lib.N25_6PhysicalPhaseTransport
import IGBlueprint.Lib.N25_6LaterCutTurn
import IGBlueprint.Lib.N25_6SlitAngleInfinity

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- A surviving physical anchor identifies the absolute lift on the
whole transition domain. The bank limits are those of the normalized
reciprocal and derivative arguments at the two real anchor coordinates. -/
theorem later_cut_anchor_compare {e : PlaneRay} (he : e.generated)
    {s t : ℝ} (hst : s<t) {g : ℝ→ℝ}
    (hgap : ∀ u∈Icc s t,g u+e.U u∈Ioo 0 fullTurn)
    {A : Set ℂ} (hA : IsPreconnected A) (hAo : IsOpen A) (hAH : A⊆H)
    {F F' h : ℂ→ℂ} {z : ℂ} {α α' b δ δ' θ θ' : ℂ→ℝ}
    (hF : DifferentiableOn ℂ F H) (hF' : DifferentiableOn ℂ F' H)
    (hh : DifferentiableOn ℂ h A) (hhH : MapsTo h A H)
    (hComp : EqOn F (F'∘h) A)
    (hα : Lift H F α) (hα' : Lift H F' α') (hb : Lift A h b)
    (hαForm : EqOn α (fun w=>exteriorPhase e s (F w-z)-2*δ w+θ w) H)
    (hα'Form : EqOn α' (fun w=>exteriorPhase e t (F' w-z)-2*δ' w+θ' w) H)
    {L : Filter ℂ} [NeBot L] (hLA : A∈L)
    (hE : ∀ u∈Icc s t,∀ᶠ w in L,F w-z∈e.exterior u)
    (hJ : ∀ u∈Icc s t,Tendsto (fun w=>e.jCoord u (F w-z)) L (𝓝[D] (cis (g u))))
    (hδ : Tendsto δ L (𝓝 (g s)))
    (hδ' : Tendsto (δ'∘h) L (𝓝 (g t)))
    (hθ : Tendsto θ L (𝓝 (g s+Real.pi/2)))
    (hθ' : Tendsto (θ'∘h) L (𝓝 (g t+Real.pi/2)))
    (hb₀ : Tendsto b L (𝓝 0)) :
    EqOn α (fun w=>α' (h w)+b w) A := by
  have hB := physical_phase_transport he hst hgap hE hJ
  have hδdiff := hδ'.sub hδ
  have hθdiff := (hθ'.add hb₀).sub hθ
  have hEq : g t+Real.pi/2+0-(g s+Real.pi/2)=g t-g s := by ring
  rw [hEq] at hθdiff
  apply later_cut_lift_eq hA hAo hF hF' hAH hh hhH hComp hα hα' hb hLA
    (B₁:=fun w=>exteriorPhase e s (F w-z))
    (B₂:=fun w=>exteriorPhase e t (F w-z))
    (δ₁:=δ) (δ₂:=δ'∘h) (θ₁:=θ) (θ₂:=fun w=>θ' (h w)+b w)
  · exact hαForm.mono hAH
  · intro w hw
    dsimp only
    rw [hα'Form (hhH hw),hComp hw]
    simp only [Function.comp_apply]
    ring
  · exact hB
  · exact hδdiff
  · exact hθdiff

end IGBlueprint.Lib.N25_6
