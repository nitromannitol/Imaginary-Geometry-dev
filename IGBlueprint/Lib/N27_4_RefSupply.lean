import IGBlueprint.Lib.N27_4RefData

/-!
# Node 27.4: what the reference mixture has to provide

`RefSupply` collects, for every corridor, the graph and geometry data of the reference fields, the
domination of the visible gate field, the reading of the visible gate lines and the absence of
returns of the reference curves to the given closed sets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-- `Ψ` reads the two gate lines, up to their exits from the inner mushrooms, off the visible
field. -/
def GateGraph {δ_col : ℝ} (k : ℝ) (g : GatePair) (p : CorridorNestSpec g δ_col)
    (Ψ : Fld p.obsWin → Curve × Curve) : Prop :=
  ∀ᵐ h ∂g.steps.law,
    (Ψ (restrictField p.obsWin h)).1 =
      (((g.steps.line k g.x g.α h).map (translate (-g.x))).through
        p.nx.toNest.inner.edge.trace).map (translate g.x) ∧
    (Ψ (restrictField p.obsWin h)).2 =
      (((g.steps.line k g.y g.β h).map (translate (-g.y))).through
        p.ny.toNest.inner.edge.trace).map (translate g.y)

/-- No contact of the two reference curves outside their filled prefixes is a return of one of
them to the image of one of the sets `K n`. -/
def NoReturn (k : ℝ) (e : Side) (g : GatePair) (t_L t_R : ℚ) (E : Set HField)
    (f₀ : HField → ℂ → ℂ) (K : ℕ → Set ℂ) : Prop :=
  ∀ᵐ h ∂refLaw k e g E, ∀ n, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
    (refReceiver k e g h).path.run u = (refIncoming k e g h).path.run v →
    value ((refReceiver k e g h).path.run u) ∉ InteractingSLE.fillH (InteractingSLE.Restart.prefixSet
      (N62_4.uniformStageGraph ((k, refWordL k (e.sign * g.height k)), h)).η (t_L : ℝ).toNNReal
      (N62_4.uniformStageGraph ((k, refWordR k (e.sign * g.height k)),
        shift h (-(e.sign * g.height k)))).η (t_R : ℝ).toNNReal) →
      ¬ (boundaryPassage k g.α (refReceiver k e g h).path).returning u (f₀ h '' (K n ∩ H)) ∧
      ¬ (boundaryPassage k g.β (refIncoming k e g h).path).returning v (f₀ h '' (K n ∩ H))

/-- The reference data of every sufficiently thin corridor. -/
def RefSupply (k : ℝ) (e : Side) (g : GatePair) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ p : CorridorNestSpec g δ,
    ∃ (Ψ : Fld p.obsWin → Curve × Curve) (t_L t_R : ℚ) (E : Set HField)
      (f₀ : HField → ℂ → ℂ) (a₀ : HField → ℂ → ℝ) (uL_of uR_of : HField → ℝ),
      ClearInputs k e g p Ψ t_L t_R E f₀ a₀ uL_of uR_of ∧
      g.steps.law.map (restrictField p.obsWin) ≪
        (refLaw k e g E).map (refVisible k e g p f₀ a₀) ∧
      GateGraph k g p Ψ ∧
      ∀ K : ℕ → Set ℂ, (∀ n, IsClosed (K n)) → NoReturn k e g t_L t_R E f₀ K

end IGBlueprint.Lib.N27_4
