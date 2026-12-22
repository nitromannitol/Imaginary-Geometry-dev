import IGBlueprint.Lib.N27_4ClearEvent
import IGBlueprint.Lib.N27_4_CutLaunch
import IGBlueprint.Lib.N27_4TwoSlitCutActive
import IGBlueprint.Lib.N62_4StageGraph

/-!
# Node 27.4: the data of one corridor under the reference law

`RefGeom` is the geometry of the two stopped reference curves and of the chart `f₀`; `RefGraph`
identifies the visible passages `Ψ` with the two reference curves. `ClearInputs` bundles what the
null test, validity and coverage of the clear caps may use, and `ClearSupply` states those facts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar)

/-- Geometry of the two stopped reference curves and of the corridor chart. -/
def RefGeom (k : ℝ) (e : Side) (g : GatePair) (t_L t_R : ℚ) (E : Set HField)
    (f₀ : HField → ℂ → ℂ) (a₀ : HField → ℂ → ℝ) (uL_of uR_of : HField → ℝ) : Prop :=
  ∀ᵐ h ∂((refWordL k (e.sign * g.height k)).field k).restrict E,
  let d := e.sign * g.height k
  let S_L := N62_4.uniformStageGraph ((k, refWordL k d), h)
  let S_R := N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
  let s_L := (t_L : ℝ).toNNReal
  let s_R := (t_R : ℝ).toNNReal
  let B := InteractingSLE.fillH (Restart.prefixSet S_L.η s_L S_R.η s_R)
  let x_min := e.select g.y g.x
  let x_max := e.select g.x g.y
  ActiveCapSep S_L S_R t_L t_R ∧
  InteractingSLE.IsHPHull B ∧ uL_of h < uR_of h ∧
  (∀ w ∈ H, ConformalImage.mapOut B (f₀ h w) =
    (((uR_of h - uL_of h) / (x_max - x_min) : ℝ) : ℂ) * w +
      ((uL_of h - ((uR_of h - uL_of h) / (x_max - x_min)) * x_min : ℝ) : ℂ)) ∧
  DifferentiableOn ℂ (f₀ h) H ∧ BijOn (f₀ h) H (H \ B) ∧
  Lift H (f₀ h) (a₀ h) ∧
  (∀ w ∈ H, a₀ h w = -(InteractingSLE.Restart.canonDerivLog B (f₀ h w)).im) ∧
  S_L.generated ∧ Continuous S_L.W ∧ S_L.W 0 = 0 ∧ S_L.life = ⊤ ∧
  S_L.path.Simple ∧ halfChord S_L.path ∧ MapsTo S_L.path.run (Ioo 0 1) half ∧
  S_R.generated ∧ Continuous S_R.W ∧ S_R.W 0 = 0 ∧ S_R.life = ⊤ ∧
  S_R.path.Simple ∧ halfChord S_R.path ∧ MapsTo S_R.path.run (Ioo 0 1) half ∧
  Pasted S_L.path S_R.path .right ∧ Pasted S_R.path S_L.path .left

/-- The visible passages are the two reference curves read in the corridor. -/
def RefGraph {δ_col : ℝ} (k : ℝ) (e : Side) (g : GatePair) (p : CorridorNestSpec g δ_col)
    (Ψ : Fld p.obsWin → Curve × Curve) (t_L t_R : ℚ) (E : Set HField)
    (f₀ : HField → ℂ → ℂ) (a₀ : HField → ℂ → ℝ) : Prop :=
  ∀ᵐ h ∂((refWordL k (e.sign * g.height k)).field k).restrict E,
  let d := e.sign * g.height k
  let c_shift := e.select (-g.β * chi k) (-d - g.β * chi k)
  let S_L := N62_4.uniformStageGraph ((k, refWordL k d), h)
  let S_R := N62_4.uniformStageGraph ((k, refWordR k d), shift h (-d))
  let T_p := coordField p.obsWin (f₀ h) (a₀ h) (chi k) (shift h c_shift)
  ∃ f_ext : ℂ → ℂ, ContinuousOn f_ext Hbar ∧ EqOn f_ext (f₀ h) H ∧
    let s_L := (t_L : ℝ).toNNReal
    let s_R := (t_R : ℝ).toNNReal
    let S_x := e.select S_R S_L
    let S_y := e.select S_L S_R
    let s_x := e.select s_R s_L
    let s_y := e.select s_L s_R
    let w_x := e.select (refWordR k d) (refWordL k d)
    let w_y := e.select (refWordL k d) (refWordR k d)
    let Bx := postCutLaunch w_x S_x s_x (f₀ h) f_ext (a₀ h) g.x
    let By := postCutLaunch w_y S_y s_y (f₀ h) f_ext (a₀ h) g.y
    f_ext (g.x : ℂ) = S_x.η s_x ∧ f_ext (g.y : ℂ) = S_y.η s_y ∧
    Bx.valid p.nx.toNest ∧ By.valid p.ny.toNest ∧
    (Ψ T_p).1 = (Bx.segment p.nx.toNest (S_x.liftedFuture s_x)).map (translate g.x) ∧
    (Ψ T_p).2 = (By.segment p.ny.toNest (S_y.liftedFuture s_y)).map (translate g.y)

structure ClearInputs {δ_col : ℝ} (k : ℝ) (e : Side) (g : GatePair) (p : CorridorNestSpec g δ_col)
    (Ψ : Fld p.obsWin → Curve × Curve) (t_L t_R : ℚ) (E : Set HField)
    (f₀ : HField → ℂ → ℂ) (a₀ : HField → ℂ → ℝ) (uL_of uR_of : HField → ℝ) : Prop where
  htL : 0 < (t_L : ℝ)
  htR : 0 < (t_R : ℝ)
  hE : MeasurableSet E
  hΨ : Measurable Ψ
  hT : AEMeasurable (refVisible k e g p f₀ a₀) (refLaw k e g E)
  hf₀ : ∀ z ∈ H, Measurable fun h => E.indicator (fun h' => f₀ h' z) h
  geom : RefGeom k e g t_L t_R E f₀ a₀ uL_of uR_of
  graph : RefGraph k e g p Ψ t_L t_R E f₀ a₀

/-- Pieces 3 and 5 for every corridor of the gate pair. -/
def ClearSupply (k : ℝ) (e : Side) (g : GatePair) : Prop :=
  ∀ {δ_col : ℝ} (p : CorridorNestSpec g δ_col) (Ψ : Fld p.obsWin → Curve × Curve) (t_L t_R : ℚ)
    (E : Set HField) (f₀ : HField → ℂ → ℂ) (a₀ : HField → ℂ → ℝ) (uL_of uR_of : HField → ℝ),
    ClearInputs k e g p Ψ t_L t_R E f₀ a₀ uL_of uR_of →
      ClearNull k e g p Ψ E f₀ a₀ ∧ ClearValid k e g p Ψ E f₀ a₀ ∧ ClearCover k e g p Ψ E f₀ a₀

end IGBlueprint.Lib.N27_4
