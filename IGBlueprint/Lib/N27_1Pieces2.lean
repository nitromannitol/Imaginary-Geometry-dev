import IGBlueprint.Lib.N27_1Pieces

/-! Further definitions used by the pieces of node 27.1 (item 2). -/
set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace Items

section
section
variable {k s t x' x : ℝ} {e : Side} {b : PlaneRay} {γ : Ray} {c : Curve}
  {f : ℂ → ℂ} {a : ℂ → ℝ}
def wallLog (k : ℝ) (γ : Ray) :=
  Passage.logLine WallU γ (.flow k 0 0) 0 0
def Before (s : ℝ) (b : PlaneRay) (l : Passage) :=
  s ∈ l.I ∧ (∀ t ∈ l.I, Iic t ⊆ l.I) ∧
  liftedSecants l.I l.pos l.arg ∧
  (∀ t ∈ l.I, ∀ᶠ r in atBot, l.arg r t = (l.pos t - l.pos r).arg) ∧
  ContinuousOn l.pos l.I ∧ Tendsto (Complex.re ∘ l.pos) atBot atBot ∧
  l.pos s = b.tipLog s ∧ b.atTip s ∧ b.η s ≠ 0 ∧
  ∀ u ≤ s, Complex.exp (l.pos u) = b.η u
def Along (s x' : ℝ) (f : ℂ → ℂ) (l : Passage) (u : ℝ → ℂ) :=
  u s = 0 ∧ ContinuousOn u (l.I ∩ Ici s) ∧
  (∀ v ∈ l.I ∩ Ioi s, u v ∈ IGBlueprint.H) ∧
  Tendsto u (late l.I) (𝓝 (x':ℂ)) ∧
  (∀ᶠ v in late l.I, (l.project Complex.I).pos v ∈ IGBlueprint.H) ∧
  ∀ v ∈ l.I ∩ Ioi s, Complex.exp (l.pos v) = f (u v)
def OuterLog (b : PlaneRay) (s : ℝ) (ψ : ℂ → ℂ) :=
  LogExterior b s ψ ∧
  ContinuousOn ψ (insert (0:ℂ) rightHP) ∧ InjOn ψ (insert (0:ℂ) rightHP) ∧
  (∀ w : ℂ, 0 < w.re → deriv ψ w ≠ 0) ∧
  Lift rightHP ψ (alpha b s) ∧
  Tendsto (fun r : ℝ => (ψ r).re) atTop atTop ∧
  Tendsto (fun r : ℝ => deriv ψ r) atTop (𝓝 1) ∧
  Tendsto (fun r : ℝ => alpha b s r) atTop (𝓝 0)
def ends (x' : ℝ) := insert (0:ℂ) (insert (x':ℂ) IGBlueprint.H)
def DiskData (b : PlaneRay) (s : ℝ) (f : ℂ → ℂ) (a : ℂ → ℝ)
    (g : ℂ → ℂ) (δ θ : ℂ → ℝ) :=
  DifferentiableOn ℂ g IGBlueprint.H ∧ InjOn g IGBlueprint.H ∧
  MapsTo g IGBlueprint.H N21_3.puncDisc ∧ EqOn g (b.jCoord s ∘ f) IGBlueprint.H ∧
  (∀ z ∈ IGBlueprint.H, f z = localCoord (b.inv s) (g z)) ∧
  ContinuousOn δ IGBlueprint.H ∧ (∀ z ∈ IGBlueprint.H, ArgOf (δ z) (g z)) ∧
  Lift IGBlueprint.H g θ ∧ Tendsto δ (𝓝[IGBlueprint.H] (0:ℂ)) (𝓝 (-b.U s)) ∧
  Tendsto θ (𝓝[IGBlueprint.H] (0:ℂ)) (𝓝 (-b.U s + π/2)) ∧
  (∀ z ∈ IGBlueprint.H, a z = exteriorPhase b s (f z) - 2*δ z + θ z) ∧
  ∃ R : ℝ, ∃ G : ℂ → ℂ, 0 < R ∧ DifferentiableOn ℂ G (ball 0 R) ∧
    EqOn G g (ball 0 R ∩ IGBlueprint.H) ∧ G 0 = cis (-b.U s) ∧
    ∃ l : ℝ, 0 < l ∧ deriv G 0 = (l:ℂ) * Complex.I * G 0
variable {g : ℂ → ℂ} {δ θ : ℂ → ℝ} {q ψ : ℂ → ℂ}
def FarGerm (x' : ℝ) (g : ℂ → ℂ) (v : ℂ) :=
  (v ∈ N21_3.puncDisc) ∧ v ∉ g '' IGBlueprint.H ∧
  ∃ R : ℝ, ∃ G : ℂ → ℂ, 0 < R ∧ DifferentiableOn ℂ G (ball (x':ℂ) R) ∧
    EqOn G g (ball (x':ℂ) R ∩ IGBlueprint.H) ∧ G x' = v ∧ deriv G (x':ℂ) ≠ 0
def OpenLog (b : PlaneRay) (s x' : ℝ) (g : ℂ → ℂ) (v : ℂ)
    (δ : ℂ → ℝ) (q : ℂ → ℂ) :=
  (∃ O, IsOpen O ∧ ends x' ⊆ O ∧ DifferentiableOn ℂ q O) ∧
  InjOn q (ends x') ∧ (∀ z ∈ ends x', deriv q z ≠ 0) ∧
  q 0 = 0 ∧ MapsTo q (insert (x':ℂ) IGBlueprint.H) rightHP ∧
  (∀ z ∈ IGBlueprint.H, Complex.exp (-(b.U s:ℂ)*Complex.I - q z) = g z ∧
    (q z).im = -b.U s - δ z) ∧
  Complex.exp (-(b.U s:ℂ)*Complex.I - q x') = v
end

end
end Items
end IGBlueprint.Lib.N27_1.Q025
