import IGBlueprint.Lib.N78_MvaDef

/-!
# Node 78.1, `MergeTieStep`: the parts

`Y` is the boundary line `X`, stopped a little after the point `p` where it merges with the seed line `L`: `Y.run u = L.run t = p`. The geometry of the
merge is read on the set `Y ∪ L` alone (`Merge`), and the values pass to larger sets by `Follows`.

* `OnceStep`: the merge point is no double point of the seed line (almost surely; needed for `8/3 < q`, where the seed line touches itself);
* `TipStep`: the chart of the complement of the stopped line `Y` with both sides of its last piece, and the values `-λ`, `λ` there;
* `CornerStep` (deterministic): the cusp at `p`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvm

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva

/-- `g'` on `H \ T` and `g` on `H \ S` have the same values at the points of `S` and of the wall: in each univalent map into `H \ T`, onto a component or not. -/
def Same (S T : Set ℂ) (g g' : ℂ → ℝ) : Prop :=
  ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ H → InjOn φ H → MapsTo φ H (H \ T) → ∀ s t : ℝ, ContinuousOn φ (H ∪ bar s t) →
    (∀ x ∈ Ioo s t, φ (x : ℂ) ∈ S ∨ (φ (x : ℂ)).im = 0) → ∀ x ∈ Ioo s t, Tendsto (fun u => g' (φ u) - g (φ u)) (𝓝[H] (x : ℂ)) (𝓝 0)

/-- The chart `ψ`, `b` of the complement of the line `Y` which sees both sides of `Y` from the time `σ` on: `yl τ` is on the left side, `yr τ` on the right
one, and the tip is `yl 1 = yr 1`. The values are `-λ` and `λ`. -/
structure Tip (q : ℝ) (g : ℂ → ℝ) (Y : Curve) (σ : ℝ) (ψ : ℂ → ℂ) (b : ℂ → ℝ) (yl yr : ℝ → ℝ) : Prop where
  chart : IsChart Y.finiteTrace ψ b
  cont : ContinuousOn ψ (H ∪ (fun x : ℝ => (x : ℂ)) '' Icc (yl σ) (yr σ))
  contL : ContinuousOn yl (Icc σ 1)
  contR : ContinuousOn yr (Icc σ 1)
  mono : StrictMonoOn yl (Icc σ 1)
  anti : StrictAntiOn yr (Icc σ 1)
  tip : yl 1 = yr 1
  left : ∀ τ ∈ Icc σ 1, pt (ψ (yl τ)) = Y.run τ
  right : ∀ τ ∈ Icc σ 1, pt (ψ (yr τ)) = Y.run τ
  valL : HasVal q g ψ b (yl σ) (yl 1) (-lam q)
  valR : HasVal q g ψ b (yr 1) (yr σ) (lam q)

/-- The line `Y` merges with the line `L` at the time `u` of `Y` and `t` of `L`, and stops soon after. -/
structure Merge (Y L : Curve) (u t : ℝ) : Prop where
  simple : Y.Simple
  start : Y.run 0 ∉ half
  closed : Y.trace ⊆ closure half
  hu : u ∈ Ioo (0 : ℝ) 1
  inside : ∀ v ∈ Icc u 1, Y.run v ∈ half
  ht : t ∈ Ioo (0 : ℝ) 1
  hit : Y.run u = L.run t
  off : ∀ v ∈ Ico 0 u, Y.run v ∉ L.trace
  after : Y.run '' Icc u 1 ⊆ L.run '' Icc t 1
  near : ∃ t₁ ∈ Ioc t 1, L.run '' Icc t t₁ ⊆ Y.run '' Icc u 1
  line : L.trace ⊆ closure half
  inner : ∀ v ∈ Icc (0 : ℝ) 1, L.run v ≠ L.finish → L.run v ∈ half
  finish : L.finish ∉ half
  once : ∀ v ∈ Icc (0 : ℝ) 1, L.run v = L.run t → v = t
  inj : InjOn L.run (Icc t 1)

/-- **Open.** The boundary line does not merge with the seed line at a double point of the seed line; the seed line goes on without a double point. -/
def OnceStep : Prop :=
  ∀ (q : ℝ) (w : Word) (z : ℂ), flowing q → w.legal → z ∈ H → ∀ᵐ h ∂w.field q, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
    (graphPath q w h).run s = (seedCurve q w z 0 h).run t → (∀ v ∈ Ico 0 s, (graphPath q w h).run v ∉ (seedCurve q w z 0 h).trace) →
    (seedCurve q w z 0 h).run t ≠ (seedCurve q w z 0 h).finish → (seedCurve q w z 0 h).run '' Icc t 1 ⊆ (graphPath q w h).trace →
      0 < t ∧ (∀ v ∈ Icc (0 : ℝ) 1, (seedCurve q w z 0 h).run v = (seedCurve q w z 0 h).run t → v = t) ∧ InjOn (seedCurve q w z 0 h).run (Icc t 1)

/-- **Open.** The boundary line stopped at a fixed closed set, seen from its tip. -/
def TipStep : Prop :=
  ∀ (q : ℝ) (w : Word), flowing q → w.ready → ∀ C : Set Sph, IsClosed C → ∀ g : Curve → ℂ → ℝ,
    Rec (w.field q) (fun h => (graphPath q w h).through C) Curve.finiteTrace g →
      ∀ᵐ h ∂w.field q, ∀ σ ∈ Ico (0 : ℝ) 1, (∀ v ∈ Icc σ 1, ((graphPath q w h).through C).run v ∈ half) →
        ∃ ψ b yl yr, Tip q (g ((graphPath q w h).through C)) ((graphPath q w h).through C) σ ψ b yl yr

/-- **Open**, deterministic. The two cusps at the merge point. `gY`, `gL`, `g`: the means given `Y`, given `L`, given both. -/
def CornerStep : Prop :=
  ∀ q : ℝ, flowing q → ∀ (Y L : Curve) (u t : ℝ) (gY gL g : ℂ → ℝ), Merge Y L u t →
    (∀ σ ∈ Ico (0 : ℝ) 1, (∀ v ∈ Icc σ 1, Y.run v ∈ half) → ∃ ψ b yl yr, Tip q gY Y σ ψ b yl yr) →
    SideValues q L.finiteTrace gL L 0 → SideValues q (Y.finiteTrace ∪ L.finiteTrace) g Y 0 → SideValues q (Y.finiteTrace ∪ L.finiteTrace) g L 0 →
    Same Y.finiteTrace (Y.finiteTrace ∪ L.finiteTrace) gY g → Same L.finiteTrace (Y.finiteTrace ∪ L.finiteTrace) gL g →
      CuspTie q (Y.finiteTrace ∪ L.finiteTrace) g (Y.part 0 u) L (Y.run u) ∧ CuspTie q (Y.finiteTrace ∪ L.finiteTrace) g L (Y.part 0 u) (Y.run u)

end IGBlueprint.Lib.N78_Mvm
