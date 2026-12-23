import IGBlueprint.Lib.N65_4FinRay
import IGBlueprint.Lib.N65_4FinEnd
import IGBlueprint.Lib.N65_3FinFit
import IGBlueprint.Lib.N64_3FinDefs
import IGBlueprint.Lib.N67_1FinClk

/-!
# Node 65.4, `RideStep`: the steps

`low d` is the fusion of the next level: the word at the root of the cell of `d`, the target `i`, the unsigned field of `d`. The new part of
the bank of `d` is
the image of a first part of the bank of `low d` under the chart `outChart d` (`SplitStep`).

A time of the bank of `d` which is not ridden by a listed ray (`BadAt`) is a time of the new part (`JointStep`, `OldStep`). If the times
before it which are in the
open half-plane at the next level are ridden there, they are ridden for `d` (`PushStep`), and a common arc goes on through the contacts with
the old lap
(`MeetStep`). So there are bad times of the next level. The last visit of the point by the path of `d` is the time of the fusion plus the
last visit at the
next level (`PathStep`). The law of the next level given the fusion is the root law (`DropStep`), so almost surely there is no bad time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (Co neg LocArc)
open IGBlueprint.Lib.N64_5Fin (Trk)
open IGBlueprint.Lib.N64_3Fin (outChart)
open IGBlueprint.Lib.N65_3Fin (rest spotOf)
open IGBlueprint.Lib.N67_1Fin (Pic)

/-! ### The next level -/

/-- The signed field at the root of the cell. -/
def lowField (d : Fusion) : HField := rootSigned d.K 0 (Fusion.unsigned d)

/-- **The fusion of the next level.** -/
def low (d : Fusion) : Fusion := fusedAt d.K ((Fusion.side d).rootWord d.K) (lowField d) Complex.I

/-- **The bank of `d` and the bank of the next level.** `p` is the time of the joint, `q` the time at which the bank of the next level is at the joint, `χ`, `κ`, `ψ` are the
clocks of the new part, of the rooted arm and of the old part. `mark`: `p` is the time of the point `spotOf` of 65.3. -/
structure Split (d : Fusion) (s : Side) (p q : ℝ) (χ κ ψ : ℝ → ℝ) : Prop where
  mem : p ∈ Ioo (0 : ℝ) 1
  new : Trk (outChart d) (parentArm (low d) s) 0 q (parentArm d s) 0 p χ
  cov : Trk (coverOut Complex.I ∘ (Fusion.side d).toRight) (rootedArm d ((Fusion.side d).orient s)) 0 (beforeFoot d ((Fusion.side d).orient s)) (parentArm (low d) s) 0 q κ
  old : Trk (coverOut d.u) (rest d ((Fusion.side d).orient s)) 0 1 (parentArm d s) p 1 ψ
  mark : ∃ φ t, Pic (coverOut d.u) (joined d s) φ ∧ StrictMonoOn φ (Icc 0 1) ∧ t ∈ Ioo (0 : ℝ) 1 ∧ φ t = p ∧ (joined d s).run t = spotOf d ((Fusion.side d).orient s)

/-- The point of the radial path at the time `t`, in the outward half-plane. -/
def tipOut (d : Fusion) (t : ℝ≥0) : Sph := toOut d.u (pt ((Fusion.r d).tip t))

/-- **A time which is not ridden**, at a point which the path does not visit after the time `x`. -/
def BadAt (z : ℕ → ℂ) (d : Fusion) (x : ℝ≥0) : Prop := ∃ s : Side, ∃ T ∈ Ioo (0 : ℝ) 1, (parentArm d s).run T ∈ half ∧
  ¬ Rides d.K d.w z s d.g (parentArm d s) T ∧ ∀ t ≥ x, tipOut d t ≠ (parentArm d s).run T

/-- The bank and the radial path. -/
structure OnPath (d : Fusion) : Prop where
  cont : Continuous (tipOut d)
  lim : Tendsto (tipOut d) atTop (𝓝 (pt (-d.u⁻¹)))
  vis : ∀ s, ∀ T ∈ Ioo (0 : ℝ) 1, ∃ t, tipOut d t = (parentArm d s).run T
  ne : ∀ s, ∀ T ∈ Ioo (0 : ℝ) 1, (parentArm d s).run T ≠ pt (-d.u⁻¹)
  next : ∀ t, tipOut d (Fusion.time d + t) = outChart d (tipOut (low d) t)
  loc : ∀ s, ∀ T ∈ Ioo (0 : ℝ) 1, (parentArm d s).run T ∈ half → LocArc (fun r => value ((parentArm d s).run r)) T

/-! ### The steps -/

/-- **The bank is glued from the bank of the next level and the old bank.** -/
def SplitStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K, ∀ s : Side,
  ∃ p q χ κ ψ, Split (fusedAt K w g u) s p q χ κ ψ

/-- **A ray of the next level is ridden by the rays of the list.** -/
def PushStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ z : ℕ → ℂ, denseList hWin z → ∀ᵐ g ∂w.field K,
  let d := fusedAt K w g u
  ∀ (s : Side) (j : ℕ), ∀ τ ∈ Lv (dual K) s.θ (((Fusion.side d).rootWord K).outerSteps K) (z j) (centeredOut (dual K) (lowField d)),
    ∃ i, ∃ τ' ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g),
      Germ (fun r => localCoord (outChart d) (Xr (dual K) s.θ (((Fusion.side d).rootWord K).outerSteps K) (z j) (centeredOut (dual K) (lowField d)) r))
        (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) τ τ'

/-- The curve `X` keeps the rays of the list at the time `T`. -/
def KeepsAt (K : ℝ) (w : Word) (z : ℕ → ℂ) (s : Side) (g : HField) (X : Curve) (T : ℝ) : Prop :=
  ∀ i, ∀ τ ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g), value (X.run T) = Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) τ →
    Co (neg fun x => value (X.run x)) (neg (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g))) (-T) (-τ) →
    Co (fun x => value (X.run x)) (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) T τ

/-- **A common arc goes on through a contact with the old lap.** -/
def MeetStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ z : ℕ → ℂ, denseList hWin z → ∀ᵐ g ∂w.field K,
  let d := fusedAt K w g u
  ∀ (s : Side) (p q : ℝ) (χ κ ψ : ℝ → ℝ), Split d s p q χ κ ψ → ∀ t ∈ Ioo 0 q, (parentArm (low d) s).run t ∉ half → (parentArm d s).run (χ t) ∈ half →
    KeepsAt K w z s g (parentArm d s) (χ t)

/-- **A listed ray goes through the joint.** -/
def JointStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ z : ℕ → ℂ, denseList hWin z → ∀ᵐ g ∂w.field K,
  let d := fusedAt K w g u
  ∀ (s : Side) (p q : ℝ) (χ κ ψ : ℝ → ℝ), Split d s p q χ κ ψ → Rides K w z s g (parentArm d s) p

/-- **Listed rays run along the old part.** -/
def OldStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ z : ℕ → ℂ, denseList hWin z → ∀ᵐ g ∂w.field K,
  let d := fusedAt K w g u
  ∀ (s : Side) (p q : ℝ) (χ κ ψ : ℝ → ℝ), Split d s p q χ κ ψ → ∀ T ∈ Ioo p 1, (parentArm d s).run T ∈ half → Rides K w z s g (parentArm d s) T

/-- **The banks at the root do not run along the line.** -/
def LeaveStep : Prop := ∀ (K : ℝ), narrow K → ∀ s' : Side, ∀ᵐ g ∂(s'.rootWord K).field K, ∀ (s : Side) (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
  ∃ T ∈ Ioo a b, (parentArm (fusedAt K (s'.rootWord K) g Complex.I) s).run T ∈ half

/-- **The path after the fusion is the path of the next level.** -/
def PathStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K, OnPath (fusedAt K w g u)

/-- **The next level is independent of the time of the fusion**, and this time is not small. -/
def DropStep : Prop := ∀ (K : ℝ), narrow K → ∃ δ : ℝ≥0, 0 < δ ∧ ∃ p : ℝ≥0∞, p < 1 ∧ ∀ (s : Side) (B : Side → Set HField),
  (s.rootWord K).field K {g | Fusion.time (fusedAt K (s.rootWord K) g Complex.I) ≤ δ ∧
    lowField (fusedAt K (s.rootWord K) g Complex.I) ∈ B (Fusion.side (fusedAt K (s.rootWord K) g Complex.I))} ≤
    p * max ((Side.left.rootWord K).field K (B .left)) ((Side.right.rootWord K).field K (B .right))

/-- **From the root words to the next level.** -/
def LowStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ R : Side → HField → Prop,
  (∀ s : Side, ∀ᵐ g ∂(s.rootWord K).field K, R s g) → ∀ᵐ g ∂w.field K, R (Fusion.side (fusedAt K w g u)) (lowField (fusedAt K w g u))

end IGBlueprint.Lib.N65_4Fin
