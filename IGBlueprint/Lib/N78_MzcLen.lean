import IGBlueprint.Lib.N78_MzcTxt

/-!
# Node 78.1, `cx_mass`: the lens step which `MovingPart` and `HeldPart` share

On a witness let `m` be the two observed lines, `l` the lens of the seeds, `φ` the coordinate of `F`. The logarithm read in the lens, `l.liftMap ∘ φ`, and the logarithm read in the
disk, `edgeLog ∘ edgeAngle`, differ on the last chamber by ONE whole number `N` of turns. So a run of the line `i` on the sheet `k` at the point `t` of the edge (`ReadAt`) is a run in
the coordinate `x` of the half plane near `t`, in the same direction, on the sheet `k + N` (`Carried`).
`Pinned i k`: the edge of the last chamber holds a run of the line `i` on the sheet `k` (at infinitely many points). The receivers give three of them: the moving line on the sheet 0,
and the held line on the sheet 0 and, a full turn away at the other end of the edge, on the sheet `far j`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzc
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxy IGBlueprint.Lib.N78_Myz IGBlueprint.Lib.N78_Mzd
open IGBlueprint.Lib.N78_Muf (wOf)

attribute [-instance] IGBlueprint.curveTopology

/-- Near `t` the map `F` runs in the lens `l` along the line `i` at the continuous times `τ`, forward or backward; the logarithm of the lens is the lift of the line, moved by `n` turns. -/
def Carried (e : Exp) (m : Curve × Curve) (l : Lens) (F : SphereMap) (i : Bool) (n : ℤ) (up : Bool) (t : ℝ) : Prop :=
  ∃ s s' : ℝ, t ∈ Ioo s s' ∧ ∃ τ : ℝ → ℝ, ContinuousOn τ (Ioo s s') ∧ (if up then StrictMonoOn τ (Ioo s s') else StrictAntiOn τ (Ioo s s')) ∧
    ∀ x ∈ Ioo s s', τ x ∈ Ico (0 : ℝ) 1 ∧ F (realPt x) = pt (localCoord F x) ∧ 0 ≤ (localCoord F x).im ∧ localCoord F x ≠ 0 ∧
      (Datum.lineOf m i).run (τ x) = look l (F (realPt x)) ∧
      l.liftMap (localCoord F x) = Datum.lineLift e m i (τ x) + (n : ℂ) * (fullTurn : ℂ) * Complex.I

/-- The line `i` is seen on the sheet `k` at infinitely many points of the edge of `D₀`. -/
def Pinned (e : Exp) (m : Curve × Curve) (I : AnnularCut) (D₀ : Chamber) (i : Bool) (k : ℤ) : Prop :=
  {t : ℝ | t ≠ 0 ∧ D₀.chart (realPt t) ∈ I.oneEdge ∧ ∃ up : Bool, ReadAt e m I D₀ t i k up}.Infinite

/-- The sheet of the held line at the other end of the edge. -/
def far (j : Bool) : ℤ := if j then -1 else 1

/-- **The lens step**: off finitely many points of the edge every run is carried to the lens, with one shift `N` of the sheets; and the three runs which fix the sheets. -/
def LensPart (K : Cond) : Prop := OnTrials K fun p u δ e D j x _ _ x' γ D₀ _ F =>
  let I := (wOf e δ u D j x' γ).1
  let m := two e x' γ
  (∃ (N : ℤ) (E₀ : Finset ℝ), ∀ t : ℝ, t ≠ 0 → t ∉ E₀ → D₀.chart (realPt t) ∈ I.oneEdge →
    ∀ (i : Bool) (k : ℤ) (up : Bool), ReadAt e m I D₀ t i k up → Carried e m (lensM e j x) F i (k + N) up t) ∧
  Pinned e m I D₀ (!j) 0 ∧ Pinned e m I D₀ j 0 ∧ Pinned e m I D₀ j (far j)

end IGBlueprint.Lib.N78_Mzc
