import IGBlueprint.Lib.N79_1CmnCut

/-!
# Node 79.1, `InnerEdge`: the parts

The first line is the radial path `r` read in the exterior disk of the stub. The cut `J` of modulus `s` is taken at a stopping
time of `r` (`StopStep`). There the disk field is again the field of a radial word (`StopLaw`), so it has at the circle the weak
boundary values of this word. Three statements about one cut on the path bring this to the physical window: the change of the
disk coordinate (`PullStep`), the two arguments of the charts (`ShiftStep`), the boundary values of the mean of one cut
(`MeanStep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.QMarkov IGBlueprint.QLines
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1CmnInn

open N79_1Cmn

/-- `J` is grown from `I` along a simple curve whose image runs on the glued ray of `r`; the curve stays left of the level `x`. -/
def OnRay (I : AnnularCut) (x : ℝ) (r : Radial) (J : AnnularCut) : Prop :=
  ∃ A : Curve, A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base ∧
    (∀ w : ℂ, pt w ∈ A.trace → w.re ≤ x) ∧ I.growthCut A J.modulus J ∧ (gluedRay I r).generated ∧
    I.stub = (gluedRay I r).prefixTo I.time ∧ J.stub = (gluedRay I r).prefixTo J.time

/-- the capacity from the first cut to the second -/
def lag (I J : AnnularCut) : ℝ≥0 := (J.time - I.time).toNNReal

/-- what `Radial.rechart` adds -/
def turnTerm (p : PairParameters) (a : CircleWord) (r : Radial) (t : ℝ≥0) (z : ℂ) : ℝ :=
  a.strength p.q * (logRatio D (r.inv t) (-(t : ℝ)) z).im - chi p.q * (logDeriv D (r.inv t) (-(t : ℝ)) z).im

/-- the disk field of the reference, seen in the disk of time `t` -/
def fieldAt (p : PairParameters) (a : CircleWord) (r : Radial) (t : ℝ≥0) (φ : DiskField) : DiskField :=
  r.rechart (a.strength p.q) (chi p.q) 0 t φ

/-- PART 1 (radial path and moduli, no field). The cut of modulus `s` on the path is taken at a stopping time. -/
def StopStep : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut) (s : ℝ) (N : ℕ), p.good → I.marked → I.separated → s ∈ Ioo 0 I.modulus →
    ∃ τ : Radial → ℝ≥0, RecordStop (radial p.q 0 (refWord p I)) Radial.past τ ∧
      ∀ᵐ r ∂radial p.q 0 (refWord p I), ∀ (x : ℝ) (J : AnnularCut), x < I.modulus → OnRay I x r J → J.modulus = s →
        J.time ≤ I.time + N → lag I J = τ r

/-- PART 2 (disk only). At a stopping time the field has at the circle the weak boundary values of its word. -/
def StopLaw : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut) (L : CircleWord → Measure DiskPair) (τ : Radial → ℝ≥0), p.good → I.marked → I.separated →
    N21_1Parts.DiskKernelsBody p.q 0 (refC p) L → RecordStop (radial p.q 0 (refWord p I)) Radial.past τ →
    ∀ᵐ y ∂L (refWord p I), Sees (fieldAt p (refWord p I) y.1 (τ y.1) y.2) dWin id
      ((y.1.atCut (refWord p I) (τ y.1)).harmonic p.q (refC p))

/-- PART 3 (deterministic, one path, one cut). The field in the new disk is the field near the inner edge of the cut. -/
def PullStep : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut) (x : ℝ), p.good → I.marked → I.separated → x ∈ Ioo 0 I.modulus →
    ∀ᵐ r ∂radial p.q 0 (refWord p I), ∀ J : AnnularCut, OnRay I x r J → ∀ (φ : DiskField) (h : Fld I.window) (c : ℂ → ℝ),
      Harmonic D c → restrictField (collar I (mid I x)) h = toCollar p I (mid I x) φ →
      Sees (fieldAt p (refWord p I) r (lag I J) φ) dWin id c →
      Sees h J.window (N79_1Cmn.inChart J) fun z =>
        c (N79_1Cmn.inChart J z) - turnTerm p (refWord p I) r (lag I J) (N79_1Cmn.inChart J z) + diskShift p I z

/-- PART 4 (two charts of one point, the force mark). The mean of the word at the new time, brought to the physical window by way of
the first cut, is the mean of the word of the new cut brought there directly. -/
def ShiftStep : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut) (x : ℝ), p.good → I.marked → I.separated → x ∈ Ioo 0 I.modulus →
    ∀ᵐ r ∂radial p.q 0 (refWord p I), ∀ J : AnnularCut, OnRay I x r J → ∀ z ∈ points J.window,
      (r.atCut (refWord p I) (lag I J)).harmonic p.q (refC p) (N79_1Cmn.inChart J z)
          - turnTerm p (refWord p I) r (lag I J) (N79_1Cmn.inChart J z) + diskShift p I z =
        (refWord p J).harmonic p.q (refC p) (N79_1Cmn.inChart J z) + diskShift p J z

/-- PART 5 (one cut, not separated in general). At the inner edge the word of the cut has the boundary values of its mean. -/
def MeanStep : Prop :=
  ∀ (p : PairParameters) (J : AnnularCut), p.good → J.marked →
    ContinuousOn (fun z => (refWord p J).harmonic p.q (refC p) (N79_1Cmn.inChart J z) + diskShift p J z) (points J.window) ∧
    EdgeZero J.window (N79_1Cmn.inChart J) fun z =>
      (refWord p J).harmonic p.q (refC p) (N79_1Cmn.inChart J z) + diskShift p J z - J.physicalMean p z

/-- The open text `lines_nested` of `GaLines79`. -/
def NestedLines : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → ∀ s : Bool,
    ∀ᵐ h ∂I.gaussian p, ∀ A B : Curve, I.lineBefore p h s A → I.lineBefore p h s B → A.Prefix B ∨ B.Prefix A

/-- The open text `ref_follows` of `GaLines79`. -/
def RefFollows : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
    ∀ L : CircleWord → Measure DiskPair, N21_1Parts.DiskKernelsBody p.q 0 (refC p) L →
      ∀ᵐ y ∂L (refWord p I), ∀ A : Curve, RefLine I x y.1 A → ∀ h : Fld I.window,
        restrictField (collar I (mid I x)) h = toCollar p I (mid I x) y.2 → I.follows p h false A

end IGBlueprint.Lib.N79_1CmnInn
