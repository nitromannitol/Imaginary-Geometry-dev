import IGBlueprint.Lib.N14_1FinTstMea
import IGBlueprint.Lib.N77_3FinFirstRay

/-!
# Node 14.1, uniqueness: the overlap, the steps

In the logarithmic coordinates `level + i angle` a continuous function `p` with values in `(0, π)` has a graph, which is a
chord `gph p` from `0` to infinity. For two left curves `z`, `z'` with the same ends there is one function `h` such that the graph
of `h` lies between them and the right wall, and such that `h` is the angle `π / 2` of the common ends outside a compact interval of
levels (`Pro h M z`).

* `Cmp`: on the paths which miss the graph of `h` over `[-M, M]` the law of the right curve given `z` and the law given `gph h` have the
  same null events.
* `SuppAll`: the support of a chord of a legal word.
* `Near`: given `gph h`, the right curve is close to each graph `gph p`, `p < h`, with positive probability.
* `Tst`: the curves close to a graph which is at the angle `θ` in the two windows pass the right test.
* `Prof`: the functions `h` and `p` exist.

`overlap_of_steps`: the assembly. The reading `R` plays no role.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N14_1FinOvl
open IGBlueprint IGBlueprint.Lib.N14_1FinTst

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The point of the graph of `p` at the time `t`. -/
def gfun (p : ℝ → ℝ) (t : ℝ) : Sph :=
  if t < 1 then pt (((t / (1 - t) : ℝ) : ℂ) * Complex.exp ((p (Real.log (t / (1 - t))) : ℂ) * Complex.I)) else pole

/-- The graph of the angle `p` over the levels, as a chord from `0` to infinity. -/
def gph (p : ℝ → ℝ) : Curve := Curve.ofFun (gfun p)

/-- An angle function. -/
structure Ang (p : ℝ → ℝ) : Prop where
  cont : Continuous p
  pos : ∀ t, 0 < p t
  lt : ∀ t, p t < π

/-- The closed region to the right of the graph. -/
def cl (h : ℝ → ℝ) : Set Sph := {pt 0, pole} ∪ logPoint '' {ζ | 0 ≤ ζ.im ∧ ζ.im ≤ h ζ.re}

/-- The part of the graph over `[-M, M]`. -/
def mid (h : ℝ → ℝ) (M : ℝ) : Set Sph := logPoint '' {ζ | |ζ.re| ≤ M ∧ ζ.im = h ζ.re}

/-- The graph of `h` separates `z` from the right wall over `(-M, M)`, and it is a part of `z` at the other levels. -/
structure Pro (h : ℝ → ℝ) (M : ℝ) (z : Curve) : Prop where
  ang : Ang h
  pos : 0 < M
  top : ∀ t, M ≤ |t| → h t = π / 2
  below : ∀ ζ : ℂ, 0 ≤ ζ.im → ζ.im ≤ h ζ.re → (|ζ.re| < M ∨ ζ.im < h ζ.re) → logPoint ζ ∉ z.trace
  ax : ∀ t : ℝ, M ≤ |t| → logPoint ⟨t, π / 2⟩ ∈ z.trace

/-- The paths in the closed region off the middle part of the graph. -/
def Free (h : ℝ → ℝ) (M : ℝ) : Set Curve := {y | y.trace ⊆ cl h ∧ Disjoint y.trace (mid h M)}

/-- The comparison of the law given `z` with the law given the graph. -/
def Cmp : Prop := ∀ (k : ℝ) (w : Word), ordinary k → w.legal → ∀ (z : Curve) (h : ℝ → ℝ) (M : ℝ), Lft z → Pro h M z →
  ∀ A : Set Curve, MeasurableSet A → A ⊆ Free h M → (lawR k w z A = 0 ↔ lawR k w (gph h) A = 0)

/-- The support of a chord. -/
def SuppAll : Prop := ∀ (k : ℝ) (v : Word), ordinary k → v.legal → N77_3Fin.Sup.Supp k v

/-- The right curve given a graph follows a graph below it. -/
def Near : Prop := ∀ (k : ℝ) (w : Word), ordinary k → w.legal → ∀ h p : ℝ → ℝ, Ang h → Ang p → (∀ t, p t < h t) →
  ∀ ε : ℝ, 0 < ε → lawR k w (gph h) {y | (gph p).fd y < ε} ≠ 0

/-- The curves close to a graph pass the right test. -/
def Tst : Prop := ∀ (a θ ρ : ℝ) (n : ℕ) (p : ℝ → ℝ), 0 < a → 0 < ρ → Ang p → (∀ t, n - 9 * a / 4 ≤ |t| → p t = θ) →
  ∃ ε : ℝ, 0 < ε ∧ ∀ y : Curve, halfChord y → (gph p).fd y < ε → y ∈ RightD a θ ρ n

/-- The two functions. -/
def Prof : Prop := ∀ (a θ : ℝ) (n : ℕ), 0 < a → 0 < θ → θ < π / 8 → ∀ z z' : Curve, Filled a θ n z → Filled a θ n z' →
  ∃ (h p : ℝ → ℝ) (M : ℝ), Pro h M z ∧ Pro h M z' ∧ Ang p ∧ (∀ t, p t < h t) ∧ ∀ t, n - 9 * a / 4 ≤ |t| → p t = θ

/-- What is almost sure for the right curve given a graph. -/
def Reg : Prop := ∀ (k : ℝ) (w : Word), ordinary k → w.legal → ∀ h : ℝ → ℝ, Ang h →
  ∀ᵐ y ∂lawR k w (gph h), halfChord y ∧ y.trace ⊆ cl h

/-- The graphs of two functions `p < h` are separated over compact intervals. -/
def Sep : Prop := ∀ (h p : ℝ → ℝ) (M : ℝ), Ang h → Ang p → (∀ t, p t < h t) → IsClosed (cl h) ∧ IsCompact (mid h M) ∧
  Disjoint (gph p).trace (mid h M)

theorem measurableSet_free {h : ℝ → ℝ} {M : ℝ} (h1 : IsClosed (cl h)) (h2 : IsCompact (mid h M)) :
    MeasurableSet (Free h M) :=
  (N10_3Fin.isClosed_sub h1).measurableSet.inter (N10_3Fin.isOpen_miss h2.isClosed).measurableSet

/-- **The overlap from the steps.** -/
theorem overlap_of_steps (hC : Cmp) (hN : Near) (hT : Tst) (hP : Prof) (hR : Reg) (hS : Sep) {k : ℝ} {w : Word}
    (hk : ordinary k) (hw : w.legal) : Overlap k w := by
  intro a ha θ hθ hθ' ρ hρ
  refine ⟨0, fun n _ z z' hz hz' R hRm => ?_⟩
  obtain ⟨h, p, M, p1, p2, p3, p4, p5⟩ := hP a θ n ha hθ hθ' z z' hz hz'
  obtain ⟨ε, hε, ht⟩ := hT a θ ρ n p ha hρ p3 p5
  obtain ⟨s1, s2, s3⟩ := hS h p M p1.ang p3 p4
  have hD := measurableSet_rightD ha θ ρ n
  have hF : MeasurableSet (Free h M) := measurableSet_free s1 s2
  -- the curves close to the graph miss the middle part
  obtain ⟨δ, hδ, hm⟩ : ∃ δ > 0, ∀ y : Curve, (gph p).fd y < δ → Disjoint y.trace (mid h M) := by
    obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 (N10_3Fin.isOpen_miss s2.isClosed) (gph p) s3
    refine ⟨δ, hδ, fun y hy => h1 (a := y) ?_⟩
    rw [Metric.mem_ball, dist_comm, CurveBorel.dist_eq_fd]; exact hy
  have pos : lawR k w (gph h) (RightD a θ ρ n ∩ Free h M) ≠ 0 := by
    intro h0
    refine hN k w hk hw h p p1.ang p3 p4 (min ε δ) (lt_min hε hδ) (measure_mono_null (fun y hy => ?_)
      (measure_union_null h0 (ae_iff.1 (hR k w hk hw h p1.ang))))
    by_cases hy' : halfChord y ∧ y.trace ⊆ cl h
    swap; · exact Or.inr hy'
    exact Or.inl ⟨ht y hy'.1 (lt_of_lt_of_le hy (min_le_left _ _)), hy'.2, hm y (lt_of_lt_of_le hy (min_le_right _ _))⟩
  rintro ⟨s, hs, e1, e2⟩
  rw [Measure.map_apply hRm hs, Measure.restrict_apply (hRm hs)] at e1
  rw [Measure.map_apply hRm hs.compl, Measure.restrict_apply (hRm hs.compl)] at e2
  have f1 := (hC k w hk hw z h M hz.left p1 (R ⁻¹' s ∩ (RightD a θ ρ n ∩ Free h M)) ((hRm hs).inter (hD.inter hF))
    fun y hy => hy.2.2).1 (measure_mono_null (fun y (hy : y ∈ R ⁻¹' s ∩ (RightD a θ ρ n ∩ Free h M)) => show y ∈ R ⁻¹' s ∩ RightD a θ ρ n from ⟨hy.1, hy.2.1⟩) e1)
  have f2 := (hC k w hk hw z' h M hz'.left p2 (R ⁻¹' sᶜ ∩ (RightD a θ ρ n ∩ Free h M)) ((hRm hs.compl).inter (hD.inter hF))
    fun y hy => hy.2.2).1 (measure_mono_null (fun y (hy : y ∈ R ⁻¹' sᶜ ∩ (RightD a θ ρ n ∩ Free h M)) => show y ∈ R ⁻¹' sᶜ ∩ RightD a θ ρ n from ⟨hy.1, hy.2.1⟩) e2)
  refine pos (measure_mono_null (fun y hy => ?_) (measure_union_null f1 f2))
  by_cases hs' : R y ∈ s
  · exact Or.inl ⟨hs', hy⟩
  · exact Or.inr ⟨hs', hy⟩

end IGBlueprint.Lib.N14_1FinOvl
