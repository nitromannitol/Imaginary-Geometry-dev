import IGBlueprint.Boundary

/-!
# External results: Wang–Wu, *Level lines of Gaussian free field I: zero-boundary GFF*

Source: M. Wang, H. Wu, arXiv 1412.3839 (the version in the reference folder; the file is dated
October 16, 2018). Proposition 2.4.5, p. 21, and Theorem 1.1.6, p. 3 (printed page = PDF page).

**Not restated (Leo proves them).** Theorems 1.1.1–1.1.3 (p. 2–3) are the case `κ = 4` of Leo's
frozen theorems, which hold for every `κ > 0` and every ordered force word. Leo's library has no
`sorry`; the sealed providers are unconditional.
* Thm 1.1.1 (existence of the coupling of `SLE₄(ρ)` with the GFF):
  `InteractingSLE.exists_isOptionalHullCoupling` at `κ = 4`.
* Thm 1.1.2 (the path is determined by the field):
  `InteractingSLE.exists_measurable_lifetime_trace_eq_comp_field` at `κ = 4`.
* Thm 1.1.3 (continuity up to and including the continuation threshold; transience when the
  threshold is not hit): `InteractingSLE.IsIntegratedSLEEvolution.ae_exists_isGeneratingTrace`
  at `a = 4`.
* At `κ = 4`, `λ = sleLambda 4 = π/2` and `χ = 0`, which is Wang–Wu's normalization (`λ = π/2`).

Correspondence of objects for the two statements below:
* A level line of a GFF `h` with height `u` is the level line of `h + u` (p. 3). With constant data
  `−a` on `ℝ₋` and `b` on `ℝ₊`, the level line of `h + u` is `SLE₄((a−u)/λ − 1; (b+u)/λ − 1)` with
  force points `0⁻; 0⁺` (Thm 1.1.1: boundary values `−λ(1+ρ^L)` and `λ(1+ρ^R)`). In the package this
  is `PathOf 4 (Word.adjacent ((a−u)/λ − 1) ((b+u)/λ − 1)) P (fun ω => shift (h ω) u) X`: the pair
  `(X, h + u)` has the joint law `paired 4 w` of the coupling.
* "Given `γ_{u₂}`, `γ_{u₁}` has the law `SLE₄(ρ_c; ρ_g)` independently in each connected component
  of `ℍ \ γ_{u₂}` to the right of `γ_{u₂}`" is `Conditional P X₂ X₁ (HolderLaw 4 w₁ .right ρ_c)`
  (`IGBlueprint.Pockets`).
  * `HolderLaw k w s b c μ` says: in each pocket `p` of `ℍ \ c` on side `s`, normalized from its
    first to its last point, the branch has law `chordal k v`. The word `v` has constant cumulative
    `b` on the holder side and the readings of `w` on the base.
  * Branches in distinct pockets are independent (`Across`), and almost surely the curve is pasted
    on side `s` of `c` (`Pasted`). Pasting covers the statement that `γ_{u₁}` lies to the right of
    `γ_{u₂}`.
* A GFF with piecewise constant boundary data and its level line from `0` is
  `BoundaryLine 4 b 0 0 P h X` (`IGBlueprint.Boundary`, built on Leo's `IsFlowLine`; the angle
  plays no role at `κ = 4` since `χ = 0`).
* The level line of `−h` from `∞` to `0` is the image under `J(z) = −1/z` (`exchange`) of the
  level line from `0` of the field `−h ∘ J`. At `κ = 4` the coordinate change adds nothing
  (`χ = 0`), so that field is `pullAdd hWin (fun z => −z⁻¹) (fun _ => 0) (−h)`.
* "Does not hit the continuation threshold before reaching its target" is `finish = pole` for the
  completed curve: a line stopped at its continuation threshold ends at a real point.

The package does not prove these statements. Leo's library has no statement of Prop 2.4.5 or of
Thm 1.1.6 (searched: Theorem 1.1.6, Theorem 1.11, Proposition 2.4.5, Proposition 2.25).
-/

noncomputable section

open MeasureTheory

namespace IGBlueprint.External.WangWuLevel

open IGBlueprint

/-- **Wang–Wu, Proposition 2.4.5**, arXiv 1412.3839, p. 21. "Suppose that `h` is a GFF on `ℍ` whose
boundary data is as depicted in Figure 2.4.1(a) [`−a` on `ℝ₋`, `b` on `ℝ₊`, p. 19]. Fix heights
`u₁ < u₂` and assume that `−λ − b < u₁ < u₂ < λ + a`. For `i = 1, 2`, let `γ_{uᵢ}` be the level
line of `h` with height `uᵢ` starting from `0`. Then almost surely `γ_{u₁}` lies to the right of
`γ_{u₂}`. Moreover, given `γ_{u₂}`, the curve `γ_{u₁}` has the law of
`SLE₄((u₂ − u₁)/λ − 2; (b + u₁)/λ − 1)` independently in each connected component of `ℍ \ γ_{u₂}`
that lie to the right of `γ_{u₂}`. Similarly, given `γ_{u₁}`, the curve `γ_{u₂}` has the law of
`SLE₄((a − u₂)/λ − 1; (u₂ − u₁)/λ − 2)` independently in each connected component of `ℍ \ γ_{u₁}`
that lie to the left of `γ_{u₁}`."
* `λ = lam 4 = π/2`.
* The first assertion (lying to the right) is part of `HolderLaw`, through `Pasted`.
* The proposition states its own range of heights, so the standing assumption of Section 2.4
  (p. 20, `a, b` large) is replaced by it; Remark 2.4.6 (p. 21) makes the same replacement.
* The field `h` has the law of the GFF with data `−a`, `b`: this is carried by the two `PathOf`
  hypotheses (the boundary data of `paired 4 w` is `−λ(1+ρ^L)` on `ℝ₋` and `λ(1+ρ^R)` on `ℝ₊`).
* See the module docstring for the correspondence of objects. -/
theorem two_level_lines {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a b u₁ u₂ : ℝ) (h12 : u₁ < u₂) (hlo : -lam 4 - b < u₁) (hhi : u₂ < lam 4 + a)
    (h : Ω → HField) (X₁ X₂ : Ω → Curve)
    (hX₁ : PathOf 4 (Word.adjacent ((a - u₁) / lam 4 - 1) ((b + u₁) / lam 4 - 1)) P
      (fun ω => shift (h ω) u₁) X₁)
    (hX₂ : PathOf 4 (Word.adjacent ((a - u₂) / lam 4 - 1) ((b + u₂) / lam 4 - 1)) P
      (fun ω => shift (h ω) u₂) X₂) :
    Conditional P X₂ X₁ (HolderLaw 4 (Word.adjacent ((a - u₁) / lam 4 - 1) ((b + u₁) / lam 4 - 1))
      .right ((u₂ - u₁) / lam 4 - 2)) ∧
    Conditional P X₁ X₂ (HolderLaw 4 (Word.adjacent ((a - u₂) / lam 4 - 1) ((b + u₂) / lam 4 - 1))
      .left ((u₂ - u₁) / lam 4 - 2)) := by
  sorry

/-- **Wang–Wu, Theorem 1.1.6**, arXiv 1412.3839, p. 3. "Suppose that `h` is a GFF on `ℍ` whose
boundary value is piecewise constant. Let `γ` be the level line of `h` starting from `0` targeted
at `∞`; and `γ'` be the level line of `−h` staring from `∞` targeted at `0`. Then, on the event that
the two paths do not hit the continuation thresholds before they reach the target points, the two
paths `γ'` and `γ` are equal (viewed as sets) almost surely."
* `γ` is `X`, with `BoundaryLine 4 b 0 0 P h X`.
* `γ'` is `(Y ω).map exchange`, where `Y` is the level line from `0` of `−h ∘ J`, with any valid
  data `b'`. The coupling forces `b'` to be the data of that field.
* "Viewed as sets" compares the traces, which include both end points. -/
theorem level_line_reversal {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b b' : Steps) (hb : b.valid) (hb' : b'.valid) (h : Ω → HField) (X Y : Ω → Curve)
    (hX : BoundaryLine 4 b 0 0 P h X)
    (hY : BoundaryLine 4 b' 0 0 P
      (fun ω => pullAdd hWin (fun z => -z⁻¹) (fun _ => 0) (-(h ω))) Y) :
    ∀ᵐ ω ∂P, (X ω).finish = pole → (Y ω).finish = pole →
      (X ω).trace = ((Y ω).map exchange).trace := by
  sorry

end IGBlueprint.External.WangWuLevel
