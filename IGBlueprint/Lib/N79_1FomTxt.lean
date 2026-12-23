import IGBlueprint.Lib.N79_1FofTxt

/-!
# Node 79.1, `ForeMoveStep`: the open parts

The mark `w` of weight 2 is moved to `w'`, where `|w' - w| < ε`; `K = closedBall (cis w) ε`. Both the change of the drift and the change of the mean of the field
are read from one layer of charge in `K`: tests `φ n` with bounded energy, whose Green potential off `K` tends to the difference of the two means (`markDiff`).

* `LayerStep` (analysis in the disc): the layer exists. Its pairing with a harmonic function which vanishes on the circle in the ball is the
  difference of the harmonic conjugates at `w'` and `w`.
* `KernelStep` (one driver): while the tip is off `K`, the ball is swallowed as a whole or it is in the domain; then the Poisson kernel has the conjugate
  `cot (gap / 2)` on the arc.
* `FlowStep` (one driver): the force point which starts at `w'` exists, and it stays between its neighbours.
* `PathMoveStep` (law of the path): a coupling of the path for `w` with a path whose law is absolutely continuous for `w'`; the drivers agree up to `T` off `K`.
* `MeanMoveStep`: in this coupling the difference of the conditional means at the time `T` is the Green potential of the layer in the residual domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fom

open IGBlueprint IGBlueprint.Lib.N79_1F

/-- The mean of the word with the mark `w`, less the mean of the word with the mark `w'` (`harmonic_sub`). -/
def markDiff (q w w' : ℝ) (z : ℂ) : ℝ :=
  (w' - w - 2 * ((1 - z * cis (-w)).arg - (1 - z * cis (-w')).arg)) / Real.sqrt q

/-- The layer of charge for the move from `w'` to `w`. -/
structure Layer (q w w' ε : ℝ) (φ : ℕ → DiskTest) : Prop where
  supp : ∀ n, tsupport (φ n) ⊆ ball (cis w) ε
  cauchy : ∃ c : ℝ, Tendsto (fun p : ℕ × ℕ => greenCov D (φ p.1) (φ p.2)) atTop (𝓝 c)
  mean : ∀ χ : DiskTest, Disjoint (tsupport χ) (closedBall (cis w) ε) →
    Tendsto (fun n => greenCov D (φ n) χ) atTop (𝓝 (against (markDiff q w w') χ))
  edge : ∀ (F : ℂ → ℂ) (h : ℝ → ℝ), DifferentiableOn ℂ F (ball (cis w) ε ∩ D) →
    (∀ x : ℝ, cis x ∈ ball (cis w) ε → Tendsto F (𝓝[D] (cis x)) (𝓝 (Complex.I * h x))) →
    Tendsto (fun n => ∫ z, (F z).re * φ n z) atTop (𝓝 ((h w - h w') / Real.sqrt q))

/-- **Open part (analysis in the disc).** -/
def LayerStep : Prop :=
  ∀ q w w' ε : ℝ, 0 < q → |w' - w| < ε → ∃ φ : ℕ → DiskTest, Layer q w w' ε φ

/-- `V` is the force point of the driver `W` which starts at `x`, up to `T`. -/
def Flow (W V : Angle) (x : ℝ) (T : ℝ≥0) : Prop :=
  Continuous V ∧ ∀ t ≤ T, V t - W t ∈ Icc 0 (2 * π) ∧ noCollisionTime (fun s => V s - W s) t ∧
    V t = x + cotInt (fun s => V s - W s) t

/-- The tip stays off the closed disc about the mark. -/
def Off (W : Angle) (w ε : ℝ) (T : ℝ≥0) : Prop := ∀ t ≤ T, radialTip W t ∉ closedBall (cis w) ε

/-- **Open part (one driver): the Poisson kernel near the mark.** -/
def KernelStep : Prop :=
  ∀ (W V V' : Angle) (w w' ε : ℝ) (T : ℝ≥0), Continuous W → w - W 0 ∈ Ioo 0 (2 * π) → w' - W 0 ∈ Ioo 0 (2 * π) → |w' - w| < ε →
    (∀ t ≤ T, diskGenerated W t) → Off W w ε T → Flow W V w T → Flow W V' w' T → ∀ t ≤ T,
      (V t = V' t ∧ Disjoint (ball (cis w) ε) (radialDomain W t)) ∨
      (ball (cis w) ε ∩ D ⊆ radialDomain W t ∧ ∃ h : ℝ → ℝ, h w = Real.cot ((V t - W t) / 2) ∧ h w' = Real.cot ((V' t - W t) / 2) ∧
        ∀ x : ℝ, cis x ∈ ball (cis w) ε →
          Tendsto (fun z => radQ (radialMap W t z * cis (-W t))) (𝓝[D] (cis x)) (𝓝 (Complex.I * h x)))

/-- **Open part (one driver): the moved force point.** `V₀` and `V₂` are its neighbours, which start at the driver and one turn above it. -/
def FlowStep : Prop :=
  ∀ (W V V₀ V₂ : Angle) (w w' ε : ℝ) (T : ℝ≥0), Continuous W → w - W 0 ∈ Ioo 0 (2 * π) → w' - W 0 ∈ Ioo 0 (2 * π) → |w' - w| < ε →
    (∀ t ≤ T, diskGenerated W t) → Off W w ε T → Flow W V w T → Flow W V₀ (W 0) T → Flow W V₂ (W 0 + 2 * π) T →
      ∃ V' : Angle, Flow W V' w' T ∧ ∀ t ≤ T, V₀ t ≤ V' t ∧ V' t ≤ V₂ t

/-- What the coupling of the paths has: the first path has the law for `w`; the second one a law which is absolutely continuous for `w'`; they have the same
driver up to `T` if the tip stays off `K`. -/
structure Moved (q α β w w' v ε : ℝ) (T : ℝ≥0) (J : Measure (Radial × Radial)) : Prop where
  prob : IsProbabilityMeasure J
  fst : J.map Prod.fst = radial q 0 (forceWord w v α β)
  snd : J.map Prod.snd ≪ radial q 0 (forceWord w' v α β)
  same : ∀ᵐ z ∂J, Off z.1.W w ε T → ∀ t ≤ T, z.1.W t = z.2.W t

/-- **Open part (law of the path).** Girsanov for the drift `(cot (gap / 2) - cot (gap' / 2)) / √q`, whose energy is at most that of the layer. -/
def PathMoveStep : Prop :=
  ∀ q α β : ℝ, flowing q → -2 < α → -2 < β → ∀ (w w' v ε : ℝ) (T : ℝ≥0), w - v ∈ Ioo 0 (2 * π) → w' - v ∈ Ioo 0 (2 * π) → |w' - w| < ε →
    ∃ J : Measure (Radial × Radial), Moved q α β w w' v ε T J

/-- `N` is the mean of the field at the time `T`, as a function of the path: every sequence of meshes has a subsequence along which the sums converge almost
surely. In this form the sums for two words can be compared along the same meshes. -/
def MeanAt (q C : ℝ) (a : CircleWord) (T : ℝ≥0) (N : Radial → DiskField) : Prop :=
  ∀ (χ : DiskTest) (m : ℕ → ℕ), StrictMono m → ∃ n : ℕ → ℕ, StrictMono n ∧
    ∀ᵐ r ∂radial q 0 a, Tendsto (fun k => N21_1Parts.radSum q 0 a (fun _ => T) χ (m (n k)) r) atTop (𝓝 (against (a.harmonic q C) χ - N r χ))

/-- **Open part (means of the field).** -/
def MeanMoveStep : Prop :=
  ∀ q C α β : ℝ, flowing q → -2 < α → -2 < β → ∀ (w w' v ε : ℝ) (T : ℝ≥0), w - v ∈ Ioo 0 (2 * π) → w' - v ∈ Ioo 0 (2 * π) → |w' - w| < ε →
    ∀ φ : ℕ → DiskTest, Layer q w w' ε φ → ∀ J : Measure (Radial × Radial), Moved q α β w w' v ε T J →
      ∀ N N' : Radial → DiskField, MeanAt q C (forceWord w v α β) T N → MeanAt q C (forceWord w' v α β) T N' →
        ∀ χ : DiskTest, Disjoint (tsupport χ) (closedBall (cis w) ε) → ∀ᵐ z ∂J, Off z.1.W w ε T →
          Tendsto (fun n => greenCov (z.1.residual T) (φ n) χ) atTop (𝓝 (N z.1 χ - N' z.2 χ))

end IGBlueprint.Lib.N79_1Fom
