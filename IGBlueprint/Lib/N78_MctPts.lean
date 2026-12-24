import IGBlueprint.Lib.N78_MkvTxt

/-!
# Node 78.1, the Markov step: the parts of `CutStep`

A record `L : HField → K` of the field draws the closed set `S (L h)` of the sphere. `Loc m L S`: given the record, the field is a harmonic function of
the record off the set plus a zero-boundary field off the set.

* `SepStep`: two local records drawn from the field are local together where their sets are at a positive distance on the sphere.
* `LimitStep`: a local record together with an increasing sequence of parts of a curve is local together with the limit of the parts. The bound on the
  distance to the curve is needed: without it the harmonic part can fail to be integrable at the end of the curve.
* `WallStep`: the harmonic part of a local record has the values of the mean on the wall, off the set.
* `StopStep`: the boundary line, stopped at its first hit of a fixed closed set, is a local record (2.2).
* `AreaStep`: the logarithm of the distance to the boundary line is integrable (one-point estimate).

`CutStep` follows: `cutStep_of` in `N78_Mct`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mct

open IGBlueprint IGBlueprint.E3

/-- A closed set of the sphere read from a record; the hits of closed sets are measurable. -/
def SetRec {K : Type} [MeasurableSpace K] (S : K → Set Sph) : Prop :=
  (∀ k, IsClosed (S k)) ∧ ∀ B : Set Sph, IsClosed B → MeasurableSet {k | (S k ∩ B).Nonempty}

/-- The record `L` of the field with mean `m` is a local set with trace `S`; its harmonic part is a function of the record. -/
def Loc {K : Type} [MeasurableSpace K] (m : ℂ → ℝ) (L : HField → K) (S : K → Set Sph) : Prop :=
  ∃ g : K → ℂ → ℝ, LocalLines (gffLaw hWin m) id L (fun k => pt ⁻¹' S k) g

/-- `Loc` on an event only. -/
def LocOn {K : Type} [MeasurableSpace K] (m : ℂ → ℝ) (E : Set HField) (L : HField → K) (S : K → Set Sph) : Prop :=
  ∃ g : K → ℂ → ℝ,
    (∀ᵐ h ∂gffLaw hWin m, h ∈ E → Harmonic (H \ pt ⁻¹' S (L h)) (g (L h))) ∧
    (∃ M : K → HField, Measurable M ∧ ∀ᵐ h ∂gffLaw hWin m, h ∈ E → regular hWin (g (L h)) = M (L h)) ∧
    ∀ φ : HTest, ∀ᵐ h ∂gffLaw hWin m, h ∈ E →
      condExp (MeasurableSpace.comap L inferInstance) (gffLaw hWin m) (fun h => cis (h φ)) h =
        charGaussian (regular hWin (g (L h)) φ) (greenCov (H \ pt ⁻¹' S (L h)) φ φ)

/-- The parts of two sets in the open half plane have a positive distance on the sphere. -/
def Apart (A B : Set Sph) : Prop := Disjoint (closure (A ∩ half)) (closure (B ∩ half))

/-- Two local records drawn from the field are local together where they are apart. -/
def SepStep : Prop :=
  ∀ (m : ℂ → ℝ), Harmonic H m →
    ∀ (K₁ K₂ : Type) [MeasurableSpace K₁] [MeasurableSpace K₂] (L₁ : HField → K₁) (L₂ : HField → K₂)
      (S₁ : K₁ → Set Sph) (S₂ : K₂ → Set Sph),
      Measurable L₁ → Measurable L₂ → SetRec S₁ → SetRec S₂ → Loc m L₁ S₁ → Loc m L₂ S₂ →
        LocOn m {h | Apart (S₁ (L₁ h)) (S₂ (L₂ h))} (fun h => (L₁ h, L₂ h)) (fun k : K₁ × K₂ => S₁ k.1 ∪ S₂ k.2)

/-- The negative part of the logarithm of a distance, infinite at distance zero. -/
def logGap (d : ℝ) : ℝ≥0∞ := if d ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log d)

/-- The logarithm of the distance to the finite trace of a random curve is integrable on compact sets. -/
def LogArea (Q : Measure HField) (Y : HField → Curve) : Prop :=
  ∀ O ⊆ H, IsCompact O →
    ∫⁻ h, (∫⁻ z in O, logGap (Metric.infDist z (Y h).finiteTrace)) ∂Q < ⊤

/-- The limit of a sequence of parts of one curve, beside a fixed local record. The parts are read from the record and from every later part. -/
def LimitStep : Prop :=
  ∀ (m : ℂ → ℝ), Harmonic H m →
    ∀ (K : Type) [MeasurableSpace K] (L : HField → K) (S : K → Set Sph) (Y : HField → Curve) (ρ : ℕ → K × Curve → Curve),
      Measurable L → SetRec S → Measurable Y → (∀ n, Measurable (ρ n)) → Loc m L S →
      (∀ n k, n ≤ k → ∀ h, ρ n (L h, ρ k (L h, Y h)) = ρ n (L h, Y h)) →
      (∀ᵐ h ∂gffLaw hWin m, ∃ s : ℕ → ℝ, (∀ n, s n ∈ unitInterval ∧ ρ n (L h, Y h) = (Y h).part 0 (s n)) ∧
        ∃ u ∈ unitInterval, Tendsto s atTop (𝓝 u) ∧ (Y h).part 0 u = Y h) →
      LogArea (gffLaw hWin m) Y →
      (∀ n, Loc m (fun h => (L h, ρ n (L h, Y h))) (fun k : K × Curve => S k.1 ∪ k.2.trace)) →
        Loc m (fun h => (L h, Y h)) (fun k : K × Curve => S k.1 ∪ k.2.trace)

/-- The harmonic part of a local record on the wall. -/
def WallStep : Prop :=
  ∀ (m : ℂ → ℝ), Harmonic H m →
    ∀ (K : Type) [MeasurableSpace K] (L : HField → K) (S : K → Set Sph) (g : K → ℂ → ℝ), Measurable L → SetRec S →
      LocalLines (gffLaw hWin m) id L (fun k => pt ⁻¹' S k) g →
        ∀ᵐ h ∂gffLaw hWin m, ∀ t : ℝ, (t : ℂ) ∉ closure (pt ⁻¹' S (L h)) →
          Tendsto (fun u => g (L h) u - m u) (𝓝[H] (t : ℂ)) (𝓝 0)

/-- The boundary line stopped at a fixed closed set. -/
def StopStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j : Bool) (F : Set Sph), IsClosed F →
    Loc ((movingWord p j).mean p.q) (fun h => (graphPath p.q (movingWord p j) h).through F) Curve.trace

/-- The one-point estimate for the boundary line, in the weak form which is needed. -/
def AreaStep : Prop :=
  ∀ p : PairParameters, p.good → ∀ j : Bool,
    LogArea ((movingWord p j).field p.q) (graphPath p.q (movingWord p j))

end IGBlueprint.Lib.N78_Mct
