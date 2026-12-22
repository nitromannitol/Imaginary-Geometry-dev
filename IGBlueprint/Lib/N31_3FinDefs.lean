import IGBlueprint.S31SamplesData
import IGBlueprint.Lib.N26_3FinGreen
import IGBlueprint.Lib.N28_4FinNode
import IGBlueprint.Lib.N25_1FinLocP

/-!
# Node 31.3: the separate steps

Statements of the steps, each a `def … : Prop`, and the assembly of the frozen statement from the last two of them.

*Determination.* The trace of a ray up to the exit from a fixed centred window is one Borel function `G` of the local field
up to the period. `TraceShift`: in the plane `G` read from the seeds `v n → w` converges almost surely along a subsequence;
nothing is asked of `G` but measurability, so the exit need not be continuous in the trace. `TraceShiftProper`: the same in a
proper domain, by absolute continuity of the local field. `ExitFromGeometry`: the stopped trace is a function of the geometry.

*Heights.* `OneSeed`: the difference of the two fields on an annulus test about a seed. `SameIndex`: the difference of the two
integers does not depend on the window, since both windows give the same limit. `DiscHeights`: the comparison on discs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_3Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin

/-- The field seen from `z` with the constant `c`, in the window `B`, up to the period. -/
def lf (p : Seed) (U B : Window) (z : ℂ) (c : ℝ) (h : Fld U) : ModField B p.r :=
  reduceField p.r (restrictField B (moveField (around U z) z c h))

/-! ### Determination -/

/-- **Continuity in the seed, in the plane.** -/
def TraceShift : Prop :=
  ∀ p : Seed, p.good → ∀ (B : Window) (G : ModField B p.r → Curve), Measurable G →
    ∀ (c : ℝ) (w : ℂ) (v : ℕ → ℂ), Tendsto v atTop (𝓝 w) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ g ∂plaw p,
      directedLimit atTop (fun l => G (lf p ⊤ B (v (φ l)) c g)) (G (lf p ⊤ B w c g))

/-- **Continuity in the seed, in a proper domain.** The subsequence depends on the law of the field only. -/
def TraceShiftProper : Prop :=
  ∀ p : Seed, p.good → ∀ (U : Window) (m : ℂ → ℝ), properMean U m →
    ∀ (B : Window) (G : ModField B p.r → Curve), Measurable G → (points B).Nonempty →
    ∀ (c : ℝ) (w : ℂ) (v : ℕ → ℂ), insideCompactly B (around U w) → Tendsto v atTop (𝓝 w) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ h ∂gffLaw U m,
      directedLimit atTop (fun l => G (lf p U B (v (φ l)) c h)) (G (lf p U B w c h))

/-- **The stopped trace is read from the geometry.** -/
def ExitFromGeometry : Prop :=
  ∀ (U A : Window) (z : ℂ), exitWindow A (around U z) →
    ∃ κ : OpenPath → Curve, Measurable κ ∧ ∀ (p : Seed) (g : Ray), N25_1Fin.Rg p (around U z) g →
      κ (Ray.geometry U z g) = (Ray.stop (around U z) A g).exitPath A

/-- **Determination.** One map reads the additional rays of all samples. -/
def Determination : Prop :=
  ∀ (U : Window) (m : ℂ → ℝ) (k θ : ℝ) (z w : ℕ → ℂ),
    ∃ f : (ℕ → OpenPath) → (ℕ → OpenPath), Measurable f ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (a : TreeSample U Ω), a.valid P m k θ z w →
        ∀ᵐ x ∂P, f (a.observedAt z x) = a.additional w x

/-! ### Heights -/

/-- The integer at the exit from the centred window `A`. -/
def idxAt (U A : Window) (z : ℂ) (g : Ray) : ℤ :=
  (Ray.stop (around U z) A g).index ((Ray.stop (around U z) A g).exitTime A)

/-- Two samples of the ray from one seed with the same geometry. -/
structure SeedPair {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (U : Window) (m : ℂ → ℝ) (k θ : ℝ) (z : ℂ)
    (h₁ h₂ : Ω → Fld U) (γ₁ γ₂ : Ω → Ray) : Prop where
  prob : IsProbabilityMeasure P
  mean : properMean U m
  flow : flowing k
  aem₁ : AEMeasurable h₁ P
  aem₂ : AEMeasurable h₂ P
  one : RaySample (.proper U m) (sd k) P z θ h₁ γ₁
  two : RaySample (.proper U m) (sd k) P z θ h₂ γ₂
  same : ∀ᵐ x ∂P, Ray.geometry U z (γ₁ x) = Ray.geometry U z (γ₂ x)

/-- The size of the error on an annulus test. -/
def err (q : LQGMetric.TestC) : ℝ := Real.sqrt ((2 * π) ^ 3 * N26_3Fin.wsq q 0)

/-- **One seed.** On a test of mass one in an annulus about the seed inside `A`, the difference of the fields is the
period times the difference of the integers at the exit from `A`, up to the factor `u` near one and the remainder `R`. -/
def OneSeed : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (U : Window) (m : ℂ → ℝ) (k θ : ℝ) (z : ℂ)
    (h₁ h₂ : Ω → Fld U) (γ₁ γ₂ : Ω → Ray), SeedPair P U m k θ z h₁ h₂ γ₁ γ₂ →
    ∀ A O : Window, exitWindow A (around U z) → exitWindow O (around U z) → insideCompactly A O →
    ∀ g : ℂ → ℝ, plateau (closure (points O)) (around U z) g 1 →
    ∀ (q : LQGMetric.TestC) (a b : ℝ), 0 < a → tsupport (q : ℂ → ℝ) ⊆ {w | ‖w‖ ∈ Ioo a b} →
      closedBall 0 b ⊆ points A → ∫ w, q w = 1 → ∀ t : Test U, (∀ w, t (w + z) = q w) →
      ∃ u R : Ω → ℝ, AEMeasurable R P ∧ eLpNorm R 2 P ≤ ENNReal.ofReal (2 * err q) ∧
        ∀ᵐ x ∂P, |u x - 1| ≤ err q * Real.sqrt (energy univ g) ∧
          (h₁ x - h₂ x) t = period k * ((idxAt U A z (γ₁ x) - idxAt U A z (γ₂ x) : ℤ) : ℝ) * u x + R x

/-- **The difference of the integers does not depend on the window.** -/
def SameIndex : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (U : Window) (m : ℂ → ℝ) (k θ : ℝ) (z : ℂ)
    (h₁ h₂ : Ω → Fld U) (γ₁ γ₂ : Ω → Ray), SeedPair P U m k θ z h₁ h₂ γ₁ γ₂ →
    ∀ A : Window, exitWindow A (around U z) →
      ∀ᵐ x ∂P, idxAt U A z (γ₁ x) - idxAt U A z (γ₂ x) =
        Ray.indices (around U z) (γ₁ x) 0 - Ray.indices (around U z) (γ₂ x) 0

/-- **Heights on discs.** -/
def DiscHeights : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (U : Window) (m : ℂ → ℝ) (k θ : ℝ) (z w : ℕ → ℂ)
    (a b : TreeSample U Ω), a.valid P m k θ z w → b.valid P m k θ z w → range w = dyadicSeeds U →
    (∀ᵐ x ∂P, a.additional w x = b.additional w x) → ∀ᵐ x ∂P, a.heightTest b w k x

/-! ### The assembly -/

section

variable {Ω : Type} [MeasurableSpace Ω] {U : Window} {P : Measure Ω} {m : ℂ → ℝ} {k θ : ℝ} {z w : ℕ → ℂ}

/-- The geometries of a family of rays over one field are measurable. -/
theorem aem_geometries {h : Ω → Fld U} {γ : Ω → ℕ → Ray} (hs : SameField (.proper U m) k P z (fun _ => θ) h γ) :
    AEMeasurable (fun x => geometries U z (γ x)) P := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  exact aemeasurable_pi_iff.2 fun i => aem_geometry (b := .proper U m) h1 h2 h3 h4 (h5 i)

/-- **The frozen statement from determination and the heights on discs.** -/
theorem n31_3_of_steps (hD : Determination) (hH : DiscHeights) (P : Measure Ω) (m : ℂ → ℝ) (k θ : ℝ) (z w : ℕ → ℂ)
    (a : TreeSample U Ω) (ha : a.valid P m k θ z w) :
    Recovers P (a.observedAt z) (a.additional w) ∧
    (range w = dyadicSeeds U → ∀ b : TreeSample U Ω, b.valid P m k θ z w →
      a.observedAt z =ᵐ[P] b.observedAt z → ∀ᵐ x ∂P, a.heightTest b w k x) := by
  obtain ⟨f, hf, hfa⟩ := hD U m k θ z w
  have h1 := hfa P a ha
  refine ⟨⟨aem_geometries ha.2.2.1, f, hf, h1⟩, fun hw b hb hab => ?_⟩
  refine hH P U m k θ z w a b ha hb hw ?_
  have h2 := hfa P b hb
  filter_upwards [h1, h2, hab] with x h1 h2 h3
  rw [← h1, ← h2, h3]

end

end IGBlueprint.Lib.N31_3Fin
