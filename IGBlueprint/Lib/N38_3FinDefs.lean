import IGBlueprint.S38CircleData
import IGBlueprint.Lib.ExtMillerWuFollow
import IGBlueprint.Lib.ExtMillerWuSw
import IGBlueprint.Lib.RadialChordal

/-!
# Node 38.3: the steps

The disk process with its force at the gap `2π` is read, up to the time at which a rational point of the circle is swallowed,
in a half-plane chart. There the driver is `-w`, where `w = cD K ρ f` is the driver of a one-force process with the force at
`0⁺`, and the gap to the force is `u = cT K ρ f`. So the forced first visits are the visits of `(0, ∞)` by the trace of `w`, and
the unforced ones are its visits of `(-∞, 0)`.

* `RadStep`: the windows, for any almost sure property of the pair `(w, u)`.
* `AliveStep`: a circle point off the trace in the closure of the domain has not been swallowed (deterministic).
* `NoHitStep`: no collision for `avoid K ≤ ρ`.
* `ChordStep`: the visits of the two half-lines by the chordal process, from
  - `OwnStep`: the points hit on the side of the force (Miller–Wu, at every scale);
  - `FullStep`: all points are hit for `8 ≤ K` and weight zero;
  - `UpCopy`, `LowCopy`: the points hit on the other side are copies of those of the process without force (restart at a zero);
  - `GermStep`: trace, path data, and points swallowed at once;
  - `HitStep`, `SideStep`, `DoubleStep`: deterministic facts on traces.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.ExtMillerWu (Pth Hs cD cT cDr)
open IGBlueprint.Lib.SW (IsWindow chordDriver)
open IGBlueprint.Lib.RadialChordal (MarkFlow)

/-- The dimension of the points hit on a side with own weight `ρ`. -/
def dd (K ρ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (forcedDim K ρ)

/-- The property `p` holds almost surely for the driver of the process with one force of weight `σ` at `0⁺`. -/
def Pure (κ σ : ℝ) (p : (ℝ → ℝ) → Prop) : Prop :=
  ∀ ν : Measure CPath, IsBrownianReal canonBM ν → ∀ᵐ f ∂ν, p (cDr κ σ f)

/-- The same for the pair of the driver and the gap to the force. -/
def Pair (κ σ : ℝ) (p : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) → Prop) : Prop :=
  ∀ ν : Measure CPath, IsBrownianReal canonBM ν → ∀ᵐ f ∂ν, p (cD κ σ f) (cT κ σ f)

/-- The real points visited up to `T`. -/
def seen (η : ℝ≥0 → ℂ) (T : ℝ≥0) : Set ℝ := {x | ∃ t ≤ T, η t = x}

/-- What is used of the chordal process: `w` is the driver, `u` the gap to the force at `0⁺`. -/
def Chord (K ρ : ℝ) (w u : ℝ≥0 → ℝ) : Prop :=
  ∃ η : ℝ≥0 → ℂ, IsGeneratingTrace w ⊤ η ∧ Continuous w ∧
    (∀ t : ℝ≥0, 0 < t → ∀ x : ℝ, η t = x → (∀ s < t, η s ≠ x) → (0 < x ∧ u t = 0) ∨ (x < 0 ∧ u t ≠ 0)) ∧
    (ρ < avoid K → (∀ T, dimH (seen η T ∩ Ioi 0) ≤ dd K ρ) ∧ ∀ T > 0, dd K ρ ≤ dimH (seen η T ∩ Ioi 0)) ∧
    (K < 8 → (∀ T, dimH (seen η T ∩ Iio 0) ≤ dd K 0) ∧ ∀ T > 0, dd K 0 ≤ dimH (seen η T ∩ Iio 0)) ∧
    (8 ≤ K → ∀ T > 0, ∃ a b : ℝ, a < b ∧ b < 0 ∧ Icc a b ⊆ seen η T ∧
      ∃ x ∈ Icc a b, ∃ s t : ℝ≥0, s < t ∧ t ≤ T ∧ η s = x ∧ η t = x)

/-- **The chordal process.** -/
def ChordStep : Prop := ∀ K ρ : ℝ, 4 < K → crit K < ρ → Pair K ρ (Chord K ρ)

/-- **The windows of the disk process**, seen from a rational point of the circle. -/
def RadStep : Prop := ∀ K ρ μ w : ℝ, 0 < K → -2 < ρ → ∀ p, Pair K ρ p →
  ∀ᵐ r ∂OneRadial K ρ μ w fullTurn, ∀ (a T : ℚ) (θ : ℝ → ℝ), 0 < T → θ 0 = a → MarkFlow r.W T θ →
    (∀ s ∈ Icc (0 : ℝ) T, Real.sin ((θ s - r.W s.toNNReal) / 2) ≠ 0) →
    ∃ (A C c : ℝ → ℝ) (W₀ U₀ : ℝ≥0 → ℝ), IsWindow r.W T θ A C c ∧ chordDriver A C θ r.W c T 0 = 0 ∧ p W₀ U₀ ∧
      (∀ v : ℝ≥0, (v : ℝ) ≤ c T → W₀ v = -chordDriver A C θ r.W c T v) ∧
      ∀ t : ℝ≥0, (t : ℝ) ≤ T → (U₀ (c t).toNNReal = 0 ↔ r.oneGap t = 0 ∨ r.oneGap t = fullTurn)

/-- **A circle point off the trace on the boundary of the domain has not been swallowed.** -/
def AliveStep : Prop := ∀ W : Angle, Continuous W → (∀ t, diskGenerated W t) → Continuous (radialTip W) →
  ∀ (s : ℝ≥0) (a : ℝ), (∀ u ≤ s, radialTip W u ≠ cis a) → cis a ∈ closure (radialDomain W s) →
    ∃ θ : ℝ → ℝ, θ 0 = a ∧ MarkFlow W s θ ∧ ∀ x ∈ Icc (0 : ℝ) s, Real.sin ((θ x - W x.toNNReal) / 2) ≠ 0

/-- **No collision after the start.** -/
def NoHitStep : Prop := ∀ q ρ μ w : ℝ, 0 < q → -2 < ρ → avoid q ≤ ρ →
  ∀ᵐ r ∂OneRadial q ρ μ w fullTurn, ∀ t > 0, r.oneGap t ≠ 0 ∧ r.oneGap t ≠ fullTurn

/-- **The points hit on the side of the force.** -/
def OwnStep : Prop := ∀ κ σ : ℝ, 0 < κ → -2 < σ → crit κ < σ → σ < avoid κ →
  Pure κ σ fun w => dimH (Hs w) ≤ dd κ σ ∧ ∀ e > 0, dd κ σ ≤ dimH (Hs w ∩ Iio e)

/-- **All points are hit.** -/
def FullStep : Prop := ∀ κ : ℝ, 8 ≤ κ → Pure κ 0 fun w => Ioi 0 ⊆ Hs w

/-- **The other side, from above.** -/
def UpCopy : Prop := ∀ K ρ : ℝ, 4 < K → -2 < ρ → ∀ p, Pure K 0 p → Pure K ρ fun w =>
  ∃ (C : Set ℝ) (E : ℕ → Set ℝ), C.Countable ∧ Hs (fun s => -w s) ⊆ C ∪ ⋃ n, E n ∧
    ∀ n, ∃ d, p d ∧ dimH (E n) ≤ dimH (Hs d)

/-- **The other side, from below.** -/
def LowCopy : Prop := ∀ K ρ : ℝ, 4 < K → -2 < ρ → ∀ p, Pure K 0 p → Pure K ρ fun w =>
  ∀ e > 0, ∃ d, p d ∧ ∃ (r₀ r₁ e' : ℝ) (φ : ℝ → ℝ), 0 ≤ r₀ ∧ r₀ < r₁ ∧ r₁ ≤ e ∧ 0 < e' ∧
    StrictMonoOn φ (Ioo r₀ r₁) ∧ LipschitzOnWith 1 φ (Ioo r₀ r₁) ∧ Ioo 0 e' ⊆ φ '' Ioo r₀ r₁ ∧
    ∀ x ∈ Ioo r₀ r₁, φ x ∈ Hs d → x ∈ Hs (fun s => -w s)

/-- **Trace, path data, and points swallowed at once.** -/
def GermStep : Prop := ∀ K ρ : ℝ, 4 < K → -2 < ρ → ∀ ν : Measure CPath, IsBrownianReal canonBM ν → ∀ᵐ f ∂ν,
  (∃ η, IsGeneratingTrace (cD K ρ f) ⊤ η) ∧ Continuous (cD K ρ f) ∧ cD K ρ f 0 = 0 ∧
  (∃ V, Pth (cDr K ρ f) (fun s => cT K ρ f s.toNNReal) V) ∧
  (∀ t : ℝ≥0, 0 < t → ∃ x : ℝ, 0 < x ∧ ¬ Alive (fun s => -cDr K ρ f s) x t) ∧
  (ρ < avoid K → ∀ t : ℝ≥0, 0 < t → ∃ x : ℝ, 0 < x ∧ ¬ Alive (cDr K ρ f) x t)

/-- **The points hit, read from the flow.** -/
def HitStep : Prop := ∀ (w : ℝ≥0 → ℝ) (η : ℝ≥0 → ℂ), Continuous w → w 0 = 0 → IsGeneratingTrace w ⊤ η →
  (∀ (x : ℝ) (t : ℝ≥0), 0 < x → η t = x → x ∈ Hs fun s => w s.toNNReal) ∧
  ∀ (x e : ℝ) (T : ℝ≥0), x ∈ Hs (fun s => w s.toNNReal) → x < e → ¬ Alive (fun s => w s.toNNReal) e T → x ∈ seen η T

/-- **The side of a first visit.** -/
def SideStep : Prop := ∀ (w T : ℝ≥0 → ℝ) (V : ℝ → ℝ) (η : ℝ≥0 → ℂ), Continuous w → w 0 = 0 → IsGeneratingTrace w ⊤ η →
  Pth (fun s => w s.toNNReal) (fun s => T s.toNNReal) V → ∀ t : ℝ≥0, 0 < t → ∀ x : ℝ, η t = x →
    (∀ s < t, η s ≠ x) → (0 < x ∧ T t = 0) ∨ (x < 0 ∧ T t ≠ 0)

/-- **A segment covered by the trace contains a double point.** -/
def DoubleStep : Prop := ∀ (w : ℝ≥0 → ℝ) (η : ℝ≥0 → ℂ), Continuous w → w 0 = 0 → IsGeneratingTrace w ⊤ η →
  ∀ (a b : ℝ) (T : ℝ≥0), a < b → Icc a b ⊆ seen η T →
    ∃ x ∈ Icc a b, ∃ s t : ℝ≥0, s < t ∧ t ≤ T ∧ η s = x ∧ η t = x

end IGBlueprint.Lib.N38_3Fin
