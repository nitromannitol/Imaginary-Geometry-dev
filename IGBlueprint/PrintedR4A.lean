import IGBlueprint.Meetings
import IGBlueprint.Traversals
import IGBlueprint.RayFamilies
import IGBlueprint.Boundary
import IGBlueprint.S28Graph
import IGBlueprint.S29Off

/-!
# The line of `h - α arg(· - z) - β log |· - z|` from a point of the real line

The definitions and the two inputs of the covering; the theorems are in `Lib`. `κ < 4`.

**The class of data.** `h` is the regular field, with mean `mirrorMean b α β z`: the harmonic
extension of the step data `b` plus `-α arg(· - conj z) + β log |· - conj z|`. So the full field
`h - α arg(· - z) - β log |· - z|` has boundary values `b` on the real line: it is `h_b + G` with `G`
equal to zero there.

**Named gap: the other fixed boundary data.** The print allows any fixed boundary data. When the full
field does not have piecewise constant data near the start (in particular when the regular field has
step data, the class of the earlier rows for this field) the line from the real point is **not** here.

**Named gap: the times where the line touches the real line.** Covering and crossing bounds are
stated only on compact time intervals on which the line is off the real line. Nothing is said about an
interval that contains a touch. So a self-crossing whose loop touches the real line on its way (its two
passages lie on different stretches off the real line) is not counted, and the crossings with the line
from `z` are bounded on each stretch, not in total.

**How the line goes on.** `SingularLine` follows it until `ζ`, when `z` is cut off from infinity (in
particular when it reaches `z`). Before `ζ` it does not cross itself. It can close a loop around `z`
off the real line only for `-χ < α < -χ/2`. It then crosses its own path at the closing point and goes
on outside the loop; it does not go on towards `z` inside it. The continued line is typed without
naming a domain (`GoesOn`): each compact stretch off the real line is a piece of a line from a regular
point off `z`. It ends at `z` or on the real line, or goes to infinity, and the self-crossing bound is
stated for it. (The figure of the print for the line of `h + α arg(· - z)` towards `z` has the other
sign of the singularity from the field here.)

**Named gap: ends on the real line.** A finite end of the continued line is at `z` or on the real
line. Whether a line which reaches the real line there could go on is not said.

**Existence is a coupling.** As the print states its existence theorem, `singular_line_exists` and
`singular_line_goes_on` say that some probability space carries a field of the given law and a line
with the coupling. They do not say this for every space carrying such a field, and `goes_on` speaks of
the line it builds, not of every singular line. The crossing bounds are stated for every singular line
of every such field.

**Open, typed and not proved here.** `SingularLineUnique`: the law of the line is the same in every
coupling. `SingularLineDetermined`: the line is a function of the field.

**Named input.** `SingularLineToInfinity`: if `z` is never cut off, the line goes to infinity.
`singular_line_goes_on` assumes it. The print has this for whole-plane and radial lines and quotes it
for ordinary boundary lines; for a boundary line with an interior singularity we found no statement.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Classical NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV

/-- The part of the mean of the regular field which makes the full field have the data of `b`. -/
def mirrorPart (α β : ℝ) (z w : ℂ) : ℝ :=
  -α * (w - conj z).arg + β * Real.log ‖w - conj z‖

/-- The mean of the regular field. -/
def mirrorMean (b : Steps) (α β : ℝ) (z : ℂ) : ℂ → ℝ := fun w => b.mean w + mirrorPart α β z w

/-- The logarithm of `(f_t w - f_t z) / (w - z)` off the hull, vanishing at infinity. -/
def quotLog (W : ℝ → ℝ) (t : ℝ) (z : ℂ) : ℂ → ℂ :=
  Classical.epsilon fun L =>
    DifferentiableOn ℂ L (QuantumZipper.H \ QuantumZipper.fwdHull W t) ∧
    Tendsto L (cocompact ℂ ⊓ 𝓟 (QuantumZipper.H \ QuantumZipper.fwdHull W t)) (𝓝 0) ∧
    ∀ w ∈ QuantumZipper.H \ QuantumZipper.fwdHull W t, w ≠ z →
      Complex.exp (L w) = (QuantumZipper.fwdMap W t w - QuantumZipper.fwdMap W t z) / (w - z)

/-- The mean of the regular field given the line up to time `t`. `u` is the harmonic extension of
the flow line data at time `t`; the other terms carry the singularity, moved by the Loewner map. At
`t = 0` it is `u + mirrorPart`. -/
def singularMean (κ α β : ℝ) (W : ℝ → ℝ) (t : ℝ) (u : ℂ → ℝ) (z w : ℂ) : ℝ :=
  InteractingSLE.couplingMean κ W t u w
    - α * (quotLog W t z w).im - β * (quotLog W t z w).re
    - α * (QuantumZipper.fwdMap W t w - conj (QuantumZipper.fwdMap W t z)).arg
    + β * Real.log ‖QuantumZipper.fwdMap W t w - conj (QuantumZipper.fwdMap W t z)‖

/-- The pathwise conditions on the driving function and the force points: those of
`InteractingSLE.IsIntegratedSLEPath` without the equation for `w`, which now has a further drift, and
with a lifetime which also ends when `z` is cut off. -/
def SingularPath {nL nR : ℕ} (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ)
    (ρR : Fin nR → ℝ) (z : ℂ) (w : ℝ≥0 → ℝ) (vL : Fin nL → ℝ≥0 → ℝ) (vR : Fin nR → ℝ≥0 → ℝ)
    (ζ : ℝ≥0∞) : Prop :=
  w 0 = 0 ∧ (∀ i, vL i 0 = xL i) ∧ (∀ i, vR i 0 = xR i) ∧
  ContinuousOn w {t | (t : ℝ≥0∞) < ζ} ∧
  (∀ i, ContinuousOn (vL i) {t | (t : ℝ≥0∞) < ζ}) ∧
  (∀ i, ContinuousOn (vR i) {t | (t : ℝ≥0∞) < ζ}) ∧
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
    (Antitone fun i => vL i t) ∧ (∀ i, vL i t ≤ w t) ∧ (∀ i, w t ≤ vR i t) ∧
      (Monotone fun i => vR i t)) ∧
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
    (∀ i, IntervalIntegrable (fun s : ℝ => (w s.toNNReal - vL i s.toNNReal)⁻¹) volume 0 t ∧
      vL i t = xL i + ∫ s in (0 : ℝ)..t, 2 / (vL i s.toNNReal - w s.toNNReal)) ∧
    (∀ i, IntervalIntegrable (fun s : ℝ => (w s.toNNReal - vR i s.toNNReal)⁻¹) volume 0 t ∧
      vR i t = xR i + ∫ s in (0 : ℝ)..t, 2 / (vR i s.toNNReal - w s.toNNReal))) ∧
  (∀ i, volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ζ ∧ w s.toNNReal = vL i s.toNNReal} = 0) ∧
  (∀ i, volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < ζ ∧ w s.toNNReal = vR i s.toNNReal} = 0) ∧
  (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ →
    ¬ InteractingSLE.ForceWord.ThresholdCondition ρL ρR (w t) (fun i => vL i t) (fun i => vR i t) ∧
      z ∉ QuantumZipper.fwdHull (fun s : ℝ => w s.toNNReal) t) ∧
  (ζ = 0 → InteractingSLE.ForceWord.ThresholdCondition ρL ρR 0 xL xR) ∧
  ∀ T : ℝ≥0, 0 < T → (T : ℝ≥0∞) = ζ →
    Tendsto (fun t : ℝ => (QuantumZipper.fwdMap (fun s : ℝ => w s.toNNReal) t z).im)
      (𝓝[<] (T : ℝ)) (𝓝 0) ∨
    ∀ (w₀ : ℝ) (vL₀ : Fin nL → ℝ) (vR₀ : Fin nR → ℝ),
      Tendsto (fun t => (w t, fun i => vL i t, fun i => vR i t)) (𝓝[<] T) (𝓝 (w₀, vL₀, vR₀)) →
      InteractingSLE.ForceWord.ThresholdCondition ρL ρR w₀ vL₀ vR₀

/-- `η`, with lifetime `ζ`, is the line of angle `θ` from the real point `x` of the field with
regular part `h`: it is generated by a driving function, and at every stopping time before `ζ` the
field given the line has the mean `singularMean` and the covariance of the zero boundary field off
the hull. -/
def SingularLine (κ α β : ℝ) (b : Steps) (x θ : ℝ) (z : ℂ) {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (h : Ω → HField) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) : Prop :=
  let xL := InteractingSLE.flowLineXL b.value b.changes x
  let xR := InteractingSLE.flowLineXR b.value b.changes x
  let ρL := InteractingSLE.flowLineRhoL κ b.value b.changes x θ
  let ρR := InteractingSLE.flowLineRhoR κ b.value b.changes x θ
  ∃ (h' : Ω → HField) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ)
    (VR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ),
    (∀ ω, InteractingSLE.IsTranslateAddConst x (θ * QuantumZipper.chiC κ) (h ω) (h' ω)) ∧
    Measurable h' ∧
    (∀ᵐ ω ∂P,
      SingularPath xL xR ρL ρR (z - x) (fun t => W t ω) (fun i t => VL i t ω)
        (fun i t => VR i t ω) (ζ ω) ∧
      InteractingSLE.IsGeneratingTrace (fun t => W t ω) (ζ ω) (fun t => η ω t - x)) ∧
    ∃ hX : InteractingSLE.IsMeasurableKilledDriving W VL VR ζ,
      ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime (InteractingSLE.drivingFiltration P hX) τ),
        (∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω) →
        InteractingSLE.IsLocalSet (fun ω => QuantumZipper.fwdHull (fun s : ℝ => W s.toNNReal ω)
            ((τ ω).untopD 0 : ℝ≥0)) h' P ∧
          ∀ u : Ω → ℂ → ℝ,
            (∀ ω, InteractingSLE.IsBoundedHarmonicExtension
                (InteractingSLE.forceBoundaryData κ ρL ρR
                  (fun i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
                  (fun i => VR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω))
                (InteractingSLE.forceJumpSet
                  (fun i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
                  (fun i => VR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω))
                (u ω)) →
            ∀ φ : LQGMetric.TestOn InteractingSLE.upperHalfPlaneOpens, ∀ᵐ ω ∂P,
              Disjoint (tsupport φ) (QuantumZipper.fwdHull (fun s : ℝ => W s.toNNReal ω)
                  ((τ ω).untopD 0 : ℝ≥0)) →
                condExp hτ.measurableSpace P
                    (fun ω' => Complex.exp (Complex.I * (h' ω' φ : ℂ))) ω =
                  Complex.exp (Complex.I * ((∫ w, singularMean κ α β
                      (fun s : ℝ => W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0) (u ω) (z - x) w
                        * φ w : ℝ) : ℂ) -
                    (((1 / 2 : ℝ) * InteractingSLE.loewnerGreenEnergy (fun s : ℝ => W s.toNNReal ω)
                      ((τ ω).untopD 0 : ℝ≥0) φ : ℝ) : ℂ))

/-- **Open: uniqueness in law.** The finite dimensional laws of the line before `ζ` are the same in
every coupling. -/
def SingularLineUnique (k α β x θ : ℝ) (z : ℂ) (b : Steps) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (h' : Ω' → HField)
    (η' : Ω' → ℝ≥0 → ℂ) (ζ' : Ω' → ℝ≥0∞),
    Measurable h → HasLawOn P h (gffLaw hWin (mirrorMean b α β z)) →
    Measurable h' → HasLawOn P' h' (gffLaw hWin (mirrorMean b α β z)) →
    SingularLine k α β b x θ z P h η ζ → SingularLine k α β b x θ z P' h' η' ζ' →
    ∀ (n : ℕ) (t : Fin n → ℝ≥0) (A : Set (Fin n → ℂ)), MeasurableSet A →
      P {ω | (∀ i, (t i : ℝ≥0∞) < ζ ω) ∧ (fun i => η ω (t i)) ∈ A} =
        P' {ω | (∀ i, (t i : ℝ≥0∞) < ζ' ω) ∧ (fun i => η' ω (t i)) ∈ A}

/-- **Open: the field determines the line.** One measurable function of the field gives the line and
its lifetime in every coupling. -/
def SingularLineDetermined (k α β x θ : ℝ) (z : ℂ) (b : Steps) : Prop :=
  ∃ F : HField → (ℝ≥0 → ℂ) × ℝ≥0∞, Measurable F ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField)
      (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞),
      Measurable h → HasLawOn P h (gffLaw hWin (mirrorMean b α β z)) →
      SingularLine k α β b x θ z P h η ζ →
      ∀ᵐ ω ∂P, ζ ω = (F (h ω)).2 ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → η ω t = (F (h ω)).1 t

/-- **Named input**: a singular line which never cuts off `z` goes to infinity. -/
def SingularLineToInfinity (k α β x θ : ℝ) (z : ℂ) (b : Steps) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞),
    Measurable h → HasLawOn P h (gffLaw hWin (mirrorMean b α β z)) →
    SingularLine k α β b x θ z P h η ζ →
    ∀ᵐ ω ∂P, ζ ω = ⊤ → Tendsto (fun t => ‖η ω t‖) atTop atTop

/-- `ξ`, with lifetime `T`, is the line `η` of lifetime `ζ` continued. It equals `η` before `ζ`, it
is continuous, stays in the closed half plane and off `z`. A finite end is at `z` or on the real
line; if `T = ⊤` it tends to `z` or to infinity. Countably many regular starting points off `z`
suffice to cover it: every compact time interval before `T` on which it is off the real line runs
along one of the lines from them, of the same angle.
`B` is any passage with the positions of `ξ`, centred at `z`, on that interval. -/
def GoesOn (κ α β : ℝ) (b : Steps) (θ : ℝ) (z : ℂ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → HField) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) (ξ : Ω → ℝ≥0 → ℂ) (T : Ω → ℝ≥0∞) : Prop :=
  (∀ᵐ ω ∂P,
    ζ ω ≤ T ω ∧
    (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → ξ ω t = η ω t) ∧
    ContinuousOn (ξ ω) {t | (t : ℝ≥0∞) < T ω} ∧
    (∀ t : ℝ≥0, (t : ℝ≥0∞) < T ω → ξ ω t ≠ z ∧ 0 ≤ (ξ ω t).im) ∧
    (∀ S : ℝ≥0, 0 < S → (S : ℝ≥0∞) = T ω →
      Tendsto (ξ ω) (𝓝[<] S) (𝓝 z) ∨ ∃ y : ℝ, Tendsto (ξ ω) (𝓝[<] S) (𝓝 (y : ℂ))) ∧
    (T ω = ⊤ →
      Tendsto (ξ ω) atTop (𝓝 z) ∨ Tendsto (fun t => ‖ξ ω t‖) atTop atTop)) ∧
  let p := Seed.flow κ α β
  let V := around hWin z
  let moved : Background := .proper V (fun w => mirrorMean b α β z (w + z))
  ∃ u : ℕ → ℂ, (∀ i, Complex.exp (u i) ∈ points V) ∧
    ∀ᵐ ω ∂P,
      let C := fun i => (offGraph moved p (u i) (θ * chi κ) (moveField V z 0 (h ω))).passage
      ∀ (B : Passage) (s t : ℝ), 0 < s → s < t → ENNReal.ofReal t < T ω →
        (∀ q ∈ Icc s t, 0 < (ξ ω q.toNNReal).im) → Icc s t ⊆ B.I →
        (∀ q ∈ Icc s t, B.pos q = ξ ω q.toNNReal - z) →
        ∃ i s' t', s' < t' ∧ Icc s' t' ⊆ (C i).I ∧ B.piece s t = (C i).piece s' t'

/-!
## Two inputs of the covering

The covering needs a change of measure on a window, and there two facts about the interior lines.
Both follow from the library; they are proved here.
-/

theorem chi_pos_of_flowing {k : ℝ} (hk : flowing k) : 0 < chi k := by
  have h0 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have h2 : Real.sqrt k < 2 := by
    rw [Real.sqrt_lt' two_pos]; linarith [hk.2]
  have hs : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.1.le
  have : chi k = (4 - k) / (2 * Real.sqrt k) := by
    change 2 / Real.sqrt k - Real.sqrt k / 2 = _
    field_simp
    rw [Real.sq_sqrt hk.1.le]; ring
  rw [this]
  exact div_pos (by linarith [hk.2]) (by positivity)

/-- **Input 1: the interior lines are local.** The path of an ordinary line up to leaving `V` is a
function of the field on any larger window `O`. -/
theorem window_lines_local (k : ℝ) (hk : flowing k) (U V O : Window) (m : ℂ → ℝ)
    (hU : properData U m) (hV : exitWindow V U) (hO : exitWindow O U)
    (hVO : insideCompactly V O) : ExitGraph (.flow k 0 0) m V O U := by
  have h := n28_3 k 0 0 hk (by linarith [chi_pos_of_flowing hk])
  exact (h.2.2.2.2 U m hU).2 V O hV hO hVO

/-- **Input 2: the covering lines are read by ordinary lines on disks.** The line from a regular
start of the field with the singularity is, disk by disk, the ordinary line of the field with the
singular part added on a sheet (this is the content of `OffRay.continuation`). -/
theorem covering_lines_read (k α β : ℝ) (hk : flowing k) (hα : -chi k < α) (b : Background)
    (u : ℂ) (v : ℝ) (hb : b.fits (.flow k α β)) (h0 : 0 ∈ points b.U)
    (hu : Complex.exp u ∈ points b.U) :
    ∀ᵐ h ∂b.law, (offGraph b (.flow k α β) u v h).continuation (.flow k α β) u v h := by
  have hp : (Seed.flow k α β).good := (n28_3 k α β hk hα).1
  have h := n29_12 b (.flow k α β) u v hp hk.2 hb h0 hu
  exact h.1.2.mono fun _ hx => hx.1

end IGBlueprint.PrintedIV
