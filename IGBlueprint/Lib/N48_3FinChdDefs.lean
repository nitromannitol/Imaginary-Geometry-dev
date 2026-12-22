import IGBlueprint.Lib.N48_3FinAsm
import IGBlueprint.Lib.N29_4Fin
import IGBlueprint.Lib.N29_8FinSamp

/-!
# Node 48.3, `ChordStep`: definitions and sub-steps

`Follows a x τ`: the half path `x` is the curve `a` before the pole, in the clock `τ`. `Obs`: a half path along the reversed graph and a
right-continuous filtration, whose events before the visit of a label are read from the piece up to this visit. `Lab`: at the labels the
characters of the field given the past are Gaussian with the force mean of the critical pair, with a real mark `W` and an integer `n`,
and the field in the exterior is independent of the past up to its harmonic part.

* `PathStep`: `Obs` exists. `KernStep`: the kernels of 48.2 give `Lab`.
* `DriveStep`: the marks extend continuously in the capacity (opposite colors do not meet, 31.5).
* `StageStep`: hence the half path collapses onto a stage which with the field has the coupled law (29.4).
* `CurveStep`: collapse of a half path is collapse of the curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_1Fin (pairG)

/-- The half path `x` is the curve `a` before the pole, in the clock `τ`. -/
structure Follows (a : Curve) (x : HalfPath) (τ : ℝ≥0 → ℝ) : Prop where
  valid : x.valid
  mono : StrictMono τ
  cont : Continuous τ
  zero : τ 0 = 0
  range : range τ = Ico 0 1
  run : ∀ t, a.run (τ t) = pt (x.η t)

/-- The piece of the reversed graph up to the label `i`. -/
abbrev cutAt (K : ℝ) (G : HGraph) (z : SeedList) (i : ℕ) (g : HField) : Curve := (pairG K G g).byLabel (z i)

/-- **A half path along the reversed graph, with its filtration.** `T i` is the time of the label `i`. -/
structure Obs (K : ℝ) (G : HGraph) (z : SeedList) (X : HField → HalfPath) (τ : HField → ℝ≥0 → ℝ) (T : ℕ → HField → ℝ≥0)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace HField)) : Prop where
  rc : F.IsRightContinuous
  adapted : ∀ t, Measurable[F t] fun g => (X g).η t
  path : ∀ᵐ g ∂JJ K, Follows (pairG K G g) (X g) (τ g) ∧ ∀ i, τ g (T i g) = (pairG K G g).firstTime {pt (z i)}
  time : ∀ i, Recovers (JJ K) (cutAt K G z i) (T i)
  mem : ∀ t (A : Set HField), MeasurableSet[F t] A ↔ MeasurableSet A ∧ ∀ i, Known (JJ K) (observed (cutAt K G z i)) (A ∩ {g | t < T i g})

/-- The constant of the critical pair. -/
abbrev bb (K : ℝ) : ℝ := N29_8Fin.bR K (criticalPair K)

/-- `colorOn` for the half path at the time `t`. -/
def Colored (K : ℝ) (x : HalfPath) (t : ℝ≥0) (W : ℝ) (g : HField) (z : SeedList) (s : Side) : Prop :=
  let k := dual K
  let b := (criticalPair K).unsigned K
  ∀ u v : ℝ, u ∈ uIcc W (x.edge s t) → v ∈ uIcc W (x.edge s t) → 0 < s.sign*(v-u) →
    let a := (linePiece u v).map (x.f t)
    (a.trace ⊆ frontier half → a.trace ⊆ closure s.physicalRay) ∧
    (a.trace ⊆ half → ∀ p ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo p 1,
      ∃ i n, let Y := halfRay k s.θ b (z i) (-g)
             ∃ r ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ioc r 1, (Ray.geometry hWin (z i) Y n).part r t = a.part p q)

/-- **The kernels at the labels**, in the half path. -/
structure Lab (K : ℝ) (G : HGraph) (z : SeedList) (X : HField → HalfPath) (T : ℕ → HField → ℝ≥0) (W : ℕ → HField → ℝ)
    (n : ℕ → HField → ℤ) : Prop where
  read : ∀ i, Recovers (JJ K) (cutAt K G z i) fun g => (W i g, n i g)
  mem : ∀ᵐ g ∂JJ K, ∀ i, W i g ∈ Icc ((X g).edge .left (T i g)) ((X g).edge .right (T i g))
  law : ∀ i (φ : HTest), ∀ᵐ g ∂JJ K, (X g).survives φ (T i g) →
    (JJ K)[fun g : HField => cis (g φ) | readSigma (JJ K) (cutAt K G z i)] g =
      charGaussian (∫ y, (X g).forceMean K (criticalPair K) (bb K) (T i g) (W i g) (n i g * (K-4)) y * φ y)
        (greenCov ((X g).exterior (T i g)) φ φ)
  proj : ∀ i, ProjectionTest (JJ K) (readSigma (JJ K) fun g => (cutAt K G z i g, (cutAt K G z i g).swept g)) id ((criticalPair K).mean K)
    fun g => (X g).exterior (T i g)
  color : ∀ᵐ g ∂JJ K, ∀ i s, Colored K (X g) (T i g) (W i g) g z s

/-- The marks extend continuously in the capacity. -/
def Driven (K : ℝ) (X : HField → HalfPath) (T : ℕ → HField → ℝ≥0) (W : ℕ → HField → ℝ) : Prop :=
  ∀ᵐ g ∂JJ K, ∃ Y : ℝ≥0 → ℝ, (X g).capContinuous Y ∧ ∀ i, Y (T i g) = W i g

/-! ### The sub-steps -/

/-- **The half path and its filtration.** -/
def PathStep : Prop := ∀ K G z, narrow K → Fill K G → inHalf z → (∀ᵐ g ∂JJ K, (pairG K G g).denseVisits z) →
  (∀ᵐ g ∂JJ K, (pairG K G g).times pole = {1}) → ∃ X τ T F, Obs K G z X τ T F

/-- **The kernels in the half path.** -/
def KernStep : Prop := ∀ K G z X τ T F, narrow K → Fill K G → labelsG K G z → (∀ᵐ g ∂JJ K, (pairG K G g).times pole = {1}) →
  Obs K G z X τ T F → ∃ W n, Lab K G z X T W n

/-- **The marks are continuous in the capacity.** -/
def DriveStep : Prop := ∀ K G z X τ T F W n, narrow K → inHalf z → (∀ᵐ g ∂JJ K, (pairG K G g).denseVisits z) →
  Obs K G z X τ T F → Lab K G z X T W n → Driven K X T W

/-- **The half path is the coupled stage of its field.** -/
def StageStep : Prop := ∀ K G z X τ T F W n, narrow K → Fill K G → inHalf z → (∀ᵐ g ∂JJ K, (pairG K G g).denseVisits z) →
  Obs K G z X τ T F → Lab K G z X T W n → Driven K X T W →
  ∃ Y : HField → Stage, HasLawOn (JJ K) (fun g => (Y g, g)) (coupled K (criticalPair K)) ∧
    ∀ᵐ g ∂JJ K, (X g).collapse (Y g) ∧ (Y g).generated

/-- **From the half path to the curve.** -/
def CurveStep : Prop := ∀ (a : Curve) (x : HalfPath) (τ : ℝ≥0 → ℝ) (Y : Stage), Follows a x τ → a.finish = pole →
  a.times pole = {1} → x.collapse Y → Y.generated → ∃ T, a.collapse half pole Y.path T

/-- **`ChordStep` from the sub-steps.** -/
theorem chordStep_of (h1 : PathStep) (h2 : KernStep) (h3 : DriveStep) (h4 : StageStep) (h5 : CurveStep) : ChordStep := by
  intro K G z hK hG hz hp
  obtain ⟨X, τ, T, F, hO⟩ := h1 K G z hK hG hz.1 hz.2.1 hp
  obtain ⟨W, n, hL⟩ := h2 K G z X τ T F hK hG hz hp hO
  have hD := h3 K G z X τ T F W n hK hz.1 hz.2.1 hO hL
  obtain ⟨Y, hY, hc⟩ := h4 K G z X τ T F W n hK hG hz.1 hz.2.1 hO hL hD
  have h0 : 0 < K := by linarith [hK.1]
  have hF := N15_6.fieldGraph_graphPath h0 (N3_2.ordered_adj (crit K) (crit K))
  have hg : ∀ᵐ g ∂JJ K, graphPath K (criticalPair K) g = (Y g).path := by
    have h6 := hF.2
    unfold paired at h6
    have h7 := ae_of_ae_map (N4_1.aemeasurable_pathPair h0 (N3_2.ordered_adj (crit K) (crit K))) h6
    rw [← show _ = coupled K (Word.adjacent (crit K) (crit K)) from hY.2] at h7
    exact ae_of_ae_map hY.1 h7
  filter_upwards [hO.path, hp, hc, hg, pair_ae hK hG] with g a1 a2 a3 a4 a5
  rw [a4]
  exact h5 _ _ _ _ a1.1 a5.2.1 a2 a3.1 a3.2

end IGBlueprint.Lib.N48_3Fin
