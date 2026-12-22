import IGBlueprint.Lib.N62_8FinDetAsmE
import IGBlueprint.Lib.N62_8FinDetMrk

/-!
# Node 62.8: `MergeStepE` in three pieces

* `CutStep`: the cap of 36.1, taken in a small window, in the coordinate of the stage (`Cut`): `T` is its chart, the
  cap starts at a landing `τ` of the stage, its flat side `d.s` lies on the free real line, the other flat side on the traced past.
* `GermStep`: the cap in the coordinate after the restart is a real conformal germ `G`, the two fields agree through it,
  and `Rigid` compares the two paths (`Germ`).
* `FollowStep`: the times of the two paths are put together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_8Fin

/-- The chart `f` of a cap in the coordinate of the stage: `d.F ∘ T = f`. -/
structure Cut (d : Receiver) (X : Stage) (w : Word) (q : ℝ) (f T : ℂ → ℂ) (τ : ℝ≥0) : Prop where
  land : X.landingEnd w d.s q τ
  foot : T 0 = X.η τ
  cont : ContinuousOn T (closure (halfDisk 2))
  inj : InjOn T (closure (halfDisk 2))
  diff : DifferentiableOn ℂ T (halfDisk 2)
  up : MapsTo T (halfDisk 2) (points d.cap)
  rim : ∀ z ∈ closure (halfDisk 2), pt (T z) ∈ d.rim
  coord : ∀ z ∈ closure (halfDisk 2), localCoord d.F (T z) = f z
  window : ∀ z ∈ closure (halfDisk 2), (T z).im = 0 → (T z).re ∉ w.marks ∧ 0 < d.s.sign * (T z).re
  wall : ∀ x ∈ d.s.ray, |x| ≤ 2 → (T x).im = 0 ∧ d.s.sign * (X.η τ).re < d.s.sign * (T x).re
  arc : ∀ x ∈ d.s.opp.ray, |x| ≤ 2 → T x ∈ X.η '' Iic τ
  off : ∀ z ∈ halfDisk 2, ∀ u ≤ τ, T z ≠ X.η u

/-- The path `c` and the restarted stage agree through a germ `G` with `X.zipChart τ ∘ G = T`, up to the radius `3 / 2`. -/
structure Germ (X : Stage) (T : ℂ → ℂ) (τ : ℝ≥0) (c : Curve) (G : ℂ → ℂ) (t₁ : ℝ) (σ : ℝ → ℝ) : Prop where
  zip : ∀ z ∈ base 2, X.zipChart τ (pt (G z)) = pt (T z)
  time : t₁ ∈ Ioo (0 : ℝ) 1
  cont : ContinuousOn σ (Icc 0 t₁)
  mono : StrictMonoOn σ (Icc 0 t₁)
  maps : MapsTo σ (Icc 0 t₁) (Ico 0 1)
  along : ∀ u ∈ Icc 0 t₁, ∃ z : ℂ, 0 ≤ z.im ∧ ‖z‖ < 2 ∧ c.run u = pt z ∧ (X.liftedFuture τ).run (σ u) = pt (G z)
  far : ∃ z : ℂ, c.run t₁ = pt z ∧ 3 / 2 ≤ ‖z‖

/-- **Piece 1.** -/
def CutStep (k : ℝ) : Prop :=
  ∀ {U O : Window} (S : Set Sample) (θ q t x₀ s' t' : ℝ) (h : Fld U) (w : Word) (X : Stage) (g : HField)
    (d : Receiver) (A C : Passage), StageGood k S w X g →
    Picture k θ h w X g d q A C t x₀ s' t' → x₀ ∉ w.marks → O ≤ U → A.pos s' ∈ points O →
    (∃ D, A.signed C k s' t' d.s.opp D) →
    (∀ V ≤ O, A.clearSide s' d.s.opp V → ∀ N ∈ 𝓝 s', ∃ R : RecordCap, R.incident V A C s' t' d.s.opp ∧ Lands R A C ∧
      WallIn R A d.s.opp N ∧
      (R.segment C, R.incidentField k C (restrictField V (restrictField O h))) ∈ testOf S (Word.one d.s 0 q)) →
    ∃ V ≤ O, ∃ (R : RecordCap) (T : ℂ → ℂ) (τ : ℝ≥0), R.incident V A C s' t' d.s.opp ∧
      (R.segment C, R.incidentField k C (restrictField V (restrictField O h))) ∈ testOf S (Word.one d.s 0 q) ∧
      Cut d X w q R.chart.f T τ

/-- **Piece 2.** -/
def GermStep (k : ℝ) : Prop :=
  ∀ {U O V : Window} (S : Set Sample) (θ q t x₀ s' t' : ℝ) (h : Fld U) (w : Word) (X : Stage) (g : HField)
    (d : Receiver) (A C : Passage) (R : RecordCap) (T : ℂ → ℂ) (τ : ℝ≥0),
    Rigid k S → (∀ p ∈ S, Reads k p.1 p.2.2) → StageGood k S w X g → Moves w X →
    Picture k θ h w X g d q A C t x₀ s' t' → O ≤ U → V ≤ O → R.incident V A C s' t' d.s.opp →
    (R.segment C, R.incidentField k C (restrictField V (restrictField O h))) ∈ testOf S (Word.one d.s 0 q) →
    Cut d X w q R.chart.f T τ →
    ∃ c G t₁ σ, R.segment C = c.through (outerCircle 1) ∧ Germ X T τ c G t₁ σ

/-- **Piece 3.** -/
def FollowStep (k : ℝ) : Prop :=
  ∀ {U V : Window} (S : Set Sample) (θ q t x₀ s' t' : ℝ) (h : Fld U) (w : Word) (X : Stage) (g : HField)
    (d : Receiver) (A C : Passage) (R : RecordCap) (T : ℂ → ℂ) (τ : ℝ≥0) (c : Curve) (G : ℂ → ℂ) (t₁ : ℝ) (σ : ℝ → ℝ),
    StageGood k S w X g → Moves w X → Picture k θ h w X g d q A C t x₀ s' t' → R.incident V A C s' t' d.s.opp →
    Cut d X w q R.chart.f T τ → R.segment C = c.through (outerCircle 1) → Germ X T τ c G t₁ σ →
    ∃ r ∈ Ioo t 1, ∃ σ, σ t = t' ∧ Carried d X.path C t r σ

variable {k : ℝ}

/-- **The assembly.** -/
theorem mergeStepE_of_pieces (h1 : CutStep k) (h2 : GermStep k) (h3 : FollowStep k) : MergeStepE k := by
  intro U O S θ q t x₀ s' t' h w X g d A C hR hr hG hM hP hx _ hO hA hD hV
  obtain ⟨V, hVO, R, T, τ, i1, i2, i3⟩ := h1 S θ q t x₀ s' t' h w X g d A C hG hP hx hO hA hD hV
  obtain ⟨c, G, t₁, σ, j1, j2⟩ := h2 S θ q t x₀ s' t' h w X g d A C R T τ hR hr hG hM hP hO hVO i1 i2 i3
  exact h3 S θ q t x₀ s' t' h w X g d A C R T τ c G t₁ σ hG hM hP i1 i3 j1 j2

end IGBlueprint.Lib.N62_8Fin
