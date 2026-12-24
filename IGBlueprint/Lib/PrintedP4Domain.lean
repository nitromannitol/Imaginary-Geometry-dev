import IGBlueprint.Arrivals
import IGBlueprint.Boundary
import IGBlueprint.Capacity
import IGBlueprint.GateLines
import IGBlueprint.S24Coordinate
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N25_6FinRay
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N47_2FinSliLaw
import SupercriticalConformalCovariance.Reversal.Inverse

/-!
# IG IV (arXiv 1302.4738): flow lines in a simply connected domain other than the half-plane

A domain `D` is given by a conformal map `f` from the half-plane onto it and a continuous argument `a` of `f'`.
The field on `D` has as mean the bounded harmonic extension of piecewise constant boundary data read in the
half-plane, plus `chi` times `a`. A flow line of the field on `D` which starts on the boundary is the image
under `f` of the flow line of the pulled back field. The point of the boundary which goes with infinity is the
target of the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.PrintedIV.Domain

/-- A chart of a domain `D` by the half-plane: `f` maps `H` onto `D` and `a` is an argument of `f'`. -/
structure Chart where
  D : Window
  f : ℂ → ℂ
  a : ℂ → ℝ

namespace Chart

def good (c : Chart) : Prop :=
  Greenian c.D ∧ IsConformalBijection c.f (points hWin) (points c.D) ∧ Lift IGBlueprint.H c.f c.a

/-- The inverse of the chart. -/
def inv (c : Chart) : ℂ → ℂ := Function.invFunOn c.f (points hWin)

/-- The mean of the field on `D` with boundary data `b` in the chart. -/
def mean (c : Chart) (k : ℝ) (b : Steps) : ℂ → ℝ := fun w => b.mean (c.inv w) + chi k * c.a (c.inv w)

/-- The field on the half-plane: `h ∘ f - chi a`. -/
def pull (c : Chart) (k : ℝ) (h : Fld c.D) : HField := coordField hWin c.f c.a (chi k) h

/-- `F` extends the chart to a homeomorphism of the closures on the sphere (a Jordan domain). -/
def Jordan (c : Chart) (F : SphereMap) : Prop :=
  Extended F half (onSphere c.D) ∧ InjOn F (closure half) ∧ ∀ z ∈ IGBlueprint.H, F (pt z) = pt (c.f z)

end Chart

/-- A zero boundary free field process under the law of `T` is one after composing with `T`. -/
private theorem zbProcess_comp {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {T : Ω → Ω'} (hT : Measurable T) {U : TopologicalSpace.Opens ℂ} {X : LQGMetric.TestOn U → Ω' → ℝ}
    (hX : LQGMetric.IsZBGFFProcess U X (P.map T)) :
    LQGMetric.IsZBGFFProcess U (fun φ ω => X φ (T ω)) P := by
  refine ⟨fun φ => (hX.measurable φ).comp hT, ⟨fun I => ?_⟩, fun φ => ?_, fun φ ψ => ?_⟩
  · have hI : Measurable (fun a => I.restrict (fun φ => X φ a)) :=
      measurable_pi_iff.2 fun i => hX.measurable i.1
    have heq : P.map (fun ω => I.restrict (fun φ => X φ (T ω))) =
        (P.map T).map (fun a => I.restrict (fun φ => X φ a)) := (Measure.map_map hI hT).symm
    exact ⟨(hI.comp hT).aemeasurable, heq ▸ (hX.gaussian.hasGaussianLaw I).isGaussian_map⟩
  · rw [← integral_map hT.aemeasurable (hX.measurable φ).aestronglyMeasurable]
    exact hX.centered φ
  · rw [← hX.covariance_eq φ ψ]
    exact (covariance_map (hX.measurable φ).aestronglyMeasurable
      (hX.measurable ψ).aestronglyMeasurable hT.aemeasurable).symm

/-- **The transfer.** The pulled back field is the field of the half-plane with data `b`. Every statement
about flow lines of such a field therefore holds for the lines of the field on `D`, read in the chart. -/
theorem chart_field (c : Chart) (hc : c.good) (k : ℝ) (b : Steps) (hb : b.valid)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Fld c.D)
    (hm : Measurable h) (hlaw : HasLawOn P h (gffLaw c.D (c.mean k b))) :
    HasLawOn P (fun ω => c.pull k (h ω)) b.law ∧
      InteractingSLE.IsGFFWithBoundaryData P (fun ω => c.pull k (h ω)) b.value b.changes := by
  obtain ⟨hg, hf, hl⟩ := hc
  have hmean : ContinuousOn b.mean (points hWin) := fun z hz =>
    ((Lib.N25_6Fin.mean_spec hb).1 z hz).1.continuousAt.continuousWithinAt
  have hinv : ContinuousOn c.inv (points c.D) :=
    (SupercriticalConformalCovariance.Reversal.inverse_conformal hf).1.continuousOn
  have hmaps : MapsTo c.inv (points c.D) (points hWin) := hf.2.surjOn.mapsTo_invFunOn
  have ha : ContinuousOn c.a (points hWin) := hl.1
  have hm' : ContinuousOn (c.mean k b) (points c.D) :=
    (hmean.comp hinv hmaps).add (continuousOn_const.mul (ha.comp hinv hmaps))
  have hgc : ContinuousOn (fun z => -chi k * c.a z) (points hWin) := continuousOn_const.mul ha
  have he : gffLaw hWin (fun x => c.mean k b (c.f x) + -chi k * c.a x) = b.law :=
    Lib.N15_6.gffLaw_congr fun x hx => by
      have hx' : c.inv (c.f x) = x := hf.2.injOn.leftInvOn_invFunOn hx
      simp only [Chart.mean, hx']
      ring
  have hT : Measurable (pullAdd hWin c.f (fun z => -chi k * c.a z) : Fld c.D → HField) :=
    Lib.N9_5Fin.meas_pull hf hgc
  have hpm : Measurable (fun ω => c.pull k (h ω)) := hT.comp hm
  have hmap : P.map (fun ω => c.pull k (h ω)) = b.law := by
    have h1 : P.map (fun ω => c.pull k (h ω)) =
        (P.map h).map (pullAdd hWin c.f fun z => -chi k * c.a z) := (Measure.map_map hT hm).symm
    rw [h1, hlaw.2, Lib.N9_5Fin.pull_law hg.2 Lib.N37_3.hWin_adm hf hm' hgc, he]
  refine ⟨⟨hpm.aemeasurable, hmap⟩, hpm, fun u₀ hu₀ => ?_⟩
  have hX := (Lib.N47_2Fin.gff_of_law hb).2.2 u₀ hu₀
  rw [← hmap] at hX
  exact zbProcess_comp hpm hX

/-- Where a flow line starts: inside the half-plane, or at a point of the real line. -/
inductive Start
  | inner (z : ℂ)
  | bdry (x : ℝ)

/-- The start is inside the half-plane. -/
def Start.isInner : Start → Prop
  | .inner _ => True
  | .bdry _ => False

/-- `A` is the passage of the flow line of angle `θ` of the field `h` from `s`. -/
def IsLine {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (b : Steps) (P : Measure Ω) (h : Ω → HField)
    (s : Start) (θ : ℝ) (A : Ω → Passage) : Prop :=
  match s with
  | .inner z => ∃ γ : Ω → Ray, RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ ∧
      A = fun ω => Passage.ray hWin z (γ ω) k θ
  | .bdry x => (b.word k x θ).ready ∧ ∃ X : Ω → Curve, BoundaryLine k b x θ P h X ∧
      A = fun ω => boundaryPassage k θ (X ω)

/-- At the times `s` of `a` and `t` of `c`: if `c` has come along `a`, the two arrive and leave together;
if not, the rule of Theorem 1.7 holds (range of the height difference, and crossing, merging or bouncing
according to its sign). -/
def Meets (k : ℝ) (a c : Passage) (s t : ℝ) : Prop :=
  (a.sameIn c s t → a.matchedIn c k s t ∧ a.matchedOut c k s t) ∧
  (¬ a.sameIn c s t → a.rule c k s t)

/-- Theorem 1.7, interaction, in the half-plane. -/
def InteractionHalfPlane : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (k : ℝ), flowing k →
    ∀ (b : Steps), b.valid → ∀ (h : Ω → HField),
    InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes → HasLawOn P h b.law →
    ∀ (s₁ s₂ : Start) (θ₁ θ₂ : ℝ) (A B : Ω → Passage),
    IsLine k b P h s₁ θ₁ A → IsLine k b P h s₂ θ₂ B →
    ∀ᵐ ω ∂P,
      -- first contacts
      (∀ T s t, (A ω).firstAt (B ω) T s t → (A ω).pos s ∈ H → (A ω).rule (B ω) k s t) ∧
      -- fresh visits
      (∀ s t, (A ω).freshAt (B ω) s t → (A ω).pos s ∈ H → Meets k (A ω) (B ω) s t) ∧
      -- every common point, two lines from inside
      (s₁.isInner → s₂.isInner → ∀ s t, (A ω).pairedAt (B ω) s t → Meets k (A ω) (B ω) s t) ∧
      -- at most one crossing
      (s₁.isInner ∨ s₂.isInner → ((A ω).crossPairs (B ω)).encard ≤ 1) ∧
      -- one angle: a shared stretch is not left
      (θ₁ = θ₂ → s₁.isInner ∨ s₂.isInner →
        ∀ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₀ ∈ (A ω).I → u₁ ∈ (A ω).I → v₀ ∈ (B ω).I →
          v₁ ∈ (B ω).I → (A ω).piece u₀ u₁ = (B ω).piece v₀ v₁ →
          ∀ U ∈ (A ω).I, u₁ < U → (∀ q ∈ Icc u₁ U, (A ω).pos q ∈ H) →
            ∃ V ∈ (B ω).I, v₁ < V ∧ (A ω).piece u₀ U = (B ω).piece v₀ V)

/-- **Theorem 1.7, interaction, in a simply connected domain.** Starting points, times and common points are
those of the chart; the chart is injective, so common points inside `D` are those inside the half-plane.
It follows from the statement in the half-plane, taken as a hypothesis. -/
theorem flow_line_interaction_domain (half : InteractionHalfPlane) (c : Chart) (hc : c.good) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → Fld c.D)
    (hm : Measurable h) (hlaw : HasLawOn P h (gffLaw c.D (c.mean k b)))
    (s₁ s₂ : Start) (θ₁ θ₂ : ℝ) (A B : Ω → Passage)
    (hA : IsLine k b P (fun ω => c.pull k (h ω)) s₁ θ₁ A) (hB : IsLine k b P (fun ω => c.pull k (h ω)) s₂ θ₂ B) :
    ∀ᵐ ω ∂P,
      -- first contacts
      (∀ T s t, (A ω).firstAt (B ω) T s t → (A ω).pos s ∈ H → (A ω).rule (B ω) k s t) ∧
      -- fresh visits
      (∀ s t, (A ω).freshAt (B ω) s t → (A ω).pos s ∈ H → Meets k (A ω) (B ω) s t) ∧
      -- every common point, two lines from inside
      (s₁.isInner → s₂.isInner → ∀ s t, (A ω).pairedAt (B ω) s t → Meets k (A ω) (B ω) s t) ∧
      -- at most one crossing
      (s₁.isInner ∨ s₂.isInner → ((A ω).crossPairs (B ω)).encard ≤ 1) ∧
      -- one angle: a shared stretch is not left
      (θ₁ = θ₂ → s₁.isInner ∨ s₂.isInner →
        ∀ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₀ ∈ (A ω).I → u₁ ∈ (A ω).I → v₀ ∈ (B ω).I →
          v₁ ∈ (B ω).I → (A ω).piece u₀ u₁ = (B ω).piece v₀ v₁ →
          ∀ U ∈ (A ω).I, u₁ < U → (∀ q ∈ Icc u₁ U, (A ω).pos q ∈ H) →
            ∃ V ∈ (B ω).I, v₁ < V ∧ (A ω).piece u₀ U = (B ω).piece v₀ V) := by
  obtain ⟨hlaw', hh⟩ := chart_field c hc k b hb P h hm hlaw
  exact half P k hk b hb _ hh hlaw' s₁ s₂ θ₁ θ₂ A B hA hB

end IGBlueprint.PrintedIV.Domain
