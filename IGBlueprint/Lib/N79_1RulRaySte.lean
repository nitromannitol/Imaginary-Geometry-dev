import IGBlueprint.Lib.N79_1PosStaCut
import IGBlueprint.Lib.N79_1RulLawOff

/-!
# The last step for rays and edge lines: two means of one field at a common wall

`CarryStep`: one field `h`, two windows `A₁`, `A₂` and the two means off them. A half disk whose wall is a wall of both windows, seen from
the same side, reads the same values in both means. Nothing is asked about the joint law of the two windows: the difference of the means is
the difference of the residuals, and each residual is Gaussian given its own record. So the union of the ray and the line does not occur.

`carry_line`: the form for the held line (`RayStep` with a ray, `LaunchStep` with an edge line as the second window). The half disk is read
in the physical window, `F = look I ∘ f`, and its wall may lie on the inner edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Rul.Ray

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law

/-- A closed half disk in the window, up to its wall, which lies outside the window. -/
def Collar (A : Set ℂ) (r : ℝ) (F : ℂ → ℂ) : Prop :=
  0 < r ∧ ContinuousOn F (closure (halfDisk r)) ∧ InjOn F (closure (halfDisk r)) ∧ DifferentiableOn ℂ F (halfDisk r) ∧
    MapsTo F (halfDisk r) A ∧ ∀ x ∈ Icc (-r) r, F (x : ℝ) ∉ A

/-- `g₁` and `g₂` have the same values at each common wall of the two windows, seen from a common side. -/
def Carries (A₁ A₂ : Window) (g₁ g₂ : ℂ → ℝ) : Prop :=
  ∀ (r : ℝ) (F : ℂ → ℂ), Collar (points A₁) r F → Collar (points A₂) r F →
    Tendsto (fun w => g₁ (F w) - g₂ (F w)) (𝓝[H] (0 : ℂ)) (𝓝 0)

/-- **Two means of one field at a common wall.** -/
def CarryStep : Prop := ∀ {Ω : Type} (G₁ G₂ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (b : Background)
  (h M₁ M₂ : Ω → Fld b.U) (A₁ A₂ : Ω → Window), IsProbabilityMeasure P → G₁ ≤ mΩ → G₂ ≤ mΩ → AEMeasurable h P →
  (∀ᵐ x ∂P, A₁ x ≤ b.U ∧ LQGMetric.ZBAdmissible (A₁ x)) → (∀ᵐ x ∂P, A₂ x ≤ b.U ∧ LQGMetric.ZBAdmissible (A₂ x)) →
  SplitMean b P G₁ h A₁ M₁ → SplitMean b P G₂ h A₂ M₂ →
    ∀ᵐ x ∂P, Carries (A₁ x) (A₂ x) (hvalue (M₁ x)) (hvalue (M₂ x))

/-- `M` is the mean of the field `h` off the window `A`, for some record. -/
def Splits {Ω : Type} [mΩ : MeasurableSpace Ω] (b : Background) (P : Measure Ω) (h : Ω → Fld b.U) (A : Ω → Window) (M : Ω → Fld b.U) : Prop :=
  ∃ G : MeasurableSpace Ω, G ≤ mΩ ∧ @SplitMean Ω mΩ b P G h A M

theorem carry_splits (hC : CarryStep) {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {b : Background} {h M₁ M₂ : Ω → Fld b.U}
    {A₁ A₂ : Ω → Window} (hP : IsProbabilityMeasure P) (hh : AEMeasurable h P)
    (h1 : ∀ᵐ x ∂P, A₁ x ≤ b.U ∧ LQGMetric.ZBAdmissible (A₁ x)) (h2 : ∀ᵐ x ∂P, A₂ x ≤ b.U ∧ LQGMetric.ZBAdmissible (A₂ x))
    (s1 : Splits b P h A₁ M₁) (s2 : Splits b P h A₂ M₂) : ∀ᵐ x ∂P, Carries (A₁ x) (A₂ x) (hvalue (M₁ x)) (hvalue (M₂ x)) := by
  obtain ⟨G₁, g1, s1⟩ := s1
  obtain ⟨G₂, g2, s2⟩ := s2
  exact @hC Ω G₁ G₂ mΩ P b h M₁ M₂ A₁ A₂ hP g1 g2 hh h1 h2 s1 s2

/-- **The form for the held line.** `B` is the window off a ray or an edge line, `N` the mean off it. -/
theorem carry_line (hC : CarryStep) {p : PairParameters} {I : AnnularCut} (hI : I.marked)
    (hP : IsProbabilityMeasure (I.gaussian p)) {second : Bool} {E : Set Curve} {M : Fld I.window → Fld I.window}
    (hM : LocalMean (bg p I) (I.gaussian p) (fun h => h) (fun h => seenOff I second E (line p I second h)) M)
    {B : Fld I.window → Window} {N : Fld I.window → Fld I.window} (hB : ∀ᵐ h ∂I.gaussian p, B h ≤ I.window)
    (hN : Splits (bg p I) (I.gaussian p) (fun h => h) B N) :
    ∀ᵐ h ∂I.gaussian p, line p I second h ∈ E → line p I second h ∈ Law.lands I second →
      Carries (off I (line p I second h)) (B h) (hvalue (M h)) (hvalue (N h)) := by
  have hU := (N79_1PosSta.greenian_window hI).2
  have hle : ∀ A, seenOff I second E A ≤ I.window := fun A => by
    unfold seenOff
    split_ifs with h1
    · exact off_le I A
    · exact bot_le
  have h1 := carry_splits hC hP aemeasurable_id (Eventually.of_forall fun h => ⟨hle _, InteractingSLE.GFF.zbAdmissible_mono (hle _) hU⟩)
    (hB.mono fun h hh => ⟨hh, InteractingSLE.GFF.zbAdmissible_mono hh hU⟩) ⟨_, N21_3.readSigma_le _ _, hM⟩ hN
  filter_upwards [h1] with h h2 h3 h4
  have h5 : seenOff I second E (line p I second h) = off I (line p I second h) := ite_eq_left ⟨h3, h4⟩
  rw [h5] at h2
  exact h2

end IGBlueprint.Lib.N79_1Rul.Ray
