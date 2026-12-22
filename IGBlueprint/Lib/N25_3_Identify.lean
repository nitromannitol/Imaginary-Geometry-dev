import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3Forward
import IGBlueprint.Lib.N25_3_FreeLimit
import IGBlueprint.Lib.N30_2ReadIndependence

/-! 25.3: the recorded part of the invisible variable vanishes on the event. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem Identify {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Gauge} (hg : g.plane) {F : Ω → Fld ⊤} (hm : Measurable F)
    (hl : P.map F = g.planeLaw ⊤) {A : Ω → Window} (ha : Measurable A)
    {M : Ω → Fld ⊤} (hM : Measurable M) (hs : LocalMean (⟨⊤, 0, g⟩ : Background) P F A M)
    {B : Set Window} (hB : MeasurableSet B) {O : Window} {Z Y m : Ω → ℝ} {s : ℝ} (hs0 : 0 ≤ s)
    (hz : Measurable Z) (hy : Measurable Y)
    (hmr : Measurable[(readSigma P (fun x => (A x, g.pin (M x))))] m)
    (hlaw : P.map Z = gaussianReal 0 s.toNNReal) (he : ∀ᵐ x ∂P, Z x = m x + Y x)
    (hn : ∀ S : Set Ω, MeasurableSet[(readSigma P (fun x => (A x, g.pin (M x))))] S →
      ∀ {θ : PlaneTest}, tsupport θ ⊆ points O → g.frequencies θ → ∀ t : ℝ,
      (∫ x in S ∩ (A ⁻¹' B), IGBlueprint.cis (t * Y x + F x θ) ∂P) =
        (Real.exp (-(t ^ 2 * s) / 2) : ℂ) *
          ∫ x in S ∩ (A ⁻¹' B), IGBlueprint.cis (F x θ) ∂P) :
    ∀ᵐ x ∂P, x ∈ (A ⁻¹' B) → Z x = Y x := by
  have htop : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  set L : Ω → Window × Fld ⊤ := fun x => (A x, g.pin (M x)) with hL
  have hLm : Measurable L := ha.prodMk ((N25_2Pin.measurable_pin htop hg).comp hM)
  have hGle : readSigma P L ≤ mΩ := N30_2ReadIndependence.readSigma_le_ambient L
  have hE : MeasurableSet[readSigma P L] (A ⁻¹' B) :=
    N30_2ReadIndependence.measurable_readSigma hLm (measurable_fst hB)
  have h0 : tsupport ((0 : PlaneTest) : ℂ → ℝ) ⊆ points O := by
    have : tsupport ((0 : PlaneTest) : ℂ → ℝ) = ∅ := tsupport_eq_empty_iff.2 rfl
    rw [this]; exact empty_subset _
  have hm0 : IGBlueprint.mass (0 : PlaneTest) = 0 := by
    rw [N21_2.mass_eq_window, map_zero]
  have hz0 := known_part_zero (P := P) (E := A ⁻¹' B) (X := Z) (m := m) (r := Y)
    (σ := s.toNNReal) hz hy hlaw hGle hE hmr he (fun S hS t => by
      have h := hn S hS h0 (frequencies_of_mass_zero hg hm0) t
      have e : ∀ x, F x (0 : PlaneTest) = 0 := fun x => map_zero (F x)
      simp only [e, add_zero] at h
      rw [h, setIntegral_const, show IGBlueprint.cis 0 = 1 by simp [IGBlueprint.cis],
        Complex.real_smul, mul_one, Real.coe_toNNReal s hs0, mul_comm])
  filter_upwards [hz0, he] with x h1 h2 hx
  rw [h2, h1 hx, zero_add]

end IGBlueprint.Lib.N25_3
