import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N25_3_PinCharacter
import IGBlueprint.Lib.N25_3_CosSubseq
import IGBlueprint.Lib.N25_3_CosPair
import IGBlueprint.Lib.N30_2ReadIndependence

/-! 25.3: a common subsequence for the field, the residual and the recorded mean. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem JointSubseq {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Gauge} (hg : g.plane) {F : Ω → Fld ⊤} (hm : Measurable F)
    (hl : P.map F = g.planeLaw ⊤) {A : Ω → Window} (ha : Measurable A)
    {M : Ω → Fld ⊤} (hM : Measurable M) (hs : LocalMean (⟨⊤, 0, g⟩ : Background) P F A M)
    (hb : ∀ φ : PlaneTest, ∀ᵐ x ∂P, 0 ≤ greenCov (points (A x)) φ φ ∧
      (IGBlueprint.mass φ = 0 → greenCov (points (A x)) φ φ ≤ planeCov φ φ))
    {ξ : ℕ → TestC0}
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      planeCov ((ξ n).1 - (ξ m).1) ((ξ n).1 - (ξ m).1) ≤ ε ^ 2) :
    ∃ (Z Y m : Ω → ℝ) (k : ℕ → ℕ), Measurable Z ∧ Measurable Y ∧
      Measurable[(readSigma P (fun x => (A x, g.pin (M x))))] m ∧ StrictMono k ∧
      (∀ᵐ x ∂P, Tendsto (fun n => F x (ξ (k n)).1) atTop (𝓝 (Z x))) ∧
      (∀ᵐ x ∂P, Tendsto (fun n => (F x - M x) (ξ (k n)).1) atTop (𝓝 (Y x))) ∧
      (∀ᵐ x ∂P, Z x = m x + Y x) := by
  have htop : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  obtain ⟨c1, c2⟩ := CosPair hg hm hl ha hM hs hb
  obtain ⟨Z, j, hZm, hj, hZ⟩ := cosSubseq_of_eval
    (fun φ => (measurable_distOn_apply φ).comp hm) c1 hc
  have hcj : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      planeCov ((ξ (j n)).1 - (ξ (j m)).1) ((ξ (j n)).1 - (ξ (j m)).1) ≤ ε ^ 2 := by
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun n hn m hm' => hN _ (le_trans hn hj.le_apply) _ (le_trans hm' hj.le_apply)⟩
  obtain ⟨Y, l, hYm, hln, hY⟩ := cosSubseq_of_eval (F := fun x => F x - M x)
    (fun φ => ((measurable_distOn_apply φ).comp hm).sub ((measurable_distOn_apply φ).comp hM))
    c2 (ξ := fun n => ξ (j n)) hcj
  set k : ℕ → ℕ := fun n => j (l n) with hk
  set L : Ω → Window × Fld ⊤ := fun x => (A x, g.pin (M x)) with hL
  have hLm : Measurable L := ha.prodMk ((N25_2Pin.measurable_pin htop hg).comp hM)
  set f : ℕ → Ω → ℝ := fun n x => g.pin (M x) (ξ (k n)).1 with hf
  have hfm : ∀ n, Measurable[readSigma P L] (f n) := fun n =>
    ((measurable_distOn_apply (ξ (k n)).1).comp measurable_snd).comp
      (N30_2ReadIndependence.measurable_readSigma hLm)
  have hmm : Measurable[readSigma P L] (fun x => limsup (fun n => f n x) atTop) :=
    Measurable.limsup hfm
  have hZk : ∀ᵐ x ∂P, Tendsto (fun n => F x (ξ (k n)).1) atTop (𝓝 (Z x)) :=
    hZ.mono fun x hx => hx.comp hln.tendsto_atTop
  refine ⟨Z, Y, fun x => limsup (fun n => f n x) atTop, k, hZm, hYm, hmm, hj.comp hln, hZk, hY, ?_⟩
  filter_upwards [hZk, hY] with x h1 h2
  have h3 : Tendsto (fun n => f n x) atTop (𝓝 (Z x - Y x)) := by
    refine (h1.sub h2).congr fun n => ?_
    have h0 : IGBlueprint.mass (ξ (k n)).1 = 0 := (ξ (k n)).2
    have hp := (PinCharacter hg htop (frequencies_of_mass_zero hg h0) (M x)).2 h0
    change F x (ξ (k n)).1 - (F x (ξ (k n)).1 - M x (ξ (k n)).1) = g.pin (M x) (ξ (k n)).1
    rw [hp, sub_sub_cancel]
  rw [h3.limsup_eq]
  ring

end IGBlueprint.Lib.N25_3
