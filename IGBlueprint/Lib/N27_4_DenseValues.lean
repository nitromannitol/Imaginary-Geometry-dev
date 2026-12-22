import IGBlueprint.Lib.N26_2Hvalue
import IGBlueprint.Lib.N25_5BankProbe
import IGBlueprint.Lib.N27_4TwoSlitConstruct

/-! Values of the slit mean from its tests (Node 27.4, card 111). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem ae_slit_values {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (U : Ω → Set ℂ) (M : Ω → HField) (v : Ω → ℂ → ℝ)
    (ht : ∀ φ : HTest, ∀ᵐ ω ∂P, tsupport φ ⊆ U ω →
      M ω φ = ∫ z, v ω z * φ z) :
    ∀ᵐ ω ∂P, IsOpen (U ω) → U ω ⊆ points hWin →
      HarmonicDist (M ω) (U ω) → Harmonic (U ω) (v ω) →
      EqOn (hvalue (M ω)) (v ω) (U ω) := by
  let x : ℕ → ℂ := TopologicalSpace.denseSeq ℂ
  let I := {p : ℕ × ℚ // 0 < (p.2 : ℝ) ∧ closedBall (x p.1) (p.2 : ℝ) ⊆ points hWin}
  have h1 : ∀ᵐ ω ∂P, ∀ i : I,
      tsupport (N25_5BankProbe.meanTest (V := hWin) (x i.1.1) i.2.1 i.2.2) ⊆ U ω →
      M ω (N25_5BankProbe.meanTest (V := hWin) (x i.1.1) i.2.1 i.2.2) =
        ∫ z, v ω z * N25_5BankProbe.meanTest (V := hWin) (x i.1.1) i.2.1 i.2.2 z :=
    ae_all_iff.2 fun i => ht _
  filter_upwards [h1] with ω h hop hsub hM hv
  obtain ⟨g, hg, hr⟩ := hM
  let V : Window := ⟨U ω, hop⟩
  have e2 : EqOn g (v ω) (U ω ∩ range x) := by
    rintro _ ⟨hn, n, rfl⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hop (x n) hn
    obtain ⟨q, hq0, hq⟩ := exists_rat_btwn hε
    have h2 : closedBall (x n) (q : ℝ) ⊆ U ω := (closedBall_subset_ball hq).trans hb
    have h7 := (N25_5BankProbe.tsupport_meanTest (V := hWin) (x n) hq0 (h2.trans hsub)).trans h2
    have h3 := h ⟨(n, q), hq0, h2.trans hsub⟩ h7
    have h4 := hr _ h7
    have h5 := N25_5BankProbe.integral_meanTest (V := V) hg (x n) hq0 h2
    have h6 := N25_5BankProbe.integral_meanTest (V := V) hv (x n) hq0 h2
    exact h5.symm.trans (h4.symm.trans (h3.trans h6))
  have e3 : EqOn g (v ω) (U ω) := e2.of_subset_closure
    (fun z hz => (hg z hz).1.continuousAt.continuousWithinAt)
    (fun z hz => (hv z hz).1.continuousAt.continuousWithinAt) inter_subset_left
    ((TopologicalSpace.denseRange_denseSeq ℂ).open_subset_closure_inter hop)
  intro z hz
  exact (N26_2.hvalue_eq hop hsub hg hr hz).trans (e3 hz)

end IGBlueprint.Lib.N27_4
