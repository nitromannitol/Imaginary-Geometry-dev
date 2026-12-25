import InteractingSLE.Spec.Supplement.BW1LinesSafe
import InteractingSLE.Spec.Supplement.RelSafeS6
import InteractingSLE.Spec.Restart.R1Flow

/-!
# The safe law and the safe members of a chart field from facts on deterministic lines

`HasSafeLaw` and `HasSafeMembers` are the two inputs of the recognition of a flow line in a chart.
Here they follow from facts about the line `B t` at every deterministic physical time `t`: it is a
local set of the centred field, its complement is the chart image of the Loewner domain at the clock
time `a t`, and the transport of the mean is the mean of the coupling there.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (H fwdHull zeroGFFTestCov)
open LQGMetric (TestOn DistOn)
open scoped NNReal ENNReal

namespace IGBlueprint.P8a

open InteractingSLE InteractingSLE.LocalSets InteractingSLE.WholeField
open InteractingSLE.Theorem14 InteractingSLE.Theorem14.BW1Lines
open InteractingSLE.Restart.DomainMarkov InteractingSLE.Restart.DomainMarkov.K2
open InteractingSLE.Restart.DomainMarkov.Aux79 InteractingSLE.Theorem14.BW1Chain

/-- The safe law and the safe members of the chart field, from the lines at deterministic times.
`𝓖` is the filtration in the physical time of the line, `a` the extended clock, `𝓗` a time change of
`𝓖` along `a`, `V` the lifetime in chart time and `c` the chart, known at time `0`. -/
theorem safeLaw_safeMembers_of_lines {κ : ℝ} {nL nR : ℕ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {b : ℝ → ℝ} {S : Set ℝ} {h : Ω → DistOn upperHalfPlaneOpens}
    (hh : IsGFFWithBoundaryData P h b S) {u₀ : ℂ → ℝ} (hu₀ : IsBoundedHarmonicExtension b S u₀)
    (σa k : ℝ) {𝓖 𝓗 : Filtration ℝ≥0 mΩ} {F : Set Ω} (hF : MeasurableSet[𝓖 0] F)
    {c : Ω → Chart} (hc : ∀ ω, (c ω).IsConformal) (hdom : ∀ z, MeasurableSet[𝓖 0] {ω | z ∈ (c ω).dom})
    (hfwd : ∀ z, Measurable[𝓖 0] ({ω | z ∈ (c ω).dom}.indicator fun ω => (c ω).1 z))
    (hliftm : ∀ z, Measurable[𝓖 0] ({ω | z ∈ (c ω).dom}.indicator fun ω => (c ω).2.2 z))
    (hliftc : ∀ ω, ContinuousOn (c ω).2.2 (c ω).dom)
    (hlift : ∀ ω, InnerProductSpace.HarmonicOnNhd (c ω).2.2 (c ω).dom)
    {a : ℝ≥0 → Ω → ℝ≥0∞} (hac : ∀ ω, Continuous fun t => a t ω) (ham : ∀ ω, Monotone fun t => a t ω)
    (ha0 : ∀ ω, a 0 ω = 0) (haa : ∀ t, Measurable[𝓖 t] (a t))
    (h𝓗 : ∀ q D, MeasurableSet[𝓗 q] D → ∀ t, MeasurableSet[𝓖 t] (D ∩ {ω | (q : ℝ≥0∞) ≤ a t ω}))
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} (V : Ω → ℝ≥0∞)
    (hreach : ∀ q : ℝ≥0, ∀ᵐ ω ∂P, ω ∈ F → (q : ℝ≥0∞) < V ω → ∃ t, (q : ℝ≥0∞) ≤ a t ω)
    (hreg : ∀ᵐ ω ∂P, ω ∈ F → IsForceReg W VL VR V ω)
    (hS : ∀ (ψ : TestOn upperHalfPlaneOpens) t, MeasurableSet[𝓖 t]
      {ω | a t ω < V ω ∧ Disjoint (tsupport ψ) (fwdHull (fun s : ℝ => W s.toNNReal ω) (a t ω).toNNReal)})
    (hSK : ∀ (Fb : Finset (ℚ × ℚ × ℚ)) t, MeasurableSet[𝓖 t]
      {ω | a t ω < V ω ∧
        Disjoint (Coupling.ballsK Fb) (fwdHull (fun s : ℝ => W s.toNNReal ω) (a t ω).toNNReal)})
    (B : ℝ≥0 → Ω → Set ℂ) (hBm : ∀ t, Measurable[mΩ, hittingSigma] (B t))
    (hBc : ∀ t ω, B t ω ⊆ H ∧ IsOpen (H \ B t ω))
    (hloc : ∀ t, IsHistoryAvoidanceLocal (𝓖 t) (B t) (centredField h u₀) P)
    (hBK : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, ω ∈ F → a t ω < V ω →
      H \ B t ω = (c ω).2.1 '' (H \ fwdHull (fun s : ℝ => W s.toNNReal ω) (a t ω).toNNReal))
    (g : ℝ≥0 → Ω → DistOn upperHalfPlaneOpens)
    (hg : ∀ t, IsLocalSetMean (B t) (centredField h u₀) P (g t))
    (hmean : ∀ (t : ℝ≥0) (ψ : TestOn upperHalfPlaneOpens), ∀ᵐ ω ∂P, ω ∈ F → a t ω < V ω →
      Disjoint (tsupport ψ) (fwdHull (fun s : ℝ => W s.toNNReal ω) (a t ω).toNNReal) →
      Chart.chartTransport (hc ω) 1 σa k (g t ω + (h ω - centredField h u₀ ω)) ψ =
        ∫ z, couplingMean κ (fun s : ℝ => W s.toNNReal ω) (a t ω).toNNReal
          (bheProc κ ρL ρR W VL VR ω (a t ω).toNNReal) z * ψ z) :
    HasSafeLaw κ ρL ρR P 𝓗 F V W VL VR (fun ω => Chart.chartTransport (hc ω) 1 σa k (h ω)) ∧
      HasSafeMembers P 𝓗 F V W (fun ω => Chart.chartTransport (hc ω) 1 σa k (h ω)) := by
  have hhm : Measurable h := hh.1
  have hhc : Measurable (centredField h u₀) := measurable_centredField hhm u₀
  have hh0 := Restart.isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hh hu₀
  have h𝓖m : ∀ t, 𝓖 t ≤ mΩ := fun t => 𝓖.le t
  refine ⟨?_, hasSafeMembers_life_of_lineLocal hhm hu₀.1 hh0 hc hdom hfwd hliftm hliftc hlift σa k
    hac ham ha0 haa h𝓗 V hreach hreg hSK (fun t => 𝓖 t) (fun t => le_rfl) h𝓖m B hBm hBc hloc hBK⟩
  refine hasSafeLaw_life_of_lineKernel hF hc hdom hfwd hliftm hliftc hhm σa k
    hac ham ha0 haa h𝓗 V hreach hreg hS (fun t => germSigma (B t) (centredField h u₀) ⊔ 𝓖 t)
    (fun t => le_sup_right) (fun t => sup_le (germSigma_le (hBm t) hhc) (h𝓖m t))
    (fun t ω => g t ω + (h ω - centredField h u₀ ω)) (fun t φ => ?_) hmean
  set U₀ : ℝ := ∫ z, u₀ z * φ z with hU₀
  set X₀ : Ω → ℂ := fun ω' => Complex.exp (Complex.I * (centredField h u₀ ω' φ : ℂ)) with hX₀
  have hXX₀ : (fun ω' => Complex.exp (Complex.I * (h ω' φ : ℂ))) =
      Complex.exp (Complex.I * (U₀ : ℂ)) • X₀ := by
    funext ω'
    simp only [hX₀, Pi.smul_apply, smul_eq_mul, ← Complex.exp_add,
      centredField_apply h hu₀.1 ω' φ]
    congr 1
    push_cast
    ring
  have hsmul := condExp_smul (μ := P) (Complex.exp (Complex.I * (U₀ : ℂ))) X₀
    (germSigma (B t) (centredField h u₀) ⊔ 𝓖 t)
  filter_upwards [hsmul, Supp8.RelSafeS.ae_condExp_cexp_marked hh0 (hBm t) (hBc t) (h𝓖m t) (hloc t) (hg t) φ,
    hBK t] with ω h1 h2 h3 hωF hlt hsupp
  have hGc : zeroGFFTestCov ((c ω).2.1 '' (H \ fwdHull (fun s : ℝ => W s.toNNReal ω)
      (a t ω).toNNReal)) φ φ = zeroGFFTestCov (H \ B t ω) φ φ := by rw [h3 hωF hlt]
  have hM : (g t ω + (h ω - centredField h u₀ ω)) φ = g t ω φ + U₀ := by
    show g t ω φ + (h ω φ - centredField h u₀ ω φ) = _
    rw [centredField_apply h hu₀.1 ω φ]
    ring
  show P[fun ω' => Complex.exp (Complex.I * (h ω' φ : ℂ)) |
      germSigma (B t) (centredField h u₀) ⊔ 𝓖 t] ω =
    Complex.exp (Complex.I * ((g t ω + (h ω - centredField h u₀ ω)) φ : ℂ) -
      (((1 / 2 : ℝ) * zeroGFFTestCov ((c ω).2.1 '' (H \ fwdHull (fun s : ℝ => W s.toNNReal ω)
        (a t ω).toNNReal)) φ φ : ℝ) : ℂ))
  rw [hGc, hM, hXX₀, h1, Pi.smul_apply, smul_eq_mul, h2, Complex.ofReal_exp, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

end IGBlueprint.P8a
