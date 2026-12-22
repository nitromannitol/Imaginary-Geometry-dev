import IGBlueprint.Updates
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N9_2Koebe
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N9_3_OpenCap
import IGBlueprint.Lib.N9_3_ClosedCap

/-! Card 9.3/03: the inverse of the incident chart on a clear cap. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem CapInverse {c : Curve} {s : Side} (hc : halfChord c) (hs : c.Simple) (hd : Disjoint c.trace s.physicalRay) {x h : ℝ} (hx : x ∈ s.ray) (hh : h ∈ Ioo (0 : ℝ) 1) (hclear : c ∉ N9_2.approaches x h) :
    let f := localCoord (InverseOn (incident c s.sign).chart (closure half))
    let D := Metric.ball (x : ℂ) (h * |x|)
    DifferentiableOn ℂ f (QuantumZipper.H ∩ D) ∧ ContinuousOn f (QuantumZipper.Hbar ∩ D) ∧
    (∀ z ∈ D, z.im = 0 → (f z).im = 0) ∧
    MapsTo f (QuantumZipper.H ∩ D) QuantumZipper.H ∧ InjOn f (QuantumZipper.H ∩ D) ∧
    InjOn f {z | z ∈ D ∧ z.im = 0} ∧
    ∀ z ∈ QuantumZipper.Hbar ∩ D, f z ≠ 0 := by
  intro f D
  obtain ⟨hq, -, -⟩ := N7_2Pocket.full_ray_pocket hs hc hd
  set q := incident c s.sign with hqdef
  have hofc : q.ofChord c := hq.1
  have hstrip := hofc.2.2.2.2.1
  have hinj : InjOn q.chart (closure half) := hstrip.2
  have hcont : ContinuousOn q.chart (closure half) := hstrip.1.1.2
  set g := InverseOn q.chart (closure half) with hg
  have hginv : ∀ u ∈ closure half, g (q.chart u) = u := by
    intro u hu
    have hex : ∃ v, v ∈ closure half ∧ q.chart v = q.chart u := ⟨u, hu, rfl⟩
    have h1 := Classical.epsilon_spec hex
    exact hinj h1.1 hu h1.2
  have key : ∀ z ∈ QuantumZipper.Hbar ∩ D, ∃ u ∈ closure half,
      q.chart u = pt z ∧ u ≠ pole ∧ u ≠ pt 0 ∧ (0 < z.im → u ∈ half) ∧
      (z.im = 0 → u ∈ s.physicalRay) ∧ g (pt z) = u ∧ pt (f z) = u := by
    intro z hz
    obtain ⟨u, hu, h1, h2, h3, h4, h5⟩ := ClosedCap hc hs hd hx hh hclear z hz
    have hgu : g (pt z) = u := by rw [← h1]; exact hginv u hu
    refine ⟨u, hu, h1, h2, h3, h4, h5, hgu, ?_⟩
    show pt (value (g (pt z))) = u
    rw [hgu]; exact N17_2Chart.pt_value h2
  have hHbar : QuantumZipper.H ∩ D ⊆ QuantumZipper.Hbar ∩ D := fun z hz =>
    ⟨(show 0 < z.im from hz.1).le, hz.2⟩
  have hreal : ∀ z ∈ D, z.im = 0 → z ∈ QuantumZipper.Hbar ∩ D := fun z hz h0 =>
    ⟨le_of_eq h0.symm, hz⟩
  have hrec : ∀ z₁ ∈ QuantumZipper.Hbar ∩ D, ∀ z₂ ∈ QuantumZipper.Hbar ∩ D, f z₁ = f z₂ → z₁ = z₂ := by
    intro z₁ h1 z₂ h2 he
    obtain ⟨u₁, -, hq1, -, -, -, -, -, hf1⟩ := key z₁ h1
    obtain ⟨u₂, -, hq2, -, -, -, -, -, hf2⟩ := key z₂ h2
    have hu : u₁ = u₂ := by rw [← hf1, ← hf2, he]
    exact OnePoint.coe_injective (show pt z₁ = pt z₂ by rw [← hq1, ← hq2, hu])
  have hmaps : MapsTo f (QuantumZipper.H ∩ D) QuantumZipper.H := by
    intro z hz
    obtain ⟨u, -, -, -, -, h4, -, -, hf1⟩ := key z (hHbar hz)
    have h1 : pt (f z) ∈ half := by rw [hf1]; exact h4 hz.1
    exact N17_2Chart.mem_half.1 h1
  have hUopen : IsOpen (QuantumZipper.H ∩ D) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball
  refine ⟨?_, ?_, ?_, hmaps, fun z₁ h1 z₂ h2 => hrec z₁ (hHbar h1) z₂ (hHbar h2),
    fun z₁ h1 z₂ h2 => hrec z₁ (hreal z₁ h1.1 h1.2) z₂ (hreal z₂ h2.1 h2.2), ?_⟩
  · have hpole : pole ∉ onSphere q.dom := by
      rintro ⟨v, -, hv⟩
      exact OnePoint.coe_ne_infty v hv
    have hconf := N17_2Chart.conformal hpole hstrip
    have hφf : ∀ w ∈ QuantumZipper.H ∩ D, localCoord q.chart (f w) = w := by
      intro w hw
      obtain ⟨u, -, hq1, -, -, -, -, -, hf1⟩ := key w (hHbar hw)
      show value (q.chart (pt (f w))) = w
      rw [hf1, hq1]; rfl
    have hleft : ∀ z ∈ QuantumZipper.H, f (localCoord q.chart z) = z := by
      intro z hz
      have h1 : q.chart (pt z) = pt (localCoord q.chart z) := N17_2Chart.chart_pt hpole hstrip hz
      show value (g (pt (localCoord q.chart z))) = z
      rw [← h1, hginv _ (subset_closure (N17_2Chart.mem_half.2 hz))]; rfl
    have hHopen : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
    have hdiff := SmallGammaGeodesics.CC.differentiableOn_leftInv hHopen hconf.1 hconf.2.injOn hleft
    refine hdiff.mono fun w hw => ?_
    exact ⟨f w, hmaps hw, hφf w hw⟩
  · have hgcont : ContinuousOn g (q.chart '' closure half) := by
      rw [continuousOn_iff_isClosed]
      intro t ht
      refine ⟨q.chart '' (closure half ∩ t),
        ((isClosed_closure.inter ht).isCompact.image_of_continuousOn
          (hcont.mono inter_subset_left)).isClosed, ?_⟩
      ext y
      constructor
      · rintro ⟨hy, u, hu, rfl⟩
        rw [mem_preimage, hginv u hu] at hy
        exact ⟨⟨u, ⟨hu, hy⟩, rfl⟩, u, hu, rfl⟩
      · rintro ⟨⟨u, ⟨hu, hut⟩, rfl⟩, hy⟩
        refine ⟨?_, hy⟩
        rw [mem_preimage, hginv u hu]; exact hut
    have hmapsg : MapsTo pt (QuantumZipper.Hbar ∩ D) (q.chart '' closure half) := by
      intro z hz
      obtain ⟨u, hu, hq1, -⟩ := key z hz
      exact ⟨u, hu, hq1⟩
    have h1 : ContinuousOn (fun z => g (pt z)) (QuantumZipper.Hbar ∩ D) :=
      hgcont.comp OnePoint.continuous_coe.continuousOn hmapsg
    intro z hz
    obtain ⟨u, -, -, hupole, -, -, -, hgu, -⟩ := key z hz
    have hval : ContinuousAt value (g (pt z)) := by
      rw [hgu, ← N17_2Chart.pt_value hupole]
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact hval.comp_continuousWithinAt (f := fun z => g (pt z)) (h1 z hz)
  · intro z hz h0
    obtain ⟨u, -, -, -, -, -, h5, -, hf1⟩ := key z (hreal z hz h0)
    obtain ⟨t, -, ht⟩ := h5 h0
    have h1 : f z = (t : ℂ) := OnePoint.coe_injective (hf1.trans ht.symm)
    rw [h1]; exact Complex.ofReal_im t
  · intro z hz h0
    obtain ⟨u, -, -, -, h3, -, -, -, hf1⟩ := key z hz
    exact h3 (by rw [← hf1, h0])

end IGBlueprint.Lib.N9_3
