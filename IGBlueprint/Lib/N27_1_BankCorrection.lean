import IGBlueprint.Lib.N4_1CorrA

/-! 27.1: the corrected slice mean has the constant bank limit after subtraction. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open LQGMetric Metric

theorem BankCorrection {V : Window} {C : Corridor} {m : ℂ → ℝ} {σ mb : ℝ}
    (hf : C.fits V) (hm : Harmonic (points V) m)
    (ht : ∀ x ∈ C.contacts, ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioo (x - r) (x + r),
        Tendsto (fun z => m (C.f z) - σ * C.a z) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 mb)) :
    ContinuousOn (fun z => m (C.f z) - σ * C.a z) (points C.obs) ∧
    Harmonic (points C.outer) (fun z => (m (C.f z) - σ * C.a z) - mb) ∧
    ∀ x ∈ C.contacts, ∃ r : ℝ, 0 < r ∧ ball (x : ℂ) r ∩ IGBlueprint.H ⊆ points C.outer ∧
      ∀ t ∈ Ioo (x - r) (x + r),
        Tendsto (fun z => (m (C.f z) - σ * C.a z) - mb) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 0) := by
  obtain ⟨-, -, -, -, -, -, hObO, -, -, -, hfd, -, hmaps, hlift, hcont⟩ := hf
  have hOopen : IsOpen (points C.outer) := C.outer.isOpen
  have h1 : ContinuousOn (fun z => m (C.f z) - σ * C.a z) (points C.outer) :=
    (hm.continuousOn.comp hfd.continuousOn hmaps).sub (continuousOn_const.mul hlift.1)
  have h2 : InnerProductSpace.HarmonicOnNhd
      (fun z => (m (C.f z) - σ * C.a z) - mb) (points C.outer) := by
    intro z hz
    have hfz : AnalyticAt ℂ C.f z := hfd.analyticAt (hOopen.mem_nhds hz)
    have h3 := N4_1.harmonicAt_comp (hm (C.f z) (hmaps hz)) hfz
    have h4 := (N4_1.harmonicOnNhd_lift hOopen hfd hlift z hz).const_smul (c := σ)
    exact (h3.sub h4).sub (InnerProductSpace.harmonicAt_const mb)
  refine ⟨h1.mono hObO, h2, fun x hx => ?_⟩
  obtain ⟨r1, hr1, hsub, -⟩ := hcont x hx
  obtain ⟨r2, hr2, hlim⟩ := ht x hx
  refine ⟨min r1 r2, lt_min hr1 hr2,
    fun z hz => hsub ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩, fun t htt => ?_⟩
  have h5 := (hlim t ⟨by linarith [htt.1, min_le_right r1 r2],
    by linarith [htt.2, min_le_right r1 r2]⟩).sub (tendsto_const_nhds (x := mb))
  simpa only [sub_self] using h5

end IGBlueprint.Lib.N27_1
