import IGBlueprint.Lib.N27_1_BankCorrection
import IGBlueprint.Lib.N4_1BVGeneral
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N4_1CorrH
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N25_2FieldMeas

/-! 27.1: the slice field read through the corridor chart is absolutely continuous to the flat bank field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open LQGMetric Metric

theorem BankChartAC {V : Window} {C : Corridor} {m : ℂ → ℝ} {σ mb : ℝ}
    (hf : C.fits V) (hm : Harmonic (points V) m)
    (ht : ∀ x ∈ C.contacts, ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioo (x - r) (x + r),
        Tendsto (fun z => m (C.f z) - σ * C.a z) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 mb)) :
    Measurable (coordField (U := V) C.obs C.f C.a σ) ∧
      (gffLaw V m).map (coordField C.obs C.f C.a σ) ≪
        (gffLaw hWin (fun _ => mb)).map (restrictField C.obs) := by
  obtain ⟨hs, hd, hloc⟩ := BankCorrection (σ := σ) (mb := mb) hf hm ht
  have hfit := hf
  obtain ⟨hG, -, hOH, hObreg, hObc, hclO, hObO, -, -, -, hfd, hfi, hfmaps, hlift, -⟩ := hfit
  have hne : (points C.obs).Nonempty := hObreg.2.nonempty
  refine ⟨?_, ?_⟩
  · obtain ⟨Pt, -, hpt, -⟩ := N4_6FieldCompose.pullAdd_rule (U := V) (V := C.obs) (f := C.f)
      (b := fun z => -σ * C.a z) (hfd.mono hObO) (hfi.mono hObO)
      (hfmaps.mono_left hObO) (continuousOn_const.mul (hlift.1.mono hObO))
    refine N25_2.measurable_fld_iff.2 fun φ => ?_
    have e : (fun h : Fld V => coordField (U := V) C.obs C.f C.a σ h φ) =
        fun h => h (Pt φ) + ∫ z, (-σ * C.a z) * φ z := funext fun h => hpt h φ
    rw [e]
    exact (N25_2.measurable_eval _).add_const _
  · have hcon : ∀ x : ℝ, (x : ℂ) ∈ closure (points C.obs) → ∃ r : ℝ, 0 < r ∧
        ball (x : ℂ) r ∩ IGBlueprint.H ⊆ points C.outer := fun x hx => by
      obtain ⟨r, hr, hsub, -⟩ := hloc x hx
      exact ⟨r, hr, hsub⟩
    have h1 := N4_1.equivalent_pull (U := V) (σ := σ) (a := C.a) hG.2 hm.continuousOn hOH hObO
      hObc hclO hne hcon hfd hfi hfmaps (fun z hz => (hlift.2 z hz).1) hlift.1
      (N4_1BVGeneral.corridor_BV C V hf hfd hfi)
    have h2 := N4_1.equivalent_ref_shift (s₁ := fun z => m (C.f z) - σ * C.a z)
      (s₂ := fun _ => mb) hOH hObO hObc hclO (hne.mono hObO) hs continuousOn_const hd hloc
    have h3 := N4_1.equivalent_restrict_half (O := C.outer) (Ob := C.obs) (M := fun _ => mb)
      (locallyIntegrableOn_const mb) hOH hObO hObc hclO hne hcon
    exact h1.1.trans (h2.1.trans h3.2)

end IGBlueprint.Lib.N27_1
