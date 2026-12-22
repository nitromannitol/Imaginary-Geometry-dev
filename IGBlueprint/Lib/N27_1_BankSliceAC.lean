import IGBlueprint.Lib.N27_1_BankChartAC
import IGBlueprint.Lib.N2_3Restrict

/-! 27.1: the observed window of the slice law is absolutely continuous to the flat bank field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open LQGMetric Metric

theorem BankSliceAC {Y : Type} [MeasurableSpace Y] {L : Measure Y} {U : Window} {G : Y → Fld U}
    (hg : Measurable G)
    {V : Window} {C : Corridor} {m : ℂ → ℝ} {σ mb : ℝ}
    (hf : C.fits V) (hm : Harmonic (points V) m)
    (ht : ∀ x ∈ C.contacts, ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioo (x - r) (x + r),
        Tendsto (fun z => m (C.f z) - σ * C.a z) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 mb))
    {F : Y → Fld V} (hF : Measurable F) (hL : L.map F = gffLaw V m)
    (hu : C.obs ≤ U)
    (he : (fun y => restrictField C.obs (G y)) =ᵐ[L]
      (fun y => coordField C.obs C.f C.a σ (F y))) :
    (L.map G).map (restrictField C.obs) ≪
      (gffLaw hWin (fun _ => mb)).map (restrictField C.obs) := by
  obtain ⟨hcoord, hac⟩ := BankChartAC (σ := σ) (mb := mb) hf hm ht
  have hres : Measurable (restrictField C.obs : Fld U → Fld C.obs) :=
    N2_3R.measurable_restrictField hu
  rw [Measure.map_map hres hg]
  have e : L.map (restrictField C.obs ∘ G) = (L.map F).map (coordField C.obs C.f C.a σ) := by
    rw [Measure.map_map hcoord hF]
    exact Measure.map_congr he
  rw [e, hL]
  exact hac

end IGBlueprint.Lib.N27_1
