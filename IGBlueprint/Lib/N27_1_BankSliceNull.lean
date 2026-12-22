import IGBlueprint.Lib.N27_1_BankSliceAC
import IGBlueprint.Lib.N27_1RefNear

/-! 27.1: a near-bank event that is null for the flat field is null for the slice. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open LQGMetric Metric RefLaw

theorem BankSliceNull {Y : Type} [MeasurableSpace Y] {L : Measure Y} {G : Y → Fld hWin}
    (hg : Measurable G) {R : Set ℂ} {mb : ℝ}
    (hdata : ∃ (V : Window) (C : Corridor) (m : ℂ → ℝ) (σ : ℝ) (F : Y → Fld V),
      C.fits V ∧ Harmonic (points V) m ∧
      (∀ x ∈ C.contacts, ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioo (x - r) (x + r),
        Tendsto (fun z => m (C.f z) - σ * C.a z) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 mb)) ∧
      Measurable F ∧ L.map F = gffLaw V m ∧
      ((fun y => restrictField C.obs (G y)) =ᵐ[L]
        (fun y => coordField C.obs C.f C.a σ (F y))) ∧
      ∀ z ∈ closure R, z ∈ (hWin : Set ℂ) → z ∈ points C.obs) :
    ∀ B, MeasurableSet[nearFld R] B → gffLaw hWin (fun _ => mb) B = 0 →
      L (G ⁻¹' B) = 0 := by
  obtain ⟨V, C, m, σ, F, hf, hm, ht, hF, hL, he, hR⟩ := hdata
  have hfit := hf
  obtain ⟨-, -, hOH, -, -, -, hObO, -⟩ := hfit
  have hu : C.obs ≤ hWin := fun z hz => hOH (hObO hz)
  have hac := BankSliceAC (U := hWin) hg hf hm ht hF hL hu he
  intro B hB h0
  have h := RefNear.null_near_of_ac_restrict hu hR (μ := L.map G)
    (ν := gffLaw hWin (fun _ => mb)) hac B hB h0
  rwa [Measure.map_apply hg (RefLaw.nearFld_le R B hB)] at h

end IGBlueprint.Lib.N27_1
