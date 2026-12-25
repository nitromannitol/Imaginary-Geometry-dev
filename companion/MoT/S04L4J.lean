import MoT.S04L4F
import MoT.S04L4G

/-!
# L4, part J: statement (c), put together
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04L4

open Anc

theorem ambient_full (γ : ℝ) {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : Lat U G v) {K : ℂ → ℂ → ℝ} {σ : Measure ℂ}
    (hK : (U = ⊤ ∧ K = S03F1.kerC ∧ σ = S03F1.circ) ∨ (U = hWin ∧ K = S03F1.kerH ∧ σ = S03F1.semi)) (α : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (H : Ω → Fld U) (F : Ω → ℂ → ℝ),
      HasLawOn P H (gaussField U (S03F1.pinKer K σ)) ∧
      (∀ ω, Continuous (F ω) ∧ (∀ z, F ω z = F ω ‖z‖) ∧ ∀ z, ‖z‖ ≤ 1 → F ω z = 0) ∧
      HasLawOn P (fun ω => H ω + regular U fun z => -α * Real.log ‖z‖ + F ω z)
        ((fieldSample U G).map fun p => radField γ (Anc.lastZero v (Q γ - α) p.1) p.2) := by
  have hprob := (S03F3.gpath_rad (pos_of_lat hv).le).prob
  have hP := pinned_law hv hK
  have hM : MeasurePreserving (fun p : TwoSided × Fld U => (bmL v p.1, p.2)) (fieldSample U G) ((S03F3.radLaw v).prod (gaussField U G)) :=
    (mp_bmL v).prod (MeasurePreserving.id _)
  have hE := ambient_aux γ hv (α := α)
  refine ⟨TwoSided × Fld U, inferInstance, fieldSample U G, fun p => p.2 + S03F3.radFld U (bmL v p.1), fun p => bump v (Q γ - α) p.1,
    ⟨hP.1.comp_quasiMeasurePreserving hM.quasiMeasurePreserving, ?_⟩, fun p => ⟨continuous_bump _ _ _, fun z => ?_, fun z hz => ?_⟩, ?_, Measure.map_congr hE⟩
  · have hP1 := hP.1
    rw [← hP.2]
    rw [← hM.map_eq] at hP1 ⊢
    exact (AEMeasurable.map_map_of_aemeasurable hP1 hM.measurable.aemeasurable).symm
  · unfold bump; simp
  · unfold bump
    simp only [show Real.posLog ‖z‖ = 0 from Real.posLog_eq_zero_iff _ |>.2 (by rwa [abs_norm]), Real.toNNReal_zero, sub_self]
  · exact (lastZero_law γ U G v (Q γ - α)).1.congr (hE.mono fun p h => h.symm)

end MoT.S04L4
