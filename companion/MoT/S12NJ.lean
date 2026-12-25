import MoT.S12NA
import MoT.S12NB
import MoT.S12R4
import MoT.SrfFan

/-!
# 16.J1: the ray has no quantum area in the cone (text `22-zip.tex` 864)

The trace has Lebesgue measure zero (`S12R4.ray_removable`); a fixed null set has no area (`S12N.area_null`, the third clause of 12.N); the
event is measurable in the pair (field, ray), so Fubini applies. Off the mark `0` the cone field is in the class (`S03S2.marked_cone`). Only 3.A1b and 3.A5 are used beyond what is proved (through `area_null`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S12N

open MoT.Anc

variable {γ W : ℝ}

/-- The cone field off the mark `0` lies in the class. -/
theorem cone_loc (γ W : ℝ) : LocGFF deletedPlane ((coneField γ W).map (restrictField deletedPlane)) := by
  have h := (S03S2.marked_cone γ W).1
  rwa [S03A6B.off_eq] at h

/-- A fixed null set has no area in the cone. -/
theorem cone_null (hγ : γ ∈ Ioo 0 2) (W : ℝ) {N : Set ℂ} (h0 : volume N = 0) : ∀ᵐ h ∂coneField γ W, planeArea γ h N = 0 :=
  ae_of_ae_map (Lib.N2_3R.measurable_restrictField (le_top : deletedPlane ≤ ⊤)).aemeasurable (area_null hγ (cone_loc γ W) h0)

theorem loc_plane (γ : ℝ) (h : PlaneField) : Loc (points deletedPlane) (planeArea γ h) := by
  refine ⟨?_, fun K hK hKU => S03A8.area_fin γ _ hK hKU⟩
  unfold planeArea
  by_cases H : ∃ μ, QuantumZipper.IsVagueLimitOn (points deletedPlane) (areaSeq γ (restrictField deletedPlane h)) μ
  · obtain ⟨μ, hμ⟩ := H; exact (qArea_eq hμ).1
  · unfold qArea; rw [dite_eq_right H]; simp

theorem meas_plane (γ : ℝ) : MeasurableSet {p : PlaneField × Curve | planeArea γ p.1 p.2.finiteTrace = 0} :=
  measurableSet_null deletedPlane.isOpen
    (((S03A2M.choice_borel γ).1 deletedPlane).1.comp (Lib.N2_3R.measurable_restrictField (le_top : deletedPlane ≤ ⊤)))
    (loc_plane γ) Lib.N35_4FinCho.measurableSet_finite

/-- **16.J1.** For all `γ ∈ (0,2)`, `W > 0`: in the cone of weight `W` with an independent whole-plane `SLE_{γ²}(W-2)`, the ray has no area. -/
theorem ray_no_area : ∀ {γ W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W), ∀ᵐ q ∂coneSlit γ W, planeArea γ q.1 (q.2 0).finiteTrace = 0 := by
  intro γ W hγ hW
  have hk : flowing (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  have hs : IsProbabilityMeasure (wpTrace (γ ^ 2) (W - 2) 0) := by
    have := (Lib.N73_1Fin.wp_law (ρ := W - 2) 0 hk.1 (by linarith)).1
    unfold wpTrace; infer_instance
  have : SFinite (oneCurve (wpTrace (γ ^ 2) (W - 2) 0)) := by unfold oneCurve; infer_instance
  have hm : MeasurableSet {q : PlaneField × (Fin 1 → Curve) | planeArea γ q.1 (q.2 0).finiteTrace = 0} := by
    have m0 : Measurable fun q : PlaneField × (Fin 1 → Curve) => (q.1, q.2 0) :=
      measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
    exact m0 (meas_plane γ)
  have h1 : ∀ᵐ c ∂oneCurve (wpTrace (γ ^ 2) (W - 2) 0), ∀ᵐ h ∂coneField γ W, planeArea γ h (c 0).finiteTrace = 0 := by
    unfold oneCurve
    have m1 : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
    have hv : ∀ᵐ c ∂wpTrace (γ ^ 2) (W - 2) 0, volume c.finiteTrace = 0 :=
      (S12R4.ray_removable hk (by linarith)).mono fun _ h => h.1
    have hT : MeasurableSet {c : Curve | ∀ᵐ h ∂coneField γ W, planeArea γ h c.finiteTrace = 0} := by
      have h2 : Measurable fun c : Curve => coneField γ W {h | ¬ planeArea γ h c.finiteTrace = 0} :=
        measurable_measure_prodMk_right (meas_plane γ).compl
      exact h2 (measurableSet_singleton 0)
    exact (ae_map_iff m1.aemeasurable ((measurable_pi_apply 0) hT)).2 (hv.mono fun c hc => cone_null hγ W hc)
  exact (Measure.ae_prod_iff_ae_ae hm).2
    ((Measure.ae_ae_comm (p := fun (h : PlaneField) (c : Fin 1 → Curve) => planeArea γ h (c 0).finiteTrace = 0) hm).2 h1)

end MoT.S12N
