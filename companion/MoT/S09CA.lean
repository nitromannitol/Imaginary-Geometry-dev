import IGBlueprint.Lib.N29_7FinSlit
import IGBlueprint.S76WeldingData
import MoT.S03S2A
import MoT.S04L4F
import MoT.S04L4G

/-!
# 9c, part A: Brownian motion with drift on the line, glued from two halves; with the lateral field it is `h¹`

`modelC_law`: the radial path `B + d x` and the lateral field give the field `G - (Q - d) log|z|`, `G` pinned on the unit circle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09C

open Anc S04L4

variable {γ d b : ℝ}

/-- The path with drift `d` on the line: `p` on the right, `q` on the left. -/
def glue (d : ℝ) (p q : HalfPath) : C(ℝ, ℝ) := two (p, S04L1.lin 1 d 0 (-q))

theorem continuous_neg_path : Continuous fun q : HalfPath => -q := continuous_neg

theorem measurable_glue (d : ℝ) : Measurable fun r : HalfPath × HalfPath => glue d r.1 r.2 :=
  measurable_two.comp (measurable_fst.prodMk
    ((S04L1.measurable_lin_right 1 d 0).comp (continuous_neg_path.measurable.comp measurable_snd)))

/-- Two-sided Brownian motion from two half-paths. -/
def bmG (r : HalfPath × HalfPath) : C(ℝ, ℝ) :=
  ⟨fun x => √1 * ((r.1 x.toNNReal - r.1 0) + (r.2 (-x).toNNReal - r.2 0)), by fun_prop⟩

theorem mp_bmG : MeasurePreserving bmG (wiener.prod wiener) (S03F3.radLaw 1) := by
  have hg : Measurable bmG := by
    refine Continuous.measurable (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    show Continuous fun p : (HalfPath × HalfPath) × ℝ => √1 * ((p.1.1 p.2.toNNReal - p.1.1 0) + (p.1.2 (-p.2).toNNReal - p.1.2 0))
    fun_prop
  refine ⟨hg, ?_⟩
  rw [← S03F3.twoSided_pair.map_eq, Measure.map_map hg S03F3.twoSided_pair.measurable]
  rfl

/-- The law of the radial path of `h¹`. -/
def radD (d : ℝ) : Measure C(ℝ, ℝ) := (wiener.prod wiener).map fun r => glue d (S04L1.lin 1 d 0 r.1) r.2

theorem measurable_linGlue (d : ℝ) : Measurable fun r : HalfPath × HalfPath => glue d (S04L1.lin 1 d 0 r.1) r.2 :=
  (measurable_glue d).comp (((S04L1.measurable_lin_right 1 d 0).comp measurable_fst).prodMk measurable_snd)

instance (d : ℝ) : IsProbabilityMeasure (radD d) := by
  unfold radD; infer_instance

theorem ae_zero_wiener : ∀ᵐ w ∂wiener, (w : HalfPath) 0 = 0 := isWiener_wiener.toIsPreBrownianReal.eval_zero_ae_eq_zero

/-- Drifted motion is motion plus drift. -/
theorem glue_lin {p q : HalfPath} (hp : p 0 = 0) (hq : q 0 = 0) (x : ℝ) : glue d (S04L1.lin 1 d 0 p) q x = bmG (p, q) x + d * x := by
  show (0 + √1 * p x.toNNReal + d * (x.toNNReal : ℝ)) - (0 + √1 * (-(q (-x).toNNReal)) + d * ((-x).toNNReal : ℝ)) =
    √1 * ((p x.toNNReal - p 0) + (q (-x).toNNReal - q 0)) + d * x
  have h : (x.toNNReal : ℝ) - ((-x).toNNReal : ℝ) = x := by
    rw [Real.coe_toNNReal', Real.coe_toNNReal']; exact max_zero_sub_max_neg_zero_eq_self x
  rw [hp, hq]
  linear_combination d * h

theorem ae_bmG : ∀ᵐ r ∂wiener.prod wiener, Tme (bmG r) := by
  obtain ⟨r, -, h⟩ := S03F3.exists_rad zero_le_one ⊤
  rw [← mp_bmG.map_eq] at h
  exact (ae_of_ae_map mp_bmG.measurable.aemeasurable h).mono fun b hb => tme_iff.2 hb.1

theorem ae_tme_radD (d : ℝ) : ∀ᵐ f ∂radD d, Tme f := by
  refine (ae_map_iff (measurable_linGlue d).aemeasurable measurableSet_tme).2 ?_
  filter_upwards [ae_bmG, Measure.quasiMeasurePreserving_fst.ae ae_zero_wiener, Measure.quasiMeasurePreserving_snd.ae ae_zero_wiener]
    with r h1 h2 h3
  have e : (fun z : ℂ => glue d (S04L1.lin 1 d 0 r.1) r.2 (Real.log ‖z‖)) = fun z : ℂ => bmG r (Real.log ‖z‖) + d * Real.log ‖z‖ :=
    funext fun z => glue_lin h2 h3 _
  unfold Tme
  rw [e]
  exact LocallyIntegrable.add h1 (loc_log.smul d)

/-- **The law of `h¹`**: radial path `B + d x`, lateral part, together the pinned field with the insertion `Q - d`. -/
theorem modelC_law (γ d : ℝ) : ((radD d).prod (gaussField ⊤ latC)).map (fieldOf γ) = modelC (Q γ - d) := by
  have hP := pinned_law Lat.cylinder (Or.inl ⟨rfl, rfl, rfl⟩)
  have hM : MeasurePreserving (fun r : (HalfPath × HalfPath) × PlaneField => (bmG r.1, r.2)) ((wiener.prod wiener).prod (gaussField ⊤ latC))
      ((S03F3.radLaw 1).prod (gaussField ⊤ latC)) := mp_bmG.prod (MeasurePreserving.id _)
  have hN : MeasurePreserving (fun r : (HalfPath × HalfPath) × PlaneField => (glue d (S04L1.lin 1 d 0 r.1.1) r.1.2, r.2))
      ((wiener.prod wiener).prod (gaussField ⊤ latC)) ((radD d).prod (gaussField ⊤ latC)) :=
    (show MeasurePreserving _ (wiener.prod wiener) (radD d) from ⟨measurable_linGlue d, rfl⟩).prod (MeasurePreserving.id _)
  have hA : Measurable fun G : PlaneField => G + regular ⊤ fun z => -(Q γ - d) * Real.log ‖z‖ :=
    S03S2.meas_add measurable_id measurable_const
  have hP1 := hP.1
  unfold modelC
  rw [← hP.2, ← hN.map_eq, Measure.map_map (measurable_fieldOf γ) hN.measurable, AEMeasurable.map_map_of_aemeasurable hA.aemeasurable hP1]
  rw [← hM.map_eq] at hP1 ⊢
  rw [AEMeasurable.map_map_of_aemeasurable (hA.comp_aemeasurable hP1) hM.measurable.aemeasurable]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_bmG,
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae ae_zero_wiener),
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae ae_zero_wiener)] with r h1 h2 h3
  have e : (fun z : ℂ => glue d (S04L1.lin 1 d 0 r.1.1) r.1.2 (Real.log ‖z‖)) = fun z : ℂ => bmG r.1 (Real.log ‖z‖) + d * Real.log ‖z‖ :=
    funext fun z => glue_lin h2 h3 _
  have ht : Tme (glue d (S04L1.lin 1 d 0 r.1.1) r.1.2) := by
    unfold Tme; rw [e]; exact LocallyIntegrable.add h1 (loc_log.smul d)
  show fieldOf γ (glue d (S04L1.lin 1 d 0 r.1.1) r.1.2, r.2) = (r.2 + regular ⊤ fun z => bmG r.1 (Real.log ‖z‖)) + regular ⊤ _
  unfold fieldOf
  rw [ite_eq_left ht]
  have hl : LocallyIntegrable fun z : ℂ => -(Q γ - d) * Real.log ‖z‖ := loc_log.smul (-(Q γ - d))
  rw [add_assoc, ← S03S2.reg_add (LocallyIntegrable.locallyIntegrableOn h1 _) (hl.locallyIntegrableOn _)]
  show r.2 + regular ⊤ _ = r.2 + regular ⊤ _
  congr 2
  funext z
  show glue d (S04L1.lin 1 d 0 r.1.1) r.1.2 (Real.log ‖z‖) - Q γ * Real.log ‖z‖ = _
  rw [glue_lin h2 h3]; ring

end MoT.S09C
