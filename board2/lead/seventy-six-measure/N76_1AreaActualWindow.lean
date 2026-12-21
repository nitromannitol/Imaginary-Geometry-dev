import IGBlueprint.Lib.N76_1ActualDiffLaw
import IGBlueprint.Lib.N76_1ClippedContinuity
import IGBlueprint.Lib.N76_1FreeTransferArea

/-! The area window theorem applies on the original Dirichlet field
probability space, with the actual guarded reads and the shared coarse radius. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory QuantumZipper LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N76_1AreaActualWindow

open QuantumZipper.E6 QuantumZipper.SWCore N76_1FreeWindowCore N76_1FreeTransferArea N76_1CirclePatch N76_1ActualDiffLaw
  N76_1ScalarReadings N76_1ClippedContinuity

/-- There is room for the actual positive mollifier widths beyond the
shared coarse circle. -/
theorem coarse_circle_buffer {D : Set ℂ} (hDo : IsOpen D) (hDc : Dᶜ.Nonempty)
    {x : ℂ} (hx : x∈D) : ∃ δ : ℝ,0<δ ∧ closedBall x (coarseRad D x+δ)⊆D := by
  have hp := coarseRad_pos hDo hDc hx
  refine ⟨coarseRad D x/2,half_pos hp,?_⟩
  intro y hy
  by_contra hny
  have hc : 0<infDist x Dᶜ := (hDo.isClosed_compl.notMem_iff_infDist_pos hDc).1 (by simpa using hx)
  have hd : infDist x Dᶜ≤dist x y := infDist_le_dist_of_mem hny
  have hR : coarseRad D x≤infDist x Dᶜ/2 := by
    unfold coarseRad
    linarith [min_le_right (1:ℝ) (infDist x Dᶜ)]
  rw [dist_comm] at hd
  linarith [mem_closedBall.1 hy]

/-- The actual clipped small-circle process on a nonempty bounded
window satisfies the full window estimates and keeps its physical values
on every compact patch at sufficiently small radii. -/
theorem ae_actual_area_window {U : Window} (hUb : Bornology.IsBounded (points U))
    (hUne : (points U).Nonempty) (hUc : (points U)ᶜ.Nonempty) {γ : ℝ} (hγ : γ∈Ioo 0 2)
    (hraw : ∀ᵐ g∂gffLaw U (fun _=>0),∀ z r,(z,r)∈circleDomain U→
      Tendsto (fun n=>g (circleTest (U:=U) z r n)) atTop (𝓝 (quantumCircle g z r)))
    (hcont : ∀ᵐ g∂gffLaw U (fun _=>0),ContinuousOn (fun p : ℂ×ℝ=>quantumCircle g p.1 p.2) (circleDomain U)) :
    ∀ᵐ g∂gffLaw U (fun _=>0),∃ μ,
      HasWindowProperty volume (points U) γ (γ^2/2) (swC γ) (swC' γ)
        (fun z r=>quantumCircle g z (min r (coarseRad (points U) z))) μ ∧
      AreaLimit γ g μ ∧ areaLimit γ g=μ ∧ diffuseSupport (points U) (areaLimit γ g) := by
  let P := gffLaw U (fun _=>0)
  have hU : ZBAdmissible U := zbAdmissible_of_isBounded hUb
  letI : IsProbabilityMeasure P := N25_2.isProbabilityMeasure_gffLaw hU locallyIntegrableOn_zero
  let T := ↥(points U×ˢ Ioi (0:ℝ))
  let R (p : T) := coarseRad (points U) p.1.1
  let r (p : T) := min p.1.2 (R p)
  let Y (g : Fld U) (p : ℂ×ℝ) := quantumCircle g p.1 (min p.2 (coarseRad (points U) p.1))
  have hRp (x : ℂ) (hx : x∈points U) := coarseRad_pos U.isOpen hUc hx
  have hR (p : T) : 0<R p := hRp p.1.1 p.2.1
  have hr (p : T) : 0<r p := lt_min p.2.2 (hR p)
  have hrR (p : T) : r p≤R p := min_le_right _ _
  have hbuf (p : T) := coarse_circle_buffer U.isOpen hUc p.2.1
  obtain ⟨hG,hzero,hcov⟩ := actual_difference_law hU hUne hraw (fun p : T=>p.1.1) r R hr hrR hbuf
  have hdiff (p : T) (g : Fld U) : areaDiff (points U) (Y g) p.1=
      quantumCircle g p.1.1 (r p)-quantumCircle g p.1.1 (R p) := by
    unfold areaDiff Y r R
    rw [min_eq_left (min_le_right _ _),min_self]
  have hG' : IsGaussianProcess (fun (p : T) g=>areaDiff (points U) (Y g) p.1) P := by
    convert hG using 1
    funext p g
    exact hdiff p g
  have hzero' (p : ℂ×ℝ) (hp : p∈points U×ˢ Ioi (0:ℝ)) : ∫ g,areaDiff (points U) (Y g) p∂P=0 := by
    simpa only [hdiff (⟨p,hp⟩:T)] using hzero (⟨p,hp⟩:T)
  have hcov' (p : ℂ×ℝ) (hp : p∈points U×ˢ Ioi (0:ℝ)) (q : ℂ×ℝ) (hq : q∈points U×ˢ Ioi (0:ℝ)) :
      cov[fun g=>areaDiff (points U) (Y g) p,fun g=>areaDiff (points U) (Y g) q;P]=areaDiffCov (points U) p q := by
    simpa only [hdiff (⟨p,hp⟩:T),hdiff (⟨q,hq⟩:T),areaDiffCov,r,R] using hcov (⟨p,hp⟩:T) ⟨q,hq⟩
  have hYc : ∀ᵐ g∂P,ContinuousOn (Y g) (points U×ˢ Ioi (0:ℝ)) := by
    filter_upwards [hcont] with g hg
    exact continuous_clipped hg (continuous_coarseRad _).continuousOn hRp
      (fun x hx=>closedBall_coarseRad_subset U.isOpen hUc hx)
  have hYm (p : ℂ×ℝ) (_hp : p∈points U×ˢ Ioi (0:ℝ)) : Measurable (fun g=>Y g p) :=
    (measurable_quantumCircle U).comp (measurable_id.prodMk measurable_const)
  have hw := ae_hasWindowProperty_area_of_diff_gaussian U.isOpen hUb hγ.1 hγ.2 hYc hYm hG' hzero' hcov'
  filter_upwards [hw] with g ⟨μ,hμ⟩
  refine ⟨μ,hμ,areaLimit_of_hasWindowProperty U.isOpen hμ ?_⟩
  intro K hKU hK
  obtain ⟨δ,hδ,hKR⟩ := exists_pos_le_coarseRad_on_compact U.isOpen hUc hK hKU
  refine ⟨δ,hδ,fun x hx t ht=>?_⟩
  have htR := ht.2.le.trans (hKR x hx)
  exact ⟨(closedBall_subset_closedBall htR).trans (closedBall_coarseRad_subset U.isOpen hUc (hKU hx)),by simp [Y,min_eq_left htR]⟩

end IGBlueprint.Lib.N76_1AreaActualWindow

#print axioms IGBlueprint.Lib.N76_1AreaActualWindow.coarse_circle_buffer
#print axioms IGBlueprint.Lib.N76_1AreaActualWindow.ae_actual_area_window
