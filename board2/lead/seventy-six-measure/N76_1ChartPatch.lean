import IGBlueprint.Lib.N76_1ChartScalar
import IGBlueprint.Lib.N76_1ChartRawLimit

/-! Every chart on the common original-field event has the actual
frozen circle patch. On compact source sets its scalar is uniformly
asymptotic to the physical target circle at the derivative-scaled
radius plus the continuous addition at the source center. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N76_1ChartPatch
open N76_1CirclePatch N76_1CommonReadings N76_1ChartLocal N76_1ChartScalar
open N76_1ChartRawLimit N76_1ChartIndex N76_1ZeroWidth N76_1ClassMixture

/-- The original actual frozen patch on every compact chart subset. -/
theorem chart_patch {U V : Window} {g : Fld U} (hg : Common U g)
    {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : MapsTo F (points V) (points U)) {b : ℂ→ℝ} (hb : ContinuousOn b (points V)) :
    CirclePatch (pullAdd V F b g) (points V) := by
  intro K hKV hK
  obtain ⟨ρ,hρ,hρV⟩ := hK.exists_cthickening_subset_open V.isOpen hKV
  let δ := ρ/4
  have hδ : 0<δ := by unfold δ;positivity
  have hB (z : ℂ) (hz : z∈K) (r : ℝ) (hr : r∈Ioo 0 δ) : closedBall z (4*r)⊆points V :=
    (closedBall_subset_closedBall (by linarith [hr.2])).trans ((closedBall_subset_cthickening hz ρ).trans hρV)
  have hEq (q : ℂ×ℝ) (hq : q∈K×ˢIoo 0 δ) : quantumCircle (pullAdd V F b g) q.1 q.2=
      rawRead g (chartAt hF q)+circleAddition b q := (chart_scalar hg hF hi hm hb hq.2.1 (hB _ hq.1 _ hq.2)).2
  refine ⟨δ,hδ,?_,fun z hz r hr=>⟨(closedBall_subset_closedBall (by linarith [hr.1])).trans (hB z hz r hr),?_⟩⟩
  · apply ContinuousOn.congr _ hEq
    intro q hq
    have hD := hB q.1 hq.1 q.2 hq.2
    obtain ⟨p,hp⟩ := local_class hF hi hm hq.2.1 hD
    have hCont := continuous_local_raw hg hF hq.2.1 hD p (fun w hw s hs=>(hp w hw s hs).2.2)
    have hLoc : closedBall q.1 (q.2/4)×ˢIcc (q.2/2) (3*q.2/2)∈𝓝 q :=
      (closedBall_mem_nhds (by linarith [hq.2.1])).prod_mem_nhds (Icc_mem_nhds (by linarith [hq.2.1]) (by linarith [hq.2.1]))
    exact ((hCont q ⟨mem_closedBall_self (by linarith [hq.2.1]),⟨by linarith [hq.2.1],by linarith [hq.2.1]⟩⟩).continuousAt hLoc |>.add
      (continuousAt_addition hb hq.2.1 hD)).continuousWithinAt
  · have h := chart_scalar hg hF hi hm hb hr.1 (hB z hz r hr)
    rw [h.2]
    exact h.1

/-- On a compact source patch, the continuous additive circle mean
approaches its value at the center, uniformly over all small radii. -/
theorem uniform_addition {V : Window} {b : ℂ→ℝ} (hb : ContinuousOn b (points V))
    {K : Set ℂ} (hK : IsCompact K) (hKV : K⊆points V) :
    ∀ ε>0,∃ δ>0,∀ z∈K,∀ r∈Ioo 0 δ,|circleAddition b (z,r)-b z|<ε := by
  intro ε hε
  obtain ⟨ρ,hρ,hρV⟩ := hK.exists_cthickening_subset_open V.isOpen hKV
  let L := cthickening ρ K
  have hL := (hK.cthickening (r:=ρ)).uniformContinuousOn_of_continuous (hb.mono hρV)
  obtain ⟨d,hd,hMod⟩ := Metric.uniformContinuousOn_iff.1 hL (ε/2) (half_pos hε)
  refine ⟨min ρ d,lt_min hρ hd,fun z hz r hr=>?_⟩
  have hZ : z∈L := self_subset_cthickening K hz
  have hBall : closedBall z r⊆L := (closedBall_subset_closedBall (hr.2.le.trans (min_le_left _ _))).trans (closedBall_subset_cthickening hz ρ)
  have hC (v : UnitCircle) : z+r • v.val∈closedBall z r := by
    have hv : ‖v.val‖=1 := by simpa [mem_sphere,dist_zero_right] using v.property
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,hv,mul_one]
  have hc : Continuous (fun v : UnitCircle=>b (z+r • v.val)) := continuousOn_univ.mp
    ((hb.mono hρV).comp (by fun_prop) (fun v _=>hBall (hC v)))
  rw [←Real.norm_eq_abs,←show (∫ _ : UnitCircle,b z∂angleMeasure)=b z by simp]
  exact (integral_close angleMeasure hc continuous_const (ε:=ε/2) (fun v=>by
    rw [←dist_eq_norm]
    exact (hMod (hBall (hC v)) hZ ((mem_closedBall.1 (hC v)).trans_lt (hr.2.trans_le (min_le_right _ _)))).le)).trans_lt (half_lt_self hε)

/-- Same sample, every analytic chart, every compact source patch. -/
theorem chart_error {U V : Window} {g : Fld U} (hUc : (points U)ᶜ.Nonempty) (hg : Common U g)
    {K : Set ℂ} (hK : IsCompact K) (hKV : K⊆points V)
    {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : MapsTo F (points V) (points U)) {b : ℂ→ℝ} (hb : ContinuousOn b (points V)) :
    ∀ ε>0,∃ δ>0,∀ z∈K,∀ r∈Ioo 0 δ,
      |quantumCircle (pullAdd V F b g) z r-quantumCircle g (F z) (r*‖deriv F z‖)-b z|<ε := by
  intro ε hε
  obtain ⟨δ₁,hδ₁,hRaw⟩ := uniform_raw_chart_error hUc hg hK hKV hF hi hm (ε/2) (half_pos hε)
  obtain ⟨δ₂,hδ₂,hAdd⟩ := uniform_addition hb hK hKV (ε/2) (half_pos hε)
  obtain ⟨ρ,hρ,hρV⟩ := hK.exists_cthickening_subset_open V.isOpen hKV
  let δ := min δ₁ (min δ₂ (ρ/4))
  refine ⟨δ,by unfold δ;positivity,fun z hz r hr=>?_⟩
  have hB : closedBall z (4*r)⊆points V :=
    (closedBall_subset_closedBall (by linarith [hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))])).trans
      ((closedBall_subset_cthickening hz ρ).trans hρV)
  obtain ⟨hc,hR⟩ := hRaw z hz r ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩
  have hA := hAdd z hz r ⟨hr.1,hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have he := (chart_scalar hg hF hi hm hb hr.1 hB).2
  rw [chartAt_eq hF hr.1 hc] at he
  rw [he,show rawRead g (chartCurve hF hr.1.le hc)+circleAddition b (z,r)-quantumCircle g (F z) (r*‖deriv F z‖)-b z=
    (rawRead g (chartCurve hF hr.1.le hc)-quantumCircle g (F z) (r*‖deriv F z‖))+(circleAddition b (z,r)-b z) by ring]
  exact (abs_add_le _ _).trans_lt (by rw [Real.dist_eq] at hR;linarith)

end IGBlueprint.Lib.N76_1ChartPatch

#print axioms IGBlueprint.Lib.N76_1ChartPatch.chart_patch
#print axioms IGBlueprint.Lib.N76_1ChartPatch.uniform_addition
#print axioms IGBlueprint.Lib.N76_1ChartPatch.chart_error
