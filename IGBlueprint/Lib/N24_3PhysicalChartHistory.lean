import IGBlueprint.Lib.N24_3ActualClosedChart
import IGBlueprint.Lib.N24_3ChartArgumentRead
import IGBlueprint.Lib.N24_3TraceKernelContinuity
import IGBlueprint.Lib.N24_3ClosedCircleLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open scoped Classical
open IGBlueprint IGBlueprint.Lib N21_3

/-- Exact forward and backward closed reciprocal transitions of the
actual physical prefixes. The boundary lifts are determined by
the field-coordinate argument on a common compact interface. -/
structure PhysicalChartHistory (e y : PlaneRay) (T : ℝ) (σ : ℝ≃oℝ)
    (W : ℂ≃ₜℂ) (c : InteriorChart) (O : Set ℂ) (A B : ℝ→ℂ→ℂ) : Prop where
  contA : ∀ s≤T,ContinuousOn (A s) (closure D)
  contB : ∀ s≤T,ContinuousOn (B s) (closure D)
  bijA : ∀ s≤T,BijOn (A s) D D
  bijB : ∀ s≤T,BijOn (B s) D D
  inv : ∀ s≤T,InvOn (A s) (B s) (closure D) (closure D)
  chart : ∀ s≤T,∀ z∈D,y.inv (σ s) (pt (A s z))=W.onePointCongr (e.inv s (pt z))
  reverseChart : ∀ s≤T,∀ z∈D,e.inv s (pt (B s z))=W.symm.onePointCongr (y.inv (σ s) (pt z))
  unit : ∀ s≤T,∀ q,‖q‖=1→‖A s q‖=1
  collar : ∀ s≤T,∃ r>0,r<1 ∧
    (let V := {z : ℂ|r<‖z‖ ∧ ‖z‖< r⁻¹}
     DifferentiableOn ℂ (reflectedTransition (A s)) V ∧
     InjOn (reflectedTransition (A s)) V ∧
     (∀ z∈V,reflectedTransition (A s) z≠0) ∧
     (∀ z∈D∩V,e.inv s (pt z)∈pt '' O))

/-- The forward and reverse analytic collar charts exist without
a target radial-generation premise. Physical chart inverses agree
by injectivity of the actual exterior maps and closed continuation. -/
theorem exists_physical_chart_history {e y : PlaneRay} {T : ℝ} {σ : ℝ≃oℝ}
    (he : e.geometricTo T) (hη : Continuous y.η) (hη₀ : Tendsto y.η atBot (𝓝 0))
    (hy : ∀ u≤σ T,reciprocalDisk (y.trace u) u (y.inv u))
    {c : InteriorChart} (hc : c.good) (W : ℂ≃ₜℂ)
    (htrace : ∀ s≤T,y.trace (σ s)=W '' e.trace s)
    {O : Set ℂ} (hO : IsOpen O) (hOU : O⊆points c.U)
    (hKO : ∀ s≤T,e.trace s⊆O) (hWF : EqOn W c.f O) :
    ∃ A B : ℝ→ℂ→ℂ,PhysicalChartHistory e y T σ W c O A B := by
  obtain ⟨hf,hg⟩ := chart_bijections hc
  have hOV : W '' O⊆points c.V := by
    rintro z ⟨x,hx,rfl⟩
    rw [hWF hx]
    exact hf.2.mapsTo (hOU hx)
  have hrev : EqOn W.symm c.g (W '' O) := by
    rintro z ⟨x,hx,rfl⟩
    rw [W.symm_apply_apply,hWF hx,hc.2.2.2.2.2.1.1 (hOU hx)]
  have hforward (s : ℝ) (hs : s≤T) :=
    actual_closed_chart (compact_trace_of_continuous_prefix he.1 he.2.2.1 hs)
      (zero_mem_trace e s) (zero_mem_trace y (σ s))
      ((he.2.2.2 s hs).2.1).1 (hy _ (σ.monotone hs)) W (htrace s hs).symm
      hO (hKO s hs) (hf.1.mono hOU) hWF
  have hrevtrace (s : ℝ) (hs : s≤T) : W.symm '' y.trace (σ s)=e.trace s := by
    rw [htrace s hs,image_image]
    exact (image_congr (fun x _=>W.symm_apply_apply x)).trans (image_id _)
  have hyO (s : ℝ) (hs : s≤T) : y.trace (σ s)⊆W '' O := by rw [htrace s hs];exact image_mono (hKO s hs)
  have hback (s : ℝ) (hs : s≤T) :=
    actual_closed_chart (compact_trace_of_continuous_prefix hη₀ hη.continuousOn (σ.monotone hs))
      (zero_mem_trace y (σ s)) (zero_mem_trace e s)
      (hy _ (σ.monotone hs)) ((he.2.2.2 s hs).2.1).1 W.symm (hrevtrace s hs)
      (W.isOpenMap O hO) (hyO s hs) (hg.1.mono hOV) hrev
  choose A hAcont hAbij hAeq hAunit hAcollar using hforward
  choose B hBcont hBbij hBeq hBunit hBcollar using hback
  let A' (s : ℝ) := if h : s≤T then A s h else id
  let B' (s : ℝ) := if h : s≤T then B s h else id
  have hAt (s : ℝ) (hs : s≤T) : A' s=A s hs := by simp [A',hs]
  have hBt (s : ℝ) (hs : s≤T) : B' s=B s hs := by simp [B',hs]
  refine ⟨A',B',⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro s hs;rw [hAt s hs];exact hAcont s hs
  · intro s hs;rw [hBt s hs];exact hBcont s hs
  · intro s hs;rw [hAt s hs];exact hAbij s hs
  · intro s hs;rw [hBt s hs];exact hBbij s hs
  · intro s hs
    rw [hAt s hs,hBt s hs]
    have hBA : LeftInvOn (B s hs) (A s hs) D := by
      intro z hz
      apply OnePoint.coe_injective
      apply ((he.2.2.2 s hs).2.1).1.1.1.2.2.1.injOn
        (mem_image_of_mem pt ((hBbij s hs).mapsTo ((hAbij s hs).mapsTo hz))) (mem_image_of_mem pt hz)
      rw [hBeq s hs _ ((hAbij s hs).mapsTo hz),hAeq s hs _ hz]
      exact W.onePointCongr.symm_apply_apply _
    have hAB : LeftInvOn (A s hs) (B s hs) D := by
      intro z hz
      apply OnePoint.coe_injective
      apply (hy _ (σ.monotone hs)).1.1.2.2.1.injOn
        (mem_image_of_mem pt ((hAbij s hs).mapsTo ((hBbij s hs).mapsTo hz))) (mem_image_of_mem pt hz)
      rw [hAeq s hs _ ((hBbij s hs).mapsTo hz),hBeq s hs _ hz]
      exact W.onePointCongr.apply_symm_apply _
    exact (closed_disk_inverse (hAcont s hs) (hBcont s hs)
      (hAbij s hs).mapsTo (hBbij s hs).mapsTo hBA hAB).2.2
  · intro s hs;rw [hAt s hs];exact hAeq s hs
  · intro s hs;rw [hBt s hs];exact hBeq s hs
  · intro s hs;rw [hAt s hs];exact hAunit s hs
  · intro s hs;rw [hAt s hs];exact hAcollar s hs

end IGBlueprint.Lib.N24_3
