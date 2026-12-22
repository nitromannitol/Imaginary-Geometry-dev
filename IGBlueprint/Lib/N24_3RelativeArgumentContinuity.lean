import IGBlueprint.Lib.N24_3ExteriorLogContinuity
import IGBlueprint.Lib.N24_3MovingTransition
import IGBlueprint.Lib.N24_3CircleLiftRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3 SphereTopology

/-- The precise combined absolute argument used by the Borel read.
The physical coordinate is evaluated using the source hull, and
the normalized log terms use the true disk transition. -/
def relativeArgument (e e' : PlaneRay) (s t : ℝ) (W : ℂ≃ₜℂ)
    (a : ℂ→ℝ) (A : ℂ→ℂ) (w : ℂ) : ℝ :=
  2*(extQ e' t (A w)-extQ e s w).im-
    (extL e' t (A w)-extL e s w).im+a (W (chart (e.inv s) w))

/-- Continuity of the interior absolute argument under convergence
of the two actual hulls, capacity parameters and observation point.
This gives the fixed interior calibration in the boundary argument. -/
theorem relative_argument_moving_interior {e e' : PlaneRay}
    {s t : ℕ→ℝ} {s₀ t₀ : ℝ}
    (hs : Tendsto s atTop (𝓝 s₀)) (ht : Tendsto t atTop (𝓝 t₀))
    (hf : ∀ n,reciprocalDisk (e.trace (s n)) (s n) (e.inv (s n)))
    (hg : ∀ n,reciprocalDisk (e'.trace (t n)) (t n) (e'.inv (t n)))
    (hf₀ : reciprocalDisk (e.trace s₀) s₀ (e.inv s₀))
    (hg₀ : reciprocalDisk (e'.trace t₀) t₀ (e'.inv t₀))
    (hK : IsCompact (e.trace s₀)) (hL : IsCompact (e'.trace t₀))
    (hKH : HConv (fun n=>e.trace (s n)) (e.trace s₀))
    (hLH : HConv (fun n=>e'.trace (t n)) (e'.trace t₀))
    (W : ℂ≃ₜℂ) {a : ℂ→ℝ}
    {A : ℕ→ℂ→ℂ} {A₀ : ℂ→ℂ}
    (hA : ∀ n,MapsTo (A n) D D) (hA₀ : MapsTo A₀ D D)
    (hEq : ∀ n w,w∈D→ e'.inv (t n) (pt (A n w))=W.onePointCongr (e.inv (s n) (pt w)))
    (hEq₀ : ∀ w∈D,e'.inv t₀ (pt (A₀ w))=W.onePointCongr (e.inv s₀ (pt w)))
    {w : ℕ→ℂ} {w₀ : ℂ} (hw : ∀ n,w n∈(puncDisc:Set ℂ)) (hw₀ : w₀∈(puncDisc:Set ℂ))
    (hwlim : Tendsto w atTop (𝓝 w₀))
    (ha : ContinuousAt a (W (chart (e.inv s₀) w₀))) :
    Tendsto (fun n=>relativeArgument e e' (s n) (t n) W a (A n) (w n)) atTop
      (𝓝 (relativeArgument e e' s₀ t₀ W a A₀ w₀)) := by
  have hAw := reciprocal_transition_moving_interior W.onePointCongr
    (fun n=>zero_mem_trace e (s n)) (zero_mem_trace e s₀)
    (fun n=>zero_mem_trace e' (t n)) (zero_mem_trace e' t₀)
    hK hL hf hg hf₀ hg₀ hKH hLH hA hA₀ hEq hEq₀
    (fun n=>(hw n).1) hw₀.1 hwlim
  obtain ⟨hQ,hL'⟩ := exterior_logs_moving_limit (e:=fun _=>e) hs hf hf₀ hK hKH hw₀.1 hwlim
  obtain ⟨hQ',hL''⟩ := exterior_logs_moving_limit (e:=fun _=>e') ht hg hg₀ hL hLH
    (hA₀ hw₀.1) hAw
  have hchart := tendstoLocallyUniformlyOn_recipChart hf hf₀
    (fun n=>zero_mem_trace e (s n)) (zero_mem_trace e s₀) hK hKH
  have hr := hchart.tendsto_comp
    ((differentiableOn_recipChart hf₀ (zero_mem_trace e s₀)).continuousOn w₀ hw₀.1) hw₀.1
    (tendsto_nhdsWithin_iff.2 ⟨hwlim,Eventually.of_forall fun n=>(hw n).1⟩)
  have hr0 := recipChart_ne_zero hf₀ (zero_mem_trace e s₀) hw₀
  have hphys : Tendsto (fun n=>chart (e.inv (s n)) (w n)) atTop
      (𝓝 (chart (e.inv s₀) w₀)) := by
    have h := hr.inv₀ hr0
    rw [recipChart_eq hf₀ hw₀,inv_inv] at h
    exact h.congr' (Eventually.of_forall fun n=>by rw [recipChart_eq (hf n) (hw n),inv_inv])
  have harg := ha.tendsto.comp (W.continuous.continuousAt.tendsto.comp hphys)
  have hq := Complex.continuous_im.continuousAt.tendsto.comp (hQ'.sub hQ)
  have hl := Complex.continuous_im.continuousAt.tendsto.comp (hL''.sub hL')
  exact ((hq.const_mul 2).sub hl).add harg

end IGBlueprint.Lib.N24_3
