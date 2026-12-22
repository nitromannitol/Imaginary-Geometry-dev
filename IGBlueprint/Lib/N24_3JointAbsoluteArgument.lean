import IGBlueprint.Lib.N24_3PhysicalArgumentLimit
import IGBlueprint.Lib.N24_3JointClosedTransition

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3

/-- The full absolute argument of the actual marked chart history is
 jointly continuous in capacity and circle access. -/
theorem actual_joint_absolute_argument {e e' : PlaneRay} {E E' : ℝ}
    (he : e.geometricTo E) (hη' : ContinuousOn e'.η (Iic E'))
    (hη₀' : Tendsto e'.η atBot (𝓝 0))
    (hrec' : ∀ u≤E',reciprocalDisk (e'.trace u) u (e'.inv u))
    {θ : ℝ→ℝ} (hθ : ContinuousOn θ (Iic E)) (hθmap : MapsTo θ (Iic E) (Iic E'))
    (W : ℂ≃ₜℂ) (htrace : ∀ s≤E,W '' e.trace s=e'.trace (θ s))
    {O : Set ℂ} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOconn : IsPreconnected (pt '' O)ᶜ)
    (hKO : ∀ s≤E,e.trace s⊆O) {F : ℂ→ℂ}
    (hFO : DifferentiableOn ℂ F O) (hWF : EqOn W F O)
    {a : ℂ→ℝ} (ha : ContinuousOn a (W '' O))
    (harg : ∀ x∈O,ArgOf (a (F x)) (deriv F x)⁻¹)
    {A : ℝ→ℂ→ℂ} (hA : ∀ s≤E,MapsTo (A s) D D)
    (hchart : ∀ s≤E,∀ z∈D,
      e'.inv (θ s) (pt (A s z))=W.onePointCongr (e.inv s (pt z))) :
    ContinuousOn (fun p : ℝ× ℂ=>closedArgument
      (relativeArgument e e' p.1 (θ p.1) W a (A p.1)) p.2)
      (Iic E×ˢsphere (0:ℂ) 1) := by
  rw [continuousOn_iff_continuous_restrict]
  apply continuous_iff_continuousAt.2
  intro p₀
  apply tendsto_nhds_iff_seq_tendsto.2
  intro p hp
  let s := fun n=> (p n).1.1
  let q := fun n=> (p n).1.2
  let s₀ := p₀.1.1
  let q₀ := p₀.1.2
  have hs : ∀ n,s n≤E := fun n=>(p n).2.1
  have hs₀ : s₀≤E := p₀.2.1
  have hq : ∀ n,q n∈closure D := fun n=>N20_2.mem_closure_D (mem_sphere_zero_iff_norm.1 (p n).2.2)
  have hq₀ : ‖q₀‖=1 := mem_sphere_zero_iff_norm.1 p₀.2.2
  have hp' := continuous_subtype_val.continuousAt.tendsto.comp hp
  have hslim : Tendsto s atTop (𝓝 s₀) := continuous_fst.continuousAt.tendsto.comp hp'
  have hqlim : Tendsto q atTop (𝓝 q₀) := continuous_snd.continuousAt.tendsto.comp hp'
  have hθlim := (hθ s₀ hs₀).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨hslim,Eventually.of_forall hs⟩)
  have hH := trace_HConv_of_continuous_cut he.2.2.1 hs₀ hs hslim
  have hH' := trace_HConv_of_continuous_cut hη' (hθmap hs₀) (fun n=>hθmap (hs n)) hθlim
  have hK : ∀ n,(0:ℂ)∈e.trace (s n) := fun _=>mem_insert _ _
  have hK₀ : (0:ℂ)∈e.trace s₀ := mem_insert _ _
  have hL : ∀ n,(0:ℂ)∈e'.trace (θ (s n)) := fun _=>mem_insert _ _
  have hL₀ : (0:ℂ)∈e'.trace (θ s₀) := mem_insert _ _
  have hf (u : ℝ) (hu : u≤E) : reciprocalDisk (e.trace u) u (e.inv u) :=
    ((he.2.2.2 u hu).2.1).1
  have hg (u : ℝ) (hu : u≤E) : reciprocalDisk (e'.trace (θ u)) (θ u) (e'.inv (θ u)) :=
    hrec' _ (hθmap hu)
  have hKc := compact_trace_of_continuous_prefix he.1 he.2.2.1 hs₀
  have hLc := compact_trace_of_continuous_prefix hη₀' hη' (hθmap hs₀)
  change Tendsto (fun n=>closedArgument (relativeArgument e e' (s n) (θ (s n)) W a (A (s n))) (q n))
    atTop (𝓝 (closedArgument (relativeArgument e e' s₀ (θ s₀) W a (A s₀)) q₀))
  exact physical_argument_moving_circle hslim hθlim
    (fun n=>hf _ (hs n)) (fun n=>hg _ (hs n)) (hf _ hs₀) (hg _ hs₀)
    hKc hLc hH hH' W (fun n=>htrace _ (hs n)) (htrace _ hs₀)
    hO hOc hOconn (fun n=>hKO _ (hs n)) (hKO _ hs₀) hFO hWF ha harg
    (fun n=>hA _ (hs n)) (hA _ hs₀) (fun n=>hchart _ (hs n)) (hchart _ hs₀)
    hq hq₀ hqlim

end IGBlueprint.Lib.N24_3
