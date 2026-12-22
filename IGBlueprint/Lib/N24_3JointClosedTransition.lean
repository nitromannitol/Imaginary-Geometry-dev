import IGBlueprint.Lib.N24_3ClosedTransitionLimit
import IGBlueprint.Lib.N24_3TraceKernelContinuity

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N21_3

/-- The closed reciprocal transitions of the actual two geometric
histories are jointly continuous in capacity and circle position.
The bounded buffered chart interface contains every source prefix. -/
theorem actual_joint_closed_transition {e e' : PlaneRay} {E E' : ℝ}
    (he : e.geometricTo E) (hη' : ContinuousOn e'.η (Iic E'))
    (hη₀' : Tendsto e'.η atBot (𝓝 0))
    (hrec' : ∀ u≤E',reciprocalDisk (e'.trace u) u (e'.inv u))
    {θ : ℝ→ℝ} (hθ : ContinuousOn θ (Iic E)) (hθmap : MapsTo θ (Iic E) (Iic E'))
    (W : ℂ≃ₜℂ) (htrace : ∀ s≤E,W '' e.trace s=e'.trace (θ s))
    {O : Set ℂ} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOconn : IsPreconnected (pt '' O)ᶜ)
    (hKO : ∀ s≤E,e.trace s⊆O) {F : ℂ→ℂ}
    (hFO : DifferentiableOn ℂ F O) (hWF : EqOn W F O)
    {A : ℝ→ℂ→ℂ} (hA : ∀ s≤E,MapsTo (A s) D D)
    (hchart : ∀ s≤E,∀ z∈D,
      e'.inv (θ s) (pt (A s z))=W.onePointCongr (e.inv s (pt z))) :
    ContinuousOn (fun p : ℝ× ℂ=>closedTransition (A p.1) p.2) (Iic E×ˢclosure D) := by
  rw [continuousOn_iff_continuous_restrict]
  apply continuous_iff_continuousAt.2
  intro a
  apply tendsto_nhds_iff_seq_tendsto.2
  intro p hp
  let s := fun n=> (p n).1.1
  let q := fun n=> (p n).1.2
  let s₀ := a.1.1
  let q₀ := a.1.2
  have hs : ∀ n,s n≤E := fun n=>(p n).2.1
  have hs₀ : s₀≤E := a.2.1
  have hq : ∀ n,q n∈closure D := fun n=>(p n).2.2
  have hq₀ : q₀∈closure D := a.2.2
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
  change Tendsto (fun n=>closedTransition (A (s n)) (q n)) atTop
    (𝓝 (closedTransition (A s₀) q₀))
  by_cases hqD : q₀∈D
  · obtain ⟨N,hN⟩ := eventually_atTop.1 (hqlim.eventually (isOpen_ball.mem_nhds hqD))
    have hshift := tendsto_add_atTop_nat N
    have hHshift : HConv (fun n=>e.trace (s (n+N))) (e.trace s₀) :=
      fun ε hε=>hshift.eventually (hH ε hε)
    have hH'shift : HConv (fun n=>e'.trace (θ (s (n+N)))) (e'.trace (θ s₀)) :=
      fun ε hε=>hshift.eventually (hH' ε hε)
    have hh := reciprocal_transition_moving_interior W.onePointCongr
      (fun n=>hK (n+N)) hK₀ (fun n=>hL (n+N)) hL₀ hKc hLc
      (fun n=>hf _ (hs (n+N))) (fun n=>hg _ (hs (n+N))) (hf _ hs₀) (hg _ hs₀)
      hHshift hH'shift (fun n=>hA _ (hs (n+N))) (hA _ hs₀)
      (fun n=>hchart _ (hs (n+N))) (hchart _ hs₀)
      (fun n=>hN (n+N) (Nat.le_add_left _ _)) hqD (hqlim.comp hshift)
    apply (tendsto_add_atTop_iff_nat N).1
    simp only [closedTransition,if_pos hqD]
    exact hh.congr fun n=>(if_pos (hN (n+N) (Nat.le_add_left _ _))).symm
  · have hnorm : ‖q₀‖=1 := by
      have hle : ‖q₀‖≤1 := by rw [show (D:Set ℂ)=Metric.ball 0 1 from rfl,closure_ball _ one_ne_zero] at hq₀;exact mem_closedBall_zero_iff.1 hq₀
      exact le_antisymm hle (le_of_not_gt fun h=>hqD (mem_ball_zero_iff.2 h))
    exact (closed_transition_moving_circle W hK hK₀ hL hL₀ hKc hLc
      (fun n=>hf _ (hs n)) (fun n=>hg _ (hs n)) (hf _ hs₀) (hg _ hs₀)
      hH hH' (fun n=>htrace _ (hs n)) (htrace _ hs₀) hO hOc hOconn
      (fun n=>hKO _ (hs n)) (hKO _ hs₀) hFO hWF
      (fun n=>hA _ (hs n)) (hA _ hs₀) (fun n=>hchart _ (hs n)) (hchart _ hs₀)
      hq hnorm hqlim).1

/-- The full reflected derivative also has joint continuity at the
actual circle accesses, with the same physical chart family. -/
theorem actual_joint_reflected_derivative {e e' : PlaneRay} {E E' : ℝ}
    (he : e.geometricTo E) (hη' : ContinuousOn e'.η (Iic E'))
    (hη₀' : Tendsto e'.η atBot (𝓝 0))
    (hrec' : ∀ u≤E',reciprocalDisk (e'.trace u) u (e'.inv u))
    {θ : ℝ→ℝ} (hθ : ContinuousOn θ (Iic E)) (hθmap : MapsTo θ (Iic E) (Iic E'))
    (W : ℂ≃ₜℂ) (htrace : ∀ s≤E,W '' e.trace s=e'.trace (θ s))
    {O : Set ℂ} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOconn : IsPreconnected (pt '' O)ᶜ)
    (hKO : ∀ s≤E,e.trace s⊆O) {F : ℂ→ℂ}
    (hFO : DifferentiableOn ℂ F O) (hWF : EqOn W F O)
    {A : ℝ→ℂ→ℂ} (hA : ∀ s≤E,MapsTo (A s) D D)
    (hchart : ∀ s≤E,∀ z∈D,
      e'.inv (θ s) (pt (A s z))=W.onePointCongr (e.inv s (pt z))) :
    ContinuousOn (fun p : ℝ× ℂ=>deriv (reflectedTransition (A p.1)) p.2)
      (Iic E×ˢsphere (0:ℂ) 1) := by
  rw [continuousOn_iff_continuous_restrict]
  apply continuous_iff_continuousAt.2
  intro a
  apply tendsto_nhds_iff_seq_tendsto.2
  intro p hp
  let s := fun n=> (p n).1.1
  let q := fun n=> (p n).1.2
  let s₀ := a.1.1
  let q₀ := a.1.2
  have hs : ∀ n,s n≤E := fun n=>(p n).2.1
  have hs₀ : s₀≤E := a.2.1
  have hq : ∀ n,q n∈closure D := fun n=>N20_2.mem_closure_D (mem_sphere_zero_iff_norm.1 (p n).2.2)
  have hq₀ : ‖q₀‖=1 := mem_sphere_zero_iff_norm.1 a.2.2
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
  change Tendsto (fun n=>deriv (reflectedTransition (A (s n))) (q n))
    atTop (𝓝 (deriv (reflectedTransition (A s₀)) q₀))
  exact (closed_transition_moving_circle W hK hK₀ hL hL₀ hKc hLc
      (fun n=>hf _ (hs n)) (fun n=>hg _ (hs n)) (hf _ hs₀) (hg _ hs₀)
      hH hH' (fun n=>htrace _ (hs n)) (htrace _ hs₀) hO hOc hOconn
      (fun n=>hKO _ (hs n)) (hKO _ hs₀) hFO hWF
      (fun n=>hA _ (hs n)) (hA _ hs₀) (fun n=>hchart _ (hs n)) (hchart _ hs₀)
      hq hq₀ hqlim).2

end IGBlueprint.Lib.N24_3
