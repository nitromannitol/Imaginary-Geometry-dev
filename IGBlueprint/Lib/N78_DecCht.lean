import IGBlueprint.Lib.N78_DecWrd
import IGBlueprint.Lib.N77_4FinCht
import IGBlueprint.Lib.N77_3FinChart
import IGBlueprint.Lib.HydroTrack
import QuantumZipper.Proofs.Complex.KoebeBasic

/-! Node 78.1, the true marks: the disk chart of the region of the two lines exists (`disk_chart`): Riemann map with Caratheodory's extension on the
sphere (`SphereRiemann.exists_extended`), centred (`N74_1Acc.recentre`) and turned (`turn`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Dec
open IGBlueprint.E3 IGBlueprint.E3.Datum

/-- The clauses of `diskChart` for the region of two curves. -/
structure Disk (m : Curve × Curve) (f : SphereMap) : Prop where
  zero : f (pt 0) = pt 0
  ext : Extended f disc (connectedComponentIn (m.1.trace ∪ m.2.trace)ᶜ (pt 0))
  re : 0 < (deriv (localCoord f) 0).re
  im : (deriv (localCoord f) 0).im = 0
  out : ∀ z ∉ closure disc, f z = pole

theorem pt_mem_disc {z : ℂ} : pt z ∈ disc ↔ ‖z‖ < 1 := by
  constructor
  · rintro ⟨w, hw, he⟩
    rw [← OnePoint.coe_injective he]
    exact mem_ball_zero_iff.1 hw
  · exact fun h => ⟨z, mem_ball_zero_iff.2 h, rfl⟩

theorem pt_mem_cl {z : ℂ} : pt z ∈ closure disc ↔ ‖z‖ ≤ 1 := by
  rw [IGBlueprint.Lib.N76.closure_disc]
  constructor
  · rintro ⟨w, hw, he⟩
    rw [← OnePoint.coe_injective he]
    exact mem_closedBall_zero_iff.1 hw
  · exact fun h => ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩

/-- **Turning a chart.** -/
theorem turn {U : Region} {f : SphereMap} (hf : Extended f disc U) {l : ℂ} (hl : ‖l‖ = 1) :
    ∃ F : SphereMap, Extended F disc U ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → F (pt z) = f (pt (l * z))) ∧ ∀ z ∉ closure disc, F z = pole := by
  classical
  let F : SphereMap := fun x => if x ∈ closure disc then f (pt (l * value x)) else pole
  have hFpt : ∀ z : ℂ, ‖z‖ ≤ 1 → F (pt z) = f (pt (l * z)) := fun z hz => by
    simp only [F, pt_mem_cl.2 hz, ↓reduceIte]
    rfl
  have hn : ∀ z : ℂ, ‖l * z‖ = ‖z‖ := fun z => by rw [norm_mul, hl, one_mul]
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl
  have hcl : ContinuousOn F (closure disc) := by
    rw [IGBlueprint.Lib.N76.closure_disc]
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2 ?_
    have h1 : ContinuousOn (fun z : ℂ => f (pt (l * z))) (closedBall 0 1) := by
      refine hf.2.comp (OnePoint.continuous_coe.comp (continuous_const.mul continuous_id)).continuousOn fun z hz => ?_
      exact pt_mem_cl.2 ((hn z).trans_le (mem_closedBall_zero_iff.1 hz))
    exact h1.congr fun z hz => hFpt z (mem_closedBall_zero_iff.1 hz)
  refine ⟨F, ⟨⟨hf.1.1, hf.1.2.1, ⟨?_, ?_, ?_⟩, hcl.mono subset_closure, ?_⟩, hcl⟩, hFpt, fun z hz => ite_eq_right hz⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hz' := mem_ball_zero_iff.1 hz
    rw [hFpt z hz'.le]
    exact hf.1.2.2.1.mapsTo (pt_mem_disc.2 ((hn z).trans_lt hz'))
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    have hz' := mem_ball_zero_iff.1 hz
    have hw' := mem_ball_zero_iff.1 hw
    rw [hFpt z hz'.le, hFpt w hw'.le] at h
    have := OnePoint.coe_injective (hf.1.2.2.1.injOn (pt_mem_disc.2 ((hn z).trans_lt hz')) (pt_mem_disc.2 ((hn w).trans_lt hw')) h)
    rw [mul_left_cancel₀ hl0 this]
  · intro y hy
    obtain ⟨_, ⟨u, hu, rfl⟩, hyu⟩ := hf.1.2.2.1.surjOn hy
    have hu' : ‖l⁻¹ * u‖ < 1 := by
      rw [norm_mul, norm_inv, hl, inv_one, one_mul]
      exact mem_ball_zero_iff.1 hu
    exact ⟨pt (l⁻¹ * u), pt_mem_disc.2 hu', by rw [hFpt _ hu'.le, mul_inv_cancel_left₀ hl0, hyu]⟩
  · intro z hz hp
    have hz' := pt_mem_disc.1 hz
    have heq : localCoord F =ᶠ[𝓝 z] fun w => localCoord f (l * w) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz')] with w hw
      show value (F (pt w)) = value (f (pt (l * w)))
      rw [hFpt w (mem_ball_zero_iff.1 hw).le]
    have hd : DifferentiableAt ℂ (localCoord f) (l * z) :=
      hf.1.2.2.2.2 (l * z) (pt_mem_disc.2 ((hn z).trans_lt hz')) (by rwa [← hFpt z hz'.le])
    exact (hd.comp z (differentiableAt_id.const_mul l)).congr_of_eventuallyEq heq

theorem pt_value {q : Sph} (h : q ≠ pole) : pt (value q) = q := by
  induction q using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe w => rfl

/-- The chart is holomorphic and injective in the disc. -/
theorem holo {U : Region} {f : SphereMap} (hf : Extended f disc U) (hp : pole ∉ U) :
    DifferentiableOn ℂ (localCoord f) (ball 0 1) ∧ InjOn (localCoord f) (ball 0 1) := by
  have hm : ∀ z ∈ ball (0 : ℂ) 1, f (pt z) ≠ pole := fun z hz h =>
    hp (h ▸ hf.1.2.2.1.mapsTo (pt_mem_disc.2 (mem_ball_zero_iff.1 hz)))
  refine ⟨fun z hz => (hf.1.2.2.2.2 z (pt_mem_disc.2 (mem_ball_zero_iff.1 hz)) (hm z hz)).differentiableWithinAt, fun z hz w hw h => ?_⟩
  have h2 : f (pt z) = f (pt w) := by
    rw [← pt_value (hm z hz), ← pt_value (hm w hw)]
    exact congrArg pt h
  exact OnePoint.coe_injective (hf.1.2.2.1.injOn (pt_mem_disc.2 (mem_ball_zero_iff.1 hz)) (pt_mem_disc.2 (mem_ball_zero_iff.1 hw)) h2)

theorem disk_chart {e : Exp} {m : Curve × Curve} (h : Fine e m) : ∃ f, Disk m f := by
  set F : Region := m.1.trace ∪ m.2.trace with hF
  set U : Region := connectedComponentIn Fᶜ (pt 0) with hU
  have hc1 := N77_4Cht.trace_compact m.1
  have hc2 := N77_4Cht.trace_compact m.2
  have hp1 : pole ∈ m.1.trace := by rw [← h.fin false]; exact N77_4Cht.finish_mem m.1
  have hp2 : pole ∈ m.2.trace := by rw [← h.fin true]; exact N77_4Cht.finish_mem m.2
  have hconn : IsConnected F := (N77_4Cht.trace_connected m.1).union ⟨pole, hp1, hp2⟩ (N77_4Cht.trace_connected m.2)
  have hstart : m.1.start ≠ pole := h.ne_pole false ⟨le_rfl, one_pos⟩
  have hnon : F.Nontrivial := ⟨pole, Or.inl hp1, m.1.start, Or.inl (N77_4Cht.start_mem m.1), hstart.symm⟩
  have hloc : SphereRiemann.LocConn F := HydroTrack.locConn_union hc1.isClosed hc2.isClosed (N77_3Fin.locConn_trace m.1) (N77_3Fin.locConn_trace m.2)
  obtain ⟨f, hf⟩ := SphereRiemann.exists_extended (hc1.union hc2) hconn hnon (SphereRiemann.locallyConnectedSpace_of_locConn hloc)
    ⟨pt 0, h.off, hU⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hzp⟩ := hf.1.2.2.1.surjOn (mem_connectedComponentIn (show pt 0 ∈ Fᶜ from h.off))
  obtain ⟨g, hg, hg0⟩ := N74_1Acc.recentre hf hz
  rw [hzp] at hg0
  have hpU : pole ∉ U := fun hp => connectedComponentIn_subset _ _ hp h.pole_mem
  obtain ⟨hd, hi⟩ := holo hg hpU
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set d := deriv (localCoord g) 0 with hdd
  have hd0 : d ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hi h0
  have hn0 : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd0
  set l : ℂ := (‖d‖ : ℂ) / d with hl
  have hl1 : ‖l‖ = 1 := by rw [hl, norm_div, Complex.norm_real, norm_norm, div_self hn0]
  obtain ⟨G, hG, hGp, hGo⟩ := turn hg hl1
  have hder : deriv (localCoord G) 0 = (‖d‖ : ℂ) := by
    have heq : localCoord G =ᶠ[𝓝 0] fun w => localCoord g (l * w) := by
      filter_upwards [isOpen_ball.mem_nhds h0] with w hw
      show value (G (pt w)) = value (g (pt (l * w)))
      rw [hGp w (mem_ball_zero_iff.1 hw).le]
    have h1 : HasDerivAt (localCoord g) d (l * 0) := by
      rw [mul_zero]
      exact (hd.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => l * w) l 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul l
    have h3 := (h1.comp (0 : ℂ) h2).congr_of_eventuallyEq heq
    rw [h3.deriv, hl, mul_div_cancel₀ _ hd0]
  refine ⟨G, ?_, hG, ?_, ?_, hGo⟩
  · rw [hGp 0 (by simp), mul_zero, hg0]
  · rw [hder, Complex.ofReal_re]
    exact norm_pos_iff.2 hd0
  · rw [hder, Complex.ofReal_im]

/-- The chart of the observation satisfies its clauses. -/
theorem disk_spec {e : Exp} {m : Curve × Curve} (h : Fine e m) : Disk m (bare e m).diskChart := by
  obtain ⟨f, hf⟩ := disk_chart h
  obtain ⟨h1, h2, h3, h4, h5⟩ := Classical.epsilon_spec (p := fun f : SphereMap => f (pt 0) = pt 0 ∧ Extended f disc (bare e m).region ∧
    0 < (deriv (localCoord f) 0).re ∧ (deriv (localCoord f) 0).im = 0 ∧ ∀ z ∉ closure disc, f z = pole)
    ⟨f, hf.zero, hf.ext, hf.re, hf.im, hf.out⟩
  exact ⟨h1, h2, h3, h4, h5⟩

end IGBlueprint.Lib.N78_Dec
