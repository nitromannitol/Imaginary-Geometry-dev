import IGBlueprint.Lib.N6_6
import IGBlueprint.Lib.N6_6Pocket
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.LiftedFuture

/-! Incident pockets of a branch read in a holder chart. -/

set_option autoImplicit false
noncomputable section
open Set
namespace IGBlueprint.Lib.N6_6Branch

variable {C Y : Curve} {p : Pocket} {x : ℝ}

theorem closed_image (hp : p.ofChord C) :
    p.chart '' closure half = closure (onSphere p.dom) := by
  have hc : ContinuousOn p.chart (closure half) := hp.2.2.2.2.1.1.1.2
  rw [← N9_8.image_half hp]
  exact Subset.antisymm hc.image_closure
    (closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image_of_continuousOn hc).isClosed)

theorem inverse_at (hp : p.ofChord C) {z : Sph} (hz : z ∈ closure half) :
    InverseOn p.chart (closure half) (p.chart z) = z := by
  have hs := Classical.epsilon_spec
    (show ∃ w, w ∈ closure half ∧ p.chart w = p.chart z from ⟨z, hz, rfl⟩)
  exact hp.2.2.2.2.1.2 hs.1 hz hs.2

theorem inverse_continuous (hp : p.ofChord C) :
    ContinuousOn (InverseOn p.chart (closure half)) (closure (onSphere p.dom)) := by
  rw [← closed_image hp]
  have hc : ContinuousOn p.chart (closure half) := hp.2.2.2.2.1.1.1.2
  have hi : InjOn p.chart (closure half) := hp.2.2.2.2.1.2
  apply (LiftedFuture.continuousOn_invFunOn isClosed_closure.isCompact hc hi).congr
  rintro _ ⟨z, hz, rfl⟩
  exact (inverse_at hp hz).trans (hi.leftInvOn_invFunOn hz).symm

/-- The chart sends the entire branch back onto exactly the segment followed in the pocket.
The parameter of the canonical representative need not be the affine parameter of that segment. -/
theorem branch_geometry (hp : p.ofChord C) (hs : Y.Simple) (hf : p.follows Y) :
    (p.branch Y).Simple ∧ (p.branch Y).start = pt 0 ∧ (p.branch Y).finish = pole ∧
    (p.branch Y).trace ⊆ closure half ∧
    p.chart '' (p.branch Y).trace = (Y.between p.entry p.exit).trace := by
  obtain ⟨⟨he, hx, hle⟩, hsub⟩ := hf
  obtain ⟨hu, heu⟩ := N17_2Step.firstTime_spec he
  obtain ⟨hv, hxv⟩ := N17_2Step.firstTime_spec hx
  have h0 : pt 0 ∈ closure half := N6_6.pt_zero_mem_closure_half
  have h1 : pole ∈ closure half := N4_5.pole_mem_closure_half
  have hlt := hle.lt_of_ne (by
    intro h
    rw [h, hxv] at heu
    have heq : pole = pt 0 := hp.2.2.2.2.1.2 h1 h0 heu
    exact OnePoint.coe_ne_infty _ heq.symm)
  let u := Y.firstTime {p.entry}
  let v := Y.firstTime {p.exit}
  let a := N4_5B.partP Y u v
  have hab : Y.between p.entry p.exit = Curve.ofRaw a := N4_5B.part_eq Y u v
  have hat : (Y.between p.entry p.exit).trace = range a := by rw [hab, N19_2.trace_ofRaw]
  rw [hat] at hsub
  have ha : ∀ t, a t ∈ closure (onSphere p.dom) := fun t => hsub ⟨t, rfl⟩
  let b := N17_2Chart.comp _ a (inverse_continuous hp) ha
  have hb : ∀ t, b t ∈ closure half ∧ p.chart (b t) = a t := by
    intro t
    have ht := ha t
    rw [← closed_image hp] at ht
    exact Classical.epsilon_spec (show ∃ z, z ∈ closure half ∧ p.chart z = a t from ht)
  have hb_inj : Function.Injective b := by
    intro s t h
    apply N4_5B.partP_inj hs hu.1 hlt hv.2
    exact (hb s).2.symm.trans ((congrArg p.chart h).trans (hb t).2)
  have hb_eq : p.branch Y = Curve.ofRaw b := by
    unfold Pocket.branch
    rw [hab]
    exact N17_2Chart.map_ofRaw isClosed_closure.isCompact ha (inverse_continuous hp)
  rw [hb_eq, N4_3Rep.start_ofRaw, N4_3Rep.finish_ofRaw, N19_2.trace_ofRaw, hat]
  refine ⟨N4_5B.simple_ofRaw hb_inj, ?_, ?_, ?_, ?_⟩
  · apply hp.2.2.2.2.1.2 (hb 0).1 h0
    rw [(hb 0).2]
    change Y.run (u + (v - u) * (0 : ℝ)) = p.entry
    simpa using heu
  · apply hp.2.2.2.2.1.2 (hb 1).1 h1
    rw [(hb 1).2]
    change Y.run (u + (v - u) * (1 : ℝ)) = p.exit
    rw [mul_one, add_sub_cancel]
    exact hxv
  · rintro _ ⟨t, rfl⟩
    exact (hb t).1
  · rw [← range_comp]
    exact congrArg range (funext fun t => (hb t).2)

/-- At the normalized mark the branch has its own incident pocket. -/
theorem branch_incident (hp : N9_8.ispec C x p) (hs : Y.Simple) (hf : p.follows Y)
    (hx : realPt x ∉ Y.trace) :
    ∃ q, N9_8.ispec (p.branch Y) p.side.sign q := by
  obtain ⟨hbs, h0, h1, hc, hi⟩ := branch_geometry hp.1 hs hf
  refine N6_6Pocket.exists_ispec hbs h0 h1 hc ?_
  intro h
  have hm := mem_image_of_mem p.chart h
  rw [hi, hp.2.2.1] at hm
  unfold Curve.between at hm
  rw [N4_5B.part_eq, N19_2.trace_ofRaw] at hm
  obtain ⟨t, ht⟩ := hm
  apply hx
  rw [← ht]
  exact N9_8.run_mem_trace Y _

end IGBlueprint.Lib.N6_6Branch
