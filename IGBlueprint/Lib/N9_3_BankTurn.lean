import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N9_3_StripEdges
import IGBlueprint.Lib.N9_3_ClosedLift
import IGBlueprint.Lib.N9_3_RemoveZero
import IGBlueprint.Lib.N9_3_BankAngle

set_option autoImplicit false

/-! 9.3/57. The total turn of the strip ratio along either bank. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric Complex
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra
open IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann

theorem bank_ends_eq {f : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole) (s : Side) :
    bank f s ∪ {pt 0,pole} = f '' (s.physicalRay ∪ {pt 0,pole}) := by
  rw [image_union, image_pair, hf.1.2.1, hf.1.2.2]
  rfl

theorem ray_ends_subset (s : Side) : (s.physicalRay ∪ {pt 0,pole}) ⊆ closure half := by
  rintro z (⟨x, _, rfl⟩ | h | h)
  · exact N4_5J.realPt_mem_closure x
  · rw [h]; simpa [realPt] using N4_5J.realPt_mem_closure 0
  · rw [mem_singleton_iff.1 h]; exact N1_1.pole_mem_closure_half

theorem arg_mul {a b : ℝ} {u v : ℂ} (hu : ArgOf a u) (hv : ArgOf b v) : ArgOf (a+b) (u*v) := by
  refine ⟨mul_ne_zero hu.1 hv.1, ?_⟩
  have e : cis (a+b) = cis a * cis b := by
    unfold cis
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [norm_mul, e, Complex.ofReal_mul]
  calc u * v = ((‖u‖:ℂ) * cis a) * ((‖v‖:ℂ) * cis b) := by rw [← hu.2, ← hv.2]
    _ = _ := by ring

theorem BankTurn {f : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole) {b : ℂ}
    (hb : pt b ∉ closure U) :
    ∃ d : ℝ, ∀ s : Side, ∃ A : Sph → ℝ, ContinuousOn A (bank f s ∪ {pt 0,pole}) ∧
      A pole - A (pt 0) = d + s.sign * π ∧
      ∀ y ∈ bank f s ∪ {pt 0,pole}, ArgOf (A y)
        (if y = pole then (1:ℂ) else (value y - localCoord f Complex.I) / (value y - b)) := by
  obtain ⟨F, hFc, hFn, hFv⟩ := RemoveZero hf hb
  obtain ⟨θ, hθc, hθ⟩ := ClosedLift hFc hFn
  obtain ⟨_, _, hgc, hinv⟩ := StripEdges hf
  set g := InverseOn f (closure half)
  refine ⟨θ pole - θ (pt 0), fun s => ?_⟩
  obtain ⟨α, hαc, hα0, hα1, hα⟩ := BankAngle s
  have hsub := ray_ends_subset s
  have hg : ∀ z ∈ (s.physicalRay ∪ {pt 0,pole}), g (f z) = z := fun z hz => hinv z (hsub hz)
  have h0m : pt 0 ∈ s.physicalRay ∪ {pt 0,pole} := Or.inr (Or.inl rfl)
  have h1m : pole ∈ s.physicalRay ∪ {pt 0,pole} := Or.inr (Or.inr rfl)
  refine ⟨fun y => θ (g y) + α (g y), ?_, ?_, ?_⟩
  · rw [bank_ends_eq hf]
    have h1 : ContinuousOn g (f '' (s.physicalRay ∪ {pt 0,pole})) :=
      hgc.mono (by
        rw [← (StripEdges hf).1]; exact image_mono hsub)
    have h2 : MapsTo g (f '' (s.physicalRay ∪ {pt 0,pole})) (s.physicalRay ∪ {pt 0,pole}) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [hg z hz]; exact hz
    exact ((hθc.mono hsub).add hαc).comp h1 h2
  · have e0 : g (pt 0) = pt 0 := by
      have h := hg _ h0m
      rwa [hf.1.2.1] at h
    have e1 : g pole = pole := by
      have h := hg _ h1m
      rwa [hf.1.2.2] at h
    show θ (g pole) + α (g pole) - (θ (g (pt 0)) + α (g (pt 0))) = _
    rw [e0, e1, hα0, hα1]
    ring
  · intro y hy
    rw [bank_ends_eq hf] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hzI : z ≠ pt Complex.I := by
      intro h
      have hIm : Complex.I.im = 1 := Complex.I_im
      rcases hz with ⟨x, _, hx⟩ | h' | h'
      · have e : (x:ℂ) = Complex.I := OnePoint.coe_injective (hx.trans h)
        have := congrArg Complex.im e
        simp at this
      · have e : Complex.I = (0:ℂ) := OnePoint.coe_injective (h.symm.trans h')
        exact Complex.I_ne_zero e
      · exact OnePoint.coe_ne_infty _ (h.symm.trans (mem_singleton_iff.1 h'))
    have hzc := hsub hz
    have h := arg_mul (hθ z hzc) (hα z hz)
    rw [hFv z hzc hzI] at h
    show ArgOf (θ (g (f z)) + α (g (f z))) _
    rw [hg z hz]
    exact h

end IGBlueprint.Lib.N9_3
